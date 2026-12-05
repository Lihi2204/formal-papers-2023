module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takahiro Yamada, "Wright's Strict
   Finitistic Logic in the Classical Metatheory: The Propositional Case", arXiv:2301.12070 (v1),
   https://arxiv.org/abs/2301.12070, DOI: https://doi.org/10.1007/s10992-022-09698-w. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Papers.arxiv_2301_12070.KripkeSemantics
import Mathlib.Data.Finset.Max
/-!
# Faithful Embeddings and Copy Models for Strict Finitistic Semantics
Formalization of the embedding and copy-model propositions in Section 2.3 of Yamada (2023):
faithful substitutions $\sigma : \mathbb{N} \to \mathrm{Eq}$, order-embeddings of strict
finitistic Kripke models into $S_\infty$, and copy models $W_S \in \mathcal{W}$ induced from
$\mathcal{S}_{\mathrm{fin}}$ and $S_\infty$.

## Main declarations

- `Papers.arxiv_2301_12070.IsFaithful`, `Papers.arxiv_2301_12070.exists_injective_faithful`,
  `Papers.arxiv_2301_12070.IsFaithful.assertible_iff_assertible_subst`,
  `Papers.arxiv_2301_12070.exists_orderEmbedding_sInfty`,
  `Papers.arxiv_2301_12070.IsFaithful.exists_orderEmbedding_forces_iff`: faithful substitutions
  and $S_\infty$ embeddings.
- `Papers.arxiv_2301_12070.SInftyNode.isForestPoset`,
  `Papers.arxiv_2301_12070.SInftyNode.branch_countable`,
  `Papers.arxiv_2301_12070.SFModel.copyOfSFin`, `SFModel.forces_copyOfSFin_iff`,
  `Papers.arxiv_2301_12070.SFModel.copyOfSInfty`, `SFModel.forces_copyOfSInfty_iff`: copy
  models of $\mathcal{S}_{\mathrm{fin}}$ and $S_\infty$ in $\mathcal{W}$.

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - `\label{proposition: W into C}`: `IsFaithful`, `exists_injective_faithful`,
    `IsFaithful.assertible_iff_assertible_subst`,
    `IsFaithful.forces_iff_forces_subst_of_orderEmbedding`, `exists_orderEmbedding_sInfty`,
    `IsFaithful.exists_orderEmbedding_forces_iff`.
  - `\label{proposition: A copy model}`: `SInftyNode.isForestPoset`, `SInftyNode.branch_countable`,
    `SFModel.copyOfSFin`, `SFModel.forces_copyOfSFin_iff`, `SFModel.copyOfSInfty`,
    `SFModel.forces_copyOfSInfty_iff`.

## Formalization Notes

1. For the $S_\infty$-embedding proposition, faithfulness of
   $\sigma$ alone does not yield an embedding $f : K \hookrightarrow S_\infty$: (a) `SFModel`
   permits countable chains with infinite principal down-sets (e.g., $\omega + 1$), whereas every
   `Set.Iic t` in $S_\infty$ is finite; (b) a faithful $\sigma$ may identify assertible variables
   with distinct valuations. Adding `(∀ k, (Set.Iic k).Finite)` and
   `Set.InjOn σ {p | W.Assertible (.var p)}` yields `exists_orderEmbedding_sInfty`.
2. In copy models $W_S$, a substitution mapping infinitely
   many variables to verified equations violates finite verification; adding
   `∀ t, {p | σ p ∈ t.eSet}.Finite` repairs `SFModel.copyOfSFin` / `SFModel.copyOfSInfty`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

/-! ### Faithful Substitutions and Embeddings into $S_\infty$ -/

/-- A substitution $\sigma : \mathbb{N} \to \mathrm{Eq}$ is faithful to `W : SFModel` if
variable assertibility in `W` matches equation assertibility in $S_\infty$. -/
def IsFaithful (W : SFModel) (σ : ℕ → ArithEq) : Prop :=
  ∀ p : ℕ, W.Assertible (.var p) ↔ SInftyNode.Assertible (.var (σ p))

/-- Definitional unfolding of `IsFaithful`. -/
lemma isFaithful_def (W : SFModel) (σ : ℕ → ArithEq) :
    IsFaithful W σ = ∀ p : ℕ, W.Assertible (.var p) ↔ SInftyNode.Assertible (.var (σ p)) := rfl
lemma isFaithful_iff {W : SFModel} {σ : ℕ → ArithEq} :
    IsFaithful W σ ↔ ∀ p : ℕ, W.Assertible (.var p) ↔ SInftyNode.Assertible (.var (σ p)) :=
  Iff.rfl

/-- Every `SFModel` admits an injective faithful $\sigma : \mathbb{N} \to \mathrm{Eq}$. -/
theorem exists_injective_faithful (W : SFModel) :
    ∃ σ : ℕ → ArithEq, Function.Injective σ ∧ IsFaithful W σ := by
  classical
  let trueEq (n : ℕ) : ArithEq := ⟨NDE.ofNat n, NDE.ofNat n⟩
  let falseEq (n : ℕ) : ArithEq := ⟨NDE.ofNat n, NDE.succ (NDE.ofNat n)⟩
  have htrue : ∀ n : ℕ, (trueEq n).Holds := fun _ ↦ rfl
  have hfalse : ∀ n : ℕ, ¬ (falseEq n).Holds := fun n h ↦ by
    simp only [falseEq, ArithEq.holds_iff, NDE.denote_ofNat, NDE.denote_succ] at h; omega
  let σ : ℕ → ArithEq := fun p ↦ if W.Assertible (.var p) then trueEq p else falseEq p
  refine ⟨σ, fun p q hpq ↦ ?_, fun p ↦ ?_⟩
  · by_cases hp : W.Assertible (.var p) <;> by_cases hq : W.Assertible (.var q)
    · simp only [σ, hp, hq, ↓reduceIte] at hpq
      simpa [trueEq] using congrArg (fun e : ArithEq ↦ e.lhs.denote) hpq
    · simp only [σ, hp, hq, ↓reduceIte] at hpq; exact (hfalse q (hpq ▸ htrue p)).elim
    · simp only [σ, hp, hq, ↓reduceIte] at hpq; exact (hfalse p (hpq.symm ▸ htrue q)).elim
    · simp only [σ, hp, hq, ↓reduceIte] at hpq
      simpa [falseEq] using congrArg (fun e : ArithEq ↦ e.lhs.denote) hpq
  · by_cases hp : W.Assertible (.var p)
    · simp only [σ, hp, ↓reduceIte, true_iff]; exact SInftyNode.assertible_var_iff.mpr (htrue p)
    · simp only [σ, hp, ↓reduceIte, false_iff]
      exact fun hS ↦ hfalse p (SInftyNode.assertible_var_iff.mp hS)

/-- For any substitution faithful to `W`, assertibility in `W` matches assertibility of the
substituted formula in $S_\infty$. -/
theorem IsFaithful.assertible_iff_assertible_subst {W : SFModel} {σ : ℕ → ArithEq}
    (hσ : IsFaithful W σ) (A : SFForm) :
    W.Assertible A ↔ SInftyNode.Assertible (ClForm.subst σ A) := by
  induction A with
  | var p => exact hσ p
  | bot => simp [SFModel.not_assertible_bot, SInftyNode.not_assertible_bot]
  | and A B ihA ihB => simp [SFModel.assertible_and_iff, SInftyNode.assertible_and_iff, ihA, ihB]
  | or A B ihA ihB => simp [SFModel.assertible_or_iff, SInftyNode.assertible_or_iff, ihA, ihB]
  | imp A B ihA ihB => simp [SFModel.assertible_imp_iff, SInftyNode.assertible_imp_iff, ihA, ihB]

/-- Any order-embedding `f : W.carrier ↪o SInftyNode` preserving atoms under a faithful
substitution preserves forcing for all formulas. -/
theorem IsFaithful.forces_iff_forces_subst_of_orderEmbedding {W : SFModel} {σ : ℕ → ArithEq}
    (hσ : IsFaithful W σ) (f : W.carrier ↪o SInftyNode)
    (hf : ∀ p k, k ∈ W.val p ↔ σ p ∈ (f k).eSet) (k : W.carrier) (A : SFForm) :
    W.Forces k A ↔ (f k).Forces (ClForm.subst σ A) := by
  induction A with
  | var p => exact hf p k
  | bot => rfl
  | and A B ihA ihB => exact and_congr ihA ihB
  | or A B ihA ihB => exact or_congr ihA ihB
  | imp A B _ _ =>
    rw [SFModel.forces_imp_iff_neg_or_neg_neg, SFModel.forces_or,
      SFModel.forces_neg_iff_not_assertible, SFModel.forces_neg_neg_iff_assertible,
      ClForm.subst_imp, SInftyNode.forces_imp_iff_neg_or_neg_neg, SInftyNode.forces_or,
      SInftyNode.forces_neg_iff_not_assertible, SInftyNode.forces_neg_neg_iff_assertible,
      hσ.assertible_iff_assertible_subst A, hσ.assertible_iff_assertible_subst B]

private def stepIf (t : SInftyNode) (step : SInftyStep) : SInftyNode :=
  if h : step.Valid t.state then t.snoc step h else t

private lemma le_stepIf (t : SInftyNode) (step : SInftyStep) : t ≤ stepIf t step := by
  by_cases h : step.Valid t.state <;> simp [stepIf, h]

private lemma eSet_stepIf_non_eq (t : SInftyNode) (step : SInftyStep)
    (hstep : ∀ x y, step ≠ .eq x y) : (stepIf t step).eSet = t.eSet := by
  by_cases hv : step.Valid t.state
  · cases step with
    | succ _ | add _ _ | mul _ _ => simp [stepIf, hv]
    | eq x y => exact (hstep x y rfl).elim
  · simp [stepIf, hv]

private def buildNDE (t : SInftyNode) : NDE → SInftyNode
  | .zero => t
  | .succ x => stepIf (buildNDE t x) (.succ x)
  | .add x y => stepIf (buildNDE (buildNDE t x) y) (.add x y)
  | .mul x y => stepIf (buildNDE (buildNDE t x) y) (.mul x y)

private lemma le_buildNDE (t : SInftyNode) (x : NDE) : t ≤ buildNDE t x := by
  induction x generalizing t with
  | zero => exact le_rfl
  | succ x ih => exact (ih t).trans (le_stepIf _ _)
  | add x y ihx ihy | mul x y ihx ihy =>
    exact (ihx t).trans ((ihy (buildNDE t x)).trans (le_stepIf _ _))

private lemma buildNDE_eSet (t : SInftyNode) (x : NDE) : (buildNDE t x).eSet = t.eSet := by
  induction x generalizing t with
  | zero => rfl
  | succ _ ih => rw [buildNDE, eSet_stepIf_non_eq _ _ (by simp), ih]
  | add _ _ ihx ihy | mul _ _ ihx ihy =>
    rw [buildNDE, eSet_stepIf_non_eq _ _ (by simp), ihy, ihx]

private lemma stepIf_mem_mSet_aux {u : SInftyNode} {step : SInftyStep} {x : NDE}
    (hstep : ∀ h : step.Valid u.state, x ∈ (u.snoc step h).mSet)
    (hnot : ¬ step.Valid u.state → x ∈ u.mSet) : x ∈ (stepIf u step).mSet := by
  unfold stepIf; split_ifs with hv <;> [exact hstep hv; exact hnot hv]

private lemma mem_mSet_buildNDE (t : SInftyNode) (x : NDE) : x ∈ (buildNDE t x).mSet := by
  induction x generalizing t with
  | zero => exact t.zero_mem_mSet
  | succ x ih =>
    refine stepIf_mem_mSet_aux (fun hv ↦ ?_) (fun hnv ↦ by_contra fun hn ↦ hnv
      ((SInftyStep.valid_succ _ _).mpr ⟨ih t, hn⟩))
    rw [SInftyNode.snoc_mSet_succ]; exact Finset.mem_insert_self _ _
  | add x y ihx ihy =>
    refine stepIf_mem_mSet_aux (fun hv ↦ ?_) (fun hnv ↦ by_contra fun hn ↦ hnv
      ((SInftyStep.valid_add _ _ _).mpr
        ⟨SInftyNode.mSet_mono (le_buildNDE _ y) (ihx t), ihy _, hn⟩))
    rw [SInftyNode.snoc_mSet_add]; exact Finset.mem_insert_self _ _
  | mul x y ihx ihy =>
    refine stepIf_mem_mSet_aux (fun hv ↦ ?_) (fun hnv ↦ by_contra fun hn ↦ hnv
      ((SInftyStep.valid_mul _ _ _).mpr
        ⟨SInftyNode.mSet_mono (le_buildNDE _ y) (ihx t), ihy _, hn⟩))
    rw [SInftyNode.snoc_mSet_mul]; exact Finset.mem_insert_self _ _

private def buildEq (t : SInftyNode) (p : ArithEq) : SInftyNode :=
  stepIf (buildNDE (buildNDE t p.lhs) p.rhs) (.eq p.lhs p.rhs)

private lemma mem_eSet_buildEq (t : SInftyNode) {p : ArithEq} (hp : p.Holds) :
    p ∈ (buildEq t p).eSet := by
  rcases p with ⟨lhs, rhs⟩
  let t₁ := buildNDE t lhs; let t₂ := buildNDE t₁ rhs
  change ArithEq.mk lhs rhs ∈ (stepIf t₂ (.eq lhs rhs)).eSet
  by_cases hv : (SInftyStep.eq lhs rhs).Valid t₂.state
  · simp only [stepIf, hv, ↓reduceDIte, SInftyNode.snoc_eSet_eq]; exact Finset.mem_insert_self _ _
  · by_contra hnot; simp only [stepIf, hv, ↓reduceDIte] at hnot
    exact hv ((SInftyStep.valid_eq _ _ _).mpr
      ⟨SInftyNode.mSet_mono (le_buildNDE t₁ rhs) (mem_mSet_buildNDE t lhs),
       mem_mSet_buildNDE t₁ rhs, ArithEq.holds_iff.mp hp, hnot⟩)

private lemma eSet_buildEq_subset (t : SInftyNode) (p : ArithEq) :
    (buildEq t p).eSet ⊆ insert p t.eSet := by
  let u := buildNDE (buildNDE t p.lhs) p.rhs
  have hu : u.eSet = t.eSet := (buildNDE_eSet _ p.rhs).trans (buildNDE_eSet t p.lhs)
  change (stepIf u (.eq p.lhs p.rhs)).eSet ⊆ insert p t.eSet
  by_cases hv : (SInftyStep.eq p.lhs p.rhs).Valid u.state
  · simp only [stepIf, hv, ↓reduceDIte, SInftyNode.snoc_eSet_eq, hu]; exact Finset.Subset.rfl
  · simp [stepIf, hv, hu, Finset.subset_insert]

private def buildEqList (t : SInftyNode) : List ArithEq → SInftyNode
  | [] => t | p :: ps => buildEqList (buildEq t p) ps

private lemma le_buildEqList (t : SInftyNode) (l : List ArithEq) : t ≤ buildEqList t l := by
  induction l generalizing t with
  | nil => exact le_rfl
  | cons p ps ih =>
    exact (le_buildNDE t p.lhs).trans
      ((le_buildNDE _ p.rhs).trans ((le_stepIf _ _).trans (ih (buildEq t p))))

private lemma mem_eSet_buildEqList (t : SInftyNode) {l : List ArithEq} {p : ArithEq}
    (hp : p ∈ l) (hholds : p.Holds) : p ∈ (buildEqList t l).eSet := by
  induction l generalizing t with
  | nil => simp at hp
  | cons q qs ih =>
    rcases List.mem_cons.mp hp with rfl | hqs
    · exact SInftyNode.eSet_mono (le_buildEqList _ qs) (mem_eSet_buildEq t hholds)
    · exact ih (buildEq t q) hqs

private lemma mem_eSet_buildEqList_imp (t : SInftyNode) (l : List ArithEq) {q : ArithEq}
    (hq : q ∈ (buildEqList t l).eSet) : q ∈ t.eSet ∨ q ∈ l := by
  induction l generalizing t with
  | nil => exact Or.inl hq
  | cons p ps ih =>
    rcases ih (buildEq t p) hq with hbp | hps
    · rcases Finset.mem_insert.mp (eSet_buildEq_subset t p hbp) with rfl | ht
      · exact Or.inr List.mem_cons_self
      · exact Or.inl ht
    · exact Or.inr (List.mem_cons_of_mem p hps)

private def iterSucc (x : NDE) : ℕ → NDE
  | 0 => x | k + 1 => .succ (iterSucc x k)

@[simp] private lemma iterSucc_size (x : NDE) (k : ℕ) : (iterSucc x k).size = x.size + k := by
  induction k with
  | zero => simp [iterSucc]
  | succ k ih => simp [iterSucc, ih]; omega

private noncomputable def maxNDE (t : SInftyNode) : NDE :=
  (t.mSet.exists_max_image NDE.size ⟨.zero, t.zero_mem_mSet⟩).choose
private lemma maxNDE_mem (t : SInftyNode) : maxNDE t ∈ t.mSet :=
  (t.mSet.exists_max_image NDE.size ⟨.zero, t.zero_mem_mSet⟩).choose_spec.1
private lemma le_maxNDE_size (t : SInftyNode) {y : NDE} (hy : y ∈ t.mSet) :
    y.size ≤ (maxNDE t).size :=
  (t.mSet.exists_max_image NDE.size ⟨.zero, t.zero_mem_mSet⟩).choose_spec.2 y hy

private def succChain (t : SInftyNode) (x : NDE) : ℕ → SInftyNode
  | 0 => t | k + 1 => stepIf (succChain t x k) (.succ (iterSucc x k))

private lemma succChain_spec (t : SInftyNode) (x : NDE) (hx : x ∈ t.mSet)
    (hmax : ∀ y ∈ t.mSet, y.size ≤ x.size) (k : ℕ) :
    t ≤ succChain t x k ∧ (succChain t x k).eSet = t.eSet ∧
      iterSucc x k ∈ (succChain t x k).mSet ∧
      ∀ y ∈ (succChain t x k).mSet, y.size ≤ x.size + k := by
  induction k with
  | zero => exact ⟨le_rfl, rfl, hx, hmax⟩
  | succ k ih =>
    rcases ih with ⟨hle, he, hmem, hsize⟩
    have hnot : NDE.succ (iterSucc x k) ∉ (succChain t x k).mSet := fun hm ↦ by
      have hle' := hsize _ hm; simp only [NDE.size_succ, iterSucc_size] at hle'; omega
    have hv : (SInftyStep.succ (iterSucc x k)).Valid (succChain t x k).state :=
      (SInftyStep.valid_succ _ _).mpr ⟨hmem, hnot⟩
    have hstep : succChain t x (k + 1) = (succChain t x k).snoc (.succ (iterSucc x k)) hv := by
      simp [succChain, stepIf, hv]
    refine ⟨hle.trans (hstep ▸ SInftyNode.le_snoc _ _ _), ?_, ?_, fun y hy ↦ ?_⟩
    · rw [hstep, SInftyNode.snoc_eSet_succ, he]
    · rw [hstep, SInftyNode.snoc_mSet_succ]; exact Finset.mem_insert_self _ _
    · rw [hstep, SInftyNode.snoc_mSet_succ] at hy
      rcases Finset.mem_insert.mp hy with rfl | hy'
      · simp only [NDE.size_succ, iterSucc_size]; omega
      · exact (hsize y hy').trans (Nat.le_succ _)

private lemma succChain_mono (t : SInftyNode) (x : NDE) {i j : ℕ} (hij : i ≤ j) :
    succChain t x i ≤ succChain t x j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (le_stepIf _ _)

private lemma fanStepValid (t : SInftyNode) (n : ℕ) (i : Fin n) :
    (SInftyStep.add (iterSucc (maxNDE t) n) (iterSucc (maxNDE t) i.1)).Valid
      (succChain t (maxNDE t) n).state := by
  have hsn := succChain_spec t (maxNDE t) (maxNDE_mem t) (fun _ h ↦ le_maxNDE_size t h) n
  have hsi := succChain_spec t (maxNDE t) (maxNDE_mem t) (fun _ h ↦ le_maxNDE_size t h) i.1
  have hnot : NDE.add (iterSucc (maxNDE t) n) (iterSucc (maxNDE t) i.1) ∉
      (succChain t (maxNDE t) n).mSet := fun hm ↦ by
    have hle := hsn.2.2.2 _ hm; have hpos := NDE.size_pos (maxNDE t)
    simp only [NDE.size_add, iterSucc_size] at hle; omega
  exact (SInftyStep.valid_add _ _ _).mpr ⟨hsn.2.2.1,
    SInftyNode.mSet_mono (succChain_mono t (maxNDE t) i.isLt.le) hsi.2.2.1, hnot⟩

private noncomputable def fanChild (t : SInftyNode) (n : ℕ) (i : Fin n) : SInftyNode :=
  (succChain t (maxNDE t) n).snoc
    (.add (iterSucc (maxNDE t) n) (iterSucc (maxNDE t) i.1)) (fanStepValid t n i)

private lemma lt_fanChild (t : SInftyNode) (n : ℕ) (i : Fin n) : t < fanChild t n i :=
  lt_of_le_of_lt
    (succChain_spec t (maxNDE t) (maxNDE_mem t) (fun _ h ↦ le_maxNDE_size t h) n).1
    (SInftyNode.lt_snoc _ _ _)
private lemma fanChild_eSet (t : SInftyNode) (n : ℕ) (i : Fin n) :
    (fanChild t n i).eSet = t.eSet := by
  simpa [fanChild] using
    (succChain_spec t (maxNDE t) (maxNDE_mem t) (fun _ h ↦ le_maxNDE_size t h) n).2.1

private lemma fanChild_incomparable (t : SInftyNode) (n : ℕ) {i j : Fin n} (hij : i ≠ j) :
    ¬ (fanChild t n i ≤ fanChild t n j) := by
  intro hle
  have heq : (fanChild t n i).steps = (fanChild t n j).steps :=
    (SInftyNode.le_iff.mp hle).eq_of_length_le (by simp [fanChild])
  simp only [fanChild, SInftyNode.snoc_steps, List.append_cancel_left_eq, List.cons.injEq,
    and_true] at heq
  have hsz := congrArg NDE.size (SInftyStep.add.inj heq).2
  simp only [iterSucc_size] at hsz; exact hij (Fin.ext (by omega))

private noncomputable def nodeDepth (W : SFModel)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) (k : W.carrier) : ℕ :=
  (hIic k).toFinset.card

private lemma nodeDepth_lt_of_lt (W : SFModel) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    {u k : W.carrier} (huk : u < k) : nodeDepth W hIic u < nodeDepth W hIic k := by
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨k, by simp, ?_⟩)
  · intro z hz; simp only [Set.Finite.mem_toFinset, Set.mem_Iic] at hz ⊢; exact hz.trans huk.le
  · simp [not_le_of_gt huk]

private lemma exists_unique_parent (W : SFModel) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    {k : W.carrier} (hk : k ≠ W.root) :
    ∃ u : W.carrier, CovBy u k ∧ ∀ z : W.carrier, z < k → z ≤ u := by
  classical
  let anc := (hIic k).toFinset.filter (· < k)
  obtain ⟨u, hu, humax⟩ := anc.finite_toSet.exists_maximal ⟨W.root, by
    simp [anc, W.root_le k, lt_of_le_of_ne (W.root_le k) hk.symm]⟩
  simp only [anc, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_Iic] at hu
  have hall : ∀ z : W.carrier, z < k → z ≤ u := fun z hz ↦
    (W.tree_like hz.le hu.1).elim id fun huz ↦ humax (by simp [anc, hz.le, hz]) huz
  exact ⟨u, ⟨hu.2, fun z huz hzk ↦ (not_le_of_gt huz) (hall z hzk)⟩, hall⟩

private noncomputable def treeParent (W : SFModel) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    (k : W.carrier) (hk : k ≠ W.root) : W.carrier := (exists_unique_parent W hIic hk).choose
private lemma treeParent_covBy (W : SFModel) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    (k : W.carrier) (hk : k ≠ W.root) : CovBy (treeParent W hIic k hk) k :=
  (exists_unique_parent W hIic hk).choose_spec.1
private lemma le_treeParent_of_lt (W : SFModel) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    {z k : W.carrier} (hk : k ≠ W.root) (hz : z < k) : z ≤ treeParent W hIic k hk :=
  (exists_unique_parent W hIic hk).choose_spec.2 z hz
private noncomputable def childrenFinset (W : SFModel) (m : W.carrier) : Finset W.carrier :=
  (W.finite_branching m).toFinset
private noncomputable def childIdx (W : SFModel) {m c : W.carrier} (hmc : CovBy m c) :
    Fin (childrenFinset W m).card :=
  (childrenFinset W m).equivFin ⟨c, (W.finite_branching m).mem_toFinset.mpr hmc⟩
private lemma childIdx_ne {W : SFModel} {m c₁ c₂ : W.carrier}
    (hmc₁ : CovBy m c₁) (hmc₂ : CovBy m c₂) (hne : c₁ ≠ c₂) :
    childIdx W hmc₁ ≠ childIdx W hmc₂ := fun heq ↦
  hne (congrArg Subtype.val ((childrenFinset W m).equivFin.injective heq))
private noncomputable def verifEqs (W : SFModel) (σ : ℕ → ArithEq) (k : W.carrier) :
    List ArithEq := ((W.finite_verif k).toFinset.toList).map σ
private lemma mem_verifEqs_iff (W : SFModel) (σ : ℕ → ArithEq) (k : W.carrier) (q : ArithEq) :
    q ∈ verifEqs W σ k ↔ ∃ p, k ∈ W.val p ∧ σ p = q := by simp [verifEqs]

private noncomputable def embedFun (W : SFModel) (σ : ℕ → ArithEq)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) (k : W.carrier) : SInftyNode :=
  let base : SInftyNode :=
    @dite _ (k = W.root) (Classical.propDecidable _)
      (fun _ ↦ ⊥)
      (fun hk ↦
        let m := treeParent W hIic k hk
        have _hm : nodeDepth W hIic m < nodeDepth W hIic k :=
          nodeDepth_lt_of_lt W hIic (treeParent_covBy W hIic k hk).lt
        fanChild (embedFun W σ hIic m) (childrenFinset W m).card
          (childIdx W (treeParent_covBy W hIic k hk)))
  buildEqList base (verifEqs W σ k)
termination_by nodeDepth W hIic k

private lemma fanChild_le_embedFun_of_covBy (W : SFModel) (σ : ℕ → ArithEq)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) {m c : W.carrier} (hmc : CovBy m c) :
    fanChild (embedFun W σ hIic m) (childrenFinset W m).card (childIdx W hmc) ≤
      embedFun W σ hIic c := by
  have hc : c ≠ W.root := (lt_of_le_of_lt (W.root_le m) hmc.lt).ne'
  have hm : m = treeParent W hIic c hc :=
    W.tree_like.covBy_unique hmc (treeParent_covBy W hIic c hc)
  subst hm
  conv_rhs => rw [embedFun]
  simp only [hc, ↓reduceDIte]
  exact le_buildEqList _ _

private lemma embedFun_parent_lt (W : SFModel) (σ : ℕ → ArithEq)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) {k : W.carrier} (hk : k ≠ W.root) :
    embedFun W σ hIic (treeParent W hIic k hk) < embedFun W σ hIic k :=
  (lt_fanChild _ _ _).trans_le
    (fanChild_le_embedFun_of_covBy W σ hIic (treeParent_covBy W hIic k hk))

private lemma mem_eSet_embedFun (W : SFModel) {σ : ℕ → ArithEq} (hσ : IsFaithful W σ)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) (p : ℕ) (k : W.carrier)
    (hk : k ∈ W.val p) : σ p ∈ (embedFun W σ hIic k).eSet := by
  have hholds : (σ p).Holds := SInftyNode.assertible_var_iff.mp ((hσ p).mp ⟨k, hk⟩)
  have hmem : σ p ∈ verifEqs W σ k := (mem_verifEqs_iff W σ k (σ p)).mpr ⟨p, hk, rfl⟩
  rw [embedFun]; exact mem_eSet_buildEqList _ hmem hholds

private lemma mem_eSet_embedFun_imp (W : SFModel) (σ : ℕ → ArithEq)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) (k : W.carrier) (q : ArithEq) :
    q ∈ (embedFun W σ hIic k).eSet → ∃ p, k ∈ W.val p ∧ σ p = q := by
  have main : ∀ n : ℕ, ∀ k : W.carrier, nodeDepth W hIic k = n →
      q ∈ (embedFun W σ hIic k).eSet → ∃ p, k ∈ W.val p ∧ σ p = q := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k hdepth hq; conv_lhs at hq => rw [embedFun]
      rcases mem_eSet_buildEqList_imp _ _ hq with hbase | hlist
      · by_cases hk : k = W.root
        · simp only [hk, ↓reduceDIte] at hbase; simp at hbase
        · simp only [hk, ↓reduceDIte, fanChild_eSet] at hbase
          have hlt := nodeDepth_lt_of_lt W hIic (treeParent_covBy W hIic k hk).lt
          obtain ⟨p, hpm, rfl⟩ := ih _ (hdepth ▸ hlt) _ rfl hbase
          exact ⟨p, (W.val p).upper (treeParent_covBy W hIic k hk).le hpm, rfl⟩
      · exact (mem_verifEqs_iff W σ k q).mp hlist
  exact main (nodeDepth W hIic k) k rfl

private lemma embedFun_mono (W : SFModel) (σ : ℕ → ArithEq)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) {k₁ k₂ : W.carrier} (h : k₁ ≤ k₂) :
    embedFun W σ hIic k₁ ≤ embedFun W σ hIic k₂ := by
  have main : ∀ n : ℕ, ∀ k₂ : W.carrier, nodeDepth W hIic k₂ = n →
      k₁ ≤ k₂ → embedFun W σ hIic k₁ ≤ embedFun W σ hIic k₂ := by
    intro n; induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro k₂ hdepth hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · have hk₂ : k₂ ≠ W.root := (lt_of_le_of_lt (W.root_le k₁) hlt).ne'
        have hm := le_treeParent_of_lt W hIic hk₂ hlt
        have hdm := nodeDepth_lt_of_lt W hIic (treeParent_covBy W hIic k₂ hk₂).lt
        exact (ih _ (hdepth ▸ hdm) _ rfl hm).trans (embedFun_parent_lt W σ hIic hk₂).le
  exact main (nodeDepth W hIic k₂) k₂ rfl h

private lemma embedFun_strictMono (W : SFModel) (σ : ℕ → ArithEq)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) {k₁ k₂ : W.carrier} (h : k₁ < k₂) :
    embedFun W σ hIic k₁ < embedFun W σ hIic k₂ := by
  have hk₂ : k₂ ≠ W.root := (lt_of_le_of_lt (W.root_le k₁) h).ne'
  exact lt_of_le_of_lt (embedFun_mono W σ hIic (le_treeParent_of_lt W hIic hk₂ h))
    (embedFun_parent_lt W σ hIic hk₂)

private lemma exists_fork_children (W : SFModel) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    {k₁ k₂ : W.carrier} (h12 : ¬ k₁ ≤ k₂) (h21 : ¬ k₂ ≤ k₁) :
    ∃ m c₁ c₂ : W.carrier, CovBy m c₁ ∧ CovBy m c₂ ∧ c₁ ≠ c₂ ∧ c₁ ≤ k₁ ∧ c₂ ≤ k₂ := by
  classical
  let common := (hIic k₁).toFinset.filter (· ≤ k₂)
  obtain ⟨m, hm, hmmax⟩ := common.finite_toSet.exists_maximal
    ⟨W.root, by simp [common, W.root_le k₁, W.root_le k₂]⟩
  simp only [common, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_Iic] at hm
  have hall : ∀ z : W.carrier, z ≤ k₁ → z ≤ k₂ → z ≤ m := fun z hz₁ hz₂ ↦
    (W.tree_like hz₁ hm.1).elim id fun hmz ↦ hmmax (by simp [common, hz₁, hz₂]) hmz
  let above₁ := (hIic k₁).toFinset.filter (m < ·)
  let above₂ := (hIic k₂).toFinset.filter (m < ·)
  obtain ⟨c₁, hc₁, hc₁min⟩ := above₁.finite_toSet.exists_minimal
    ⟨k₁, by simp [above₁, lt_of_le_of_ne hm.1 fun he ↦ h12 (he ▸ hm.2)]⟩
  obtain ⟨c₂, hc₂, hc₂min⟩ := above₂.finite_toSet.exists_minimal
    ⟨k₂, by simp [above₂, lt_of_le_of_ne hm.2 fun he ↦ h21 (he ▸ hm.1)]⟩
  simp only [above₁, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_Iic] at hc₁
  simp only [above₂, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset, Set.mem_Iic] at hc₂
  exact ⟨m, c₁, c₂,
    ⟨hc₁.2, fun z hmz hzc ↦
      (not_le_of_gt hzc) (hc₁min (by simp [above₁, hzc.le.trans hc₁.1, hmz]) hzc.le)⟩,
    ⟨hc₂.2, fun z hmz hzc ↦
      (not_le_of_gt hzc) (hc₂min (by simp [above₂, hzc.le.trans hc₂.1, hmz]) hzc.le)⟩,
    fun heq ↦ (not_le_of_gt hc₁.2) (hall c₁ hc₁.1 (heq ▸ hc₂.1)), hc₁.1, hc₂.1⟩

private lemma embedFun_le_imp (W : SFModel) (σ : ℕ → ArithEq)
    (hIic : ∀ k : W.carrier, (Set.Iic k).Finite) {k₁ k₂ : W.carrier}
    (h : embedFun W σ hIic k₁ ≤ embedFun W σ hIic k₂) : k₁ ≤ k₂ := by
  by_contra hnot
  by_cases h21 : k₂ ≤ k₁
  · have hlt : k₂ < k₁ := lt_of_le_of_ne h21 fun h' ↦ hnot h'.symm.le
    exact (not_le_of_gt (embedFun_strictMono W σ hIic hlt)) h
  · obtain ⟨m, c₁, c₂, hmc₁, hmc₂, hne, hc₁k₁, hc₂k₂⟩ := exists_fork_children W hIic hnot h21
    have hf₁ : fanChild (embedFun W σ hIic m) (childrenFinset W m).card (childIdx W hmc₁) ≤
        embedFun W σ hIic k₂ :=
      (fanChild_le_embedFun_of_covBy W σ hIic hmc₁).trans ((embedFun_mono W σ hIic hc₁k₁).trans h)
    have hf₂ : fanChild (embedFun W σ hIic m) (childrenFinset W m).card (childIdx W hmc₂) ≤
        embedFun W σ hIic k₂ :=
      (fanChild_le_embedFun_of_covBy W σ hIic hmc₂).trans (embedFun_mono W σ hIic hc₂k₂)
    rcases (SInftyNode.isChain_Iic (embedFun W σ hIic k₂)).total hf₁ hf₂ with hle | hle
    · exact fanChild_incomparable (embedFun W σ hIic m) (childrenFinset W m).card
        (childIdx_ne hmc₁ hmc₂ hne) hle
    · exact fanChild_incomparable (embedFun W σ hIic m) (childrenFinset W m).card
        (childIdx_ne hmc₂ hmc₁ hne.symm) hle

/-- Every `SFModel` whose principal down-sets are finite embeds order-isomorphically into $S_\infty$
while matching a faithful substitution $\sigma$ that is injective on `W`-assertible variables. -/
theorem exists_orderEmbedding_sInfty {W : SFModel} {σ : ℕ → ArithEq}
    (hσ : IsFaithful W σ) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    (hinj : Set.InjOn σ {p : ℕ | W.Assertible (.var p)}) :
    ∃ f : W.carrier ↪o SInftyNode, ∀ p k, k ∈ W.val p ↔ σ p ∈ (f k).eSet := by
  refine ⟨⟨⟨embedFun W σ hIic, fun k₁ k₂ heq ↦
    le_antisymm (embedFun_le_imp W σ hIic heq.le) (embedFun_le_imp W σ hIic heq.symm.le)⟩,
    fun {k₁ k₂} ↦ ⟨embedFun_le_imp W σ hIic, embedFun_mono W σ hIic⟩⟩, fun p k ↦ ?_⟩
  refine ⟨mem_eSet_embedFun W hσ hIic p k, fun h ↦ ?_⟩
  obtain ⟨q, hqk, hsq⟩ := mem_eSet_embedFun_imp W σ hIic k (σ p) h
  exact (hinj ((hσ p).mpr ⟨embedFun W σ hIic k, h⟩) ⟨k, hqk⟩ hsq.symm) ▸ hqk

/-- Existence of an order-embedding $f_\sigma : W \hookrightarrow S_\infty$ preserving forcing for
all formulas under finite principal down-sets and injectivity on `W`-assertible variables. -/
theorem IsFaithful.exists_orderEmbedding_forces_iff {W : SFModel} {σ : ℕ → ArithEq}
    (hσ : IsFaithful W σ) (hIic : ∀ k : W.carrier, (Set.Iic k).Finite)
    (hinj : Set.InjOn σ {p : ℕ | W.Assertible (.var p)}) :
    ∃ f : W.carrier ↪o SInftyNode, ∀ k A, W.Forces k A ↔ (f k).Forces (ClForm.subst σ A) :=
  let ⟨f, hf⟩ := exists_orderEmbedding_sInfty hσ hIic hinj
  ⟨f, hσ.forces_iff_forces_subst_of_orderEmbedding f hf⟩

/-! ### Copy Models of $\mathcal{S}_{\mathrm{fin}}$ and $S_\infty$ in $\mathcal{W}$ -/

namespace SInftyNode

/-- $S_\infty$ is a forest poset (any two ancestors of a common node are comparable). -/
theorem isForestPoset : Order.IsForestPoset SInftyNode :=
  Order.isForestPoset_iff_forall_isChain_Iic.mpr isChain_Iic

/-- Every chain (branch) in $S_\infty$ is countable. -/
theorem branch_countable (B : Set SInftyNode) (hB : IsChain (· ≤ ·) B) : B.Countable := by
  have hinj : Function.Injective (fun x : B ↦ x.1.steps.length) := by
    intro x y hlen
    rcases hB.total x.2 y.2 with hxy | hyx
    · exact Subtype.ext (SInftyNode.ext ((le_iff.mp hxy).eq_of_length_le hlen.symm.le))
    · exact Subtype.ext (SInftyNode.ext ((le_iff.mp hyx).eq_of_length_le hlen.le)).symm
  exact Set.countable_coe_iff.mp hinj.countable

end SInftyNode

namespace SFModel

/-- Copy model $W_S \in \mathcal{W}$ of a finite arithmetic model `S : SFinModel` under a
substitution $\sigma$ satisfying the finite verification preimage condition. -/
def copyOfSFin (S : SFinModel) (σ : ℕ → ArithEq)
    (hfin : ∀ t ∈ S.nodes, {p : ℕ | σ p ∈ t.eSet}.Finite) : SFModel where
  carrier := S.nodes; root := ⟨S.root, S.root_mem⟩; root_le t := S.root_le t.1 t.2
  tree_like := SInftyNode.isForestPoset.subtype (· ∈ S.nodes)
  finite_branching _ := Set.toFinite _; branch_countable B _ := B.to_countable
  val p := ⟨{t : S.nodes | σ p ∈ t.1.eSet}, fun _ _ hle ht ↦ SInftyNode.eSet_mono hle ht⟩
  finite_verif t := hfin t.1 t.2
  atomic_prevalent p := fun ⟨t, ht⟩ l ↦
    let ⟨s', hs', hle, hmem⟩ := S.atomic_prevalent (σ p) ⟨t.1, t.2, ht⟩ l.1 l.2
    ⟨⟨s', hs'⟩, hle, hmem⟩

@[simp, grind =] lemma copyOfSFin_carrier (S : SFinModel) (σ : ℕ → ArithEq)
    (hfin : ∀ t ∈ S.nodes, {p : ℕ | σ p ∈ t.eSet}.Finite) :
    (copyOfSFin S σ hfin).carrier = S.nodes := rfl
@[simp, grind =] lemma copyOfSFin_root (S : SFinModel) (σ : ℕ → ArithEq)
    (hfin : ∀ t ∈ S.nodes, {p : ℕ | σ p ∈ t.eSet}.Finite) :
    (copyOfSFin S σ hfin).root = ⟨S.root, S.root_mem⟩ := rfl
/-- For $S \in \mathcal{S}_{\mathrm{fin}}$, forcing in `copyOfSFin S σ hfin` matches forcing of
the substituted formula in `S`. -/
theorem forces_copyOfSFin_iff (S : SFinModel) (σ : ℕ → ArithEq)
    (hfin : ∀ t ∈ S.nodes, {p : ℕ | σ p ∈ t.eSet}.Finite) (t : S.nodes) (A : SFForm) :
    (copyOfSFin S σ hfin).Forces t A ↔ S.Forces t.1 (ClForm.subst σ A) := by
  induction A generalizing t with
  | var _ | bot => rfl
  | and A B ihA ihB => exact and_congr (ihA t) (ihB t)
  | or A B ihA ihB => exact or_congr (ihA t) (ihB t)
  | imp A B ihA ihB =>
    refine ⟨fun h t' ht' hlt hAt' ↦ ?_, fun h t' hlt hAt' ↦ ?_⟩
    · obtain ⟨t'', ht'', hBt''⟩ := h ⟨t', ht'⟩ hlt ((ihA ⟨t', ht'⟩).mpr hAt')
      exact ⟨t''.1, t''.2, ht'', (ihB t'').mp hBt''⟩
    · obtain ⟨t'', ht'', hlt'', hBt''⟩ := h t'.1 t'.2 hlt ((ihA t').mp hAt')
      exact ⟨⟨t'', ht''⟩, hlt'', (ihB ⟨t'', ht''⟩).mpr hBt''⟩

/-- Copy model $W_{S_\infty} \in \mathcal{W}$ of $S_\infty$ under a substitution $\sigma$
satisfying the finite verification preimage condition. -/
def copyOfSInfty (σ : ℕ → ArithEq)
    (hfin : ∀ t : SInftyNode, {p : ℕ | σ p ∈ t.eSet}.Finite) : SFModel where
  carrier := SInftyNode; root := (⊥ : SInftyNode); root_le _ := bot_le
  tree_like := SInftyNode.isForestPoset
  finite_branching t := Set.finite_coe_iff.mp (SInftyNode.instFiniteCovBy t)
  branch_countable := SInftyNode.branch_countable
  val p := ⟨{t : SInftyNode | σ p ∈ t.eSet}, fun _ _ hle ht ↦ SInftyNode.eSet_mono hle ht⟩
  finite_verif := hfin
  atomic_prevalent p := fun ⟨t, ht⟩ l ↦
    SInftyNode.prevalent_of_assertible (A := .var (σ p)) ⟨t, ht⟩ l

@[simp, grind =] lemma copyOfSInfty_carrier (σ : ℕ → ArithEq)
    (hfin : ∀ t : SInftyNode, {p : ℕ | σ p ∈ t.eSet}.Finite) :
    (copyOfSInfty σ hfin).carrier = SInftyNode := rfl
@[simp, grind =] lemma copyOfSInfty_root (σ : ℕ → ArithEq)
    (hfin : ∀ t : SInftyNode, {p : ℕ | σ p ∈ t.eSet}.Finite) :
    (copyOfSInfty σ hfin).root = (⊥ : SInftyNode) := rfl
/-- For $S_\infty$, forcing in `copyOfSInfty σ hfin` matches forcing of the substituted formula in
$S_\infty$. -/
theorem forces_copyOfSInfty_iff (σ : ℕ → ArithEq)
    (hfin : ∀ t : SInftyNode, {p : ℕ | σ p ∈ t.eSet}.Finite) (t : SInftyNode) (A : SFForm) :
    (copyOfSInfty σ hfin).Forces t A ↔ t.Forces (ClForm.subst σ A) := by
  induction A generalizing t with
  | var _ | bot => rfl
  | and A B ihA ihB => exact and_congr (ihA t) (ihB t)
  | or A B ihA ihB => exact or_congr (ihA t) (ihB t)
  | imp A B ihA ihB =>
    refine ⟨fun h t' hlt hAt' ↦ ?_, fun h t' hlt hAt' ↦ ?_⟩
    · obtain ⟨t'', ht'', hBt''⟩ := h t' hlt ((ihA t').mpr hAt')
      exact ⟨t'', ht'', (ihB t'').mp hBt''⟩
    · obtain ⟨t'', ht'', hBt''⟩ := h t' hlt ((ihA t').mp hAt')
      exact ⟨t'', ht'', (ihB t'').mpr hBt''⟩

end SFModel

end Papers.arxiv_2301_12070
