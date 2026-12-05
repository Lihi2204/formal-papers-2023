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
public import PaperLib.Order.Extension.ForestPoset
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2301_12070.Arithmetic
/-!
# Strict Finitistic Kripke Semantics
Formalization of Section 2.3 of Yamada (2023): strict finitistic Kripke models $\mathcal{W}$
(`SFModel`), forcing, validity, assertibility, prevalence, consequence, stability, inherited
semantic properties, and 2-node models $\mathcal{W}_2$ on `Bool` with counterexamples to excluded
middle and Modus Ponens.

## Main declarations

- `Papers.arxiv_2301_12070.SFModel`, `SFModel.Forces`, `SFModel.Valid`, `SFModel.Assertible`,
  `SFModel.Prevalent`, `SFModel.Conseq`, `SFModel.IsStable`, `SFModel.IsTwoNode`: strict
  finitistic Kripke models and their semantic notions.
- `Papers.arxiv_2301_12070.SFValid`, `SFAssertible`, `SFConseq`, `SFTwoValid`, `SFTwoConseq`:
  class-level validity, assertibility, consequence, and $\mathcal{W}_2$ counterparts.
- `Papers.arxiv_2301_12070.SFModel.ofBoolValuation`, `SFModel.twoNodeVarZero`: 2-node models on
  `Bool` and counterexamples to LEM and MP (`SFModel.twoNodeVarZero_not_valid_em`,
  `SFModel.twoNodeVarZero_not_valid_mp`).

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - $\mathcal{W}$ and semantics: `SFModel`, `SFModel.Forces`, `SFModel.Forces.mono`,
    `SFModel.Valid`, `SFModel.Assertible`, `SFModel.Prevalent`, `SFModel.Conseq`,
    `SFModel.IsStable`, `SFValid`, `SFAssertible`, `SFConseq`, `SFModel.IsTwoNode`, `SFTwoValid`,
    `SFTwoConseq`, `SFModel.prevalent_of_assertible`, `SFModel.forces_neg_iff_not_assertible`,
    `SFModel.assertible_and_iff`, `SFModel.assertible_or_iff`, `SFModel.assertible_imp_iff`,
    `SFModel.valid_and_iff`, `SFModel.valid_or_iff`, `SFModel.valid_imp_iff`,
    `SFModel.valid_neg_or_neg_neg`, `SFModel.valid_dne`, `SFModel.valid_peirce`,
    `SFModel.isStable_of_isST`, `SFModel.twoNodeVarZero_not_valid_em`,
    `SFModel.twoNodeVarZero_not_valid_mp`.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

/-! ### Strict Finitistic Kripke Models and Forcing -/

/-- A strict finitistic Kripke model $\langle K, \le, v \rangle \in \mathcal{W}$: a nonempty rooted
finitely branching forest poset with countable chains, equipped with an upward-closed valuation
satisfying finite verification and atomic prevalence. -/
structure SFModel : Type 1 where
  /-- Underlying set of worlds $K$. -/
  carrier : Type
  /-- Partial order $\le$ on worlds. -/
  [partialOrder : PartialOrder carrier]
  /-- Root node $r \in K$. -/
  root : carrier
  /-- Every node lies above the root $r$. -/
  root_le : ∀ k : carrier, root ≤ k
  /-- Frame tree-like property: any two nodes sharing an upper bound are comparable. -/
  tree_like : Order.IsForestPoset carrier
  /-- Every node has only finitely many direct successors. -/
  finite_branching : ∀ k : carrier, {k' : carrier | CovBy k k'}.Finite
  /-- Every chain (branch) in the frame is at most countable. -/
  branch_countable : ∀ B : Set carrier, IsChain (· ≤ ·) B → B.Countable
  /-- Persistent propositional valuation $v : \mathbb{N} \to \mathcal{U}(K)$. -/
  val : ℕ → UpperSet carrier
  /-- Finite verification condition: each node verifies at most finitely many variables. -/
  finite_verif : ∀ k : carrier, {p : ℕ | k ∈ val p}.Finite
  /-- Atomic prevalence: any verified variable is eventually verified above every node. -/
  atomic_prevalent :
    ∀ p : ℕ, (∃ k : carrier, k ∈ val p) → ∀ l : carrier, ∃ l' ≥ l, l' ∈ val p

/-- Partial order instance on the carrier of an `SFModel`. -/
instance (W : SFModel) : PartialOrder W.carrier := W.partialOrder

namespace SFModel

/-- Strict finitistic Kripke forcing relation $k \models_W A$ on an `SFModel`. -/
def Forces (W : SFModel) (k : W.carrier) : SFForm → Prop
  | .var p => k ∈ W.val p
  | .bot => False
  | .and A B => W.Forces k A ∧ W.Forces k B
  | .or A B => W.Forces k A ∨ W.Forces k B
  | .imp A B => ∀ k' ≥ k, W.Forces k' A → ∃ k'' ≥ k', W.Forces k'' B

/-- Definitional unfolding of `SFModel.Forces`. -/
lemma forces_def (W : SFModel) (k : W.carrier) (A : SFForm) :
    W.Forces k A = match A with
      | .var p => k ∈ W.val p | .bot => False
      | .and B C => W.Forces k B ∧ W.Forces k C | .or B C => W.Forces k B ∨ W.Forces k C
      | .imp B C => ∀ k' ≥ k, W.Forces k' B → ∃ k'' ≥ k', W.Forces k'' C := by cases A <;> rfl

@[simp, grind =] lemma forces_var (W : SFModel) (k : W.carrier) (p : ℕ) :
    W.Forces k (.var p) ↔ k ∈ W.val p := Iff.rfl
@[simp, grind =] lemma forces_bot (W : SFModel) (k : W.carrier) :
    W.Forces k .bot ↔ False := Iff.rfl
@[simp, grind =] lemma forces_and (W : SFModel) (k : W.carrier) (A B : SFForm) :
    W.Forces k (A.and B) ↔ W.Forces k A ∧ W.Forces k B := Iff.rfl
@[simp, grind =] lemma forces_or (W : SFModel) (k : W.carrier) (A B : SFForm) :
    W.Forces k (A.or B) ↔ W.Forces k A ∨ W.Forces k B := Iff.rfl
@[simp, grind =] lemma forces_imp (W : SFModel) (k : W.carrier) (A B : SFForm) :
    W.Forces k (A.imp B) ↔ ∀ k' ≥ k, W.Forces k' A → ∃ k'' ≥ k', W.Forces k'' B := Iff.rfl

/-- Syntactic verum `⊤` is forced at every node of every `SFModel`. -/
@[simp] theorem forces_top (W : SFModel) (k : W.carrier) : W.Forces k .top := by
  simp [IntFormula.top_def]

/-- Intuitionistic characterization of negation forcing in an `SFModel`. -/
theorem forces_neg_iff (W : SFModel) (k : W.carrier) (A : SFForm) :
    W.Forces k A.neg ↔ ∀ k' ≥ k, ¬ W.Forces k' A := by simp [IntFormula.neg_def]

/-- Persistence of forcing along $k \le k'$ in any `SFModel`. -/
theorem Forces.mono {W : SFModel} {k k' : W.carrier} {A : SFForm}
    (h : W.Forces k A) (hle : k ≤ k') : W.Forces k' A := by
  induction A with
  | var p => exact (W.val p).upper hle h
  | bot => simp at h
  | and _ _ ihA ihB => exact ⟨ihA h.1, ihB h.2⟩
  | or _ _ ihA ihB => exact h.elim (Or.inl ∘ ihA) (Or.inr ∘ ihB)
  | imp A B => exact fun l hl hA ↦ h l (hle.trans hl) hA

/-- Order-isomorphism invariance of forcing on `SFModel`s. -/
theorem forces_iff_of_orderIso {W₁ W₂ : SFModel} (e : W₁.carrier ≃o W₂.carrier)
    {A : SFForm} (hval : ∀ p ∈ varFinset A, ∀ k : W₁.carrier, k ∈ W₁.val p ↔ e k ∈ W₂.val p)
    (k : W₁.carrier) : W₁.Forces k A ↔ W₂.Forces (e k) A := by
  induction A generalizing k with
  | var p => exact hval p (by simp) k
  | bot => rfl
  | and A B ihA ihB =>
    exact and_congr (ihA (fun p hp ↦ hval p (Finset.mem_union_left _ hp)) k)
      (ihB (fun p hp ↦ hval p (Finset.mem_union_right _ hp)) k)
  | or A B ihA ihB =>
    exact or_congr (ihA (fun p hp ↦ hval p (Finset.mem_union_left _ hp)) k)
      (ihB (fun p hp ↦ hval p (Finset.mem_union_right _ hp)) k)
  | imp A B ihA ihB =>
    refine ⟨fun h k' hk' hAk' ↦ ?_, fun h k' hk' hAk' ↦ ?_⟩
    · obtain ⟨k'', hk'', hBk''⟩ := h (e.symm k') (e.le_symm_apply.mpr hk')
        ((ihA (fun p hp ↦ hval p (Finset.mem_union_left _ hp)) (e.symm k')).mpr
          (by simpa using hAk'))
      exact ⟨e k'', e.symm_apply_le.mp hk'',
        (ihB (fun p hp ↦ hval p (Finset.mem_union_right _ hp)) k'').mp hBk''⟩
    · obtain ⟨k'', hk'', hBk''⟩ := h (e k') (e.map_rel_iff.mpr hk')
        ((ihA (fun p hp ↦ hval p (Finset.mem_union_left _ hp)) k').mp hAk')
      exact ⟨e.symm k'', e.le_symm_apply.mpr hk'',
        (ihB (fun p hp ↦ hval p (Finset.mem_union_right _ hp)) (e.symm k'')).mpr
          (by simpa using hBk'')⟩

/-- Validity $\models_W^V A$ in `W : SFModel`. -/
def Valid (W : SFModel) (A : SFForm) : Prop := ∀ k : W.carrier, W.Forces k A
/-- Definitional unfolding of `SFModel.Valid`. -/
lemma valid_def (W : SFModel) (A : SFForm) : W.Valid A = ∀ k : W.carrier, W.Forces k A := rfl
lemma valid_iff {W : SFModel} {A : SFForm} : W.Valid A ↔ ∀ k : W.carrier, W.Forces k A := Iff.rfl
/-- Validity in `W : SFModel` is equivalent to forcing at the root `W.root`. -/
theorem valid_iff_root_forces (W : SFModel) {A : SFForm} : W.Valid A ↔ W.Forces W.root A :=
  ⟨fun h ↦ h W.root, fun h k ↦ h.mono (W.root_le k)⟩

/-- Assertibility $\models_W^A A$ in `W : SFModel`. -/
def Assertible (W : SFModel) (A : SFForm) : Prop := ∃ k : W.carrier, W.Forces k A
/-- Definitional unfolding of `SFModel.Assertible`. -/
lemma assertible_def (W : SFModel) (A : SFForm) :
    W.Assertible A = ∃ k : W.carrier, W.Forces k A := rfl
lemma assertible_iff {W : SFModel} {A : SFForm} :
    W.Assertible A ↔ ∃ k : W.carrier, W.Forces k A := Iff.rfl
/-- Every formula valid in `W` is assertible in `W`. -/
theorem Valid.assertible {W : SFModel} {A : SFForm} (h : W.Valid A) : W.Assertible A :=
  ⟨W.root, h W.root⟩

/-- Prevalence $\models_W^P A$ in `W : SFModel`. -/
def Prevalent (W : SFModel) (A : SFForm) : Prop := ∀ k : W.carrier, ∃ k' ≥ k, W.Forces k' A
/-- Definitional unfolding of `SFModel.Prevalent`. -/
lemma prevalent_def (W : SFModel) (A : SFForm) :
    W.Prevalent A = ∀ k : W.carrier, ∃ k' ≥ k, W.Forces k' A := rfl
lemma prevalent_iff {W : SFModel} {A : SFForm} :
    W.Prevalent A ↔ ∀ k : W.carrier, ∃ k' ≥ k, W.Forces k' A := Iff.rfl
/-- Every prevalent formula in `W` is assertible in `W`. -/
theorem Prevalent.assertible {W : SFModel} {A : SFForm} (h : W.Prevalent A) : W.Assertible A :=
  let ⟨k', _, hk'⟩ := h W.root; ⟨k', hk'⟩

/-- Finite semantic consequence $\Gamma \models_W^V \Delta$ in `W : SFModel`. -/
def Conseq (W : SFModel) (Γ Δ : Finset SFForm) : Prop :=
  ∀ k : W.carrier, (∀ A ∈ Γ, W.Forces k A) → ∃ B ∈ Δ, W.Forces k B
/-- Definitional unfolding of `SFModel.Conseq`. -/
lemma conseq_def (W : SFModel) (Γ Δ : Finset SFForm) :
    W.Conseq Γ Δ = ∀ k : W.carrier, (∀ A ∈ Γ, W.Forces k A) → ∃ B ∈ Δ, W.Forces k B := rfl
lemma conseq_iff {W : SFModel} {Γ Δ : Finset SFForm} :
    W.Conseq Γ Δ ↔ ∀ k : W.carrier, (∀ A ∈ Γ, W.Forces k A) → ∃ B ∈ Δ, W.Forces k B := Iff.rfl
theorem valid_iff_empty_conseq_singleton {W : SFModel} {A : SFForm} :
    W.Valid A ↔ W.Conseq ∅ {A} := by simp [Valid, Conseq]

/-- Stability in `W : SFModel`: $\neg\neg A \models_W^V A$. -/
def IsStable (W : SFModel) (A : SFForm) : Prop := W.Conseq {A.neg.neg} {A}
/-- Definitional unfolding of `SFModel.IsStable`. -/
lemma isStable_def (W : SFModel) (A : SFForm) : W.IsStable A = W.Conseq {A.neg.neg} {A} := rfl
theorem isStable_iff {W : SFModel} {A : SFForm} :
    W.IsStable A ↔ ∀ k : W.carrier, W.Forces k A.neg.neg → W.Forces k A := by
  simp [IsStable, Conseq]

/-- Predicate characterizing 2-node strict finitistic models ($\mathcal{W}_2$). -/
def IsTwoNode (W : SFModel) : Prop := Nat.card W.carrier = 2
/-- Definitional unfolding of `SFModel.IsTwoNode`. -/
lemma isTwoNode_def (W : SFModel) : W.IsTwoNode = (Nat.card W.carrier = 2) := rfl
lemma isTwoNode_iff {W : SFModel} : W.IsTwoNode ↔ Nat.card W.carrier = 2 := Iff.rfl

end SFModel

/-- Validity $\models_{\mathcal{W}}^V A$ across all strict finitistic models. -/
def SFValid (A : SFForm) : Prop := ∀ W : SFModel, W.Valid A
/-- Definitional unfolding of `SFValid`. -/
lemma sfValid_def (A : SFForm) : SFValid A = ∀ W : SFModel, W.Valid A := rfl
lemma sfValid_iff {A : SFForm} : SFValid A ↔ ∀ W : SFModel, W.Valid A := Iff.rfl

/-- Assertibility $\models_{\mathcal{W}}^A A$ across all strict finitistic models. -/
def SFAssertible (A : SFForm) : Prop := ∀ W : SFModel, W.Assertible A
/-- Definitional unfolding of `SFAssertible`. -/
lemma sfAssertible_def (A : SFForm) : SFAssertible A = ∀ W : SFModel, W.Assertible A := rfl
lemma sfAssertible_iff {A : SFForm} : SFAssertible A ↔ ∀ W : SFModel, W.Assertible A := Iff.rfl

/-- Semantic consequence $\Gamma \models_{\mathcal{W}}^V \Delta$ across $\mathcal{W}$. -/
def SFConseq (Γ Δ : Finset SFForm) : Prop := ∀ W : SFModel, W.Conseq Γ Δ
/-- Definitional unfolding of `SFConseq`. -/
lemma sfConseq_def (Γ Δ : Finset SFForm) : SFConseq Γ Δ = ∀ W : SFModel, W.Conseq Γ Δ := rfl
lemma sfConseq_iff {Γ Δ : Finset SFForm} : SFConseq Γ Δ ↔ ∀ W : SFModel, W.Conseq Γ Δ := Iff.rfl
theorem sfValid_iff_empty_sfConseq_singleton {A : SFForm} :
    SFValid A ↔ SFConseq ∅ {A} :=
  ⟨fun h W ↦ SFModel.valid_iff_empty_conseq_singleton.mp (h W),
   fun h W ↦ SFModel.valid_iff_empty_conseq_singleton.mpr (h W)⟩

/-- Validity $\models_{\mathcal{W}_2}^V A$ across all 2-node strict finitistic models. -/
def SFTwoValid (A : SFForm) : Prop := ∀ W : SFModel, W.IsTwoNode → W.Valid A
/-- Definitional unfolding of `SFTwoValid`. -/
lemma sfTwoValid_def (A : SFForm) : SFTwoValid A = ∀ W : SFModel, W.IsTwoNode → W.Valid A := rfl
lemma sfTwoValid_iff {A : SFForm} :
    SFTwoValid A ↔ ∀ W : SFModel, W.IsTwoNode → W.Valid A := Iff.rfl

/-- Semantic consequence $\Gamma \models_{\mathcal{W}_2}^V \Delta$ across $\mathcal{W}_2$. -/
def SFTwoConseq (Γ Δ : Finset SFForm) : Prop := ∀ W : SFModel, W.IsTwoNode → W.Conseq Γ Δ
/-- Definitional unfolding of `SFTwoConseq`. -/
lemma sfTwoConseq_def (Γ Δ : Finset SFForm) :
    SFTwoConseq Γ Δ = ∀ W : SFModel, W.IsTwoNode → W.Conseq Γ Δ := rfl
lemma sfTwoConseq_iff {Γ Δ : Finset SFForm} :
    SFTwoConseq Γ Δ ↔ ∀ W : SFModel, W.IsTwoNode → W.Conseq Γ Δ := Iff.rfl

/-! ### Inherited Semantic Properties on `SFModel` -/

namespace SFModel

/-- Full prevalence property in $\mathcal{W}$: every assertible formula is prevalent. -/
theorem prevalent_of_assertible {W : SFModel} {A : SFForm} (h : W.Assertible A) :
    W.Prevalent A := by
  induction A with
  | var p => exact W.atomic_prevalent p h
  | bot => rcases h with ⟨_, hbot⟩; simp at hbot
  | and A B ihA ihB =>
    rcases h with ⟨k, hkA, hkB⟩; intro l
    obtain ⟨l₁, hl₁, hAl₁⟩ := ihA ⟨k, hkA⟩ l
    obtain ⟨l₂, hl₂, hBl₂⟩ := ihB ⟨k, hkB⟩ l₁
    exact ⟨l₂, hl₁.trans hl₂, hAl₁.mono hl₂, hBl₂⟩
  | or A B ihA ihB =>
    rcases h with ⟨k, hk | hk⟩
    · intro l; obtain ⟨l', hl', hAl'⟩ := ihA ⟨k, hk⟩ l; exact ⟨l', hl', Or.inl hAl'⟩
    · intro l; obtain ⟨l', hl', hBl'⟩ := ihB ⟨k, hk⟩ l; exact ⟨l', hl', Or.inr hBl'⟩
  | imp A B ihA ihB =>
    rcases h with ⟨k, hk⟩
    by_cases hAssA : W.Assertible A
    · obtain ⟨k', hk', hAk'⟩ := ihA hAssA k; obtain ⟨k'', _, hBk''⟩ := hk k' hk' hAk'
      exact fun l ↦ ⟨l, le_rfl, fun l' _ _ ↦ ihB ⟨k'', hBk''⟩ l'⟩
    · exact fun l ↦ ⟨l, le_rfl, fun l' _ hAl' ↦ (hAssA ⟨l', hAl'⟩).elim⟩

theorem prevalent_iff_assertible {W : SFModel} {A : SFForm} :
    W.Prevalent A ↔ W.Assertible A := ⟨Prevalent.assertible, prevalent_of_assertible⟩

/-- Global behavior of negation in `W`: $k \models_W \neg A \iff \not\models_W^A A$. -/
theorem forces_neg_iff_not_assertible {W : SFModel} {k : W.carrier} {A : SFForm} :
    W.Forces k A.neg ↔ ¬ W.Assertible A := by
  rw [forces_neg_iff]
  refine ⟨fun h ⟨s, hs⟩ ↦ ?_, fun h k' _ hAk' ↦ h ⟨k', hAk'⟩⟩
  obtain ⟨k', hk', hAk'⟩ := prevalent_of_assertible ⟨s, hs⟩ k; exact h k' hk' hAk'

theorem valid_neg_iff_not_assertible {W : SFModel} {A : SFForm} :
    W.Valid A.neg ↔ ¬ W.Assertible A :=
  (valid_iff_root_forces W).trans forces_neg_iff_not_assertible

theorem assertible_neg_iff_not_assertible {W : SFModel} {A : SFForm} :
    W.Assertible A.neg ↔ ¬ W.Assertible A :=
  ⟨fun ⟨_, h⟩ ↦ forces_neg_iff_not_assertible.mp h,
   fun h ↦ ⟨W.root, forces_neg_iff_not_assertible.mpr h⟩⟩

theorem forces_neg_neg_iff_assertible {W : SFModel} {k : W.carrier} {A : SFForm} :
    W.Forces k A.neg.neg ↔ W.Assertible A := by
  rw [forces_neg_iff_not_assertible, assertible_neg_iff_not_assertible, not_not]

theorem valid_neg_neg_iff_assertible {W : SFModel} {A : SFForm} :
    W.Valid A.neg.neg ↔ W.Assertible A :=
  (valid_iff_root_forces W).trans forces_neg_neg_iff_assertible

/-- Strict finitistic implication reduces to $\neg A \lor \neg\neg B$ at every node. -/
theorem forces_imp_iff_neg_or_neg_neg {W : SFModel} {k : W.carrier} {A B : SFForm} :
    W.Forces k (A.imp B) ↔ W.Forces k (A.neg.or B.neg.neg) := by
  rw [forces_or, forces_neg_iff_not_assertible, forces_neg_neg_iff_assertible, forces_imp]
  refine ⟨fun h ↦ ?_, fun h k' hk' hAk' ↦ ?_⟩
  · by_cases hA : W.Assertible A
    · obtain ⟨k', hk', hAk'⟩ := prevalent_of_assertible hA k
      obtain ⟨k'', _, hBk''⟩ := h k' hk' hAk'; exact Or.inr ⟨k'', hBk''⟩
    · exact Or.inl hA
  · rcases h with hNA | hAB
    · exact (hNA ⟨k', hAk'⟩).elim
    · exact prevalent_of_assertible hAB k'

theorem assertible_var_iff {W : SFModel} {p : ℕ} :
    W.Assertible (.var p) ↔ ∃ k : W.carrier, k ∈ W.val p := Iff.rfl

/-- Falsum `⊥` is never assertible in an `SFModel`. -/
theorem not_assertible_bot {W : SFModel} : ¬ W.Assertible .bot := fun ⟨_, h⟩ ↦ h

/-- Assertibility calculation for conjunction in an `SFModel`. -/
theorem assertible_and_iff {W : SFModel} {A B : SFForm} :
    W.Assertible (A.and B) ↔ W.Assertible A ∧ W.Assertible B := by
  refine ⟨fun ⟨k, hA, hB⟩ ↦ ⟨⟨k, hA⟩, ⟨k, hB⟩⟩, fun ⟨hA, hB⟩ ↦ ?_⟩
  obtain ⟨k₁, _, hAk₁⟩ := prevalent_of_assertible hA W.root
  obtain ⟨k₂, hk₂, hBk₂⟩ := prevalent_of_assertible hB k₁
  exact ⟨k₂, hAk₁.mono hk₂, hBk₂⟩

/-- Assertibility calculation for disjunction in an `SFModel`. -/
theorem assertible_or_iff {W : SFModel} {A B : SFForm} :
    W.Assertible (A.or B) ↔ W.Assertible A ∨ W.Assertible B :=
  ⟨fun ⟨k, h⟩ ↦ h.elim (fun hA ↦ Or.inl ⟨k, hA⟩) (fun hB ↦ Or.inr ⟨k, hB⟩),
   fun h ↦ h.elim (fun ⟨k, hA⟩ ↦ ⟨k, Or.inl hA⟩) (fun ⟨k, hB⟩ ↦ ⟨k, Or.inr hB⟩)⟩

/-- Assertibility calculation for implication in an `SFModel`. -/
theorem assertible_imp_iff {W : SFModel} {A B : SFForm} :
    W.Assertible (A.imp B) ↔ ¬ W.Assertible A ∨ W.Assertible B := by
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ⟨W.root, ?_⟩⟩
  · have h' := forces_imp_iff_neg_or_neg_neg.mp h
    rw [forces_or, forces_neg_iff_not_assertible, forces_neg_neg_iff_assertible] at h'; exact h'
  · rw [forces_imp_iff_neg_or_neg_neg, forces_or, forces_neg_iff_not_assertible,
      forces_neg_neg_iff_assertible]; exact h

theorem valid_var_iff_root_forces (W : SFModel) (p : ℕ) :
    W.Valid (.var p) ↔ W.Forces W.root (.var p) := valid_iff_root_forces W

/-- Falsum `⊥` is never valid in an `SFModel`. -/
theorem not_valid_bot (W : SFModel) : ¬ W.Valid .bot := fun h ↦ h W.root

/-- Validity calculation for conjunction in an `SFModel`. -/
theorem valid_and_iff {W : SFModel} {A B : SFForm} :
    W.Valid (A.and B) ↔ W.Valid A ∧ W.Valid B :=
  ⟨fun h ↦ ⟨fun k ↦ (h k).1, fun k ↦ (h k).2⟩, fun ⟨hA, hB⟩ k ↦ ⟨hA k, hB k⟩⟩

/-- Validity calculation for disjunction in an `SFModel`. -/
theorem valid_or_iff {W : SFModel} {A B : SFForm} :
    W.Valid (A.or B) ↔ W.Valid A ∨ W.Valid B := by simp [valid_iff_root_forces]

/-- Implication validity coincides with implication assertibility in an `SFModel`. -/
theorem valid_imp_iff_assertible {W : SFModel} {A B : SFForm} :
    W.Valid (A.imp B) ↔ W.Assertible (A.imp B) := by
  refine ⟨Valid.assertible, fun ⟨s, hs⟩ k ↦ ?_⟩
  rw [forces_imp_iff_neg_or_neg_neg] at hs ⊢
  simpa [forces_neg_iff_not_assertible, forces_neg_neg_iff_assertible] using hs

/-- Validity calculation for implication in an `SFModel`. -/
theorem valid_imp_iff {W : SFModel} {A B : SFForm} :
    W.Valid (A.imp B) ↔ ¬ W.Assertible A ∨ W.Assertible B :=
  valid_imp_iff_assertible.trans assertible_imp_iff

theorem valid_imp_iff_neg_or_neg_neg {W : SFModel} {A B : SFForm} :
    W.Valid (A.imp B) ↔ W.Valid (A.neg.or B.neg.neg) := by
  rw [valid_iff_root_forces, valid_iff_root_forces]; exact forces_imp_iff_neg_or_neg_neg

/-- Weak excluded middle $\neg A \lor \neg\neg A$ is valid in every `SFModel`. -/
theorem valid_neg_or_neg_neg (W : SFModel) (A : SFForm) : W.Valid (A.neg.or A.neg.neg) := by
  rw [valid_or_iff, valid_neg_iff_not_assertible, valid_neg_neg_iff_assertible]
  exact (Classical.em (W.Assertible A)).symm

/-- Double-negation elimination $\neg\neg A \to A$ is valid in every `SFModel`. -/
theorem valid_dne (W : SFModel) (A : SFForm) : W.Valid (A.neg.neg.imp A) := by
  rw [valid_imp_iff, assertible_neg_iff_not_assertible, assertible_neg_iff_not_assertible, not_not]
  exact (Classical.em (W.Assertible A)).symm

/-- Peirce's law $((A \to B) \to A) \to A$ is valid in every `SFModel`. -/
theorem valid_peirce (W : SFModel) (A B : SFForm) : W.Valid (((A.imp B).imp A).imp A) := by
  rw [valid_imp_iff, assertible_imp_iff, assertible_imp_iff]; tauto

/-- Weakened Modus Ponens in an `SFModel`: valid `B → A` and valid `B` yield assertible `A`. -/
theorem assertible_of_valid_imp {W : SFModel} {A B : SFForm}
    (hBA : W.Valid (B.imp A)) (hB : W.Valid B) : W.Assertible A :=
  (valid_imp_iff.mp hBA).elim (fun hNB ↦ (hNB hB.assertible).elim) id

/-- Modus Ponens holds in an `SFModel` when the conclusion `A` is stable. -/
theorem valid_of_valid_imp_of_isStable {W : SFModel} {A B : SFForm} (hS : W.IsStable A)
    (hBA : W.Valid (B.imp A)) (hB : W.Valid B) : W.Valid A :=
  fun k ↦ isStable_iff.mp hS k
    (forces_neg_neg_iff_assertible.mpr (assertible_of_valid_imp hBA hB))

theorem isStable_iff_assertible_imp_valid {W : SFModel} {A : SFForm} :
    W.IsStable A ↔ (W.Assertible A → W.Valid A) := by
  simp only [isStable_iff, forces_neg_neg_iff_assertible, Valid]
  exact ⟨fun h hA k ↦ h k hA, fun h k hA ↦ h hA k⟩

theorem isStable_iff_valid_em {W : SFModel} {A : SFForm} :
    W.IsStable A ↔ W.Valid (A.or A.neg) := by
  rw [isStable_iff_assertible_imp_valid, valid_or_iff, valid_neg_iff_not_assertible,
    imp_iff_not_or, or_comm]

/-- Every formula in $\mathrm{ST}$ is stable in every `SFModel`. -/
theorem isStable_of_isST {W : SFModel} {A : SFForm} (h : IsST A) : W.IsStable A := by
  rw [isStable_iff_assertible_imp_valid]
  induction h with
  | bot => intro hbot; exact (not_assertible_bot hbot).elim
  | imp _ _ => exact valid_imp_iff_assertible.mpr
  | @and B C _ _ ihB ihC =>
    intro hBC; obtain ⟨hB, hC⟩ := assertible_and_iff.mp hBC
    exact valid_and_iff.mpr ⟨ihB hB, ihC hC⟩
  | @or B C _ _ ihB ihC =>
    intro hBC; rcases assertible_or_iff.mp hBC with hB | hC
    · exact valid_or_iff.mpr (Or.inl (ihB hB))
    · exact valid_or_iff.mpr (Or.inr (ihC hC))

end SFModel

/-! ### Concrete Two-Node Constructions on `Bool` -/

namespace SFModel

/-- Construct a 2-node strict finitistic model on `Bool` (`false < true`) from an upper-set
valuation satisfying finite verification and atomic prevalence. -/
def ofBoolValuation (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
    (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p :=
      fun _ ⟨b, hb⟩ ↦ (v _).upper (Bool.le_true b) hb) : SFModel where
  carrier := Bool; root := false; root_le := Bool.false_le
  tree_like := Order.IsForestPoset.of_linearOrder Bool
  finite_branching _ := Set.toFinite _; branch_countable B _ := B.to_countable
  val := v; finite_verif := hfin
  atomic_prevalent p hp l := ⟨true, Bool.le_true l, hprev p hp⟩

@[simp, grind =] lemma ofBoolValuation_carrier (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
    (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p) :
    (ofBoolValuation v hfin hprev).carrier = Bool := rfl

@[simp, grind =] lemma ofBoolValuation_root (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
    (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p) :
    (ofBoolValuation v hfin hprev).root = false := rfl

@[simp, grind =] lemma ofBoolValuation_val (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
    (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p) :
    (ofBoolValuation v hfin hprev).val = v := rfl

/-- Every `ofBoolValuation` model has cardinality `2` (`IsTwoNode`). -/
theorem isTwoNode_ofBoolValuation (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
    (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p) :
    (ofBoolValuation v hfin hprev).IsTwoNode := by simp [IsTwoNode]

theorem ofBoolValuation_assertible_iff (v : ℕ → UpperSet Bool)
    (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
    (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p) (A : SFForm) :
    (ofBoolValuation v hfin hprev).Assertible A ↔ (ofBoolValuation v hfin hprev).Forces true A :=
  ⟨fun ⟨b, hb⟩ ↦ hb.mono (Bool.le_true b), fun h ↦ ⟨true, h⟩⟩

/-- Concrete non-degenerate 2-node witness on `Bool` where variable `0` is verified only at
`true` and every `n + 1` is unverified (`⊤ : UpperSet Bool`). -/
def twoNodeVarZero : SFModel :=
  ofBoolValuation (fun p ↦ if p = 0 then UpperSet.Ici true else ⊤)
    (fun b ↦ (Set.finite_singleton 0).subset fun p hp ↦ by
      by_cases hp0 : p = 0
      · exact hp0
      · exfalso; apply UpperSet.notMem_top (a := b); simp [hp0] at hp)
    (fun p ⟨b, hb⟩ ↦ by
      by_cases hp0 : p = 0
      · simp [hp0, UpperSet.mem_Ici_iff]
      · exfalso; apply UpperSet.notMem_top (a := b); simp [hp0] at hb)

/-- `twoNodeVarZero` is a 2-node model (`IsTwoNode`). -/
lemma twoNodeVarZero_isTwoNode : twoNodeVarZero.IsTwoNode := isTwoNode_ofBoolValuation _ _ _

/-- Variable `0` is not verified at the root `false` of `twoNodeVarZero`. -/
lemma false_notMem_twoNodeVarZero_val_zero : false ∉ twoNodeVarZero.val 0 := by
  simp only [twoNodeVarZero, ofBoolValuation_val, ↓reduceIte]
  exact UpperSet.mem_Ici_iff.not.mpr (by decide)

/-- Variable `0` is verified at node `true` of `twoNodeVarZero`. -/
lemma true_mem_twoNodeVarZero_val_zero : true ∈ twoNodeVarZero.val 0 := by
  simp only [twoNodeVarZero, ofBoolValuation_val, ↓reduceIte]
  exact UpperSet.mem_Ici_iff.mpr le_rfl

/-- Failure of the law of excluded middle in `twoNodeVarZero` at variable `0`. -/
theorem twoNodeVarZero_not_valid_em :
    ¬ twoNodeVarZero.Valid ((IntFormula.var 0).or (IntFormula.var 0).neg) := by
  rw [valid_or_iff, valid_neg_iff_not_assertible, valid_var_iff_root_forces]
  rintro (hr | hna)
  · exact false_notMem_twoNodeVarZero_val_zero hr
  · exact hna ⟨true, true_mem_twoNodeVarZero_val_zero⟩

/-- Failure of Modus Ponens in `twoNodeVarZero` with `A = var 0` and `B = A → A`. -/
theorem twoNodeVarZero_not_valid_mp :
    let A : SFForm := .var 0
    let B : SFForm := A.imp A
    twoNodeVarZero.Valid (B.imp A) ∧ twoNodeVarZero.Valid B ∧ ¬ twoNodeVarZero.Valid A := by
  intro A B
  refine ⟨?_, ?_, ?_⟩
  · rw [valid_imp_iff]; exact Or.inr ⟨true, true_mem_twoNodeVarZero_val_zero⟩
  · rw [valid_imp_iff]; exact (Classical.em (twoNodeVarZero.Assertible A)).symm
  · rw [valid_var_iff_root_forces]; exact false_notMem_twoNodeVarZero_val_zero

/-- Failure of the law of excluded middle for class-level validity $\models_{\mathcal{W}}^V$. -/
theorem exists_not_sfValid_em : ∃ A : SFForm, ¬ SFValid (A.or A.neg) :=
  ⟨.var 0, fun h ↦ twoNodeVarZero_not_valid_em (h twoNodeVarZero)⟩

/-- Failure of Modus Ponens for class-level validity $\models_{\mathcal{W}}^V$. -/
theorem exists_not_sfValid_mp :
    ∃ A B : SFForm, SFValid (B.imp A) ∧ SFValid B ∧ ¬ SFValid A := by
  refine ⟨(IntFormula.var 0).or (IntFormula.var 0).neg, .top, fun W ↦ ?_,
    fun W k ↦ W.forces_top k, fun h ↦ twoNodeVarZero_not_valid_em (h twoNodeVarZero)⟩
  rw [valid_imp_iff, assertible_or_iff, assertible_neg_iff_not_assertible]
  exact Or.inr (Classical.em (W.Assertible (.var 0)))

/-- Every 2-node strict finitistic model is order-isomorphic to `Bool`. -/
noncomputable def IsTwoNode.orderIsoBool {W : SFModel} (h2 : W.IsTwoNode) :
    W.carrier ≃o Bool := by
  classical
  have hex : ∃ x : W.carrier, x ≠ W.root ∧ ∀ y : W.carrier, y = W.root ∨ y = x := by
    obtain ⟨x, hx, huniq⟩ := (Nat.card_eq_two_iff' W.root).mp h2
    exact ⟨x, hx, fun y ↦ if hy : y = W.root then Or.inl hy else Or.inr (huniq y hy)⟩
  let x₀ := hex.choose
  have hx₀ : x₀ ≠ W.root := hex.choose_spec.1
  have hcover : ∀ y : W.carrier, y = W.root ∨ y = x₀ := hex.choose_spec.2
  exact
    { toFun := fun y ↦ if y = W.root then false else true
      invFun := fun b ↦ if b then x₀ else W.root
      left_inv := fun y ↦ by rcases hcover y with rfl | rfl <;> simp [hx₀]
      right_inv := fun b ↦ by cases b <;> simp [hx₀]
      map_rel_iff' := fun {a b} ↦ by
        rcases hcover a with rfl | rfl <;> rcases hcover b with rfl | rfl
        · simp
        · simp [hx₀, W.root_le x₀]
        · dsimp; simp only [hx₀, ↓reduceIte]
          exact ⟨fun htf ↦ absurd htf (by decide),
            fun hle ↦ (hx₀ (le_antisymm hle (W.root_le x₀))).elim⟩
        · simp [hx₀] }

theorem twoNode_conseq_iff_ofBoolValuation {Γ Δ : Finset SFForm} :
    SFTwoConseq Γ Δ ↔
      ∀ (v : ℕ → UpperSet Bool) (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
        (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p),
        (ofBoolValuation v hfin hprev).Conseq Γ Δ := by
  refine ⟨fun h v hfin hprev ↦ h _ (isTwoNode_ofBoolValuation v hfin hprev), fun h W h2 ↦ ?_⟩
  let v : ℕ → UpperSet Bool := fun p ↦
    ⟨{b : Bool | h2.orderIsoBool.symm b ∈ W.val p},
      fun _ _ hle hb ↦ (W.val p).upper (h2.orderIsoBool.symm.monotone hle) hb⟩
  have hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite :=
    fun b ↦ W.finite_verif (h2.orderIsoBool.symm b)
  have hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p :=
    fun p ⟨b, hb⟩ ↦ (v p).upper (Bool.le_true b) hb
  let Wb := ofBoolValuation v hfin hprev; let e : W.carrier ≃o Wb.carrier := h2.orderIsoBool
  have hval : ∀ A : SFForm, ∀ p ∈ varFinset A, ∀ k : W.carrier, k ∈ W.val p ↔ e k ∈ Wb.val p :=
    fun _ p _ k ↦ by change k ∈ W.val p ↔ e.symm (e k) ∈ W.val p; rw [e.symm_apply_apply]
  intro k hk
  obtain ⟨B, hB, hFB⟩ := h v hfin hprev (e k) fun A hA ↦
    (forces_iff_of_orderIso e (hval A) k).mp (hk A hA)
  exact ⟨B, hB, (forces_iff_of_orderIso e (hval B) k).mpr hFB⟩

theorem twoNode_valid_iff_ofBoolValuation {A : SFForm} :
    SFTwoValid A ↔
      ∀ (v : ℕ → UpperSet Bool) (hfin : ∀ b : Bool, {p : ℕ | b ∈ v p}.Finite)
        (hprev : ∀ p : ℕ, (∃ b : Bool, b ∈ v p) → true ∈ v p),
        (ofBoolValuation v hfin hprev).Valid A := by
  simp only [SFTwoValid, valid_iff_empty_conseq_singleton]
  exact twoNode_conseq_iff_ofBoolValuation

end SFModel

end Papers.arxiv_2301_12070
