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
public import Papers.arxiv_2301_12070.KripkeEmbeddings
/-!
# Contractions and Equivalence of Strict Finitistic and Arithmetic Consequence
Formalization of model contraction, strong contraction, and the equivalence of semantic
consequence between $\mathcal{W}$, $\mathcal{W}_2$, and $\mathcal{S} = \{S_\infty\} \cup
\mathcal{S}_{\mathrm{fin}}$ in Section 2.3 of Yamada (2023).

## Main declarations

- `Papers.arxiv_2301_12070.SFModel.submodel`, `SFModel.forces_submodel_iff`: generated submodels
  $W_k \in \mathcal{W}$.
- `Papers.arxiv_2301_12070.SFModel.contract`, `SFModel.IsContractionNode`,
  `SFModel.assertible_iff_forces_contract`, `SFModel.valid_iff_root_forces_contract`: model
  contractions $W \vert k \in \mathcal{W}_2$.
- `Papers.arxiv_2301_12070.valid_iff_forall_twoNode_valid`,
  `Papers.arxiv_2301_12070.conseq_iff_forall_twoNode_conseq`: collapse of $\mathcal{W}$ to
  2-node models $\mathcal{W}_2$.
- `Papers.arxiv_2301_12070.conseq_iff_forall_subst_sInfty`,
  `Papers.arxiv_2301_12070.conseq_iff_forall_subst_sFin`,
  `Papers.arxiv_2301_12070.conseq_iff_forall_subst_sFin_and_sInfty`,
  `Papers.arxiv_2301_12070.valid_iff_forall_subst_sFin_and_sInfty`: equivalence of semantic
  consequence and validity between $\mathcal{W}$ and $\mathcal{S}$.

## Source correspondence

- `SF_Prop_26Dec2022.tex`:
  - `\label{proposition: Model contraction}`: `SFModel.contract`, `SFModel.IsContractionNode`,
    `SFModel.assertible_iff_forces_contract`, `SFModel.valid_iff_root_forces_contract`,
    `valid_iff_forall_twoNode_valid`.
  - `\label{proposition: Strong contraction}`: `SFModel.submodel`, `SFModel.forces_submodel_iff`,
    `conseq_iff_forall_twoNode_conseq`.
  - `\label{proposition: A copy model}` (equivalence corollaries):
    `conseq_iff_forall_subst_sInfty`, `conseq_iff_forall_subst_sFin`,
    `conseq_iff_forall_subst_sFin_and_sInfty`, `valid_iff_forall_subst_sFin_and_sInfty`.

## Formalization Notes

1. In copy models $W_S$, clipping a substitution $\sigma$
   outside the finite support of $\Gamma \cup \Delta$ ensures the finite verification preimage
   condition and recovers the equivalence with $\mathcal{S}$.
2. In $W \vert k$, setting the carrier to $\{r, k\}$ with $r <' k$ degenerates to one node when
   $k = r$. Realizing `SFModel.contract` on `Bool` (`false < true`) avoids this degeneracy.
-/

@[expose] public section

namespace Papers.arxiv_2301_12070

/-! ### Generated Submodels and Contractions to $\mathcal{W}_2$ -/

namespace SFModel

/-- Generated submodel $W_k \in \mathcal{W}$ rooted at $k \in W$. -/
def submodel (W : SFModel) (k : W.carrier) : SFModel where
  carrier := Set.Ici k; root := ⟨k, le_rfl⟩; root_le x := x.2
  tree_like := W.tree_like.subtype (fun x ↦ k ≤ x)
  finite_branching x := by
    refine Set.Finite.of_finite_image (f := Subtype.val) ((W.finite_branching x.1).subset ?_)
      Subtype.val_injective.injOn
    rintro y' ⟨y, hy, rfl⟩
    exact ⟨hy.lt, fun z hxz hzy ↦
      hy.2 (show x < ⟨z, x.2.trans hxz.le⟩ from hxz) (show ⟨z, x.2.trans hxz.le⟩ < y from hzy)⟩
  branch_countable B hB := Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn
    (W.branch_countable _ fun _ ⟨x, hx, hx'⟩ _ ⟨y, hy, hy'⟩ hne ↦ by
      subst hx' hy'; exact hB hx hy fun h ↦ hne (congrArg Subtype.val h))
  val p := ⟨{x : Set.Ici k | x.1 ∈ W.val p}, fun _ _ hle hx ↦ (W.val p).upper hle hx⟩
  finite_verif x := W.finite_verif x.1
  atomic_prevalent p := fun ⟨x, hx⟩ l ↦
    let ⟨l', hl', hpl'⟩ := W.atomic_prevalent p ⟨x.1, hx⟩ l.1
    ⟨⟨l', l.2.trans hl'⟩, hl', hpl'⟩

@[simp, grind =] lemma submodel_carrier (W : SFModel) (k : W.carrier) :
    (W.submodel k).carrier = ↥(Set.Ici k) := rfl
@[simp, grind =] lemma submodel_root (W : SFModel) (k : W.carrier) :
    (W.submodel k).root = (⟨k, le_rfl⟩ : Set.Ici k) := rfl

/-- Forcing in the generated submodel `W.submodel k` coincides with forcing in `W`. -/
theorem forces_submodel_iff (W : SFModel) (k : W.carrier) (l : Set.Ici k) (A : SFForm) :
    (W.submodel k).Forces l A ↔ W.Forces l.1 A := by
  induction A generalizing l with
  | var _ | bot => rfl
  | and _ _ ihA ihB => exact and_congr (ihA l) (ihB l)
  | or _ _ ihA ihB => exact or_congr (ihA l) (ihB l)
  | imp A B ihA ihB =>
    refine ⟨fun h l' hl' hAl' ↦ ?_, fun h l' hl' hAl' ↦ ?_⟩
    · obtain ⟨l'', hl'', hBl''⟩ := h ⟨l', l.2.trans hl'⟩ hl' ((ihA ⟨l', l.2.trans hl'⟩).mpr hAl')
      exact ⟨l''.1, hl'', (ihB l'').mp hBl''⟩
    · obtain ⟨l'', hl'', hBl''⟩ := h l'.1 hl' ((ihA l').mp hAl')
      exact ⟨⟨l'', l'.2.trans hl''⟩, hl'', (ihB ⟨l'', l'.2.trans hl''⟩).mpr hBl''⟩

/-- Contraction model $W \vert k \in \mathcal{W}_2$ on `Bool` (`false` matching `W.root`, `true`
matching `k`). -/
def contract (W : SFModel) (k : W.carrier) : SFModel :=
  let v : ℕ → UpperSet Bool := fun p ↦
    ⟨{b : Bool | if b then k ∈ W.val p else W.root ∈ W.val p}, fun a b hab ha ↦ by
      cases a <;> cases b <;> first
        | exact ha | exact (W.val p).upper (W.root_le k) ha | exact absurd hab (by decide)⟩
  ofBoolValuation v
    (fun b ↦ by cases b <;> [exact (W.finite_verif W.root).subset fun _ h ↦ h;
      exact (W.finite_verif k).subset fun _ h ↦ h])
    (fun p ⟨b, hb⟩ ↦ by cases b <;> exact (v p).upper (by decide) hb)

@[simp, grind =] lemma contract_carrier (W : SFModel) (k : W.carrier) :
    (W.contract k).carrier = Bool := rfl
@[simp, grind =] lemma contract_root (W : SFModel) (k : W.carrier) :
    (W.contract k).root = false := rfl
@[simp, grind =] lemma mem_contract_val_false (W : SFModel) (k : W.carrier) (p : ℕ) :
    false ∈ (W.contract k).val p ↔ W.root ∈ W.val p := Iff.rfl
@[simp, grind =] lemma mem_contract_val_true (W : SFModel) (k : W.carrier) (p : ℕ) :
    true ∈ (W.contract k).val p ↔ k ∈ W.val p := Iff.rfl

/-- `W.contract k` is unconditionally a 2-node strict finitistic model (`IsTwoNode`). -/
theorem isTwoNode_contract (W : SFModel) (k : W.carrier) : (W.contract k).IsTwoNode := by
  rw [isTwoNode_iff]; simp [contract]

/-- Contraction node predicate ($k \in K_A$): every assertible variable occurring in `A` is
already verified at `k`. -/
def IsContractionNode (W : SFModel) (A : SFForm) (k : W.carrier) : Prop :=
  ∀ p ∈ varFinset A, W.Assertible (.var p) → k ∈ W.val p

/-- Definitional unfolding of `SFModel.IsContractionNode`. -/
lemma isContractionNode_def (W : SFModel) (A : SFForm) (k : W.carrier) :
    W.IsContractionNode A k = ∀ p ∈ varFinset A, W.Assertible (.var p) → k ∈ W.val p := rfl
theorem isContractionNode_iff {W : SFModel} {A : SFForm} {k : W.carrier} :
    W.IsContractionNode A k ↔ ∀ p ∈ varFinset A, W.Assertible (.var p) → k ∈ W.val p := Iff.rfl

/-- Upward persistence of `W.IsContractionNode A` along `k ≤ k'`. -/
theorem IsContractionNode.mono {W : SFModel} {A : SFForm} {k k' : W.carrier}
    (hk : W.IsContractionNode A k) (hle : k ≤ k') : W.IsContractionNode A k' :=
  fun p hp hA ↦ (W.val p).upper hle (hk p hp hA)

/-- Any contraction node for `A.and B` is a contraction node for `A`. -/
theorem IsContractionNode.and_left {W : SFModel} {A B : SFForm} {k : W.carrier}
    (h : W.IsContractionNode (A.and B) k) : W.IsContractionNode A k :=
  fun p hp hA ↦ h p (Finset.mem_union_left _ hp) hA
/-- Any contraction node for `A.and B` is a contraction node for `B`. -/
theorem IsContractionNode.and_right {W : SFModel} {A B : SFForm} {k : W.carrier}
    (h : W.IsContractionNode (A.and B) k) : W.IsContractionNode B k :=
  fun p hp hA ↦ h p (Finset.mem_union_right _ hp) hA
/-- Any contraction node for `A.or B` is a contraction node for `A`. -/
theorem IsContractionNode.or_left {W : SFModel} {A B : SFForm} {k : W.carrier}
    (h : W.IsContractionNode (A.or B) k) : W.IsContractionNode A k :=
  fun p hp hA ↦ h p (Finset.mem_union_left _ hp) hA
/-- Any contraction node for `A.or B` is a contraction node for `B`. -/
theorem IsContractionNode.or_right {W : SFModel} {A B : SFForm} {k : W.carrier}
    (h : W.IsContractionNode (A.or B) k) : W.IsContractionNode B k :=
  fun p hp hA ↦ h p (Finset.mem_union_right _ hp) hA
/-- Any contraction node for `A.imp B` is a contraction node for `A`. -/
theorem IsContractionNode.imp_left {W : SFModel} {A B : SFForm} {k : W.carrier}
    (h : W.IsContractionNode (A.imp B) k) : W.IsContractionNode A k :=
  fun p hp hA ↦ h p (Finset.mem_union_left _ hp) hA
/-- Any contraction node for `A.imp B` is a contraction node for `B`. -/
theorem IsContractionNode.imp_right {W : SFModel} {A B : SFForm} {k : W.carrier}
    (h : W.IsContractionNode (A.imp B) k) : W.IsContractionNode B k :=
  fun p hp hA ↦ h p (Finset.mem_union_right _ hp) hA

/-- Above every node `k`, there exists a node verifying every `W`-assertible variable in `F`. -/
theorem exists_finset_contractionNode (W : SFModel) (F : Finset ℕ) (k : W.carrier) :
    ∃ k' ≥ k, ∀ p ∈ F, W.Assertible (.var p) → k' ∈ W.val p := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨k, le_rfl, fun _ h ↦ (Finset.notMem_empty _ h).elim⟩
  | @insert p s _ ih =>
    obtain ⟨k₁, hk₁, hs₁⟩ := ih
    by_cases hpA : W.Assertible (.var p)
    · obtain ⟨k₂, hk₂, hpk₂⟩ := W.atomic_prevalent p hpA k₁
      refine ⟨k₂, hk₁.trans hk₂, fun q hq hAq ↦ ?_⟩
      rcases Finset.mem_insert.mp hq with rfl | hqs
      · exact hpk₂
      · exact (W.val q).upper hk₂ (hs₁ q hqs hAq)
    · exact ⟨k₁, hk₁, fun q hq hAq ↦ (Finset.mem_insert.mp hq).elim
        (fun he ↦ (hpA (he ▸ hAq)).elim) (fun hqs ↦ hs₁ q hqs hAq)⟩

/-- Above every node `k`, there exists a contraction node $k' \in K_A$ for `A`. -/
theorem exists_contractionNode (W : SFModel) (A : SFForm) (k : W.carrier) :
    ∃ k' ≥ k, W.IsContractionNode A k' :=
  W.exists_finset_contractionNode (varFinset A) k

/-- For a contraction node $k \in K_A$, assertibility in `W` matches forcing at `true` in
`W.contract k`. -/
theorem assertible_iff_forces_contract {W : SFModel} {A : SFForm} {k : W.carrier}
    (hk : W.IsContractionNode A k) :
    W.Assertible A ↔ (W.contract k).Forces true A := by
  induction A with
  | var p => exact ⟨fun hA ↦ hk p (by simp) hA, fun hp ↦ ⟨k, hp⟩⟩
  | bot => exact ⟨not_assertible_bot, False.elim⟩
  | and A B ihA ihB =>
    rw [assertible_and_iff]; exact and_congr (ihA hk.and_left) (ihB hk.and_right)
  | or A B ihA ihB =>
    rw [assertible_or_iff]; exact or_congr (ihA hk.or_left) (ihB hk.or_right)
  | imp A B ihA ihB =>
    rw [assertible_imp_iff]
    change _ ↔ ∀ b : Bool, (true : Bool) ≤ b → (W.contract k).Forces b A →
      ∃ b' : Bool, b ≤ b' ∧ (W.contract k).Forces b' B
    refine ⟨fun h b hb hAb ↦ ?_, fun h ↦ ?_⟩
    · have hbeq : b = true := le_antisymm (Bool.le_true b) hb; subst b
      rcases h with hNA | hB
      · exact (hNA ((ihA hk.imp_left).mpr hAb)).elim
      · exact ⟨true, le_rfl, (ihB hk.imp_right).mp hB⟩
    · by_cases hA : W.Assertible A
      · obtain ⟨b', hb', hBb'⟩ := h true le_rfl ((ihA hk.imp_left).mp hA)
        have hbeq : b' = true := le_antisymm (Bool.le_true b') hb'; subst b'
        exact Or.inr ((ihB hk.imp_right).mpr hBb')
      · exact Or.inl hA

/-- For a contraction node $k \in K_A$, validity in `W` matches forcing at `false` in
`W.contract k`. -/
theorem valid_iff_root_forces_contract {W : SFModel} {A : SFForm} {k : W.carrier}
    (hk : W.IsContractionNode A k) :
    W.Valid A ↔ (W.contract k).Forces false A := by
  induction A with
  | var p => exact valid_var_iff_root_forces W p
  | bot => exact ⟨not_valid_bot W, False.elim⟩
  | and A B ihA ihB =>
    rw [valid_and_iff]; exact and_congr (ihA hk.and_left) (ihB hk.and_right)
  | or A B ihA ihB =>
    rw [valid_or_iff]; exact or_congr (ihA hk.or_left) (ihB hk.or_right)
  | imp A B _ _ =>
    rw [valid_imp_iff_assertible, assertible_iff_forces_contract hk]
    have h1 : (W.contract k).Forces true (A.imp B) ↔ (W.contract k).Assertible (A.imp B) :=
      ⟨fun h ↦ ⟨true, h⟩, fun ⟨b, hb⟩ ↦ hb.mono (Bool.le_true (b : Bool))⟩
    exact h1.trans (valid_imp_iff_assertible.symm.trans (valid_iff_root_forces (W.contract k)))

end SFModel

/-- Validity across $\mathcal{W}$ coincides with validity across $\mathcal{W}_2$. -/
theorem valid_iff_forall_twoNode_valid {A : SFForm} : SFValid A ↔ SFTwoValid A := by
  refine ⟨fun h W _ ↦ h W, fun h W ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := W.exists_contractionNode A W.root
  exact (SFModel.valid_iff_root_forces_contract hk).mpr
    (h (W.contract k) (SFModel.isTwoNode_contract W k) false)

/-- Strong contraction: finite semantic consequence across $\mathcal{W}$ coincides with finite
semantic consequence across $\mathcal{W}_2$. -/
theorem conseq_iff_forall_twoNode_conseq {Γ Δ : Finset SFForm} :
    SFConseq Γ Δ ↔ SFTwoConseq Γ Δ := by
  classical
  refine ⟨fun h W _ ↦ h W, fun h W k hk ↦ ?_⟩
  let Wk := W.submodel k; let r : Set.Ici k := ⟨k, le_rfl⟩
  have hk_valid : ∀ A ∈ Γ, Wk.Valid A := fun A hA ↦
    (SFModel.valid_iff_root_forces Wk).mpr ((SFModel.forces_submodel_iff W k r A).mpr (hk A hA))
  obtain ⟨k', _, hk'⟩ := Wk.exists_finset_contractionNode ((Γ ∪ Δ).biUnion varFinset) r
  have hcon : ∀ C ∈ Γ ∪ Δ, Wk.IsContractionNode C k' := fun C hC p hp hAp ↦
    hk' p (Finset.mem_biUnion.mpr ⟨C, hC, hp⟩) hAp
  let W₂ := Wk.contract k'
  obtain ⟨B, hB, hFB⟩ := h W₂ (SFModel.isTwoNode_contract Wk k') false fun A hA ↦
    (SFModel.valid_iff_root_forces_contract (hcon A (Finset.mem_union_left _ hA))).mp
      (hk_valid A hA)
  have hBv : Wk.Valid B :=
    (SFModel.valid_iff_root_forces_contract (hcon B (Finset.mem_union_right _ hB))).mpr hFB
  exact ⟨B, hB, (SFModel.forces_submodel_iff W k r B).mp (hBv r)⟩

/-! ### Equivalence of Semantic Consequence between $\mathcal{W}$ and $\mathcal{S}$ -/

private noncomputable def clipSubst (Γ Δ : Finset SFForm) (σ : ℕ → ArithEq) : ℕ → ArithEq :=
  fun p ↦ if p ∈ (Γ ∪ Δ).biUnion varFinset then σ p else ⟨.zero, .succ .zero⟩

private lemma clipSubst_finite (Γ Δ : Finset SFForm) (σ : ℕ → ArithEq) (t : SInftyNode) :
    {p : ℕ | clipSubst Γ Δ σ p ∈ t.eSet}.Finite := by
  classical
  refine ((Γ ∪ Δ).biUnion varFinset).finite_toSet.subset fun p hp ↦ ?_
  by_contra hnot
  have hnot' : p ∉ (Γ ∪ Δ).biUnion varFinset := fun h ↦ hnot (Finset.mem_coe.mpr h)
  have hholds := SInftyNode.mem_eSet_holds (show clipSubst Γ Δ σ p ∈ t.eSet from hp)
  simp only [clipSubst, hnot', ↓reduceIte, ArithEq.holds_iff, NDE.denote_zero,
    NDE.denote_succ] at hholds
  omega

private lemma subst_clipSubst_eq {Γ Δ : Finset SFForm} (σ : ℕ → ArithEq)
    {C : SFForm} (hC : C ∈ Γ ∪ Δ) : ClForm.subst (clipSubst Γ Δ σ) C = ClForm.subst σ C := by
  classical
  exact ClForm.subst_congr fun p hp ↦ by simp [clipSubst, Finset.mem_biUnion.mpr ⟨C, hC, hp⟩]

private lemma forces_contract_of_isContractionNode {t u : SInftyNode} (hut : u ≤ t) {D : ClForm}
    (ht : t.IsContractionNode D) : t.contract.Forces u D ↔ u.Forces D := by
  induction D with
  | var _ | bot => rfl
  | and A B ihA ihB => exact and_congr (ihA ht.and_left) (ihB ht.and_right)
  | or A B ihA ihB => exact or_congr (ihA ht.or_left) (ihB ht.or_right)
  | imp A B _ _ =>
    have hu_mem : u ∈ t.contract.nodes := SInftyNode.mem_contract_iff.mpr hut
    have ht_mem : t ∈ t.contract.nodes := SInftyNode.mem_contract_iff.mpr le_rfl
    have hAss : ∀ C, t.IsContractionNode C → (t.contract.Assertible C ↔ SInftyNode.Assertible C) :=
      fun C hC ↦ ⟨fun ⟨_, hv, hCv⟩ ↦ (SInftyNode.assertible_iff_forces_contract hC).mpr
          (hCv.mono (SInftyNode.mem_contract_iff.mp hv)),
        fun hA ↦ ⟨t, ht_mem, (SInftyNode.assertible_iff_forces_contract hC).mp hA⟩⟩
    rw [SFinModel.forces_imp_iff_neg_or_neg_neg hu_mem, SFinModel.forces_or,
      SFinModel.forces_neg_iff_not_assertible hu_mem,
      SFinModel.forces_neg_neg_iff_assertible hu_mem,
      SInftyNode.forces_imp_iff_neg_or_neg_neg, SInftyNode.forces_or,
      SInftyNode.forces_neg_iff_not_assertible, SInftyNode.forces_neg_neg_iff_assertible,
      hAss A ht.imp_left, hAss B ht.imp_right]

private lemma twoNode_refutes_sInfty_and_sFin {Γ Δ : Finset SFForm} (hnot : ¬ SFConseq Γ Δ) :
    ∃ σ : ℕ → ArithEq,
      ¬ SInftyNode.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) ∧
      ∃ S : SFinModel, ¬ S.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) := by
  classical
  have hnot2 : ¬ SFTwoConseq Γ Δ := fun h2 ↦ hnot (conseq_iff_forall_twoNode_conseq.mpr h2)
  simp only [sfTwoConseq_iff, not_forall] at hnot2; rcases hnot2 with ⟨W, h2, hnw⟩
  have hfin : Finite W.carrier := Nat.finite_of_card_ne_zero (by rw [h2]; decide)
  have hIic : ∀ k : W.carrier, (Set.Iic k).Finite := fun _ ↦ Set.toFinite _
  obtain ⟨σ, hinj, hfaith⟩ := exists_injective_faithful W
  obtain ⟨f, hf_at⟩ := exists_orderEmbedding_sInfty hfaith hIic hinj.injOn
  have hf_forces := hfaith.forces_iff_forces_subst_of_orderEmbedding f hf_at
  simp only [SFModel.conseq_iff, not_forall, not_exists, not_and] at hnw
  rcases hnw with ⟨k, hkΓ, hkΔ⟩
  refine ⟨σ, ?_, ?_⟩
  · intro hs
    obtain ⟨D, hD, hFD⟩ := hs (f k) fun C hC ↦ by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC; exact (hf_forces k A).mp (hkΓ A hA)
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hD; exact hkΔ B hB ((hf_forces k B).mpr hFD)
  · let e := h2.orderIsoBool; let kTop : W.carrier := e.symm true
    have hf_le : f k ≤ f kTop := f.monotone (e.map_rel_iff.mp (by simp [kTop]))
    have hcon : ∀ C : SFForm, (f kTop).IsContractionNode (ClForm.subst σ C) := by
      intro C q hq hAq; rw [ClForm.varFinset_subst] at hq
      obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨l, hl⟩ := (hfaith p).mpr hAq
      exact (hf_at p kTop).mp ((W.val p).upper (e.map_rel_iff.mp (by simp [kTop])) hl)
    refine ⟨(f kTop).contract, fun hs ↦ ?_⟩
    obtain ⟨D, hD, hFD⟩ := hs (f k) (SInftyNode.mem_contract_iff.mpr hf_le) fun C hC ↦ by
      obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hC
      exact (forces_contract_of_isContractionNode hf_le (hcon A)).mpr
        ((hf_forces k A).mp (hkΓ A hA))
    obtain ⟨B, hB, rfl⟩ := Finset.mem_image.mp hD
    exact hkΔ B hB
      ((hf_forces k B).mpr ((forces_contract_of_isContractionNode hf_le (hcon B)).mp hFD))

/-- $S_\infty$-substitution characterization: semantic consequence in $\mathcal{W}$ coincides with
semantic consequence in $S_\infty$ under all substitutions $\sigma : \mathbb{N} \to \mathrm{Eq}$. -/
theorem conseq_iff_forall_subst_sInfty {Γ Δ : Finset SFForm} :
    SFConseq Γ Δ ↔ ∀ σ : ℕ → ArithEq,
      SInftyNode.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) := by
  classical
  refine ⟨fun hW σ t ht ↦ ?_, fun hS ↦ ?_⟩
  · let σ' := clipSubst Γ Δ σ
    obtain ⟨B, hB, hFB⟩ := hW (SFModel.copyOfSInfty σ' (clipSubst_finite Γ Δ σ)) t fun A hA ↦ by
      rw [SFModel.forces_copyOfSInfty_iff, subst_clipSubst_eq σ (Finset.mem_union_left _ hA)]
      exact ht _ (Finset.mem_image_of_mem _ hA)
    rw [SFModel.forces_copyOfSInfty_iff, subst_clipSubst_eq σ (Finset.mem_union_right _ hB)] at hFB
    exact ⟨ClForm.subst σ B, Finset.mem_image_of_mem _ hB, hFB⟩
  · by_contra hnot; obtain ⟨σ, hns, _⟩ := twoNode_refutes_sInfty_and_sFin hnot; exact hns (hS σ)

/-- $\mathcal{S}_{\mathrm{fin}}$-substitution characterization: semantic consequence in
$\mathcal{W}$ coincides with semantic consequence across $\mathcal{S}_{\mathrm{fin}}$ under all
substitutions. -/
theorem conseq_iff_forall_subst_sFin {Γ Δ : Finset SFForm} :
    SFConseq Γ Δ ↔
      ∀ σ : ℕ → ArithEq, ∀ S : SFinModel,
        S.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) := by
  classical
  refine ⟨fun hW σ S t ht hΓ ↦ ?_, fun hS ↦ ?_⟩
  · let σ' := clipSubst Γ Δ σ
    obtain ⟨B, hB, hFB⟩ :=
      hW (SFModel.copyOfSFin S σ' fun u _ ↦ clipSubst_finite Γ Δ σ u) ⟨t, ht⟩ fun A hA ↦ by
        rw [SFModel.forces_copyOfSFin_iff, subst_clipSubst_eq σ (Finset.mem_union_left _ hA)]
        exact hΓ _ (Finset.mem_image_of_mem _ hA)
    rw [SFModel.forces_copyOfSFin_iff, subst_clipSubst_eq σ (Finset.mem_union_right _ hB)] at hFB
    exact ⟨ClForm.subst σ B, Finset.mem_image_of_mem _ hB, hFB⟩
  · by_contra hnot
    obtain ⟨σ, _, S, hnS⟩ := twoNode_refutes_sInfty_and_sFin hnot; exact hnS (hS σ S)

/-- $\mathcal{S}$-substitution characterization: semantic consequence in $\mathcal{W}$ coincides
with semantic consequence in $\mathcal{S} = \{S_\infty\} \cup \mathcal{S}_{\mathrm{fin}}$ under all
substitutions $\sigma : \mathbb{N} \to \mathrm{Eq}$. -/
theorem conseq_iff_forall_subst_sFin_and_sInfty {Γ Δ : Finset SFForm} :
    SFConseq Γ Δ ↔
      ∀ σ : ℕ → ArithEq,
        SInftyNode.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) ∧
        ∀ S : SFinModel, S.Conseq (Γ.image (ClForm.subst σ)) (Δ.image (ClForm.subst σ)) :=
  ⟨fun h σ ↦ ⟨conseq_iff_forall_subst_sInfty.mp h σ, conseq_iff_forall_subst_sFin.mp h σ⟩,
   fun h ↦ conseq_iff_forall_subst_sInfty.mpr fun σ ↦ (h σ).1⟩

/-- $\mathcal{S}$-substitution characterization of validity: validity in $\mathcal{W}$ coincides
with validity in $\mathcal{S} = \{S_\infty\} \cup \mathcal{S}_{\mathrm{fin}}$ under all
substitutions $\sigma : \mathbb{N} \to \mathrm{Eq}$. -/
theorem valid_iff_forall_subst_sFin_and_sInfty {A : SFForm} :
    SFValid A ↔
      ∀ σ : ℕ → ArithEq,
        SInftyNode.Valid (ClForm.subst σ A) ∧ ∀ S : SFinModel, S.Valid (ClForm.subst σ A) := by
  simp only [sfValid_iff_empty_sfConseq_singleton, conseq_iff_forall_subst_sFin_and_sInfty,
    Finset.image_empty, Finset.image_singleton, SInftyNode.valid_iff_empty_conseq_singleton]
  simp only [SFinModel.valid_iff_empty_conseq_singleton]

end Papers.arxiv_2301_12070
