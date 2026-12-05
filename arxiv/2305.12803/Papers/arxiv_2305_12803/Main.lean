module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Attila Joó, "Finite matchability under the
   matroidal Hall's condition", arXiv:2305.12803, https://arxiv.org/abs/2305.12803, DOI:
   https://doi.org/10.1016/j.jctb.2024.02.006. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12803.NegligibleStable
public import Papers.arxiv_2305_12803.MaxDirected

/-!
# Main Theorem: Finite Matchability Under the Matroidal Hall's Condition

This module formalizes the negligible-set reduction (`clm: reduction 1`), the stable-redaction
reduction (`clm: reduction 2`), and the main theorem (`t: main`) of Attila Joó, "Finite
matchability under the matroidal Hall's condition" (`arXiv:2305.12803`), together with concrete
infinite finitary witnesses on `ℕ`, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_12803.exists_maximal_isNegligible_delete_contract_reduction`,
  `Papers.arxiv_2305_12803.isFinitelyMatchable_of_forall_no_nonempty_isNegligible`:
  reduction of finite matchability under the matroidal Hall condition to pairs `(M, N)` having
  no nonempty negligible set.
- `Papers.arxiv_2305_12803.isMatchable_and_ground_empty_of_no_nonempty_isNegligible`,
  `Papers.arxiv_2305_12803.isFinitelyMatchable_of_no_nonempty_isNegligible`: when finitary
  matroids `(M, N)` satisfy `M.HasMatroidalHallCondition N` and admit no nonempty negligible set,
  the stable redaction lemma produces an `N`-independent base of `M`, yielding `IsMatchable M N`,
  `IsFinitelyMatchable M N`, and `M.E = ∅`.
- `Papers.arxiv_2305_12803.finite_matchability_of_hasMatroidalHallCondition`: **Main Theorem** —
  if `M` and `N` are finitary matroids satisfying `M.HasMatroidalHallCondition N`, then `(M, N)` is
  finitely matchable.
- `Papers.arxiv_2305_12803.comap_div2_hasMatroidalHallCondition_comap_div3`,
  `Papers.arxiv_2305_12803.comap_div2_isFinitelyMatchable_comap_div3`: intended-domain infinite
  non-free finitary matroid witnesses on `ℕ`.

## Source correspondence

In `Finite_matchability.tex` (`arXiv:2305.12803`):
- `\label{clm: reduction 1}` (lines 325–334):
  `exists_maximal_isNegligible_delete_contract_reduction`,
  `isFinitelyMatchable_of_forall_no_nonempty_isNegligible`.
- `\label{clm: reduction 2}` (lines 396–413):
  `isMatchable_and_ground_empty_of_no_nonempty_isNegligible`,
  `isFinitelyMatchable_of_no_nonempty_isNegligible`.
- `\label{t: main}` (lines 273–275):
  `finite_matchability_of_hasMatroidalHallCondition`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Matroid

namespace Papers.arxiv_2305_12803

/-! ### 1. Reduction to Pairs Without Nonempty Negligible Sets -/

section Reductions

variable {α : Type*}

/-- Existential negligible-set reduction: for any finitary matroids `M, N` satisfying
`M.HasMatroidalHallCondition N`, taking a maximal `(M, N)`-negligible set `G` yields finitary
minors `(M ＼ G, N ／ G)` preserving `HasMatroidalHallCondition`, having no nonempty negligible
sets, and whose finite matchability implies that of `(M, N)`. -/
theorem exists_maximal_isNegligible_delete_contract_reduction (M N : Matroid α)
    [M.Finitary] [N.Finitary] (hHall : M.HasMatroidalHallCondition N) :
    ∃ G : Set α, (M ＼ G).Finitary ∧ (N ／ G).Finitary ∧
      (M ＼ G).HasMatroidalHallCondition (N ／ G) ∧
      (∀ G', IsNegligible (M ＼ G) (N ／ G) G' → G' = ∅) ∧
      (IsFinitelyMatchable (M ＼ G) (N ／ G) → IsFinitelyMatchable M N) := by
  obtain ⟨G, hG⟩ := exists_maximal_isNegligible M N
  refine ⟨G, inferInstance, inferInstance, hallCondition_delete_contract hHall G,
    fun G' hG' ↦ not_nonempty_isNegligible_of_maximal hHall.ground_eq hG hG',
    fun hfm ↦ isFinitelyMatchable_of_isNegligible hHall.ground_eq hG.prop hfm⟩

/-- Claim: finite matchability under the matroidal Hall condition for a pair `(M, N)` is implied
by its restriction to pairs `(M', N')` without nonempty negligible sets. -/
theorem isFinitelyMatchable_of_forall_no_nonempty_isNegligible {M N : Matroid α}
    [M.Finitary] [N.Finitary] (hHall : M.HasMatroidalHallCondition N)
    (hred : ∀ {M' N' : Matroid α} [M'.Finitary] [N'.Finitary],
      M'.HasMatroidalHallCondition N' → (∀ G, IsNegligible M' N' G → G = ∅) →
      IsFinitelyMatchable M' N') :
    IsFinitelyMatchable M N := by
  obtain ⟨G, _, _, hHall', hnoneg', himp⟩ :=
    exists_maximal_isNegligible_delete_contract_reduction M N hHall
  exact himp (hred hHall' hnoneg')

/-- Claim: if finitary matroids `M, N` satisfy `M.HasMatroidalHallCondition N` and admit no
nonempty `(M, N)`-negligible set, then the stable redaction lemma yields an `N`-independent base
of `M`, hence `IsMatchable M N`, `IsFinitelyMatchable M N`, and `M.E = ∅`. -/
theorem isMatchable_and_ground_empty_of_no_nonempty_isNegligible {M N : Matroid α}
    [M.Finitary] [N.Finitary] (hHall : M.HasMatroidalHallCondition N)
    (hnoneg : ∀ G, IsNegligible M N G → G = ∅) :
    IsMatchable M N ∧ IsFinitelyMatchable M N ∧ M.E = ∅ := by
  have hE : M.E = N.E := hHall.ground_eq
  obtain ⟨S, hS_span, hS_stable⟩ := exists_spanning_forall_mem_exists_isStable M N hE hnoneg
  obtain ⟨I, hI_stab, hI_all⟩ := exists_isStable_closure_all (M ↾ S) (N ↾ S)
  have hIM_res : (M ↾ S).Indep I := hI_stab.indep_left
  have hIN_res : (N ↾ S).Indep I := hI_stab.indep_right
  have hIM : M.Indep I := (restrict_indep_iff.mp hIM_res).1
  have hIS : I ⊆ S := (restrict_indep_iff.mp hIM_res).2
  have hIN : N.Indep I := (restrict_indep_iff.mp hIN_res).1
  have hS_cl : S ⊆ M.closure I := by
    intro x hxS
    obtain ⟨J, hJ_stab, hxJ⟩ := hS_stable x hxS
    have hJ_cl_res : J ⊆ (M ↾ S).closure I := hI_all J hJ_stab
    have hJ_cl : J ⊆ M.closure I := by
      have hres_eq : (M ↾ S).closure I = M.closure I ∩ S :=
        restrict_closure_eq M hIS hS_span.subset_ground
      exact hJ_cl_res.trans (hres_eq ▸ inter_subset_left)
    exact closure_subset_closure_of_subset_closure hJ_cl hxJ
  have hM_cl_I : M.closure I = M.E := by
    refine Subset.antisymm (M.closure_subset_ground I) ?_
    calc
      M.E = M.closure S := hS_span.closure_eq.symm
      _ ⊆ M.closure I := closure_subset_closure_of_subset_closure hS_cl
  have hI_base_M : M.IsBase I := hIM.isBase_of_spanning ((spanning_iff_closure_eq).mpr hM_cl_I)
  have hI_base_res : (M ↾ M.E).IsBase I := by
    rwa [restrict_ground_eq_self]
  have hI_con : (N.contractTo M.E).Indep I := by
    rwa [hE, contractTo_ground_self]
  obtain ⟨B, hB_con, hB_res⟩ := hHall.2 M.E Subset.rfl ⟨I, hI_base_res, hI_con⟩
  have hB_base_N : N.IsBase B := by
    rwa [hE, contractTo_ground_self] at hB_con
  have hB_ind_M : M.Indep B := by
    rwa [restrict_ground_eq_self] at hB_res
  have hm : IsMatchable M N := ⟨B, hB_base_N, hB_ind_M⟩
  have hfm : IsFinitelyMatchable M N := hm.isFinitelyMatchable
  have hE_negl : IsNegligible M N M.E := by
    refine ⟨Subset.rfl, fun X hX _ Y hY _ ↦ ?_⟩
    have hY_emp : Y = ∅ := subset_empty_iff.mp (by simpa [sdiff_self] using hY)
    subst hY_emp
    refine ⟨B, ?_, ?_⟩
    · simpa [contract_empty] using hB_ind_M
    · rw [hB_base_N.closure_eq, ← hE]
      exact hX
  exact ⟨hm, hfm, hnoneg M.E hE_negl⟩

/-- Finitely matchable specialization of
`isMatchable_and_ground_empty_of_no_nonempty_isNegligible`. -/
theorem isFinitelyMatchable_of_no_nonempty_isNegligible {M N : Matroid α}
    [M.Finitary] [N.Finitary] (hHall : M.HasMatroidalHallCondition N)
    (hnoneg : ∀ G, IsNegligible M N G → G = ∅) :
    IsFinitelyMatchable M N :=
  (isMatchable_and_ground_empty_of_no_nonempty_isNegligible hHall hnoneg).2.1

end Reductions

/-! ### 2. Main Theorem and Infinite Non-Free Witnesses -/

section MainTheorem

variable {α : Type*}

/-- **Main Theorem**: if `M` and `N` are finitary matroids satisfying
`M.HasMatroidalHallCondition N`, then `(M, N)` is finitely matchable. -/
theorem finite_matchability_of_hasMatroidalHallCondition {M N : Matroid α}
    [M.Finitary] [N.Finitary] (hHall : M.HasMatroidalHallCondition N) :
    IsFinitelyMatchable M N :=
  isFinitelyMatchable_of_forall_no_nonempty_isNegligible hHall fun hHall' hnoneg' ↦
    isFinitelyMatchable_of_no_nonempty_isNegligible hHall' hnoneg'

/-- Intended-domain infinite witness on `ℕ`: the two infinite-rank non-free finitary partition
matroids `M := (freeOn Set.univ).comap (· / 2)` and `N := (freeOn Set.univ).comap (· / 3)` are
distinct on `Set.univ : Set ℕ` and satisfy `M.HasMatroidalHallCondition N`. -/
theorem comap_div2_hasMatroidalHallCondition_comap_div3 :
    let M : Matroid ℕ := (freeOn (univ : Set ℕ)).comap (· / 2)
    let N : Matroid ℕ := (freeOn (univ : Set ℕ)).comap (· / 3)
    M.Finitary ∧ N.Finitary ∧ M ≠ N ∧ M.HasMatroidalHallCondition N := by
  intro M N
  have hne : M ≠ N := by
    intro heq
    have h2 : N.Indep {2, 3} := by
      refine (comap_indep_iff (N := freeOn univ) (f := (· / 3))).mpr
        ⟨freeOn_indep (subset_univ _), ?_⟩
      rintro a (rfl | rfl) b (rfl | rfl) hab <;> first | rfl | (dsimp only at hab; omega)
    rw [← heq] at h2
    have hinj := ((comap_indep_iff (N := freeOn univ) (f := (· / 2))).mp h2).2
    have h01 : (2 : ℕ) = 3 := hinj (by simp) (by simp) (by decide)
    omega
  let B : Set ℕ := range (fun m : ℕ ↦ 3 * m)
  have himgB : (· / 3) '' B = (univ : Set ℕ) :=
    eq_univ_iff_forall.mpr fun m ↦ ⟨3 * m, ⟨m, rfl⟩, by dsimp only; omega⟩
  have himgU : (· / 3) '' ((· / 3) ⁻¹' (univ : Set ℕ)) = (univ : Set ℕ) :=
    eq_univ_iff_forall.mpr fun m ↦ ⟨3 * m, trivial, by dsimp only; omega⟩
  have hinj3 : InjOn (· / 3) B := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    dsimp only at hab
    have : a = b := by omega
    rw [this]
  have hinj2 : InjOn (· / 2) B := by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
    dsimp only at hab
    have : a = b := by omega
    rw [this]
  have hB_base_N : N.IsBase B := by
    refine comap_isBase_iff.mpr ⟨?_, hinj3, subset_univ _⟩
    rw [himgB, freeOn_ground, himgU]
    exact (freeOn_indep (subset_univ _)).isBasis_self
  have hBM_ind : M.Indep B :=
    (comap_indep_iff (N := freeOn univ) (f := (· / 2))).mpr ⟨freeOn_indep (subset_univ _), hinj2⟩
  exact ⟨inferInstance, inferInstance, hne,
    HasMatroidalHallCondition.of_exists_isBase_indep rfl ⟨B, hB_base_N, hBM_ind⟩⟩

/-- Intended-domain application of `finite_matchability_of_hasMatroidalHallCondition` to the
distinct infinite-rank non-free finitary partition matroids on `ℕ`. -/
theorem comap_div2_isFinitelyMatchable_comap_div3 :
    IsFinitelyMatchable ((freeOn (univ : Set ℕ)).comap (· / 2))
      ((freeOn (univ : Set ℕ)).comap (· / 3)) :=
  finite_matchability_of_hasMatroidalHallCondition
    comap_div2_hasMatroidalHallCondition_comap_div3.2.2.2

end MainTheorem

end Papers.arxiv_2305_12803
