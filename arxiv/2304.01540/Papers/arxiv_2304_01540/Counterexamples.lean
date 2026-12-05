module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: U. A. Rozikov, S. K. Shoyimardonov, R.
   Varro, "Gonosomal algebras and associated discrete-time dynamical systems", arXiv:2304.01540,
   https://arxiv.org/abs/2304.01540v1, DOI: https://doi.org/10.1016/j.jalgebra.2023.09.021.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01540.EquilibriumStability

/-!
# Concrete Counterexamples for Statement Boundary Cases

Verified counterexamples on concrete stochastic `GonosomalModel` carriers of types `(1, 1)`,
`(2, 1)`, and `(2, 2)` illustrating the boundary hypotheses and formula refinements documented in
`README.md#formalization-notes` for U. A. Rozikov, S. K. Shoyimardonov, and R. Varro,
*Gonosomal algebras and associated discrete-time dynamical systems* (`arXiv:2304.01540v1`).

## Main declarations

- `type11Basis`, `type21Basis`, `hemophiliaBasis`: concrete gonosomal bases of types `(1, 1)`,
  `(2, 1)`, and `(2, 2)` in `Papers.arxiv_2304_01540.Counterexamples`.
- Section 4 (`Type11Model`): `type11_weight_gonosomalOp_lt_minGeomMarginal_bound`,
  `type11_maxProdMarginal_bound_lt_weight_gonosomalOp`,
  `type11_odd_simplex_bound_lt_weight_gonosomalOp_on_cone`,
  `type11_normalizedOp_mem_extinctionSet_and_minFemaleConst_gt`,
  `type11_fixedPt_not_attractive_not_stable_on_univ_and_sep`.
- Section 5.2 (`Type21Model`): `type21_zero_det_boundary_fixedPt_outside_three_guards`,
  `type21_nonzero_det_two_roots_vanishing_denom_trivial_fixedPts`,
  `type21_alternating_even_iterate_ne_unsquared_cube_root`,
  `type21_alternating_neg_branch_step_one_ne_pos_formula`,
  `type21_fixedPt_finite_zero_locus_not_tendsto_zero`,
  `type21_repeated_root_offDiag_normalizedOp_ne_swapped_limit`,
  `type21_equal_modulus_eigenvalues_normalizedOp_not_convergent`,
  `type21_distinct_eigenvalues_vanishing_ratio_denom`.
- Section 5.3 (`HemophiliaModel`):
  `hemophilia_eta_one_fixedPt_in_subcritical_region_not_tendsto_zero`,
  `hemophilia_eta_one_normalizedOp_step_one_ne_asymptotic_vec`.

## Source correspondence

- `main.tex` (`arXiv:2304.01540v1`): Proposition 10(c) (lines 709,
  716), codomain of `V` and Proposition 11 (lines 810, 826–833), Theorem 2
  (, lines 944–959), Proposition 17 (lines 1218–1220, 1238,
  1301), Theorem 3(b) (lines 1510–1511), Theorem 4 (lines 1644–1683), and Proposition 19(c) (lines
  1961–1971).

## Formalization Notes

Machine-checked counterexample witnesses accompanying the seven statement notes in
`README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2304_01540
namespace Counterexamples

private lemma not_tendsto_zero_of_isFixedPt_ne_zero {A : Type*} [NonUnitalNonAssocRing A]
    [Module ℝ A] [TopologicalSpace A] [T2Space A] {z : A}
    (hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) z) (hne : z ≠ 0) :
    ¬ Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] z) Filter.atTop (nhds 0) := fun ht ↦ by
  rw [show (fun t : ℕ ↦ (gonosomalOp (K := ℝ))^[t] z) = fun _ ↦ z from
    funext fun t ↦ hfix.iterate t] at ht
  exact hne (tendsto_nhds_unique ht tendsto_const_nhds).symm

private lemma subsingleton_inf'_univ {ι : Type*} [Fintype ι] [Subsingleton ι]
    (h : (Finset.univ : Finset ι).Nonempty) (f : ι → ℝ) (x₀ : ι) : Finset.univ.inf' h f = f x₀ :=
  le_antisymm (Finset.inf'_le f (Finset.mem_univ x₀))
    ((Finset.le_inf'_iff _ _).mpr fun y _ ↦ by rw [Subsingleton.elim y x₀])

private lemma subsingleton_sup'_univ {ι : Type*} [Fintype ι] [Subsingleton ι]
    (h : (Finset.univ : Finset ι).Nonempty) (f : ι → ℝ) (x₀ : ι) : Finset.univ.sup' h f = f x₀ :=
  le_antisymm ((Finset.sup'_le_iff _ _).mpr fun y _ ↦ by rw [Subsingleton.elim y x₀])
    (Finset.le_sup' f (Finset.mem_univ x₀))

/-! ### 1. Concrete type-`(1, 1)` model and Section 4 counterexamples -/

section Type11

/-- Coordinate algebra `GonosomalModel` of type `(1, 1)` with structure constants `(γ, 1 - γ)`. -/
abbrev Type11Model (γ : ℝ) : Type :=
  GonosomalModel (fun (_ _ _ : Fin 1) ↦ γ) (fun (_ _ _ : Fin 1) ↦ 1 - γ)
/-- Canonical gonosomal basis of `Type11Model γ`. -/
noncomputable def type11Basis (γ : ℝ) : GonosomalBasis ℝ (Type11Model γ) 1 1 :=
  GonosomalModel.gonosomalBasis _ _ Nat.one_pos Nat.one_pos (fun _ _ ↦ by simp)
/-- Point `(x, y)` in `Type11Model γ`. -/
def type11Pt (γ x y : ℝ) : Type11Model γ := GonosomalModel.ofPair _ _ (fun _ ↦ x) (fun _ ↦ y)

@[local simp] private lemma type11_femaleCoord (γ x y : ℝ) (i : Fin 1) :
    (type11Basis γ).femaleCoord (type11Pt γ x y) i = x := by simp [type11Basis, type11Pt]
@[local simp] private lemma type11_maleCoord (γ x y : ℝ) (p : Fin 1) :
    (type11Basis γ).maleCoord (type11Pt γ x y) p = y := by simp [type11Basis, type11Pt]
private lemma type11Pt_eq_iff {γ x y x' y' : ℝ} :
    type11Pt γ x y = type11Pt γ x' y' ↔ x = x' ∧ y = y' :=
  ⟨fun h ↦ ⟨congrArg (fun u ↦ u (.inl 0)) h, congrArg (fun u ↦ u (.inr 0)) h⟩,
    fun ⟨hx, hy⟩ ↦ by subst hx hy; rfl⟩
private lemma type11Basis_isStochastic {γ : ℝ} (h : 0 ≤ γ ∧ γ ≤ 1) :
    (type11Basis γ).IsStochastic :=
  (type11Basis γ).isStochastic_def ▸ ⟨fun _ _ _ ↦ by simp [type11Basis, h.1],
    fun _ _ _ ↦ by simp only [type11Basis, GonosomalModel.maleConst_gonosomalBasis]; linarith [h.2]⟩
private lemma type11Basis_marginals (γ : ℝ) (i p : Fin 1) :
    (type11Basis γ).femaleMarginal i p = γ ∧ (type11Basis γ).maleMarginal i p = 1 - γ :=
  ⟨by simp [GonosomalBasis.femaleMarginal_def, type11Basis],
    by simp [GonosomalBasis.maleMarginal_def, type11Basis]⟩
private lemma type11Basis_maxProdMarginal (γ : ℝ) :
    (type11Basis γ).maxProdMarginal = γ * (1 - γ) := by
  rw [GonosomalBasis.maxProdMarginal_def, subsingleton_sup'_univ _ _ ((0, 0), (0, 0)),
    (type11Basis_marginals γ 0 0).1, (type11Basis_marginals γ 0 0).2]
private lemma type11Basis_gonosomalOp (γ x y : ℝ) :
    gonosomalOp (K := ℝ) (type11Pt γ x y) = type11Pt γ (γ * (x * y)) ((1 - γ) * (x * y)) :=
  (type11Basis γ).ext_coord
    (fun _ ↦ by rw [(type11Basis γ).femaleCoord_gonosomalOp]; simp [type11Basis, type11Pt])
    (fun _ ↦ by rw [(type11Basis γ).maleCoord_gonosomalOp]; simp [type11Basis, type11Pt])
private lemma type11Basis_weight (γ x y : ℝ) : (type11Basis γ).weight (type11Pt γ x y) = x + y := by
  simp [GonosomalBasis.weight_apply]
private lemma type11Pt_mem_nonnegCone {γ x y : ℝ} (h : 0 ≤ x ∧ 0 ≤ y) :
    type11Pt γ x y ∈ (type11Basis γ).nonnegCone := ⟨fun _ ↦ by simp [h.1], fun _ ↦ by simp [h.2]⟩
private lemma type11Pt_mem_interiorSimplex {γ x y : ℝ} (h : 0 < x ∧ 0 < y ∧ x + y = 1) :
    type11Pt γ x y ∈ (type11Basis γ).interiorSimplex := by
  refine ⟨⟨type11Pt_mem_nonnegCone ⟨h.1.le, h.2.1.le⟩, by rw [type11Basis_weight]; exact h.2.2⟩, ?_⟩
  rw [GonosomalBasis.mem_extinctionSet_iff]
  rintro (hf | hm); · exact h.1.ne' (by simpa using hf 0)
  exact h.2.1.ne' (by simpa using hm 0)

/-- On `Type11Model (1/2)` (`m = 1/2`), `z = (1/4, 3/4) ∈ S^{1,1}` gives `ϖ(W(z)) = 3/16 < 1/4`. -/
theorem type11_weight_gonosomalOp_lt_minGeomMarginal_bound :
    let B := type11Basis (1 / 2); let z := type11Pt (1 / 2) (1 / 4) (3 / 4)
    let rhs := B.minGeomMarginal ^ (2 * (2 ^ 1 - 1)) * (B.weight z) ^ (2 ^ 1)
    B.IsStochastic ∧ (∀ i p, 0 < B.femaleMarginal i p ∧ 0 < B.maleMarginal i p) ∧
      B.minGeomMarginal = 1 / 2 ∧ z ∈ B.interiorSimplex ∧ B.weight z = 1 ∧
      B.weight (gonosomalOp (K := ℝ) z) = 3 / 16 ∧ rhs = 1 / 4 ∧
      B.weight (gonosomalOp (K := ℝ) z) < rhs := by
  dsimp only
  have hmin : (type11Basis (1 / 2)).minGeomMarginal = 1 / 2 := by
    rw [GonosomalBasis.minGeomMarginal_def, subsingleton_inf'_univ _ _ (0, 0),
      (type11Basis_marginals (1 / 2) 0 0).1, (type11Basis_marginals (1 / 2) 0 0).2,
      show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨type11Basis_isStochastic (by norm_num), fun i p ↦ ?_, hmin,
    type11Pt_mem_interiorSimplex (by norm_num), by rw [type11Basis_weight]; norm_num,
    by rw [type11Basis_gonosomalOp, type11Basis_weight]; norm_num,
    by rw [hmin, type11Basis_weight]; norm_num,
    by rw [type11Basis_gonosomalOp, hmin, type11Basis_weight, type11Basis_weight]; norm_num⟩
  rw [(type11Basis_marginals (1 / 2) i p).1, (type11Basis_marginals (1 / 2) i p).2]; norm_num

/-- On `Type11Model (1/4)` (`M = 3/16`), `z = (1/2, 1/2) ∈ S^{1,1}` gives `ϖ(W(z)) = 1/4 > 3/16`. -/
theorem type11_maxProdMarginal_bound_lt_weight_gonosomalOp :
    let B := type11Basis (1 / 4); let z := type11Pt (1 / 4) (1 / 2) (1 / 2)
    let lhs := B.maxProdMarginal ^ (2 ^ 1 - 1) * (B.weight z) ^ (2 ^ 1)
    B.IsStochastic ∧ (∀ i p, 0 < B.femaleMarginal i p ∧ 0 < B.maleMarginal i p) ∧
      B.maxProdMarginal = 3 / 16 ∧ z ∈ B.interiorSimplex ∧ B.weight z = 1 ∧
      B.weight (gonosomalOp (K := ℝ) z) = 1 / 4 ∧ lhs = 3 / 16 ∧
      lhs < B.weight (gonosomalOp (K := ℝ) z) := by
  dsimp only
  refine ⟨type11Basis_isStochastic (by norm_num), fun i p ↦ ?_,
    by rw [type11Basis_maxProdMarginal]; norm_num, type11Pt_mem_interiorSimplex (by norm_num),
    by rw [type11Basis_weight]; norm_num,
    by rw [type11Basis_gonosomalOp, type11Basis_weight]; norm_num,
    by rw [type11Basis_maxProdMarginal, type11Basis_weight]; norm_num,
    by rw [type11Basis_maxProdMarginal, type11Basis_gonosomalOp, type11Basis_weight,
      type11Basis_weight]; norm_num⟩
  rw [(type11Basis_marginals (1 / 4) i p).1, (type11Basis_marginals (1 / 4) i p).2]; norm_num

/-- On `Type11Model (1/2)` (`M = 1/4`), `z = (2, 2) ∈ ℝ₊^2` gives `ϖ(W^[1](z)) = 4 > 1`. -/
theorem type11_odd_simplex_bound_lt_weight_gonosomalOp_on_cone :
    let B := type11Basis (1 / 2); let z := type11Pt (1 / 2) 2 2
    let rhs := (B.maxProdMarginal / 16) ^ (((4 ^ (1 / 2) - 1 : ℕ) : ℝ) / 3) *
      ((1 / 4 : ℝ) * B.weight z) ^ (4 ^ (1 / 2))
    B.IsStochastic ∧ B.maxProdMarginal = 1 / 4 ∧ z ∈ B.nonnegCone ∧ B.weight z = 4 ∧ Odd (1 : ℕ) ∧
      B.weight ((gonosomalOp (K := ℝ))^[1] z) = 4 ∧ rhs = 1 ∧
      rhs < B.weight ((gonosomalOp (K := ℝ))^[1] z) := by
  dsimp only
  exact ⟨type11Basis_isStochastic (by norm_num), by rw [type11Basis_maxProdMarginal]; norm_num,
    type11Pt_mem_nonnegCone (by norm_num), by rw [type11Basis_weight]; norm_num, ⟨0, rfl⟩,
    by rw [Function.iterate_one, type11Basis_gonosomalOp, type11Basis_weight]; norm_num,
    by rw [type11Basis_maxProdMarginal, type11Basis_weight]; norm_num,
    by rw [type11Basis_maxProdMarginal, Function.iterate_one, type11Basis_gonosomalOp,
      type11Basis_weight, type11Basis_weight]; norm_num⟩

/-- On `Type11Model 1`, `z = (1/2, 1/2) ∈ S^{1,1}` maps to `(1, 0) ∈ 𝒪^{1,1}` and `V^[2](z)_0 = 0 <
minFemaleConst 0 = 1`. -/
theorem type11_normalizedOp_mem_extinctionSet_and_minFemaleConst_gt :
    let B := type11Basis 1; let z := type11Pt 1 (1 / 2) (1 / 2)
    B.IsStochastic ∧ z ∈ B.interiorSimplex ∧ B.normalizedOp z = type11Pt 1 1 0 ∧
      B.normalizedOp z ∈ B.extinctionSet ∧ B.normalizedOp z ∉ B.interiorSimplex ∧
      B.weight ((gonosomalOp (K := ℝ))^[2] z) = 0 ∧
      B.femaleCoord (B.normalizedOp^[2] z) 0 = 0 ∧ B.minFemaleConst 0 = 1 ∧
      B.femaleCoord (B.normalizedOp^[2] z) 0 < B.minFemaleConst 0 := by
  dsimp only; set B := type11Basis 1; set z := type11Pt 1 (1 / 2) (1 / 2)
  have hVz : B.normalizedOp z = type11Pt 1 1 0 := by
    rw [GonosomalBasis.normalizedOp_def, type11Basis_gonosomalOp, type11Basis_weight]
    ext idx; cases idx <;> simp only [type11Pt, GonosomalModel.smul_apply,
      GonosomalModel.ofPair_inl, GonosomalModel.ofPair_inr] <;> norm_num
  have hext : B.normalizedOp z ∈ B.extinctionSet :=
    (B.mem_extinctionSet_iff).mpr (Or.inr fun _ ↦ by rw [hVz]; rfl)
  have hV2 : B.femaleCoord (B.normalizedOp^[2] z) 0 = 0 := by
    rw [Function.iterate_succ_apply', Function.iterate_one, hVz,
      GonosomalBasis.normalizedOp_def, type11Basis_gonosomalOp, type11Basis_weight]; simp [B]
  have hmin : B.minFemaleConst 0 = 1 := by
    rw [GonosomalBasis.minFemaleConst_def, subsingleton_inf'_univ _ _ (0, 0)]; simp [B, type11Basis]
  exact ⟨type11Basis_isStochastic (by norm_num), type11Pt_mem_interiorSimplex (by norm_num),
    hVz, hext, fun h ↦ h.2 hext,
    by rw [Function.iterate_succ_apply', Function.iterate_one, type11Basis_gonosomalOp,
      type11Basis_gonosomalOp, type11Basis_weight]; norm_num,
    hV2, hmin, by rw [hV2, hmin]; norm_num⟩

/-- On `Type11Model (1/2)`, `zStar = (2, 2) ∈ normalizableFixedPoints` is neither attractive nor
stable for `W` on `ℝ^2`, and every `z ∈ S^{1,1}` satisfies `3 ≤ ‖z - zStar‖₁`. -/
theorem type11_fixedPt_not_attractive_not_stable_on_univ_and_sep :
    let B := type11Basis (1 / 2); let zStar := type11Pt (1 / 2) 2 2
    B.IsStochastic ∧ (∀ i p, 0 < B.femaleMarginal i p ∧ 0 < B.maleMarginal i p) ∧
      zStar ∈ B.normalizableFixedPoints ∧
      ¬ B.IsAttractiveOn (gonosomalOp (K := ℝ)) Set.univ zStar ∧
      ¬ B.IsStableOn (gonosomalOp (K := ℝ)) Set.univ zStar ∧
      ∀ z ∈ B.interiorSimplex, 3 ≤ B.l1Norm (z - zStar) := by
  dsimp only; set B := type11Basis (1 / 2); set zStar := type11Pt (1 / 2) 2 2
  have hnn : zStar ∈ B.nonnegCone := type11Pt_mem_nonnegCone (by norm_num)
  have hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar := by
    change gonosomalOp (K := ℝ) _ = _; rw [type11Basis_gonosomalOp, type11Pt_eq_iff]; norm_num
  have hne : zStar ≠ 0 := fun h0 ↦ by
    have h : (2 : ℝ) = 0 := congrArg (fun u ↦ u (.inl 0)) h0; norm_num at h
  refine ⟨type11Basis_isStochastic (by norm_num), fun i p ↦ ?_,
    ⟨hnn, by rw [type11Basis_weight]; norm_num, hfix⟩,
    B.not_isAttractiveOn_univ_of_ne_zero_isFixedPt hne hfix,
    B.not_isStableOn_univ_of_ne_zero_isFixedPt hne hfix,
    fun z hz ↦ B.three_le_l1Norm_sub_of_mem_simplex_of_nonneg_isFixedPt hz.1 hnn hne hfix⟩
  rw [(type11Basis_marginals (1 / 2) i p).1, (type11Basis_marginals (1 / 2) i p).2]; norm_num

end Type11

/-! ### 2. Concrete type-`(2, 1)` model and Section 5.2 counterexamples -/

section Type21

/-- Female inheritance tensor for a type-`(2, 1)` gonosomal algebra with `(γ₁, γ₂, δ₁, δ₂)`. -/
def type21FemaleConst (γ₁ γ₂ δ₁ δ₂ : ℝ) (i : Fin 2) (_ : Fin 1) (k : Fin 2) : ℝ :=
  if i = 0 then (if k = 0 then γ₁ else γ₂) else (if k = 0 then δ₁ else δ₂)
/-- Male inheritance tensor `γ = 1 - γ₁ - γ₂`, `δ = 1 - δ₁ - δ₂` for type `(2, 1)`. -/
def type21MaleConst (γ₁ γ₂ δ₁ δ₂ : ℝ) (i : Fin 2) (_ _ : Fin 1) : ℝ :=
  if i = 0 then 1 - γ₁ - γ₂ else 1 - δ₁ - δ₂
/-- Coordinate algebra `GonosomalModel` of type `(2, 1)` attached to `(γ₁, γ₂, δ₁, δ₂)`. -/
abbrev Type21Model (γ₁ γ₂ δ₁ δ₂ : ℝ) : Type :=
  GonosomalModel (type21FemaleConst γ₁ γ₂ δ₁ δ₂) (type21MaleConst γ₁ γ₂ δ₁ δ₂)
/-- Canonical gonosomal basis of `Type21Model γ₁ γ₂ δ₁ δ₂`. -/
noncomputable def type21Basis (γ₁ γ₂ δ₁ δ₂ : ℝ) :
    GonosomalBasis ℝ (Type21Model γ₁ γ₂ δ₁ δ₂) 2 1 :=
  GonosomalModel.gonosomalBasis _ _ Nat.two_pos Nat.one_pos (Fin.forall_fin_two.mpr
    ⟨fun _ ↦ by simp [type21FemaleConst, type21MaleConst],
     fun _ ↦ by simp [type21FemaleConst, type21MaleConst]⟩)
/-- Point `(x₁, x₂, y)` in `Type21Model γ₁ γ₂ δ₁ δ₂`. -/
def type21Pt (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) : Type21Model γ₁ γ₂ δ₁ δ₂ :=
  GonosomalModel.ofPair _ _ (fun i ↦ if i = 0 then x₁ else x₂) (fun _ ↦ y)

@[local simp] private lemma type21_femaleCoord (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) (i : Fin 2) :
    (type21Basis γ₁ γ₂ δ₁ δ₂).femaleCoord (type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) i =
      if i = 0 then x₁ else x₂ := by simp [type21Basis, type21Pt]
@[local simp] private lemma type21_maleCoord (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) (p : Fin 1) :
    (type21Basis γ₁ γ₂ δ₁ δ₂).maleCoord (type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) p = y := by
  simp [type21Basis, type21Pt]
private lemma type21Pt_eq_iff {γ₁ γ₂ δ₁ δ₂ x₁ x₂ y x₁' x₂' y' : ℝ} :
    type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y = type21Pt γ₁ γ₂ δ₁ δ₂ x₁' x₂' y' ↔
      x₁ = x₁' ∧ x₂ = x₂' ∧ y = y' :=
  ⟨fun h ↦ ⟨congrArg (fun u ↦ u (.inl 0)) h, congrArg (fun u ↦ u (.inl 1)) h,
    congrArg (fun u ↦ u (.inr 0)) h⟩, fun ⟨h1, h2, h3⟩ ↦ by subst h1 h2 h3; rfl⟩
private lemma type21Basis_isStochastic {γ₁ γ₂ δ₁ δ₂ : ℝ}
    (h : 0 ≤ γ₁ ∧ 0 ≤ γ₂ ∧ γ₁ + γ₂ ≤ 1 ∧ 0 ≤ δ₁ ∧ 0 ≤ δ₂ ∧ δ₁ + δ₂ ≤ 1) :
    (type21Basis γ₁ γ₂ δ₁ δ₂).IsStochastic := by
  rcases h with ⟨hγ₁, hγ₂, hγ, hδ₁, hδ₂, hδ⟩
  rw [GonosomalBasis.isStochastic_def]; refine ⟨fun i _ k ↦ ?_, fun i _ _ ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      simp [type21Basis, type21FemaleConst, hγ₁, hγ₂, hδ₁, hδ₂]
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      simp only [type21Basis, type21MaleConst, GonosomalModel.maleConst_gonosomalBasis,
        Fin.isValue, one_ne_zero, ↓reduceIte] <;> linarith
private lemma type21Basis_gonosomalOp (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) :
    gonosomalOp (K := ℝ) (type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) =
      type21Pt γ₁ γ₂ δ₁ δ₂ ((γ₁ * x₁ + δ₁ * x₂) * y) ((γ₂ * x₁ + δ₂ * x₂) * y)
        (((1 - γ₁ - γ₂) * x₁ + (1 - δ₁ - δ₂) * x₂) * y) := by
  refine (type21Basis γ₁ γ₂ δ₁ δ₂).ext_coord (fun k ↦ ?_) (Fin.forall_fin_one.mpr ?_)
  · rw [(type21Basis γ₁ γ₂ δ₁ δ₂).femaleCoord_gonosomalOp,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      simp only [type21_femaleCoord, type21_maleCoord] <;>
      simp only [type21Basis, type21FemaleConst, GonosomalModel.femaleConst_gonosomalBasis,
        Fin.isValue, one_ne_zero, ↓reduceIte] <;> ring
  · rw [(type21Basis γ₁ γ₂ δ₁ δ₂).maleCoord_gonosomalOp,
      Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    simp only [type21_femaleCoord, type21_maleCoord]
    simp only [type21Basis, type21MaleConst, GonosomalModel.maleConst_gonosomalBasis,
      Fin.isValue, one_ne_zero, ↓reduceIte]; ring
private lemma type21Basis_weight (γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ) :
    (type21Basis γ₁ γ₂ δ₁ δ₂).weight (type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) = x₁ + x₂ + y := by
  simp [GonosomalBasis.weight_apply, Fin.sum_univ_two]
private lemma type21Basis_normalizedOp {γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ} (hx : x₁ + x₂ ≠ 0) (hy : y ≠ 0) :
    (type21Basis γ₁ γ₂ δ₁ δ₂).normalizedOp (type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y) =
      type21Pt γ₁ γ₂ δ₁ δ₂ ((γ₁ * x₁ + δ₁ * x₂) / (x₁ + x₂)) ((γ₂ * x₁ + δ₂ * x₂) / (x₁ + x₂))
        (((1 - γ₁ - γ₂) * x₁ + (1 - δ₁ - δ₂) * x₂) / (x₁ + x₂)) := by
  rw [GonosomalBasis.normalizedOp_def, (type21Basis γ₁ γ₂ δ₁ δ₂).weight_gonosomalOp,
    GonosomalBasis.femaleWeight_apply, GonosomalBasis.maleWeight_apply, type21Basis_gonosomalOp]
  refine (type21Basis γ₁ γ₂ δ₁ δ₂).ext_coord (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    (Fin.forall_fin_one.mpr ?_) <;>
    simp only [Fin.sum_univ_two, Fin.sum_univ_one, GonosomalBasis.femaleCoord_smul,
      GonosomalBasis.maleCoord_smul, type21_femaleCoord, type21_maleCoord,
      Fin.isValue, one_ne_zero, ↓reduceIte] <;> field_simp [hx, hy]
private lemma type21Pt_mem_nonnegCone {γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ} (h : 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ y) :
    type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y ∈ (type21Basis γ₁ γ₂ δ₁ δ₂).nonnegCone :=
  ⟨Fin.forall_fin_two.mpr ⟨by simp [h.1], by simp [h.2.1]⟩, fun _ ↦ by simp [h.2.2]⟩
private lemma type21Pt_mem_interiorSimplex {γ₁ γ₂ δ₁ δ₂ x₁ x₂ y : ℝ}
    (h : 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 < x₁ + x₂ ∧ 0 < y ∧ x₁ + x₂ + y = 1) :
    type21Pt γ₁ γ₂ δ₁ δ₂ x₁ x₂ y ∈ (type21Basis γ₁ γ₂ δ₁ δ₂).interiorSimplex := by
  rcases h with ⟨hx₁, hx₂, hxf, hy, hsum⟩
  refine ⟨⟨type21Pt_mem_nonnegCone ⟨hx₁, hx₂, hy.le⟩, by rw [type21Basis_weight]; exact hsum⟩, ?_⟩
  rw [GonosomalBasis.mem_extinctionSet_iff]; rintro (hf | hm)
  · linarith [show x₁ = 0 by simpa using hf 0, show x₂ = 0 by simpa using hf 1]
  · exact hy.ne' (by simpa using hm 0)

private lemma type21_x₁_zero_dynamics {γ₁ γ₂ δ₂ : ℝ} (hδ₂_pos : 0 < δ₂) (hδ₂_lt : δ₂ < 1) :
    let B := type21Basis γ₁ γ₂ 0 δ₂; let z₀ := type21Pt γ₁ γ₂ 0 δ₂ 0 (1 / 2) (1 / 2)
    z₀ ∈ B.interiorSimplex ∧ (∀ t : ℕ, 0 < B.maleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 0) ∧
      {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0} = ∅ ∧
      ∀ t : ℕ, 1 ≤ t → B.normalizedOp^[t] z₀ = type21Pt γ₁ γ₂ 0 δ₂ 0 δ₂ (1 - δ₂) := by
  dsimp only; set B := type21Basis γ₁ γ₂ 0 δ₂; set z₀ := type21Pt γ₁ γ₂ 0 δ₂ 0 (1 / 2) (1 / 2)
  have hposW : ∀ t : ℕ, ∃ x₂ y : ℝ, 0 < x₂ ∧ 0 < y ∧
      (gonosomalOp (K := ℝ))^[t] z₀ = type21Pt γ₁ γ₂ 0 δ₂ 0 x₂ y := fun t ↦ by
    have hδ : 0 < 1 - δ₂ := by linarith
    induction t with
    | zero => exact ⟨1 / 2, 1 / 2, by norm_num, by norm_num, rfl⟩
    | succ t ih =>
      obtain ⟨x₂, y, hx₂, hy, hEq⟩ := ih
      refine ⟨δ₂ * x₂ * y, (1 - δ₂) * x₂ * y, by positivity, by positivity, ?_⟩
      rw [Function.iterate_succ_apply', hEq, type21Basis_gonosomalOp, type21Pt_eq_iff]
      exact ⟨by ring, by ring, by ring⟩
  have hV1 : B.normalizedOp z₀ = type21Pt γ₁ γ₂ 0 δ₂ 0 δ₂ (1 - δ₂) := by
    rw [type21Basis_normalizedOp (by norm_num) (by norm_num), type21Pt_eq_iff]
    exact ⟨by ring, by ring, by ring⟩
  have hVfix : B.normalizedOp (type21Pt γ₁ γ₂ 0 δ₂ 0 δ₂ (1 - δ₂)) =
      type21Pt γ₁ γ₂ 0 δ₂ 0 δ₂ (1 - δ₂) := by
    rw [type21Basis_normalizedOp (by linarith) (by linarith), type21Pt_eq_iff]
    exact ⟨by field_simp [hδ₂_pos.ne']; ring, by field_simp [hδ₂_pos.ne']; ring,
      by field_simp [hδ₂_pos.ne']; ring⟩
  refine ⟨type21Pt_mem_interiorSimplex (by norm_num),
    fun t ↦ by obtain ⟨_, y, _, hy, hEq⟩ := hposW t; simpa [B, hEq] using hy,
    Set.eq_empty_of_forall_notMem fun t ht ↦ by
      obtain ⟨x₂, _, hx₂, _, hEq⟩ := hposW t; exact hx₂.ne' (by simpa [B, hEq] using ht),
    fun t ht ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' ht
  induction k with
  | zero => rw [Nat.zero_add, Function.iterate_one]; exact hV1
  | succ k ih =>
    rw [show k + 1 + 1 = (k + 1) + 1 by omega, Function.iterate_succ_apply', ih (by omega), hVfix]

/-- At `(γ₁, γ₂, δ₁, δ₂) = (1/2, 1/4, 0, 0)`, `γ₁ δ₂ - γ₂ δ₁ = 0`, none of the three parameter
guards holds, and `(4/3, 2/3, 2) ≠ 0` is a fixed point of `W`. -/
theorem type21_zero_det_boundary_fixedPt_outside_three_guards :
    let γ₁ : ℝ := 1 / 2; let γ₂ : ℝ := 1 / 4; let δ₁ : ℝ := 0; let δ₂ : ℝ := 0
    let B := type21Basis γ₁ γ₂ δ₁ δ₂; let zStar := type21Pt γ₁ γ₂ δ₁ δ₂ (4 / 3) (2 / 3) 2
    B.IsStochastic ∧ γ₁ * δ₂ - γ₂ * δ₁ = 0 ∧ ¬ (δ₂ = 0 ∧ γ₂ = 0) ∧ ¬ (γ₁ = 0) ∧
      ¬ (γ₁ * δ₂ ≠ 0 ∧ γ₂ * δ₁ ≠ 0) ∧ zStar ∈ B.nonnegCone ∧ zStar ≠ 0 ∧
      Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar := by
  dsimp only; refine ⟨type21Basis_isStochastic (by norm_num), by norm_num, by norm_num,
    by norm_num, by norm_num, type21Pt_mem_nonnegCone (by norm_num),
    fun h0 ↦ absurd (congrArg (fun u ↦ u (.inr 0)) h0 : (2 : ℝ) = 0) (by norm_num), ?_⟩
  change gonosomalOp (K := ℝ) _ = _; rw [type21Basis_gonosomalOp, type21Pt_eq_iff]; norm_num

/-- At `(γ₁, γ₂, δ₁, δ₂) = (3/10, 7/10, 2/5, 3/5)` (`γ = δ = 0`), the `y`-quadratic has roots `1`
and `-10`, `(γ δ₁ - δ γ₁) y + δ` vanishes identically, and `Fix(W) = {0}`. -/
theorem type21_nonzero_det_two_roots_vanishing_denom_trivial_fixedPts :
    let γ₁ : ℝ := 3 / 10; let γ₂ : ℝ := 7 / 10; let γ : ℝ := 1 - γ₁ - γ₂
    let δ₁ : ℝ := 2 / 5; let δ₂ : ℝ := 3 / 5; let δ : ℝ := 1 - δ₁ - δ₂
    (type21Basis γ₁ γ₂ δ₁ δ₂).IsStochastic ∧ γ₁ * δ₂ - γ₂ * δ₁ = -1 / 10 ∧ δ₁ ≠ 0 ∧ γ₂ ≠ 0 ∧
      (γ₁ * δ₂ - γ₂ * δ₁) * (1 : ℝ) ^ 2 - (γ₁ + δ₂) * 1 + 1 = 0 ∧
      (γ₁ * δ₂ - γ₂ * δ₁) * (-10 : ℝ) ^ 2 - (γ₁ + δ₂) * (-10) + 1 = 0 ∧
      (∀ y : ℝ, (γ * δ₁ - δ * γ₁) * y + δ = 0) ∧
      Function.fixedPoints (gonosomalOp (K := ℝ) (A := Type21Model γ₁ γ₂ δ₁ δ₂)) = {0} := by
  dsimp only; refine ⟨type21Basis_isStochastic (by norm_num), by norm_num, by norm_num,
    by norm_num, by norm_num, by norm_num, fun _ ↦ by ring, ?_⟩
  ext z; simp only [Set.mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, fun hz ↦ by subst hz; exact gonosomalOp_zero⟩
  have hpt : z = type21Pt (3 / 10) (7 / 10) (2 / 5) (3 / 5) (z (.inl 0)) (z (.inl 1))
      (z (.inr 0)) := (type21Basis _ _ _ _).ext_coord
    (Fin.forall_fin_two.mpr ⟨by simp [type21Basis, type21Pt], by simp [type21Basis, type21Pt]⟩)
    (Fin.forall_fin_one.mpr (by simp [type21Basis, type21Pt]))
  have hfix : gonosomalOp (K := ℝ) z = z := hz
  rw [hpt, type21Basis_gonosomalOp, type21Pt_eq_iff] at hfix
  have hy : z (.inr 0) = 0 := by linarith [hfix.2.2]
  rw [hpt, show z (.inl 0) = 0 by rw [← hfix.1, hy, mul_zero],
    show z (.inl 1) = 0 by rw [← hfix.2.1, hy, mul_zero], hy]
  ext idx; rcases idx with _ | _ <;> simp [type21Pt]

private lemma alternating_branch_props {s : ℝ} (hs : s ^ 2 = 4) :
    let γ₂ : ℝ := 1 / 2; let γ : ℝ := 1 - 0 - γ₂; let δ₁ : ℝ := 1 / 2; let δ : ℝ := 1 - δ₁ - 0
    let c : ℝ := (γ₂ * δ₁ ^ 2 * γ * δ ^ 2) ^ ((1 : ℝ) / 3)
    let B := type21Basis 0 γ₂ δ₁ 0; let z₀ := type21Pt 0 γ₂ δ₁ 0 0 s 2
    let Z := {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0}
    B.IsStochastic ∧ γ₂ ≠ 0 ∧ c = 1 / 4 ∧ B.femaleCoord z₀ 0 = 0 ∧
      |B.femaleCoord z₀ 1 * B.maleCoord z₀ 0| = c⁻¹ ∧
      (∀ t : ℕ, B.maleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 0 ≠ 0) ∧ Z = {t : ℕ | Odd t} ∧
      Z.Infinite ∧ gonosomalOp (K := ℝ) z₀ = type21Pt 0 γ₂ δ₁ 0 s 0 s ∧
      (gonosomalOp (K := ℝ))^[2] z₀ = type21Pt 0 γ₂ δ₁ 0 0 2 2 := by
  dsimp only; set B := type21Basis 0 (1 / 2) (1 / 2) 0; set z₀ := type21Pt 0 (1 / 2) (1 / 2) 0 0 s 2
  set p := type21Pt 0 (1 / 2) (1 / 2) 0 0 2 2; set q := type21Pt 0 (1 / 2) (1 / 2) 0 2 0 2
  have hc : ((1 / 2 : ℝ) * (1 / 2) ^ 2 * (1 - 0 - 1 / 2) * (1 - 1 / 2 - 0) ^ 2) ^
      ((1 : ℝ) / 3) = 1 / 4 := by
    rw [show (1 / 2 : ℝ) * (1 / 2) ^ 2 * (1 - 0 - 1 / 2) * (1 - 1 / 2 - 0) ^ 2 =
      (1 / 4 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hs0 : s ≠ 0 := fun h ↦ by rw [h] at hs; norm_num at hs
  have h1 : gonosomalOp (K := ℝ) z₀ = type21Pt 0 (1 / 2) (1 / 2) 0 s 0 s := by
    rw [type21Basis_gonosomalOp, type21Pt_eq_iff]; exact ⟨by ring, by ring, by ring⟩
  have h2 : (gonosomalOp (K := ℝ))^[2] z₀ = p := by
    rw [Function.iterate_succ_apply', Function.iterate_one, h1, type21Basis_gonosomalOp,
      type21Pt_eq_iff]; exact ⟨by ring, by linarith, by linarith⟩
  have hpq : gonosomalOp (K := ℝ) p = q ∧ gonosomalOp (K := ℝ) q = p := by
    constructor <;> (rw [type21Basis_gonosomalOp, type21Pt_eq_iff]; norm_num)
  have hit : ∀ k : ℕ, (gonosomalOp (K := ℝ))^[2 * (k + 1)] z₀ = p ∧
      (gonosomalOp (K := ℝ))^[2 * (k + 1) + 1] z₀ = q := fun k ↦ by
    induction k with
    | zero => exact ⟨h2, by rw [Function.iterate_succ_apply', h2, hpq.1]⟩
    | succ k ih =>
      have hev : (gonosomalOp (K := ℝ))^[2 * (k + 2)] z₀ = p := by
        rw [show 2 * (k + 2) = (2 * (k + 1) + 1) + 1 by omega, Function.iterate_succ_apply',
          ih.2, hpq.2]
      exact ⟨hev, by rw [Function.iterate_succ_apply', hev, hpq.1]⟩
  have hset : {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0} =
      {t : ℕ | Odd t} := Set.ext fun t ↦ by
    simp only [Set.mem_ofPred_eq]; rcases Nat.even_or_odd t with ⟨_ | k, rfl⟩ | ⟨_ | k, rfl⟩
    · exact iff_of_false (by simpa [B, z₀] using hs0) (fun ⟨m, hm⟩ ↦ by omega)
    · rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, (hit k).1]
      exact iff_of_false (by simp [B, p]) (fun ⟨m, hm⟩ ↦ by omega)
    · exact iff_of_true (by simp [B, h1]) ⟨0, rfl⟩
    · rw [(hit k).2]; exact iff_of_true (by simp [B, q]) ⟨k + 1, rfl⟩
  have hinf : {t : ℕ | Odd t}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 2 * k + 1)
      (fun a b h ↦ by dsimp only at h; omega) (fun k ↦ ⟨k, rfl⟩)
  have habs : |s * 2| = 4 := by rw [← sq_eq_sq₀ (abs_nonneg _) (by norm_num), sq_abs]; nlinarith
  refine ⟨type21Basis_isStochastic (by norm_num), by norm_num, hc, by simp [B, z₀],
    by rw [hc]; simpa [B, z₀] using habs, fun t ↦ ?_, hset, hset ▸ hinf, h1, h2⟩
  rcases Nat.even_or_odd t with ⟨_ | k, rfl⟩ | ⟨_ | k, rfl⟩
  · simp [B, z₀]
  · rw [show k + 1 + (k + 1) = 2 * (k + 1) by omega, (hit k).1]; simp [B, p]
  · simpa [B, h1] using hs0
  · rw [(hit k).2]; simp [B, q]

/-- At `(γ₁, γ₂, δ₁, δ₂) = (0, 1/2, 1/2, 0)` (`c = 1/4`), `z₀ = (0, 2, 2)` has infinite zero set
`{t | Odd t}` and `W^[2](z₀) = (0, 2, 2) ≠ (0, 1/2, 1/2) = (0, γ₂ δ₁ δ / c, γ δ₁ δ / c)`. -/
theorem type21_alternating_even_iterate_ne_unsquared_cube_root :
    let γ₂ : ℝ := 1 / 2; let γ : ℝ := 1 - 0 - γ₂; let δ₁ : ℝ := 1 / 2; let δ : ℝ := 1 - δ₁ - 0
    let c : ℝ := (γ₂ * δ₁ ^ 2 * γ * δ ^ 2) ^ ((1 : ℝ) / 3)
    let B := type21Basis 0 γ₂ δ₁ 0; let z₀ := type21Pt 0 γ₂ δ₁ 0 0 2 2
    let Z := {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0}
    let w := type21Pt 0 γ₂ δ₁ 0 0 (γ₂ * δ₁ * δ / c) (γ * δ₁ * δ / c)
    B.IsStochastic ∧ γ₂ ≠ 0 ∧ c = 1 / 4 ∧ B.femaleCoord z₀ 0 = 0 ∧
      |B.femaleCoord z₀ 1 * B.maleCoord z₀ 0| = c⁻¹ ∧
      (∀ t : ℕ, B.maleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 0 ≠ 0) ∧
      Z = {t : ℕ | Odd t} ∧ Z.Infinite ∧ (gonosomalOp (K := ℝ))^[2] z₀ = z₀ ∧
      w = type21Pt 0 γ₂ δ₁ 0 0 (1 / 2) (1 / 2) ∧ (gonosomalOp (K := ℝ))^[2] z₀ ≠ w := by
  dsimp only; obtain ⟨hst, hγ₂, hc, hx₁, habs, hy, hZ, hinf, _, hW2⟩ :=
    alternating_branch_props (s := 2) (by norm_num)
  exact ⟨hst, hγ₂, hc, hx₁, habs, hy, hZ, hinf, hW2, by rw [hc, type21Pt_eq_iff]; norm_num,
    by rw [hW2, hc, ne_eq, type21Pt_eq_iff]; norm_num⟩

/-- On the same alternating algebra (`c = 1/4`), `z₀ = (0, -2, 2)` satisfies `|x₂^{(0)} y^{(0)}| =
c⁻¹` and `W^[1](z₀) = (-2, 0, -2) ≠ (2, 0, 2) = (δ₁ / c, 0, δ / c)`. -/
theorem type21_alternating_neg_branch_step_one_ne_pos_formula :
    let γ₂ : ℝ := 1 / 2; let γ : ℝ := 1 - 0 - γ₂; let δ₁ : ℝ := 1 / 2; let δ : ℝ := 1 - δ₁ - 0
    let c : ℝ := (γ₂ * δ₁ ^ 2 * γ * δ ^ 2) ^ ((1 : ℝ) / 3)
    let B := type21Basis 0 γ₂ δ₁ 0; let z₀ := type21Pt 0 γ₂ δ₁ 0 0 (-2) 2
    let Z := {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0}
    let w := type21Pt 0 γ₂ δ₁ 0 (δ₁ / c) 0 (δ / c)
    B.IsStochastic ∧ γ₂ ≠ 0 ∧ c = 1 / 4 ∧ B.femaleCoord z₀ 0 = 0 ∧
      |B.femaleCoord z₀ 1 * B.maleCoord z₀ 0| = c⁻¹ ∧
      (∀ t : ℕ, B.maleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 0 ≠ 0) ∧
      Z = {t : ℕ | Odd t} ∧ Z.Infinite ∧
      (gonosomalOp (K := ℝ))^[1] z₀ = type21Pt 0 γ₂ δ₁ 0 (-2) 0 (-2) ∧
      w = type21Pt 0 γ₂ δ₁ 0 2 0 2 ∧ (gonosomalOp (K := ℝ))^[1] z₀ ≠ w := by
  dsimp only; obtain ⟨hst, hγ₂, hc, hx₁, habs, hy, hZ, hinf, hW1, _⟩ :=
    alternating_branch_props (s := -2) (by norm_num)
  exact ⟨hst, hγ₂, hc, hx₁, habs, hy, hZ, hinf, by simpa using hW1,
    by rw [hc, type21Pt_eq_iff]; norm_num,
    by rw [Function.iterate_one, hW1, hc, ne_eq, type21Pt_eq_iff]; norm_num⟩

/-- At `(γ₁, γ₂, δ₁, δ₂) = (1/5, 3/10, 1/10, 2/5)`, `zStar = (1/2, 3/2, 2)` (`ϖ = 4`) is a fixed
point of `W` with `y^{(t)} = 2 ≠ 0` and finite `{t | x₂^{(t)} = 0} = ∅`, so `W^[t](zStar) ↛ 0`. -/
theorem type21_fixedPt_finite_zero_locus_not_tendsto_zero :
    let γ₁ : ℝ := 1 / 5; let γ₂ : ℝ := 3 / 10; let δ₁ : ℝ := 1 / 10; let δ₂ : ℝ := 2 / 5
    let B := type21Basis γ₁ γ₂ δ₁ δ₂; let zStar := type21Pt γ₁ γ₂ δ₁ δ₂ (1 / 2) (3 / 2) 2
    let Z := {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] zStar) 1 = 0}
    B.IsStochastic ∧ γ₁ ≠ δ₂ ∧ zStar ∈ B.nonnegCone ∧ B.weight zStar = 4 ∧
      Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar ∧
      (∀ t : ℕ, B.maleCoord ((gonosomalOp (K := ℝ))^[t] zStar) 0 = 2) ∧ Z = ∅ ∧ Z.Finite ∧
      ¬ Filter.Tendsto (fun t ↦ (gonosomalOp (K := ℝ))^[t] zStar) Filter.atTop (nhds 0) := by
  dsimp only; set B := type21Basis (1 / 5) (3 / 10) (1 / 10) (2 / 5)
  set zStar := type21Pt (1 / 5) (3 / 10) (1 / 10) (2 / 5) (1 / 2) (3 / 2) 2
  have hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar := by
    change gonosomalOp (K := ℝ) _ = _; rw [type21Basis_gonosomalOp, type21Pt_eq_iff]; norm_num
  have hne : zStar ≠ 0 := fun h0 ↦ absurd (congrArg (fun u ↦ u (.inr 0)) h0 : (2 : ℝ) = 0)
    (by norm_num)
  have hempty : {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] zStar) 1 = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht ↦ by
      rw [Set.mem_ofPred_eq, hfix.iterate t] at ht; simp [B, zStar] at ht
  exact ⟨type21Basis_isStochastic (by norm_num), by norm_num,
    type21Pt_mem_nonnegCone (by norm_num), by rw [type21Basis_weight]; norm_num, hfix,
    fun t ↦ by rw [hfix.iterate t]; simp [B, zStar],
    hempty, hempty ▸ Set.finite_empty, not_tendsto_zero_of_isFixedPt_ne_zero hfix hne⟩

/-- At `(γ₁, γ₂, δ₁, δ₂) = (1/4, 1/4, 0, 1/4)` (`γ₁ = δ₂`, `γ₂ ≠ 0`, `δ₁ = 0`), `z₀ = (0, 1/2, 1/2)`
satisfies `V^[t](z₀) = (0, 1/4, 3/4) ≠ (γ₁, 0, γ)` for all `t ≥ 1`. -/
theorem type21_repeated_root_offDiag_normalizedOp_ne_swapped_limit :
    let γ₁ : ℝ := 1 / 4; let γ₂ : ℝ := 1 / 4; let γ : ℝ := 1 - γ₁ - γ₂; let δ₂ : ℝ := 1 / 4
    let B := type21Basis γ₁ γ₂ 0 δ₂; let z₀ := type21Pt γ₁ γ₂ 0 δ₂ 0 (1 / 2) (1 / 2)
    let Z := {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0}
    B.IsStochastic ∧ γ₁ = δ₂ ∧ γ₁ < 1 ∧ γ₂ * (0 : ℝ) = 0 ∧ γ₂ ≠ 0 ∧ (0 : ℝ) = 0 ∧
      z₀ ∈ B.interiorSimplex ∧ (∀ t : ℕ, 0 < B.maleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 0) ∧
      Z = ∅ ∧ Z.Finite ∧
      (∀ t : ℕ, 1 ≤ t → B.normalizedOp^[t] z₀ = type21Pt γ₁ γ₂ 0 δ₂ 0 (1 / 4) (3 / 4)) ∧
      type21Pt γ₁ γ₂ 0 δ₂ 0 (1 / 4) (3 / 4) ≠ type21Pt γ₁ γ₂ 0 δ₂ γ₁ 0 γ := by
  dsimp only; obtain ⟨hint, hy, hempty, hVt⟩ :=
    type21_x₁_zero_dynamics (γ₁ := 1 / 4) (γ₂ := 1 / 4) (δ₂ := 1 / 4) (by norm_num) (by norm_num)
  exact ⟨type21Basis_isStochastic (by norm_num), rfl, by norm_num, by norm_num, by norm_num, rfl,
    hint, hy, hempty, hempty ▸ Set.finite_empty,
    fun t ht ↦ by rw [hVt t ht, type21Pt_eq_iff]; norm_num,
    by rw [ne_eq, type21Pt_eq_iff]; norm_num⟩

/-- At `(γ₁, γ₂, δ₁, δ₂) = (0, 1/2, 1/2, 0)` (`|λ₁| = |λ₂| = 1/2`), `z₀ = (1/4, 1/2, 1/4) ∈ S^{2,1}`
has `x₂^{(t)}, y^{(t)} > 0` for all `t`, while `V^[t](z₀)` alternates between `(1/3, 1/6, 1/2)` and
`(1/6, 1/3, 1/2)`. -/
theorem type21_equal_modulus_eigenvalues_normalizedOp_not_convergent :
    let B := type21Basis 0 (1 / 2) (1 / 2) 0
    let z₀ := type21Pt 0 (1 / 2) (1 / 2) 0 (1 / 4) (1 / 2) (1 / 4)
    let p₁ := type21Pt 0 (1 / 2) (1 / 2) 0 (1 / 3) (1 / 6) (1 / 2)
    let p₂ := type21Pt 0 (1 / 2) (1 / 2) 0 (1 / 6) (1 / 3) (1 / 2)
    let Z := {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0}
    B.IsStochastic ∧ (1 / 2 : ℝ) * (1 / 2) = 1 / 4 ∧ z₀ ∈ B.interiorSimplex ∧
      (∀ t : ℕ, 0 < B.maleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 0) ∧
      (∀ t : ℕ, 0 < B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1) ∧ Z = ∅ ∧ Z.Finite ∧
      (∀ k : ℕ, B.normalizedOp^[2 * k + 1] z₀ = p₁) ∧
      (∀ k : ℕ, B.normalizedOp^[2 * k + 2] z₀ = p₂) ∧
      ¬ ∃ L, Filter.Tendsto (fun t ↦ B.normalizedOp^[t] z₀) Filter.atTop (nhds L) := by
  dsimp only; set B := type21Basis 0 (1 / 2) (1 / 2) 0
  set z₀ := type21Pt 0 (1 / 2) (1 / 2) 0 (1 / 4) (1 / 2) (1 / 4)
  set p₁ := type21Pt 0 (1 / 2) (1 / 2) 0 (1 / 3) (1 / 6) (1 / 2)
  set p₂ := type21Pt 0 (1 / 2) (1 / 2) 0 (1 / 6) (1 / 3) (1 / 2)
  have hposW : ∀ t : ℕ, ∃ x₁ x₂ y : ℝ, 0 < x₁ ∧ 0 < x₂ ∧ 0 < y ∧
      (gonosomalOp (K := ℝ))^[t] z₀ = type21Pt 0 (1 / 2) (1 / 2) 0 x₁ x₂ y := fun t ↦ by
    induction t with
    | zero => exact ⟨1 / 4, 1 / 2, 1 / 4, by norm_num, by norm_num, by norm_num, rfl⟩
    | succ t ih =>
      obtain ⟨x₁, x₂, y, hx₁, hx₂, hy, hEq⟩ := ih
      refine ⟨x₂ * y / 2, x₁ * y / 2, (x₁ + x₂) * y / 2, by positivity, by positivity,
        by positivity, ?_⟩
      rw [Function.iterate_succ_apply', hEq, type21Basis_gonosomalOp, type21Pt_eq_iff]
      exact ⟨by ring, by ring, by ring⟩
  have hV : B.normalizedOp z₀ = p₁ ∧ B.normalizedOp p₁ = p₂ ∧ B.normalizedOp p₂ = p₁ := by
    refine ⟨?_, ?_, ?_⟩ <;>
      (rw [type21Basis_normalizedOp (by norm_num) (by norm_num), type21Pt_eq_iff]; norm_num)
  have hosc : ∀ k : ℕ, B.normalizedOp^[2 * k + 1] z₀ = p₁ ∧ B.normalizedOp^[2 * k + 2] z₀ = p₂ :=
    fun k ↦ by
      induction k with
      | zero => exact ⟨by simpa using hV.1, by rw [show (2 * 0 + 2 : ℕ) = 1 + 1 by rfl,
          Function.iterate_succ_apply', Function.iterate_one, hV.1, hV.2.1]⟩
      | succ k ih =>
        have ho : B.normalizedOp^[2 * (k + 1) + 1] z₀ = p₁ := by
          rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, Function.iterate_succ_apply',
            ih.2, hV.2.2]
        exact ⟨ho, by rw [show 2 * (k + 1) + 2 = (2 * (k + 1) + 1) + 1 by omega,
          Function.iterate_succ_apply', ho, hV.2.1]⟩
  have hx₂_pos : ∀ t : ℕ, 0 < B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 := fun t ↦ by
    obtain ⟨_, x₂, _, _, hx₂, _, hEq⟩ := hposW t; simpa [B, hEq] using hx₂
  have hempty : {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0} = ∅ :=
    Set.eq_empty_of_forall_notMem fun t ht ↦ (hx₂_pos t).ne' ht
  refine ⟨type21Basis_isStochastic (by norm_num), by norm_num,
    type21Pt_mem_interiorSimplex (by norm_num),
    fun t ↦ by obtain ⟨_, _, y, _, _, hy, hEq⟩ := hposW t; simpa [B, hEq] using hy,
    hx₂_pos, hempty, hempty ▸ Set.finite_empty,
    fun k ↦ (hosc k).1, fun k ↦ (hosc k).2, fun ⟨L, hL⟩ ↦ ?_⟩
  have hsub (c : ℕ) : Filter.Tendsto (fun k ↦ B.normalizedOp^[2 * k + c] z₀)
      Filter.atTop (nhds L) :=
    hL.comp (Filter.tendsto_atTop_mono (fun _ ↦ by dsimp only [id]; omega) Filter.tendsto_id)
  have h1 := hsub 1; have h2 := hsub 2; simp only [hosc] at h1 h2
  have hc0 : (1 / 3 : ℝ) = 1 / 6 := (type21Pt_eq_iff.mp
    ((tendsto_nhds_unique tendsto_const_nhds h1).trans
      (tendsto_nhds_unique h2 tendsto_const_nhds))).1
  norm_num at hc0

/-- At `(γ₁, γ₂, δ₁, δ₂) = (1/5, 1/5, 0, 2/5)` (`|λ₁| = 1/5 < 2/5 = |λ₂|`), `z₀ = (0, 1/2, 1/2)`
gives `(γ₁ - λ₁) x₁^{(0)} + δ₁ x₂^{(0)} = 0` and `V^[t](z₀) = (0, 2/5, 3/5)` for all `t ≥ 1`. -/
theorem type21_distinct_eigenvalues_vanishing_ratio_denom :
    let γ₁ : ℝ := 1 / 5; let γ₂ : ℝ := 1 / 5; let δ₁ : ℝ := 0; let δ₂ : ℝ := 2 / 5
    let Δ : ℝ := (γ₁ - δ₂) ^ 2 + 4 * γ₂ * δ₁
    let lam₁ : ℝ := (γ₁ + δ₂ - Real.sqrt Δ) / 2; let lam₂ : ℝ := (γ₁ + δ₂ + Real.sqrt Δ) / 2
    let B := type21Basis γ₁ γ₂ δ₁ δ₂; let z₀ := type21Pt γ₁ γ₂ δ₁ δ₂ 0 (1 / 2) (1 / 2)
    B.IsStochastic ∧ |lam₁| = 1 / 5 ∧ |lam₂| = 2 / 5 ∧ |lam₁| < |lam₂| ∧
      z₀ ∈ B.interiorSimplex ∧ (∀ t : ℕ, 0 < B.maleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 0) ∧
      {t : ℕ | B.femaleCoord ((gonosomalOp (K := ℝ))^[t] z₀) 1 = 0} = ∅ ∧
      (γ₁ - lam₁) * B.femaleCoord z₀ 0 + δ₁ * B.femaleCoord z₀ 1 = 0 ∧
      ∀ t : ℕ, 1 ≤ t → B.normalizedOp^[t] z₀ = type21Pt γ₁ γ₂ δ₁ δ₂ 0 (2 / 5) (3 / 5) := by
  dsimp only
  have hsqrt : Real.sqrt (((1 / 5 : ℝ) - 2 / 5) ^ 2 + 4 * (1 / 5) * 0) = 1 / 5 := by
    rw [show ((1 / 5 : ℝ) - 2 / 5) ^ 2 + 4 * (1 / 5) * 0 = (1 / 5) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  obtain ⟨hint, hy, hempty, hVt⟩ :=
    type21_x₁_zero_dynamics (γ₁ := 1 / 5) (γ₂ := 1 / 5) (δ₂ := 2 / 5) (by norm_num) (by norm_num)
  exact ⟨type21Basis_isStochastic (by norm_num), by rw [hsqrt]; norm_num,
    by rw [hsqrt]; norm_num, by rw [hsqrt]; norm_num, hint, hy, hempty, by simp,
    fun t ht ↦ by rw [hVt t ht, type21Pt_eq_iff]; norm_num⟩

end Type21

/-! ### 3. Concrete type-`(2, 2)` hemophilia model and Section 5.3 counterexamples -/

section Hemophilia

/-- Female inheritance tensor for the type-`(2, 2)` diallelic hemophilia gonosomal algebra. -/
noncomputable def hemophiliaFemaleConst (μ η : ℝ) (i p k : Fin 2) : ℝ :=
  if i = 0 then
    if p = 0 then
      if k = 0 then (1 - μ) * (1 - η) / (2 - μ * η) else (μ + η - 2 * μ * η) / (2 - μ * η)
    else if k = 0 then 0 else (1 - μ) / (2 - μ)
  else if p = 0 then
    if k = 0 then (1 - μ) * (1 - η) / (4 - (1 + μ) * η) else (1 + μ - 2 * μ * η) / (4 - (1 + μ) * η)
  else if k = 0 then 0 else (1 - μ) / (3 - μ)
/-- Male inheritance tensor for the type-`(2, 2)` diallelic hemophilia gonosomal algebra. -/
noncomputable def hemophiliaMaleConst (μ η : ℝ) (i p r : Fin 2) : ℝ :=
  if i = 0 then
    if p = 0 then if r = 0 then (1 - μ) / (2 - μ * η) else μ / (2 - μ * η)
    else if r = 0 then (1 - μ) / (2 - μ) else μ / (2 - μ)
  else if p = 0 then if r = 0 then (1 - μ) / (4 - (1 + μ) * η) else (1 + μ) / (4 - (1 + μ) * η)
  else if r = 0 then (1 - μ) / (3 - μ) else (1 + μ) / (3 - μ)
/-- Coordinate algebra `GonosomalModel` of type `(2, 2)` for the hemophilia mutation model. -/
abbrev HemophiliaModel (μ η : ℝ) : Type :=
  GonosomalModel (hemophiliaFemaleConst μ η) (hemophiliaMaleConst μ η)
/-- Canonical gonosomal basis of `HemophiliaModel μ η` for mutation rates `0 ≤ μ ≤ 1`, `η ≤ 1`. -/
noncomputable def hemophiliaBasis (μ η : ℝ) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hη1 : η ≤ 1) :
    GonosomalBasis ℝ (HemophiliaModel μ η) 2 2 :=
  GonosomalModel.gonosomalBasis _ _ Nat.two_pos Nat.two_pos fun i p ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨p, rfl⟩ with rfl | rfl <;>
      simp only [Fin.sum_univ_two, hemophiliaFemaleConst, hemophiliaMaleConst,
        Fin.isValue, one_ne_zero, ↓reduceIte, zero_add] <;> repeat rw [← add_div]
    all_goals exact (div_eq_one_iff_eq (by nlinarith)).mpr (by ring)
/-- Point `(x₁, x₂, y₁, y₂)` in `HemophiliaModel μ η`. -/
noncomputable def hemophiliaPt (μ η x₁ x₂ y₁ y₂ : ℝ) : HemophiliaModel μ η :=
  GonosomalModel.ofPair _ _ (fun i ↦ if i = 0 then x₁ else x₂) (fun p ↦ if p = 0 then y₁ else y₂)

@[local simp] private lemma hemophilia_femaleCoord (μ η x₁ x₂ y₁ y₂ : ℝ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hη1 : η ≤ 1) (i : Fin 2) :
    (hemophiliaBasis μ η hμ0 hμ1 hη1).femaleCoord (hemophiliaPt μ η x₁ x₂ y₁ y₂) i =
      if i = 0 then x₁ else x₂ := by simp [hemophiliaBasis, hemophiliaPt]
@[local simp] private lemma hemophilia_maleCoord (μ η x₁ x₂ y₁ y₂ : ℝ)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hη1 : η ≤ 1) (p : Fin 2) :
    (hemophiliaBasis μ η hμ0 hμ1 hη1).maleCoord (hemophiliaPt μ η x₁ x₂ y₁ y₂) p =
      if p = 0 then y₁ else y₂ := by simp [hemophiliaBasis, hemophiliaPt]
private lemma hemophiliaPt_eq_iff {μ η x₁ x₂ y₁ y₂ x₁' x₂' y₁' y₂' : ℝ} :
    hemophiliaPt μ η x₁ x₂ y₁ y₂ = hemophiliaPt μ η x₁' x₂' y₁' y₂' ↔
      x₁ = x₁' ∧ x₂ = x₂' ∧ y₁ = y₁' ∧ y₂ = y₂' :=
  ⟨fun h ↦ ⟨congrArg (fun u ↦ u (.inl 0)) h, congrArg (fun u ↦ u (.inl 1)) h,
    congrArg (fun u ↦ u (.inr 0)) h, congrArg (fun u ↦ u (.inr 1)) h⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ by subst h1 h2 h3 h4; rfl⟩
private lemma hemophiliaBasis_isStochastic {μ η : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : (hemophiliaBasis μ η hμ0 hμ1 hη1).IsStochastic := by
  rw [GonosomalBasis.isStochastic_def]; refine ⟨fun i p k ↦ ?_, fun i p r ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨p, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl <;>
      simp only [hemophiliaBasis, hemophiliaFemaleConst, GonosomalModel.femaleConst_gonosomalBasis,
        Fin.isValue, one_ne_zero, ↓reduceIte, le_rfl] <;>
      exact div_nonneg (by nlinarith) (by nlinarith)
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨p, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      simp only [hemophiliaBasis, hemophiliaMaleConst, GonosomalModel.maleConst_gonosomalBasis,
        Fin.isValue, one_ne_zero, ↓reduceIte] <;>
      exact div_nonneg (by nlinarith) (by nlinarith)
private lemma hemophilia_eta_one_gonosomalOp {μ : ℝ} (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (x₁ x₂ y₁ y₂ : ℝ) :
    gonosomalOp (K := ℝ) (hemophiliaPt μ 1 x₁ x₂ y₁ y₂) = hemophiliaPt μ 1 0
      (((1 - μ) / (2 - μ) * x₁ + (1 - μ) / (3 - μ) * x₂) * (y₁ + y₂))
      (((1 - μ) / (2 - μ) * x₁ + (1 - μ) / (3 - μ) * x₂) * (y₁ + y₂))
      ((μ / (2 - μ) * x₁ + (1 + μ) / (3 - μ) * x₂) * (y₁ + y₂)) := by
  set B := hemophiliaBasis μ 1 hμ0 hμ1 le_rfl
  have hd2 : 2 - μ ≠ 0 := by linarith
  have hd3 : 3 - μ ≠ 0 := by linarith
  have h41 : (4 : ℝ) - (1 + μ) = 3 - μ := by ring
  refine B.ext_coord (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (fun r ↦ ?_)
  · rw [B.femaleCoord_gonosomalOp]; simp [B, hemophiliaBasis, hemophiliaFemaleConst, hemophiliaPt]
  · rw [B.femaleCoord_gonosomalOp, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [B, hemophilia_femaleCoord, hemophilia_maleCoord]
    simp only [hemophiliaBasis, hemophiliaFemaleConst, GonosomalModel.femaleConst_gonosomalBasis,
      Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, h41]; field_simp [hd2, hd3]; ring
  · rw [B.maleCoord_gonosomalOp, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨r, rfl⟩ with rfl | rfl <;>
      simp only [B, hemophilia_femaleCoord, hemophilia_maleCoord] <;>
      simp only [hemophiliaBasis, hemophiliaMaleConst, GonosomalModel.maleConst_gonosomalBasis,
        Fin.isValue, one_ne_zero, ↓reduceIte, mul_one, h41] <;> field_simp [hd2, hd3]
private lemma hemophiliaPt_mem_nonnegCone {μ η x₁ x₂ y₁ y₂ : ℝ}
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hη1 : η ≤ 1) (h : 0 ≤ x₁ ∧ 0 ≤ x₂ ∧ 0 ≤ y₁ ∧ 0 ≤ y₂) :
    hemophiliaPt μ η x₁ x₂ y₁ y₂ ∈ (hemophiliaBasis μ η hμ0 hμ1 hη1).nonnegCone :=
  ⟨Fin.forall_fin_two.mpr ⟨by simp [h.1], by simp [h.2.1]⟩,
   Fin.forall_fin_two.mpr ⟨by simp [h.2.2.1], by simp [h.2.2.2]⟩⟩

/-- At `μ = 3/4, η = 1`, `zStar = (0, 9/8, 9/8, 63/8) ∈ ℝ₊^4` satisfies
`|x₁/(2 - μ) + x₂/(3 - μ)| * |y₁ + y₂| = 9/2 ≤ 16 = 1/(1 - μ)^2` and `W^[n](zStar) = zStar ≠ 0`. -/
theorem hemophilia_eta_one_fixedPt_in_subcritical_region_not_tendsto_zero :
    let μ : ℝ := 3 / 4; let B := hemophiliaBasis μ 1 (by norm_num) (by norm_num) le_rfl
    let zStar := hemophiliaPt μ 1 0 (9 / 8) (9 / 8) (63 / 8)
    let q := |B.femaleCoord zStar 0 / (2 - μ) + B.femaleCoord zStar 1 / (3 - μ)| *
      |B.maleCoord zStar 0 + B.maleCoord zStar 1|
    B.IsStochastic ∧ zStar ∈ B.nonnegCone ∧ zStar ≠ 0 ∧
      Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar ∧ q = 9 / 2 ∧ 1 / (1 - μ) ^ 2 = 16 ∧
      q ≤ 1 / (1 - μ) ^ 2 ∧
      ¬ Filter.Tendsto (fun n ↦ (gonosomalOp (K := ℝ))^[n] zStar) Filter.atTop (nhds 0) := by
  dsimp only; set B := hemophiliaBasis (3 / 4) 1 (by norm_num) (by norm_num) le_rfl
  set zStar := hemophiliaPt (3 / 4) 1 0 (9 / 8) (9 / 8) (63 / 8)
  have hfix : Function.IsFixedPt (gonosomalOp (K := ℝ)) zStar := by
    change gonosomalOp (K := ℝ) _ = _
    rw [hemophilia_eta_one_gonosomalOp (by norm_num) (by norm_num), hemophiliaPt_eq_iff]; norm_num
  have hne : zStar ≠ 0 := fun h0 ↦ by
    have h : (9 / 8 : ℝ) = 0 := congrArg (fun u ↦ u (.inl 1)) h0; norm_num at h
  have hlhs : |B.femaleCoord zStar 0 / (2 - (3 / 4 : ℝ)) +
      B.femaleCoord zStar 1 / (3 - (3 / 4 : ℝ))| *
      |B.maleCoord zStar 0 + B.maleCoord zStar 1| = 9 / 2 := by
    simp only [B, zStar, hemophilia_femaleCoord, hemophilia_maleCoord, Fin.isValue, one_ne_zero,
      ↓reduceIte]; norm_num
  exact ⟨hemophiliaBasis_isStochastic (by norm_num) (by norm_num) zero_le_one le_rfl,
    hemophiliaPt_mem_nonnegCone (by norm_num) (by norm_num) le_rfl (by norm_num), hne, hfix,
    hlhs, by norm_num, by rw [hlhs]; norm_num, not_tendsto_zero_of_isFixedPt_ne_zero hfix hne⟩

/-- At `μ = 0, η = 1`, `z = (1/2, 0, 1/2, 0) ∈ S^{2,2}` gives `V_{0, 1}^[1](z) = (0, 1/2, 1/2, 0) ≠
(0, 1/3, 1/3, 1/3)`. -/
theorem hemophilia_eta_one_normalizedOp_step_one_ne_asymptotic_vec :
    let μ : ℝ := 0; let B := hemophiliaBasis μ 1 le_rfl zero_le_one le_rfl
    let z := hemophiliaPt μ 1 (1 / 2) 0 (1 / 2) 0
    let u := hemophiliaPt μ 1 0 ((1 - μ) / (3 - μ)) ((1 - μ) / (3 - μ)) ((1 + μ) / (3 - μ))
    B.IsStochastic ∧ z ∈ B.interiorSimplex ∧ B.normalizedOp^[1] z = hemophiliaPt μ 1 0 (1 / 2)
      (1 / 2) 0 ∧ u = hemophiliaPt μ 1 0 (1 / 3) (1 / 3) (1 / 3) ∧ B.normalizedOp^[1] z ≠ u := by
  dsimp only; set B := hemophiliaBasis 0 1 le_rfl zero_le_one le_rfl
  set z := hemophiliaPt 0 1 (1 / 2) 0 (1 / 2) 0
  have hint : z ∈ B.interiorSimplex := by
    refine ⟨⟨hemophiliaPt_mem_nonnegCone le_rfl zero_le_one le_rfl (by norm_num), ?_⟩, ?_⟩
    · rw [GonosomalBasis.weight_apply, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [B, z, hemophilia_femaleCoord, hemophilia_maleCoord, Fin.isValue, one_ne_zero,
        ↓reduceIte]; norm_num
    · rw [GonosomalBasis.mem_extinctionSet_iff]; rintro (hf | hm)
      · exact absurd (by simpa [B, z] using hf 0 : (1 / 2 : ℝ) = 0) (by norm_num)
      · exact absurd (by simpa [B, z] using hm 0 : (1 / 2 : ℝ) = 0) (by norm_num)
  have hW : gonosomalOp (K := ℝ) z = hemophiliaPt 0 1 0 (1 / 8) (1 / 8) 0 := by
    rw [hemophilia_eta_one_gonosomalOp le_rfl zero_le_one, hemophiliaPt_eq_iff]; norm_num
  have hV1 : B.normalizedOp^[1] z = hemophiliaPt 0 1 0 (1 / 2) (1 / 2) 0 := by
    rw [Function.iterate_one, GonosomalBasis.normalizedOp_def, hW, GonosomalBasis.weight_apply]
    refine B.ext_coord (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) (Fin.forall_fin_two.mpr ⟨?_, ?_⟩) <;>
      simp only [Fin.sum_univ_two, GonosomalBasis.femaleCoord_smul, GonosomalBasis.maleCoord_smul,
        B, hemophilia_femaleCoord, hemophilia_maleCoord, Fin.isValue, one_ne_zero, ↓reduceIte] <;>
      norm_num
  exact ⟨hemophiliaBasis_isStochastic le_rfl zero_le_one zero_le_one le_rfl, hint, hV1,
    by rw [hemophiliaPt_eq_iff]; norm_num, by rw [hV1, ne_eq, hemophiliaPt_eq_iff]; norm_num⟩

end Hemophilia
end Counterexamples
end Papers.arxiv_2304_01540
end
