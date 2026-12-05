module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shafiu Jibrin, James W. Swift,
   "On Second-Order Cone Functions", arXiv:2308.01360, https://arxiv.org/abs/2308.01360.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Papers.arxiv_2308_01360.Defs

import Mathlib.Analysis.Calculus.Deriv.Abs

/-!
# Positive-Definite Boundedness, Critical Points, and Maxima of Second-Order Cone Functions

Lower unboundedness of non-constant concave and second-order cone functions, smoothness and
gradient formulas for `socfQuad`, complete six-regime classification of upper boundedness, critical
points, and global maxima for positive-definite second-order cone functions, and the six-regime
`ℝ²` benchmark example from Section 2 of Shafiu Jibrin and James W. Swift, *On Second-Order Cone
Functions* (`arXiv:2308.01360`, lines 807–987).

## Main declarations

- **Quadratic-form bridges on `EuclideanSpace ℝ ι`**:
  `inner_toEuclideanLin_comm`, `inner_eq_of_toEuclideanLin_eq`, `posSemidef_inner_nonneg`,
  `posDef_inner_pos`, `inner_le_sqrt_mul_sqrt_of_eq`, `toEuclideanLin_inv_cancel`,
  `not_bddAbove_of_ray_slope_pos`.
- **Lower boundedness**: `not_bddBelow_range_of_concaveOn_univ`,
  `IsSOCF.not_bddBelow_range_of_exists_ne`, `not_bddBelow_range_socf_of_exists_ne`,
  `not_bddBelow_range_socfQuad_of_exists_ne`, `bddBelow_range_socfQuad_iff`.
- **Smoothness and gradients**: `hasGradientAt_socfQuad`, `differentiableAt_socfQuad`,
  `gradient_socfQuad`, `contDiff_socfQuad`, `not_differentiableAt_socfQuad_zero_at_xStar`,
  `isCriticalPoint_socfQuad_zero_xStar`, `isCriticalPoint_socfQuad_iff_of_pos`.
- **Positive-definite boundedness, critical points, and global maxima**:
  `bddAbove_range_socfQuad_iff_of_posDef`, `socfCritPt`, `socfCritPt_def`, `socfCritPt_zero_delta`,
  `socfCritPt_zero_vec`, `socfQuad_socfCritPt`, `socfQuad_le_socfCritPt`,
  `socfQuad_eq_max_iff_eq_socfCritPt`, `socfQuad_posDef_lt_one_delta_zero`,
  `socfQuad_posDef_eq_one_delta_zero`, `socfQuad_posDef_gt_one_delta_zero`,
  `socfQuad_posDef_lt_one_delta_pos`, `socfQuad_socfCritPt_eq_inner_socfCritPt_iff`,
  `socfQuad_socfCritPt_ne_inner_socfCritPt_fin_one`, `socfQuad_posDef_eq_one_delta_pos`,
  `socfQuad_posDef_gt_one_delta_pos`.
- **Six-regime `ℝ²` positive-definite benchmark**: `ex15Mat`, `ex15Mat_def`, `posDef_ex15Mat`,
  `ex15Mat_eigenvalues`, `ex15Mat_inv`, `ex15VecLeft`, `ex15VecLeft_def`, `inner_ex15VecLeft_inv`,
  `ex15VecMid`, `ex15VecMid_def`, `ex15Mat_inv_ex15VecMid`, `inner_ex15VecMid_inv`,
  `ex15VecRight`, `ex15VecRight_def`, `inner_ex15VecRight_inv`, `ex15_top_row_origin`,
  `ex15_top_mid_ray`, `ex15_bot_left_critPt`, `ex15_bot_mid_upperBound`,
  `ex15_right_col_not_bddAbove`.

## Source correspondence

Coverage of `socf.tex` (`arXiv:2308.01360`, lines 807–987):
- Lower unboundedness of non-constant SOCFs (line 807): `not_bddBelow_range_of_concaveOn_univ`,
  `IsSOCF.not_bddBelow_range_of_exists_ne`, `not_bddBelow_range_socf_of_exists_ne`,
  `not_bddBelow_range_socfQuad_of_exists_ne`, `bddBelow_range_socfQuad_iff`.
- Theorem 14 (`\label{fBoundedDef}`, lines 811–933): `socfCritPt`,
  `bddAbove_range_socfQuad_iff_of_posDef`, `socfQuad_posDef_lt_one_delta_zero` (part 1),
  `socfQuad_posDef_eq_one_delta_zero` (part 2), `socfQuad_posDef_gt_one_delta_zero` (part 3),
  `socfQuad_posDef_lt_one_delta_pos` (part 4), `socfQuad_posDef_eq_one_delta_pos` (part 5),
  `socfQuad_posDef_gt_one_delta_pos` (part 6), `gradient_socfQuad`, `contDiff_socfQuad`.
- Example 15 (`\label{ex:SOCF6}`, lines 965–987): `ex15Mat`, `posDef_ex15Mat`,
  `ex15Mat_eigenvalues`, `ex15Mat_inv`, `ex15VecLeft`, `ex15VecMid`, `ex15VecRight`,
  `ex15_top_row_origin`, `ex15_top_mid_ray`, `ex15_bot_left_critPt`, `ex15_bot_mid_upperBound`,
  `ex15_right_col_not_bddAbove`.
-/

@[expose] public section

open InnerProductSpace
open scoped Gradient Matrix MatrixOrder Topology

namespace Papers.arxiv_2308_01360

/-! ### Symmetric and positive-(semi)definite quadratic-form bridges -/

section QuadraticHelpers

private lemma inner_toEuclideanLin_eq_dotProduct {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ = star x.ofLp ⬝ᵥ M *ᵥ y.ofLp := by
  simp [PiLp.inner_apply, Matrix.toLpLin_apply, dotProduct, mul_comm]

/-- Self-adjointness of `M.toEuclideanLin` on `EuclideanSpace ℝ ι` for Hermitian `M`. -/
theorem inner_toEuclideanLin_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (x y : EuclideanSpace ℝ ι) :
    ⟪M.toEuclideanLin x, y⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
  rw [← LinearMap.adjoint_inner_left, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hM.eq]

/-- Rewrites `⟪u, M y⟫_ℝ = ⟪c, y⟫_ℝ` when `M` is Hermitian and `M u = c`. -/
theorem inner_eq_of_toEuclideanLin_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) {u c : EuclideanSpace ℝ ι}
    (hMu : M.toEuclideanLin u = c) (y : EuclideanSpace ℝ ι) :
    ⟪u, M.toEuclideanLin y⟫_ℝ = ⟪c, y⟫_ℝ := by
  rw [← inner_toEuclideanLin_comm hM u y, hMu]

/-- Nonnegativity of `⟪x, M x⟫_ℝ` on `EuclideanSpace ℝ ι` for positive-semidefinite `M`. -/
theorem posSemidef_inner_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    0 ≤ ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hM.dotProduct_mulVec_nonneg x.ofLp

private lemma posSemidef_inner_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = 0 ↔ M.toEuclideanLin x = 0 := by
  rw [inner_toEuclideanLin_eq_dotProduct, hM.dotProduct_mulVec_zero_iff]
  exact ⟨fun h ↦ by ext i; exact congrFun h i, fun h ↦ congrArg WithLp.ofLp h⟩

/-- Strict positivity of `⟪x, M x⟫_ℝ` for nonzero `x` when `M` is positive definite. -/
theorem posDef_inner_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) {x : EuclideanSpace ℝ ι} (hx : x ≠ 0) :
    0 < ⟪x, M.toEuclideanLin x⟫_ℝ := by
  rw [inner_toEuclideanLin_eq_dotProduct]
  exact hM.dotProduct_mulVec_pos fun h ↦ hx (by ext i; exact congrFun h i)

private lemma posDef_inner_eq_zero_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin x⟫_ℝ = 0 ↔ x = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  by_contra hx
  exact (posDef_inner_pos hM hx).ne' h

private lemma isHermitian_quad_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.IsHermitian) (a b : ℝ) (x y : EuclideanSpace ℝ ι) :
    ⟪a • x - b • y, M.toEuclideanLin (a • x - b • y)⟫_ℝ =
      a ^ 2 * ⟪x, M.toEuclideanLin x⟫_ℝ - 2 * a * b * ⟪x, M.toEuclideanLin y⟫_ℝ +
        b ^ 2 * ⟪y, M.toEuclideanLin y⟫_ℝ := by
  have hxy : ⟪y, M.toEuclideanLin x⟫_ℝ = ⟪x, M.toEuclideanLin y⟫_ℝ := by
    rw [real_inner_comm, inner_toEuclideanLin_comm hM]
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hxy]
  ring

private lemma inner_toEuclideanLin_sq_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (x y : EuclideanSpace ℝ ι) :
    ⟪x, M.toEuclideanLin y⟫_ℝ ^ 2 ≤
      ⟪x, M.toEuclideanLin x⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ := by
  by_cases hy0 : ⟪y, M.toEuclideanLin y⟫_ℝ = 0
  · simp [(posSemidef_inner_eq_zero_iff hM y).mp hy0]
  · have hy_pos : 0 < ⟪y, M.toEuclideanLin y⟫_ℝ :=
      lt_of_le_of_ne (posSemidef_inner_nonneg hM y) (Ne.symm hy0)
    have hquad := posSemidef_inner_nonneg hM
      (⟪y, M.toEuclideanLin y⟫_ℝ • x - ⟪x, M.toEuclideanLin y⟫_ℝ • y)
    rw [isHermitian_quad_sub hM.isHermitian] at hquad
    have hfac : 0 ≤ ⟪y, M.toEuclideanLin y⟫_ℝ *
        (⟪x, M.toEuclideanLin x⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ -
          ⟪x, M.toEuclideanLin y⟫_ℝ ^ 2) := by linarith
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hfac hy_pos)

/-- Positive-semidefinite Cauchy–Schwarz bound `⟪c, y⟫_ℝ ≤ √⟪c, u⟫_ℝ * √⟪y, M y⟫_ℝ` whenever
`M u = c`. -/
theorem inner_le_sqrt_mul_sqrt_of_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) {u c : EuclideanSpace ℝ ι}
    (hMu : M.toEuclideanLin u = c) (y : EuclideanSpace ℝ ι) :
    ⟪c, y⟫_ℝ ≤ √⟪c, u⟫_ℝ * √⟪y, M.toEuclideanLin y⟫_ℝ := by
  have hx := posSemidef_inner_nonneg hM u
  have hy := posSemidef_inner_nonneg hM y
  have hsq := inner_toEuclideanLin_sq_le hM u y
  rw [inner_eq_of_toEuclideanLin_eq hM.isHermitian hMu y] at hsq
  rw [inner_eq_of_toEuclideanLin_eq hM.isHermitian hMu u] at hx hsq
  exact (le_abs_self _).trans
    (by rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul hx]; exact Real.sqrt_le_sqrt hsq)

private lemma inner_toEuclideanLin_sq_eq_iff_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosDef) (x : EuclideanSpace ℝ ι)
    {y : EuclideanSpace ℝ ι} (hy : y ≠ 0) :
    ⟪x, M.toEuclideanLin y⟫_ℝ ^ 2 =
      ⟪x, M.toEuclideanLin x⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ ↔
        ⟪y, M.toEuclideanLin y⟫_ℝ • x = ⟪x, M.toEuclideanLin y⟫_ℝ • y := by
  have hy_pos : 0 < ⟪y, M.toEuclideanLin y⟫_ℝ := posDef_inner_pos hM hy
  rw [← sub_eq_zero (a := _ • x), ← posDef_inner_eq_zero_iff hM,
    isHermitian_quad_sub hM.isHermitian]
  have hfac :
      ⟪y, M.toEuclideanLin y⟫_ℝ ^ 2 * ⟪x, M.toEuclideanLin x⟫_ℝ -
        2 * ⟪y, M.toEuclideanLin y⟫_ℝ * ⟪x, M.toEuclideanLin y⟫_ℝ * ⟪x, M.toEuclideanLin y⟫_ℝ +
        ⟪x, M.toEuclideanLin y⟫_ℝ ^ 2 * ⟪y, M.toEuclideanLin y⟫_ℝ =
      ⟪y, M.toEuclideanLin y⟫_ℝ *
        (⟪x, M.toEuclideanLin x⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ -
          ⟪x, M.toEuclideanLin y⟫_ℝ ^ 2) := by ring
  rw [hfac, mul_eq_zero, or_iff_right hy_pos.ne', sub_eq_zero, eq_comm]

/-- Right-inverse cancellation `M (M⁻¹ x) = x` on `EuclideanSpace ℝ ι` for invertible `M`. -/
theorem toEuclideanLin_inv_cancel {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (x : EuclideanSpace ℝ ι) :
    M.toEuclideanLin (M⁻¹.toEuclideanLin x) = x := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  calc M.toEuclideanLin (M⁻¹.toEuclideanLin x)
      = (M * M⁻¹).toEuclideanLin x := by
          simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    _ = x := by rw [M.mul_nonsing_inv hdet]; simp [Matrix.toEuclideanLin]

private lemma toEuclideanLin_inv_cancel_left {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (x : EuclideanSpace ℝ ι) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin x) = x := by
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM
  calc M⁻¹.toEuclideanLin (M.toEuclideanLin x)
      = (M⁻¹ * M).toEuclideanLin x := by
          simp only [Matrix.toEuclideanLin, ← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    _ = x := by rw [M.nonsing_inv_mul hdet]; simp [Matrix.toEuclideanLin]

/-- Any direction `u` with positive asymptotic slope `√⟪u, M u⟫_ℝ < ⟪c, u⟫_ℝ` certifies that
`socfQuad c d δ M xStar` is not bounded above. -/
theorem not_bddAbove_of_ray_slope_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar u : EuclideanSpace ℝ ι)
    (hslope : √⟪u, M.toEuclideanLin u⟫_ℝ < ⟪c, u⟫_ℝ) :
    ¬ BddAbove (Set.range (socfQuad c d δ M xStar)) := by
  rintro ⟨B, hB⟩
  set m : ℝ := ⟪u, M.toEuclideanLin u⟫_ℝ
  set q : ℝ := ⟪c, u⟫_ℝ
  have hm0 : 0 ≤ m := posSemidef_inner_nonneg hM u
  have hd_pos : 0 < q - √m := sub_pos.mpr hslope
  set t : ℝ := max 0 ((B - (⟪c, xStar⟫_ℝ + d - |δ|) + 1) / (q - √m))
  have ht0 : 0 ≤ t := le_max_left _ _
  have htr : (B - (⟪c, xStar⟫_ℝ + d - |δ|) + 1) / (q - √m) ≤ t := le_max_right _ _
  have hsqrt_le : √(δ ^ 2 + ⟪(xStar + t • u) - xStar,
      M.toEuclideanLin ((xStar + t • u) - xStar)⟫_ℝ) ≤ |δ| + t * √m := by
    rw [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← Real.sqrt_sq (by positivity : 0 ≤ |δ| + t * √m)]
    refine Real.sqrt_le_sqrt ?_
    change δ ^ 2 + t * (t * m) ≤ (|δ| + t * √m) ^ 2
    have hsm : (√m) ^ 2 = m := Real.sq_sqrt hm0
    have hcross : 0 ≤ 2 * |δ| * t * √m := by positivity
    calc δ ^ 2 + t * (t * m) = |δ| ^ 2 + t ^ 2 * (√m) ^ 2 := by rw [sq_abs, hsm]; ring
      _ ≤ (|δ| + t * √m) ^ 2 := by
            linarith [hcross,
              show (|δ| + t * √m) ^ 2 = |δ| ^ 2 + 2 * |δ| * t * √m + t ^ 2 * (√m) ^ 2 by ring]
  have hval : (⟪c, xStar⟫_ℝ + d - |δ|) + t * (q - √m) ≤
      socfQuad c d δ M xStar (xStar + t • u) := by
    rw [socfQuad_apply, inner_add_right, real_inner_smul_right]; linarith
  linarith [(div_le_iff₀ hd_pos).mp htr, hB ⟨xStar + t • u, rfl⟩]

end QuadraticHelpers

/-! ### Lower unboundedness of non-constant concave and second-order cone functions -/

section LowerBoundedness

private lemma not_bddBelow_of_concaveOn_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) {x₀ x₁ : E} (hlt : f x₁ < f x₀) :
    ¬ BddBelow (Set.range f) := by
  rintro ⟨B, hB⟩
  have hd : 0 < f x₀ - f x₁ := sub_pos.mpr hlt
  set t : ℝ := max 2 ((f x₀ - B + 1) / (f x₀ - f x₁))
  have ht2 : 2 ≤ t := le_max_left _ _
  have ht0 : 0 < t := by linarith
  have htr : (f x₀ - B + 1) / (f x₀ - f x₁) ≤ t := le_max_right _ _
  set z : E := x₀ + t • (x₁ - x₀)
  have hu : 0 ≤ 1 - 1 / t := sub_nonneg.mpr ((div_le_one ht0).mpr (by linarith))
  have hv : 0 ≤ 1 / t := by positivity
  have hcomb : (1 - 1 / t) • x₀ + (1 / t) • z = x₁ := by
    dsimp only [z]
    rw [smul_add, ← add_assoc, ← add_smul, sub_add_cancel, one_smul, smul_smul, one_div,
      inv_mul_cancel₀ ht0.ne', one_smul, add_sub_cancel]
  have hconc := hf.2 (Set.mem_univ x₀) (Set.mem_univ z) hu hv (by ring)
  rw [hcomb, smul_eq_mul, smul_eq_mul] at hconc
  have hmul : t * ((1 - 1 / t) * f x₀ + 1 / t * f z) ≤ t * f x₁ :=
    mul_le_mul_of_nonneg_left hconc ht0.le
  have hsimp : t * ((1 - 1 / t) * f x₀ + 1 / t * f z) = (t - 1) * f x₀ + f z := by field_simp
  rw [hsimp] at hmul
  linarith [(div_le_iff₀ hd).mp htr, hB ⟨z, rfl⟩]

/-- Any concave function on `Set.univ` over a real vector space that takes at least two distinct
values is not bounded below. -/
theorem not_bddBelow_range_of_concaveOn_univ {E : Type*} [AddCommGroup E] [Module ℝ E]
    {f : E → ℝ} (hf : ConcaveOn ℝ Set.univ f) (hne : ∃ x y, f x ≠ f y) :
    ¬ BddBelow (Set.range f) := by
  obtain ⟨x, y, hxy⟩ := hne
  exact (lt_or_gt_of_ne hxy).elim
    (not_bddBelow_of_concaveOn_lt hf) (not_bddBelow_of_concaveOn_lt hf)

/-- Every non-constant second-order cone function (`IsSOCF`) is not bounded below. -/
theorem IsSOCF.not_bddBelow_range_of_exists_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IsSOCF f) (hne : ∃ x y, f x ≠ f y) :
    ¬ BddBelow (Set.range f) := by
  obtain ⟨_, _, c, d, A, b, rfl⟩ := hf
  exact not_bddBelow_range_of_concaveOn_univ (concaveOn_socf c d A b) hne

/-- Any non-constant `socf c d A b` is not bounded below on `EuclideanSpace ℝ ι`. -/
theorem not_bddBelow_range_socf_of_exists_ne {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) (A : Matrix κ ι ℝ) (b : EuclideanSpace ℝ κ)
    (hne : ∃ x y, socf c d A b x ≠ socf c d A b y) :
    ¬ BddBelow (Set.range (socf c d A b)) :=
  not_bddBelow_range_of_concaveOn_univ (concaveOn_socf c d A b) hne

/-- For positive-semidefinite `M`, any non-constant `socfQuad c d δ M xStar` is not bounded
below. -/
theorem not_bddBelow_range_socfQuad_of_exists_ne {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι)
    (hne : ∃ x y, socfQuad c d δ M xStar x ≠ socfQuad c d δ M xStar y) :
    ¬ BddBelow (Set.range (socfQuad c d δ M xStar)) :=
  not_bddBelow_range_of_concaveOn_univ (concaveOn_socfQuad c d δ hM xStar) hne

/-- For positive-semidefinite `M`, `socfQuad c d δ M xStar` is bounded below if and only if it is
constant, which holds if and only if `c = 0` and `M = 0`. -/
theorem bddBelow_range_socfQuad_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (xStar : EuclideanSpace ℝ ι) :
    BddBelow (Set.range (socfQuad c d δ M xStar)) ↔ c = 0 ∧ M = 0 := by
  refine ⟨fun hB ↦ ?_, fun ⟨hc, hM0⟩ ↦ ?_⟩
  · have hconst : ∀ x, socfQuad c d δ M xStar x = socfQuad c d δ M xStar xStar := fun x ↦
      by_contra fun hne ↦
        not_bddBelow_range_socfQuad_of_exists_ne c d δ hM xStar ⟨x, xStar, hne⟩ hB
    have hM0 : M = 0 := by
      have hMy : ∀ y : EuclideanSpace ℝ ι, M.toEuclideanLin y = 0 := by
        intro y
        have hpos := hconst (xStar + y)
        have hneg := hconst (xStar - y)
        simp only [socfQuad_apply, add_sub_cancel_left, sub_sub_cancel_left, inner_add_right,
          inner_sub_right, map_neg, inner_neg_left, inner_neg_right, neg_neg, sub_self,
          inner_zero_left, add_zero, Real.sqrt_sq_eq_abs] at hpos hneg
        have hsq := congrArg (· ^ 2) (by linarith : √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) = |δ|)
        rw [Real.sq_sqrt (add_nonneg (sq_nonneg δ) (posSemidef_inner_nonneg hM y)),
          sq_abs] at hsq
        exact (posSemidef_inner_eq_zero_iff hM y).mp (by linarith)
      ext i j
      simpa [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct] using
        congrArg (fun v : EuclideanSpace ℝ ι ↦ v i) (hMy (EuclideanSpace.single j 1))
    have hc0 : c = 0 := by
      have hc_eq := hconst (xStar + c)
      have h0 : ∀ v : EuclideanSpace ℝ ι, (0 : Matrix ι ι ℝ).toEuclideanLin v = 0 := fun v ↦ by
        simp [Matrix.toEuclideanLin]
      simp only [hM0, socfQuad_apply, h0, inner_zero_right, add_zero, inner_add_right] at hc_eq
      have hcc : ⟪c, c⟫_ℝ = 0 := by linarith
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (real_inner_self_eq_norm_sq c ▸ hcc))
    exact ⟨hc0, hM0⟩
  · refine ⟨d - |δ|, ?_⟩
    rintro _ ⟨x, rfl⟩
    simp [hc, hM0, socfQuad_apply, Matrix.toEuclideanLin, Real.sqrt_sq_eq_abs]

end LowerBoundedness

/-! ### Differentiability, smoothness, gradient, and critical-point equation of `socfQuad` -/

section Calculus

/-- At every `x` satisfying `0 < δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ` for a Hermitian matrix `M`,
`socfQuad c d δ M xStar` has gradient
`c - (√(δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ))⁻¹ • M (x - xStar)`. -/
theorem hasGradientAt_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (xStar x : EuclideanSpace ℝ ι)
    (hpos : 0 < δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) :
    HasGradientAt (socfQuad c d δ M xStar)
      (c - (√(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ))⁻¹ •
        M.toEuclideanLin (x - xStar)) x := by
  let L : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι := M.toEuclideanLin.toContinuousLinearMap
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ y - xStar)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι)) x := (hasFDerivAt_id x).sub_const xStar
  have hL := L.hasFDerivAt.comp x hsub
  have hquad0 : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦
        ⟪y - xStar, M.toEuclideanLin (y - xStar)⟫_ℝ)
      (toDual ℝ (EuclideanSpace ℝ ι) ((2 : ℝ) • M.toEuclideanLin (x - xStar))) x := by
    refine (hsub.inner ℝ hL).congr_fderiv ?_
    ext v
    change ⟪x - xStar, M.toEuclideanLin v⟫_ℝ + ⟪v, M.toEuclideanLin (x - xStar)⟫_ℝ =
      ⟪(2 : ℝ) • M.toEuclideanLin (x - xStar), v⟫_ℝ
    rw [real_inner_smul_left, ← inner_toEuclideanLin_comm hM (x - xStar) v,
      real_inner_comm v (M.toEuclideanLin (x - xStar))]
    ring
  have hsqrt := (hquad0.const_add (δ ^ 2)).sqrt hpos.ne'
  have hc : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪c, y⟫_ℝ)
      (toDual ℝ (EuclideanSpace ℝ ι) c) x :=
    (toDual ℝ (EuclideanSpace ℝ ι) c).hasFDerivAt
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ ι ↦ ⟪c, y⟫_ℝ + d)
      (toDual ℝ (EuclideanSpace ℝ ι) c) x := hc.add_const d
  rw [hasGradientAt_iff_hasFDerivAt, socfQuad_def]
  refine (hlin.fun_sub hsqrt).congr_fderiv ?_
  ext v
  simp only [sub_apply, smul_apply, toDual_apply_apply, inner_sub_left, real_inner_smul_left,
    smul_eq_mul]
  have hne : √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) ≠ 0 :=
    (Real.sqrt_pos.mpr hpos).ne'
  field_simp

/-- At any `x` with `0 < δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ` and `M.IsHermitian`,
`socfQuad c d δ M xStar` is Fréchet differentiable. -/
theorem differentiableAt_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (xStar x : EuclideanSpace ℝ ι)
    (hpos : 0 < δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) :
    DifferentiableAt ℝ (socfQuad c d δ M xStar) x :=
  (hasGradientAt_socfQuad c d δ hM xStar x hpos).differentiableAt

/-- Gradient formula for `socfQuad c d δ M xStar` wherever
`0 < δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ` for Hermitian `M`. -/
theorem gradient_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.IsHermitian)
    (xStar x : EuclideanSpace ℝ ι)
    (hpos : 0 < δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) :
    gradient (socfQuad c d δ M xStar) x =
      c - (√(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ))⁻¹ •
        M.toEuclideanLin (x - xStar) :=
  (hasGradientAt_socfQuad c d δ hM xStar x hpos).gradient

/-- When `δ ≠ 0` and `M` is positive semidefinite, `socfQuad c d δ M xStar` is `C^∞`-smooth on all
of `EuclideanSpace ℝ ι`. -/
theorem contDiff_socfQuad {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : δ ≠ 0) {M : Matrix ι ι ℝ}
    (hM : M.PosSemidef) (xStar : EuclideanSpace ℝ ι) :
    ContDiff ℝ ⊤ (socfQuad c d δ M xStar) := by
  let L := M.toEuclideanLin.toContinuousLinearMap
  have hsub : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ ι ↦ x - xStar :=
    contDiff_id.sub contDiff_const
  have hquad : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ ι ↦
      δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ :=
    contDiff_const.add (hsub.inner ℝ (L.contDiff.comp hsub))
  have hlin : ContDiff ℝ ⊤ fun x : EuclideanSpace ℝ ι ↦ ⟪c, x⟫_ℝ + d :=
    (contDiff_const.inner ℝ contDiff_id).add contDiff_const
  rw [socfQuad_def]
  refine hlin.sub (contDiff_iff_contDiffAt.mpr fun x ↦ (hquad.contDiffAt).sqrt ?_)
  exact (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hδ) (posSemidef_inner_nonneg hM _)).ne'

/-- On a nonempty finite index type `ι`, when `M` is positive definite and `δ = 0`,
`socfQuad c d 0 M xStar` is not Fréchet differentiable at `xStar`. -/
theorem not_differentiableAt_socfQuad_zero_at_xStar {ι : Type*} [Fintype ι] [Nonempty ι]
    [DecidableEq ι] (c : EuclideanSpace ℝ ι) (d : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (xStar : EuclideanSpace ℝ ι) :
    ¬ DifferentiableAt ℝ (socfQuad c d 0 M xStar) xStar := by
  intro hf
  let i₀ : ι := Classical.arbitrary ι
  let v : EuclideanSpace ℝ ι := EuclideanSpace.single i₀ 1
  have hv0 : v ≠ 0 := fun h ↦ by simpa [v] using congrArg (fun u ↦ u i₀) h
  have hvM : 0 < ⟪v, M.toEuclideanLin v⟫_ℝ := posDef_inner_pos hM hv0
  set α : ℝ := √⟪v, M.toEuclideanLin v⟫_ℝ
  have hα : 0 < α := Real.sqrt_pos.mpr hvM
  have hg : DifferentiableAt ℝ (fun t : ℝ ↦ xStar + t • v) 0 :=
    (differentiableAt_const _).fun_add (differentiableAt_id.smul_const v)
  have hf0 : DifferentiableAt ℝ (socfQuad c d 0 M xStar) (xStar + (0 : ℝ) • v) := by
    simpa using hf
  have hcomp : DifferentiableAt ℝ ((socfQuad c d 0 M xStar) ∘ fun t : ℝ ↦ xStar + t • v) 0 :=
    DifferentiableAt.comp (0 : ℝ) hf0 hg
  change DifferentiableAt ℝ (fun t : ℝ ↦ socfQuad c d 0 M xStar (xStar + t • v)) 0 at hcomp
  have heq : (fun t : ℝ ↦ socfQuad c d 0 M xStar (xStar + t • v)) =
      fun t : ℝ ↦ (⟪c, xStar⟫_ℝ + d + t * ⟪c, v⟫_ℝ) - α * |t| := by
    ext t
    simp only [socfQuad_apply, sq (0 : ℝ), zero_mul, zero_add, add_sub_cancel_left,
      inner_add_right, real_inner_smul_left, real_inner_smul_right, map_smul]
    rw [show t * (t * ⟪v, M.toEuclideanLin v⟫_ℝ) = ⟪v, M.toEuclideanLin v⟫_ℝ * t ^ 2 by ring,
      Real.sqrt_mul hvM.le, Real.sqrt_sq_eq_abs]
    ring
  rw [heq] at hcomp
  have hlin : DifferentiableAt ℝ (fun t : ℝ ↦ ⟪c, xStar⟫_ℝ + d + t * ⟪c, v⟫_ℝ) 0 :=
    (differentiableAt_const _).fun_add (differentiableAt_id.mul_const _)
  have habs_mul : DifferentiableAt ℝ (fun t : ℝ ↦ α * |t|) 0 := by
    simpa only [sub_sub_cancel] using hlin.fun_sub hcomp
  have habs : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
    convert habs_mul.const_mul α⁻¹ using 1
    ext t; field_simp [hα.ne']
  exact not_differentiableAt_abs_zero habs

/-- For any positive-definite `M`, `xStar` is a critical point of `socfQuad c d 0 M xStar`. -/
theorem isCriticalPoint_socfQuad_zero_xStar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (xStar : EuclideanSpace ℝ ι) :
    IsCriticalPoint (socfQuad c d 0 M xStar) xStar := by
  by_cases hι : Nonempty ι
  · exact Or.inl (not_differentiableAt_socfQuad_zero_at_xStar c d hM xStar)
  · rw [not_nonempty_iff] at hι
    exact Or.inr (Subsingleton.elim _ _)

/-- For positive-definite `M`, at any point `x` where
`0 < δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ`, `x` is a critical point of `socfQuad c d δ M xStar`
if and only if `x - xStar = √(δ ^ 2 + ⟪x - xStar, M (x - xStar)⟫_ℝ) • M⁻¹ c`. -/
theorem isCriticalPoint_socfQuad_iff_of_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (xStar x : EuclideanSpace ℝ ι)
    (hpos : 0 < δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) :
    IsCriticalPoint (socfQuad c d δ M xStar) x ↔
      x - xStar =
        √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ) • M⁻¹.toEuclideanLin c := by
  set r : ℝ := √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ)
  have hr : 0 < r := Real.sqrt_pos.mpr hpos
  rw [isCriticalPoint_iff_of_differentiableAt
    (differentiableAt_socfQuad c d δ hM.isHermitian xStar x hpos),
    gradient_socfQuad c d δ hM.isHermitian xStar x hpos, sub_eq_zero, eq_comm]
  change r⁻¹ • M.toEuclideanLin (x - xStar) = c ↔ x - xStar = r • M⁻¹.toEuclideanLin c
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hMc : M.toEuclideanLin (x - xStar) = r • c := by
      calc M.toEuclideanLin (x - xStar) = r • (r⁻¹ • M.toEuclideanLin (x - xStar)) := by
            rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
        _ = r • c := by rw [h]
    calc x - xStar = M⁻¹.toEuclideanLin (M.toEuclideanLin (x - xStar)) :=
          (toEuclideanLin_inv_cancel_left hM.isUnit _).symm
      _ = r • M⁻¹.toEuclideanLin c := by rw [hMc, map_smul]
  · rw [h, map_smul, toEuclideanLin_inv_cancel hM.isUnit, smul_smul, inv_mul_cancel₀ hr.ne',
      one_smul]

end Calculus

/-! ### Positive-definite boundedness, critical points, and global maxima -/

section PosDefBoundedness

/-- For positive-definite `M`, `socfQuad c d δ M xStar` is bounded above if and only if
`⟪c, M⁻¹ c⟫_ℝ ≤ 1`. -/
theorem bddAbove_range_socfQuad_iff_of_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (xStar : EuclideanSpace ℝ ι) :
    BddAbove (Set.range (socfQuad c d δ M xStar)) ↔ ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ ≤ 1 := by
  set u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin c
  have hMu : M.toEuclideanLin u = c := toEuclideanLin_inv_cancel hM.isUnit c
  refine ⟨fun hB ↦ ?_, fun hle ↦ ?_⟩
  · by_contra hgt
    push Not at hgt
    have hq0 : 0 ≤ ⟪c, u⟫_ℝ := by linarith
    have hslope : √⟪u, M.toEuclideanLin u⟫_ℝ < ⟪c, u⟫_ℝ := by
      rw [hMu, real_inner_comm]
      conv_rhs => rw [← Real.sqrt_sq hq0]
      exact Real.sqrt_lt_sqrt hq0 (by nlinarith)
    exact not_bddAbove_of_ray_slope_pos c d δ hM.posSemidef xStar u hslope hB
  · refine ⟨⟪c, xStar⟫_ℝ + d, ?_⟩
    rintro _ ⟨x, rfl⟩
    set y : EuclideanSpace ℝ ι := x - xStar
    have hcy_le := inner_le_sqrt_mul_sqrt_of_eq hM.posSemidef hMu y
    have hy0 : 0 ≤ √⟪y, M.toEuclideanLin y⟫_ℝ := Real.sqrt_nonneg _
    have hq_le : √⟪c, u⟫_ℝ ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle
    have hsqrt_le : √⟪y, M.toEuclideanLin y⟫_ℝ ≤ √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg δ])
    have hx : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by dsimp only [y]; rw [inner_sub_right]; ring
    rw [socfQuad_apply, hx]
    nlinarith [mul_le_mul_of_nonneg_right hq_le hy0]

/-- Critical-point formula
`socfCritPt c δ M xStar = xStar + (δ / √(1 - ⟪c, M⁻¹ c⟫_ℝ)) • M⁻¹ c` for a positive-definite
second-order cone function in the regime `⟪c, M⁻¹ c⟫_ℝ < 1`. -/
noncomputable def socfCritPt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ ι :=
  xStar + (δ / √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ)) • M⁻¹.toEuclideanLin c
/-- Definitional unfolding of `socfCritPt`. -/
theorem socfCritPt_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    socfCritPt c δ M xStar =
      xStar + (δ / √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ)) • M⁻¹.toEuclideanLin c := rfl
@[simp, grind =]
theorem socfCritPt_zero_delta {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    socfCritPt c 0 M xStar = xStar := by simp [socfCritPt]
@[simp, grind =]
theorem socfCritPt_zero_vec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (δ : ℝ) (M : Matrix ι ι ℝ) (xStar : EuclideanSpace ℝ ι) :
    socfCritPt 0 δ M xStar = xStar := by simp [socfCritPt]

private lemma quad_socfCritPt_sub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (δ : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι) :
    δ ^ 2 + ⟪socfCritPt c δ M xStar - xStar,
        M.toEuclideanLin (socfCritPt c δ M xStar - xStar)⟫_ℝ =
      δ ^ 2 / (1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := by
  have h1q : 0 < 1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ := sub_pos.mpr hq
  have hs : 0 < √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := Real.sqrt_pos.mpr h1q
  rw [socfCritPt_def, add_sub_cancel_left, map_smul, toEuclideanLin_inv_cancel hM.isUnit,
    real_inner_smul_left, real_inner_smul_right, real_inner_comm c (M⁻¹.toEuclideanLin c)]
  field_simp [h1q.ne', hs.ne']
  rw [Real.sq_sqrt h1q.le]
  ring

/-- For positive-definite `M`, `⟪c, M⁻¹ c⟫_ℝ < 1`, and `0 ≤ δ`, evaluating `socfQuad c d δ M xStar`
at `socfCritPt c δ M xStar` yields `⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)`. -/
theorem socfQuad_socfCritPt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar (socfCritPt c δ M xStar) =
      ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := by
  have h1q : 0 < 1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ := sub_pos.mpr hq
  have hs : 0 < √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := Real.sqrt_pos.mpr h1q
  rw [socfQuad_apply, quad_socfCritPt_sub c δ hM hq xStar, socfCritPt_def, inner_add_right,
    real_inner_smul_right, Real.sqrt_div (sq_nonneg δ), Real.sqrt_sq hδ]
  have hsq : √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) =
      1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ := Real.mul_self_sqrt h1q.le
  field_simp [hs.ne']
  nlinarith [hsq]

private lemma brahmagupta_sqrt_bound {q δ s2 : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hδ : 0 ≤ δ)
    (hs2 : 0 ≤ s2) :
    (√q * √s2 + √(1 - q) * δ) ^ 2 + (√(1 - q) * √s2 - √q * δ) ^ 2 = δ ^ 2 + s2 ∧
      √q * √s2 + √(1 - q) * δ ≤ √(δ ^ 2 + s2) := by
  have ha2 : (√q) ^ 2 = q := Real.sq_sqrt hq0
  have hb2 : (√(1 - q)) ^ 2 = 1 - q := Real.sq_sqrt (sub_nonneg.mpr hq1)
  have hs : (√s2) ^ 2 = s2 := Real.sq_sqrt hs2
  have hid : (√q * √s2 + √(1 - q) * δ) ^ 2 + (√(1 - q) * √s2 - √q * δ) ^ 2 = δ ^ 2 + s2 := by
    nlinarith [ha2, hb2, hs]
  refine ⟨hid, ?_⟩
  rw [← Real.sqrt_sq (by positivity : 0 ≤ √q * √s2 + √(1 - q) * δ)]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (√(1 - q) * √s2 - √q * δ)])

/-- Global upper bound `socfQuad c d δ M xStar x ≤ ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)`
when `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ < 1`, and `0 ≤ δ`. -/
theorem socfQuad_le_socfCritPt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar x : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar x ≤ ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := by
  set u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin c
  set y : EuclideanSpace ℝ ι := x - xStar
  have hMu : M.toEuclideanLin u = c := toEuclideanLin_inv_cancel hM.isUnit c
  have hq0 : 0 ≤ ⟪c, u⟫_ℝ := posSemidef_inner_nonneg hM.inv.posSemidef c
  have hy0 : 0 ≤ ⟪y, M.toEuclideanLin y⟫_ℝ := posSemidef_inner_nonneg hM.posSemidef y
  have hcs := inner_le_sqrt_mul_sqrt_of_eq hM.posSemidef hMu y
  have hsqrt_le := (brahmagupta_sqrt_bound hq0 hq.le hδ hy0).2
  have hx : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by dsimp only [y]; rw [inner_sub_right]; ring
  rw [socfQuad_apply, hx]
  dsimp only [y] at hsqrt_le
  linarith

/-- For positive-definite `M`, `⟪c, M⁻¹ c⟫_ℝ < 1`, and `0 ≤ δ`, `socfQuad c d δ M xStar` attains
the upper bound `⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)` at `x` if and only if
`x = socfCritPt c δ M xStar`. -/
theorem socfQuad_eq_max_iff_eq_socfCritPt {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar x : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar x = ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) ↔
      x = socfCritPt c δ M xStar := by
  refine ⟨fun heq ↦ ?_, fun hx ↦ hx ▸ socfQuad_socfCritPt c d hδ hM hq xStar⟩
  set u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin c
  set y : EuclideanSpace ℝ ι := x - xStar
  set q : ℝ := ⟪c, u⟫_ℝ
  have hMu : M.toEuclideanLin u = c := toEuclideanLin_inv_cancel hM.isUnit c
  have huMu : ⟪u, M.toEuclideanLin u⟫_ℝ = q := by rw [hMu, real_inner_comm]
  have hq0 : 0 ≤ q := posSemidef_inner_nonneg hM.inv.posSemidef c
  have h1q : 0 < 1 - q := sub_pos.mpr hq
  have hy0 : 0 ≤ ⟪y, M.toEuclideanLin y⟫_ℝ := posSemidef_inner_nonneg hM.posSemidef y
  set a : ℝ := √q
  set b : ℝ := √(1 - q)
  set s : ℝ := √⟪y, M.toEuclideanLin y⟫_ℝ
  have hb_pos : 0 < b := Real.sqrt_pos.mpr h1q
  have hcs : ⟪c, y⟫_ℝ ≤ a * s := inner_le_sqrt_mul_sqrt_of_eq hM.posSemidef hMu y
  obtain ⟨hbf, hsqrt_le⟩ := brahmagupta_sqrt_bound hq0 hq.le hδ hy0
  change (a * s + b * δ) ^ 2 + (b * s - a * δ) ^ 2 = δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ at hbf
  change a * s + b * δ ≤ √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) at hsqrt_le
  have hx : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by dsimp only [y]; rw [inner_sub_right]; ring
  rw [socfQuad_apply, hx] at heq
  change ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ + d - √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) =
    ⟪c, xStar⟫_ℝ + d - δ * b at heq
  have hcs_eq : ⟪c, y⟫_ℝ = a * s := by linarith
  have hsq_eq := congrArg (· ^ 2)
    (by linarith : √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) = a * s + b * δ)
  rw [Real.sq_sqrt (by positivity)] at hsq_eq
  have hbs_eq : b * s = a * δ :=
    sub_eq_zero.mp (sq_eq_zero_iff.mp (by linarith : (b * s - a * δ) ^ 2 = 0))
  suffices hy_eq : y = (δ / b) • u by rw [socfCritPt_def, ← hy_eq]; dsimp only [y]; abel
  by_cases hs0 : s = 0
  · have hs2 : s ^ 2 = ⟪y, M.toEuclideanLin y⟫_ℝ := Real.sq_sqrt hy0
    have hy_zero : y = 0 := (posDef_inner_eq_zero_iff hM y).mp (by rw [hs0] at hs2; linarith)
    rcases mul_eq_zero.mp (by rw [← hbs_eq, hs0, mul_zero] : a * δ = 0) with ha0 | hδ0
    · have ha2 : a ^ 2 = q := Real.sq_sqrt hq0
      have hu_zero : u = 0 :=
        (posDef_inner_eq_zero_iff hM u).mp (huMu.trans (by rw [ha0] at ha2; linarith))
      rw [hy_zero, hu_zero, smul_zero]
    · rw [hy_zero, hδ0, zero_div, zero_smul]
  · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
    have hy_ne : y ≠ 0 := fun h ↦ hs0 (by simp [s, h])
    have ha_pos : 0 < a := by
      have had_pos : 0 < a * δ := hbs_eq ▸ mul_pos hb_pos hs_pos
      exact lt_of_le_of_ne (Real.sqrt_nonneg q)
        (fun ha0 ↦ by rw [← ha0, zero_mul] at had_pos; exact lt_irrefl 0 had_pos)
    have hMy : ⟪u, M.toEuclideanLin y⟫_ℝ = a * s := by
      rw [inner_eq_of_toEuclideanLin_eq hM.isHermitian hMu y, hcs_eq]
    have hcseq : ⟪u, M.toEuclideanLin y⟫_ℝ ^ 2 =
        ⟪u, M.toEuclideanLin u⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ := by
      rw [hMy, huMu, mul_pow, Real.sq_sqrt hq0, Real.sq_sqrt hy0]
    have hprop := (inner_toEuclideanLin_sq_eq_iff_of_posDef hM u hy_ne).mp hcseq
    have hprop' : (s ^ 2) • u = (a * s) • y := by
      have hs2 : s ^ 2 = ⟪y, M.toEuclideanLin y⟫_ℝ := Real.sq_sqrt hy0
      rwa [hs2, ← hMy]
    have hsu : s • u = a • y := by
      calc s • u = s⁻¹ • ((s ^ 2) • u) := by rw [smul_smul]; congr 1; field_simp [hs_pos.ne']
        _ = s⁻¹ • ((a * s) • y) := by rw [hprop']
        _ = a • y := by rw [smul_smul]; congr 1; field_simp [hs_pos.ne']
    have hs_val : s = (δ / b) * a := by
      calc s = b * s / b := by field_simp [hb_pos.ne']
        _ = (δ / b) * a := by rw [hbs_eq]; ring
    calc y = a⁻¹ • (a • y) := by rw [smul_smul, inv_mul_cancel₀ ha_pos.ne', one_smul]
      _ = a⁻¹ • (s • u) := by rw [← hsu]
      _ = (δ / b) • u := by rw [hs_val, smul_smul]; congr 1; field_simp [ha_pos.ne']

private lemma isCriticalPoint_socfQuad_zero_iff_eq_xStar {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ ≠ 1) (xStar x : EuclideanSpace ℝ ι) :
    IsCriticalPoint (socfQuad c d 0 M xStar) x ↔ x = xStar := by
  refine ⟨fun hcrit ↦ ?_, fun hx ↦ hx ▸ isCriticalPoint_socfQuad_zero_xStar c d hM xStar⟩
  by_contra hx
  have hpos : 0 < (0 : ℝ) ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ := by
    simpa using posDef_inner_pos hM (sub_ne_zero.mpr hx)
  have heq := (isCriticalPoint_socfQuad_iff_of_pos c d 0 hM xStar x hpos).mp hcrit
  set r : ℝ := √((0 : ℝ) ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos (Real.sqrt_pos.mpr hpos)
  have hr2 : r ^ 2 * (1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) = 0 := by
    have hsq : r ^ 2 = (0 : ℝ) ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ :=
      Real.sq_sqrt hpos.le
    change x - xStar = r • M⁻¹.toEuclideanLin c at heq
    rw [heq, map_smul, toEuclideanLin_inv_cancel hM.isUnit, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm] at hsq
    linarith
  exact hq (sub_eq_zero.mp ((mul_eq_zero.mp hr2).resolve_left hr2_pos.ne')).symm

/-- When `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ < 1`, and `δ = 0`, `xStar` is the unique critical
point and strict global maximizer of `socfQuad c d 0 M xStar`, with global maximum value
`⟪c, xStar⟫_ℝ + d`. -/
theorem socfQuad_posDef_lt_one_delta_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι) :
    (∀ x, IsCriticalPoint (socfQuad c d 0 M xStar) x ↔ x = xStar) ∧
      socfQuad c d 0 M xStar xStar = ⟪c, xStar⟫_ℝ + d ∧
      IsMaxOn (socfQuad c d 0 M xStar) Set.univ xStar ∧
      ∀ x, x ≠ xStar → socfQuad c d 0 M xStar x < socfQuad c d 0 M xStar xStar := by
  have hval : socfQuad c d 0 M xStar xStar = ⟪c, xStar⟫_ℝ + d := by simp [socfQuad_apply]
  have hle : ∀ x, socfQuad c d 0 M xStar x ≤ socfQuad c d 0 M xStar xStar := fun x ↦ by
    simpa [hval] using socfQuad_le_socfCritPt c d le_rfl hM hq xStar x
  refine ⟨isCriticalPoint_socfQuad_zero_iff_eq_xStar c d hM hq.ne xStar, hval,
    fun x _ ↦ hle x, fun x hx ↦ lt_of_le_of_ne (hle x) fun heq ↦ hx ?_⟩
  have hmax :=
    (socfQuad_eq_max_iff_eq_socfCritPt c d le_rfl hM hq xStar x).mp (by simpa [hval] using heq)
  simpa using hmax

/-- When `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ = 1`, and `δ = 0`, both the set of critical points
and the set of global maximizers of `socfQuad c d 0 M xStar` coincide with the ray
`{xStar + t • M⁻¹ c | 0 ≤ t}`, where the function attains `⟪c, xStar⟫_ℝ + d`. -/
theorem socfQuad_posDef_eq_one_delta_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ = 1) (xStar : EuclideanSpace ℝ ι) :
    (∀ x, IsCriticalPoint (socfQuad c d 0 M xStar) x ↔
        ∃ t : ℝ, 0 ≤ t ∧ x = xStar + t • M⁻¹.toEuclideanLin c) ∧
      (∀ x, IsMaxOn (socfQuad c d 0 M xStar) Set.univ x ↔
        ∃ t : ℝ, 0 ≤ t ∧ x = xStar + t • M⁻¹.toEuclideanLin c) ∧
      ∀ t : ℝ, 0 ≤ t →
        socfQuad c d 0 M xStar (xStar + t • M⁻¹.toEuclideanLin c) = ⟪c, xStar⟫_ℝ + d := by
  set u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin c
  have hMu : M.toEuclideanLin u = c := toEuclideanLin_inv_cancel hM.isUnit c
  have huMu : ⟪u, M.toEuclideanLin u⟫_ℝ = 1 := by rw [hMu, real_inner_comm, hq]
  have hray_val : ∀ t : ℝ, 0 ≤ t → socfQuad c d 0 M xStar (xStar + t • u) = ⟪c, xStar⟫_ℝ + d := by
    intro t ht
    rw [socfQuad_apply, add_sub_cancel_left, inner_add_right, real_inner_smul_right, hq, map_smul,
      real_inner_smul_left, real_inner_smul_right, huMu,
      show (0 : ℝ) ^ 2 + t * (t * 1) = t ^ 2 by ring, Real.sqrt_sq ht]
    ring
  have hub : ∀ x, socfQuad c d 0 M xStar x ≤ ⟪c, xStar⟫_ℝ + d := by
    intro x
    set y : EuclideanSpace ℝ ι := x - xStar
    have hcy := inner_le_sqrt_mul_sqrt_of_eq hM.posSemidef hMu y
    rw [hq, Real.sqrt_one, one_mul] at hcy
    have hx : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by dsimp only [y]; rw [inner_sub_right]; ring
    rw [socfQuad_apply, hx, sq (0 : ℝ), zero_mul, zero_add]; linarith
  have hcrit_iff : ∀ x, IsCriticalPoint (socfQuad c d 0 M xStar) x ↔
      ∃ t : ℝ, 0 ≤ t ∧ x = xStar + t • u := by
    intro x
    by_cases hx : x = xStar
    · rw [hx]
      exact ⟨fun _ ↦ ⟨0, le_rfl, by simp⟩,
        fun _ ↦ isCriticalPoint_socfQuad_zero_xStar c d hM xStar⟩
    · have hpos : 0 < (0 : ℝ) ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ := by
        simpa using posDef_inner_pos hM (sub_ne_zero.mpr hx)
      rw [isCriticalPoint_socfQuad_iff_of_pos c d 0 hM xStar x hpos]
      refine ⟨fun h ↦ ⟨√((0 : ℝ) ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ),
        Real.sqrt_nonneg _, by rw [← h, add_sub_cancel]⟩, ?_⟩
      rintro ⟨t, ht, rfl⟩
      rw [add_sub_cancel_left, map_smul, real_inner_smul_left, real_inner_smul_right, huMu,
        show (0 : ℝ) ^ 2 + t * (t * 1) = t ^ 2 by ring, Real.sqrt_sq ht]
  have hmax_iff : ∀ x, IsMaxOn (socfQuad c d 0 M xStar) Set.univ x ↔
      ∃ t : ℝ, 0 ≤ t ∧ x = xStar + t • u := by
    intro x
    refine ⟨fun hmax ↦ ?_, ?_⟩
    · have hge : ⟪c, xStar⟫_ℝ + d ≤ socfQuad c d 0 M xStar x := by
        simpa [hray_val 0 le_rfl] using hmax (Set.mem_univ xStar)
      have heq : socfQuad c d 0 M xStar x = ⟪c, xStar⟫_ℝ + d := le_antisymm (hub x) hge
      by_cases hx : x = xStar
      · exact ⟨0, le_rfl, by simp [hx]⟩
      · set y : EuclideanSpace ℝ ι := x - xStar
        have hy_ne : y ≠ 0 := sub_ne_zero.mpr hx
        have hy_pos : 0 < ⟪y, M.toEuclideanLin y⟫_ℝ := posDef_inner_pos hM hy_ne
        set s : ℝ := √⟪y, M.toEuclideanLin y⟫_ℝ
        have hs_pos : 0 < s := Real.sqrt_pos.mpr hy_pos
        have hx_in : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by
          dsimp only [y]; rw [inner_sub_right]; ring
        rw [socfQuad_apply, hx_in, sq (0 : ℝ), zero_mul, zero_add] at heq
        change ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ + d - s = ⟪c, xStar⟫_ℝ + d at heq
        have huMy : ⟪u, M.toEuclideanLin y⟫_ℝ = s := by
          rw [inner_eq_of_toEuclideanLin_eq hM.isHermitian hMu y]; linarith
        have hs2 : s ^ 2 = ⟪y, M.toEuclideanLin y⟫_ℝ := Real.sq_sqrt hy_pos.le
        have hcseq : ⟪u, M.toEuclideanLin y⟫_ℝ ^ 2 =
            ⟪u, M.toEuclideanLin u⟫_ℝ * ⟪y, M.toEuclideanLin y⟫_ℝ := by
          rw [huMy, huMu, one_mul, hs2]
        have hprop := (inner_toEuclideanLin_sq_eq_iff_of_posDef hM u hy_ne).mp hcseq
        rw [huMy, ← hs2] at hprop
        have hy_eq : y = s • u := by
          calc y = s⁻¹ • (s • y) := by rw [smul_smul, inv_mul_cancel₀ hs_pos.ne', one_smul]
            _ = s⁻¹ • ((s ^ 2) • u) := by rw [← hprop]
            _ = s • u := by rw [smul_smul]; congr 1; field_simp [hs_pos.ne']
        exact ⟨s, hs_pos.le, by rw [← hy_eq]; dsimp only [y]; abel⟩
    · rintro ⟨t, ht, rfl⟩ y _
      rw [hray_val t ht]; exact hub y
  exact ⟨hcrit_iff, hmax_iff, hray_val⟩

/-- When `M` is positive definite, `1 < ⟪c, M⁻¹ c⟫_ℝ`, and `δ = 0`, `xStar` is the unique critical
point of `socfQuad c d 0 M xStar`, and `socfQuad c d 0 M xStar` is not bounded above. -/
theorem socfQuad_posDef_gt_one_delta_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : 1 < ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) (xStar : EuclideanSpace ℝ ι) :
    (∀ x, IsCriticalPoint (socfQuad c d 0 M xStar) x ↔ x = xStar) ∧
      ¬ BddAbove (Set.range (socfQuad c d 0 M xStar)) :=
  ⟨isCriticalPoint_socfQuad_zero_iff_eq_xStar c d hM hq.ne' xStar,
    fun hB ↦ not_le_of_gt hq ((bddAbove_range_socfQuad_iff_of_posDef c d 0 hM xStar).mp hB)⟩

/-- When `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ < 1`, and `0 < δ`, `socfCritPt c δ M xStar` is the
unique critical point and strict global maximizer of `socfQuad c d δ M xStar`, with global maximum
value `⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)`. -/
theorem socfQuad_posDef_lt_one_delta_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 < δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι) :
    (∀ x, IsCriticalPoint (socfQuad c d δ M xStar) x ↔ x = socfCritPt c δ M xStar) ∧
      socfQuad c d δ M xStar (socfCritPt c δ M xStar) =
        ⟪c, xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) ∧
      IsMaxOn (socfQuad c d δ M xStar) Set.univ (socfCritPt c δ M xStar) ∧
      ∀ x, x ≠ socfCritPt c δ M xStar →
        socfQuad c d δ M xStar x < socfQuad c d δ M xStar (socfCritPt c δ M xStar) := by
  have hval := socfQuad_socfCritPt c d hδ.le hM hq xStar
  have hle : ∀ x, socfQuad c d δ M xStar x ≤ socfQuad c d δ M xStar (socfCritPt c δ M xStar) :=
    fun x ↦ hval ▸ socfQuad_le_socfCritPt c d hδ.le hM hq xStar x
  refine ⟨fun x ↦ ?_, hval, fun x _ ↦ hle x, fun x hx ↦ lt_of_le_of_ne (hle x) fun heq ↦ hx ?_⟩
  · have hpos : 0 < δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (posSemidef_inner_nonneg hM.posSemidef _)
    rw [isCriticalPoint_socfQuad_iff_of_pos c d δ hM xStar x hpos]
    have h1q : 0 < 1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ := sub_pos.mpr hq
    refine ⟨fun heq ↦ ?_, fun hx ↦ ?_⟩
    · set r : ℝ := √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      have hr2 : r ^ 2 * (1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) = δ ^ 2 := by
        have hsq : r ^ 2 = δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ :=
          Real.sq_sqrt hpos.le
        change x - xStar = r • M⁻¹.toEuclideanLin c at heq
        rw [heq, map_smul, toEuclideanLin_inv_cancel hM.isUnit, real_inner_smul_left,
          real_inner_smul_right, real_inner_comm] at hsq
        linarith
      have hr_eq : r = δ / √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := by
        have hdiv : r ^ 2 = (δ / √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ)) ^ 2 := by
          rw [div_pow, Real.sq_sqrt h1q.le, eq_div_iff h1q.ne', hr2]
        exact (sq_eq_sq₀ hr_pos.le (by positivity)).mp hdiv
      change x - xStar = r • M⁻¹.toEuclideanLin c at heq
      rw [socfCritPt_def, ← hr_eq, ← heq, add_sub_cancel]
    · subst hx
      rw [quad_socfCritPt_sub c δ hM hq xStar, Real.sqrt_div (sq_nonneg δ),
        Real.sqrt_sq hδ.le, socfCritPt_def, add_sub_cancel_left]
  · exact (socfQuad_eq_max_iff_eq_socfCritPt c d hδ.le hM hq xStar x).mp (heq.trans hval)

/-- For positive-definite `M`, `⟪c, M⁻¹ c⟫_ℝ < 1`, and `0 < δ`, the global maximum value
`socfQuad c d δ M xStar (socfCritPt c δ M xStar)` agrees with the formula using
`⟪c, socfCritPt c δ M xStar⟫_ℝ` in place of `⟪c, xStar⟫_ℝ` if and only if `c = 0`. -/
theorem socfQuad_socfCritPt_eq_inner_socfCritPt_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 < δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1) (xStar : EuclideanSpace ℝ ι) :
    socfQuad c d δ M xStar (socfCritPt c δ M xStar) =
      ⟪c, socfCritPt c δ M xStar⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) ↔ c = 0 := by
  have hs_pos : 0 < √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := Real.sqrt_pos.mpr (sub_pos.mpr hq)
  rw [socfQuad_socfCritPt c d hδ.le hM hq xStar, socfCritPt_def, inner_add_right,
    real_inner_smul_right]
  refine ⟨fun h ↦ ?_, fun hc ↦ by simp [hc]⟩
  have hterm : δ / √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) * ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ = 0 := by
    linarith
  have hq0 : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ = 0 :=
    (mul_eq_zero.mp hterm).resolve_left (div_pos hδ hs_pos).ne'
  exact (posDef_inner_eq_zero_iff hM.inv c).mp hq0

/-- Concrete `ℝ¹` witness with positive-definite `M = [[1]]`, `0 < δ = 1`, and
`⟪c, M⁻¹ c⟫_ℝ = 1 / 4 < 1` showing that at `x_cp = socfCritPt c δ M xStar`,
`socfQuad c d δ M xStar x_cp` differs from `⟪c, x_cp⟫_ℝ + d - δ * √(1 - ⟪c, M⁻¹ c⟫_ℝ)`. -/
theorem socfQuad_socfCritPt_ne_inner_socfCritPt_fin_one :
    let M : Matrix (Fin 1) (Fin 1) ℝ := 1
    let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1 / 2]
    let xStar : EuclideanSpace ℝ (Fin 1) := 0
    let xCp := socfCritPt c 1 M xStar
    M.PosDef ∧ (0 : ℝ) < 1 ∧ ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1 ∧
      socfQuad c 0 1 M xStar xCp ≠
        ⟪c, xCp⟫_ℝ + 0 - 1 * √(1 - ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) := by
  intro M c xStar xCp
  have hM : M.PosDef := Matrix.PosDef.one
  have h1 : (M⁻¹).toEuclideanLin c = c := by simp [M, Matrix.toEuclideanLin]
  have hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ < 1 := by rw [h1, PiLp.inner_apply]; simp [c]; norm_num
  have hc_ne : c ≠ 0 := fun hc0 ↦ by
    simpa [c] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hc0
  exact ⟨hM, zero_lt_one, hq,
    mt (socfQuad_socfCritPt_eq_inner_socfCritPt_iff c 0 zero_lt_one hM hq xStar).mp hc_ne⟩

/-- When `M` is positive definite, `⟪c, M⁻¹ c⟫_ℝ = 1`, and `0 < δ`, `socfQuad c d δ M xStar` has
no critical points and no global maximum, satisfies `socfQuad c d δ M xStar x < ⟪c, xStar⟫_ℝ + d`
everywhere, and has least upper bound `⟪c, xStar⟫_ℝ + d`. -/
theorem socfQuad_posDef_eq_one_delta_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 < δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ = 1) (xStar : EuclideanSpace ℝ ι) :
    (∀ x, ¬ IsCriticalPoint (socfQuad c d δ M xStar) x) ∧
      (¬ ∃ x, IsMaxOn (socfQuad c d δ M xStar) Set.univ x) ∧
      (∀ x, socfQuad c d δ M xStar x < ⟪c, xStar⟫_ℝ + d) ∧
      IsLUB (Set.range (socfQuad c d δ M xStar)) (⟪c, xStar⟫_ℝ + d) ∧
      BddAbove (Set.range (socfQuad c d δ M xStar)) := by
  set u : EuclideanSpace ℝ ι := M⁻¹.toEuclideanLin c
  have hMu : M.toEuclideanLin u = c := toEuclideanLin_inv_cancel hM.isUnit c
  have huMu : ⟪u, M.toEuclideanLin u⟫_ℝ = 1 := by rw [hMu, real_inner_comm, hq]
  have hlt : ∀ x, socfQuad c d δ M xStar x < ⟪c, xStar⟫_ℝ + d := by
    intro x
    set y : EuclideanSpace ℝ ι := x - xStar
    have hy0 : 0 ≤ ⟪y, M.toEuclideanLin y⟫_ℝ := posSemidef_inner_nonneg hM.posSemidef y
    have hcy := inner_le_sqrt_mul_sqrt_of_eq hM.posSemidef hMu y
    rw [hq, Real.sqrt_one, one_mul] at hcy
    have hstrict : √⟪y, M.toEuclideanLin y⟫_ℝ < √(δ ^ 2 + ⟪y, M.toEuclideanLin y⟫_ℝ) :=
      Real.sqrt_lt_sqrt hy0 (by linarith [sq_pos_of_pos hδ])
    have hx : ⟪c, x⟫_ℝ = ⟪c, xStar⟫_ℝ + ⟪c, y⟫_ℝ := by dsimp only [y]; rw [inner_sub_right]; ring
    rw [socfQuad_apply, hx]; linarith
  have hlub : IsLUB (Set.range (socfQuad c d δ M xStar)) (⟪c, xStar⟫_ℝ + d) := by
    refine ⟨?_, fun B hB ↦ ?_⟩
    · rintro _ ⟨x, rfl⟩; exact (hlt x).le
    · by_contra hltB
      push Not at hltB
      set ε : ℝ := (⟪c, xStar⟫_ℝ + d) - B
      have hε : 0 < ε := sub_pos.mpr hltB
      set t : ℝ := δ ^ 2 / ε
      have ht : 0 < t := div_pos (sq_pos_of_pos hδ) hε
      have hBval : socfQuad c d δ M xStar (xStar + t • u) ≤ B := hB ⟨xStar + t • u, rfl⟩
      rw [socfQuad_apply, add_sub_cancel_left, inner_add_right, real_inner_smul_right, hq,
        map_smul, real_inner_smul_left, real_inner_smul_right, huMu] at hBval
      have hdiff : (√(δ ^ 2 + t * (t * 1)) - t) * (√(δ ^ 2 + t * (t * 1)) + t) = δ ^ 2 := by
        nlinarith [Real.sq_sqrt (by positivity : 0 ≤ δ ^ 2 + t * (t * 1))]
      have hsub_lt : √(δ ^ 2 + t * (t * 1)) - t < ε := by
        have ht_lt : δ ^ 2 / ε < √(δ ^ 2 + t * (t * 1)) + t := by
          have hs_pos : 0 < √(δ ^ 2 + t * (t * 1)) := Real.sqrt_pos.mpr (by positivity)
          dsimp only [t]; linarith
        have hsub_pos : 0 < √(δ ^ 2 + t * (t * 1)) - t := by
          have hsum_pos : 0 < √(δ ^ 2 + t * (t * 1)) + t := by positivity
          nlinarith [hdiff, sq_pos_of_pos hδ]
        have hmul_lt : (√(δ ^ 2 + t * (t * 1)) - t) * (δ ^ 2 / ε) < δ ^ 2 := by
          nlinarith [mul_lt_mul_of_pos_left ht_lt hsub_pos]
        have h1 : (√(δ ^ 2 + t * (t * 1)) - t) * δ ^ 2 < ε * δ ^ 2 := by
          have h2 := mul_lt_mul_of_pos_right hmul_lt hε
          rw [mul_assoc, div_mul_cancel₀ (δ ^ 2) hε.ne'] at h2; linarith
        exact lt_of_mul_lt_mul_right h1 (sq_nonneg δ)
      dsimp only [ε] at hsub_lt; linarith
  have hncrit : ∀ x, ¬ IsCriticalPoint (socfQuad c d δ M xStar) x := by
    intro x hcrit
    have hpos : 0 < δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (posSemidef_inner_nonneg hM.posSemidef _)
    have heq := (isCriticalPoint_socfQuad_iff_of_pos c d δ hM xStar x hpos).mp hcrit
    set r : ℝ := √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ)
    have hsq : r ^ 2 = δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ := Real.sq_sqrt hpos.le
    change x - xStar = r • u at heq
    rw [heq, map_smul, real_inner_smul_left, real_inner_smul_right, huMu] at hsq
    nlinarith [sq_pos_of_pos hδ]
  have hnmax : ¬ ∃ x, IsMaxOn (socfQuad c d δ M xStar) Set.univ x := by
    rintro ⟨x, hx⟩
    have hub : socfQuad c d δ M xStar x ∈ upperBounds (Set.range (socfQuad c d δ M xStar)) := by
      rintro _ ⟨y, rfl⟩; exact hx (Set.mem_univ y)
    exact not_le_of_gt (hlt x) (hlub.2 hub)
  exact ⟨hncrit, hnmax, hlt, hlub, ⟨⟪c, xStar⟫_ℝ + d, hlub.1⟩⟩

/-- When `M` is positive definite, `1 < ⟪c, M⁻¹ c⟫_ℝ`, and `0 < δ`, `socfQuad c d δ M xStar` has
no critical points and is not bounded above. -/
theorem socfQuad_posDef_gt_one_delta_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : EuclideanSpace ℝ ι) (d : ℝ) {δ : ℝ} (hδ : 0 < δ) {M : Matrix ι ι ℝ} (hM : M.PosDef)
    (hq : 1 < ⟪c, M⁻¹.toEuclideanLin c⟫_ℝ) (xStar : EuclideanSpace ℝ ι) :
    (∀ x, ¬ IsCriticalPoint (socfQuad c d δ M xStar) x) ∧
      ¬ BddAbove (Set.range (socfQuad c d δ M xStar)) := by
  refine ⟨fun x hcrit ↦ ?_,
    fun hB ↦ not_le_of_gt hq ((bddAbove_range_socfQuad_iff_of_posDef c d δ hM xStar).mp hB)⟩
  have hpos : 0 < δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (posSemidef_inner_nonneg hM.posSemidef _)
  have heq := (isCriticalPoint_socfQuad_iff_of_pos c d δ hM xStar x hpos).mp hcrit
  set r : ℝ := √(δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ)
  have hsq : r ^ 2 = δ ^ 2 + ⟪x - xStar, M.toEuclideanLin (x - xStar)⟫_ℝ := Real.sq_sqrt hpos.le
  change x - xStar = r • M⁻¹.toEuclideanLin c at heq
  rw [heq, map_smul, toEuclideanLin_inv_cancel hM.isUnit, real_inner_smul_left,
    real_inner_smul_right, real_inner_comm] at hsq
  nlinarith [sq_nonneg r, sq_pos_of_pos hδ]

end PosDefBoundedness

/-! ### Six-regime `ℝ²` positive-definite benchmark -/

section Example15

/-- Positive-definite `2 × 2` matrix `[[2, -1], [-1, 5]]` of the six-regime `ℝ²` benchmark. -/
def ex15Mat : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![-1, 5]]
/-- Definitional unfolding of `ex15Mat`. -/
theorem ex15Mat_def : ex15Mat = Matrix.of ![![2, -1], ![-1, 5]] := rfl

/-- `ex15Mat` is positive definite. -/
theorem posDef_ex15Mat : ex15Mat.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [ex15Mat])
    fun x hx ↦ ?_
  have hquad : star x ⬝ᵥ ex15Mat *ᵥ x = (x 0 - x 1) ^ 2 + x 0 ^ 2 + 4 * x 1 ^ 2 := by
    simp only [ex15Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, star_trivial,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [hquad]
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := fun h1 ↦ hx (by ext i; fin_cases i <;> assumption)
    positivity
  · positivity

/-- `(7 + √13) / 2` and `(7 - √13) / 2` are roots of `det (ex15Mat - λ • 1) = 0`. -/
theorem ex15Mat_eigenvalues :
    (ex15Mat - ((7 + √13) / 2 : ℝ) • 1).det = 0 ∧
      (ex15Mat - ((7 - √13) / 2 : ℝ) • 1).det = 0 := by
  have h13 : √13 * √13 = (13 : ℝ) := Real.mul_self_sqrt (by norm_num)
  refine ⟨?_, ?_⟩ <;> (rw [Matrix.det_fin_two]; simp [ex15Mat]; nlinarith [h13])

/-- Exact inverse `ex15Mat⁻¹ = (1 / 9) • [[5, 1], [1, 2]]`. -/
theorem ex15Mat_inv : ex15Mat⁻¹ = (1 / 9 : ℝ) • Matrix.of ![![5, 1], ![1, 2]] := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [ex15Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- Left-column linear vector `c = [7 / 10, 7 / 10]` on `ℝ²`. -/
noncomputable def ex15VecLeft : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![7 / 10, 7 / 10]
/-- Definitional unfolding of `ex15VecLeft`. -/
theorem ex15VecLeft_def : ex15VecLeft = WithLp.toLp 2 ![7 / 10, 7 / 10] := rfl
/-- `⟪ex15VecLeft, ex15Mat⁻¹ ex15VecLeft⟫_ℝ = (7 / 10) ^ 2`. -/
theorem inner_ex15VecLeft_inv :
    ⟪ex15VecLeft, ex15Mat⁻¹.toEuclideanLin ex15VecLeft⟫_ℝ = (7 / 10 : ℝ) ^ 2 := by
  rw [ex15Mat_inv]; simp [ex15VecLeft, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two]
  norm_num

/-- Middle-column linear vector `c = [1, 1]` on `ℝ²`. -/
noncomputable def ex15VecMid : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
/-- Definitional unfolding of `ex15VecMid`. -/
theorem ex15VecMid_def : ex15VecMid = WithLp.toLp 2 ![1, 1] := rfl
/-- `ex15Mat⁻¹ ex15VecMid = [2 / 3, 1 / 3]`. -/
theorem ex15Mat_inv_ex15VecMid :
    ex15Mat⁻¹.toEuclideanLin ex15VecMid = WithLp.toLp 2 ![2 / 3, 1 / 3] := by
  rw [ex15Mat_inv]; ext i; fin_cases i <;> simp [ex15VecMid, Matrix.toLpLin_apply] <;> norm_num
/-- `⟪ex15VecMid, ex15Mat⁻¹ ex15VecMid⟫_ℝ = 1`. -/
theorem inner_ex15VecMid_inv :
    ⟪ex15VecMid, ex15Mat⁻¹.toEuclideanLin ex15VecMid⟫_ℝ = 1 := by
  rw [ex15Mat_inv_ex15VecMid]; simp [ex15VecMid, PiLp.inner_apply, Fin.sum_univ_two]; norm_num

/-- Right-column linear vector `c = [13 / 10, 13 / 10]` on `ℝ²`. -/
noncomputable def ex15VecRight : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![13 / 10, 13 / 10]
/-- Definitional unfolding of `ex15VecRight`. -/
theorem ex15VecRight_def : ex15VecRight = WithLp.toLp 2 ![13 / 10, 13 / 10] := rfl
/-- `⟪ex15VecRight, ex15Mat⁻¹ ex15VecRight⟫_ℝ = (13 / 10) ^ 2`. -/
theorem inner_ex15VecRight_inv :
    ⟪ex15VecRight, ex15Mat⁻¹.toEuclideanLin ex15VecRight⟫_ℝ = (13 / 10 : ℝ) ^ 2 := by
  rw [ex15Mat_inv]; simp [ex15VecRight, PiLp.inner_apply, Matrix.toLpLin_apply, Fin.sum_univ_two]
  norm_num

/-- For `δ = 0`, `0 ∈ ℝ²` is a critical point of `socfQuad c 0 0 ex15Mat 0` with value `0`. -/
theorem ex15_top_row_origin (c : EuclideanSpace ℝ (Fin 2)) :
    IsCriticalPoint (socfQuad c 0 0 ex15Mat 0) 0 ∧ socfQuad c 0 0 ex15Mat 0 0 = 0 :=
  ⟨isCriticalPoint_socfQuad_zero_xStar c 0 posDef_ex15Mat 0, by simp [socfQuad_apply]⟩

/-- For `c = ex15VecMid` and `δ = 0`, the critical points and height-`0` maximizers form the ray
`{t • [2 / 3, 1 / 3] | 0 ≤ t}`. -/
theorem ex15_top_mid_ray (x : EuclideanSpace ℝ (Fin 2)) :
    (IsCriticalPoint (socfQuad ex15VecMid 0 0 ex15Mat 0) x ↔
        ∃ t : ℝ, 0 ≤ t ∧ x = t • WithLp.toLp 2 ![2 / 3, 1 / 3]) ∧
      (IsMaxOn (socfQuad ex15VecMid 0 0 ex15Mat 0) Set.univ x ↔
        ∃ t : ℝ, 0 ≤ t ∧ x = t • WithLp.toLp 2 ![2 / 3, 1 / 3]) := by
  obtain ⟨hc, hm, _⟩ := socfQuad_posDef_eq_one_delta_zero ex15VecMid 0 posDef_ex15Mat
    inner_ex15VecMid_inv 0
  simp only [hc, hm, ex15Mat_inv_ex15VecMid, zero_add, and_self]

/-- For `c = ex15VecLeft` and `δ = 1`, the unique critical point is
`(1 / √(1 - (7 / 10) ^ 2)) • [7 / 15, 7 / 30]` and the global maximum value is
`-√(1 - (7 / 10) ^ 2)`. -/
theorem ex15_bot_left_critPt :
    socfCritPt ex15VecLeft 1 ex15Mat 0 =
      (1 / √(1 - (7 / 10 : ℝ) ^ 2)) • WithLp.toLp 2 ![7 / 15, 7 / 30] ∧
      socfQuad ex15VecLeft 0 1 ex15Mat 0 (socfCritPt ex15VecLeft 1 ex15Mat 0) =
        -√(1 - (7 / 10 : ℝ) ^ 2) := by
  have hq : ⟪ex15VecLeft, ex15Mat⁻¹.toEuclideanLin ex15VecLeft⟫_ℝ < 1 := by
    rw [inner_ex15VecLeft_inv]; norm_num
  refine ⟨?_, ?_⟩
  · rw [socfCritPt_def, inner_ex15VecLeft_inv, zero_add]
    congr 1; rw [ex15Mat_inv]
    ext i; fin_cases i <;> simp [ex15VecLeft, Matrix.toLpLin_apply] <;> norm_num
  · rw [socfQuad_socfCritPt ex15VecLeft 0 zero_le_one posDef_ex15Mat hq 0,
      inner_ex15VecLeft_inv, inner_zero_right, add_zero, zero_sub, one_mul]

/-- For `c = ex15VecMid` and `δ = 1`, `socfQuad ex15VecMid 0 1 ex15Mat 0` is strictly negative
everywhere with least upper bound `0`. -/
theorem ex15_bot_mid_upperBound :
    (∀ x, socfQuad ex15VecMid 0 1 ex15Mat 0 x < 0) ∧
      IsLUB (Set.range (socfQuad ex15VecMid 0 1 ex15Mat 0)) 0 := by
  obtain ⟨_, _, hlt, hlub, _⟩ := socfQuad_posDef_eq_one_delta_pos ex15VecMid 0 zero_lt_one
    posDef_ex15Mat inner_ex15VecMid_inv 0
  simp only [inner_zero_right, add_zero] at hlt hlub
  exact ⟨hlt, hlub⟩

/-- For `c = ex15VecRight` and any `δ`, `socfQuad ex15VecRight 0 δ ex15Mat 0` is not bounded
above. -/
theorem ex15_right_col_not_bddAbove (δ : ℝ) :
    ¬ BddAbove (Set.range (socfQuad ex15VecRight 0 δ ex15Mat 0)) := by
  rw [bddAbove_range_socfQuad_iff_of_posDef _ _ _ posDef_ex15Mat _, inner_ex15VecRight_inv]
  norm_num

end Example15

end Papers.arxiv_2308_01360
