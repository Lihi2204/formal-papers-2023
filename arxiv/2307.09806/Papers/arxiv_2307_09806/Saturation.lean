module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hamed Rezaee, Ludovic Renson, "Noninvasive
   Adaptive Control of a Class of Nonlinear Systems With Unknown Parameters", arXiv:2307.09806,
   https://arxiv.org/abs/2307.09806, DOI: https://doi.org/10.1137/23m1587774. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import TauCeti.Analysis.Matrix.L2OpNorm

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Sqrt
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.QuadraticBounds

/-!
# Saturation Functions, Radial Clamp, and Euclidean Matrix Helpers

This module provides the bounded saturation function `\mathrm{sat}(v / \epsilon)` from Section 2
of Rezaee–Renson (arXiv:2307.09806), its coordinatewise vector extension on
`EuclideanSpace ℝ (Fin p)`, a 2-Lipschitz radial ball clamp for finite-time escape truncation, and
Euclidean / `L2Operator` matrix utilities used throughout the adaptive controller and closed-loop
stability proofs.

## Main declarations

* `Papers.arxiv_2307_09806.satScalar`, `Papers.arxiv_2307_09806.satScalar_def`,
  `Papers.arxiv_2307_09806.satScalar_zero`, `Papers.arxiv_2307_09806.satScalar_eq_one_of_le`,
  `Papers.arxiv_2307_09806.satScalar_eq_neg_one_of_le`,
  `Papers.arxiv_2307_09806.satScalar_eq_div_of_abs_le`,
  `Papers.arxiv_2307_09806.abs_satScalar_le_one`,
  `Papers.arxiv_2307_09806.satScalar_mul_self_nonneg`,
  `Papers.arxiv_2307_09806.satScalar_mul_self_of_abs_ge`,
  `Papers.arxiv_2307_09806.add_mul_satScalar_mul_self_le`,
  `Papers.arxiv_2307_09806.lipschitzWith_satScalar`,
  `Papers.arxiv_2307_09806.continuous_satScalar`.
* `Papers.arxiv_2307_09806.satVec`, `Papers.arxiv_2307_09806.satVec_def`,
  `Papers.arxiv_2307_09806.satVec_apply`, `Papers.arxiv_2307_09806.satVec_zero`,
  `Papers.arxiv_2307_09806.continuous_satVec`,
  `Papers.arxiv_2307_09806.lipschitzWith_satVec`, `Papers.arxiv_2307_09806.norm_satVec_le_sqrt`,
  `Papers.arxiv_2307_09806.inner_satVec_self_nonneg`.
* `Papers.arxiv_2307_09806.clampBall`, `Papers.arxiv_2307_09806.clampBall_def`,
  `Papers.arxiv_2307_09806.clampBall_eq_self`, `Papers.arxiv_2307_09806.norm_clampBall_le`,
  `Papers.arxiv_2307_09806.lipschitzWith_clampBall`,
  `Papers.arxiv_2307_09806.continuous_clampBall`.
* `Papers.arxiv_2307_09806.inner_toLp_mulVec_eq_inner_transpose`,
  `Papers.arxiv_2307_09806.norm_l2OpNorm_transpose`,
  `Papers.arxiv_2307_09806.norm_toLp_mulVec_le`,
  `Papers.arxiv_2307_09806.continuousOn_toLp_matrix_mulVec`,
  `Papers.arxiv_2307_09806.continuous_toLp_matrix_mulVec`,
  `Papers.arxiv_2307_09806.norm_l2OpNorm_le_sum_abs`,
  `Papers.arxiv_2307_09806.locallyLipschitz_matrix_of_entries`,
  `Papers.arxiv_2307_09806.exists_posDef_inv_quadratic_bounds`,
  `Papers.arxiv_2307_09806.inv_posDef_mulVec_cancel`,
  `Papers.arxiv_2307_09806.hasDerivWithinAt_inv_posDef_quad`.

## Source correspondence

- Specification file: `docsiamonline.tex`.
- Section 2: `Papers.arxiv_2307_09806.satScalar`,
  `Papers.arxiv_2307_09806.satVec`.
- Sections 3–4: matrix inner product,
  transpose operator norm, and `S⁻¹` quadratic Lyapunov helpers.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2307_09806

/-! ### 1. Scalar Saturation Function -/

section SatScalar

/-- Scalar saturation function `\mathrm{sat}(v / \epsilon)` equal to `1` for `v ≥ ε`, `v / ε` on
`[-ε, ε]`, and `-1` for `v ≤ -ε` when `ε > 0` (guarded by `0` when `ε ≤ 0`). -/
noncomputable def satScalar (ε v : ℝ) : ℝ :=
  if ε ≤ 0 then 0 else max (-1) (min 1 (v / ε))

/-- Definitional unfolding of `Papers.arxiv_2307_09806.satScalar`. -/
theorem satScalar_def (ε v : ℝ) :
    satScalar ε v = if ε ≤ 0 then 0 else max (-1) (min 1 (v / ε)) := rfl

/-- `Papers.arxiv_2307_09806.satScalar` vanishes at `v = 0`. -/
@[simp, grind =]
theorem satScalar_zero (ε : ℝ) : satScalar ε 0 = 0 := by
  rw [satScalar_def]
  split_ifs <;> norm_num

/-- Saturation equals `1` when `v ≥ ε > 0`. -/
theorem satScalar_eq_one_of_le {ε v : ℝ} (hε : 0 < ε) (hv : ε ≤ v) :
    satScalar ε v = 1 := by
  rw [satScalar_def, ite_eq_right (not_le.mpr hε)]
  have h1 : 1 ≤ v / ε := (one_le_div hε).mpr hv
  rw [min_eq_left h1, max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]

/-- Saturation equals `-1` when `v ≤ -ε < 0`. -/
theorem satScalar_eq_neg_one_of_le {ε v : ℝ} (hε : 0 < ε) (hv : v ≤ -ε) :
    satScalar ε v = -1 := by
  rw [satScalar_def, ite_eq_right (not_le.mpr hε)]
  have h1 : v / ε ≤ -1 := (div_le_iff₀ hε).mpr (by linarith)
  have h2 : v / ε ≤ 1 := h1.trans (by norm_num)
  rw [min_eq_right h2, max_eq_left h1]

/-- Saturation equals `v / ε` on `[-ε, ε]` when `0 < ε`. -/
theorem satScalar_eq_div_of_abs_le {ε v : ℝ} (hε : 0 < ε) (hv : |v| ≤ ε) :
    satScalar ε v = v / ε := by
  rw [satScalar_def, ite_eq_right (not_le.mpr hε)]
  have habs := abs_le.mp hv
  have hlo : -1 ≤ v / ε := (le_div_iff₀ hε).mpr (by linarith [habs.1])
  have hhi : v / ε ≤ 1 := (div_le_iff₀ hε).mpr (by linarith [habs.2])
  rw [min_eq_right hhi, max_eq_right hlo]

/-- Saturation is always bounded in `[-1, 1]`. -/
theorem abs_satScalar_le_one (ε v : ℝ) : |satScalar ε v| ≤ 1 := by
  rw [satScalar_def]
  split_ifs with hε
  · norm_num
  · rw [abs_le]
    refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

/-- Sign preservation: `0 ≤ satScalar ε v * v` for all `ε` and `v`. -/
theorem satScalar_mul_self_nonneg (ε v : ℝ) : 0 ≤ satScalar ε v * v := by
  rw [satScalar_def]
  split_ifs with hε
  · simp
  · have hε' : 0 < ε := lt_of_not_ge hε
    rcases le_or_gt 0 v with hv | hv
    · have hs : 0 ≤ max (-1) (min 1 (v / ε)) :=
        le_max_of_le_right (le_min zero_le_one (div_nonneg hv hε'.le))
      exact mul_nonneg hs hv
    · have hs : max (-1) (min 1 (v / ε)) ≤ 0 :=
        max_le (by norm_num) (min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg hv.le hε'.le))
      exact mul_nonneg_of_nonpos_of_nonpos hs hv.le

/-- Outside `(-ε, ε)` (`0 < ε`), `satScalar ε v * v = |v|`. -/
theorem satScalar_mul_self_of_abs_ge {ε v : ℝ} (hε : 0 < ε) (hv : ε ≤ |v|) :
    satScalar ε v * v = |v| := by
  rcases le_or_gt 0 v with hv0 | hv0
  · rw [abs_of_nonneg hv0] at hv ⊢
    rw [satScalar_eq_one_of_le hε hv, one_mul]
  · rw [abs_of_neg hv0] at hv ⊢
    rw [satScalar_eq_neg_one_of_le hε (by linarith), neg_one_mul]

/-- Key Case-2 robustness inequality: if `0 < ε`, `ε ≤ |v|`, `0 ≤ κ`, and `|b| + κ ≤ g`, then
`(b - g * satScalar ε v) * v ≤ -κ * |v|`. -/
theorem add_mul_satScalar_mul_self_le {ε v b g κ : ℝ} (hε : 0 < ε) (hv : ε ≤ |v|)
    (hκ : 0 ≤ κ) (hg : |b| + κ ≤ g) :
    (b - g * satScalar ε v) * v ≤ -κ * |v| := by
  have hb_le : b * v ≤ |b| * |v| := by
    simpa only [← abs_mul] using le_abs_self (b * v)
  have hg_nn : 0 ≤ g := (add_nonneg (abs_nonneg b) hκ).trans hg
  calc (b - g * satScalar ε v) * v
    _ = b * v - g * (satScalar ε v * v) := by ring
    _ = b * v - g * |v| := by rw [satScalar_mul_self_of_abs_ge hε hv]
    _ ≤ |b| * |v| - (|b| + κ) * |v| := by gcongr
    _ = -κ * |v| := by ring

/-- When `0 < ε`, `satScalar ε` is globally Lipschitz with constant `ε⁻¹`. -/
theorem lipschitzWith_satScalar {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (satScalar ε) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), Real.dist_eq, Real.dist_eq]
  simp only [satScalar_def, ite_eq_right (not_le.mpr hε)]
  have h1 : |max (-1) (min 1 (u / ε)) - max (-1) (min 1 (v / ε))| ≤
      |min 1 (u / ε) - min 1 (v / ε)| := by
    rw [max_comm (-1) (min 1 (u / ε)), max_comm (-1) (min 1 (v / ε))]
    exact abs_max_sub_max_le_abs (min 1 (u / ε)) (min 1 (v / ε)) (-1)
  have hmin : ∀ a b : ℝ, |min 1 a - min 1 b| ≤ |a - b| := by
    intro a b
    have hordered : ∀ x y : ℝ, x ≤ y → |min 1 x - min 1 y| ≤ |x - y| := fun x y hxy ↦ by
      have hmn : min 1 x ≤ min 1 y := min_le_min le_rfl hxy
      rw [abs_of_nonpos (sub_nonpos.mpr hmn), abs_of_nonpos (sub_nonpos.mpr hxy)]
      rcases le_total y 1 with hy | hy
      · rw [min_eq_right (hxy.trans hy), min_eq_right hy]
      · rw [min_eq_left hy]
        rcases le_total x 1 with hx | hx
        · rw [min_eq_right hx]; linarith
        · rw [min_eq_left hx]; linarith
    rcases le_total a b with hab | hab
    · exact hordered a b hab
    · rw [abs_sub_comm (min 1 a), abs_sub_comm a b]
      exact hordered b a hab
  have h2 : |min 1 (u / ε) - min 1 (v / ε)| ≤ |u / ε - v / ε| := hmin (u / ε) (v / ε)
  have h3 : |u / ε - v / ε| = ε⁻¹ * |u - v| := by
    rw [← sub_div, abs_div, abs_of_pos hε, inv_mul_eq_div]
  linarith

/-- `Papers.arxiv_2307_09806.satScalar ε` is continuous on `ℝ` for every `ε : ℝ`. -/
theorem continuous_satScalar (ε : ℝ) : Continuous (satScalar ε) := by
  by_cases hε : 0 < ε
  · exact (lipschitzWith_satScalar hε).continuous
  · have hconst : satScalar ε = fun _ ↦ (0 : ℝ) := by
      ext v
      simp [satScalar_def, not_lt.mp hε]
    rw [hconst]
    exact continuous_const

end SatScalar

/-! ### 2. Vector Saturation Function -/

section SatVec

/-- Coordinatewise saturation `\mathrm{sat}(v / \epsilon)` on `EuclideanSpace ℝ (Fin p)`. -/
noncomputable def satVec {p : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 fun i : Fin p ↦ satScalar ε (v i)

/-- Definitional unfolding of `Papers.arxiv_2307_09806.satVec`. -/
theorem satVec_def {p : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    satVec ε v = WithLp.toLp 2 fun i : Fin p ↦ satScalar ε (v i) := rfl

/-- Coordinate evaluation of `Papers.arxiv_2307_09806.satVec`. -/
@[simp, grind =]
theorem satVec_apply {p : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin p)) (i : Fin p) :
    satVec ε v i = satScalar ε (v i) := rfl

/-- `Papers.arxiv_2307_09806.satVec` maps `0` to `0`. -/
@[simp, grind =]
theorem satVec_zero {p : ℕ} (ε : ℝ) :
    satVec ε (0 : EuclideanSpace ℝ (Fin p)) = 0 := by
  ext i
  simp

/-- Continuity of `Papers.arxiv_2307_09806.satVec` on `EuclideanSpace ℝ (Fin p)` for every
`ε : ℝ`. -/
theorem continuous_satVec (p : ℕ) (ε : ℝ) : Continuous (satVec (p := p) ε) := by
  have hpi : Continuous (fun v : EuclideanSpace ℝ (Fin p) ↦ fun i : Fin p ↦ satScalar ε (v i)) :=
    continuous_pi fun i ↦
      (continuous_satScalar ε).comp ((PiLp.continuous_apply 2 _ i).comp continuous_id)
  exact (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).comp hpi

/-- When `0 < ε`, `Papers.arxiv_2307_09806.satVec ε` is globally Lipschitz with constant `ε⁻¹`. -/
theorem lipschitzWith_satVec {p : ℕ} {ε : ℝ} (hε : 0 < ε) :
    LipschitzWith (Real.toNNReal ε⁻¹) (satVec (p := p) ε) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro u v
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), dist_eq_norm, dist_eq_norm]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hscalar := (lipschitzWith_satScalar hε).dist_le_mul (u i) (v i)
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hε.le), Real.dist_eq, Real.dist_eq] at hscalar
  have hsq : |satScalar ε (u i) - satScalar ε (v i)| ^ 2 ≤ (ε⁻¹ * |u i - v i|) ^ 2 := by
    nlinarith [abs_nonneg (satScalar ε (u i) - satScalar ε (v i)),
      abs_nonneg (u i - v i), hε.le]
  simpa only [PiLp.sub_apply, satVec_apply, Real.norm_eq_abs, mul_pow, sq_abs] using hsq

/-- Uniform Euclidean norm bound `‖satVec ε v‖ ≤ √p`. -/
theorem norm_satVec_le_sqrt {p : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    ‖satVec ε v‖ ≤ Real.sqrt p := by
  refine le_of_sq_le_sq ?_ (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (Nat.cast_nonneg p), EuclideanSpace.norm_sq_eq]
  calc ∑ i : Fin p, ‖satVec ε v i‖ ^ 2
    _ = ∑ i : Fin p, |satScalar ε (v i)| ^ 2 := by simp [Real.norm_eq_abs]
    _ ≤ ∑ _i : Fin p, (1 : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have hb := abs_satScalar_le_one ε (v i)
        nlinarith [abs_nonneg (satScalar ε (v i))]
    _ = p := by simp

/-- Inner product nonnegativity `0 ≤ ⟪v, satVec ε v⟫`. -/
theorem inner_satVec_self_nonneg {p : ℕ} (ε : ℝ) (v : EuclideanSpace ℝ (Fin p)) :
    0 ≤ ⟪v, satVec ε v⟫ := by
  rw [PiLp.inner_apply]
  refine Finset.sum_nonneg fun i _ ↦ ?_
  simpa [RCLike.inner_apply, conj_trivial] using satScalar_mul_self_nonneg ε (v i)

end SatVec

/-! ### 3. Radial Ball Clamp -/

section ClampBall

/-- Radial projection onto the closed ball of radius `R` (for `0 ≤ R`; guarded by `0` if `R ≤ 0`).
-/
noncomputable def clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) : E :=
  if R ≤ 0 then 0 else if ‖x‖ ≤ R then x else (R / ‖x‖) • x

/-- Definitional unfolding of `Papers.arxiv_2307_09806.clampBall`. -/
theorem clampBall_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) (x : E) :
    clampBall R x = if R ≤ 0 then 0 else if ‖x‖ ≤ R then x else (R / ‖x‖) • x := rfl

/-- `Papers.arxiv_2307_09806.clampBall R` fixes every point in the closed ball `‖x‖ ≤ R` when
`0 ≤ R`. -/
theorem clampBall_eq_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) {x : E} (hx : ‖x‖ ≤ R) :
    clampBall R x = x := by
  rw [clampBall_def]
  rcases hR.eq_or_lt with rfl | hRpos
  · have hx0 : ‖x‖ = 0 := le_antisymm hx (norm_nonneg x)
    simp [norm_eq_zero.mp hx0]
  · simp [not_le.mpr hRpos, hx]

/-- `Papers.arxiv_2307_09806.clampBall R x` always satisfies `‖clampBall R x‖ ≤ R` when `0 ≤ R`.
-/
theorem norm_clampBall_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) (x : E) :
    ‖clampBall R x‖ ≤ R := by
  rw [clampBall_def]
  split_ifs with hR0 hx
  · simpa using hR
  · exact hx
  · have hpos : 0 < R := lt_of_not_ge hR0
    have hxn : 0 < ‖x‖ := hpos.trans (lt_of_not_ge hx)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hpos.le hxn.le), div_mul_cancel₀ _ hxn.ne']

/-- When `0 ≤ R`, `Papers.arxiv_2307_09806.clampBall R` is globally `2`-Lipschitz on any real
normed space. -/
theorem lipschitzWith_clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {R : ℝ} (hR : 0 ≤ R) :
    LipschitzWith 2 (clampBall (E := E) R) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [NNReal.coe_ofNat, dist_eq_norm, dist_eq_norm]
  by_cases hR0 : R ≤ 0
  · simp [clampBall_def, hR0]
  have hRpos : 0 < R := lt_of_not_ge hR0
  have hinside_outside : ∀ u v : E, ‖u‖ ≤ R → R < ‖v‖ →
      ‖clampBall R u - clampBall R v‖ ≤ 2 * ‖u - v‖ := by
    intro u v hu hv
    rw [clampBall_eq_self hR hu, clampBall_def, ite_eq_right hR0, ite_eq_right (not_le.mpr hv)]
    have hvn : 0 < ‖v‖ := hRpos.trans hv
    have hsub_eq : u - (R / ‖v‖) • v = (u - v) + (1 - R / ‖v‖) • v := by
      rw [sub_smul, one_smul]; abel
    have hcoeff_nn : 0 ≤ 1 - R / ‖v‖ := sub_nonneg.mpr ((div_le_one hvn).mpr hv.le)
    have hnorm_corr : ‖(1 - R / ‖v‖) • v‖ = ‖v‖ - R := by
      rw [norm_smul, Real.norm_of_nonneg hcoeff_nn, sub_mul, one_mul, div_mul_cancel₀ _ hvn.ne']
    have hdiff : ‖v‖ - R ≤ ‖u - v‖ := by
      have := norm_sub_norm_le v u
      rw [norm_sub_rev] at this
      linarith
    calc ‖u - (R / ‖v‖) • v‖
      _ = ‖(u - v) + (1 - R / ‖v‖) • v‖ := by rw [hsub_eq]
      _ ≤ ‖u - v‖ + ‖(1 - R / ‖v‖) • v‖ := norm_add_le _ _
      _ = ‖u - v‖ + (‖v‖ - R) := by rw [hnorm_corr]
      _ ≤ ‖u - v‖ + ‖u - v‖ := by linarith
      _ = 2 * ‖u - v‖ := by ring
  by_cases hx : ‖x‖ ≤ R <;> by_cases hy : ‖y‖ ≤ R
  · rw [clampBall_eq_self hR hx, clampBall_eq_self hR hy]
    linarith [norm_nonneg (x - y)]
  · exact hinside_outside x y hx (lt_of_not_ge hy)
  · rw [norm_sub_rev (clampBall R x) (clampBall R y), norm_sub_rev x y]
    exact hinside_outside y x hy (lt_of_not_ge hx)
  · have hxgt : R < ‖x‖ := lt_of_not_ge hx
    have hygt : R < ‖y‖ := lt_of_not_ge hy
    have hxn : 0 < ‖x‖ := hRpos.trans hxgt
    have hyn : 0 < ‖y‖ := hRpos.trans hygt
    rw [clampBall_def, ite_eq_right hR0, ite_eq_right hx]
    rw [clampBall_def, ite_eq_right hR0, ite_eq_right hy]
    have hsplit : (R / ‖x‖) • x - (R / ‖y‖) • y =
        (R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y := by
      rw [smul_sub, sub_smul]; abel
    have hterm1 : ‖(R / ‖x‖) • (x - y)‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_of_nonneg (div_nonneg hRpos.le hxn.le)]
      exact mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hxn).mpr hxgt.le)
    have hterm2 : ‖(R / ‖x‖ - R / ‖y‖) • y‖ ≤ ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs]
      have hid : (R / ‖x‖ - R / ‖y‖) * ‖y‖ = (R / ‖x‖) * (‖y‖ - ‖x‖) := by
        field_simp [hxn.ne', hyn.ne']
      have hid_abs : |R / ‖x‖ - R / ‖y‖| * ‖y‖ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by
        calc |R / ‖x‖ - R / ‖y‖| * ‖y‖
          _ = |R / ‖x‖ - R / ‖y‖| * |‖y‖| := by rw [abs_of_pos hyn]
          _ = |(R / ‖x‖ - R / ‖y‖) * ‖y‖| := (abs_mul _ _).symm
          _ = |(R / ‖x‖) * (‖y‖ - ‖x‖)| := by rw [hid]
          _ = |R / ‖x‖| * |‖y‖ - ‖x‖| := abs_mul _ _
          _ = (R / ‖x‖) * |‖y‖ - ‖x‖| := by rw [abs_of_nonneg (div_nonneg hRpos.le hxn.le)]
      rw [hid_abs]
      calc (R / ‖x‖) * |‖y‖ - ‖x‖|
        _ ≤ 1 * |‖y‖ - ‖x‖| :=
            mul_le_mul_of_nonneg_right ((div_le_one hxn).mpr hxgt.le) (abs_nonneg _)
        _ = |‖x‖ - ‖y‖| := by rw [one_mul, abs_sub_comm]
        _ ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    calc ‖(R / ‖x‖) • x - (R / ‖y‖) • y‖
      _ = ‖(R / ‖x‖) • (x - y) + (R / ‖x‖ - R / ‖y‖) • y‖ := by rw [hsplit]
      _ ≤ ‖(R / ‖x‖) • (x - y)‖ + ‖(R / ‖x‖ - R / ‖y‖) • y‖ := norm_add_le _ _
      _ ≤ ‖x - y‖ + ‖x - y‖ := add_le_add hterm1 hterm2
      _ = 2 * ‖x - y‖ := by ring

/-- Continuity of `Papers.arxiv_2307_09806.clampBall R` on any real normed space for all `R : ℝ`.
-/
theorem continuous_clampBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (R : ℝ) : Continuous (clampBall (E := E) R) := by
  by_cases hR : 0 ≤ R
  · exact (lipschitzWith_clampBall hR).continuous
  · have hconst : clampBall (E := E) R = fun _ ↦ (0 : E) := by
      ext x
      simp [clampBall_def, (not_le.mp hR).le]
    rw [hconst]
    exact continuous_const

end ClampBall

/-! ### 4. Euclidean Matrix and `L2Operator` Helpers -/

section MatrixHelpers

/-- Inner product adjoint identity for matrix multiplication on `EuclideanSpace ℝ`:
`⟪u, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp), v⟫`. -/
theorem inner_toLp_mulVec_eq_inner_transpose {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (u : EuclideanSpace ℝ (Fin p)) (v : EuclideanSpace ℝ (Fin m)) :
    ⟪u, WithLp.toLp 2 (A *ᵥ v.ofLp)⟫ = ⟪WithLp.toLp 2 (Aᵀ *ᵥ u.ofLp), v⟫ := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Over `ℝ`, the `ℓ²` operator norm of `Aᵀ` equals that of `A`. -/
theorem norm_l2OpNorm_transpose {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ) :
    ‖Aᵀ‖ = ‖A‖ := by
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

/-- Euclidean operator norm bound `‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖`. -/
theorem norm_toLp_mulVec_le {p m : ℕ} (A : Matrix (Fin p) (Fin m) ℝ)
    (v : EuclideanSpace ℝ (Fin m)) :
    ‖WithLp.toLp 2 (A *ᵥ v.ofLp)‖ ≤ ‖A‖ * ‖v‖ :=
  A.l2_opNorm_mulVec v

/-- Continuity on a set `s` of `t ↦ WithLp.toLp 2 (A t *ᵥ (v t).ofLp)` when `A` and `v` are
continuous on `s`. -/
theorem continuousOn_toLp_matrix_mulVec {E : Type*} [TopologicalSpace E] {p m : ℕ}
    {s : Set E} {A : E → Matrix (Fin p) (Fin m) ℝ} {v : E → EuclideanSpace ℝ (Fin m)}
    (hA : ContinuousOn A s) (hv : ContinuousOn v s) :
    ContinuousOn (fun t ↦ WithLp.toLp 2 (A t *ᵥ (v t).ofLp)) s := by
  have hentry : ∀ i : Fin p, ∀ j : Fin m, ContinuousOn (fun t ↦ A t i j) s := fun i j ↦ by
    intro t ht
    rw [ContinuousWithinAt, ← tendsto_sub_nhds_zero_iff]
    have hlim : Tendsto (fun u ↦ |A u i j - A t i j|) (𝓝[s] t) (𝓝 0) := by
      have htend : Tendsto (fun u ↦ ‖A u - A t‖) (𝓝[s] t) (𝓝 0) := by
        have hc := ((hA t ht).sub (continuousWithinAt_const (b := A t))).norm
        simpa [sub_self, norm_zero] using hc.tendsto
      refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun u ↦ ?_) htend
      simpa only [Matrix.sub_apply, Real.norm_eq_abs] using
        Matrix.norm_apply_le_l2_opNorm (A u - A t) i j
    simpa [← Real.norm_eq_abs, tendsto_zero_iff_norm_tendsto_zero] using hlim
  have hpi : ContinuousOn (fun t ↦ fun i : Fin p ↦ (A t *ᵥ (v t).ofLp) i) s := by
    refine continuousOn_pi.mpr fun i ↦ ?_
    simp only [Matrix.mulVec, dotProduct]
    have hj : ∀ j ∈ (Finset.univ : Finset (Fin m)),
        ContinuousOn (fun t ↦ A t i j * v t j) s := fun j _ ↦
      (hentry i j).mul ((PiLp.continuous_apply 2 _ j).continuousOn.comp hv (mapsTo_univ _ _))
    fun_prop
  exact (PiLp.continuous_toLp 2 (fun _ : Fin p ↦ ℝ)).continuousOn.comp hpi (mapsTo_univ _ _)

/-- Continuity of `t ↦ WithLp.toLp 2 (A t *ᵥ (v t).ofLp)` when `A` and `v` are continuous. -/
theorem continuous_toLp_matrix_mulVec {E : Type*} [TopologicalSpace E] {p m : ℕ}
    {A : E → Matrix (Fin p) (Fin m) ℝ} {v : E → EuclideanSpace ℝ (Fin m)}
    (hA : Continuous A) (hv : Continuous v) :
    Continuous (fun t ↦ WithLp.toLp 2 (A t *ᵥ (v t).ofLp)) :=
  continuousOn_univ.mp (continuousOn_toLp_matrix_mulVec hA.continuousOn hv.continuousOn)

/-- Entrywise `L¹` sum dominates the `ℓ²` operator norm: `‖B‖ ≤ ∑ i, ∑ j, |B i j|`. -/
theorem norm_l2OpNorm_le_sum_abs {p m : ℕ} (B : Matrix (Fin p) (Fin m) ℝ) :
    ‖B‖ ≤ ∑ i : Fin p, ∑ j : Fin m, |B i j| := by
  classical
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) fun x ↦ ?_
  have hcoord : ∀ i : Fin p, |(B *ᵥ x.ofLp) i| ≤ (∑ j : Fin m, |B i j|) * ‖x‖ := fun i ↦ by
    calc |(B *ᵥ x.ofLp) i|
      _ = |∑ j : Fin m, B i j * x j| := by simp [Matrix.mulVec, dotProduct]
      _ ≤ ∑ j : Fin m, |B i j * x j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : Fin m, |B i j| * |x j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : Fin m, |B i j| * ‖x‖ :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le x j) (abs_nonneg _)
      _ = (∑ j : Fin m, |B i j|) * ‖x‖ := (Finset.sum_mul _ _ _).symm
  refine le_of_sq_le_sq ?_ (mul_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (norm_nonneg x))
  rw [mul_pow, EuclideanSpace.norm_sq_eq]
  have hsum_sq : ∀ (s : Finset (Fin p)) (f : Fin p → ℝ),
      (∀ a ∈ s, 0 ≤ f a) → ∑ a ∈ s, (f a) ^ 2 ≤ (∑ a ∈ s, f a) ^ 2 := fun s f hf ↦ by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
      have h1 := ih fun b hb ↦ hf b (Finset.mem_insert_of_mem hb)
      have h2 : 0 ≤ 2 * f a * ∑ b ∈ s, f b :=
        mul_nonneg (mul_nonneg zero_le_two (hf a (Finset.mem_insert_self _ _)))
          (Finset.sum_nonneg fun b hb ↦ hf b (Finset.mem_insert_of_mem hb))
      linarith
  have happly : ∀ i : Fin p,
      ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B x) i = (B *ᵥ x.ofLp) i := by
    intro i
    simp [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_apply, Matrix.mulVec, dotProduct,
      Pi.single_apply]
  calc ∑ i : Fin p, ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) B x) i‖ ^ 2
    _ = ∑ i : Fin p, |(B *ᵥ x.ofLp) i| ^ 2 := by
        simp_rw [happly, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin p, ((∑ j : Fin m, |B i j|) * ‖x‖) ^ 2 :=
        Finset.sum_le_sum fun i _ ↦ by
          have := hcoord i
          nlinarith [abs_nonneg ((B *ᵥ x.ofLp) i)]
    _ = (∑ i : Fin p, (∑ j : Fin m, |B i j|) ^ 2) * ‖x‖ ^ 2 := by
        simp_rw [mul_pow, ← Finset.sum_mul]
    _ ≤ (∑ i : Fin p, ∑ j : Fin m, |B i j|) ^ 2 * ‖x‖ ^ 2 :=
        mul_le_mul_of_nonneg_right
          (hsum_sq Finset.univ (fun i ↦ ∑ j : Fin m, |B i j|)
            fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
          (sq_nonneg _)

/-- Entrywise locally Lipschitz matrix functions are `LocallyLipschitz` in
`Matrix.Norms.L2Operator`. -/
theorem locallyLipschitz_matrix_of_entries {E : Type*} [PseudoEMetricSpace E] {p m : ℕ}
    {A : E → Matrix (Fin p) (Fin m) ℝ}
    (hA : ∀ i : Fin p, ∀ j : Fin m, LocallyLipschitz (fun x ↦ A x i j)) :
    LocallyLipschitz A := by
  intro x
  have hcoord : ∀ idx : Fin p × Fin m,
      ∃ K : ℝ≥0, ∃ t ∈ 𝓝 x, LipschitzOnWith K (fun y ↦ A y idx.1 idx.2) t :=
    fun idx ↦ hA idx.1 idx.2 x
  choose K t ht hK using hcoord
  refine ⟨∑ idx : Fin p × Fin m, K idx, ⋂ idx : Fin p × Fin m, t idx,
    Filter.iInter_mem.mpr ht, fun u hu v hv ↦ ?_⟩
  have hdist : edist (A u) (A v) ≤
      ∑ idx : Fin p × Fin m, edist (A u idx.1 idx.2) (A v idx.1 idx.2) := by
    simp only [edist_dist, dist_eq_norm]
    have hnorm : ‖A u - A v‖ ≤
        ∑ idx : Fin p × Fin m, |A u idx.1 idx.2 - A v idx.1 idx.2| := by
      simpa only [Fintype.sum_prod_type, Matrix.sub_apply] using
        norm_l2OpNorm_le_sum_abs (A u - A v)
    calc ENNReal.ofReal ‖A u - A v‖
      _ ≤ ENNReal.ofReal (∑ idx : Fin p × Fin m, |A u idx.1 idx.2 - A v idx.1 idx.2|) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∑ idx : Fin p × Fin m, ENNReal.ofReal |A u idx.1 idx.2 - A v idx.1 idx.2| :=
          ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _
  calc edist (A u) (A v)
    _ ≤ ∑ idx : Fin p × Fin m, edist (A u idx.1 idx.2) (A v idx.1 idx.2) := hdist
    _ ≤ ∑ idx : Fin p × Fin m, (K idx : ENNReal) * edist u v :=
        Finset.sum_le_sum fun idx _ ↦ hK idx (Set.mem_iInter.mp hu idx) (Set.mem_iInter.mp hv idx)
    _ = ((∑ idx : Fin p × Fin m, K idx : ℝ≥0) : ENNReal) * edist u v := by
        rw [← Finset.sum_mul]; norm_cast

/-- Uniform quadratic lower and upper bounds for `θ ↦ ⟪θ, WithLp.toLp 2 (S⁻¹ *ᵥ θ.ofLp)⟫` when
`S` is symmetric positive definite. -/
theorem exists_posDef_inv_quadratic_bounds {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ θ : EuclideanSpace ℝ (Fin m),
        c₁ * ‖θ‖ ^ 2 ≤ ⟪θ, WithLp.toLp 2 (S⁻¹ *ᵥ θ.ofLp)⟫ ∧
          ⟪θ, WithLp.toLp 2 (S⁻¹ *ᵥ θ.ofLp)⟫ ≤ c₂ * ‖θ‖ ^ 2 := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hbd⟩ := TauCeti.exists_uniform_quadratic_bounds
    (fun _ : Unit ↦ S⁻¹) continuous_const fun _ ↦ hS.inv
  refine ⟨c₁, c₂, hc₁, hc₂, fun θ ↦ ?_⟩
  have hq : (S⁻¹).toQuadraticForm' θ.ofLp = ⟪θ, WithLp.toLp 2 (S⁻¹ *ᵥ θ.ofLp)⟫ := by
    rw [Matrix.toQuadraticForm'_apply, PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]
  simpa only [hq] using hbd () θ

/-- Cancellation `S⁻¹ *ᵥ (S *ᵥ v) = v` for a positive definite matrix `S`. -/
theorem inv_posDef_mulVec_cancel {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) (v : Fin m → ℝ) :
    S⁻¹ *ᵥ (S *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul S (isUnit_iff_ne_zero.mpr hS.det_pos.ne'),
    Matrix.one_mulVec]

/-- Within-set derivative of the `S⁻¹`-weighted quadratic form `u ↦ ⟪f u, S⁻¹ f u⟫` along a
differentiable curve `f : ℝ → EuclideanSpace ℝ (Fin m)`. -/
theorem hasDerivWithinAt_inv_posDef_quad {m : ℕ} {S : Matrix (Fin m) (Fin m) ℝ}
    (hS : S.PosDef) {f : ℝ → EuclideanSpace ℝ (Fin m)} {f' : EuclideanSpace ℝ (Fin m)}
    {s : Set ℝ} {t : ℝ} (hf : HasDerivWithinAt f f' s t) :
    HasDerivWithinAt (fun u ↦ ⟪f u, WithLp.toLp 2 (S⁻¹ *ᵥ (f u).ofLp)⟫)
      (2 * ⟪f t, WithLp.toLp 2 (S⁻¹ *ᵥ f'.ofLp)⟫) s t := by
  let L : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin m) :=
    Matrix.toEuclideanCLM (𝕜 := ℝ) S⁻¹
  have hcomp : HasDerivWithinAt (fun u ↦ (WithLp.toLp 2 (S⁻¹ *ᵥ (f u).ofLp) :
      EuclideanSpace ℝ (Fin m))) (WithLp.toLp 2 (S⁻¹ *ᵥ f'.ofLp)) s t := by
    change HasDerivWithinAt (fun u ↦ L (f u)) (L f') s t
    exact L.hasFDerivAt.comp_hasDerivWithinAt t hf
  have hsym : (S⁻¹)ᵀ = S⁻¹ := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hS.inv.isHermitian.eq
  have hcomm : ⟪f', WithLp.toLp 2 (S⁻¹ *ᵥ (f t).ofLp)⟫ =
      ⟪f t, WithLp.toLp 2 (S⁻¹ *ᵥ f'.ofLp)⟫ := by
    rw [inner_toLp_mulVec_eq_inner_transpose, hsym, real_inner_comm]
  exact (HasDerivWithinAt.inner ℝ hf hcomp).congr_deriv (by rw [hcomm, two_mul])

end MatrixHelpers

end Papers.arxiv_2307_09806
