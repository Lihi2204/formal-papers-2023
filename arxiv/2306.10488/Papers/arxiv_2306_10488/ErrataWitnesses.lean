module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shiu-Yuen Cheng, Zhongzi Wang,
   "Distributions of points on non-extensible closed curves in $\R^3$ realizing maximum
   energies", arXiv:2306.10488, https://arxiv.org/abs/2306.10488, DOI:
   https://doi.org/10.1007/s10711-023-00808-9. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.10488/README.md.
-/

public import Papers.arxiv_2306_10488.MainTheorem

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Papers.arxiv_2306_10488.Existence

/-!
# Errata Counterexamples and Joint Non-Vacuity Witnesses

Formal compiling counterexamples on genuine `Mathlib`/`PaperLib`/`Papers.«arxiv-2306.10488»`
carriers for the four source formula/statement discrepancies documented in
`README.md#formalization-notes`, together with joint non-vacuity and sharpness witnesses for
the main theorems (`thm_main3_*`, `thm_global_four_two_lt_*`, `thm_luko_two_*`). All results are
proved under standard Lean axioms.

## Main declarations

* Canonical rational test polygons:
  `Papers.«arxiv-2306.10488».unitRhombus`, `Papers.«arxiv-2306.10488».nonRegularUnitHexagon`.
* Errata counterexamples (`Cheng-Wang_4.tex`, Section 5):
  - `Papers.«arxiv-2306.10488».erratum_halfPowerKernel_neg_sign` (`Cheng-Wang_4.tex`, line 753),
  - `Papers.«arxiv-2306.10488».erratum_main3_dropped_n_factor` (`Cheng-Wang_4.tex`, lines 773/776),
  - `Papers.«arxiv-2306.10488».erratum_luko_two_k_one_counterexample` (`Cheng-Wang_4.tex`,
    lines 682–687, `k = 1`, `g = Real.log`),
  - `Papers.«arxiv-2306.10488».erratum_luko_two_four_two_weakly_concave_counterexample`
    (`Cheng-Wang_4.tex`, lines 682–687, `n = 4, k = 2`, `g = id`),
  - `Papers.«arxiv-2306.10488».erratum_luko_two_weakly_mono_counterexample` (`Cheng-Wang_4.tex`,
    lines 682–687, `n = 6, k = 2`, constant `g`),
  - `Papers.«arxiv-2306.10488».erratum_luko_three_k_one_counterexample` (`Cheng-Wang_4.tex`,
    lines 689–695, `k = 1`).
* Joint non-vacuity and sharpness witnesses:
  - `Papers.«arxiv-2306.10488».main3_nonvacuity_example`,
  - `Papers.«arxiv-2306.10488».four_gt_two_nonvacuity_example`,
  - `Papers.«arxiv-2306.10488».luko_two_nonvacuity_example`.

## Source correspondence

* Section 5 (`Cheng-Wang_4.tex`, lines 682–778): errata counterexamples and sharpness checks for
  Theorem `\label{1}`, Theorem `\label{2}`, `(5.13)`, and `(5.15)`. See
  `README.md#formalization-notes` for full prose explanations and exact line citations.
-/

public section

open Filter Module Set
open scoped BigOperators Real RealInnerProductSpace EuclideanGeometry

namespace Papers.arxiv_2306_10488

/-! ### Section 1: Genuine Non-Regular Strictly Convex Polygons -/

section TestPolygons

/-- Strictly convex rational unit-edge rhombus in `ℝ²` with vertices `(0, 0)`, `(1, 0)`,
`(8/5, 4/5)`, and `(3/5, 4/5)`. -/
noncomputable def unitRhombus : Polygon (EuclideanSpace ℝ (Fin 2)) 4 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[8 / 5, 4 / 5], !₂[3 / 5, 4 / 5]]⟩

/-- Definitional unfolding of `unitRhombus`. -/
theorem unitRhombus_def :
    unitRhombus = ⟨![!₂[0, 0], !₂[1, 0], !₂[8 / 5, 4 / 5], !₂[3 / 5, 4 / 5]]⟩ := by rfl

/-- Evaluation of `unitRhombus` at `i : Fin 4`. -/
@[simp] theorem unitRhombus_apply (i : Fin 4) :
    unitRhombus i = ![!₂[0, 0], !₂[1, 0], !₂[8 / 5, 4 / 5], !₂[3 / 5, 4 / 5]] i := by rfl

/-- Strictly convex rational unit-edge hexagon in `ℝ²` with vertices `(0, 0)`, `(1, 0)`,
`(8/5, 4/5)`, `(1, 8/5)`, `(0, 8/5)`, and `(-3/5, 4/5)`. -/
noncomputable def nonRegularUnitHexagon : Polygon (EuclideanSpace ℝ (Fin 2)) 6 :=
  ⟨![!₂[0, 0], !₂[1, 0], !₂[8 / 5, 4 / 5], !₂[1, 8 / 5], !₂[0, 8 / 5], !₂[-3 / 5, 4 / 5]]⟩

/-- Definitional unfolding of `nonRegularUnitHexagon`. -/
theorem nonRegularUnitHexagon_def :
    nonRegularUnitHexagon =
      ⟨![!₂[0, 0], !₂[1, 0], !₂[8 / 5, 4 / 5], !₂[1, 8 / 5], !₂[0, 8 / 5], !₂[-3 / 5, 4 / 5]]⟩ := by
  rfl

/-- Evaluation of `nonRegularUnitHexagon` at `i : Fin 6`. -/
@[simp] theorem nonRegularUnitHexagon_apply (i : Fin 6) :
    nonRegularUnitHexagon i =
      ![!₂[0, 0], !₂[1, 0], !₂[8 / 5, 4 / 5], !₂[1, 8 / 5], !₂[0, 8 / 5], !₂[-3 / 5, 4 / 5]] i := by
  rfl

private lemma isPlanarConvexPolygon_of_isStrictlyPosConvex {n : ℕ}
    {poly : Polygon (EuclideanSpace ℝ (Fin 2)) n}
    (h : poly.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation) :
    IsPlanarConvexPolygon poly :=
  isPlanarConvexPolygon_iff.mpr
    (Or.inl ⟨Or.inl h.isWeaklyPosConvex, h.injective, ⟨_, h.centroid_mem_interior_hull⟩⟩)

private lemma unitRhombus_isStrictlyPosConvex :
    unitRhombus.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  fin_cases i <;> fin_cases k <;>
    first
    | exact absurd rfl hki
    | exact absurd (by decide) hkr
    | (simp only [Fin.isValue, finRotate_apply, unitRhombus_apply]
       norm_num)

private lemma unitRhombus_convex_unit_inj :
    IsPlanarConvexPolygon unitRhombus ∧ IsUnitEdges unitRhombus ∧ Function.Injective unitRhombus :=
  ⟨isPlanarConvexPolygon_of_isStrictlyPosConvex unitRhombus_isStrictlyPosConvex,
    isUnitEdges_iff.mpr
      (Polygon.planarUnitRhombus_eq_stepChordSqSum_four_two_and_not_isRegular.1),
    unitRhombus_isStrictlyPosConvex.injective⟩

private lemma nonRegularUnitHexagon_isStrictlyPosConvex :
    nonRegularUnitHexagon.IsStrictlyPosConvex EuclideanGeometry.stdPlaneOrientation := by
  refine ⟨by omega, fun i k hki hkr ↦ ?_⟩
  rw [Polygon.mem_openEdgeHalfPlane_iff, Polygon.edgeVec_def,
    EuclideanGeometry.stdPlaneOrientation_areaForm_apply]
  have hrot : ∀ j : Fin 6, finRotate 6 j = ![1, 2, 3, 4, 5, 0] j := by decide
  fin_cases i <;> fin_cases k <;>
    first
    | exact absurd rfl hki
    | exact absurd (by decide) hkr
    | (simp only [Fin.isValue, hrot, nonRegularUnitHexagon_apply]
       norm_num)

private lemma nonRegularUnitHexagon_isUnitEdges : IsUnitEdges nonRegularUnitHexagon := by
  refine isUnitEdges_iff.mpr fun i ↦ ?_
  have hrot : ∀ j : Fin 6, finRotate 6 j = ![1, 2, 3, 4, 5, 0] j := by decide
  have hsq : nonRegularUnitHexagon.edgeLength i ^ 2 = 1 ^ 2 := by
    rw [Polygon.edgeLength_def, dist_eq_norm, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    fin_cases i <;>
      · simp only [Fin.isValue, hrot, nonRegularUnitHexagon_apply, PiLp.sub_apply]
        norm_num
  exact (sq_eq_sq₀ (nonRegularUnitHexagon.edgeLength_nonneg i) zero_le_one).mp hsq

private lemma nonRegularUnitHexagon_convex_unit_inj :
    IsPlanarConvexPolygon nonRegularUnitHexagon ∧ IsUnitEdges nonRegularUnitHexagon ∧
      Function.Injective nonRegularUnitHexagon :=
  ⟨isPlanarConvexPolygon_of_isStrictlyPosConvex nonRegularUnitHexagon_isStrictlyPosConvex,
    nonRegularUnitHexagon_isUnitEdges, nonRegularUnitHexagon_isStrictlyPosConvex.injective⟩

private lemma nonRegularUnitHexagon_not_affineMap :
    ¬ ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      nonRegularUnitHexagon = (Polygon.unitRegular 6 0 0).map τ := by
  rintro ⟨τ, hmap⟩
  let U := Polygon.unitRegular 6 0 0
  have hrad6 : Polygon.unitRegularRadius 6 = 1 := by
    rw [Polygon.unitRegularRadius_def]
    norm_num [show Real.pi / ((6 : ℕ) : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six]
  have hcos2 : Real.cos (2 * Real.pi * ((2 : Fin 6) : ℕ) / (6 : ℕ)) = -(1 / 2 : ℝ) := by
    rw [show 2 * Real.pi * ((2 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi - Real.pi / 3 by
      norm_num; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  have hsin2 : Real.sin (2 * Real.pi * ((2 : Fin 6) : ℕ) / (6 : ℕ)) =
      Real.sin (Real.pi / 3) := by
    rw [show 2 * Real.pi * ((2 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi - Real.pi / 3 by
      norm_num; ring, Real.sin_pi_sub]
  have hU_rel : U 3 -ᵥ U 0 = (2 : ℝ) • (U 2 -ᵥ U 1) := by
    ext j
    fin_cases j
    · simp only [U, vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Polygon.unitRegular_def, Polygon.regular_apply, hrad6, one_mul, PiLp.zero_apply, zero_add,
        Fin.ext_iff, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, ↓reduceIte]
      rw [show 2 * Real.pi * ((3 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi by norm_num; ring,
        show 2 * Real.pi * ((1 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi / 3 by norm_num; ring,
        hcos2, Real.cos_pi, Real.cos_zero, Real.cos_pi_div_three]
      norm_num
    · simp only [U, vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
        Polygon.unitRegular_def, Polygon.regular_apply, hrad6, one_mul, PiLp.zero_apply, zero_add,
        Fin.ext_iff, Fin.val_zero, Nat.cast_zero, mul_zero, zero_div, one_ne_zero, ↓reduceIte]
      rw [show 2 * Real.pi * ((3 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi by norm_num; ring,
        show 2 * Real.pi * ((1 : Fin 6) : ℕ) / (6 : ℕ) = Real.pi / 3 by norm_num; ring,
        hsin2, Real.sin_pi, Real.sin_zero]
      ring
  have h0 := congrArg (fun p : Polygon _ 6 ↦ p 0) hmap
  have h1 := congrArg (fun p : Polygon _ 6 ↦ p 1) hmap
  have h2 := congrArg (fun p : Polygon _ 6 ↦ p 2) hmap
  have h3 := congrArg (fun p : Polygon _ 6 ↦ p 3) hmap
  have hlhs : nonRegularUnitHexagon 3 -ᵥ nonRegularUnitHexagon 0 = τ.linear (U 3 -ᵥ U 0) := by
    rw [h3, h0, Polygon.map_apply, Polygon.map_apply, ← AffineMap.linear_apply_vsub]
  have hrhs : nonRegularUnitHexagon 2 -ᵥ nonRegularUnitHexagon 1 = τ.linear (U 2 -ᵥ U 1) := by
    rw [h2, h1, Polygon.map_apply, Polygon.map_apply, ← AffineMap.linear_apply_vsub]
  rw [hU_rel, map_smul, ← hrhs] at hlhs
  have hx := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hlhs
  simp only [vsub_eq_sub, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    nonRegularUnitHexagon_apply] at hx
  norm_num at hx

private lemma stepChordSqSum_one_of_isUnitEdges {P : Type*} [PseudoMetricSpace P] {n : ℕ}
    {poly : Polygon P n} (hu : IsUnitEdges poly) : poly.stepChordSqSum 1 = n := by
  rw [Polygon.stepChordSqSum_one]
  rw [Finset.sum_congr rfl fun i _ ↦ by rw [isUnitEdges_iff.mp hu i, one_pow],
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]

private lemma strictMonoOn_log_Ioi : StrictMonoOn Real.log (Set.Ioi 0) := by
  intro x hx y hy hxy
  simpa only [powerKernel_zero] using strictMonoOn_powerKernel 0 hx hy hxy

private lemma strictConcaveOn_log_Ioi : StrictConcaveOn ℝ (Set.Ioi 0) Real.log := by
  refine ⟨convex_Ioi 0, fun x hx y hy hxy a b ha hb hab ↦ ?_⟩
  simpa only [powerKernel_zero] using
    (strictConcaveOn_powerKernel (α := 0) (by norm_num)).2 hx hy hxy ha hb hab

end TestPolygons

/-! ### Section 2: Errata Counterexamples (`Cheng-Wang_4.tex`, Section 5) -/

section ErrataCounterexamples

/-- **Erratum 1 (`Cheng-Wang_4.tex`, line 753)**: the source formula `-x^{-\alpha/2}` for `g_\alpha`
when `α < 0` has the wrong exponent sign: at `α = -2, x = 4`, `-4^{-(-2)/2} = -4 ≠ -1/4 =
f_{-2}(\sqrt{4})`, and `-x^{-\alpha/2}` decreases on `(0, ∞)` (`-4 < -1`) whereas the repaired
`halfPowerKernel (-2) x = -(x ^ (-1))` agrees with `powerKernel (-2) (√x)` and increases. -/
theorem erratum_halfPowerKernel_neg_sign :
    -((4 : ℝ) ^ (-((-2 : ℝ) / 2))) = -4 ∧
      -((1 : ℝ) ^ (-((-2 : ℝ) / 2))) = -1 ∧
      powerKernel (-2) (Real.sqrt 4) = -(1 / 4 : ℝ) ∧
      halfPowerKernel (-2) 4 = powerKernel (-2) (Real.sqrt 4) ∧
      -((4 : ℝ) ^ (-((-2 : ℝ) / 2))) ≠ powerKernel (-2) (Real.sqrt 4) := by
  have hsqrt4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hp : powerKernel (-2) (Real.sqrt 4) = -(1 / 4 : ℝ) := by
    rw [hsqrt4, powerKernel_neg (-2) (by norm_num), Real.rpow_neg (by norm_num)]
    norm_num
  have hg : halfPowerKernel (-2) 4 = powerKernel (-2) (Real.sqrt 4) := by
    rw [halfPowerKernel_neg (by norm_num), hp]
    norm_num
  refine ⟨by norm_num, by norm_num, hp, hg, ?_⟩
  rw [hp]
  norm_num

/-- **Erratum 2 (`Cheng-Wang_4.tex`, lines 773 and 776)**: equation `(5.15)` and the equality
display on line 776 drop the factor `n` on the right-hand side. At `n = 6, α = 1`,
`unitRegularSpace 6` is a convex unit-edge `6`-gon in `ℝ³` whose energy is strictly larger than
the `n`-omitted sum. -/
theorem erratum_main3_dropped_n_factor :
    IsConvexSpacePolygon (unitRegularSpace 6) ∧
      IsUnitEdges (unitRegularSpace 6) ∧
      (∑ k ∈ Finset.Icc 1 (6 / 2),
        stepWeight 6 k * halfPowerKernel 1
          ((Real.sin (k * Real.pi / 6) / Real.sin (Real.pi / 6)) ^ 2)) <
        powerEnergy 1 (unitRegularSpace 6) := by
  obtain ⟨hconv, hunit⟩ := isConvexSpacePolygon_unitRegularSpace (by omega : 3 ≤ 6)
  refine ⟨hconv, hunit, ?_⟩
  rw [powerEnergy_unitRegularSpace_eq (by omega : 2 ≤ 6) 1]
  have hsum_pos : 0 < ∑ k ∈ Finset.Icc 1 (6 / 2),
      stepWeight 6 k * halfPowerKernel 1
        ((Real.sin (k * Real.pi / 6) / Real.sin (Real.pi / 6)) ^ 2) := by
    refine Finset.sum_pos (fun k hk ↦ ?_) ⟨1, Finset.mem_Icc.mpr (by omega)⟩
    have hkm := Finset.mem_Icc.mp hk
    have hw : 0 < stepWeight 6 k := by rw [stepWeight_def]; split_ifs <;> norm_num
    have hsin_pi : 0 < Real.sin (Real.pi / 6) :=
      Real.sin_pos_of_pos_of_lt_pi (by positivity) (div_lt_self Real.pi_pos (by norm_num))
    have hsin_k : 0 < Real.sin (k * Real.pi / 6) := by
      refine Real.sin_pos_of_pos_of_lt_pi (div_pos
        (mul_pos (Nat.cast_pos.mpr hkm.1) Real.pi_pos) (by norm_num)) ?_
      rw [div_lt_iff₀ (by norm_num)]
      have hkn : (k : ℝ) < 6 := by exact_mod_cast (by omega : k < 6)
      nlinarith [Real.pi_pos]
    have hr_sq : 0 < (Real.sin (k * Real.pi / 6) / Real.sin (Real.pi / 6)) ^ 2 :=
      sq_pos_of_pos (div_pos hsin_k hsin_pi)
    rw [halfPowerKernel_pos one_pos, show (1 : ℝ) / 2 = 2⁻¹ by norm_num]
    exact mul_pos hw (Real.rpow_pos_of_pos hr_sq _)
  have hrew : (∑ k ∈ Finset.Icc 1 (6 / 2),
      stepWeight 6 k * ((6 : ℕ) : ℝ) *
        halfPowerKernel 1
          ((Real.sin (k * Real.pi / ((6 : ℕ) : ℝ)) /
            Real.sin (Real.pi / ((6 : ℕ) : ℝ))) ^ 2)) =
      (6 : ℝ) * ∑ k ∈ Finset.Icc 1 (6 / 2),
        stepWeight 6 k *
          halfPowerKernel 1 ((Real.sin (k * Real.pi / 6) / Real.sin (Real.pi / 6)) ^ 2) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
  rw [hrew]
  linarith

/-- **Erratum 3a (`Cheng-Wang_4.tex`, lines 682–687, Theorem 5.2 equality at `k = 1`)**: even for
the genuinely non-degenerate, strictly convex, injective, unit-edge `unitRhombus` and the strictly
increasing strictly concave function `g = Real.log`, equality holds at `n = 4, k = 1` although
`unitRhombus` is neither regular nor congruent to `Polygon.unitRegular 4 0 0`. -/
theorem erratum_luko_two_k_one_counterexample :
    IsPlanarConvexPolygon unitRhombus ∧
      IsUnitEdges unitRhombus ∧
      Function.Injective unitRhombus ∧
      StrictMonoOn Real.log (Set.Ioi 0) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (4 : ℝ)⁻¹ * ∑ i : Fin 4,
        Real.log (dist (unitRhombus i) (unitRhombus ((finRotate 4)^[1] i)) ^ 2) =
        Real.log ((Real.sin ((1 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) ∧
      unitRhombus.stepChordConcaveSumWithBot 1 Real.log =
        (((4 : ℝ) * Real.log
          ((Real.sin ((1 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) : ℝ) :
            WithBot ℝ) ∧
      ¬ unitRhombus.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      ¬ IsCongruentToRegular unitRhombus := by
  obtain ⟨hconv, hu, hinj⟩ := unitRhombus_convex_unit_inj
  have hnot_reg : ¬ unitRhombus.IsRegular EuclideanGeometry.stdPlaneOrientation :=
    Polygon.planarUnitRhombus_eq_stepChordSqSum_four_two_and_not_isRegular.2.2
  have hnot_congr : ¬ IsCongruentToRegular unitRhombus := fun h ↦
    hnot_reg ((isRegular_iff_isCongruentToRegular_of_isUnitEdges (by omega) hu).mpr h)
  have hdist1 : ∀ i : Fin 4, dist (unitRhombus i) (unitRhombus ((finRotate 4)^[1] i)) = 1 :=
    fun i ↦ by simpa [Polygon.edgeLength_def] using isUnitEdges_iff.mp hu i
  have hratio1 : (Real.sin ((1 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2 = 1 := by
    simp
  have havg : (4 : ℝ)⁻¹ * ∑ i : Fin 4,
      Real.log (dist (unitRhombus i) (unitRhombus ((finRotate 4)^[1] i)) ^ 2) =
      Real.log ((Real.sin ((1 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) := by
    rw [Finset.sum_congr rfl fun i _ ↦ by rw [hdist1 i, one_pow, Real.log_one],
      Finset.sum_const_zero, mul_zero, hratio1, Real.log_one]
  have hbot : unitRhombus.stepChordConcaveSumWithBot 1 Real.log =
      (((4 : ℝ) * Real.log
        ((Real.sin ((1 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) : ℝ) : WithBot ℝ) := by
    rw [Polygon.stepChordConcaveSumWithBot_eq_coe_of_pos _ _ _ (fun i ↦ by rw [hdist1 i]; norm_num),
      WithBot.coe_inj, Finset.sum_congr rfl fun i _ ↦ by rw [hdist1 i, one_pow, Real.log_one],
      Finset.sum_const_zero, hratio1, Real.log_one, mul_zero]
  exact ⟨hconv, hu, hinj, strictMonoOn_log_Ioi, strictConcaveOn_log_Ioi,
    havg, hbot, hnot_reg, hnot_congr⟩

/-- **Erratum 3b (`Cheng-Wang_4.tex`, lines 682–687, Theorem 5.2 equality at `n = 4, k = 2`)**: for
the strictly convex unit-edge `unitRhombus` and `g = id` (which is strictly increasing and concave,
though not strictly concave, on `(0, ∞)`), equality holds at `n = 4, k = 2` without regularity. -/
theorem erratum_luko_two_four_two_weakly_concave_counterexample :
    IsPlanarConvexPolygon unitRhombus ∧
      IsUnitEdges unitRhombus ∧
      Function.Injective unitRhombus ∧
      StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (id : ℝ → ℝ) ∧
      (4 : ℝ)⁻¹ * ∑ i : Fin 4,
        id (dist (unitRhombus i) (unitRhombus ((finRotate 4)^[2] i)) ^ 2) =
        id ((Real.sin ((2 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) ∧
      unitRhombus.stepChordConcaveSumWithBot 2 id =
        (((4 : ℝ) * id
          ((Real.sin ((2 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) : ℝ) :
            WithBot ℝ) ∧
      ¬ unitRhombus.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      ¬ IsCongruentToRegular unitRhombus := by
  obtain ⟨hconv, hu, hinj⟩ := unitRhombus_convex_unit_inj
  have hrh := Polygon.planarUnitRhombus_eq_stepChordSqSum_four_two_and_not_isRegular
  have hnot_reg : ¬ unitRhombus.IsRegular EuclideanGeometry.stdPlaneOrientation := hrh.2.2
  have hnot_congr : ¬ IsCongruentToRegular unitRhombus := fun h ↦
    hnot_reg ((isRegular_iff_isCongruentToRegular_of_isUnitEdges (by omega) hu).mpr h)
  have hmono : StrictMonoOn (id : ℝ → ℝ) (Set.Ioi 0) := fun _ _ _ _ h ↦ h
  have hconc : ConcaveOn ℝ (Set.Ioi 0) (id : ℝ → ℝ) :=
    ⟨convex_Ioi 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp [smul_eq_mul]⟩
  have hsq : unitRhombus.stepChordSqSum 2 =
      (Real.sin ((2 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2 * 4 := by
    rw [unitRhombus_def, hrh.2.1]
    push_cast
    rfl
  have havg : (4 : ℝ)⁻¹ * ∑ i : Fin 4,
      id (dist (unitRhombus i) (unitRhombus ((finRotate 4)^[2] i)) ^ 2) =
      id ((Real.sin ((2 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) := by
    change (4 : ℝ)⁻¹ * unitRhombus.stepChordSqSum 2 = _
    rw [hsq]
    simp only [id_eq]
    ring
  have hpos2 : ∀ i : Fin 4, 0 < dist (unitRhombus i) (unitRhombus ((finRotate 4)^[2] i)) :=
    fun i ↦ dist_pos.mpr (hinj.ne (by fin_cases i <;> decide))
  have hbot : unitRhombus.stepChordConcaveSumWithBot 2 id =
      (((4 : ℝ) * id
        ((Real.sin ((2 : ℕ) * Real.pi / 4) / Real.sin (Real.pi / 4)) ^ 2) : ℝ) : WithBot ℝ) := by
    rw [Polygon.stepChordConcaveSumWithBot_eq_coe_of_pos _ _ _ hpos2, WithBot.coe_inj]
    change unitRhombus.stepChordSqSum 2 = _
    rw [hsq]
    simp only [id_eq]
    ring
  exact ⟨hconv, hu, hinj, hmono, hconc, havg, hbot, hnot_reg, hnot_congr⟩

/-- **Erratum 3c (`Cheng-Wang_4.tex`, lines 682–687, Theorem 5.2 equality for weakly monotone
`g`)**: for `n = 6, k = 2` and the constant function `g = fun _ ↦ 0` (monotone and concave on
`(0, ∞)`), the strictly convex `nonRegularUnitHexagon` attains equality without regularity. -/
theorem erratum_luko_two_weakly_mono_counterexample :
    IsPlanarConvexPolygon nonRegularUnitHexagon ∧
      IsUnitEdges nonRegularUnitHexagon ∧
      Function.Injective nonRegularUnitHexagon ∧
      MonotoneOn (fun _ : ℝ ↦ (0 : ℝ)) (Set.Ioi 0) ∧
      ConcaveOn ℝ (Set.Ioi 0) (fun _ : ℝ ↦ (0 : ℝ)) ∧
      nonRegularUnitHexagon.stepChordConcaveSumWithBot 2 (fun _ : ℝ ↦ (0 : ℝ)) =
        (((6 : ℝ) * (0 : ℝ) : ℝ) : WithBot ℝ) ∧
      ¬ nonRegularUnitHexagon.IsRegular EuclideanGeometry.stdPlaneOrientation ∧
      ¬ IsCongruentToRegular nonRegularUnitHexagon := by
  obtain ⟨hconv, hu, hinj⟩ := nonRegularUnitHexagon_convex_unit_inj
  have hnot_congr : ¬ IsCongruentToRegular nonRegularUnitHexagon := fun h ↦ by
    obtain ⟨τ, _, hmap⟩ := isCongruentToRegular_iff.mp h
    exact nonRegularUnitHexagon_not_affineMap ⟨τ, hmap⟩
  have hnot_reg : ¬ nonRegularUnitHexagon.IsRegular EuclideanGeometry.stdPlaneOrientation := fun h ↦
    hnot_congr ((isRegular_iff_isCongruentToRegular_of_isUnitEdges (by omega) hu).mp h)
  have hpos2 : ∀ i : Fin 6,
      0 < dist (nonRegularUnitHexagon i) (nonRegularUnitHexagon ((finRotate 6)^[2] i)) :=
    fun i ↦ dist_pos.mpr (hinj.ne (by fin_cases i <;> decide))
  refine ⟨hconv, hu, hinj, fun _ _ _ _ _ ↦ le_rfl,
    ⟨convex_Ioi 0, fun _ _ _ _ _ _ _ _ _ ↦ by simp⟩, ?_, hnot_reg, hnot_congr⟩
  rw [Polygon.stepChordConcaveSumWithBot_eq_coe_of_pos _ _ _ hpos2]
  simp

/-- **Erratum 4 (`Cheng-Wang_4.tex`, lines 689–695, Theorem 5.3 equality at `k = 1`)**: at `k = 1`,
the strictly convex, injective, unit-edge `nonRegularUnitHexagon` (`n = 6`) attains quadratic
equality `stepChordSqSum 1 = 6 = (sin (π / 6) / sin (π / 6)) ^ 2 * 6`, yet is not an affine
image of `Polygon.unitRegular 6 0 0`. -/
theorem erratum_luko_three_k_one_counterexample :
    IsPlanarConvexPolygon nonRegularUnitHexagon ∧
      IsUnitEdges nonRegularUnitHexagon ∧
      Function.Injective nonRegularUnitHexagon ∧
      nonRegularUnitHexagon.stepChordSqSum 1 =
        (Real.sin ((1 : ℕ) * Real.pi / 6) / Real.sin (Real.pi / 6)) ^ 2 * 6 ∧
      ¬ ∃ τ : EuclideanSpace ℝ (Fin 2) →ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
        nonRegularUnitHexagon = (Polygon.unitRegular 6 0 0).map τ := by
  obtain ⟨hconv, hu, hinj⟩ := nonRegularUnitHexagon_convex_unit_inj
  refine ⟨hconv, hu, hinj, ?_, nonRegularUnitHexagon_not_affineMap⟩
  have hratio1 : (Real.sin ((1 : ℕ) * Real.pi / 6) / Real.sin (Real.pi / 6)) ^ 2 = 1 := by
    simp
  rw [stepChordSqSum_one_of_isUnitEdges hu, hratio1, one_mul]
  norm_num

end ErrataCounterexamples

/-! ### Section 3: Joint Non-Vacuity and Sharpness Witnesses -/

section NonVacuityWitnesses

/-- Joint non-vacuity and sharpness witness for `thm_main3_curve` and `thm_main3_global_polygon` at
`n = 5, α = -1 ≤ 2`: `unitRegularSpace 5` is realized by a `NonExtensibleClosedCurve 5` satisfying
all structural, regularity, and global maximization conclusions with finite energy. -/
theorem main3_nonvacuity_example :
    ∃ γ : NonExtensibleClosedCurve 5,
      IsConvexSpacePolygon γ.toPolygon ∧
      IsUnitEdges γ.toPolygon ∧
      IsCongruentToRegular γ.toPolygon ∧
      (∀ δ : NonExtensibleClosedCurve 5,
        powerEnergyWithBot (-1) δ.toPolygon ≤ powerEnergyWithBot (-1) γ.toPolygon) ∧
      powerEnergyWithBot (-1) γ.toPolygon =
        (powerEnergy (-1) (unitRegularSpace 5) : WithBot ℝ) := by
  have hreg := isConvexSpacePolygon_unitRegularSpace (by omega : 3 ≤ 5)
  obtain ⟨γ, hγ, _⟩ := exists_nonExtensibleClosedCurve_toPolygon_eq (by omega : 1 ≤ 5)
    hreg.2.isUnitBoundedEdges
  refine ⟨γ, hγ ▸ hreg.1, hγ ▸ hreg.2, hγ ▸ isCongruentToRegular_unitRegularSpace 5,
    fun δ ↦ ?_, ?_⟩
  · rw [hγ]
    exact (thm_main3_global_polygon (by omega : 5 ≤ 5) (by norm_num : (-1 : ℝ) ≤ 2)
      δ.isUnitBoundedEdges).1
  · rw [hγ]
    exact powerEnergyWithBot_unitRegularSpace_eq (by omega : 2 ≤ 5) (-1)

/-- Joint non-vacuity and sharpness witness for `thm_global_four_two_lt_curve` at
`n = 4, α = 3 > 2`: `doubleStraightArcSpace 2` is realized by a `NonExtensibleClosedCurve 4`
attaining the global maximum cubic energy `12`. -/
theorem four_gt_two_nonvacuity_example :
    ∃ γ : NonExtensibleClosedCurve 4,
      IsConvexSpacePolygon γ.toPolygon ∧
      IsUnitEdges γ.toPolygon ∧
      IsCongruentToDoubleArc (m := 2) γ.toPolygon ∧
      (∀ δ : NonExtensibleClosedCurve 4,
        powerEnergy 3 δ.toPolygon ≤ powerEnergy 3 γ.toPolygon) ∧
      powerEnergy 3 γ.toPolygon = 12 := by
  have harc := isConvexSpacePolygon_doubleStraightArcSpace (m := 2) (by omega)
  obtain ⟨γ, hγ, _⟩ := exists_nonExtensibleClosedCurve_toPolygon_eq (by omega : 1 ≤ 4)
    harc.2.isUnitBoundedEdges
  have hE12 : powerEnergy 3 (doubleStraightArcSpace 2) = 12 := by
    rw [doubleStraightArcSpace_def, powerEnergy_map_isometry isometry_stdEmbed23, powerEnergy_def,
      pairEnergy_def, Fin.sum_univ_four]
    have h0 : Finset.Ioi (0 : Fin 4) = {1, 2, 3} := by decide
    have h1 : Finset.Ioi (1 : Fin 4) = {2, 3} := by decide
    have h2 : Finset.Ioi (2 : Fin 4) = {3} := by decide
    have h3 : Finset.Ioi (3 : Fin 4) = ∅ := by decide
    rw [h0, h1, h2, h3,
      Finset.sum_insert (by decide : (1 : Fin 4) ∉ ({2, 3} : Finset (Fin 4))),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3),
      Finset.sum_singleton, Finset.sum_empty, add_zero]
    have hd : ∀ p q : Fin 4,
        dist (doubleStraightArc 2 p) (doubleStraightArc 2 q) =
          |(if p.val ≤ 2 then (p.val : ℝ) else ((4 - p.val : ℕ) : ℝ)) -
            (if q.val ≤ 2 then (q.val : ℝ) else ((4 - q.val : ℕ) : ℝ))| := fun p q ↦ by
      rw [doubleStraightArc_apply, doubleStraightArc_apply, dist_eq_norm, ← sub_smul, norm_smul,
        (EuclideanSpace.basisFun (Fin 2) ℝ).orthonormal.1 0, mul_one, Real.norm_eq_abs]
    simp only [powerKernel_pos 3 (by norm_num : (0 : ℝ) < 3), hd]
    norm_num
  refine ⟨γ, hγ ▸ harc.1, hγ ▸ harc.2,
    hγ ▸ isCongruentToDoubleArc_doubleStraightArcSpace 2, fun δ ↦ ?_, by rw [hγ, hE12]⟩
  rw [hγ]
  exact (thm_global_four_two_lt_curve (by norm_num : (2 : ℝ) < 3) δ).1

/-- Joint non-vacuity and sharpness witness for Lükő Theorem II
(`thm_luko_two_avg_eq_iff_of_injective`) at `n = 5, k = 2, g = Real.log`. -/
theorem luko_two_nonvacuity_example :
    let poly := Polygon.unitRegular 5 0 0
    IsPlanarConvexPolygon poly ∧
      IsUnitEdges poly ∧
      Function.Injective poly ∧
      StrictMonoOn Real.log (Set.Ioi 0) ∧
      StrictConcaveOn ℝ (Set.Ioi 0) Real.log ∧
      (5 : ℝ)⁻¹ * ∑ i : Fin 5, Real.log (dist (poly i) (poly ((finRotate 5)^[2] i)) ^ 2) =
        Real.log ((Real.sin ((2 : ℕ) * Real.pi / 5) / Real.sin (Real.pi / 5)) ^ 2) := by
  intro poly
  have hsc := Polygon.isStrictlyPosConvex_unitRegular (by omega : 3 ≤ 5) 0 0
  have hu : IsUnitEdges poly := isUnitEdges_iff.mpr (Polygon.edgeLength_unitRegular (by omega) 0 0)
  refine ⟨isPlanarConvexPolygon_unitRegular (by omega : 3 ≤ 5), hu, hsc.injective,
    strictMonoOn_log_Ioi, strictConcaveOn_log_Ioi, ?_⟩
  exact (thm_luko_two_avg_eq_iff_of_injective (by omega : 5 ≤ 5) le_rfl (by omega : 2 ≤ 5 / 2)
    hsc.injective hu strictMonoOn_log_Ioi strictConcaveOn_log_Ioi.concaveOn).mpr
    ⟨Polygon.isRegular_unitRegular (by omega : 2 ≤ 5) 0 0,
      isCongruentToRegular_iff.mpr ⟨AffineMap.id ℝ _, isometry_id, Polygon.ext fun i ↦ by simp⟩⟩

end NonVacuityWitnesses

end Papers.arxiv_2306_10488
