module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Von Moll, Isaac E. Weintraub,
   "Basic Engagement Zones", arXiv:2311.06165, https://arxiv.org/abs/2311.06165. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2311_06165/README.md.
-/

public import Papers.arxiv_2311_06165.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Order.IntermediateValue

/-!
# EZ-Avoiding Path Planning and Circumnavigation Trajectories

Formalization of Section 4 (`\label{sec:Application_to_Path_Planning}`, lines 451–550) of
Alexander Von Moll and Isaac E. Weintraub, *Basic Engagement Zones* (`arXiv:2311.06165v1`,
CC0 1.0), proving safety and heading-dependence properties of the *Worst*, *Reach*, and *Apol*
circumnavigation circles and constructing the explicit three-phase tangent-circle
circumnavigation trajectory.

## Main declarations

- **Counterexample to unsquared travel time**:
  `Papers.arxiv_2311_06165.counterexample_circumnavPaperTime`.
- **Radius hierarchy and Table 1 benchmark**:
  `Papers.arxiv_2311_06165.apolRadius_lt_reachRadius`,
  `Papers.arxiv_2311_06165.reachRadius_lt_worstRadius`,
  `Papers.arxiv_2311_06165.ezPercentDiff_lt_zero_iff`,
  `Papers.arxiv_2311_06165.ezPercentDiff_pos_iff`,
  `Papers.arxiv_2311_06165.table1_benchmark_radii`.
- **Safety and heading-dependence theorems**:
  `Papers.arxiv_2311_06165.notMem_pursuitEZSet_of_gt_worstRadius`,
  `Papers.arxiv_2311_06165.notMem_pursuitEZSet_of_ge_reachRadius_of_outward`,
  `Papers.arxiv_2311_06165.notMem_pursuitEZSet_of_gt_reachRadius_of_outward`,
  `Papers.arxiv_2311_06165.notMem_pursuitEZSet_on_apolCircle_iff_radialOutward`,
  `Papers.arxiv_2311_06165.notMem_pursuitEZSet_of_gt_apolRadius_of_radialOutward`.
- **Explicit tangent-circle circumnavigation trajectory**:
  `Papers.arxiv_2311_06165.circumnavPath`, `Papers.arxiv_2311_06165.circumnavHeading`,
  `Papers.arxiv_2311_06165.circumnavEntry_tangent_eq`,
  `Papers.arxiv_2311_06165.circumnavExit_tangent_eq`,
  `Papers.arxiv_2311_06165.circumnavPath_isPiecewiseAdmissible`,
  `Papers.arxiv_2311_06165.circumnavPath_isEZFeasiblePath`,
  `Papers.arxiv_2311_06165.circumnavPath_worstRadius_isEZFeasiblePath`,
  `Papers.arxiv_2311_06165.circumnavPath_reachRadius_isEZFeasiblePath`.

## Source correspondence

- `main.tex` (`arXiv:2311.06165v1`, Section 4, lines 451–550):
  - `\label{eq:t_circumnav}`: `counterexample_circumnavPaperTime`, `circumnavPath_end`.
  - `\label{eq:circumnav_θs}`: `circumnavEntry_tangent_eq`, `circumnavExit_tangent_eq`.
  - `\label{eq:comparison_percentage}`: `ezPercentDiff_lt_zero_iff`, `ezPercentDiff_pos_iff`.
  - `\label{tab:circumnavigation_trajectories}` & Fig. 5: `apolRadius_lt_reachRadius`,
    `reachRadius_lt_worstRadius`, `table1_benchmark_radii`.
  - Lines 528–546: `notMem_pursuitEZSet_of_gt_worstRadius`,
    `notMem_pursuitEZSet_of_ge_reachRadius_of_outward`,
    `notMem_pursuitEZSet_on_apolCircle_iff_radialOutward`.
  - `\label{eq:path_planning}`: `circumnavPath`, `circumnavHeading`,
    `circumnavPath_isPiecewiseAdmissible`, `circumnavPath_isEZFeasiblePath`.
-/

public section

open scoped Real InnerProductSpace

namespace Papers.arxiv_2311_06165

/-! ### Private Planar Geometry and Simple-Motion Helpers -/

section Helpers

private lemma fin2_dist_sq (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, Fin.sum_univ_two, PiLp.sub_apply]; ring

private lemma unitVec_sub_pi_div_two (θ : ℝ) :
    unitVec (θ - Real.pi / 2) = -EuclideanGeometry.rot90 (unitVec θ) := by
  have h : θ - Real.pi / 2 = (-Real.pi / 2) + θ := by ring
  rw [h, ← planarRot_unitVec, EuclideanGeometry.planarRot_apply]
  have hcos : Real.cos (-Real.pi / 2) = 0 := by rw [neg_div, Real.cos_neg, Real.cos_pi_div_two]
  have hsin : Real.sin (-Real.pi / 2) = -1 := by rw [neg_div, Real.sin_neg, Real.sin_pi_div_two]
  rw [hcos, hsin]; simp

private lemma inner_unitVec_sub_pi_div_two (θ : ℝ) :
    inner ℝ (unitVec θ) (unitVec (θ - Real.pi / 2)) = 0 := by
  rw [inner_unitVec_eq_cos]
  have h : θ - (θ - Real.pi / 2) = Real.pi / 2 := by ring
  rw [h, Real.cos_pi_div_two]

private lemma norm_ortho_comb_sq (θ a b : ℝ) :
    ‖a • unitVec θ + b • unitVec (θ - Real.pi / 2)‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right]
  have h11 : inner ℝ (unitVec θ) (unitVec θ) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitVec, one_pow]
  have h22 : inner ℝ (unitVec (θ - Real.pi / 2)) (unitVec (θ - Real.pi / 2)) = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_unitVec, one_pow]
  have h12 : inner ℝ (unitVec θ) (unitVec (θ - Real.pi / 2)) = 0 :=
    inner_unitVec_sub_pi_div_two θ
  have h21 : inner ℝ (unitVec (θ - Real.pi / 2)) (unitVec θ) = 0 := by
    rw [real_inner_comm]; exact h12
  simp only [conj_trivial, h11, h22, h12, h21]; ring

private lemma sub_eq_dist_smul_unitVec_arg (P₀ A : EuclideanSpace ℝ (Fin 2)) :
    A - P₀ = dist P₀ A • unitVec (Complex.arg ⟨A 0 - P₀ 0, A 1 - P₀ 1⟩) := by
  let z : ℂ := ⟨A 0 - P₀ 0, A 1 - P₀ 1⟩
  have hzn : ‖z‖ = dist P₀ A := by
    have hsq : ‖z‖ ^ 2 = dist P₀ A ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, fin2_dist_sq]; simp [z]; ring
    nlinarith [norm_nonneg z, dist_nonneg (x := P₀) (y := A)]
  ext i; fin_cases i
  · simp only [Fin.zero_eta, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitVec_apply_zero]
    have hre := Complex.norm_mul_cos_arg z
    rw [hzn] at hre; exact hre.symm
  · simp only [Fin.mk_one, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, unitVec_apply_one]
    have him := Complex.norm_mul_sin_arg z
    rw [hzn] at him; exact him.symm

private lemma simpleMotion_sub_eq_integral {v t : ℝ} (ht0 : 0 ≤ t)
    {x₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
      Set.univ 0 t x₀ x u) :
    x t - x₀ = ∫ s in (0 : ℝ)..t, v • unitVec (u s) := by
  obtain ⟨hx0, hx_cont, -, hf_int, -, hderiv⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hx
  obtain ⟨_, hd⟩ := hderiv
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_off_finset
    (Set.uIcc_of_le ht0 ▸ hx_cont)
    (fun s hs ↦ by
      rw [min_eq_left ht0, max_eq_right ht0] at hs
      simpa [simpleMotionRHS_apply] using hd s hs)
    (by simpa [simpleMotionRHS_apply] using hf_int)
  rw [hftc, hx0]

private lemma simpleMotion_constHeading_end {v t ψ : ℝ} (ht0 : 0 ≤ t)
    {A : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
      Set.univ 0 t A x (fun _ ↦ ψ)) :
    x t = A + (v * t) • unitVec ψ := by
  have hsub := simpleMotion_sub_eq_integral ht0 hx
  rw [intervalIntegral.integral_const, sub_zero, smul_smul, mul_comm t v] at hsub
  exact eq_add_of_sub_eq' hsub

private lemma simpleMotion_dist_le {v t : ℝ} (hv : 0 ≤ v) (ht0 : 0 ≤ t)
    {P₀ : EuclideanSpace ℝ (Fin 2)} {x : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → ℝ}
    (hx : Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0)
      Set.univ 0 t P₀ x u) :
    dist (x t) P₀ ≤ v * t := by
  rw [dist_eq_norm, simpleMotion_sub_eq_integral ht0 hx]
  have hle := intervalIntegral.norm_integral_le_integral_norm
    (f := fun s ↦ v • unitVec (u s)) (μ := MeasureTheory.volume) ht0
  have hnorm : ∀ s, ‖v • unitVec (u s)‖ = v := fun s ↦ by
    rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hv]
  simpa [hnorm, mul_comm t v] using hle

private lemma isPiecewiseAdmissible_constHeading {v ψ : ℝ} {x₀ : EuclideanSpace ℝ (Fin 2)}
    {t : ℝ} :
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS v) (fun _ _ _ ↦ 0) Set.univ 0 t x₀
      (fun s ↦ x₀ + (v * s) • unitVec ψ) (fun _ ↦ ψ) := by
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨by simp, ?_, fun _ _ ↦ trivial, ?_, ?_, ∅, fun s _ ↦ ?_⟩
  · exact (continuous_const.add
      ((continuous_const.mul continuous_id).smul continuous_const)).continuousOn
  · simp [simpleMotionRHS_apply, intervalIntegrable_const]
  · simp [intervalIntegrable_const]
  · have hs : HasDerivAt (fun τ ↦ x₀ + (v * τ) • unitVec ψ) (v • unitVec ψ) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ v * τ) v s := by
        simpa using (hasDerivAt_id s).const_mul v
      simpa [one_smul] using (hlin.smul_const (unitVec ψ)).const_add x₀
    simpa [simpleMotionRHS_apply] using hs

end Helpers

/-! ### Section 1: Counterexample to Unsquared `circumnavPaperTime` -/

section Counterexample

/-- Explicit counterexample showing that the unsquared travel-time formula `circumnavPaperTime`
printed in `\label{eq:t_circumnav}` disagrees with the true tangent-plus-arc travel time
`circumnavTime`: for `P₀ = (0, 0)`, `A₀ = (-2, 0)`, `A_f = (2, 0)`, `R_hat = 1`, `μ = 1`,
`θ₁ = π`, `θ₂ = 0`, `circumnavTime` evaluates to `2 * √3 + π` whereas `circumnavPaperTime`
evaluates to `2 + π`; and when `R_hat = 2` with `B₀ = (-3, 0)`, `B_f = (3, 0)` (so
`R_hat < dist P₀ B₀ < R_hat ^ 2`), the unsquared radicand `dist P₀ B₀ - R_hat ^ 2 = -1 < 0`
causes the square-root terms in `circumnavPaperTime` to vanish. -/
theorem counterexample_circumnavPaperTime :
    let P₀ : EuclideanSpace ℝ (Fin 2) := 0
    let A₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-2, 0]
    let A_f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
    let B₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-3, 0]
    let B_f : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3, 0]
    circumnavTime P₀ A₀ A_f 1 1 Real.pi 0 = 2 * Real.sqrt 3 + Real.pi ∧
      circumnavPaperTime P₀ A₀ A_f 1 1 Real.pi 0 = 2 + Real.pi ∧
      circumnavPaperTime P₀ A₀ A_f 1 1 Real.pi 0 <
        circumnavTime P₀ A₀ A_f 1 1 Real.pi 0 ∧
      dist P₀ B₀ - (2 : ℝ) ^ 2 < 0 ∧
      circumnavPaperTime P₀ B₀ B_f 1 2 Real.pi 0 = 2 * Real.pi ∧
      circumnavTime P₀ B₀ B_f 1 2 Real.pi 0 = 2 * Real.sqrt 5 + 2 * Real.pi := by
  intro P₀ A₀ A_f B₀ B_f
  have hdA₀ : dist P₀ A₀ = 2 := by
    have hsq : dist P₀ A₀ ^ 2 = 2 ^ 2 := by rw [fin2_dist_sq]; norm_num [P₀, A₀]
    nlinarith [dist_nonneg (x := P₀) (y := A₀)]
  have hdAf : dist P₀ A_f = 2 := by
    have hsq : dist P₀ A_f ^ 2 = 2 ^ 2 := by rw [fin2_dist_sq]; norm_num [P₀, A_f]
    nlinarith [dist_nonneg (x := P₀) (y := A_f)]
  have hdB₀ : dist P₀ B₀ = 3 := by
    have hsq : dist P₀ B₀ ^ 2 = 3 ^ 2 := by rw [fin2_dist_sq]; norm_num [P₀, B₀]
    nlinarith [dist_nonneg (x := P₀) (y := B₀)]
  have hdBf : dist P₀ B_f = 3 := by
    have hsq : dist P₀ B_f ^ 2 = 3 ^ 2 := by rw [fin2_dist_sq]; norm_num [P₀, B_f]
    nlinarith [dist_nonneg (x := P₀) (y := B_f)]
  have habs : |(0 : ℝ) - Real.pi| = Real.pi := by
    rw [zero_sub, abs_neg, abs_of_pos Real.pi_pos]
  have ht1 : circumnavTime P₀ A₀ A_f 1 1 Real.pi 0 = 2 * Real.sqrt 3 + Real.pi := by
    rw [circumnavTime_apply, hdA₀, hdAf, habs]
    norm_num; ring
  have hp1 : circumnavPaperTime P₀ A₀ A_f 1 1 Real.pi 0 = 2 + Real.pi := by
    rw [circumnavPaperTime_apply, hdA₀, hdAf, habs]
    norm_num
  have hlt : circumnavPaperTime P₀ A₀ A_f 1 1 Real.pi 0 <
      circumnavTime P₀ A₀ A_f 1 1 Real.pi 0 := by
    rw [ht1, hp1]
    have hsqrt : (1 : ℝ) < Real.sqrt 3 := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  have hneg : dist P₀ B₀ - (2 : ℝ) ^ 2 < 0 := by rw [hdB₀]; norm_num
  have hp2 : circumnavPaperTime P₀ B₀ B_f 1 2 Real.pi 0 = 2 * Real.pi := by
    rw [circumnavPaperTime_apply, hdB₀, hdBf, habs,
      Real.sqrt_eq_zero_of_nonpos (by norm_num)]
    ring
  have ht2 : circumnavTime P₀ B₀ B_f 1 2 Real.pi 0 = 2 * Real.sqrt 5 + 2 * Real.pi := by
    rw [circumnavTime_apply, hdB₀, hdBf, habs]
    norm_num; ring
  exact ⟨ht1, hp1, hlt, hneg, hp2, ht2⟩

end Counterexample

/-! ### Section 2: Circumnavigation Radius Hierarchy and Table 1 Benchmark -/

section RadiusHierarchyAndTable1

/-- For `0 < μ` and `0 < R`, the Apollonius bare-escape radius `(1 - μ) * R + r` is strictly
smaller than the capturability radius `R + r`. -/
theorem apolRadius_lt_reachRadius {μ R : ℝ} (r : ℝ) (hμ : 0 < μ) (hR : 0 < R) :
    apolRadius μ R r < reachRadius R r := by
  rw [apolRadius_apply, reachRadius_apply]; nlinarith

/-- For `0 < μ` and `0 < R`, the capturability radius `R + r` is strictly smaller than the
worst-case conservative radius `(1 + μ) * R + r`. -/
theorem reachRadius_lt_worstRadius {μ R : ℝ} (r : ℝ) (hμ : 0 < μ) (hR : 0 < R) :
    reachRadius R r < worstRadius μ R r := by
  rw [reachRadius_apply, worstRadius_apply]; nlinarith

/-- For `0 < t_circ`, the EZ percentage difference `\label{eq:comparison_percentage}` is
negative (time savings) if and only if `t_EZ < t_circ`. -/
theorem ezPercentDiff_lt_zero_iff {t_EZ t_circ : ℝ} (ht_circ : 0 < t_circ) :
    ezPercentDiff t_EZ t_circ < 0 ↔ t_EZ < t_circ := by
  rw [ezPercentDiff_apply, relativeExcessPercent_lt_iff ht_circ]; ring_nf

/-- For `0 < t_circ`, the EZ percentage difference `\label{eq:comparison_percentage}` is
positive (time loss) if and only if `t_circ < t_EZ`. -/
theorem ezPercentDiff_pos_iff {t_EZ t_circ : ℝ} (ht_circ : 0 < t_circ) :
    0 < ezPercentDiff t_EZ t_circ ↔ t_circ < t_EZ := by
  rw [ezPercentDiff_apply, relativeExcessPercent_pos_iff ht_circ]

/-- Exact rational verification of the Table 1 / Figure 5 benchmark parameters (`μ = 9 / 10`,
`r = 1 / 5`, `R = (2 - r) / (μ + 1)`): `R = 18 / 19`, `worstRadius μ R r = 2`,
`reachRadius R r = 109 / 95`, and `apolRadius μ R r = 28 / 95`. -/
theorem table1_benchmark_radii :
    let μ : ℝ := 9 / 10
    let r : ℝ := 1 / 5
    let R : ℝ := (2 - r) / (μ + 1)
    R = 18 / 19 ∧ worstRadius μ R r = 2 ∧ reachRadius R r = 109 / 95 ∧
      apolRadius μ R r = 28 / 95 := by
  intro μ r R
  rw [worstRadius_apply, reachRadius_apply, apolRadius_apply]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num [R, μ, r]

end RadiusHierarchyAndTable1

/-! ### Section 3: Safety and Heading Dependence of *Worst*, *Reach*, and *Apol* Circles -/

section SafetyAndHeadingDependence

/-- **Safety of the *Worst* circle (`dist P₀ A > (1 + μ) R + r`, lines 534–538).** If
`worstRadius (v_A / v_P) R r < dist P₀ A`, then `A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A` for
every Agent heading `ψ_A : ℝ`. -/
theorem notMem_pursuitEZSet_of_gt_worstRadius
    {P₀ A : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 ≤ v_A)
    (hdist : worstRadius (v_A / v_P) R r < dist P₀ A) (ψ_A : ℝ) :
    A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A := by
  rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
  rintro ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
  rw [mem_pursuitNeutralization_iff] at hneut
  have hxA_end : x_A t = A + (v_A * t) • unitVec ψ_A :=
    simpleMotion_constHeading_end ht0 hA
  have hdist_A : dist (x_A t) A = v_A * t := by
    rw [hxA_end, dist_eq_norm, add_sub_cancel_left, norm_smul, norm_unitVec, mul_one,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hv_A ht0)]
  have hdist_P : dist (x_P t) P₀ ≤ v_P * t := simpleMotion_dist_le hv_P.le ht0 hP
  have htri : dist P₀ A ≤ dist (x_A t) A + dist (x_A t) (x_P t) + dist (x_P t) P₀ := by
    rw [dist_comm P₀ A, dist_comm (x_A t) A]
    linarith [dist_triangle A (x_A t) P₀, dist_triangle (x_A t) (x_P t) P₀]
  have ht_le : t ≤ R / v_P := (le_div_iff₀' hv_P).mpr hhor
  have hsum_le : (v_P + v_A) * t ≤ (1 + v_A / v_P) * R := by
    calc
      (v_P + v_A) * t ≤ (v_P + v_A) * (R / v_P) :=
        mul_le_mul_of_nonneg_left ht_le (by linarith)
      _ = (1 + v_A / v_P) * R := by field_simp [hv_P.ne']
  rw [worstRadius_apply] at hdist
  linarith

/-- **Safety of the *Reach* circle under outward or tangential headings (lines 528–538).**
For `0 < v_P`, `0 < v_A`, `0 < R`, `0 ≤ r`, if `reachRadius R r ≤ dist P₀ A` and the Agent's
heading is tangential or outward (`0 ≤ inner ℝ (unitVec ψ_A) (A - P₀)`), then
`A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A`. -/
theorem notMem_pursuitEZSet_of_ge_reachRadius_of_outward
    {P₀ A : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hR : 0 < R) (hr : 0 ≤ r)
    (hdist : reachRadius R r ≤ dist P₀ A)
    (hout : 0 ≤ inner ℝ (unitVec ψ_A) (A - P₀)) :
    A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A := by
  rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
  rintro ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
  rw [mem_pursuitNeutralization_iff] at hneut
  rw [reachRadius_apply] at hdist
  have hxA_end : x_A t = A + (v_A * t) • unitVec ψ_A :=
    simpleMotion_constHeading_end ht0 hA
  have hdist_P : dist (x_P t) P₀ ≤ v_P * t := simpleMotion_dist_le hv_P.le ht0 hP
  have hdist_xAP₀ : dist (x_A t) P₀ ≤ R + r := by
    have htri := dist_triangle (x_A t) (x_P t) P₀
    linarith
  have ht_pos : 0 < t := by
    rcases eq_or_lt_of_le ht0 with rfl | hpos
    · rw [hxA_end, mul_zero, zero_smul, add_zero, dist_comm] at hdist_xAP₀
      have hcap0 : dist P₀ A ≤ r := by
        obtain ⟨hxP0, -⟩ := Dynamics.isPiecewiseAdmissibleProcess_iff.mp hP
        rw [hxA_end, mul_zero, zero_smul, add_zero, hxP0, dist_comm] at hneut
        exact hneut
      linarith
    · exact hpos
  have hvt_pos : 0 < v_A * t := mul_pos hv_A ht_pos
  have hsq_gt : dist P₀ A ^ 2 < dist (x_A t) P₀ ^ 2 := by
    rw [dist_eq_norm (x_A t) P₀, ← real_inner_self_eq_norm_sq, hxA_end, add_sub_right_comm,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    have hselfA : inner ℝ (A - P₀) (A - P₀) = dist P₀ A ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm]
    have hselfU : inner ℝ (unitVec ψ_A) (unitVec ψ_A) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_unitVec, one_pow]
    have hcross : inner ℝ (A - P₀) (unitVec ψ_A) = inner ℝ (unitVec ψ_A) (A - P₀) :=
      real_inner_comm _ _
    simp only [conj_trivial, hselfA, hselfU, hcross]
    nlinarith [sq_pos_of_pos hvt_pos]
  have hsq_le : dist (x_A t) P₀ ^ 2 ≤ (R + r) ^ 2 :=
    sq_le_sq₀ dist_nonneg (by linarith) |>.mpr hdist_xAP₀
  have hsq_ge : (R + r) ^ 2 ≤ dist P₀ A ^ 2 :=
    sq_le_sq₀ (by linarith) dist_nonneg |>.mpr hdist
  linarith

/-- Strict-range version of *Reach*-region safety allowing `0 ≤ v_A` and `0 ≤ R`: if
`reachRadius R r < dist P₀ A` and `0 ≤ inner ℝ (unitVec ψ_A) (A - P₀)`, then
`A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A`. -/
theorem notMem_pursuitEZSet_of_gt_reachRadius_of_outward
    {P₀ A : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 ≤ v_A) (hR : 0 ≤ R) (hr : 0 ≤ r)
    (hdist : reachRadius R r < dist P₀ A)
    (hout : 0 ≤ inner ℝ (unitVec ψ_A) (A - P₀)) :
    A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A := by
  rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
  rintro ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
  rw [mem_pursuitNeutralization_iff] at hneut
  rw [reachRadius_apply] at hdist
  have hxA_end : x_A t = A + (v_A * t) • unitVec ψ_A :=
    simpleMotion_constHeading_end ht0 hA
  have hdist_P : dist (x_P t) P₀ ≤ v_P * t := simpleMotion_dist_le hv_P.le ht0 hP
  have hdist_xAP₀ : dist (x_A t) P₀ ≤ R + r := by
    have htri := dist_triangle (x_A t) (x_P t) P₀
    linarith
  have hsq_ge : dist P₀ A ^ 2 ≤ dist (x_A t) P₀ ^ 2 := by
    rw [dist_eq_norm (x_A t) P₀, ← real_inner_self_eq_norm_sq, hxA_end, add_sub_right_comm,
      inner_add_left, inner_add_right, inner_add_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    have hselfA : inner ℝ (A - P₀) (A - P₀) = dist P₀ A ^ 2 := by
      rw [real_inner_self_eq_norm_sq, ← dist_eq_norm, dist_comm]
    have hselfU : inner ℝ (unitVec ψ_A) (unitVec ψ_A) = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_unitVec, one_pow]
    have hcross : inner ℝ (A - P₀) (unitVec ψ_A) = inner ℝ (unitVec ψ_A) (A - P₀) :=
      real_inner_comm _ _
    simp only [conj_trivial, hselfA, hselfU, hcross]
    nlinarith [mul_nonneg hv_A ht0, sq_nonneg (v_A * t)]
  have hsq_le : dist (x_A t) P₀ ^ 2 ≤ (R + r) ^ 2 :=
    sq_le_sq₀ dist_nonneg (by linarith) |>.mpr hdist_xAP₀
  have hsq_gt : (R + r) ^ 2 < dist P₀ A ^ 2 :=
    sq_lt_sq₀ (by linarith) dist_nonneg |>.mpr hdist
  linarith

/-- **Heading uniqueness on the *Apol* circle (`dist P₀ A = (1 - μ) R + r`, line 544).**
For `0 < v_P`, `0 < v_A`, `v_A < v_P`, `0 < R`, `0 ≤ r`, when `A` lies on the Apollonius bare-escape
circle `dist P₀ A = apolRadius (v_A / v_P) R r`, the Pursuer is unable to capture `A` strictly
within its range `R` (`∀ R', 0 ≤ R' → R' < R → A ∉ pursuitEZSet P₀ v_P v_A R' r ψ_A`) if and only
if the Agent heads directly away from `P₀` (`A - P₀ = dist A P₀ • unitVec ψ_A`). -/
theorem notMem_pursuitEZSet_on_apolCircle_iff_radialOutward
    {P₀ A : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 < v_A) (hlt : v_A < v_P) (hR : 0 < R) (hr : 0 ≤ r)
    (hdist : dist P₀ A = apolRadius (v_A / v_P) R r) :
    (∀ R', 0 ≤ R' → R' < R → A ∉ pursuitEZSet P₀ v_P v_A R' r ψ_A) ↔
      A - P₀ = dist A P₀ • unitVec ψ_A := by
  rw [apolRadius_apply] at hdist
  have hμ_lt : v_A / v_P < 1 := (div_lt_one hv_P).mpr hlt
  have hd_pos : 0 < dist A P₀ := by
    rw [dist_comm]; nlinarith
  constructor
  · intro hno_cap
    by_contra hnot_rad
    let T : ℝ := R / v_P
    have hT_pos : 0 < T := div_pos hR hv_P
    let g : ℝ → ℝ := fun t ↦ dist (A + (v_A * t) • unitVec ψ_A) P₀ - r - v_P * t
    have hg_cont : Continuous g :=
      ((continuous_const.add ((continuous_const.mul continuous_id).smul continuous_const)).dist
        continuous_const).sub continuous_const |>.sub (continuous_const.mul continuous_id)
    have hg0 : 0 < g 0 := by
      simp only [g, mul_zero, zero_smul, add_zero, sub_zero]
      rw [dist_comm, hdist]; nlinarith
    have hgT : g T < 0 := by
      have hvAT : v_A * T = (v_A / v_P) * R := by dsimp [T]; ring
      have hvPT : v_P * T = R := by dsimp [T]; field_simp [hv_P.ne']
      have htri_strict :
          ‖(A - P₀) + (v_A * T) • unitVec ψ_A‖ < ‖A - P₀‖ + ‖(v_A * T) • unitVec ψ_A‖ := by
        refine lt_of_le_of_ne (norm_add_le _ _) ?_
        intro heq
        have hsq_eq : ‖(A - P₀) + (v_A * T) • unitVec ψ_A‖ ^ 2 =
            (‖A - P₀‖ + ‖(v_A * T) • unitVec ψ_A‖) ^ 2 := by rw [heq]
        rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
          real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hsq_eq
        ring_nf at hsq_eq
        have hcomm0 : inner ℝ ((v_A * T) • unitVec ψ_A) (A - P₀) =
            inner ℝ (A - P₀) ((v_A * T) • unitVec ψ_A) := real_inner_comm _ _
        have hcol : inner ℝ (A - P₀) ((v_A * T) • unitVec ψ_A) =
            ‖A - P₀‖ * ‖(v_A * T) • unitVec ψ_A‖ := by linarith
        rw [inner_smul_right, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
          abs_of_pos (mul_pos hv_A hT_pos), ← dist_eq_norm] at hcol
        have hinner_eq : inner ℝ (A - P₀) (unitVec ψ_A) = dist A P₀ :=
          mul_left_cancel₀ (mul_pos hv_A hT_pos).ne' (by linarith)
        have hdiff_sq : ‖(A - P₀) - dist A P₀ • unitVec ψ_A‖ ^ 2 = 0 := by
          rw [← real_inner_self_eq_norm_sq,
            inner_sub_left (A - P₀) (dist A P₀ • unitVec ψ_A),
            inner_sub_right (A - P₀) (A - P₀) (dist A P₀ • unitVec ψ_A),
            inner_sub_right (dist A P₀ • unitVec ψ_A) (A - P₀) (dist A P₀ • unitVec ψ_A),
            inner_smul_right, inner_smul_left, inner_smul_left, inner_smul_right]
          have hselfA : inner ℝ (A - P₀) (A - P₀) = dist A P₀ ^ 2 := by
            rw [real_inner_self_eq_norm_sq, ← dist_eq_norm]
          have hselfU : inner ℝ (unitVec ψ_A) (unitVec ψ_A) = 1 := by
            rw [real_inner_self_eq_norm_sq, norm_unitVec, one_pow]
          have hcomm : inner ℝ (unitVec ψ_A) (A - P₀) = inner ℝ (A - P₀) (unitVec ψ_A) :=
            real_inner_comm _ _
          simp only [conj_trivial, hselfA, hselfU, hcomm, hinner_eq]; ring
        have hzero : (A - P₀) - dist A P₀ • unitVec ψ_A = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq)
        exact hnot_rad (sub_eq_zero.mp hzero)
      have hnormA : ‖A - P₀‖ = (1 - v_A / v_P) * R + r := by
        rw [← dist_eq_norm, dist_comm, hdist]
      have hnormU : ‖(v_A * T) • unitVec ψ_A‖ = (v_A / v_P) * R := by
        rw [norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
          abs_of_pos (mul_pos hv_A hT_pos), hvAT]
      dsimp [g]
      rw [dist_eq_norm, add_sub_right_comm, hvPT]
      linarith
    have h0_mem : (0 : ℝ) ∈ Set.Icc (g T) (g 0) := ⟨hgT.le, hg0.le⟩
    obtain ⟨t, ht_mem, hgt⟩ := intermediate_value_Icc' hT_pos.le hg_cont.continuousOn h0_mem
    have ht0 : 0 ≤ t := ht_mem.1
    have ht_lt_T : t < T := by
      rcases eq_or_lt_of_le ht_mem.2 with rfl | hltT
      · linarith
      · exact hltT
    have hvPt_lt_R : v_P * t < R := by
      calc
        v_P * t < v_P * T := mul_lt_mul_of_pos_left ht_lt_T hv_P
        _ = R := by dsimp [T]; field_simp [hv_P.ne']
    let y : EuclideanSpace ℝ (Fin 2) := A + (v_A * t) • unitVec ψ_A
    have hdist_y : dist P₀ y = v_P * t + r := by
      have hy0 : dist y P₀ - r - v_P * t = 0 := hgt
      rw [dist_comm] at hy0; linarith
    let ψ_P : ℝ := Complex.arg ⟨(y - P₀) 0, (y - P₀) 1⟩
    have hy_polar : y - P₀ = (v_P * t + r) • unitVec ψ_P := by
      have hp := sub_eq_dist_smul_unitVec_arg P₀ y
      rw [hdist_y] at hp; exact hp
    refine hno_cap (v_P * t) (mul_nonneg hv_P.le ht0) hvPt_lt_R ?_
    rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
    refine ⟨t, ht0, le_rfl, fun s ↦ P₀ + (v_P * s) • unitVec ψ_P, fun _ ↦ ψ_P,
      fun s ↦ A + (v_A * s) • unitVec ψ_A,
      isPiecewiseAdmissible_constHeading, isPiecewiseAdmissible_constHeading, ?_⟩
    rw [mem_pursuitNeutralization_iff]; dsimp only
    have hdiff : (A + (v_A * t) • unitVec ψ_A) - (P₀ + (v_P * t) • unitVec ψ_P) =
        r • unitVec ψ_P := by
      change y - (P₀ + (v_P * t) • unitVec ψ_P) = r • unitVec ψ_P
      rw [← sub_sub, hy_polar, add_smul, add_sub_cancel_left]
    rw [dist_eq_norm, hdiff, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs, abs_of_nonneg hr]
  · intro hrad R' hR'0 hR'lt
    rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
    rintro ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
    rw [mem_pursuitNeutralization_iff] at hneut
    have hxA_end : x_A t = A + (v_A * t) • unitVec ψ_A :=
      simpleMotion_constHeading_end ht0 hA
    have hxAP₀ : x_A t - P₀ = (dist A P₀ + v_A * t) • unitVec ψ_A := by
      rw [hxA_end, add_sub_right_comm, hrad, add_smul]
    have hdist_xAP₀ : dist (x_A t) P₀ = (1 - v_A / v_P) * R + r + v_A * t := by
      rw [dist_eq_norm, hxAP₀, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), dist_comm, hdist]
    have hdist_P : dist (x_P t) P₀ ≤ v_P * t := simpleMotion_dist_le hv_P.le ht0 hP
    have htri : dist (x_A t) P₀ ≤ dist (x_A t) (x_P t) + dist (x_P t) P₀ :=
      dist_triangle (x_A t) (x_P t) P₀
    have hR_le : (v_P - v_A) * R ≤ (v_P - v_A) * (v_P * t) := by
      have h1 : (1 - v_A / v_P) * R + v_A * t ≤ v_P * t := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hv_P.le
      calc
        (v_P - v_A) * R = v_P * ((1 - v_A / v_P) * R + v_A * t) - v_P * (v_A * t) := by
          field_simp [hv_P.ne']; ring
        _ ≤ v_P * (v_P * t) - v_P * (v_A * t) := by linarith
        _ = (v_P - v_A) * (v_P * t) := by ring
    have hR_le_vPt : R ≤ v_P * t := le_of_mul_le_mul_left hR_le (sub_pos.mpr hlt)
    linarith

/-- Outside the Apollonius circle (`apolRadius (v_A / v_P) R r < dist P₀ A`), heading directly
away from `P₀` guarantees `A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A`. -/
theorem notMem_pursuitEZSet_of_gt_apolRadius_of_radialOutward
    {P₀ A : EuclideanSpace ℝ (Fin 2)} {v_P v_A R r ψ_A : ℝ}
    (hv_P : 0 < v_P) (hv_A : 0 ≤ v_A) (hlt : v_A ≤ v_P)
    (hdist : apolRadius (v_A / v_P) R r < dist P₀ A)
    (hrad : A - P₀ = dist A P₀ • unitVec ψ_A) :
    A ∉ pursuitEZSet P₀ v_P v_A R r ψ_A := by
  rw [mem_pursuitEZSet_iff, mem_pursuitEZ_iff, mem_engagementZone_iff]
  rintro ⟨t, ht0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
  rw [mem_pursuitNeutralization_iff] at hneut
  dsimp only at hneut
  rw [apolRadius_apply] at hdist
  have hxA_end : x_A t = A + (v_A * t) • unitVec ψ_A :=
    simpleMotion_constHeading_end ht0 hA
  have hxAP₀ : x_A t - P₀ = (dist A P₀ + v_A * t) • unitVec ψ_A := by
    rw [hxA_end, add_sub_right_comm, hrad, add_smul]
  have hdist_xAP₀ : dist (x_A t) P₀ = dist A P₀ + v_A * t := by
    rw [dist_eq_norm, hxAP₀, norm_smul, norm_unitVec, mul_one, Real.norm_eq_abs,
      abs_of_nonneg (add_nonneg dist_nonneg (mul_nonneg hv_A ht0))]
  have hdist_P : dist (x_P t) P₀ ≤ v_P * t := simpleMotion_dist_le hv_P.le ht0 hP
  have htri : dist (x_A t) P₀ ≤ dist (x_A t) (x_P t) + dist (x_P t) P₀ :=
    dist_triangle (x_A t) (x_P t) P₀
  have hR_le : v_P * t - v_A * t ≤ (1 - v_A / v_P) * R := by
    have h1 : 0 ≤ 1 - v_A / v_P := sub_nonneg.mpr ((div_le_one hv_P).mpr hlt)
    calc
      v_P * t - v_A * t = (1 - v_A / v_P) * (v_P * t) := by field_simp [hv_P.ne']
      _ ≤ (1 - v_A / v_P) * R := mul_le_mul_of_nonneg_left hhor h1
  rw [dist_comm P₀ A] at hdist
  linarith

end SafetyAndHeadingDependence

/-! ### Section 4: Explicit Tangent-Circle Circumnavigation Trajectory and EZ Feasibility -/

section CircumnavigationTrajectory

/-- Three-phase tangent-circle circumnavigation trajectory around `P₀` of radius `R_hat` from
`A₀` (entry angle `θ₁`) to `A_f` (exit angle `θ₂`) at speed `μ`:
1. straight-line tangent approach from `A₀` to `P₀ + R_hat • unitVec θ₁` over `[0, t₁]`,
2. circular arc `s ↦ P₀ + R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁))` over `(t₁, t₁ + t_arc]`,
3. tangent departure from `P₀ + R_hat • unitVec θ₂` to `A_f` over `(t₁ + t_arc, t_f]`. -/
@[expose] noncomputable def circumnavPath (P₀ A₀ : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ s : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
  let t_arc := R_hat * (θ₁ - θ₂) / μ
  if s ≤ t₁ then
    A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2)
  else if s ≤ t₁ + t_arc then
    P₀ + R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁))
  else
    (P₀ + R_hat • unitVec θ₂) + (μ * (s - (t₁ + t_arc))) • unitVec (θ₂ - Real.pi / 2)

/-- Definitional unfolding of `Papers.arxiv_2311_06165.circumnavPath`. -/
theorem circumnavPath_def (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (μ R_hat θ₁ θ₂ : ℝ) :
    circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ = fun s ↦
      let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
      let t_arc := R_hat * (θ₁ - θ₂) / μ
      if s ≤ t₁ then
        A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2)
      else if s ≤ t₁ + t_arc then
        P₀ + R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁))
      else
        (P₀ + R_hat • unitVec θ₂) + (μ * (s - (t₁ + t_arc))) • unitVec (θ₂ - Real.pi / 2) :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2311_06165.circumnavPath`. -/
@[simp, grind =] theorem circumnavPath_apply (P₀ A₀ : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ s : ℝ) :
    circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s =
      let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
      let t_arc := R_hat * (θ₁ - θ₂) / μ
      if s ≤ t₁ then
        A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2)
      else if s ≤ t₁ + t_arc then
        P₀ + R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁))
      else
        (P₀ + R_hat • unitVec θ₂) + (μ * (s - (t₁ + t_arc))) • unitVec (θ₂ - Real.pi / 2) :=
  rfl

/-- Piecewise-continuous heading control `ψ(s)` steering `circumnavPath` at speed `μ`. -/
@[expose] noncomputable def circumnavHeading (P₀ A₀ : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ s : ℝ) : ℝ :=
  let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
  let t_arc := R_hat * (θ₁ - θ₂) / μ
  if s ≤ t₁ then
    θ₁ - Real.pi / 2
  else if s ≤ t₁ + t_arc then
    θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2
  else
    θ₂ - Real.pi / 2

/-- Definitional unfolding of `Papers.arxiv_2311_06165.circumnavHeading`. -/
theorem circumnavHeading_def (P₀ A₀ : EuclideanSpace ℝ (Fin 2)) (μ R_hat θ₁ θ₂ : ℝ) :
    circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ = fun s ↦
      let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
      let t_arc := R_hat * (θ₁ - θ₂) / μ
      if s ≤ t₁ then
        θ₁ - Real.pi / 2
      else if s ≤ t₁ + t_arc then
        θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2
      else
        θ₂ - Real.pi / 2 :=
  rfl

/-- Pointwise evaluation of `Papers.arxiv_2311_06165.circumnavHeading`. -/
@[simp, grind =] theorem circumnavHeading_apply (P₀ A₀ : EuclideanSpace ℝ (Fin 2))
    (μ R_hat θ₁ θ₂ s : ℝ) :
    circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s =
      let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
      let t_arc := R_hat * (θ₁ - θ₂) / μ
      if s ≤ t₁ then
        θ₁ - Real.pi / 2
      else if s ≤ t₁ + t_arc then
        θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2
      else
        θ₂ - Real.pi / 2 :=
  rfl

/-- Tangent entry geometry: for `0 < R_hat < dist P₀ A₀`, the entry
point `E₁ = P₀ + R_hat • unitVec θ₁` (`θ₁ = circumnavEntryAngle P₀ A₀ R_hat`) satisfies
`E₁ - A₀ = √(dist P₀ A₀ ^ 2 - R_hat ^ 2) • unitVec (θ₁ - π / 2)`. -/
theorem circumnavEntry_tangent_eq {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {R_hat : ℝ}
    (hR : 0 < R_hat) (hdist : R_hat < dist P₀ A₀) :
    let θ₁ := circumnavEntryAngle P₀ A₀ R_hat
    (P₀ + R_hat • unitVec θ₁) - A₀ =
      Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) • unitVec (θ₁ - Real.pi / 2) := by
  intro θ₁
  let d₀ := dist P₀ A₀
  have hd₀ : 0 < d₀ := lt_trans hR hdist
  let α₀ := Complex.arg ⟨A₀ 0 - P₀ 0, A₀ 1 - P₀ 1⟩
  let φ₀ := Real.arccos (R_hat / d₀)
  have hθ₁ : θ₁ = α₀ - φ₀ := circumnavEntryAngle_apply P₀ A₀ R_hat
  have hα₀ : α₀ = θ₁ + φ₀ := by linarith
  have hratio_le : R_hat / d₀ ≤ 1 := (div_le_one hd₀).mpr hdist.le
  have hratio_ge : -1 ≤ R_hat / d₀ := by linarith [div_nonneg hR.le hd₀.le]
  have hcos : d₀ * Real.cos φ₀ = R_hat := by
    dsimp [φ₀]; rw [Real.cos_arccos hratio_ge hratio_le]; field_simp [hd₀.ne']
  have hsin : d₀ * Real.sin φ₀ = Real.sqrt (d₀ ^ 2 - R_hat ^ 2) := by
    dsimp [φ₀]; rw [Real.sin_arccos]
    calc
      d₀ * Real.sqrt (1 - (R_hat / d₀) ^ 2)
          = Real.sqrt (d₀ ^ 2) * Real.sqrt (1 - (R_hat / d₀) ^ 2) := by rw [Real.sqrt_sq hd₀.le]
      _ = Real.sqrt (d₀ ^ 2 * (1 - (R_hat / d₀) ^ 2)) := by
          rw [← Real.sqrt_mul (sq_nonneg d₀)]
      _ = Real.sqrt (d₀ ^ 2 - R_hat ^ 2) := by congr 1; field_simp [hd₀.ne']
  have hpolar : A₀ - P₀ =
      R_hat • unitVec θ₁ - Real.sqrt (d₀ ^ 2 - R_hat ^ 2) • unitVec (θ₁ - Real.pi / 2) := by
    have hp := sub_eq_dist_smul_unitVec_arg P₀ A₀
    change A₀ - P₀ = d₀ • unitVec α₀ at hp
    rw [hp, hα₀, add_comm θ₁ φ₀, ← planarRot_unitVec, EuclideanGeometry.planarRot_apply,
      smul_add, smul_smul, smul_smul, hcos, hsin, unitVec_sub_pi_div_two]
    simp [sub_eq_add_neg]
  calc
    (P₀ + R_hat • unitVec θ₁) - A₀ = R_hat • unitVec θ₁ - (A₀ - P₀) := by abel
    _ = Real.sqrt (d₀ ^ 2 - R_hat ^ 2) • unitVec (θ₁ - Real.pi / 2) := by
        rw [hpolar]; abel

/-- Tangent exit geometry: for `0 < R_hat < dist P₀ A_f`, the exit
point `E₂ = P₀ + R_hat • unitVec θ₂` (`θ₂ = circumnavExitAngle P₀ A_f R_hat`) satisfies
`A_f - E₂ = √(dist P₀ A_f ^ 2 - R_hat ^ 2) • unitVec (θ₂ - π / 2)`. -/
theorem circumnavExit_tangent_eq {P₀ A_f : EuclideanSpace ℝ (Fin 2)} {R_hat : ℝ}
    (hR : 0 < R_hat) (hdist : R_hat < dist P₀ A_f) :
    let θ₂ := circumnavExitAngle P₀ A_f R_hat
    A_f - (P₀ + R_hat • unitVec θ₂) =
      Real.sqrt (dist P₀ A_f ^ 2 - R_hat ^ 2) • unitVec (θ₂ - Real.pi / 2) := by
  intro θ₂
  let d_f := dist P₀ A_f
  have hdf : 0 < d_f := lt_trans hR hdist
  let α_f := Complex.arg ⟨A_f 0 - P₀ 0, A_f 1 - P₀ 1⟩
  let φ_f := Real.arccos (R_hat / d_f)
  have hθ₂ : θ₂ = α_f + φ_f := circumnavExitAngle_apply P₀ A_f R_hat
  have hα_f : α_f = (-φ_f) + θ₂ := by linarith
  have hratio_le : R_hat / d_f ≤ 1 := (div_le_one hdf).mpr hdist.le
  have hratio_ge : -1 ≤ R_hat / d_f := by linarith [div_nonneg hR.le hdf.le]
  have hcos : d_f * Real.cos φ_f = R_hat := by
    dsimp [φ_f]; rw [Real.cos_arccos hratio_ge hratio_le]; field_simp [hdf.ne']
  have hsin : d_f * Real.sin φ_f = Real.sqrt (d_f ^ 2 - R_hat ^ 2) := by
    dsimp [φ_f]; rw [Real.sin_arccos]
    calc
      d_f * Real.sqrt (1 - (R_hat / d_f) ^ 2)
          = Real.sqrt (d_f ^ 2) * Real.sqrt (1 - (R_hat / d_f) ^ 2) := by rw [Real.sqrt_sq hdf.le]
      _ = Real.sqrt (d_f ^ 2 * (1 - (R_hat / d_f) ^ 2)) := by
          rw [← Real.sqrt_mul (sq_nonneg d_f)]
      _ = Real.sqrt (d_f ^ 2 - R_hat ^ 2) := by congr 1; field_simp [hdf.ne']
  have hpolar : A_f - P₀ =
      R_hat • unitVec θ₂ + Real.sqrt (d_f ^ 2 - R_hat ^ 2) • unitVec (θ₂ - Real.pi / 2) := by
    have hp := sub_eq_dist_smul_unitVec_arg P₀ A_f
    change A_f - P₀ = d_f • unitVec α_f at hp
    rw [hp, hα_f, ← planarRot_unitVec, EuclideanGeometry.planarRot_apply, Real.cos_neg,
      Real.sin_neg, smul_add, smul_smul, smul_smul, hcos, mul_neg, hsin,
      unitVec_sub_pi_div_two]
    simp [sub_eq_add_neg]
  calc
    A_f - (P₀ + R_hat • unitVec θ₂) = (A_f - P₀) - R_hat • unitVec θ₂ := by abel
    _ = Real.sqrt (d_f ^ 2 - R_hat ^ 2) • unitVec (θ₂ - Real.pi / 2) := by
        rw [hpolar]; abel

/-- Initial position of `circumnavPath` at `s = 0` equals `A₀`. -/
theorem circumnavPath_zero {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {μ R_hat θ₁ θ₂ : ℝ}
    (hμ : 0 < μ) (hR : 0 < R_hat) (hdist₀ : R_hat < dist P₀ A₀) :
    circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ 0 = A₀ := by
  have hsq_pos : 0 ≤ dist P₀ A₀ ^ 2 - R_hat ^ 2 := by nlinarith
  have ht₁_nonneg : 0 ≤ Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ :=
    div_nonneg (Real.sqrt_nonneg _) hμ.le
  rw [circumnavPath_apply]
  dsimp only
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd ht₁_nonneg h), mul_zero, zero_smul, add_zero]

/-- Terminal position of `circumnavPath` at `t_f = circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂`
equals `A_f` when `θ₁ = circumnavEntryAngle P₀ A₀ R_hat`,
`θ₂ = circumnavExitAngle P₀ A_f R_hat`, and `θ₂ ≤ θ₁`. -/
theorem circumnavPath_end {P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)} {μ R_hat : ℝ}
    (hμ : 0 < μ) (hR : 0 < R_hat) (hdist_f : R_hat < dist P₀ A_f)
    (hθ : circumnavExitAngle P₀ A_f R_hat ≤ circumnavEntryAngle P₀ A₀ R_hat) :
    let θ₁ := circumnavEntryAngle P₀ A₀ R_hat
    let θ₂ := circumnavExitAngle P₀ A_f R_hat
    let t_f := circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂
    circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ t_f = A_f := by
  intro θ₁ θ₂ t_f
  let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
  let t_arc := R_hat * (θ₁ - θ₂) / μ
  let t₂ := Real.sqrt (dist P₀ A_f ^ 2 - R_hat ^ 2) / μ
  have habs : |θ₂ - θ₁| = θ₁ - θ₂ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hθ)]; ring
  have htf_eq : t_f = t₁ + t_arc + t₂ := by
    dsimp [t_f, t₁, t_arc, t₂]
    rw [circumnavTime_apply, habs]; ring
  have ht_arc_nonneg : 0 ≤ t_arc :=
    div_nonneg (mul_nonneg hR.le (sub_nonneg.mpr hθ)) hμ.le
  have ht₂_pos : 0 < t₂ := by
    dsimp [t₂]
    exact div_pos (Real.sqrt_pos.mpr (by nlinarith)) hμ
  rw [circumnavPath_apply]
  dsimp only
  rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith)),
    ite_eq_right_iff.mpr (fun h ↦ absurd h (by linarith))]
  have hrem : t_f - (t₁ + t_arc) = t₂ := by linarith
  have hμt₂ : μ * t₂ = Real.sqrt (dist P₀ A_f ^ 2 - R_hat ^ 2) := by
    dsimp [t₂]; field_simp [hμ.ne']
  rw [hrem, hμt₂, ← circumnavExit_tangent_eq hR hdist_f]
  abel

/-- **Admissibility of the circumnavigation process.** For `0 < μ`,
`0 < R_hat`, `R_hat < dist P₀ A₀`, `R_hat < dist P₀ A_f`, and `θ₂ ≤ θ₁`, the pair
`(circumnavPath, circumnavHeading)` is a valid `Dynamics.IsPiecewiseAdmissibleProcess` on
`[0, t_f]` starting at `A₀` and reaching `A_f` at `t_f = circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂`. -/
theorem circumnavPath_isPiecewiseAdmissible
    {P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)} {μ R_hat : ℝ}
    (hμ : 0 < μ) (hR : 0 < R_hat) (hdist₀ : R_hat < dist P₀ A₀) (hdist_f : R_hat < dist P₀ A_f)
    (hθ : circumnavExitAngle P₀ A_f R_hat ≤ circumnavEntryAngle P₀ A₀ R_hat) :
    let θ₁ := circumnavEntryAngle P₀ A₀ R_hat
    let θ₂ := circumnavExitAngle P₀ A_f R_hat
    let t_f := circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂
    Dynamics.IsPiecewiseAdmissibleProcess (simpleMotionRHS μ) (fun _ _ _ ↦ 1) Set.univ 0 t_f A₀
      (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂) (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂) ∧
      circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ t_f = A_f := by
  intro θ₁ θ₂ t_f
  refine ⟨?_, circumnavPath_end hμ hR hdist_f hθ⟩
  let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
  let t_arc := R_hat * (θ₁ - θ₂) / μ
  let t₂ := Real.sqrt (dist P₀ A_f ^ 2 - R_hat ^ 2) / μ
  have habs : |θ₂ - θ₁| = θ₁ - θ₂ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hθ)]; ring
  have htf_eq : t_f = t₁ + t_arc + t₂ := by
    dsimp [t_f, t₁, t_arc, t₂]
    rw [circumnavTime_apply, habs]; ring
  have ht₁_nonneg : 0 ≤ t₁ :=
    div_nonneg (Real.sqrt_nonneg _) hμ.le
  have ht_arc_nonneg : 0 ≤ t_arc :=
    div_nonneg (mul_nonneg hR.le (sub_nonneg.mpr hθ)) hμ.le
  have ht₂_nonneg : 0 ≤ t₂ :=
    div_nonneg (Real.sqrt_nonneg _) hμ.le
  let x₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2)
  let x₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ P₀ + R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁))
  let x₃ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ (P₀ + R_hat • unitVec θ₂) + (μ * (s - (t₁ + t_arc))) • unitVec (θ₂ - Real.pi / 2)
  have hx₁_cont : Continuous x₁ := by dsimp [x₁]; fun_prop
  have hx₂_cont : Continuous x₂ := by dsimp [x₂]; fun_prop
  have hx₃_cont : Continuous x₃ := by dsimp [x₃]; fun_prop
  have hj₁ : x₁ t₁ = x₂ t₁ := by
    have hμt₁ : μ * t₁ = Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) := by
      dsimp [t₁]; field_simp [hμ.ne']
    dsimp [x₁, x₂]
    rw [hμt₁, ← circumnavEntry_tangent_eq hR hdist₀, sub_self, mul_zero, sub_zero]
    abel
  have hj₂ : x₂ (t₁ + t_arc) = x₃ (t₁ + t_arc) := by
    have hang : θ₁ - (μ / R_hat) * (t₁ + t_arc - t₁) = θ₂ := by
      dsimp [t_arc]; field_simp [hR.ne', hμ.ne']; ring
    dsimp [x₂, x₃]
    rw [hang, sub_self, mul_zero, zero_smul, add_zero]
  let x₂₃ : ℝ → EuclideanSpace ℝ (Fin 2) := fun s ↦ if s ≤ t₁ + t_arc then x₂ s else x₃ s
  have hx₂₃_cont : Continuous x₂₃ :=
    hx₂_cont.if (fun s hs ↦ by
      change s ∈ frontier (Set.Iic (t₁ + t_arc)) at hs
      rw [frontier_Iic, Set.mem_singleton_iff] at hs
      rw [hs]; exact hj₂) hx₃_cont
  have hx_cont : Continuous (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂) := by
    have hfun : circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ = fun s ↦ if s ≤ t₁ then x₁ s else x₂₃ s := by
      ext s; rw [circumnavPath_apply]
    rw [hfun]
    refine hx₁_cont.if (fun s hs ↦ ?_) hx₂₃_cont
    change s ∈ frontier (Set.Iic t₁) at hs
    rw [frontier_Iic, Set.mem_singleton_iff] at hs
    rw [hs, hj₁]
    dsimp only [x₂₃]
    exact (ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith : t₁ ≤ t₁ + t_arc) h)).symm
  have ht₁_eq : t₁ = Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ := rfl
  have ht_arc_eq : t_arc = R_hat * (θ₁ - θ₂) / μ := rfl
  let F₁ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ μ • unitVec (θ₁ - Real.pi / 2)
  let F₂ : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ μ • unitVec (θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2)
  let F₃ : ℝ → EuclideanSpace ℝ (Fin 2) := fun _ ↦ μ • unitVec (θ₂ - Real.pi / 2)
  have hF₁_int : IntervalIntegrable F₁ MeasureTheory.volume 0 t₁ :=
    continuous_const.intervalIntegrable _ _
  have hF₂_cont : Continuous F₂ := by dsimp [F₂]; fun_prop
  have hF₂_int : IntervalIntegrable F₂ MeasureTheory.volume t₁ (t₁ + t_arc) :=
    hF₂_cont.intervalIntegrable _ _
  have hF₃_int : IntervalIntegrable F₃ MeasureTheory.volume (t₁ + t_arc) t_f :=
    continuous_const.intervalIntegrable _ _
  have hf_int₁ : IntervalIntegrable
      (fun s ↦ simpleMotionRHS μ s (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s)
        (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s)) MeasureTheory.volume 0 t₁ := by
    refine hF₁_int.congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le ht₁_nonneg] at hs
    simp only [simpleMotionRHS_apply, circumnavHeading_apply, F₁]
    rw [← ht₁_eq, ← ht_arc_eq]; split_ifs <;> first | rfl | linarith [hs.2]
  have hf_int₂ : IntervalIntegrable
      (fun s ↦ simpleMotionRHS μ s (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s)
        (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s)) MeasureTheory.volume t₁ (t₁ + t_arc) := by
    refine hF₂_int.congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hs
    simp only [simpleMotionRHS_apply, circumnavHeading_apply, F₂]
    rw [← ht₁_eq, ← ht_arc_eq]; split_ifs <;> first | rfl | linarith [hs.1, hs.2]
  have hf_int₃ : IntervalIntegrable
      (fun s ↦ simpleMotionRHS μ s (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s)
        (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s)) MeasureTheory.volume (t₁ + t_arc) t_f := by
    refine hF₃_int.congr fun s hs ↦ ?_
    rw [Set.uIoc_of_le (by linarith)] at hs
    simp only [simpleMotionRHS_apply, circumnavHeading_apply, F₃]
    rw [← ht₁_eq, ← ht_arc_eq]; split_ifs <;> first | rfl | linarith [hs.1]
  refine Dynamics.isPiecewiseAdmissibleProcess_iff.mpr
    ⟨circumnavPath_zero hμ hR hdist₀, hx_cont.continuousOn, fun _ _ ↦ trivial,
      (hf_int₁.trans hf_int₂).trans hf_int₃, intervalIntegrable_const,
      {t₁, t₁ + t_arc}, fun s hs ↦ ?_⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_sdiff, Set.mem_Ioo,
    Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hs
  obtain ⟨⟨hs0, hstf⟩, hne₁, hne₂⟩ := hs
  rcases lt_or_gt_of_ne hne₁ with hlt₁ | hgt₁
  · have hev : circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ =ᶠ[nhds s] x₁ := by
      filter_upwards [eventually_lt_nhds hlt₁] with τ hτ
      rw [circumnavPath_apply]; dsimp only [x₁]; rw [← ht₁_eq, ← ht_arc_eq]
      split_ifs <;> first | rfl | linarith
    have hd₁ : HasDerivAt x₁ (μ • unitVec (θ₁ - Real.pi / 2)) s := by
      have hlin : HasDerivAt (fun τ : ℝ ↦ μ * τ) μ s := by
        simpa using (hasDerivAt_id s).const_mul μ
      simpa [x₁, one_smul] using (hlin.smul_const (unitVec (θ₁ - Real.pi / 2))).const_add A₀
    have hpsi : circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s = θ₁ - Real.pi / 2 := by
      rw [circumnavHeading_apply]; dsimp only; rw [← ht₁_eq, ← ht_arc_eq]
      split_ifs <;> first | rfl | linarith
    rw [simpleMotionRHS_apply, hpsi]
    exact hd₁.congr_of_eventuallyEq hev
  · rcases lt_or_gt_of_ne hne₂ with hlt₂ | hgt₂
    · have hev : circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ =ᶠ[nhds s] x₂ := by
        filter_upwards [Ioo_mem_nhds hgt₁ hlt₂] with τ hτ
        rw [circumnavPath_apply]; dsimp only [x₂]; rw [← ht₁_eq, ← ht_arc_eq]
        split_ifs <;> first | rfl | linarith [hτ.1, hτ.2]
      let φ : ℝ → ℝ := fun τ ↦ θ₁ - (μ / R_hat) * (τ - t₁)
      have hφ_deriv : HasDerivAt φ (-(μ / R_hat)) s := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ - t₁) 1 s := (hasDerivAt_id s).sub_const t₁
        have h2 : HasDerivAt (fun τ : ℝ ↦ (μ / R_hat) * (τ - t₁)) (μ / R_hat) s := by
          simpa using h1.const_mul (μ / R_hat)
        simpa [φ] using h2.const_sub θ₁
      have hu_deriv : HasDerivAt (fun τ ↦ unitVec (φ τ))
          ((-(μ / R_hat)) • EuclideanGeometry.rot90 (unitVec (φ s))) s :=
        (hasDerivAt_unitVec (φ s)).scomp s hφ_deriv
      have hx₂_deriv : HasDerivAt x₂ (μ • unitVec (φ s - Real.pi / 2)) s := by
        have hsmul := hu_deriv.const_smul R_hat
        have hvec : R_hat • ((-(μ / R_hat)) • EuclideanGeometry.rot90 (unitVec (φ s))) =
            μ • unitVec (φ s - Real.pi / 2) := by
          rw [smul_smul, unitVec_sub_pi_div_two, smul_neg, ← neg_smul]
          congr 1; field_simp [hR.ne']
        rw [hvec] at hsmul
        simpa [x₂, φ] using hsmul.const_add P₀
      have hpsi : circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s = φ s - Real.pi / 2 := by
        rw [circumnavHeading_apply]; dsimp only [φ]; rw [← ht₁_eq, ← ht_arc_eq]
        split_ifs <;> first | rfl | linarith
      rw [simpleMotionRHS_apply, hpsi]
      exact hx₂_deriv.congr_of_eventuallyEq hev
    · have hev : circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ =ᶠ[nhds s] x₃ := by
        filter_upwards [eventually_gt_nhds hgt₂] with τ hτ
        rw [circumnavPath_apply]; dsimp only [x₃]; rw [← ht₁_eq, ← ht_arc_eq]
        split_ifs <;> first | rfl | linarith
      have hd₃ : HasDerivAt x₃ (μ • unitVec (θ₂ - Real.pi / 2)) s := by
        have h1 : HasDerivAt (fun τ : ℝ ↦ τ - (t₁ + t_arc)) 1 s :=
          (hasDerivAt_id s).sub_const (t₁ + t_arc)
        have h2 : HasDerivAt (fun τ : ℝ ↦ μ * (τ - (t₁ + t_arc))) μ s := by
          simpa using h1.const_mul μ
        simpa [x₃, one_smul] using
          (h2.smul_const (unitVec (θ₂ - Real.pi / 2))).const_add (P₀ + R_hat • unitVec θ₂)
      have hpsi : circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s = θ₂ - Real.pi / 2 := by
        rw [circumnavHeading_apply]; dsimp only; rw [← ht₁_eq, ← ht_arc_eq]
        split_ifs <;> first | rfl | linarith
      rw [simpleMotionRHS_apply, hpsi]
      exact hd₃.congr_of_eventuallyEq hev

private lemma circumnavPath_ray_dist_ge
    {P₀ A₀ : EuclideanSpace ℝ (Fin 2)} {μ R_hat θ₂ s τ : ℝ}
    (hμ : 0 < μ) (hR : 0 < R_hat) (hdist₀ : R_hat < dist P₀ A₀) :
    let θ₁ := circumnavEntryAngle P₀ A₀ R_hat
    R_hat ≤ dist P₀ (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s +
      (μ * τ) • unitVec (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s)) := by
  intro θ₁
  let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
  let t_arc := R_hat * (θ₁ - θ₂) / μ
  have hsq_ge : ∃ a : ℝ,
      dist P₀ (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s +
        (μ * τ) • unitVec (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s)) ^ 2 =
      R_hat ^ 2 + a ^ 2 := by
    rw [circumnavPath_apply, circumnavHeading_apply]
    dsimp only
    split_ifs with hs₁ hs₂
    · refine ⟨μ * (s + τ - t₁), ?_⟩
      have hμt₁ : μ * t₁ = Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) := by
        dsimp [t₁]; field_simp [hμ.ne']
      have hdiff : (A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2) +
          (μ * τ) • unitVec (θ₁ - Real.pi / 2)) - P₀ =
          R_hat • unitVec θ₁ + (μ * (s + τ - t₁)) • unitVec (θ₁ - Real.pi / 2) := by
        have htan := circumnavEntry_tangent_eq hR hdist₀
        dsimp only at htan
        calc
          (A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2) +
              (μ * τ) • unitVec (θ₁ - Real.pi / 2)) - P₀
              = R_hat • unitVec θ₁ - ((P₀ + R_hat • unitVec θ₁) - A₀) +
                  (μ * (s + τ)) • unitVec (θ₁ - Real.pi / 2) := by
                  rw [add_assoc A₀, ← add_smul, ← mul_add]; abel
          _ = R_hat • unitVec θ₁ - (μ * t₁) • unitVec (θ₁ - Real.pi / 2) +
                  (μ * (s + τ)) • unitVec (θ₁ - Real.pi / 2) := by
                  rw [htan, hμt₁]
          _ = R_hat • unitVec θ₁ + (μ * (s + τ - t₁)) • unitVec (θ₁ - Real.pi / 2) := by
                  rw [mul_sub, sub_smul]; abel
      rw [dist_comm, dist_eq_norm, hdiff, norm_ortho_comb_sq]
    · refine ⟨μ * τ, ?_⟩
      have hdiff : (P₀ + R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁)) +
          (μ * τ) • unitVec (θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2)) - P₀ =
          R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁)) +
            (μ * τ) • unitVec (θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2) := by abel
      rw [dist_comm, dist_eq_norm, hdiff, norm_ortho_comb_sq]
    · refine ⟨μ * (s - (t₁ + t_arc) + τ), ?_⟩
      have hdiff : ((P₀ + R_hat • unitVec θ₂) +
          (μ * (s - (t₁ + t_arc))) • unitVec (θ₂ - Real.pi / 2) +
          (μ * τ) • unitVec (θ₂ - Real.pi / 2)) - P₀ =
          R_hat • unitVec θ₂ +
            (μ * (s - (t₁ + t_arc) + τ)) • unitVec (θ₂ - Real.pi / 2) := by
        rw [add_assoc (P₀ + R_hat • unitVec θ₂), ← add_smul, ← mul_add]; abel
      rw [dist_comm, dist_eq_norm, hdiff, norm_ortho_comb_sq]
  obtain ⟨a, ha⟩ := hsq_ge
  have hsq : R_hat ^ 2 ≤ dist P₀ (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s +
      (μ * τ) • unitVec (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s)) ^ 2 := by
    rw [ha]; linarith [sq_nonneg a]
  exact (sq_le_sq₀ hR.le dist_nonneg).mp hsq

/-- **EZ feasibility of tangent-circle circumnavigation.** For any
circumnavigation radius `R_hat` strictly exceeding `reachRadius R r = R + r` (with `0 < μ`,
`0 < R`, `0 ≤ r`, `R_hat < dist P₀ A₀`, `R_hat < dist P₀ A_f`, and `θ₂ ≤ θ₁`), the explicit
three-phase trajectory `(circumnavPath, circumnavHeading)` solves the EZ-avoidance constraints
of `\label{eq:path_planning}` over `[0, t_f]`. -/
theorem circumnavPath_isEZFeasiblePath
    {P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)} {μ R r R_hat : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (hr : 0 ≤ r) (hR_hat : reachRadius R r < R_hat)
    (hdist₀ : R_hat < dist P₀ A₀) (hdist_f : R_hat < dist P₀ A_f)
    (hθ : circumnavExitAngle P₀ A_f R_hat ≤ circumnavEntryAngle P₀ A₀ R_hat) :
    let θ₁ := circumnavEntryAngle P₀ A₀ R_hat
    let θ₂ := circumnavExitAngle P₀ A_f R_hat
    let t_f := circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂
    IsEZFeasiblePath P₀ A₀ A_f 1 μ R r t_f
      (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂) (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂) := by
  intro θ₁ θ₂ t_f
  rw [reachRadius_apply] at hR_hat
  have hR_hat_pos : 0 < R_hat := by linarith
  have habs : |θ₂ - θ₁| = θ₁ - θ₂ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hθ)]; ring
  have htf_nonneg : 0 ≤ t_f := by
    dsimp [t_f]
    rw [circumnavTime_apply, habs]
    exact div_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hR_hat_pos.le (sub_nonneg.mpr hθ))) hμ.le
  obtain ⟨hadm, hend⟩ := circumnavPath_isPiecewiseAdmissible hμ hR_hat_pos hdist₀ hdist_f hθ
  refine isEZFeasiblePath_iff.mpr ⟨htf_nonneg, hadm, hend, fun s _ ↦ ?_⟩
  rw [mem_pursuitEZ_iff, mem_engagementZone_iff]
  rintro ⟨τ, hτ0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
  rw [mem_pursuitNeutralization_iff] at hneut
  have hxA_end : x_A τ = circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s +
      (μ * τ) • unitVec (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s) :=
    simpleMotion_constHeading_end hτ0 hA
  have hdist_P : dist (x_P τ) P₀ ≤ 1 * τ := simpleMotion_dist_le zero_le_one hτ0 hP
  have hdist_ray : R_hat ≤ dist P₀ (x_A τ) := by
    rw [hxA_end]; exact circumnavPath_ray_dist_ge hμ hR_hat_pos hdist₀
  have htri : dist P₀ (x_A τ) ≤ dist (x_A τ) (x_P τ) + dist (x_P τ) P₀ := by
    rw [dist_comm P₀ (x_A τ)]; exact dist_triangle (x_A τ) (x_P τ) P₀
  linarith

/-- Specialization of `circumnavPath_isEZFeasiblePath` to the *Worst*-case circle
`R_hat = worstRadius μ R r = (1 + μ) * R + r`. -/
theorem circumnavPath_worstRadius_isEZFeasiblePath
    {P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)} {μ R r : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (hr : 0 ≤ r)
    (hdist₀ : worstRadius μ R r < dist P₀ A₀) (hdist_f : worstRadius μ R r < dist P₀ A_f)
    (hθ : circumnavExitAngle P₀ A_f (worstRadius μ R r) ≤
      circumnavEntryAngle P₀ A₀ (worstRadius μ R r)) :
    let R_hat := worstRadius μ R r
    let θ₁ := circumnavEntryAngle P₀ A₀ R_hat
    let θ₂ := circumnavExitAngle P₀ A_f R_hat
    let t_f := circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂
    IsEZFeasiblePath P₀ A₀ A_f 1 μ R r t_f
      (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂) (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂) :=
  circumnavPath_isEZFeasiblePath hμ hR hr (reachRadius_lt_worstRadius r hμ hR) hdist₀ hdist_f hθ

/-- Specialization of `circumnavPath_isEZFeasiblePath` to the *Reach* capturability circle
`R_hat = reachRadius R r = R + r` whenever the tangent approach leg has duration `t₁ < R`
(`dist P₀ A₀ < Real.sqrt ((μ * R) ^ 2 + reachRadius R r ^ 2)`), avoiding closed-boundary
contact at `t = R`. -/
theorem circumnavPath_reachRadius_isEZFeasiblePath
    {P₀ A₀ A_f : EuclideanSpace ℝ (Fin 2)} {μ R r : ℝ}
    (hμ : 0 < μ) (hR : 0 < R) (hr : 0 ≤ r)
    (hdist₀ : reachRadius R r < dist P₀ A₀)
    (hdist₀_ub : dist P₀ A₀ < Real.sqrt ((μ * R) ^ 2 + reachRadius R r ^ 2))
    (hdist_f : reachRadius R r < dist P₀ A_f)
    (hθ : circumnavExitAngle P₀ A_f (reachRadius R r) ≤
      circumnavEntryAngle P₀ A₀ (reachRadius R r)) :
    let R_hat := reachRadius R r
    let θ₁ := circumnavEntryAngle P₀ A₀ R_hat
    let θ₂ := circumnavExitAngle P₀ A_f R_hat
    let t_f := circumnavTime P₀ A₀ A_f μ R_hat θ₁ θ₂
    IsEZFeasiblePath P₀ A₀ A_f 1 μ R r t_f
      (circumnavPath P₀ A₀ μ R_hat θ₁ θ₂) (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂) := by
  intro R_hat θ₁ θ₂ t_f
  have hR_hat_pos : 0 < R_hat := by dsimp [R_hat]; rw [reachRadius_apply]; linarith
  have habs : |θ₂ - θ₁| = θ₁ - θ₂ := by
    rw [abs_of_nonpos (sub_nonpos.mpr hθ)]; ring
  have htf_nonneg : 0 ≤ t_f := by
    dsimp [t_f]
    rw [circumnavTime_apply, habs]
    exact div_nonneg (add_nonneg (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      (mul_nonneg hR_hat_pos.le (sub_nonneg.mpr hθ))) hμ.le
  obtain ⟨hadm, hend⟩ := circumnavPath_isPiecewiseAdmissible hμ hR_hat_pos hdist₀ hdist_f hθ
  refine isEZFeasiblePath_iff.mpr ⟨htf_nonneg, hadm, hend, fun s hs ↦ ?_⟩
  rw [mem_pursuitEZ_iff, mem_engagementZone_iff]
  rintro ⟨τ, hτ0, hhor, x_P, u_P, x_A, hP, hA, hneut⟩
  rw [mem_pursuitNeutralization_iff] at hneut
  have hxA_end : x_A τ = circumnavPath P₀ A₀ μ R_hat θ₁ θ₂ s +
      (μ * τ) • unitVec (circumnavHeading P₀ A₀ μ R_hat θ₁ θ₂ s) :=
    simpleMotion_constHeading_end hτ0 hA
  have hdist_P : dist (x_P τ) P₀ ≤ 1 * τ := simpleMotion_dist_le zero_le_one hτ0 hP
  have hdist_ray : R_hat ≤ dist P₀ (x_A τ) := by
    rw [hxA_end]; exact circumnavPath_ray_dist_ge hμ hR_hat_pos hdist₀
  have htri : dist P₀ (x_A τ) ≤ dist (x_A τ) (x_P τ) + dist (x_P τ) P₀ := by
    rw [dist_comm P₀ (x_A τ)]; exact dist_triangle (x_A τ) (x_P τ) P₀
  have hR_hat_eq : R_hat = R + r := reachRadius_apply R r
  have hτ_eq_R : τ = R := by linarith
  have hdist_eq : dist P₀ (x_A τ) = R_hat := by linarith
  let t₁ := Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) / μ
  have ht₁_lt_R : t₁ < R := by
    have hsq_lt : dist P₀ A₀ ^ 2 < (μ * R) ^ 2 + R_hat ^ 2 := by
      have h1 := sq_lt_sq₀ dist_nonneg (Real.sqrt_nonneg _) |>.mpr hdist₀_ub
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hsqrt_lt : Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) < Real.sqrt ((μ * R) ^ 2) :=
      Real.sqrt_lt_sqrt (by nlinarith) (by linarith)
    rw [Real.sqrt_sq (mul_pos hμ hR).le] at hsqrt_lt
    dsimp [t₁]
    exact (div_lt_iff₀ hμ).mpr (by nlinarith)
  have hsq_gt : R_hat ^ 2 < dist P₀ (x_A τ) ^ 2 := by
    rw [hxA_end, circumnavPath_apply, circumnavHeading_apply]
    dsimp only
    split_ifs with hs₁ hs₂
    · have hμt₁ : μ * t₁ = Real.sqrt (dist P₀ A₀ ^ 2 - R_hat ^ 2) := by
        dsimp [t₁]; field_simp [hμ.ne']
      have hdiff : (A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2) +
          (μ * τ) • unitVec (θ₁ - Real.pi / 2)) - P₀ =
          R_hat • unitVec θ₁ + (μ * (s + τ - t₁)) • unitVec (θ₁ - Real.pi / 2) := by
        have htan := circumnavEntry_tangent_eq hR_hat_pos hdist₀
        dsimp only at htan
        calc
          (A₀ + (μ * s) • unitVec (θ₁ - Real.pi / 2) +
              (μ * τ) • unitVec (θ₁ - Real.pi / 2)) - P₀
              = R_hat • unitVec θ₁ - ((P₀ + R_hat • unitVec θ₁) - A₀) +
                  (μ * (s + τ)) • unitVec (θ₁ - Real.pi / 2) := by
                  rw [add_assoc A₀, ← add_smul, ← mul_add]; abel
          _ = R_hat • unitVec θ₁ - (μ * t₁) • unitVec (θ₁ - Real.pi / 2) +
                  (μ * (s + τ)) • unitVec (θ₁ - Real.pi / 2) := by
                  rw [htan, hμt₁]
          _ = R_hat • unitVec θ₁ + (μ * (s + τ - t₁)) • unitVec (θ₁ - Real.pi / 2) := by
                  rw [mul_sub, sub_smul]; abel
      rw [dist_comm, dist_eq_norm, hdiff, norm_ortho_comb_sq]
      have hpos : 0 < μ * (s + τ - t₁) := mul_pos hμ (by linarith [hs.1])
      nlinarith [sq_pos_of_pos hpos]
    · have hdiff : (P₀ + R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁)) +
          (μ * τ) • unitVec (θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2)) - P₀ =
          R_hat • unitVec (θ₁ - (μ / R_hat) * (s - t₁)) +
            (μ * τ) • unitVec (θ₁ - (μ / R_hat) * (s - t₁) - Real.pi / 2) := by abel
      rw [dist_comm, dist_eq_norm, hdiff, norm_ortho_comb_sq]
      have hpos : 0 < μ * τ := mul_pos hμ (by linarith)
      nlinarith [sq_pos_of_pos hpos]
    · have hdiff : ((P₀ + R_hat • unitVec θ₂) +
          (μ * (s - (t₁ + R_hat * (θ₁ - θ₂) / μ))) • unitVec (θ₂ - Real.pi / 2) +
          (μ * τ) • unitVec (θ₂ - Real.pi / 2)) - P₀ =
          R_hat • unitVec θ₂ +
            (μ * (s - (t₁ + R_hat * (θ₁ - θ₂) / μ) + τ)) • unitVec (θ₂ - Real.pi / 2) := by
        rw [add_assoc (P₀ + R_hat • unitVec θ₂), ← add_smul, ← mul_add]; abel
      rw [dist_comm, dist_eq_norm, hdiff, norm_ortho_comb_sq]
      have hpos : 0 < μ * (s - (t₁ + R_hat * (θ₁ - θ₂) / μ) + τ) :=
        mul_pos hμ (by linarith [not_le.mp hs₂])
      nlinarith [sq_pos_of_pos hpos]
  rw [hdist_eq] at hsq_gt
  exact lt_irrefl _ hsq_gt

end CircumnavigationTrajectory

end Papers.arxiv_2311_06165
