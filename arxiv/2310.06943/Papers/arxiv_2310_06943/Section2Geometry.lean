module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ofek Eliyahu, "On non-parallel cylinder
   packings", arXiv:2310.06943, https://arxiv.org/abs/2310.06943. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06943.Defs
public import Mathlib.Data.Nat.Log

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Pairing
import Mathlib.Order.LiminfLimsup

/-!
# Section 2 Geometry, Construction, and Planar Density (`arXiv:2310.06943`)

This module formalizes the geometric estimates, non-parallel cylinder packing construction,
refutation and repair of the uniform subsequence lemma (Lemma 2.5), and uniform planar asymptotic
density analysis of the dual circle packing from Section 2 of Ofek Eliyahu, *On non-parallel
cylinder packings* (`arXiv:2310.06943`).

## Main declarations

* `Papers.arxiv_2310_06943.sec2Line`, `Papers.arxiv_2310_06943.sec2Line_dist_sq_formula`:
  skew line construction and exact Ismailescu–Laskawiec squared distance formula (1).
* `Papers.arxiv_2310_06943.prepare_for_first_result`: Theorem 2.1, lower-bounding the line
  distance by `1` for integer-norm base points with angular separation `(1 + ε) / max(d₁, d₂)`.
* `Papers.arxiv_2310_06943.sec2Packing`, `Papers.arxiv_2310_06943.sec2DualPacking`:
  Section 2 non-parallel cylinder packing of radius `1/2` and its dual planar circle packing.
* `Papers.arxiv_2310_06943.calculus_subsequences_lemma_max_refuted`,
  `Papers.arxiv_2310_06943.limsup_eq_sSup_of_uniform_subseq_cover`: counterexample to the
  literal "B has a maximum" claim in Lemma 2.5 and sharp repaired identity `limsup a = sSup B`.
* `Papers.arxiv_2310_06943.sec2DualPacking_ballRatio2_uniform`,
  `Papers.arxiv_2310_06943.sec2DualPacking_lowerDensity2`,
  `Papers.arxiv_2310_06943.sec2DualPacking_upperDensity2`: uniform log-periodic planar density
  estimate yielding `δ⁻(C̃) = π / (6(1 + ε))` and `δ⁺(C̃) = 3π / (16(1 + ε))`.
-/

public section

namespace Papers.arxiv_2310_06943

open MeasureTheory Metric Filter Real
open scoped Topology

/-! ### Section 2 Line Construction and Exact Distance Formula -/

/-- The Section 2 line `ℓ_A = {(x, y, 0) + t(y, -x, K‖A‖ + L) : t ∈ ℝ}` through `embedXY A`. -/
noncomputable def sec2Line (K L : ℝ) (hKL : 0 < K ∧ 0 < L) (A : R2) : Line3 where
  base := embedXY A
  dir := mkR3 (A 1) (-A 0) (K * ‖A‖ + L)
  dir_ne_zero := by
    intro h0
    have h2 : mkR3 (A 1) (-A 0) (K * ‖A‖ + L) 2 = (0 : R3) 2 := by rw [h0]
    simp only [mkR3_apply_two, PiLp.zero_apply] at h2
    have : 0 ≤ K * ‖A‖ := mul_nonneg hKL.1.le (norm_nonneg A)
    linarith [hKL.2]

@[simp]
lemma sec2Line_base (K L : ℝ) (hKL : 0 < K ∧ 0 < L) (A : R2) :
    (sec2Line K L hKL A).base = embedXY A := by rfl

@[simp]
lemma sec2Line_dir (K L : ℝ) (hKL : 0 < K ∧ 0 < L) (A : R2) :
    (sec2Line K L hKL A).dir = mkR3 (A 1) (-A 0) (K * ‖A‖ + L) := by rfl

/-- Every Section 2 line intersects the `(x, y)`-plane transversely at `A` and is perpendicular
to the ray `OA`. -/
lemma sec2Line_axisPerpOA (K L : ℝ) (hKL : 0 < K ∧ 0 < L) (A : R2) :
    AxisPerpOA (sec2Line K L hKL A) A := by
  rw [axisPerpOA_iff, axisIntersectsXYAt_iff]
  refine ⟨⟨(sec2Line K L hKL A).base_mem_carrier, ?_⟩, ?_⟩
  · simp only [sec2Line_dir, mkR3_apply_two]
    have : 0 ≤ K * ‖A‖ := mul_nonneg hKL.1.le (norm_nonneg A)
    linarith [hKL.2]
  · rw [inner_R3]
    simp only [sec2Line_dir, embedXY_apply_zero, embedXY_apply_one, embedXY_apply_two,
      mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    ring

/-- Distinct base points in `ℝ²` produce non-parallel Section 2 lines. -/
lemma sec2Line_not_parallel {K L : ℝ} (hKL : 0 < K ∧ 0 < L) {A₁ A₂ : R2} (hne : A₁ ≠ A₂) :
    ¬ (sec2Line K L hKL A₁).IsParallel (sec2Line K L hKL A₂) := by
  rw [Line3.isParallel_iff]
  rintro ⟨c, _, hdir⟩
  have h0 : A₂ 1 = c * A₁ 1 := by
    have := congrArg (fun p : R3 => p 0) hdir
    simpa [sec2Line_dir] using this
  have h1 : A₂ 0 = c * A₁ 0 := by
    have := congrArg (fun p : R3 => p 1) hdir
    simp only [sec2Line_dir, mkR3_apply_one, PiLp.smul_apply, smul_eq_mul] at this
    linarith
  have h2 : K * ‖A₂‖ + L = c * (K * ‖A₁‖ + L) := by
    have := congrArg (fun p : R3 => p 2) hdir
    simpa [sec2Line_dir] using this
  have hpos1 : 0 < K * ‖A₁‖ + L := by nlinarith [hKL.1, hKL.2, norm_nonneg A₁]
  have hpos2 : 0 < K * ‖A₂‖ + L := by nlinarith [hKL.1, hKL.2, norm_nonneg A₂]
  have hc_pos : 0 < c := by nlinarith
  have hnorm_sq : ‖A₂‖ ^ 2 = (c * ‖A₁‖) ^ 2 := by
    rw [mul_pow, norm_sq_R2, norm_sq_R2, h0, h1]; ring
  have hnorm : ‖A₂‖ = c * ‖A₁‖ := by
    nlinarith [norm_nonneg A₁, norm_nonneg A₂, mul_nonneg hc_pos.le (norm_nonneg A₁)]
  have hc_one : c = 1 := by
    rw [hnorm] at h2
    have hL : (c - 1) * L = 0 := by linarith
    rcases mul_eq_zero.mp hL with h | h <;> linarith [hKL.2]
  apply hne
  ext i
  fin_cases i
  · simp [h1, hc_one]
  · simp [h0, hc_one]

private lemma inner_R2_eq_cos_angle_mul (A₁ A₂ : R2) :
    inner ℝ A₁ A₂ = Real.cos (InnerProductGeometry.angle A₁ A₂) * ‖A₁‖ * ‖A₂‖ := by
  by_cases h1 : A₁ = 0
  · subst h1; simp
  · by_cases h2 : A₂ = 0
    · subst h2; simp
    · rw [InnerProductGeometry.cos_angle]
      have hne : ‖A₁‖ * ‖A₂‖ ≠ 0 := mul_ne_zero (norm_ne_zero_iff.mpr h1) (norm_ne_zero_iff.mpr h2)
      field_simp [hne]

private lemma sec2Line_cross_norm_sq {K L : ℝ} (hKL : 0 < K ∧ 0 < L) (hKL2 : L ^ 2 = K ^ 2 + 1)
    (A₁ A₂ : R2) :
    let d₁ := ‖A₁‖
    let d₂ := ‖A₂‖
    let c := Real.cos (InnerProductGeometry.angle A₁ A₂)
    ‖cross3 (sec2Line K L hKL A₁).dir (sec2Line K L hKL A₂).dir‖ ^ 2 =
      -(1 - c) ^ 2 * d₁ ^ 2 * d₂ ^ 2 +
        2 * (1 - c) * d₁ * d₂ * (L ^ 2 * (1 + d₁ * d₂) + K * L * (d₁ + d₂)) +
        L ^ 2 * (d₂ - d₁) ^ 2 := by
  dsimp only
  set d₁ := ‖A₁‖
  set d₂ := ‖A₂‖
  set c := Real.cos (InnerProductGeometry.angle A₁ A₂)
  rw [norm_sq_cross3, norm_sq_R3, norm_sq_R3, inner_R3]
  simp only [sec2Line_dir, mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
  have hd1 : A₁ 0 ^ 2 + A₁ 1 ^ 2 = d₁ ^ 2 := (norm_sq_R2 A₁).symm
  have hd2 : A₂ 0 ^ 2 + A₂ 1 ^ 2 = d₂ ^ 2 := (norm_sq_R2 A₂).symm
  have hdot : A₁ 0 * A₂ 0 + A₁ 1 * A₂ 1 = c * d₁ * d₂ := by
    rw [← inner_R2, inner_R2_eq_cos_angle_mul]
  have hv1 : A₁ 1 ^ 2 + (-A₁ 0) ^ 2 + (K * d₁ + L) ^ 2 = d₁ ^ 2 + (K * d₁ + L) ^ 2 := by linarith
  have hv2 : A₂ 1 ^ 2 + (-A₂ 0) ^ 2 + (K * d₂ + L) ^ 2 = d₂ ^ 2 + (K * d₂ + L) ^ 2 := by linarith
  have hv12 : A₁ 1 * A₂ 1 + -A₁ 0 * -A₂ 0 + (K * d₁ + L) * (K * d₂ + L) =
      c * d₁ * d₂ + (K * d₁ + L) * (K * d₂ + L) := by linarith
  rw [hv1, hv2, hv12]
  have hexp :
      (d₁ ^ 2 + (K * d₁ + L) ^ 2) * (d₂ ^ 2 + (K * d₂ + L) ^ 2) -
        (c * d₁ * d₂ + (K * d₁ + L) * (K * d₂ + L)) ^ 2 =
      -(1 - c) ^ 2 * d₁ ^ 2 * d₂ ^ 2 +
        2 * (1 - c) * d₁ * d₂ * ((K ^ 2 + 1) * d₁ * d₂ + L ^ 2 + K * L * (d₁ + d₂)) +
        L ^ 2 * (d₂ - d₁) ^ 2 := by ring
  rw [hexp, ← hKL2]
  ring

private lemma sec2Line_denom_pos {K L : ℝ} (hKL : 0 < K ∧ 0 < L) (hKL2 : L ^ 2 = K ^ 2 + 1)
    {A₁ A₂ : R2} (hne : A₁ ≠ A₂) :
    let d₁ := ‖A₁‖
    let d₂ := ‖A₂‖
    let c := Real.cos (InnerProductGeometry.angle A₁ A₂)
    0 < -(1 - c) ^ 2 * d₁ ^ 2 * d₂ ^ 2 +
      2 * (1 - c) * d₁ * d₂ * (L ^ 2 * (1 + d₁ * d₂) + K * L * (d₁ + d₂)) +
      L ^ 2 * (d₂ - d₁) ^ 2 := by
  dsimp only
  rw [← sec2Line_cross_norm_sq hKL hKL2 A₁ A₂]
  have hcr : cross3 (sec2Line K L hKL A₁).dir (sec2Line K L hKL A₂).dir ≠ 0 :=
    fun h0 => sec2Line_not_parallel hKL hne ((Line3.isParallel_iff_cross3_eq_zero _ _).mpr h0)
  exact sq_pos_of_pos (norm_pos_iff.mpr hcr)

/-- Exact Ismailescu–Laskawiec squared distance formula (1) from `paper.tex:184-188` for two
Section 2 lines with `L² = K² + 1`. -/
theorem sec2Line_dist_sq_formula {K L : ℝ} (hKL : 0 < K ∧ 0 < L) (hKL2 : L ^ 2 = K ^ 2 + 1)
    {A₁ A₂ : R2} (hne : A₁ ≠ A₂) :
    let d₁ := ‖A₁‖
    let d₂ := ‖A₂‖
    let c := Real.cos (InnerProductGeometry.angle A₁ A₂)
    let γ := K * d₁ + K * d₂ + 2 * L
    lineDist (sec2Line K L hKL A₁) (sec2Line K L hKL A₂) ^ 2 =
      ((1 - c) ^ 2 * d₁ ^ 2 * d₂ ^ 2 * γ ^ 2 +
        2 * L * (1 - c) * d₁ * d₂ * γ * (d₂ - d₁) ^ 2 + L ^ 2 * (d₂ - d₁) ^ 4) /
      (-(1 - c) ^ 2 * d₁ ^ 2 * d₂ ^ 2 +
        2 * (1 - c) * d₁ * d₂ * (L ^ 2 * (1 + d₁ * d₂) + K * L * (d₁ + d₂)) +
        L ^ 2 * (d₂ - d₁) ^ 2) := by
  dsimp only
  set d₁ := ‖A₁‖
  set d₂ := ‖A₂‖
  set c := Real.cos (InnerProductGeometry.angle A₁ A₂)
  set γ := K * d₁ + K * d₂ + 2 * L
  rw [lineDist_sq_eq_of_not_parallel (sec2Line_not_parallel hKL hne),
    sec2Line_cross_norm_sq hKL hKL2 A₁ A₂]
  have hd1 : A₁ 0 ^ 2 + A₁ 1 ^ 2 = d₁ ^ 2 := (norm_sq_R2 A₁).symm
  have hd2 : A₂ 0 ^ 2 + A₂ 1 ^ 2 = d₂ ^ 2 := (norm_sq_R2 A₂).symm
  have hdot : A₁ 0 * A₂ 0 + A₁ 1 * A₂ 1 = c * d₁ * d₂ := by
    rw [← inner_R2, inner_R2_eq_cos_angle_mul]
  have hnum :
      inner ℝ ((sec2Line K L hKL A₂).base - (sec2Line K L hKL A₁).base)
        (cross3 (sec2Line K L hKL A₁).dir (sec2Line K L hKL A₂).dir) =
      (1 - c) * d₁ * d₂ * γ + L * (d₂ - d₁) ^ 2 := by
    rw [inner_R3]
    simp only [sec2Line_base, sec2Line_dir, cross3_apply_zero, cross3_apply_one, cross3_apply_two,
      PiLp.sub_apply, embedXY_apply_zero, embedXY_apply_one, embedXY_apply_two,
      mkR3_apply_zero, mkR3_apply_one, mkR3_apply_two]
    have hrew :
        (A₂ 0 - A₁ 0) * (-A₁ 0 * (K * d₂ + L) - (K * d₁ + L) * -A₂ 0) +
          (A₂ 1 - A₁ 1) * ((K * d₁ + L) * A₂ 1 - A₁ 1 * (K * d₂ + L)) +
          (0 - 0) * (A₁ 1 * -A₂ 0 - -A₁ 0 * A₂ 1) =
        (K * d₁ + L) * (A₂ 0 ^ 2 + A₂ 1 ^ 2) + (K * d₂ + L) * (A₁ 0 ^ 2 + A₁ 1 ^ 2) -
          (K * d₁ + K * d₂ + 2 * L) * (A₁ 0 * A₂ 0 + A₁ 1 * A₂ 1) := by ring
    rw [hrew, hd1, hd2, hdot]
    simp only [γ]; ring
  rw [hnum]
  congr 1; ring

/-! ### Elementary Cosine Taylor Bound and Theorem 2.1 -/

private lemma cos_le_taylor4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h2_mono : MonotoneOn (fun t : ℝ => -1 + t ^ 2 / 2 + Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have hd : HasDerivAt (fun u : ℝ => -1 + u ^ 2 / 2 + Real.cos u) (t - Real.sin t) t := by
      have h := ((hasDerivAt_const t (-1 : ℝ)).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        (Real.hasDerivAt_cos t)
      convert h using 1; ring
    rw [hd.deriv]
    exact sub_nonneg.mpr (Real.sin_le (le_of_lt (by simpa using ht)))
  have h2 : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ -1 + t ^ 2 / 2 + Real.cos t := fun t ht => by
    simpa using h2_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have h1_mono : MonotoneOn (fun t : ℝ => -t + t ^ 3 / 6 + Real.sin t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have hd : HasDerivAt (fun u : ℝ => -u + u ^ 3 / 6 + Real.sin u)
        (-1 + t ^ 2 / 2 + Real.cos t) t := by
      have h := ((hasDerivAt_id' t).fun_neg.fun_add ((hasDerivAt_pow 3 t).div_const 6)).fun_add
        (Real.hasDerivAt_sin t)
      convert h using 1; ring
    rw [hd.deriv]
    exact h2 t (le_of_lt (by simpa using ht))
  have h1 : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ -t + t ^ 3 / 6 + Real.sin t := fun t ht => by
    simpa using h1_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) ht ht
  have h0_mono : MonotoneOn (fun t : ℝ => 1 - t ^ 2 / 2 + t ^ 4 / 24 - Real.cos t) (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop) (by fun_prop)
    intro t ht
    have hd : HasDerivAt (fun u : ℝ => 1 - u ^ 2 / 2 + u ^ 4 / 24 - Real.cos u)
        (-t + t ^ 3 / 6 + Real.sin t) t := by
      have h := (((hasDerivAt_const t (1 : ℝ)).fun_sub
        ((hasDerivAt_pow 2 t).div_const 2)).fun_add
        ((hasDerivAt_pow 4 t).div_const 24)).fun_sub (Real.hasDerivAt_cos t)
      convert h using 1; ring
    rw [hd.deriv]
    exact h1 t (le_of_lt (by simpa using ht))
  have hres := h0_mono (by simp : (0 : ℝ) ∈ Set.Ici 0) hx hx
  simp only [zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 4 ≠ 0), zero_div, sub_zero,
    add_zero, Real.cos_zero, sub_self] at hres
  linarith

private lemma sec2_one_sub_cos_lb {ε d θ : ℝ} (hε : 0 < ε) (hd : (1 + ε) ^ 2 / ε ≤ d)
    (hθ_ge : (1 + ε) / d ≤ θ) (hθ_le : θ ≤ Real.pi) :
    (1 + 2 * ε + ε ^ 2 / 2) / (2 * d ^ 2) ≤ 1 - Real.cos θ := by
  have hd_pos : 0 < d := lt_of_lt_of_le (by positivity) hd
  set x := (1 + ε) / d
  have hx_pos : 0 < x := div_pos (by linarith) hd_pos
  have hx_le : x ≤ ε / (1 + ε) := by
    rw [div_le_div_iff₀ hd_pos (by linarith)]
    have hmul : (1 + ε) ^ 2 ≤ d * ε := (div_le_iff₀ hε).mp hd
    nlinarith only [hmul]
  have hx_lt_one : x < 1 := lt_of_le_of_lt hx_le (by rw [div_lt_one (by linarith)]; linarith)
  have hcos_le : Real.cos θ ≤ Real.cos x :=
    Real.strictAntiOn_cos.antitoneOn
      ⟨hx_pos.le, le_trans hx_lt_one.le (by linarith [Real.pi_gt_three])⟩
      ⟨le_trans hx_pos.le hθ_ge, hθ_le⟩ hθ_ge
  have hc1 := cos_le_taylor4 hx_pos.le
  have hxsq : x ^ 2 ≤ ε ^ 2 / (1 + ε) ^ 2 := by
    calc x ^ 2 = x * x := sq x
      _ ≤ (ε / (1 + ε)) * (ε / (1 + ε)) := mul_self_le_mul_self hx_pos.le hx_le
      _ = ε ^ 2 / (1 + ε) ^ 2 := by field_simp [show 1 + ε ≠ 0 by linarith]
  have h12 : (1 + ε) ^ 2 * (x ^ 2 / 12) ≤ ε ^ 2 / 12 := by
    calc (1 + ε) ^ 2 * (x ^ 2 / 12)
        ≤ (1 + ε) ^ 2 * (ε ^ 2 / (1 + ε) ^ 2 / 12) := by gcongr
      _ = ε ^ 2 / 12 := by field_simp [show (1 + ε) ≠ 0 by linarith]
  have hstep : 1 + 2 * ε + ε ^ 2 / 2 ≤ (1 + ε) ^ 2 * (1 - x ^ 2 / 12) := by
    nlinarith only [h12, sq_nonneg ε]
  have hrew : x ^ 2 / 2 - x ^ 4 / 24 = (1 + ε) ^ 2 * (1 - x ^ 2 / 12) / (2 * d ^ 2) := by
    simp only [x]; field_simp [hd_pos.ne']; ring
  have hdiv : (1 + 2 * ε + ε ^ 2 / 2) / (2 * d ^ 2) ≤
      (1 + ε) ^ 2 * (1 - x ^ 2 / 12) / (2 * d ^ 2) := by gcongr
  linarith

private lemma prepare_case_lt {ε K L r₀ : ℝ} (hε : 0 < ε) (hKL : 0 < K ∧ 0 < L)
    (hKL2 : L ^ 2 = K ^ 2 + 1)
    (hK_ratio : (1 + 2 * ε) * L ^ 2 ≤ (1 + 2 * ε + ε ^ 2 / 2) * K ^ 2)
    (hK_99 : (99 / 100 : ℝ) * L ^ 2 ≤ K ^ 2)
    (hr1 : 1 ≤ r₀) (hr2 : (1 + ε) ^ 2 / ε ≤ r₀) (hr4 : 4 / ε ≤ r₀) (hr5 : 80 / ε ^ 2 ≤ r₀)
    {A₁ A₂ : R2} {n₁ n₂ : ℕ} (hn1 : ‖A₁‖ = n₁) (hn2 : ‖A₂‖ = n₂)
    (hd1_ge : r₀ ≤ ‖A₁‖) (hlt : ‖A₁‖ < ‖A₂‖)
    (hang : (1 + ε) / max ‖A₁‖ ‖A₂‖ ≤ InnerProductGeometry.angle A₁ A₂) :
    1 ≤ lineDist (sec2Line K L hKL A₁) (sec2Line K L hKL A₂) := by
  have hne : A₁ ≠ A₂ := fun h => by rw [h] at hlt; exact lt_irrefl _ hlt
  set d₁ := ‖A₁‖
  set d₂ := ‖A₂‖
  set c := Real.cos (InnerProductGeometry.angle A₁ A₂)
  set γ := K * d₁ + K * d₂ + 2 * L
  have hd1_pos : 0 < d₁ := by linarith
  have hd2_pos : 0 < d₂ := by linarith
  rw [max_eq_right hlt.le] at hang
  have htaylor : (1 + 2 * ε + ε ^ 2 / 2) / (2 * d₂ ^ 2) ≤ 1 - c :=
    sec2_one_sub_cos_lb hε (by linarith) hang (InnerProductGeometry.angle_le_pi A₁ A₂)
  have h1mc_pos : 0 < 1 - c := lt_of_lt_of_le (by positivity) htaylor
  have hdiff_ge_one : 1 ≤ d₂ - d₁ := by
    have hltN : n₁ < n₂ := by exact_mod_cast (by linarith : (n₁ : ℝ) < n₂)
    have hleN : (n₁ : ℝ) + 1 ≤ n₂ := by exact_mod_cast hltN
    linarith
  have hdiff_sq_sub : 0 ≤ (d₂ - d₁) ^ 2 - 1 := by nlinarith only [hdiff_ge_one]
  set h := (d₂ - d₁) / d₁
  have hh_pos : 0 < h := div_pos (by linarith) hd1_pos
  have hd2_eq : d₂ = (1 + h) * d₁ := by simp only [h]; field_simp [hd1_pos.ne']; ring
  have hdiff_eq : d₂ - d₁ = h * d₁ := by linarith
  set Δt := (1 - c) * d₁ * d₂ * (1 + γ ^ 2) +
    2 * L ^ 2 * (2 * d₁ ^ 2 - 5 * d₁ * d₂ + 2 * d₂ ^ 2 - 1)
  set Δtt := (L ^ 2 * (d₂ - d₁) ^ 2 / ((1 - c) * d₁ * d₂) + 2 * K * L * (d₁ + d₂)) *
    ((d₂ - d₁) ^ 2 - 1)
  have hΔtt_nonneg : 0 ≤ Δtt := by
    have h1 : 0 ≤ L ^ 2 * (d₂ - d₁) ^ 2 / ((1 - c) * d₁ * d₂) := by positivity
    have h2 : 0 ≤ 2 * K * L * (d₁ + d₂) := by
      have hKLp := hKL.1; have hLp := hKL.2; positivity
    exact mul_nonneg (add_nonneg h1 h2) hdiff_sq_sub
  have hΔt_lb : L ^ 2 * d₁ ^ 2 * (3 * ε + 4 * h ^ 2 - 2 * h) ≤ Δt := by
    have hγ_ge : K * (2 + h) * d₁ ≤ γ := by
      simp only [γ]; rw [hd2_eq]; nlinarith only [hKL.2]
    have hγ_sq : K ^ 2 * (2 + h) ^ 2 * d₁ ^ 2 ≤ 1 + γ ^ 2 := by
      have hsq : (K * (2 + h) * d₁) ^ 2 ≤ γ ^ 2 :=
        by simpa [sq] using mul_self_le_mul_self (by have := hKL.1; positivity) hγ_ge
      nlinarith only [hsq]
    have hterm1 : (1 + 2 * ε) * L ^ 2 * (2 + h) ^ 2 / (2 * (1 + h)) * d₁ ^ 2 ≤
        (1 - c) * d₁ * d₂ * (1 + γ ^ 2) := by
      have hA : (1 + 2 * ε + ε ^ 2 / 2) / (2 * d₂ ^ 2) * d₁ * d₂ *
          (K ^ 2 * (2 + h) ^ 2 * d₁ ^ 2) ≤ (1 - c) * d₁ * d₂ * (1 + γ ^ 2) := by
        calc (1 + 2 * ε + ε ^ 2 / 2) / (2 * d₂ ^ 2) * d₁ * d₂ * (K ^ 2 * (2 + h) ^ 2 * d₁ ^ 2)
            ≤ (1 - c) * d₁ * d₂ * (K ^ 2 * (2 + h) ^ 2 * d₁ ^ 2) := by gcongr
          _ ≤ (1 - c) * d₁ * d₂ * (1 + γ ^ 2) := by gcongr
      have hB : (1 + 2 * ε + ε ^ 2 / 2) / (2 * d₂ ^ 2) * d₁ * d₂ *
          (K ^ 2 * (2 + h) ^ 2 * d₁ ^ 2) =
          ((1 + 2 * ε + ε ^ 2 / 2) * K ^ 2) * ((2 + h) ^ 2 / (2 * (1 + h)) * d₁ ^ 2) := by
        rw [hd2_eq]; field_simp [hd1_pos.ne', show 1 + h ≠ 0 by linarith]
      have hC := mul_le_mul_of_nonneg_right hK_ratio
        (show 0 ≤ (2 + h) ^ 2 / (2 * (1 + h)) * d₁ ^ 2 by positivity)
      linarith [show (1 + 2 * ε) * L ^ 2 * (2 + h) ^ 2 / (2 * (1 + h)) * d₁ ^ 2 =
          (1 + 2 * ε) * L ^ 2 * ((2 + h) ^ 2 / (2 * (1 + h)) * d₁ ^ 2) by ring]
    have hterm1' : 2 * (1 + 2 * ε) * L ^ 2 * d₁ ^ 2 ≤ (1 - c) * d₁ * d₂ * (1 + γ ^ 2) := by
      have hident : (2 + h) ^ 2 / (2 * (1 + h)) = 2 + h ^ 2 / (2 * (1 + h)) := by
        field_simp [show 1 + h ≠ 0 by linarith]; ring
      have hrem : 0 ≤ (1 + 2 * ε) * L ^ 2 * (h ^ 2 / (2 * (1 + h))) * d₁ ^ 2 := by positivity
      have heq : (1 + 2 * ε) * L ^ 2 * (2 + h) ^ 2 / (2 * (1 + h)) * d₁ ^ 2 =
          2 * (1 + 2 * ε) * L ^ 2 * d₁ ^ 2 +
            (1 + 2 * ε) * L ^ 2 * (h ^ 2 / (2 * (1 + h))) * d₁ ^ 2 := by
        calc (1 + 2 * ε) * L ^ 2 * (2 + h) ^ 2 / (2 * (1 + h)) * d₁ ^ 2
            = (1 + 2 * ε) * L ^ 2 * ((2 + h) ^ 2 / (2 * (1 + h))) * d₁ ^ 2 := by ring
          _ = (1 + 2 * ε) * L ^ 2 * (2 + h ^ 2 / (2 * (1 + h))) * d₁ ^ 2 := by rw [hident]
          _ = _ := by ring
      linarith
    have hpoly : 2 * d₁ ^ 2 - 5 * d₁ * d₂ + 2 * d₂ ^ 2 - 1 =
        d₁ ^ 2 * (2 * h ^ 2 - h - 1) - 1 := by rw [hd2_eq]; ring
    have h2le : 2 ≤ ε * d₁ ^ 2 := by
      have h4d : 4 ≤ d₁ * ε := (div_le_iff₀ hε).mp (le_trans hr4 hd1_ge)
      have hd1_ge1 : 1 ≤ d₁ := le_trans hr1 hd1_ge
      nlinarith only [h4d, hd1_ge1, hε]
    simp only [Δt]; rw [hpoly]
    nlinarith only [hterm1', h2le, sq_nonneg L]
  have hsum_nonneg : 0 ≤ Δt + Δtt := by
    by_cases hh1 : h ≤ ε / 2
    · have h0 : 0 ≤ 3 * ε + 4 * h ^ 2 - 2 * h := by nlinarith only [hh1, hε, sq_nonneg h]
      exact add_nonneg (le_trans (mul_nonneg (by positivity) h0) hΔt_lb) hΔtt_nonneg
    · push Not at hh1
      by_cases h100 : (1 - c) * d₁ * d₂ ≤ 100
      · have hδd1 : 2 ≤ (ε / 2) * d₁ := by
          have h4d : 4 ≤ d₁ * ε := (div_le_iff₀ hε).mp (le_trans hr4 hd1_ge)
          linarith
        have hδ2d1 : 20 ≤ (ε / 2) ^ 2 * d₁ := by
          have h80 : 80 ≤ d₁ * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp (le_trans hr5 hd1_ge)
          nlinarith only [h80]
        have hdiff_ge : (ε / 2) * d₁ ≤ d₂ - d₁ := by rw [hdiff_eq]; nlinarith only [hh1, hd1_pos]
        have hdiff_sq_ge : (ε / 2) ^ 2 * d₁ ^ 2 ≤ (d₂ - d₁) ^ 2 := by
          have := mul_self_le_mul_self (by positivity) hdiff_ge
          nlinarith only [this]
        have hsub_ge : (1 / 2 : ℝ) * ((ε / 2) ^ 2 * d₁ ^ 2) ≤ (d₂ - d₁) ^ 2 - 1 := by
          nlinarith only [hdiff_sq_ge, hδd1]
        have hΔtt_ge : 2 * L ^ 2 * d₁ ^ 2 ≤ Δtt := by
          have h1 : L ^ 2 * (d₂ - d₁) ^ 2 / 100 ≤ L ^ 2 * (d₂ - d₁) ^ 2 / ((1 - c) * d₁ * d₂) := by
            gcongr
          have h2 : 0 ≤ 2 * K * L * (d₁ + d₂) := by
            have hKp := hKL.1; have hLp := hKL.2; positivity
          have h3 : L ^ 2 * ((ε / 2) ^ 2 * d₁ ^ 2) / 100 *
              ((1 / 2 : ℝ) * ((ε / 2) ^ 2 * d₁ ^ 2)) ≤ Δtt := by
            calc L ^ 2 * ((ε / 2) ^ 2 * d₁ ^ 2) / 100 * ((1 / 2 : ℝ) * ((ε / 2) ^ 2 * d₁ ^ 2))
                ≤ L ^ 2 * (d₂ - d₁) ^ 2 / 100 * ((d₂ - d₁) ^ 2 - 1) := by gcongr
              _ ≤ (L ^ 2 * (d₂ - d₁) ^ 2 / ((1 - c) * d₁ * d₂) + 2 * K * L * (d₁ + d₂)) *
                    ((d₂ - d₁) ^ 2 - 1) := mul_le_mul_of_nonneg_right (by linarith) hdiff_sq_sub
          have hrew : L ^ 2 * ((ε / 2) ^ 2 * d₁ ^ 2) / 100 *
              ((1 / 2 : ℝ) * ((ε / 2) ^ 2 * d₁ ^ 2)) =
              L ^ 2 * d₁ ^ 2 * (((ε / 2) ^ 2 * d₁) ^ 2 / 200) := by ring
          have h400 : 400 ≤ ((ε / 2) ^ 2 * d₁) ^ 2 := by nlinarith only [hδ2d1]
          have hL2d1 : 0 ≤ L ^ 2 * d₁ ^ 2 := by positivity
          nlinarith only [h3, hrew, h400, hL2d1]
        have hquad : -1 / 4 ≤ 4 * h ^ 2 - 2 * h := by nlinarith only [sq_nonneg (2 * h - 1 / 2)]
        have hL2d1 : 0 ≤ L ^ 2 * d₁ ^ 2 := by positivity
        nlinarith only [hΔt_lb, hΔtt_ge, hquad, hL2d1, hε]
      · push Not at h100
        by_cases hh2 : h ≤ 1
        · have hγ_ge : K * d₁ ≤ γ := by simp only [γ]; nlinarith only [hKL.1, hKL.2, hd2_pos]
          have hγ_sq : (99 / 100 : ℝ) * L ^ 2 * d₁ ^ 2 ≤ 1 + γ ^ 2 := by
            have hsq := mul_self_le_mul_self (by have := hKL.1; positivity) hγ_ge
            have hK := mul_le_mul_of_nonneg_right hK_99 (sq_nonneg d₁)
            nlinarith only [hsq, hK]
          have ht1 : 99 * L ^ 2 * d₁ ^ 2 ≤ (1 - c) * d₁ * d₂ * (1 + γ ^ 2) := by
            calc 99 * L ^ 2 * d₁ ^ 2
                = 100 * ((99 / 100 : ℝ) * L ^ 2 * d₁ ^ 2) := by ring
              _ ≤ ((1 - c) * d₁ * d₂) * (1 + γ ^ 2) :=
                  mul_le_mul h100.le hγ_sq (by positivity) (by positivity)
          have hpoly : 2 * d₁ ^ 2 - 5 * d₁ * d₂ + 2 * d₂ ^ 2 - 1 =
              d₁ ^ 2 * (2 * h ^ 2 - h - 1) - 1 := by rw [hd2_eq]; ring
          have hd1_sq : 1 ≤ d₁ ^ 2 := by nlinarith only [hr1, hd1_ge]
          have hpoly_lb : -3 * d₁ ^ 2 ≤ 2 * d₁ ^ 2 - 5 * d₁ * d₂ + 2 * d₂ ^ 2 - 1 := by
            rw [hpoly]
            nlinarith only [hh_pos, hh2, hd1_sq, sq_nonneg h]
          have hΔt_pos : 0 ≤ Δt := by
            simp only [Δt]
            nlinarith only [ht1, hpoly_lb, sq_nonneg L, sq_nonneg d₁]
          linarith
        · push Not at hh2
          have h0 : 0 ≤ 3 * ε + 4 * h ^ 2 - 2 * h := by nlinarith only [hh2, hε]
          exact add_nonneg (le_trans (mul_nonneg (by positivity) h0) hΔt_lb) hΔtt_nonneg
  have hden_pos := sec2Line_denom_pos hKL hKL2 hne
  have hsq : 1 ≤ lineDist (sec2Line K L hKL A₁) (sec2Line K L hKL A₂) ^ 2 := by
    rw [sec2Line_dist_sq_formula hKL hKL2 hne, one_le_div hden_pos]
    have hident :
        ((1 - c) ^ 2 * d₁ ^ 2 * d₂ ^ 2 * γ ^ 2 +
          2 * L * (1 - c) * d₁ * d₂ * γ * (d₂ - d₁) ^ 2 + L ^ 2 * (d₂ - d₁) ^ 4) -
        (-(1 - c) ^ 2 * d₁ ^ 2 * d₂ ^ 2 +
          2 * (1 - c) * d₁ * d₂ * (L ^ 2 * (1 + d₁ * d₂) + K * L * (d₁ + d₂)) +
          L ^ 2 * (d₂ - d₁) ^ 2) =
        (1 - c) * d₁ * d₂ * (Δt + Δtt) := by
      simp only [Δt, Δtt, γ]
      field_simp [show (1 - c) * d₁ * d₂ ≠ 0 by positivity]
      ring
    have hprod : 0 ≤ (1 - c) * d₁ * d₂ * (Δt + Δtt) := mul_nonneg (by positivity) hsum_nonneg
    linarith
  nlinarith only [hsq, lineDist_nonneg (sec2Line K L hKL A₁) (sec2Line K L hKL A₂)]

/-- Theorem 2.1 (`\label{prepare for first result}`, `paper.tex:151-177`): for every `ε > 0`,
there exist `K, L, r₀ > 0` with `L² = K² + 1` such that any two points `A₁, A₂ ∈ ℝ²` of integer
Euclidean norms `≥ r₀` separated by angle at least `(1 + ε) / max(‖A₁‖, ‖A₂‖)` yield lines
`sec2Line K L hKL A₁`, `sec2Line K L hKL A₂` at distance at least `1`. -/
theorem prepare_for_first_result {ε : ℝ} (hε : 0 < ε) :
    ∃ (K L r₀ : ℝ) (hKL : 0 < K ∧ 0 < L), L ^ 2 = K ^ 2 + 1 ∧ 0 < r₀ ∧
      ∀ (A₁ A₂ : R2) (n₁ n₂ : ℕ),
        ‖A₁‖ = n₁ → ‖A₂‖ = n₂ → r₀ ≤ ‖A₁‖ → r₀ ≤ ‖A₂‖ →
        (1 + ε) / max ‖A₁‖ ‖A₂‖ ≤ InnerProductGeometry.angle A₁ A₂ →
        1 ≤ lineDist (sec2Line K L hKL A₁) (sec2Line K L hKL A₂) := by
  set K : ℝ := max 10 (Real.sqrt (2 * (1 + 2 * ε) / ε ^ 2))
  set L : ℝ := Real.sqrt (K ^ 2 + 1)
  have hK_ge10 : 10 ≤ K := le_max_left _ _
  have hK_pos : 0 < K := by linarith
  have hL_pos : 0 < L := Real.sqrt_pos.mpr (by positivity)
  have hKL2 : L ^ 2 = K ^ 2 + 1 := Real.sq_sqrt (by positivity)
  have hK_sq : 2 * (1 + 2 * ε) / ε ^ 2 ≤ K ^ 2 := by
    have h1 : Real.sqrt (2 * (1 + 2 * ε) / ε ^ 2) ≤ K := le_max_right _ _
    have h2 : 0 ≤ 2 * (1 + 2 * ε) / ε ^ 2 := by positivity
    calc 2 * (1 + 2 * ε) / ε ^ 2
        = (Real.sqrt (2 * (1 + 2 * ε) / ε ^ 2)) ^ 2 := (Real.sq_sqrt h2).symm
      _ ≤ K ^ 2 := by nlinarith only [h1, Real.sqrt_nonneg (2 * (1 + 2 * ε) / ε ^ 2)]
  have hK_ratio : (1 + 2 * ε) * L ^ 2 ≤ (1 + 2 * ε + ε ^ 2 / 2) * K ^ 2 := by
    rw [hKL2]
    have : 2 * (1 + 2 * ε) ≤ K ^ 2 * ε ^ 2 := (div_le_iff₀ (sq_pos_of_pos hε)).mp hK_sq
    linarith
  have hK_99 : (99 / 100 : ℝ) * L ^ 2 ≤ K ^ 2 := by rw [hKL2]; nlinarith only [hK_ge10]
  set r₀ : ℝ := max (max 1 ((1 + ε) ^ 2 / ε)) (max (4 / ε) (80 / ε ^ 2))
  have hr1 : 1 ≤ r₀ := le_trans (le_max_left _ _) (le_max_left _ _)
  have hr2 : (1 + ε) ^ 2 / ε ≤ r₀ := le_trans (le_max_right _ _) (le_max_left _ _)
  have hr4 : 4 / ε ≤ r₀ := le_trans (le_max_left _ _) (le_max_right _ _)
  have hr5 : 80 / ε ^ 2 ≤ r₀ := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨K, L, r₀, ⟨hK_pos, hL_pos⟩, hKL2, by linarith, ?_⟩
  intro A₁ A₂ n₁ n₂ hn1 hn2 hd1_ge hd2_ge hang
  rcases lt_trichotomy ‖A₁‖ ‖A₂‖ with hlt | heq | hgt
  · exact prepare_case_lt hε ⟨hK_pos, hL_pos⟩ hKL2 hK_ratio hK_99 hr1 hr2 hr4 hr5
      hn1 hn2 hd1_ge hlt hang
  · -- Case 1: `‖A₁‖ = ‖A₂‖`
    set d := ‖A₁‖
    have hd_pos : 0 < d := by linarith
    rw [show max ‖A₁‖ ‖A₂‖ = d by rw [← heq, max_self]] at hang
    have hne : A₁ ≠ A₂ := by
      intro h; subst h
      have h0 := InnerProductGeometry.angle_self (norm_pos_iff.mp hd_pos)
      rw [h0] at hang
      linarith [div_pos (show 0 < 1 + ε by linarith) hd_pos]
    set c := Real.cos (InnerProductGeometry.angle A₁ A₂)
    set γ := K * d + K * d + 2 * L
    have htaylor : (1 + 2 * ε + ε ^ 2 / 2) / (2 * d ^ 2) ≤ 1 - c :=
      sec2_one_sub_cos_lb hε (by linarith) hang (InnerProductGeometry.angle_le_pi A₁ A₂)
    have h1mc_pos : 0 < 1 - c := lt_of_lt_of_le (by positivity) htaylor
    have hden_pos := sec2Line_denom_pos ⟨hK_pos, hL_pos⟩ hKL2 hne
    dsimp only at hden_pos
    have hsq : 1 ≤ lineDist (sec2Line K L ⟨hK_pos, hL_pos⟩ A₁)
        (sec2Line K L ⟨hK_pos, hL_pos⟩ A₂) ^ 2 := by
      rw [sec2Line_dist_sq_formula ⟨hK_pos, hL_pos⟩ hKL2 hne, one_le_div hden_pos, ← heq]
      have hγ_ge : 2 * K * d ≤ γ := by simp only [γ]; linarith
      have hγ_sq : 4 * K ^ 2 * d ^ 2 ≤ γ ^ 2 := by
        have := mul_self_le_mul_self (by positivity) hγ_ge
        nlinarith only [this]
      have hprod1 : 2 * (1 + 2 * ε) * L ^ 2 * d ^ 2 ≤ (1 - c) * d ^ 2 * γ ^ 2 := by
        have h1 : (1 + 2 * ε + ε ^ 2 / 2) / (2 * d ^ 2) * d ^ 2 * (4 * K ^ 2 * d ^ 2) ≤
            (1 - c) * d ^ 2 * γ ^ 2 := by
          calc (1 + 2 * ε + ε ^ 2 / 2) / (2 * d ^ 2) * d ^ 2 * (4 * K ^ 2 * d ^ 2)
              ≤ (1 - c) * d ^ 2 * (4 * K ^ 2 * d ^ 2) := by gcongr
            _ ≤ (1 - c) * d ^ 2 * γ ^ 2 := by gcongr
        have h2 : (1 + 2 * ε + ε ^ 2 / 2) / (2 * d ^ 2) * d ^ 2 * (4 * K ^ 2 * d ^ 2) =
            2 * ((1 + 2 * ε + ε ^ 2 / 2) * K ^ 2) * d ^ 2 := by
          field_simp [hd_pos.ne']; ring
        have hK := mul_le_mul_of_nonneg_right hK_ratio (sq_nonneg d)
        nlinarith only [h1, h2, hK]
      have haux : L ^ 2 * (1 + d * d) + K * L * (d + d) ≤ (1 + 2 * ε) * L ^ 2 * d ^ 2 := by
        have hKL_lt : K ≤ L := by nlinarith only [hKL2, hK_pos, hL_pos]
        have hεd : 4 ≤ d * ε := (div_le_iff₀ hε).mp (le_trans hr4 hd1_ge)
        have hd_ge1 : 1 ≤ d := le_trans hr1 hd1_ge
        have hL2 : 0 ≤ L ^ 2 := sq_nonneg L
        have hKLd : K * L * d ≤ L ^ 2 * d := by
          have : 0 ≤ L * d := mul_nonneg hL_pos.le (by linarith)
          nlinarith only [hKL_lt, this]
        have h3d : L ^ 2 + 2 * K * L * d ≤ 3 * L ^ 2 * d := by nlinarith only [hKLd, hd_ge1, hL2]
        have h4d : 4 * (L ^ 2 * d) ≤ 2 * ε * (L ^ 2 * d ^ 2) := by
          have : 0 ≤ L ^ 2 * d := mul_nonneg hL2 (by linarith)
          nlinarith only [hεd, this]
        nlinarith only [h3d, h4d, hL2, hd_ge1]
      have hmul := mul_le_mul_of_nonneg_left (show 2 * (L ^ 2 * (1 + d * d) + K * L * (d + d)) ≤
          (1 - c) * d ^ 2 * γ ^ 2 by linarith) (show 0 ≤ (1 - c) * d ^ 2 by positivity)
      have hsq_nonneg : 0 ≤ (1 - c) ^ 2 * d ^ 2 * d ^ 2 := by positivity
      have hnum_eq :
          (1 - c) ^ 2 * d ^ 2 * d ^ 2 * γ ^ 2 +
            2 * L * (1 - c) * d * d * γ * (d - d) ^ 2 + L ^ 2 * (d - d) ^ 4 =
          (1 - c) ^ 2 * d ^ 2 * d ^ 2 * γ ^ 2 := by ring
      have hden_eq :
          -(1 - c) ^ 2 * d ^ 2 * d ^ 2 +
            2 * (1 - c) * d * d * (L ^ 2 * (1 + d * d) + K * L * (d + d)) +
            L ^ 2 * (d - d) ^ 2 =
          -(1 - c) ^ 2 * d ^ 2 * d ^ 2 +
            2 * (1 - c) * d * d * (L ^ 2 * (1 + d * d) + K * L * (d + d)) := by ring
      change -(1 - c) ^ 2 * d ^ 2 * d ^ 2 +
          2 * (1 - c) * d * d * (L ^ 2 * (1 + d * d) + K * L * (d + d)) +
          L ^ 2 * (d - d) ^ 2 ≤
        (1 - c) ^ 2 * d ^ 2 * d ^ 2 * γ ^ 2 +
          2 * L * (1 - c) * d * d * γ * (d - d) ^ 2 + L ^ 2 * (d - d) ^ 4
      nlinarith only [hmul, hsq_nonneg, hnum_eq, hden_eq]
    nlinarith only [hsq, lineDist_nonneg (sec2Line K L ⟨hK_pos, hL_pos⟩ A₁)
      (sec2Line K L ⟨hK_pos, hL_pos⟩ A₂)]
  · rw [lineDist_comm]
    rw [max_comm, InnerProductGeometry.angle_comm] at hang
    exact prepare_case_lt hε ⟨hK_pos, hL_pos⟩ hKL2 hK_ratio hK_99 hr1 hr2 hr4 hr5
      hn2 hn1 hd2_ge hgt hang

/-! ### Section 2 Non-Parallel Cylinder Packing and Dual Circle Packing -/

/-- Number of base points placed on each integer shell of dyadic scale `k` (`paper.tex:315`). -/
noncomputable def sec2ShellCount (ε : ℝ) (k : ℕ) : ℕ :=
  Nat.floor (2 * Real.pi / (1 + ε) * (2 : ℝ) ^ k)

lemma sec2ShellCount_eq (ε : ℝ) (k : ℕ) :
    sec2ShellCount ε k = Nat.floor (2 * Real.pi / (1 + ε) * (2 : ℝ) ^ k) := by rfl

private noncomputable def sec2ParamK (ε : ℝ) (hε : 0 < ε) : ℝ :=
  (prepare_for_first_result hε).choose

private noncomputable def sec2ParamL (ε : ℝ) (hε : 0 < ε) : ℝ :=
  (prepare_for_first_result hε).choose_spec.choose

private noncomputable def sec2ParamR0 (ε : ℝ) (hε : 0 < ε) : ℝ :=
  (prepare_for_first_result hε).choose_spec.choose_spec.choose

private lemma sec2Params_spec (ε : ℝ) (hε : 0 < ε) :
    ∃ hKL : 0 < sec2ParamK ε hε ∧ 0 < sec2ParamL ε hε,
      sec2ParamL ε hε ^ 2 = sec2ParamK ε hε ^ 2 + 1 ∧ 0 < sec2ParamR0 ε hε ∧
      ∀ (A₁ A₂ : R2) (n₁ n₂ : ℕ),
        ‖A₁‖ = n₁ → ‖A₂‖ = n₂ → sec2ParamR0 ε hε ≤ ‖A₁‖ → sec2ParamR0 ε hε ≤ ‖A₂‖ →
        (1 + ε) / max ‖A₁‖ ‖A₂‖ ≤ InnerProductGeometry.angle A₁ A₂ →
        1 ≤ lineDist (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) hKL A₁)
          (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) hKL A₂) :=
  (prepare_for_first_result hε).choose_spec.choose_spec.choose_spec

private lemma sec2Params_hKL (ε : ℝ) (hε : 0 < ε) :
    0 < sec2ParamK ε hε ∧ 0 < sec2ParamL ε hε := (sec2Params_spec ε hε).choose

private lemma sec2Params_L2 (ε : ℝ) (hε : 0 < ε) :
    sec2ParamL ε hε ^ 2 = sec2ParamK ε hε ^ 2 + 1 := (sec2Params_spec ε hε).choose_spec.1

private lemma sec2Params_dist (ε : ℝ) (hε : 0 < ε) :
    ∀ (A₁ A₂ : R2) (n₁ n₂ : ℕ),
      ‖A₁‖ = n₁ → ‖A₂‖ = n₂ → sec2ParamR0 ε hε ≤ ‖A₁‖ → sec2ParamR0 ε hε ≤ ‖A₂‖ →
      (1 + ε) / max ‖A₁‖ ‖A₂‖ ≤ InnerProductGeometry.angle A₁ A₂ →
      1 ≤ lineDist (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε) A₁)
        (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε) A₂) :=
  (sec2Params_spec ε hε).choose_spec.2.2

private noncomputable def sec2Start (ε : ℝ) (hε : 0 < ε) : ℕ :=
  max (max 1 (Nat.ceil (sec2ParamR0 ε hε))) (2 * Nat.ceil ((1 + ε) / Real.pi) + 2)

private lemma sec2Start_ge_one (ε : ℝ) (hε : 0 < ε) : 1 ≤ sec2Start ε hε :=
  le_trans (le_max_left _ _) (le_max_left _ _)

private lemma sec2Start_ge_r0 (ε : ℝ) (hε : 0 < ε) :
    sec2ParamR0 ε hε ≤ (sec2Start ε hε : ℝ) :=
  le_trans (Nat.le_ceil _) (Nat.cast_le.mpr (le_trans (le_max_right _ _) (le_max_left _ _)))

private lemma sec2_step_lt_pi (ε : ℝ) (hε : 0 < ε) {n : ℕ} (hn : sec2Start ε hε ≤ n) :
    (1 + ε) / (2 : ℝ) ^ (Nat.log 2 n) < Real.pi := by
  have hstart : 2 * Nat.ceil ((1 + ε) / Real.pi) + 2 ≤ n := le_trans (le_max_right _ _) hn
  have hlt : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have hpow_gt : (Nat.ceil ((1 + ε) / Real.pi) : ℝ) < (2 : ℝ) ^ (Nat.log 2 n) := by
    have hnat : Nat.ceil ((1 + ε) / Real.pi) < 2 ^ (Nat.log 2 n) := by
      rw [pow_succ'] at hlt; omega
    exact_mod_cast hnat
  have hgt : (1 + ε) / Real.pi < (2 : ℝ) ^ (Nat.log 2 n) := lt_of_le_of_lt (Nat.le_ceil _) hpow_gt
  rw [div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ Real.pi_pos] at hgt
  linarith

private lemma sec2ShellCount_pos (ε : ℝ) (hε : 0 < ε) {n : ℕ} (hn : sec2Start ε hε ≤ n) :
    0 < sec2ShellCount ε (Nat.log 2 n) := by
  have hpi := (div_lt_iff₀ (by positivity)).mp (sec2_step_lt_pi ε hε hn)
  refine Nat.floor_pos.mpr ?_
  have hrew : 2 * Real.pi / (1 + ε) * (2 : ℝ) ^ (Nat.log 2 n) =
      2 * (Real.pi * (2 : ℝ) ^ (Nat.log 2 n)) / (1 + ε) := by ring
  rw [hrew, one_le_div (by linarith)]
  linarith

private def cumSum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => cumSum f m + f m

private lemma cumSum_strictMono {f : ℕ → ℕ} (hf : ∀ m, 0 < f m) : StrictMono (cumSum f) :=
  strictMono_nat_of_lt_succ fun m => Nat.lt_add_of_pos_right (hf m)

private noncomputable def sigmaFinEquivNat {f : ℕ → ℕ} (hf : ∀ m, 0 < f m) :
    (Σ m : ℕ, Fin (f m)) ≃ ℕ := by
  refine Equiv.ofBijective (fun p => cumSum f p.1 + p.2.1) ⟨?_, ?_⟩
  · rintro ⟨m₁, j₁⟩ ⟨m₂, j₂⟩ heq
    dsimp only at heq
    have hm : m₁ = m₂ := by
      rcases lt_trichotomy m₁ m₂ with hlt | h | hgt
      · have h1 : cumSum f m₁ + j₁.1 < cumSum f (m₁ + 1) := by simp only [cumSum]; omega
        have h2 : cumSum f (m₁ + 1) ≤ cumSum f m₂ := (cumSum_strictMono hf).monotone hlt
        omega
      · exact h
      · have h1 : cumSum f m₂ + j₂.1 < cumSum f (m₂ + 1) := by simp only [cumSum]; omega
        have h2 : cumSum f (m₂ + 1) ≤ cumSum f m₁ := (cumSum_strictMono hf).monotone hgt
        omega
    subst hm
    have hj : j₁ = j₂ := Fin.ext (by omega)
    rw [hj]
  · intro i
    have hex : ∃ m, i < cumSum f (m + 1) :=
      ⟨i, lt_of_lt_of_le (Nat.lt_succ_self i) ((cumSum_strictMono hf).id_le (i + 1))⟩
    classical
    let m := Nat.find hex
    have hlt : i < cumSum f (m + 1) := Nat.find_spec hex
    have hge : cumSum f m ≤ i := by
      cases hm : m with
      | zero => simp [cumSum]
      | succ m' =>
        have hnot := Nat.find_min hex (show m' < m by omega)
        omega
    refine ⟨⟨m, ⟨i - cumSum f m, ?_⟩⟩, ?_⟩
    · simp only [cumSum] at hlt; omega
    · dsimp only; omega

private noncomputable def sec2Index (ε : ℝ) (hε : 0 < ε) :
    ℕ ≃ Σ m : ℕ, Fin (sec2ShellCount ε (Nat.log 2 (sec2Start ε hε + m))) :=
  (sigmaFinEquivNat (fun m => sec2ShellCount_pos ε hε (Nat.le_add_right _ m))).symm

private noncomputable def sec2Point (ε : ℝ) (n j : ℕ) : R2 :=
  let k := Nat.log 2 n
  let θ := (1 + ε) * ((j : ℝ) + 1) / (2 : ℝ) ^ k
  mkR2 ((n : ℝ) * Real.cos θ) ((n : ℝ) * Real.sin θ)

private lemma norm_sec2Point (ε : ℝ) (n j : ℕ) : ‖sec2Point ε n j‖ = (n : ℝ) := by
  have hsq : ‖sec2Point ε n j‖ ^ 2 = (n : ℝ) ^ 2 := by
    simp only [sec2Point, norm_sq_mkR2]
    nlinarith only [Real.cos_sq_add_sin_sq ((1 + ε) * ((j : ℝ) + 1) / (2 : ℝ) ^ (Nat.log 2 n))]
  nlinarith only [hsq, norm_nonneg (sec2Point ε n j), (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

/-- Base centers `A_i ∈ ℝ²` of the Section 2 cylinder packing. -/
noncomputable def sec2Centers (ε : ℝ) (hε : 0 < ε) (i : ℕ) : R2 :=
  let p := sec2Index ε hε i
  sec2Point ε (sec2Start ε hε + p.1) p.2.1

private lemma angle_mkR2_polar {r₁ r₂ θ₁ θ₂ : ℝ} (hr1 : 0 < r₁) (hr2 : 0 < r₂) :
    Real.cos (InnerProductGeometry.angle
      (mkR2 (r₁ * Real.cos θ₁) (r₁ * Real.sin θ₁))
      (mkR2 (r₂ * Real.cos θ₂) (r₂ * Real.sin θ₂))) = Real.cos (θ₁ - θ₂) := by
  set p₁ := mkR2 (r₁ * Real.cos θ₁) (r₁ * Real.sin θ₁)
  set p₂ := mkR2 (r₂ * Real.cos θ₂) (r₂ * Real.sin θ₂)
  have hn1 : ‖p₁‖ = r₁ := by
    have hsq : ‖p₁‖ ^ 2 = r₁ ^ 2 := by
      simp only [p₁, norm_sq_mkR2]; nlinarith only [Real.cos_sq_add_sin_sq θ₁]
    nlinarith only [hsq, norm_nonneg p₁, hr1]
  have hn2 : ‖p₂‖ = r₂ := by
    have hsq : ‖p₂‖ ^ 2 = r₂ ^ 2 := by
      simp only [p₂, norm_sq_mkR2]; nlinarith only [Real.cos_sq_add_sin_sq θ₂]
    nlinarith only [hsq, norm_nonneg p₂, hr2]
  rw [InnerProductGeometry.cos_angle, inner_R2, hn1, hn2]
  simp only [p₁, p₂, mkR2_apply_zero, mkR2_apply_one]
  rw [Real.cos_sub]
  field_simp [hr1.ne', hr2.ne']

private lemma sec2Point_lineDist_ge_one (ε : ℝ) (hε : 0 < ε)
    {n₁ n₂ j₁ j₂ : ℕ} (hn1 : sec2Start ε hε ≤ n₁) (hn2 : sec2Start ε hε ≤ n₂)
    (hj1 : j₁ < sec2ShellCount ε (Nat.log 2 n₁)) (hj2 : j₂ < sec2ShellCount ε (Nat.log 2 n₂))
    (hne : (n₁, j₁) ≠ (n₂, j₂)) :
    1 ≤ lineDist
      (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε) (sec2Point ε n₁ j₁))
      (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε) (sec2Point ε n₂ j₂)) := by
  set K := sec2ParamK ε hε
  set L := sec2ParamL ε hε
  set hKL := sec2Params_hKL ε hε
  set A₁ := sec2Point ε n₁ j₁
  set A₂ := sec2Point ε n₂ j₂
  set k₁ := Nat.log 2 n₁
  set k₂ := Nat.log 2 n₂
  set θ₁ := (1 + ε) * ((j₁ : ℝ) + 1) / (2 : ℝ) ^ k₁
  set θ₂ := (1 + ε) * ((j₂ : ℝ) + 1) / (2 : ℝ) ^ k₂
  have hn1_ge1 : 1 ≤ n₁ := le_trans (sec2Start_ge_one ε hε) hn1
  have hn2_ge1 : 1 ≤ n₂ := le_trans (sec2Start_ge_one ε hε) hn2
  have hn1_pos : (0 : ℝ) < n₁ := by exact_mod_cast hn1_ge1
  have hn2_pos : (0 : ℝ) < n₂ := by exact_mod_cast hn2_ge1
  have hcos : Real.cos (InnerProductGeometry.angle A₁ A₂) = Real.cos (θ₁ - θ₂) :=
    angle_mkR2_polar hn1_pos hn2_pos
  have hθ_le : ∀ {k j : ℕ}, j < sec2ShellCount ε k →
      (1 + ε) * ((j : ℝ) + 1) / (2 : ℝ) ^ k ≤ 2 * Real.pi := by
    intro k j hj
    have hj' : (j : ℝ) + 1 ≤ (sec2ShellCount ε k : ℝ) := by exact_mod_cast hj
    have hcomb : (j : ℝ) + 1 ≤ 2 * Real.pi / (1 + ε) * (2 : ℝ) ^ k :=
      le_trans hj' (Nat.floor_le (by positivity))
    rw [div_le_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left hcomb (show 0 ≤ 1 + ε by linarith)
    have hrew : (1 + ε) * (2 * Real.pi / (1 + ε) * (2 : ℝ) ^ k) =
        2 * Real.pi * (2 : ℝ) ^ k := by field_simp [show 1 + ε ≠ 0 by linarith]
    linarith
  have hθ1_le : θ₁ ≤ 2 * Real.pi := hθ_le hj1
  have hθ2_le : θ₂ ≤ 2 * Real.pi := hθ_le hj2
  by_cases hθeq : θ₁ = θ₂
  · have hn_ne : n₁ ≠ n₂ := by
      intro h; subst h
      have hj_eq : (j₁ : ℝ) + 1 = (j₂ : ℝ) + 1 := by
        simp only [θ₁, θ₂, k₁, k₂] at hθeq
        exact mul_left_cancel₀ (by linarith : (1 + ε) ≠ 0)
          ((div_left_inj₀ (show (2 : ℝ) ^ (Nat.log 2 n₁) ≠ 0 by positivity)).mp hθeq)
      exact hne (Prod.ext rfl (by exact_mod_cast (by linarith : (j₁ : ℝ) = j₂)))
    have hA_ne : A₁ ≠ A₂ := fun h => by
      have := congrArg norm h
      rw [norm_sec2Point, norm_sec2Point] at this
      exact hn_ne (by exact_mod_cast this)
    have hc1 : Real.cos (InnerProductGeometry.angle A₁ A₂) = 1 := by
      rw [hcos, hθeq, sub_self, Real.cos_zero]
    have hsq : lineDist (sec2Line K L hKL A₁) (sec2Line K L hKL A₂) ^ 2 = (‖A₂‖ - ‖A₁‖) ^ 2 := by
      rw [sec2Line_dist_sq_formula hKL (sec2Params_L2 ε hε) hA_ne]
      rw [hc1, sub_self]
      have hdiff_ne : ‖A₂‖ - ‖A₁‖ ≠ 0 := by
        rw [norm_sec2Point, norm_sec2Point]
        intro h0; exact hn_ne (by exact_mod_cast (sub_eq_zero.mp h0).symm)
      field_simp [hdiff_ne, hKL.2.ne']; ring
    have hdiff_ge : 1 ≤ |‖A₂‖ - ‖A₁‖| := by
      rw [norm_sec2Point, norm_sec2Point]
      rcases lt_or_gt_of_ne hn_ne with hlt | hgt
      · have : (n₁ : ℝ) + 1 ≤ n₂ := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)]; linarith
      · have : (n₂ : ℝ) + 1 ≤ n₁ := by exact_mod_cast hgt
        rw [abs_of_neg (by linarith)]; linarith
    have hsq_ge : 1 ≤ lineDist (sec2Line K L hKL A₁) (sec2Line K L hKL A₂) ^ 2 := by
      rw [hsq, ← sq_abs]; nlinarith only [hdiff_ge]
    nlinarith only [hsq_ge, lineDist_nonneg (sec2Line K L hKL A₁) (sec2Line K L hKL A₂)]
  · set k := max k₁ k₂
    set δ := (1 + ε) / (2 : ℝ) ^ k
    have hδ_pos : 0 < δ := by positivity
    have hδ_lt_pi : δ < Real.pi := by
      simp only [δ]
      rcases le_total k₁ k₂ with hle | hle
      · rw [show k = k₂ from max_eq_right hle]; exact sec2_step_lt_pi ε hε hn2
      · rw [show k = k₁ from max_eq_left hle]; exact sec2_step_lt_pi ε hε hn1
    have hδ_le_θ : ∀ {kj j : ℕ}, kj ≤ k → δ ≤ (1 + ε) * ((j : ℝ) + 1) / (2 : ℝ) ^ kj := by
      intro kj j hkj
      simp only [δ]
      have h1 : 1 + ε ≤ (1 + ε) * ((j : ℝ) + 1) := by
        nlinarith only [hε, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)]
      have h2 : (2 : ℝ) ^ kj ≤ (2 : ℝ) ^ k := pow_le_pow_right₀ (by norm_num) hkj
      exact le_trans (div_le_div_of_nonneg_left (by linarith) (by positivity) h2)
        (div_le_div_of_nonneg_right h1 (by positivity))
    have hδ_le_θ1 : δ ≤ θ₁ := hδ_le_θ (le_max_left k₁ k₂)
    have hδ_le_θ2 : δ ≤ θ₂ := hδ_le_θ (le_max_right k₁ k₂)
    have hmul_δ : ∀ {kj j : ℕ}, kj ≤ k →
        ∃ m : ℕ, (1 + ε) * ((j : ℝ) + 1) / (2 : ℝ) ^ kj = (m : ℝ) * δ := by
      intro kj j hkj
      refine ⟨(j + 1) * 2 ^ (k - kj), ?_⟩
      simp only [δ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat]
      have hpow : (2 : ℝ) ^ k = (2 : ℝ) ^ kj * (2 : ℝ) ^ (k - kj) := by
        rw [← pow_add, Nat.add_sub_cancel' hkj]
      rw [hpow]
      field_simp [show (2 : ℝ) ^ kj ≠ 0 by positivity, show (2 : ℝ) ^ (k - kj) ≠ 0 by positivity]
    obtain ⟨m₁, hm1⟩ := hmul_δ (j := j₁) (le_max_left k₁ k₂)
    obtain ⟨m₂, hm2⟩ := hmul_δ (j := j₂) (le_max_right k₁ k₂)
    have hdiff_ge_δ : δ ≤ |θ₁ - θ₂| := by
      have hm_ne : m₁ ≠ m₂ := fun h => hθeq (by rw [show θ₁ = (m₁ : ℝ) * δ from hm1,
        show θ₂ = (m₂ : ℝ) * δ from hm2, h])
      rw [show θ₁ = (m₁ : ℝ) * δ from hm1, show θ₂ = (m₂ : ℝ) * δ from hm2, ← sub_mul,
        abs_mul, abs_of_pos hδ_pos]
      have habs : (1 : ℝ) ≤ |(m₁ : ℝ) - m₂| := by
        rcases lt_or_gt_of_ne hm_ne with hlt | hgt
        · have : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast hlt
          rw [abs_of_neg (by linarith)]; linarith
        · have : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hgt
          rw [abs_of_nonneg (by linarith)]; linarith
      nlinarith only [habs, hδ_pos]
    have hdiff_le : |θ₁ - θ₂| ≤ 2 * Real.pi - δ := abs_le.mpr ⟨by linarith, by linarith⟩
    have hang_ge_δ : δ ≤ InnerProductGeometry.angle A₁ A₂ := by
      have hcos_le : Real.cos (InnerProductGeometry.angle A₁ A₂) ≤ Real.cos δ := by
        rw [hcos, ← Real.cos_abs (θ₁ - θ₂)]
        by_cases hlepi : |θ₁ - θ₂| ≤ Real.pi
        · exact Real.strictAntiOn_cos.antitoneOn
            ⟨hδ_pos.le, hδ_lt_pi.le⟩ ⟨le_trans hδ_pos.le hdiff_ge_δ, hlepi⟩ hdiff_ge_δ
        · push Not at hlepi
          rw [← Real.cos_two_pi_sub]
          exact Real.strictAntiOn_cos.antitoneOn
            ⟨hδ_pos.le, hδ_lt_pi.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
      by_contra hlt; push Not at hlt
      have := Real.strictAntiOn_cos
        ⟨InnerProductGeometry.angle_nonneg A₁ A₂, InnerProductGeometry.angle_le_pi A₁ A₂⟩
        ⟨hδ_pos.le, hδ_lt_pi.le⟩ hlt
      linarith
    have hpow_le_max : (2 : ℝ) ^ k ≤ max ‖A₁‖ ‖A₂‖ := by
      rw [norm_sec2Point, norm_sec2Point]
      rcases le_total k₁ k₂ with hle | hle
      · rw [show k = k₂ from max_eq_right hle]
        exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n₂ ≠ 0))
          (le_max_right _ _)
      · rw [show k = k₁ from max_eq_left hle]
        exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 (by omega : n₁ ≠ 0))
          (le_max_left _ _)
    exact sec2Params_dist ε hε A₁ A₂ n₁ n₂ (norm_sec2Point ε n₁ j₁) (norm_sec2Point ε n₂ j₂)
      (by rw [norm_sec2Point]; exact le_trans (sec2Start_ge_r0 ε hε) (Nat.cast_le.mpr hn1))
      (by rw [norm_sec2Point]; exact le_trans (sec2Start_ge_r0 ε hε) (Nat.cast_le.mpr hn2))
      (le_trans (div_le_div_of_nonneg_left (by linarith) (by positivity) hpow_le_max) hang_ge_δ)

private lemma sec2Index_pair_ne (ε : ℝ) (hε : 0 < ε) {i₁ i₂ : ℕ} (hne : i₁ ≠ i₂) :
    (sec2Start ε hε + (sec2Index ε hε i₁).1, (sec2Index ε hε i₁).2.1) ≠
      (sec2Start ε hε + (sec2Index ε hε i₂).1, (sec2Index ε hε i₂).2.1) := by
  intro h
  have hp_ne : sec2Index ε hε i₁ ≠ sec2Index ε hε i₂ :=
    fun hp => hne ((sec2Index ε hε).injective hp)
  have hm : (sec2Index ε hε i₁).1 = (sec2Index ε hε i₂).1 := by
    have := congrArg Prod.fst h; omega
  have hj : (sec2Index ε hε i₁).2.1 = (sec2Index ε hε i₂).2.1 := congrArg Prod.snd h
  apply hp_ne
  cases hp1 : sec2Index ε hε i₁ with | mk m₁ j₁ =>
  cases hp2 : sec2Index ε hε i₂ with | mk m₂ j₂ =>
  rw [hp1, hp2] at hm hj; simp only at hm hj
  subst hm; congr 1; exact Fin.ext hj

private lemma sec2Centers_injective (ε : ℝ) (hε : 0 < ε) :
    Function.Injective (sec2Centers ε hε) := by
  intro i₁ i₂ heq
  by_contra hne
  have hdist := sec2Point_lineDist_ge_one ε hε (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    (sec2Index ε hε i₁).2.2 (sec2Index ε hε i₂).2.2 (sec2Index_pair_ne ε hε hne)
  change 1 ≤ lineDist
    (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε) (sec2Centers ε hε i₁))
    (sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε)
      (sec2Centers ε hε i₂)) at hdist
  rw [heq] at hdist
  set ℓ := sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε)
    (sec2Centers ε hε i₂)
  have h0 : lineDist ℓ ℓ ≤ 0 := by
    simpa [dist_self] using lineDist_le_dist ℓ.base_mem_carrier ℓ.base_mem_carrier
  linarith

/-- The Section 2 non-parallel cylinder packing of radius `1/2` (`paper.tex:312-321`). -/
noncomputable def sec2Packing (ε : ℝ) (hε : 0 < ε) : CylinderPacking where
  cyl i := {
    axis := sec2Line (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε)
      (sec2Centers ε hε i)
    radius := 1 / 2
    radius_pos := by norm_num
  }
  radius := 1 / 2
  radius_pos := by norm_num
  radius_eq _ := rfl
  pairwise_disjoint := by
    intro i₁ i₂ hne
    refine (disjoint_cylinder_iff_lineDist (show (1 / 2 : ℝ) = 1 / 2 from rfl)).mpr ?_
    norm_num
    exact sec2Point_lineDist_ge_one ε hε (Nat.le_add_right _ _) (Nat.le_add_right _ _)
      (sec2Index ε hε i₁).2.2 (sec2Index ε hε i₂).2.2 (sec2Index_pair_ne ε hε hne)

lemma sec2Packing_radius (ε : ℝ) (hε : 0 < ε) : (sec2Packing ε hε).radius = 1 / 2 := by rfl

/-- The Section 2 cylinder packing is non-parallel. -/
theorem sec2Packing_isNonParallel (ε : ℝ) (hε : 0 < ε) :
    (sec2Packing ε hε).IsNonParallel := by
  rw [CylinderPacking.isNonParallel_iff]
  intro i₁ i₂ hne
  exact sec2Line_not_parallel (sec2Params_hKL ε hε)
    (fun h => hne (sec2Centers_injective ε hε h))

/-- Every cylinder axis in the Section 2 packing intersects the `(x, y)`-plane transversely at
`sec2Centers ε hε i` and is perpendicular to the ray from the origin. -/
theorem sec2Packing_axisPerpOA (ε : ℝ) (hε : 0 < ε) (i : ℕ) :
    AxisPerpOA ((sec2Packing ε hε).cyl i).axis (sec2Centers ε hε i) :=
  sec2Line_axisPerpOA (sec2ParamK ε hε) (sec2ParamL ε hε) (sec2Params_hKL ε hε)
    (sec2Centers ε hε i)

/-- The dual planar circle packing of the Section 2 cylinder packing (`paper.tex:353`). -/
noncomputable def sec2DualPacking (ε : ℝ) (hε : 0 < ε) : CirclePacking :=
  dualCirclePacking (sec2Packing ε hε) (sec2Centers ε hε)
    (fun i => (sec2Packing_axisPerpOA ε hε i).intersects)

lemma sec2DualPacking_eq (ε : ℝ) (hε : 0 < ε) :
    sec2DualPacking ε hε =
      dualCirclePacking (sec2Packing ε hε) (sec2Centers ε hε)
        (fun i => (sec2Packing_axisPerpOA ε hε i).intersects) := by rfl

lemma sec2DualPacking_radius (ε : ℝ) (hε : 0 < ε) :
    (sec2DualPacking ε hε).radius = 1 / 2 := by
  rw [sec2DualPacking_eq, dualCirclePacking_radius, sec2Packing_radius]

lemma sec2DualPacking_center (ε : ℝ) (hε : 0 < ε) (i : ℕ) :
    (sec2DualPacking ε hε).center i = sec2Centers ε hε i := by
  rw [sec2DualPacking_eq, dualCirclePacking_center]

/-! ### Lemma 2.5: Refutation of Literal Maximum Claim and Sharp Repaired Statement -/

private lemma nat_pair_strictMono_right (k : ℕ) : StrictMono (fun m => Nat.pair k m) := by
  intro m₁ m₂ hlt
  simp only [Nat.pair]
  split_ifs with h1 h2 h3
  · nlinarith
  · omega
  · nlinarith
  · omega

/-- Counterexample refuting the literal claim in Lemma 2.5 (`paper.tex:392-400`) that the set `B`
of subsequence limits necessarily attains a maximum. -/
theorem calculus_subsequences_lemma_max_refuted :
    ∃ (a : ℕ → ℝ) (A : Set (ℕ → ℕ)),
      (∀ φ ∈ A, StrictMono φ ∧ ∃ l, Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l)) ∧
      (∀ n, ∃ φ ∈ A, n ∈ Set.range φ) ∧
      (∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ φ ∈ A, ∀ l,
        Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l) → n ∈ Set.range φ → |a n - l| < ε) ∧
      ¬ ∃ m, IsGreatest {l : ℝ | ∃ φ ∈ A, Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l)} m := by
  let a : ℕ → ℝ := fun n => 1 - 1 / (((Nat.unpair n).1 : ℝ) + 1)
  let φfam : ℕ → ℕ → ℕ := fun k m => Nat.pair k m
  let A : Set (ℕ → ℕ) := Set.range φfam
  have hconst : ∀ k m, a (φfam k m) = 1 - 1 / ((k : ℝ) + 1) := fun k m => by
    simp only [a, φfam, Nat.unpair_pair]
  have htend : ∀ k, Filter.Tendsto (a ∘ φfam k) Filter.atTop (nhds (1 - 1 / ((k : ℝ) + 1))) := by
    intro k
    rw [show a ∘ φfam k = fun _ => 1 - 1 / ((k : ℝ) + 1) from funext (hconst k)]
    exact tendsto_const_nhds
  refine ⟨a, A, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨nat_pair_strictMono_right k, 1 - 1 / ((k : ℝ) + 1), htend k⟩
  · intro n
    exact ⟨φfam (Nat.unpair n).1, ⟨(Nat.unpair n).1, rfl⟩, (Nat.unpair n).2, Nat.pair_unpair n⟩
  · intro ε hε
    refine ⟨0, ?_⟩
    rintro n _ _ ⟨k, rfl⟩ l hl ⟨m, rfl⟩
    rw [tendsto_nhds_unique hl (htend k), hconst k m, sub_self, abs_zero]
    exact hε
  · rintro ⟨m, ⟨_, ⟨k, rfl⟩, hm_lim⟩, hm_ub⟩
    have hm_eq : m = 1 - 1 / ((k : ℝ) + 1) := tendsto_nhds_unique hm_lim (htend k)
    have hle := hm_ub ⟨φfam (k + 1), ⟨k + 1, rfl⟩, htend (k + 1)⟩
    rw [hm_eq] at hle
    have hlt : 1 / (((k + 1 : ℕ) : ℝ) + 1) < 1 / ((k : ℝ) + 1) := by
      push_cast; exact one_div_lt_one_div_of_lt (by positivity) (by linarith)
    linarith

/-- Sharp repaired Lemma 2.5 (`paper.tex:392-400`): under a uniformly convergent subsequence cover
whose limit set `B` is bounded above, `limsup_{n → ∞} a_n = sSup B`. -/
theorem limsup_eq_sSup_of_uniform_subseq_cover {a : ℕ → ℝ} {A : Set (ℕ → ℕ)}
    (hA : ∀ φ ∈ A, StrictMono φ ∧ ∃ l, Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l))
    (hcov : ∀ n, ∃ φ ∈ A, n ∈ Set.range φ)
    (hunif : ∀ ε > 0, ∃ M : ℕ, ∀ n ≥ M, ∀ φ ∈ A, ∀ l,
      Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l) → n ∈ Set.range φ → |a n - l| < ε)
    (hBdd : BddAbove {l : ℝ | ∃ φ ∈ A, Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l)}) :
    Filter.limsup a Filter.atTop =
      sSup {l : ℝ | ∃ φ ∈ A, Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l)} := by
  set B : Set ℝ := {l : ℝ | ∃ φ ∈ A, Filter.Tendsto (a ∘ φ) Filter.atTop (nhds l)}
  have hB_nonempty : B.Nonempty := by
    obtain ⟨φ, hφA, _⟩ := hcov 0
    obtain ⟨_, l, hl⟩ := hA φ hφA
    exact ⟨l, φ, hφA, hl⟩
  have hbdd_a : IsBoundedUnder (· ≤ ·) Filter.atTop a := by
    obtain ⟨M, hM⟩ := hunif 1 one_pos
    refine ⟨sSup B + 1, ?_⟩
    rw [Filter.eventually_map, Filter.eventually_atTop]
    refine ⟨M, fun n hn => ?_⟩
    obtain ⟨φ, hφA, hnφ⟩ := hcov n
    obtain ⟨_, l, hl⟩ := hA φ hφA
    have hlt := hM n hn φ hφA l hl hnφ
    have hle : l ≤ sSup B := le_csSup hBdd ⟨φ, hφA, hl⟩
    linarith [(abs_lt.mp hlt).2]
  have hcob_a : IsCoboundedUnder (· ≤ ·) Filter.atTop a := by
    obtain ⟨l₀, φ₀, hφ₀A, hl₀⟩ := hB_nonempty
    refine ⟨l₀, fun c hc => ?_⟩
    exact le_of_tendsto hl₀ ((hA φ₀ hφ₀A).1.tendsto_atTop.eventually hc)
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨M, hM⟩ := hunif ε hε
    apply Filter.limsup_le_of_le hcob_a
    refine Filter.eventually_atTop.mpr ⟨M, fun n hn => ?_⟩
    obtain ⟨φ, hφA, hnφ⟩ := hcov n
    obtain ⟨_, l, hl⟩ := hA φ hφA
    have hlt := hM n hn φ hφA l hl hnφ
    have hle : l ≤ sSup B := le_csSup hBdd ⟨φ, hφA, hl⟩
    linarith [(abs_lt.mp hlt).2]
  · apply csSup_le hB_nonempty
    rintro l ⟨φ, hφA, hl⟩
    have hmono : StrictMono φ := (hA φ hφA).1
    apply le_of_forall_pos_le_add
    intro δ hδ
    have hev : ∀ᶠ m in Filter.atTop, l - δ < a (φ m) := hl.eventually (Ioi_mem_nhds (by linarith))
    have hfreq : ∃ᶠ n in Filter.atTop, l - δ ≤ a n := by
      rw [Filter.frequently_atTop]
      intro N
      obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp hev
      obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp (hmono.tendsto_atTop.eventually_ge_atTop N)
      exact ⟨φ (max M m), hm (max M m) (le_max_right M m), (hM (max M m) (le_max_left M m)).le⟩
    have hle := Filter.le_limsup_of_frequently_le hfreq hbdd_a
    linarith

/-! ### Uniform Planar Asymptotic Density of the Dual Circle Packing -/

/-- Exact log-periodic limiting density profile `π (3s - 2) / (6 (1 + ε) s²)` for `s ∈ [1, 2]`. -/
noncomputable def sec2LimitProfile (ε s : ℝ) : ℝ :=
  Real.pi * (3 * s - 2) / (6 * (1 + ε) * s ^ 2)

lemma sec2LimitProfile_eq (ε s : ℝ) :
    sec2LimitProfile ε s = Real.pi * (3 * s - 2) / (6 * (1 + ε) * s ^ 2) := by rfl

private lemma sum_two_pow_log_dyadic (k : ℕ) :
    ∑ n ∈ Finset.Ico 1 (2 ^ k), (2 : ℝ) ^ (Nat.log 2 n) = ((4 : ℝ) ^ k - 1) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hle1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hle2 : 2 ^ k ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ k)
    rw [← Finset.sum_Ico_consecutive _ hle1 hle2, ih]
    have hconst : ∑ n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (2 : ℝ) ^ (Nat.log 2 n) =
        ∑ _n ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)), (2 : ℝ) ^ k := by
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [Finset.mem_Ico] at hn
      have hlog : Nat.log 2 n = k := le_antisymm
        (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr hn.2))
        ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn.1)
      rw [hlog]
    rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      show 2 ^ (k + 1) - 2 ^ k = 2 ^ k by rw [pow_succ]; omega, Nat.cast_pow, Nat.cast_ofNat]
    have h4 : (4 : ℝ) ^ (k + 1) = 4 * (4 : ℝ) ^ k := by rw [pow_succ]; ring
    have h22 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    linarith

private lemma sum_two_pow_log_Ico {m k : ℕ} (hlo : 2 ^ k ≤ m) (hhi : m ≤ 2 ^ (k + 1)) :
    ∑ n ∈ Finset.Ico 1 m, (2 : ℝ) ^ (Nat.log 2 n) =
      (3 * (m : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 := by
  rw [← Finset.sum_Ico_consecutive _ Nat.one_le_two_pow hlo, sum_two_pow_log_dyadic k]
  have hconst : ∑ n ∈ Finset.Ico (2 ^ k) m, (2 : ℝ) ^ (Nat.log 2 n) =
      ∑ _n ∈ Finset.Ico (2 ^ k) m, (2 : ℝ) ^ k := by
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [Finset.mem_Ico] at hn
    have hlog : Nat.log 2 n = k := le_antisymm
      (Nat.lt_succ_iff.mp
        ((Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr (lt_of_lt_of_le hn.2 hhi)))
      ((Nat.le_log_iff_pow_le (by norm_num) (by omega)).mpr hn.1)
    rw [hlog]
  rw [hconst, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub hlo, Nat.cast_pow,
    Nat.cast_ofNat]
  have h22 : (2 : ℝ) ^ k * (2 : ℝ) ^ k = (4 : ℝ) ^ k := by rw [← mul_pow]; norm_num
  linarith

private noncomputable def sec2ShellIndices (ε : ℝ) (hε : 0 < ε) (M : ℕ) : Finset ℕ :=
  (Finset.sigma (Finset.range M)
    (fun m => Finset.univ (α := Fin (sec2ShellCount ε (Nat.log 2 (sec2Start ε hε + m)))))).image
    (sec2Index ε hε).symm

private lemma mem_sec2ShellIndices_iff (ε : ℝ) (hε : 0 < ε) (M i : ℕ) :
    i ∈ sec2ShellIndices ε hε M ↔ (sec2Index ε hε i).1 < M := by
  simp only [sec2ShellIndices, Finset.mem_image, Finset.mem_sigma, Finset.mem_range,
    Finset.mem_univ, and_true]
  exact ⟨by rintro ⟨p, hp, rfl⟩; simpa using hp, fun hi => ⟨sec2Index ε hε i, hi, by simp⟩⟩

private lemma card_sec2ShellIndices (ε : ℝ) (hε : 0 < ε) (M : ℕ) :
    (sec2ShellIndices ε hε M).card =
      ∑ n ∈ Finset.Ico (sec2Start ε hε) (sec2Start ε hε + M),
        sec2ShellCount ε (Nat.log 2 n) := by
  rw [sec2ShellIndices, Finset.card_image_of_injective _ (sec2Index ε hε).symm.injective,
    Finset.card_sigma]
  simp only [Finset.card_univ, Fintype.card_fin]
  rw [Finset.sum_Ico_eq_sum_range]; simp

private lemma sec2DualPacking_volume_bounds (ε : ℝ) (hε : 0 < ε) {r : ℝ}
    (hr : (sec2Start ε hε : ℝ) + 2 ≤ r) :
    let N := Nat.floor r
    let N₀ := sec2Start ε hε
    (Real.pi / 4) * (∑ n ∈ Finset.Ico N₀ N, (sec2ShellCount ε (Nat.log 2 n) : ℝ)) ≤
      volume.real (Metric.ball (0 : R2) r ∩ (sec2DualPacking ε hε).union) ∧
    volume.real (Metric.ball (0 : R2) r ∩ (sec2DualPacking ε hε).union) ≤
      (Real.pi / 4) * (∑ n ∈ Finset.Ico N₀ (N + 2), (sec2ShellCount ε (Nat.log 2 n) : ℝ)) := by
  dsimp only
  set N := Nat.floor r
  set N₀ := sec2Start ε hε
  set P := sec2DualPacking ε hε
  have hr_pos : 0 ≤ r := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  have hN_ge : N₀ + 2 ≤ N := (Nat.le_floor_iff hr_pos).mpr (by push_cast; exact hr)
  have hN_le_r : (N : ℝ) ≤ r := Nat.floor_le hr_pos
  have hr_lt_N : r < (N : ℝ) + 1 := Nat.lt_floor_add_one r
  have hrad : P.radius = 1 / 2 := sec2DualPacking_radius ε hε
  have hcenter_norm : ∀ i, ‖P.center i‖ = ((N₀ + (sec2Index ε hε i).1 : ℕ) : ℝ) := fun i => by
    rw [sec2DualPacking_center]; exact norm_sec2Point ε (N₀ + (sec2Index ε hε i).1) _
  have hsub_in :
      (⋃ i ∈ sec2ShellIndices ε hε (N - N₀), Metric.ball (P.center i) P.radius) ⊆
        Metric.ball (0 : R2) r ∩ P.union := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    rcases hx with ⟨i, hi, hxi⟩
    refine ⟨?_, by rw [CirclePacking.union_def]; exact Set.mem_iUnion.mpr ⟨i, hxi⟩⟩
    rw [mem_sec2ShellIndices_iff] at hi
    rw [Metric.mem_ball, dist_zero_right]
    rw [Metric.mem_ball] at hxi
    have hle_real : ‖P.center i‖ ≤ (N : ℝ) - 1 := by
      rw [hcenter_norm i]
      have : ((N₀ + (sec2Index ε hε i).1 : ℕ) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (by omega : N₀ + (sec2Index ε hε i).1 + 1 ≤ N)
      linarith
    have htri : ‖x‖ ≤ dist x (P.center i) + ‖P.center i‖ := by
      simpa [dist_zero_right] using dist_triangle x (P.center i) 0
    linarith
  have hsub_out :
      Metric.ball (0 : R2) r ∩ P.union ⊆
        ⋃ i ∈ sec2ShellIndices ε hε (N + 2 - N₀), Metric.ball (P.center i) P.radius := by
    rintro x ⟨hxB, hxU⟩
    rw [CirclePacking.union_def] at hxU
    rcases Set.mem_iUnion.mp hxU with ⟨i, hxi⟩
    refine Set.mem_iUnion₂.mpr ⟨i, ?_, hxi⟩
    rw [mem_sec2ShellIndices_iff]
    rw [Metric.mem_ball, dist_zero_right] at hxB
    rw [Metric.mem_ball] at hxi
    have htri : ‖P.center i‖ ≤ dist x (P.center i) + ‖x‖ := by
      simpa [dist_zero_right, dist_comm] using dist_triangle (P.center i) x 0
    have hlt_real : ((N₀ + (sec2Index ε hε i).1 : ℕ) : ℝ) < ((N + 2 : ℕ) : ℝ) := by
      have hci := hcenter_norm i
      push_cast at hci ⊢
      linarith
    have hlt_nat : N₀ + (sec2Index ε hε i).1 < N + 2 := by exact_mod_cast hlt_real
    omega
  have hvol_finset : ∀ M : ℕ,
      volume.real (⋃ i ∈ sec2ShellIndices ε hε M, Metric.ball (P.center i) P.radius) =
        (Real.pi / 4) *
          (∑ n ∈ Finset.Ico N₀ (N₀ + M), (sec2ShellCount ε (Nat.log 2 n) : ℝ)) := by
    intro M
    rw [measureReal_biUnion_finset
      (fun i _ j _ hij => P.pairwise_disjoint hij)
      (fun i _ => isOpen_ball.measurableSet)
      (fun i _ => Metric.isBounded_ball.measure_lt_top.ne)]
    have hball : ∀ i, volume.real (Metric.ball (P.center i) P.radius) = Real.pi / 4 := fun i => by
      rw [hrad, volume_real_ball_R2 _ (by norm_num)]; ring
    simp only [hball, Finset.sum_const, nsmul_eq_mul, card_sec2ShellIndices]
    rw [Nat.cast_sum]; ring
  have hmeas_out : volume (⋃ i ∈ sec2ShellIndices ε hε (N + 2 - N₀),
      Metric.ball (P.center i) P.radius) ≠ ⊤ :=
    ne_of_lt (measure_biUnion_lt_top (Finset.finite_toSet _)
      fun _ _ => Metric.isBounded_ball.measure_lt_top)
  have hfin : volume (Metric.ball (0 : R2) r ∩ P.union) ≠ ⊤ :=
    ne_of_lt (lt_of_le_of_lt (measure_mono Set.inter_subset_left)
      Metric.isBounded_ball.measure_lt_top)
  constructor
  · have hlb := measureReal_mono hsub_in hfin
    rw [hvol_finset (N - N₀), Nat.add_sub_cancel' (by omega)] at hlb
    exact hlb
  · have hub := measureReal_mono hsub_out hmeas_out
    rw [hvol_finset (N + 2 - N₀), Nat.add_sub_cancel' (by omega)] at hub
    exact hub

/-- Uniform log-periodic asymptotic density estimate for the Section 2 dual circle packing. -/
theorem sec2DualPacking_ballRatio2_uniform (ε : ℝ) (hε : 0 < ε) :
    ∀ δ > 0, ∃ R₀ > 0, ∀ r ≥ R₀,
      let k := Nat.log 2 (Nat.floor r)
      |ballRatio2 (sec2DualPacking ε hε).union r - sec2LimitProfile ε (r / (2 : ℝ) ^ k)| < δ := by
  intro δ hδ
  set N₀ := sec2Start ε hε
  set α := 2 * Real.pi / (1 + ε)
  have hα_pos : 0 < α := by positivity
  set C₀ : ℝ := ∑ n ∈ Finset.Ico 1 N₀, (2 : ℝ) ^ (Nat.log 2 n)
  have hC₀_nonneg : 0 ≤ C₀ := Finset.sum_nonneg fun _ _ => by positivity
  set C : ℝ := α * C₀ + 10 * α + 2
  have hC_pos : 0 < C := by positivity
  refine ⟨max ((N₀ : ℝ) + 2) (C / δ + 1), by positivity, ?_⟩
  intro r hr
  dsimp only
  set N := Nat.floor r
  set k := Nat.log 2 N
  have hr_N0 : (N₀ : ℝ) + 2 ≤ r := le_trans (le_max_left _ _) hr
  have hr_C : C / δ + 1 ≤ r := le_trans (le_max_right _ _) hr
  have hr_pos : 0 < r := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  have hr1 : 1 ≤ r := by linarith [(Nat.cast_nonneg N₀ : (0 : ℝ) ≤ N₀)]
  have hN_ge : N₀ + 2 ≤ N := (Nat.le_floor_iff hr_pos.le).mpr (by push_cast; exact hr_N0)
  have hN_pos : 0 < N := by have := sec2Start_ge_one ε hε; omega
  have hN_le_r : (N : ℝ) ≤ r := Nat.floor_le hr_pos.le
  have hr_lt_N : r < (N : ℝ) + 1 := Nat.lt_floor_add_one r
  have hpow_le_N : 2 ^ k ≤ N := Nat.pow_log_le_self 2 hN_pos.ne'
  have hN_lt_pow : N < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have h2k_le_r : (2 : ℝ) ^ k ≤ r := le_trans (by exact_mod_cast hpow_le_N) hN_le_r
  have hsum_split :
      ∑ n ∈ Finset.Ico N₀ N, (2 : ℝ) ^ (Nat.log 2 n) =
        (3 * (N : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 - C₀ := by
    have hsplit := Finset.sum_Ico_consecutive (fun n => (2 : ℝ) ^ (Nat.log 2 n))
      (sec2Start_ge_one ε hε) (by omega : N₀ ≤ N)
    linarith [sum_two_pow_log_Ico hpow_le_N hN_lt_pow.le]
  have hfloor_lo :
      α * (∑ n ∈ Finset.Ico N₀ N, (2 : ℝ) ^ (Nat.log 2 n)) - (N : ℝ) ≤
        ∑ n ∈ Finset.Ico N₀ N, (sec2ShellCount ε (Nat.log 2 n) : ℝ) := by
    have h1 : ∑ n ∈ Finset.Ico N₀ N, (α * (2 : ℝ) ^ (Nat.log 2 n) - 1) ≤
        ∑ n ∈ Finset.Ico N₀ N, (sec2ShellCount ε (Nat.log 2 n) : ℝ) :=
      Finset.sum_le_sum fun n _ => by
        have := Nat.lt_floor_add_one (α * (2 : ℝ) ^ (Nat.log 2 n))
        simp only [sec2ShellCount]; linarith
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
      mul_one] at h1
    linarith [(Nat.cast_le.mpr (Nat.sub_le N N₀) : ((N - N₀ : ℕ) : ℝ) ≤ N)]
  have hfloor_hi :
      ∑ n ∈ Finset.Ico N₀ (N + 2), (sec2ShellCount ε (Nat.log 2 n) : ℝ) ≤
        α * (∑ n ∈ Finset.Ico N₀ N, (2 : ℝ) ^ (Nat.log 2 n)) + 4 * α * r := by
    rw [← Finset.sum_Ico_consecutive (fun n => (sec2ShellCount ε (Nat.log 2 n) : ℝ))
      (by omega : N₀ ≤ N) (by omega : N ≤ N + 2)]
    have hmain : ∑ n ∈ Finset.Ico N₀ N, (sec2ShellCount ε (Nat.log 2 n) : ℝ) ≤
        α * ∑ n ∈ Finset.Ico N₀ N, (2 : ℝ) ^ (Nat.log 2 n) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun n _ => Nat.floor_le (by positivity)
    have hextra : ∑ n ∈ Finset.Ico N (N + 2), (sec2ShellCount ε (Nat.log 2 n) : ℝ) ≤
        4 * α * r := by
      have hIco : Finset.Ico N (N + 2) = {N, N + 1} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_singleton]; omega
      rw [hIco, Finset.sum_pair (by omega : N ≠ N + 1)]
      have h1 : (sec2ShellCount ε (Nat.log 2 N) : ℝ) ≤ α * (2 : ℝ) ^ k :=
        Nat.floor_le (by positivity)
      have hlog1 : Nat.log 2 (N + 1) ≤ k + 1 := Nat.lt_succ_iff.mp <|
        (Nat.log_lt_iff_lt_pow (by norm_num) (by omega)).mpr <|
          lt_of_le_of_lt hN_lt_pow (Nat.pow_lt_pow_right (by norm_num) (by omega))
      have h2 : (sec2ShellCount ε (Nat.log 2 (N + 1)) : ℝ) ≤ α * (2 : ℝ) ^ (k + 1) :=
        le_trans (Nat.floor_le (by positivity))
          (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) hlog1) hα_pos.le)
      have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
      nlinarith only [h1, h2, h2k1, h2k_le_r, hα_pos]
    linarith
  have ⟨hvol_lo, hvol_hi⟩ := sec2DualPacking_volume_bounds ε hε hr_N0
  have hball : volume.real (Metric.ball (0 : R2) r) = Real.pi * r ^ 2 :=
    volume_real_ball_R2 0 hr_pos.le
  have hpi_cancel : ∀ A : ℝ, (Real.pi / 4) * A / (Real.pi * r ^ 2) = A / (4 * r ^ 2) := fun A => by
    field_simp [Real.pi_pos.ne', hr_pos.ne']
  have hprof : sec2LimitProfile ε (r / (2 : ℝ) ^ k) =
      (α * ((3 * r * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k) / 3)) / (4 * r ^ 2) := by
    simp only [sec2LimitProfile, α]
    have h4 : (4 : ℝ) ^ k = ((2 : ℝ) ^ k) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [h4]
    field_simp [Real.pi_pos.ne', show 1 + ε ≠ 0 by linarith,
      show (2 : ℝ) ^ k ≠ 0 by positivity, hr_pos.ne']
    ring
  have hratio_lo :
      (α * ((3 * (N : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 - C₀) - (N : ℝ)) / (4 * r ^ 2) ≤
        ballRatio2 (sec2DualPacking ε hε).union r := by
    rw [ballRatio2_def, hball, ← hpi_cancel]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc (Real.pi / 4) *
          (α * ((3 * (N : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 - C₀) - (N : ℝ))
        = (Real.pi / 4) * (α * (∑ n ∈ Finset.Ico N₀ N, (2 : ℝ) ^ (Nat.log 2 n)) - (N : ℝ)) := by
            rw [hsum_split]
      _ ≤ (Real.pi / 4) * (∑ n ∈ Finset.Ico N₀ N, (sec2ShellCount ε (Nat.log 2 n) : ℝ)) :=
            mul_le_mul_of_nonneg_left hfloor_lo (by positivity)
      _ ≤ volume.real (Metric.ball (0 : R2) r ∩ (sec2DualPacking ε hε).union) := hvol_lo
  have hratio_hi :
      ballRatio2 (sec2DualPacking ε hε).union r ≤
        (α * ((3 * (N : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 - C₀) + 4 * α * r) /
          (4 * r ^ 2) := by
    rw [ballRatio2_def, hball, ← hpi_cancel]
    apply div_le_div_of_nonneg_right _ (by positivity)
    calc volume.real (Metric.ball (0 : R2) r ∩ (sec2DualPacking ε hε).union)
        ≤ (Real.pi / 4) * (∑ n ∈ Finset.Ico N₀ (N + 2), (sec2ShellCount ε (Nat.log 2 n) : ℝ)) :=
            hvol_hi
      _ ≤ (Real.pi / 4) *
            (α * (∑ n ∈ Finset.Ico N₀ N, (2 : ℝ) ^ (Nat.log 2 n)) + 4 * α * r) :=
            mul_le_mul_of_nonneg_left hfloor_hi (by positivity)
      _ = (Real.pi / 4) *
            (α * ((3 * (N : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 - C₀) + 4 * α * r) := by
            rw [hsum_split]
  have hC_over_r : C / r < δ := by
    rw [div_lt_iff₀ hr_pos]
    have : C < r * δ := (div_lt_iff₀ hδ).mp (by linarith)
    linarith
  have hrmN_le : (r - (N : ℝ)) * (2 : ℝ) ^ k ≤ r := by
    nlinarith only [hN_le_r, hr_lt_N, h2k_le_r, show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  have hαC0_le : α * C₀ ≤ α * C₀ * r := by
    have : 0 ≤ α * C₀ := mul_nonneg hα_pos.le hC₀_nonneg
    nlinarith only [this, hr1]
  have hαC0_nn : 0 ≤ α * C₀ * r := by positivity
  rw [hprof, abs_lt]
  constructor
  · have hdiff :
        (α * ((3 * (N : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 - C₀) - (N : ℝ)) /
            (4 * r ^ 2) -
          (α * ((3 * r * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k) / 3)) / (4 * r ^ 2) =
        -((α * ((r - (N : ℝ)) * (2 : ℝ) ^ k + 1 / 3 + C₀) + (N : ℝ)) / (4 * r ^ 2)) := by ring
    have hnum_le : α * ((r - (N : ℝ)) * (2 : ℝ) ^ k + 1 / 3 + C₀) + (N : ℝ) ≤ C * r := by
      simp only [C]
      nlinarith only [hrmN_le, hN_le_r, hr1, hα_pos, hαC0_le]
    have hbound : (α * ((r - (N : ℝ)) * (2 : ℝ) ^ k + 1 / 3 + C₀) + (N : ℝ)) / (4 * r ^ 2) ≤
        C / r := by
      rw [div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith only [hnum_le, hr_pos, hC_pos]
    linarith only [hratio_lo, hdiff, hbound, hC_over_r]
  · have hdiff :
        (α * ((3 * (N : ℝ) * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k - 1) / 3 - C₀) + 4 * α * r) /
            (4 * r ^ 2) -
          (α * ((3 * r * (2 : ℝ) ^ k - 2 * (4 : ℝ) ^ k) / 3)) / (4 * r ^ 2) =
        (4 * α * r - α * ((r - (N : ℝ)) * (2 : ℝ) ^ k + 1 / 3 + C₀)) / (4 * r ^ 2) := by ring
    have hnum_le : 4 * α * r - α * ((r - (N : ℝ)) * (2 : ℝ) ^ k + 1 / 3 + C₀) ≤ C * r := by
      have hnn : 0 ≤ (r - (N : ℝ)) * (2 : ℝ) ^ k + 1 / 3 + C₀ := by
        nlinarith only [hN_le_r, hC₀_nonneg, show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
      simp only [C]
      nlinarith only [hnn, hr1, hα_pos, hαC0_nn]
    have hbound : (4 * α * r - α * ((r - (N : ℝ)) * (2 : ℝ) ^ k + 1 / 3 + C₀)) / (4 * r ^ 2) ≤
        C / r := by
      rw [div_le_div_iff₀ (by positivity) hr_pos]
      nlinarith only [hnum_le, hr_pos, hC_pos]
    linarith only [hratio_hi, hdiff, hbound, hC_over_r]

private lemma sec2LimitProfile_ge_min {ε s : ℝ} (hε : 0 < ε) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    Real.pi / (6 * (1 + ε)) ≤ sec2LimitProfile ε s := by
  simp only [sec2LimitProfile]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [mul_nonneg (show 0 ≤ s - 1 by linarith) (show 0 ≤ 2 - s by linarith),
    show 0 ≤ 6 * (1 + ε) * Real.pi by positivity]

private lemma sec2LimitProfile_le_max {ε s : ℝ} (hε : 0 < ε) (hs : 0 < s) :
    sec2LimitProfile ε s ≤ 3 * Real.pi / (16 * (1 + ε)) := by
  simp only [sec2LimitProfile]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith only [sq_nonneg (3 * s - 4), show 0 ≤ Real.pi * (1 + ε) by positivity]

/-- Lower planar density of the Section 2 dual circle packing: `δ⁻(C̃) = π / (6(1 + ε))`. -/
theorem sec2DualPacking_lowerDensity2 (ε : ℝ) (hε : 0 < ε) :
    lowerDensity2 (sec2DualPacking ε hε) = Real.pi / (6 * (1 + ε)) := by
  set P := sec2DualPacking ε hε
  set L := Real.pi / (6 * (1 + ε))
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨R₀, _, hR₀⟩ := sec2DualPacking_ballRatio2_uniform ε hε δ hδ
    rw [lowerDensity2_def]
    have hfreq : ∃ᶠ r in Filter.atTop, ballRatio2 P.union r ≤ L + δ := by
      rw [Filter.frequently_atTop]
      intro M
      obtain ⟨k, hk⟩ := exists_nat_gt (max M (max R₀ 1))
      have h2k_ge : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self)
      have hM : M ≤ (2 : ℝ) ^ k := le_trans (le_max_left _ _) (le_trans hk.le h2k_ge)
      have hR : R₀ ≤ (2 : ℝ) ^ k :=
        le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_trans hk.le h2k_ge)
      refine ⟨(2 : ℝ) ^ k, hM, ?_⟩
      have hspec := hR₀ ((2 : ℝ) ^ k) hR
      dsimp only at hspec
      have hfl : Nat.floor ((2 : ℝ) ^ k) = 2 ^ k := by
        rw [show (2 : ℝ) ^ k = ((2 ^ k : ℕ) : ℝ) by norm_cast, Nat.floor_natCast]
      rw [hfl, Nat.log_pow (by norm_num), div_self (by positivity)] at hspec
      rw [show sec2LimitProfile ε 1 = L by simp only [sec2LimitProfile, L]; ring] at hspec
      linarith [(abs_lt.mp hspec).2]
    exact Filter.liminf_le_of_frequently_le hfreq (isBoundedUnder_ge_ballRatio2 P)
  · apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨R₀, _, hR₀⟩ := sec2DualPacking_ballRatio2_uniform ε hε δ hδ
    have hle : L - δ ≤ lowerDensity2 P := by
      rw [lowerDensity2_def]
      apply Filter.le_liminf_of_le (isCoboundedUnder_ge_of_le Filter.atTop
        (fun r => ballRatio2_le_one P.union r))
      refine Filter.eventually_atTop.mpr ⟨max R₀ 1, fun r hr => ?_⟩
      have hspec := hR₀ r (le_trans (le_max_left _ _) hr)
      dsimp only at hspec
      have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
      have hN_pos : 0 < Nat.floor r := Nat.floor_pos.mpr hr1
      set k := Nat.log 2 (Nat.floor r)
      have hs1 : 1 ≤ r / (2 : ℝ) ^ k := by
        rw [one_le_div (by positivity)]
        exact le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hN_pos.ne')
          (Nat.floor_le (by linarith))
      have hs2 : r / (2 : ℝ) ^ k ≤ 2 := by
        rw [div_le_iff₀ (by positivity)]
        have hlt : Nat.floor r < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
        have hle' : (Nat.floor r : ℝ) + 1 ≤ (2 : ℝ) ^ (k + 1) := by exact_mod_cast hlt
        have hr_lt := Nat.lt_floor_add_one r
        have h2k1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ]; ring
        linarith
      linarith [sec2LimitProfile_ge_min hε hs1 hs2, (abs_lt.mp hspec).1]
    linarith

/-- Upper planar density of the Section 2 dual circle packing: `δ⁺(C̃) = 3π / (16(1 + ε))`. -/
theorem sec2DualPacking_upperDensity2 (ε : ℝ) (hε : 0 < ε) :
    upperDensity2 (sec2DualPacking ε hε) = 3 * Real.pi / (16 * (1 + ε)) := by
  set P := sec2DualPacking ε hε
  set U := 3 * Real.pi / (16 * (1 + ε))
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨R₀, _, hR₀⟩ := sec2DualPacking_ballRatio2_uniform ε hε δ hδ
    rw [upperDensity2_def]
    apply Filter.limsup_le_of_le (isCoboundedUnder_le_of_le Filter.atTop
      (fun r => ballRatio2_nonneg P.union r))
    refine Filter.eventually_atTop.mpr ⟨max R₀ 1, fun r hr => ?_⟩
    have hspec := hR₀ r (le_trans (le_max_left _ _) hr)
    dsimp only at hspec
    have hr1 : 1 ≤ r := le_trans (le_max_right _ _) hr
    have hs_pos : 0 < r / (2 : ℝ) ^ (Nat.log 2 (Nat.floor r)) :=
      div_pos (by linarith) (by positivity)
    linarith [sec2LimitProfile_le_max hε hs_pos, (abs_lt.mp hspec).2]
  · apply le_of_forall_pos_le_add
    intro δ hδ
    obtain ⟨R₀, _, hR₀⟩ := sec2DualPacking_ballRatio2_uniform ε hε δ hδ
    have hle : U - δ ≤ upperDensity2 P := by
      rw [upperDensity2_def]
      have hfreq : ∃ᶠ r in Filter.atTop, U - δ ≤ ballRatio2 P.union r := by
        rw [Filter.frequently_atTop]
        intro M
        obtain ⟨k, hk⟩ := exists_nat_gt (max M (max R₀ 2))
        have h2k_ge : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast le_of_lt (Nat.lt_two_pow_self)
        set r : ℝ := (4 / 3 : ℝ) * (2 : ℝ) ^ k
        have hr_ge_2k : (2 : ℝ) ^ k ≤ r := by
          simp only [r]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
        have hM : M ≤ r := le_trans (le_trans (le_max_left _ _) (le_trans hk.le h2k_ge)) hr_ge_2k
        have hR : R₀ ≤ r :=
          le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
            (le_trans hk.le h2k_ge)) hr_ge_2k
        refine ⟨r, hM, ?_⟩
        have hspec := hR₀ r hR
        dsimp only at hspec
        have hfl_ge : 2 ^ k ≤ Nat.floor r :=
          (Nat.le_floor_iff (by positivity)).mpr (by exact_mod_cast hr_ge_2k)
        have hfl_lt : Nat.floor r < 2 ^ (k + 1) := by
          rw [Nat.floor_lt (by positivity)]
          simp only [r, Nat.cast_pow, Nat.cast_ofNat]
          rw [pow_succ]; linarith [show (0 : ℝ) < (2 : ℝ) ^ k by positivity]
        have hfl_ne : Nat.floor r ≠ 0 := by have := Nat.one_le_two_pow (n := k); omega
        have hlog : Nat.log 2 (Nat.floor r) = k := le_antisymm
          (Nat.lt_succ_iff.mp ((Nat.log_lt_iff_lt_pow (by norm_num) hfl_ne).mpr hfl_lt))
          ((Nat.le_log_iff_pow_le (by norm_num) hfl_ne).mpr hfl_ge)
        rw [hlog, show r / (2 : ℝ) ^ k = 4 / 3 by
          simp only [r]; field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity],
          show sec2LimitProfile ε (4 / 3) = U by
            simp only [sec2LimitProfile, U]; field_simp [show 1 + ε ≠ 0 by linarith]; ring] at hspec
        linarith [(abs_lt.mp hspec).1]
      exact Filter.le_limsup_of_frequently_le hfreq (isBoundedUnder_le_ballRatio2 P)
    linarith

end Papers.arxiv_2310_06943
