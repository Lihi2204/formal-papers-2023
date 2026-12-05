module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debamita Ghosh, Manjesh K. Hanawal, Nikola
   Zlatanov, "Learning Optimal Phase-Shifts of Holographic Metasurface Transceivers",
   arXiv:2301.03371 (v1), https://arxiv.org/abs/2301.03371. Original paper copyright (c) 2022
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03371.ConcentrationBound

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.ChiSquared.Basic
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.NoncentralChiSquared.Convolution
import TauCeti.Probability.Distributions.NoncentralChiSquared.Gaussian
import TauCeti.Probability.Distributions.NoncentralChiSquared.Moments

/-!
# Explicit Counterexamples for Source Discrepancies in `arXiv:2301.03371v1`

This module constructs self-contained counterexamples on the canonical HMT channel, estimator,
and probability spaces for the three mathematical discrepancies identified in
`arXiv:2301.03371v1` (see `README.md#formalization-notes`):

1. `Papers.arxiv_2301_03371.erratum1_theorem1_v_mismatch`: in `EstimationStrategy.tex`
   (lines 50–51, unnumbered displays below Eq. (9) of Theorem 1), the candidate-root formulas
   for `α₂^{(1)/(2)}` and `α₂^{(3)/(4)}` print `v` instead of `w` in the numerator; when `v ≠ w`,
   the misprinted formula fails to recover `α₂` even under all Theorem 1 assumptions.
2. `Papers.arxiv_2301_03371.erratum2_corollary1_large_deviation_counterexample`: in
   `Analysis.tex` (lines 215–223) and `Appendix.tex` (lines 73–86, Corollary 1), the sub-Gaussian
   `exp(-n t² / (8(2 + 2a)²))` bound is asserted for all `t > 0` without the linear-tail
   sub-exponential branch `t ≥ (2 + 2a)²`, failing at `n = 1, a = 0, t = 20` for `χ²₂(0)`.
3. `Papers.arxiv_2301_03371.erratum3_theorem2_counterexample`: in `Analysis.tex`
   (lines 29–43, Eq. (27) of Theorem 2), the error-probability bound omits dependence on `λ₁`,
   step sizes `(v, w)`, and initial offsets `|αᵢ - βᵢ⁰|`; when `|α₁ - β₁⁰| > 1 + v` and `P` is
   large, `estimateAxis` remains trapped within `v` of `β₁⁰` with non-negligible probability,
   violating Eq. (27) at `ε = 1`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped NNReal Topology

namespace Papers.arxiv_2301_03371

/-! ### 1. Erratum 1: Numerator `v` vs `w` in Theorem 1 (below Eq. (9)) -/

private lemma int_add_half_ne_zero (m : ℤ) : (m : ℝ) + 1 / 2 ≠ 0 := by
  intro h0
  have h1 : ((2 * m + 1 : ℤ) : ℝ) = ((0 : ℤ) : ℝ) := by push_cast; linarith
  have h2 : 2 * m + 1 = 0 := Int.cast_injective h1
  omega

private lemma abs_sin_int_add_half_mul_pi (m : ℤ) :
    |Real.sin (((m : ℝ) + 1 / 2) * Real.pi)| = 1 := by
  have harg : ((m : ℝ) + 1 / 2) * Real.pi = Real.pi / 2 + (m : ℝ) * Real.pi := by ring
  rw [harg, Real.sin_add_int_mul_pi, abs_mul, Real.sin_pi_div_two, abs_one, mul_one,
    abs_zpow, abs_neg, abs_one, one_zpow]

private lemma abs_sinc_int_add_half_mul_pi (m : ℤ) :
    |Real.sinc (((m : ℝ) + 1 / 2) * Real.pi)| = 1 / (|(m : ℝ) + 1 / 2| * Real.pi) := by
  have harg_ne : ((m : ℝ) + 1 / 2) * Real.pi ≠ 0 :=
    mul_ne_zero (int_add_half_ne_zero m) Real.pi_ne_zero
  rw [Real.sinc_of_ne_zero harg_ne, abs_div, abs_sin_int_add_half_mul_pi,
    abs_mul, abs_of_pos Real.pi_pos]

private lemma abs_sinc_five_quarter_pi :
    |Real.sinc ((5 / 4 : ℝ) * Real.pi)| = 2 * Real.sqrt 2 / (5 * Real.pi) := by
  have hne : (5 / 4 : ℝ) * Real.pi ≠ 0 := by positivity
  have hsin : |Real.sin ((5 / 4 : ℝ) * Real.pi)| = Real.sqrt 2 / 2 := by
    have harg : (5 / 4 : ℝ) * Real.pi = Real.pi / 4 + Real.pi := by ring
    rw [harg, Real.sin_add_pi, abs_neg, Real.sin_pi_div_four, abs_of_pos (by positivity)]
  rw [Real.sinc_of_ne_zero hne, abs_div, hsin, abs_of_pos (by positivity)]
  field_simp [Real.pi_ne_zero]
  norm_num

private lemma abs_sinc_one_quarter_pi :
    |Real.sinc ((1 / 4 : ℝ) * Real.pi)| = 2 * Real.sqrt 2 / (1 * Real.pi) := by
  have hne : (1 / 4 : ℝ) * Real.pi ≠ 0 := by positivity
  have hsin : |Real.sin ((1 / 4 : ℝ) * Real.pi)| = Real.sqrt 2 / 2 := by
    have harg : (1 / 4 : ℝ) * Real.pi = Real.pi / 4 := by ring
    rw [harg, Real.sin_pi_div_four, abs_of_pos (by positivity)]
  rw [Real.sinc_of_ne_zero hne, abs_div, hsin, abs_of_pos (by positivity)]
  field_simp [Real.pi_ne_zero]
  norm_num

private lemma abs_sinc_nine_quarter_pi :
    |Real.sinc ((9 / 4 : ℝ) * Real.pi)| = 2 * Real.sqrt 2 / (9 * Real.pi) := by
  have hne : (9 / 4 : ℝ) * Real.pi ≠ 0 := by positivity
  have hsin : |Real.sin ((9 / 4 : ℝ) * Real.pi)| = Real.sqrt 2 / 2 := by
    have harg : (9 / 4 : ℝ) * Real.pi = Real.pi / 4 + 2 * Real.pi := by ring
    rw [harg, Real.sin_add_two_pi, Real.sin_pi_div_four, abs_of_pos (by positivity)]
  rw [Real.sinc_of_ne_zero hne, abs_div, hsin, abs_of_pos (by positivity)]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- **Erratum 1 (`EstimationStrategy.tex`, lines 50–51, below Eq. (9))**: Under valid Theorem 1
parameters with `v ≠ w`, the misprinted second-axis formula `estimateAxis β₂₀ v ...` (using `v`
instead of `w` in the numerator) returns `5 / 6 ≠ 1 / 2 = α₂`, whereas `estimatePhaseShifts`
(using `w`) recovers `(α₁, α₂)` exactly. -/
theorem erratum1_theorem1_v_mismatch :
    let F : ℝ := 1
    let Lx : ℝ := 3 / 2
    let Ly : ℝ := 5 / 2
    let lam : ℝ := 1
    let d₀ : ℝ := 1
    let P : ℝ := 1
    let σ_sq : ℝ := 1
    let θ : ℝ := Real.pi / 4
    let φ : ℝ := Real.pi / 4
    let α₁ : ℝ := directionCosine₁ θ φ
    let α₂ : ℝ := directionCosine₂ θ φ
    let β₁₀ : ℝ := 0
    let β₂₀ : ℝ := 0
    let v : ℝ := 2 / 3
    let w : ℝ := 2 / 5
    let m : Fin 5 → ℝ := fun k ↦
      let pair := explorationSet β₁₀ β₂₀ v w k
      expectedRSS F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
    (0 < F ∧ 0 < Lx ∧ 0 < Ly ∧ 0 < lam ∧ 0 < d₀ ∧ 0 < P ∧ 0 < σ_sq) ∧
      (v ≠ 0 ∧ w ≠ 0 ∧ |β₁₀ - v| ≤ 1 ∧ |β₁₀ + v| ≤ 1 ∧ |β₂₀ - w| ≤ 1 ∧ |β₂₀ + w| ≤ 1) ∧
      (electricalSize Lx lam * v = ((1 : ℤ) : ℝ) ∧
        electricalSize Ly lam * w = ((1 : ℤ) : ℝ)) ∧
      (∀ k : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (k : ℝ)) ∧
      (∀ k : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (k : ℝ)) ∧
      (α₁ - β₁₀ ≠ v / 2 ∧ α₁ - β₁₀ ≠ -(v / 2) ∧ α₂ - β₂₀ ≠ w / 2 ∧ α₂ - β₂₀ ≠ -(w / 2)) ∧
      estimateAxis β₂₀ v (m 0) (m 3) (m 4) σ_sq = 5 / 6 ∧
      estimateAxis β₂₀ v (m 0) (m 3) (m 4) σ_sq ≠ α₂ ∧
      estimatePhaseShifts β₁₀ β₂₀ v w σ_sq m = (α₁, α₂) := by
  dsimp only
  have hF : (0 : ℝ) < 1 := by norm_num
  have hLx : (0 : ℝ) < 3 / 2 := by norm_num
  have hLy : (0 : ℝ) < 5 / 2 := by norm_num
  have hlam : (0 : ℝ) < 1 := by norm_num
  have hd₀ : (0 : ℝ) < 1 := by norm_num
  have hP : (0 : ℝ) < 1 := by norm_num
  have hσ : (0 : ℝ) < 1 := by norm_num
  have hv : (2 / 3 : ℝ) ≠ 0 := by norm_num
  have hw : (2 / 5 : ℝ) ≠ 0 := by norm_num
  have hv_lo : |(0 : ℝ) - 2 / 3| ≤ 1 := by norm_num
  have hv_hi : |(0 : ℝ) + 2 / 3| ≤ 1 := by norm_num
  have hw_lo : |(0 : ℝ) - 2 / 5| ≤ 1 := by norm_num
  have hw_hi : |(0 : ℝ) + 2 / 5| ≤ 1 := by norm_num
  have hkx : electricalSize (3 / 2) 1 * (2 / 3) = ((1 : ℤ) : ℝ) := by
    rw [electricalSize_def]; norm_num
  have hky : electricalSize (5 / 2) 1 * (2 / 5) = ((1 : ℤ) : ℝ) := by
    rw [electricalSize_def]; norm_num
  have hα₁ : directionCosine₁ (Real.pi / 4) (Real.pi / 4) = 1 / 2 := by
    rw [directionCosine₁_def, Real.sin_pi_div_four, Real.cos_pi_div_four]
    ring_nf
    norm_num
  have hα₂ : directionCosine₂ (Real.pi / 4) (Real.pi / 4) = 1 / 2 := by
    rw [directionCosine₂_def, Real.sin_pi_div_four]
    ring_nf
    norm_num
  have hx_nonint : ∀ k : ℤ,
      electricalSize (3 / 2) 1 * (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0) ≠ (k : ℝ) := by
    intro k hk
    have hval : electricalSize (3 / 2) 1 *
        (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0) = 3 / 4 := by
      rw [electricalSize_def, hα₁]; norm_num
    rw [hval] at hk
    have hk' : (3 : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith
    have hk_int : (3 : ℤ) = 4 * k := Int.cast_injective hk'
    omega
  have hy_nonint : ∀ k : ℤ,
      electricalSize (5 / 2) 1 * (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 0) ≠ (k : ℝ) := by
    intro k hk
    have hval : electricalSize (5 / 2) 1 *
        (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 0) = 5 / 4 := by
      rw [electricalSize_def, hα₂]; norm_num
    rw [hval] at hk
    have hk' : (5 : ℝ) = ((4 * k : ℤ) : ℝ) := by push_cast; linarith
    have hk_int : (5 : ℤ) = 4 * k := Int.cast_injective hk'
    omega
  have hxhalf_pos : directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0 ≠ (2 / 3) / 2 := by
    rw [hα₁]; norm_num
  have hxhalf_neg : directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0 ≠ -((2 / 3) / 2) := by
    rw [hα₁]; norm_num
  have hyhalf_pos : directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 0 ≠ (2 / 5) / 2 := by
    rw [hα₂]; norm_num
  have hyhalf_neg : directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 0 ≠ -((2 / 5) / 2) := by
    rw [hα₂]; norm_num
  set m : Fin 5 → ℝ := fun k ↦
    let pair := explorationSet 0 0 (2 / 3) (2 / 5) k
    expectedRSS 1 (3 / 2) (5 / 2) 1 1
      (directionCosine₁ (Real.pi / 4) (Real.pi / 4))
      (directionCosine₂ (Real.pi / 4) (Real.pi / 4)) 1 1 pair.1 pair.2
  have hxsinc_ne : Real.sinc (electricalSize (3 / 2) 1 * Real.pi *
      (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0)) ≠ 0 := by
    have harg : electricalSize (3 / 2) 1 * Real.pi *
        (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0) = (3 / 4) * Real.pi := by
      rw [electricalSize_def, hα₁]; ring
    rw [harg, Real.sinc_of_ne_zero (by positivity)]
    refine div_ne_zero ?_ (by positivity)
    have h34 : (3 / 4 : ℝ) * Real.pi = Real.pi - Real.pi / 4 := by ring
    rw [h34, Real.sin_pi_sub, Real.sin_pi_div_four]
    positivity
  have hysinc0 : |Real.sinc (electricalSize (5 / 2) 1 * Real.pi *
      (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 0))| = 2 * Real.sqrt 2 / (5 * Real.pi) := by
    have harg : electricalSize (5 / 2) 1 * Real.pi *
        (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 0) = (5 / 4 : ℝ) * Real.pi := by
      rw [electricalSize_def, hα₂]; ring
    rw [harg, abs_sinc_five_quarter_pi]
  have hysinc3 : |Real.sinc (electricalSize (5 / 2) 1 * Real.pi *
      (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - clampUnit (0 + 2 / 5)))| =
      2 * Real.sqrt 2 / (1 * Real.pi) := by
    rw [clampUnit_eq_self hw_hi]
    have harg : electricalSize (5 / 2) 1 * Real.pi *
        (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - (0 + 2 / 5)) = (1 / 4 : ℝ) * Real.pi := by
      rw [electricalSize_def, hα₂]; ring
    rw [harg, abs_sinc_one_quarter_pi]
  have hysinc4 : |Real.sinc (electricalSize (5 / 2) 1 * Real.pi *
      (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - clampUnit (0 - 2 / 5)))| =
      2 * Real.sqrt 2 / (9 * Real.pi) := by
    rw [clampUnit_eq_self hw_lo]
    have harg : electricalSize (5 / 2) 1 * Real.pi *
        (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - (0 - 2 / 5)) = (9 / 4 : ℝ) * Real.pi := by
      rw [electricalSize_def, hα₂]; ring
    rw [harg, abs_sinc_nine_quarter_pi]
  have hpref_ne : (Real.sqrt 1 * 1 * ((3 / 2) * (5 / 2)) / (4 * Real.pi * 1)) ^ 2 *
      Real.sinc (electricalSize (3 / 2) 1 * Real.pi *
        (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0)) ^ 2 ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero 2 ?_) (pow_ne_zero 2 hxsinc_ne)
    positivity
  have hm0_sub : m 0 - 1 =
      ((Real.sqrt 1 * 1 * ((3 / 2) * (5 / 2)) / (4 * Real.pi * 1)) ^ 2 *
        Real.sinc (electricalSize (3 / 2) 1 * Real.pi *
          (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0)) ^ 2) *
      (2 * Real.sqrt 2 / (5 * Real.pi)) ^ 2 := by
    dsimp [m]
    rw [expectedRSS_def, norm_farFieldChannel_eq hF hLx hLy hlam hd₀, add_sub_cancel_right]
    simp only [one_mul, mul_pow, sq_abs]
    rw [← sq_abs (Real.sinc (electricalSize (5 / 2) 1 * Real.pi *
      (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - 0))), hysinc0]
  have hm3_sub : m 3 - 1 =
      ((Real.sqrt 1 * 1 * ((3 / 2) * (5 / 2)) / (4 * Real.pi * 1)) ^ 2 *
        Real.sinc (electricalSize (3 / 2) 1 * Real.pi *
          (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0)) ^ 2) *
      (2 * Real.sqrt 2 / (1 * Real.pi)) ^ 2 := by
    dsimp [m]
    rw [expectedRSS_def, norm_farFieldChannel_eq hF hLx hLy hlam hd₀, add_sub_cancel_right]
    simp only [one_mul, mul_pow, sq_abs]
    rw [← sq_abs (Real.sinc (electricalSize (5 / 2) 1 * Real.pi *
      (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - clampUnit (0 + 2 / 5)))), hysinc3]
    ring
  have hm4_sub : m 4 - 1 =
      ((Real.sqrt 1 * 1 * ((3 / 2) * (5 / 2)) / (4 * Real.pi * 1)) ^ 2 *
        Real.sinc (electricalSize (3 / 2) 1 * Real.pi *
          (directionCosine₁ (Real.pi / 4) (Real.pi / 4) - 0)) ^ 2) *
      (2 * Real.sqrt 2 / (9 * Real.pi)) ^ 2 := by
    dsimp [m]
    rw [expectedRSS_def, norm_farFieldChannel_eq hF hLx hLy hlam hd₀, add_sub_cancel_right]
    simp only [one_mul, mul_pow, sq_abs]
    rw [← sq_abs (Real.sinc (electricalSize (5 / 2) 1 * Real.pi *
      (directionCosine₂ (Real.pi / 4) (Real.pi / 4) - clampUnit (0 - 2 / 5)))), hysinc4]
  have hr_plus : candidateRatio (m 0) (m 3) 1 = 1 / 5 := by
    rw [candidateRatio_def, hm0_sub, hm3_sub, mul_div_mul_left _ _ hpref_ne]
    have hdiv :
        |(2 * Real.sqrt 2 / (5 * Real.pi)) ^ 2 / (2 * Real.sqrt 2 / (1 * Real.pi)) ^ 2| =
          (1 / 5 : ℝ) ^ 2 := by
      have heq :
          (2 * Real.sqrt 2 / (5 * Real.pi)) ^ 2 / (2 * Real.sqrt 2 / (1 * Real.pi)) ^ 2 =
            (1 / 5 : ℝ) ^ 2 := by
        field_simp [Real.pi_ne_zero]
      rw [heq, abs_of_nonneg (sq_nonneg _)]
    rw [hdiv, Real.sqrt_sq (by norm_num)]
  have hr_minus : candidateRatio (m 0) (m 4) 1 = 9 / 5 := by
    rw [candidateRatio_def, hm0_sub, hm4_sub, mul_div_mul_left _ _ hpref_ne]
    have hdiv :
        |(2 * Real.sqrt 2 / (5 * Real.pi)) ^ 2 / (2 * Real.sqrt 2 / (9 * Real.pi)) ^ 2| =
          (9 / 5 : ℝ) ^ 2 := by
      have heq :
          (2 * Real.sqrt 2 / (5 * Real.pi)) ^ 2 / (2 * Real.sqrt 2 / (9 * Real.pi)) ^ 2 =
            (9 / 5 : ℝ) ^ 2 := by
        field_simp [Real.pi_ne_zero]
      rw [heq, abs_of_nonneg (sq_nonneg _)]
    rw [hdiv, Real.sqrt_sq (by norm_num)]
  have hmisprint : estimateAxis 0 (2 / 3) (m 0) (m 3) (m 4) 1 = 5 / 6 := by
    rw [estimateAxis_def, candidateRootPlus₁_def, candidateRootPlus₂_def,
      candidateRootMinus₁_def, candidateRootMinus₂_def, hr_plus, hr_minus]
    have ha1 : (0 : ℝ) + (2 / 3) / (1 + 1 / 5) = 5 / 9 := by norm_num
    have ha2 : (0 : ℝ) + (2 / 3) / (1 - 1 / 5) = 5 / 6 := by norm_num
    have ha3 : (0 : ℝ) - (2 / 3) / (1 + 9 / 5) = -5 / 21 := by norm_num
    have ha4 : (0 : ℝ) - (2 / 3) / (1 - 9 / 5) = 5 / 6 := by norm_num
    rw [ha1, ha2, ha3, ha4]
    exact selectClosestMidpoint_of_eq_two_four rfl (by norm_num)
  refine ⟨⟨hF, hLx, hLy, hlam, hd₀, hP, hσ⟩,
    ⟨hv, hw, hv_lo, hv_hi, hw_lo, hw_hi⟩, ⟨hkx, hky⟩,
    hx_nonint, hy_nonint, ⟨hxhalf_pos, hxhalf_neg, hyhalf_pos, hyhalf_neg⟩,
    hmisprint, ?_, ?_⟩
  · rw [hmisprint, hα₂]
    norm_num
  · exact thm_actualmeansestimate hF hLx hLy hlam hd₀ hP hv hw hv_lo hv_hi hw_lo hw_hi
      hkx hky hx_nonint hy_nonint hxhalf_pos hxhalf_neg hyhalf_pos hyhalf_neg

/-! ### 2. Erratum 2: Missing sub-exponential linear-tail regime in Corollary 1 -/

/-- **Erratum 2 (`Analysis.tex`, lines 215–223; `Appendix.tex`, lines 73–86, Corollary 1)**:
For `n = 1`, `a = 0`, `X₀ ~ χ²₂(0)` (`IsSubexponential (X 0) (2 * (2 + 2 * a)) 4 μ` with mean
`2 + a`), and large deviation `t = 20 > (2 + 2a)² = 4`, the quadratic-exponent bound
`2 exp(-n t² / (8(2 + 2a)²)) = 2 exp(-25 / 2)` is strictly smaller than the true tail
probability `ℙ(|X₀ - 2| ≥ 20) ≥ exp(-11)`. -/
theorem erratum2_corollary1_large_deviation_counterexample :
    let n : ℕ := 1
    let a : ℝ := 0
    let μ : Measure ℝ := TauCeti.Probability.noncentralChiSquaredMeasure 2 0
    let X : Fin n → ℝ → ℝ := fun _ x ↦ x
    let t : ℝ := 20
    IsProbabilityMeasure μ ∧
      0 ≤ a ∧ 1 ≤ n ∧ 0 < t ∧
      iIndepFun X μ ∧
      (∀ k : Fin n, IsSubexponential (X k) (2 * (2 + 2 * a)) 4 μ) ∧
      (∀ k : Fin n, μ[X k] = 2 + a) ∧
      2 * Real.exp (-((n : ℝ) * t ^ 2) / (8 * (2 + 2 * a) ^ 2)) <
        μ.real {ω | t ≤ |(1 / (n : ℝ)) * ∑ k : Fin n, (X k ω - (2 + a))|} := by
  dsimp only
  set μ : Measure ℝ := TauCeti.Probability.noncentralChiSquaredMeasure 2 0
  set X : Fin 1 → ℝ → ℝ := fun _ x ↦ x
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure (by norm_num) 0
  have hindep : iIndepFun X μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets _
    rcases Finset.eq_empty_or_nonempty S with rfl | ⟨k, hk⟩
    · simp
    · have hS : S = {0} := by
        ext j
        fin_cases j
        fin_cases k
        simpa using hk
      subst hS
      simp
  have hlaw0 : HasLaw (X 0) (TauCeti.Probability.noncentralChiSquaredMeasure 2 ⟨0, le_rfl⟩) μ :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hsub : ∀ k : Fin 1, IsSubexponential (X k) (2 * (2 + 2 * (0 : ℝ))) 4 μ := by
    intro k
    fin_cases k
    exact lem_XSubExp (by norm_num : (1 : ℝ) ≤ 2) le_rfl hlaw0
  have hmean : ∀ k : Fin 1, μ[X k] = 2 + (0 : ℝ) := by
    intro k
    fin_cases k
    exact TauCeti.Probability.integral_of_hasLaw_noncentralChiSquaredMeasure (by norm_num) hlaw0
  have hμ_exp : μ = expMeasure (1 / 2) := by
    dsimp [μ]
    rw [TauCeti.Probability.noncentralChiSquaredMeasure_zero_noncentrality,
      TauCeti.Probability.chiSquaredMeasure_two]
  have hsub_set : Ioi (22 : ℝ) ⊆
      {ω | (20 : ℝ) ≤ |(1 / ((1 : ℕ) : ℝ)) * ∑ k : Fin 1, (X k ω - (2 + 0))|} := by
    intro x hx
    simp only [mem_Ioi, mem_ofPred_eq, Fin.sum_univ_one] at hx ⊢
    dsimp [X]
    have hval : (1 / ((1 : ℕ) : ℝ)) * (x - (2 + 0)) = x - 2 := by norm_num
    rw [hval, abs_of_pos (by linarith)]
    linarith
  have htail_ge : Real.exp (-11) ≤
      μ.real {ω | (20 : ℝ) ≤ |(1 / ((1 : ℕ) : ℝ)) * ∑ k : Fin 1, (X k ω - (2 + 0))|} := by
    calc
      Real.exp (-11) = (expMeasure (1 / 2)).real (Ioi (22 : ℝ)) := by
        rw [TauCeti.Probability.measureReal_Ioi_expMeasure (by norm_num),
          ite_eq_left (by norm_num)]
        norm_num
      _ = μ.real (Ioi (22 : ℝ)) := by rw [hμ_exp]
      _ ≤ μ.real {ω | (20 : ℝ) ≤ |(1 / ((1 : ℕ) : ℝ)) * ∑ k : Fin 1, (X k ω - (2 + 0))|} :=
          measureReal_mono hsub_set
  have hexp_lt :
      2 * Real.exp (-(((1 : ℕ) : ℝ) * (20 : ℝ) ^ 2) / (8 * (2 + 2 * (0 : ℝ)) ^ 2)) <
        Real.exp (-11) := by
    have hrhs_eq :
        -(((1 : ℕ) : ℝ) * (20 : ℝ) ^ 2) / (8 * (2 + 2 * (0 : ℝ)) ^ 2) = -(25 / 2 : ℝ) := by
      norm_num
    rw [hrhs_eq]
    have htwo_lt : (2 : ℝ) < Real.exp (3 / 2) := by
      linarith [Real.add_one_le_exp (3 / 2 : ℝ)]
    calc
      2 * Real.exp (-(25 / 2 : ℝ)) < Real.exp (3 / 2) * Real.exp (-(25 / 2 : ℝ)) :=
        mul_lt_mul_of_pos_right htwo_lt (Real.exp_pos _)
      _ = Real.exp (-11) := by
        rw [← Real.exp_add]
        norm_num
  exact ⟨hprob, le_rfl, le_rfl, by norm_num, hindep, hsub, hmean, hexp_lt.trans_le htail_ge⟩

/-! ### 3. Erratum 3: Omission of `(λ₁, v, w, |αᵢ - βᵢ⁰|)` in Theorem 2, Eq. (27) -/

private lemma abs_selectClosestMidpoint_sub_lt_of_gt_one {β₀ step r₁ r₂ : ℝ}
    (hstep : 0 < step) (hr₁ : 1 < r₁) (hr₂ : 1 < r₂) :
    let a₁ := β₀ + step / (1 + r₁)
    let a₂ := β₀ + step / (1 - r₁)
    let a₃ := β₀ - step / (1 + r₂)
    let a₄ := β₀ - step / (1 - r₂)
    |selectClosestMidpoint a₁ a₂ a₃ a₄ - β₀| < step := by
  dsimp only
  set a₁ := β₀ + step / (1 + r₁)
  set a₂ := β₀ + step / (1 - r₁)
  set a₃ := β₀ - step / (1 + r₂)
  set a₄ := β₀ - step / (1 - r₂)
  have hd1 : 0 < step / (1 + r₁) := div_pos hstep (by linarith)
  have hd1_lt : step / (1 + r₁) < step / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith
  have hd3 : 0 < step / (1 + r₂) := div_pos hstep (by linarith)
  have hd3_lt : step / (1 + r₂) < step / 2 := by
    rw [div_lt_div_iff₀ (by linarith) two_pos]
    nlinarith
  have ha2_lt : a₂ < β₀ := by
    dsimp [a₂]
    have hneg : step / (1 - r₁) < 0 := div_neg_of_pos_of_neg hstep (by linarith)
    linarith
  have ha4_gt : β₀ < a₄ := by
    dsimp [a₄]
    have hneg : step / (1 - r₂) < 0 := div_neg_of_pos_of_neg hstep (by linarith)
    linarith
  have h13_dist : |a₁ - a₃| < step := by
    have hdiff : a₁ - a₃ = step / (1 + r₁) + step / (1 + r₂) := by
      dsimp [a₁, a₃]; ring
    rw [hdiff, abs_of_pos (by linarith)]
    linarith
  rw [selectClosestMidpoint_def]
  set p₁ := pickCloserPair (a₁, a₃) (a₁, a₄)
  set p₂ := pickCloserPair (a₂, a₃) (a₂, a₄)
  set best := pickCloserPair p₁ p₂
  have hp₁ : (p₁ = (a₁, a₃) ∨ p₁ = (a₁, a₄)) ∧ |p₁.1 - p₁.2| ≤ |a₁ - a₃| := by
    dsimp [p₁]
    rw [pickCloserPair_def]
    split_ifs with h
    · exact ⟨Or.inl rfl, le_rfl⟩
    · exact ⟨Or.inr rfl, (not_le.mp h).le⟩
  have hp₂ : p₂ = (a₂, a₃) ∨ p₂ = (a₂, a₄) := by
    dsimp [p₂]
    rw [pickCloserPair_def]
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hbest : (best = (a₁, a₃) ∨ best = (a₁, a₄) ∨ best = (a₂, a₃) ∨ best = (a₂, a₄)) ∧
      |best.1 - best.2| ≤ |a₁ - a₃| := by
    dsimp [best]
    rw [pickCloserPair_def]
    split_ifs with h
    · exact ⟨hp₁.1.elim Or.inl (Or.inr ∘ Or.inl), hp₁.2⟩
    · exact ⟨hp₂.elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr),
        (not_le.mp h).le.trans hp₁.2⟩
  have hbest_lt : |best.1 - best.2| < step := hbest.2.trans_lt h13_dist
  rcases hbest.1 with h | h | h | h
  · rw [h]
    dsimp only [a₁, a₃]
    rw [abs_lt]
    constructor <;> linarith
  · rw [h] at hbest_lt ⊢
    dsimp only at hbest_lt ⊢
    have hdiff_lt : a₄ - a₁ < step := by linarith [(abs_lt.mp hbest_lt).1]
    have ha1_gt : β₀ < a₁ := by dsimp [a₁]; linarith
    have ha1_lt : a₁ < β₀ + step / 2 := by dsimp [a₁]; linarith
    rw [abs_lt]
    constructor <;> linarith
  · rw [h] at hbest_lt ⊢
    dsimp only at hbest_lt ⊢
    have hdiff_lt : a₃ - a₂ < step := by linarith [(abs_lt.mp hbest_lt).1]
    have ha3_lt : a₃ < β₀ := by dsimp [a₃]; linarith
    have ha3_gt : β₀ - step / 2 < a₃ := by dsimp [a₃]; linarith
    rw [abs_lt]
    constructor <;> linarith
  · rw [h] at hbest_lt ⊢
    dsimp only at hbest_lt ⊢
    have hdiff_lt : a₄ - a₂ < step := by linarith [(abs_lt.mp hbest_lt).1]
    rw [abs_lt]
    constructor <;> linarith

private lemma abs_estimateAxis_sub_lt_of_gt {β₀ step m₀ m_plus m_minus σ_sq : ℝ}
    (hstep : 0 < step) (hm1_lo : σ_sq < m_plus) (hm1_hi : m_plus < m₀)
    (hm2_lo : σ_sq < m_minus) (hm2_hi : m_minus < m₀) :
    |estimateAxis β₀ step m₀ m_plus m_minus σ_sq - β₀| < step := by
  have hr₁ : 1 < candidateRatio m₀ m_plus σ_sq := by
    rw [candidateRatio_def]
    have hgt : 1 < |(m₀ - σ_sq) / (m_plus - σ_sq)| := by
      rw [abs_of_pos (div_pos (by linarith) (by linarith)), one_lt_div (by linarith)]
      linarith
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt |(m₀ - σ_sq) / (m_plus - σ_sq)| := Real.sqrt_lt_sqrt zero_le_one hgt
  have hr₂ : 1 < candidateRatio m₀ m_minus σ_sq := by
    rw [candidateRatio_def]
    have hgt : 1 < |(m₀ - σ_sq) / (m_minus - σ_sq)| := by
      rw [abs_of_pos (div_pos (by linarith) (by linarith)), one_lt_div (by linarith)]
      linarith
    calc
      (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt |(m₀ - σ_sq) / (m_minus - σ_sq)| := Real.sqrt_lt_sqrt zero_le_one hgt
  rw [estimateAxis_def, candidateRootPlus₁_def, candidateRootPlus₂_def,
    candidateRootMinus₁_def, candidateRootMinus₂_def]
  exact abs_selectClosestMidpoint_sub_lt_of_gt_one hstep hr₁ hr₂

private lemma one_sixth_le_gaussianPDFReal_zero_one_one :
    (1 / 6 : ℝ) ≤ gaussianPDFReal 0 1 1 := by
  rw [gaussianPDFReal_def]
  have hpi : 2 * Real.pi * ((1 : ℝ≥0) : ℝ) < 9 := by
    have := Real.pi_lt_four
    norm_num
    linarith
  have hsqrt_lt : Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) < 3 := by
    calc
      Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)) < Real.sqrt 9 :=
        Real.sqrt_lt_sqrt (by positivity) hpi
      _ = Real.sqrt (3 ^ 2) := by norm_num
      _ = 3 := Real.sqrt_sq (by norm_num)
  have hinv_ge : (1 / 3 : ℝ) ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ := by
    rw [one_div]
    exact inv_anti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt.le
  have hexp_ge : (1 / 2 : ℝ) ≤ Real.exp (-(1 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) := by
    have harg : -(1 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ)) = -1 / 2 := by norm_num
    rw [harg]
    linarith [Real.add_one_le_exp (-1 / 2 : ℝ)]
  calc
    (1 / 6 : ℝ) = (1 / 3) * (1 / 2) := by norm_num
    _ ≤ (Real.sqrt (2 * Real.pi * ((1 : ℝ≥0) : ℝ)))⁻¹ *
        Real.exp (-(1 - 0) ^ 2 / (2 * ((1 : ℝ≥0) : ℝ))) :=
      mul_le_mul hinv_ge hexp_ge (by norm_num) (by positivity)

private lemma gaussianReal_zero_one_Ioo_half_one_ge :
    (1 / 12 : ℝ) ≤ (gaussianReal 0 1).real (Ioo (1 / 2) 1) := by
  have hpdf_1 := one_sixth_le_gaussianPDFReal_zero_one_one
  have hint_ge :
      (1 / 12 : ℝ) ≤ ∫ x in Ioo (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x := by
    calc
      (1 / 12 : ℝ) ≤ gaussianPDFReal 0 1 1 * (1 / 2) := by linarith
      _ = gaussianPDFReal 0 1 1 * volume.real (Ioo (1 / 2 : ℝ) 1) := by
          rw [Real.volume_real_Ioo_of_le (by norm_num)]
          norm_num
      _ ≤ ∫ x in Ioo (1 / 2 : ℝ) 1, gaussianPDFReal 0 1 x := by
          refine setIntegral_ge_of_const_le_real measurableSet_Ioo measure_Ioo_lt_top.ne
            (fun x hx ↦ ?_) (integrable_gaussianPDFReal 0 1).integrableOn
          have hx_pos : x ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith [hx.1]
          have h1_pos : (1 : ℝ) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; norm_num
          exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 hx_pos h1_pos hx.2.le
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  exact hint_ge

private lemma gaussianReal_zero_one_Ioo_neg_one_neg_half_ge :
    (1 / 12 : ℝ) ≤ (gaussianReal 0 1).real (Ioo (-1) (-1 / 2)) := by
  have hpdf_1 := one_sixth_le_gaussianPDFReal_zero_one_one
  have hint_ge :
      (1 / 12 : ℝ) ≤ ∫ x in Ioo (-1 : ℝ) (-1 / 2), gaussianPDFReal 0 1 x := by
    calc
      (1 / 12 : ℝ) ≤ gaussianPDFReal 0 1 1 * (1 / 2) := by linarith
      _ = gaussianPDFReal 0 1 1 * volume.real (Ioo (-1 : ℝ) (-1 / 2)) := by
          rw [Real.volume_real_Ioo_of_le (by norm_num)]
          norm_num
      _ ≤ ∫ x in Ioo (-1 : ℝ) (-1 / 2), gaussianPDFReal 0 1 x := by
          refine setIntegral_ge_of_const_le_real measurableSet_Ioo measure_Ioo_lt_top.ne
            (fun x hx ↦ ?_) (integrable_gaussianPDFReal 0 1).integrableOn
          rw [← TauCeti.Probability.gaussianPDFReal_zero_neg 1 x]
          have hx_pos : -x ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; linarith [hx.2]
          have h1_pos : (1 : ℝ) ∈ Ici (0 : ℝ) := by simp only [mem_Ici]; norm_num
          exact TauCeti.Probability.antitoneOn_gaussianPDFReal 0 1 hx_pos h1_pos
            (by linarith [hx.1])
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero,
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioo fun x _ ↦
      gaussianPDFReal_nonneg 0 1 x)]
  exact hint_ge

private lemma iIndepFun_grouped {Ω Idx : Type*} [MeasurableSpace Ω] [Countable Idx]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : ℕ} {Z : Idx → Ω → ℝ}
    (hZ : iIndepFun Z μ) (hZ_meas : ∀ idx : Idx, Measurable (Z idx))
    (grp : Fin m → Set Idx)
    (hdisj : ∀ k₁ k₂ : Fin m, k₁ ≠ k₂ → Disjoint (grp k₁) (grp k₂))
    (g : (k : Fin m) → (grp k → ℝ) → ℝ)
    (hg : ∀ k : Fin m, Measurable (g k)) :
    iIndepFun (fun k : Fin m ↦ fun ω : Ω ↦ g k (fun idx : grp k ↦ Z idx.1 ω)) μ := by
  classical
  set Y : Fin m → Ω → ℝ := fun k ω ↦ g k (fun idx : grp k ↦ Z idx.1 ω)
  have hY_meas : ∀ k : Fin m, AEMeasurable (Y k) μ := fun k ↦
    (hg k).comp_aemeasurable (AEMeasurable.of_eval fun idx ↦ (hZ_meas idx.1).aemeasurable)
  rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
  intro S sets hsets
  induction S using Finset.induction_on with
  | empty => simp
  | @insert k S hk ih =>
    let A : Set Idx := grp k
    let B : Set Idx := ⋃ j ∈ S, grp j
    have hAB : Disjoint A B := by
      rw [Set.disjoint_left]
      intro idx hpA hpB
      simp only [B, Set.mem_iUnion] at hpB
      obtain ⟨j, hjS, hpj⟩ := hpB
      have hkj : k ≠ j := fun h ↦ hk (h ▸ hjS)
      exact Set.disjoint_left.mp (hdisj k j hkj) hpA hpj
    have hind_set := hZ.indepFun_set A B hAB hZ_meas
    have hmem_B : ∀ (j : S) (idx : grp j.1), idx.1 ∈ B := by
      intro j idx
      simp only [B, Set.mem_iUnion]
      exact ⟨j.1, j.2, idx.2⟩
    let φ : (A → ℝ) → ℝ := fun u ↦ g k u
    let ψ : (B → ℝ) → (S → ℝ) :=
      fun u j ↦ g j.1 (fun idx : grp j.1 ↦ u ⟨idx.1, hmem_B j idx⟩)
    have hφ : Measurable φ := hg k
    have hψ : Measurable ψ :=
      Measurable.of_eval fun j ↦
        (hg j.1).comp (Measurable.of_eval fun idx ↦ measurable_pi_apply _)
    have hind_Y : IndepFun (Y k) (fun ω (j : S) ↦ Y j.1 ω) μ := hind_set.comp hφ hψ
    let T : Set (S → ℝ) := Set.univ.pi (fun j : S ↦ sets j.1)
    have hT_meas : MeasurableSet T :=
      MeasurableSet.univ_pi fun j ↦ hsets j.1 (Finset.mem_insert_of_mem j.2)
    have hSk_meas : MeasurableSet (sets k) := hsets k (Finset.mem_insert_self k S)
    have hpre_T : (fun ω (j : S) ↦ Y j.1 ω) ⁻¹' T = ⋂ j ∈ S, Y j ⁻¹' sets j := by
      ext ω
      simp only [T, mem_preimage, mem_univ_pi, mem_iInter, Subtype.forall]
    have hpre_inter :
        (Y k ⁻¹' sets k) ∩ ((fun ω (j : S) ↦ Y j.1 ω) ⁻¹' T) =
          ⋂ j ∈ insert k S, Y j ⁻¹' sets j := by
      rw [hpre_T]
      ext ω
      simp only [mem_inter_iff, mem_preimage, mem_iInter, Finset.mem_insert, forall_eq_or_imp]
    rw [← hpre_inter, hind_Y.measure_inter_preimage_eq_mul (sets k) T hSk_meas hT_meas, hpre_T,
      ih (fun j hj ↦ hsets j (Finset.mem_insert_of_mem hj)), Finset.prod_insert hk]

private noncomputable def compFactor (n : ℕ) : Measure (ℝ × ℝ) :=
  (gaussianReal 0 1).prod (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (n : ℝ) - 1) 0)

private noncomputable def compMeasure (n : ℕ) : Measure (Fin 3 → ℝ × ℝ) :=
  Measure.pi (fun _ : Fin 3 ↦ compFactor n)

private lemma isProbabilityMeasure_compFactor {n : ℕ} (hn : 1 ≤ n) :
    IsProbabilityMeasure (compFactor n) := by
  have hdeg : 0 ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  dsimp [compFactor]
  have hprob_g := ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have hprob_c := TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hdeg 0
  infer_instance

private lemma hasLaw_compFactor_sum {n : ℕ} (hn : 1 ≤ n) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasLaw (fun p : ℝ × ℝ ↦ (Real.sqrt ((n : ℝ) * lam) + p.1) ^ 2 + p.2)
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (n : ℝ))
        ⟨(n : ℝ) * lam, by positivity⟩) (compFactor n) := by
  have hdeg : 0 ≤ 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
    linarith
  have hprob_g : IsProbabilityMeasure (gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have hprob_c : IsProbabilityMeasure
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (n : ℝ) - 1) 0) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hdeg 0
  have hfst : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 1) (compFactor n) := by
    refine ⟨measurable_fst.aemeasurable, ?_⟩
    dsimp [compFactor]
    rw [← Measure.fst, Measure.fst_prod]
  have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ)
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * (n : ℝ) - 1) 0) (compFactor n) := by
    refine ⟨measurable_snd.aemeasurable, ?_⟩
    dsimp [compFactor]
    rw [← Measure.snd, Measure.snd_prod]
  set c : ℝ := Real.sqrt ((n : ℝ) * lam)
  have hshift : HasLaw (fun p : ℝ × ℝ ↦ c + p.1) (gaussianReal c 1) (compFactor n) := by
    have hmap : HasLaw (fun x : ℝ ↦ x + c) (gaussianReal c 1) (gaussianReal 0 1) := by
      refine ⟨by fun_prop, ?_⟩
      rw [gaussianReal_map_add_const, zero_add]
    have hcomp := hmap.fun_comp hfst
    convert hcomp using 1
    funext p
    ring
  have hsq : HasLaw (fun p : ℝ × ℝ ↦ (c + p.1) ^ 2)
      (TauCeti.Probability.noncentralChiSquaredMeasure 1 (‖c‖₊ ^ 2)) (compFactor n) :=
    (HasLaw.mk (by fun_prop) (TauCeti.Probability.gaussianReal_map_sq_noncentral c)).fun_comp hshift
  have hind_fst_snd : IndepFun (Prod.fst : ℝ × ℝ → ℝ) (Prod.snd : ℝ × ℝ → ℝ) (compFactor n) := by
    dsimp [compFactor]
    exact indepFun_prod₀ aemeasurable_id aemeasurable_id
  have hind_sq : IndepFun (fun p : ℝ × ℝ ↦ (c + p.1) ^ 2) (Prod.snd : ℝ × ℝ → ℝ) (compFactor n) :=
    hind_fst_snd.comp (φ := fun x : ℝ ↦ (c + x) ^ 2) (ψ := id) (by fun_prop) measurable_id
  have hsum := hind_sq.hasLaw_add_noncentralChiSquaredMeasure hsq hsnd zero_le_one hdeg
  have hdeg_eq : (1 : ℝ) + (2 * (n : ℝ) - 1) = 2 * (n : ℝ) := by ring
  have hnc_eq : ‖c‖₊ ^ 2 + (0 : ℝ≥0) = ⟨(n : ℝ) * lam, by positivity⟩ := by
    apply Subtype.ext
    change ((‖c‖₊ ^ 2 + (0 : ℝ≥0) : ℝ≥0) : ℝ) = (n : ℝ) * lam
    rw [NNReal.coe_add, NNReal.coe_zero, add_zero, NNReal.coe_pow, coe_nnNorm,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (by positivity)]
  rwa [hdeg_eq, hnc_eq] at hsum

private def idx3to5 (k : Fin 3) : Fin 5 := ⟨k.1, by omega⟩

@[simp] private lemma idx3to5_zero : idx3to5 0 = 0 := rfl
@[simp] private lemma idx3to5_one : idx3to5 1 = 1 := rfl
@[simp] private lemma idx3to5_two : idx3to5 2 = 2 := rfl

private noncomputable def ceLam (k : Fin 5) : ℝ :=
  let pair := explorationSet (-999999999 / 2000000000) (-999999 / 2000000)
    (1 / 1000000000) (1 / 1000000) k
  noncentralityParam 1 (10 ^ 9) (10 ^ 6) 1 1
    (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
    (256 * 10 ^ 12) 2 pair.1 pair.2

private noncomputable def cePilotY (k : Fin 3) (ω : PilotSampleSpace 1024) : ℝ :=
  ∑ i : Fin 1024, (2 / (2 : ℝ)) *
    pilotRSS 1 (10 ^ 9) (10 ^ 6) 1 1
      (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
      (256 * 10 ^ 12) (-999999999 / 2000000000) (-999999 / 2000000)
      (1 / 1000000000) (1 / 1000000) (idx3to5 k) i ω

private noncomputable def ceCompY (k : Fin 3) (ω' : Fin 3 → ℝ × ℝ) : ℝ :=
  (Real.sqrt (((1024 : ℕ) : ℝ) * ceLam (idx3to5 k)) + (ω' k).1) ^ 2 + (ω' k).2

private lemma ce_norm_formula (β₁ β₂ : ℝ) (mx my : ℤ)
    (hx : electricalSize (10 ^ 9) 1 * (directionCosine₁ (Real.pi / 2) 0 - β₁) =
      (mx : ℝ) + 1 / 2)
    (hy : electricalSize (10 ^ 6) 1 * (directionCosine₂ (Real.pi / 2) 0 - β₂) =
      (my : ℝ) + 1 / 2) :
    ‖farFieldChannel 1 (10 ^ 9) (10 ^ 6) 1 1
      (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0) β₁ β₂‖ =
      10 ^ 15 / (4 * Real.pi ^ 3 * |(mx : ℝ) + 1 / 2| * |(my : ℝ) + 1 / 2|) := by
  rw [norm_farFieldChannel_eq (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
  have hax : electricalSize (10 ^ 9) 1 * Real.pi *
      (directionCosine₁ (Real.pi / 2) 0 - β₁) = ((mx : ℝ) + 1 / 2) * Real.pi := by
    calc
      electricalSize (10 ^ 9) 1 * Real.pi * (directionCosine₁ (Real.pi / 2) 0 - β₁)
        = (electricalSize (10 ^ 9) 1 * (directionCosine₁ (Real.pi / 2) 0 - β₁)) * Real.pi := by
            ring
      _ = ((mx : ℝ) + 1 / 2) * Real.pi := by rw [hx]
  have hay : electricalSize (10 ^ 6) 1 * Real.pi *
      (directionCosine₂ (Real.pi / 2) 0 - β₂) = ((my : ℝ) + 1 / 2) * Real.pi := by
    calc
      electricalSize (10 ^ 6) 1 * Real.pi * (directionCosine₂ (Real.pi / 2) 0 - β₂)
        = (electricalSize (10 ^ 6) 1 * (directionCosine₂ (Real.pi / 2) 0 - β₂)) * Real.pi := by
            ring
      _ = ((my : ℝ) + 1 / 2) * Real.pi := by rw [hy]
  rw [hax, hay, abs_sinc_int_add_half_mul_pi, abs_sinc_int_add_half_mul_pi, Real.sqrt_one]
  have hmx_ne : |(mx : ℝ) + 1 / 2| ≠ 0 := abs_ne_zero.mpr (int_add_half_ne_zero mx)
  have hmy_ne : |(my : ℝ) + 1 / 2| ≠ 0 := abs_ne_zero.mpr (int_add_half_ne_zero my)
  field_simp [Real.pi_ne_zero, hmx_ne, hmy_ne]

private lemma ceLam_bounds :
    (∀ k : Fin 5, 9 * 10 ^ 8 ≤ ceLam k) ∧
      ceLam 0 ≤ 16 * 10 ^ 10 ∧
      ceLam 1 = (2999999999 / 2999999997 : ℝ) ^ 2 * ceLam 0 ∧
      ceLam 2 ≤ ceLam 0 := by
  have hα₁ : directionCosine₁ (Real.pi / 2) 0 = 1 := by
    rw [directionCosine₁_def, Real.sin_pi_div_two, Real.cos_zero, mul_one]
  have hα₂ : directionCosine₂ (Real.pi / 2) 0 = 0 := by
    rw [directionCosine₂_def, Real.sin_zero, mul_zero]
  have hv_lo : |-999999999 / 2000000000 - (1 / 1000000000 : ℝ)| ≤ 1 := by norm_num
  have hv_hi : |-999999999 / 2000000000 + (1 / 1000000000 : ℝ)| ≤ 1 := by norm_num
  have hw_lo : |-999999 / 2000000 - (1 / 1000000 : ℝ)| ≤ 1 := by norm_num
  have hw_hi : |-999999 / 2000000 + (1 / 1000000 : ℝ)| ≤ 1 := by norm_num
  have hpi3_lt : Real.pi ^ 3 < 64 := by
    have := Real.pi_lt_four
    have := Real.pi_pos
    nlinarith [sq_nonneg Real.pi]
  have hpi3_gt : (27 : ℝ) ≤ Real.pi ^ 3 := by
    have := Real.pi_gt_three
    nlinarith [sq_nonneg Real.pi]
  have h_norm_ge (k : Fin 5) :
      (1 / 512 : ℝ) ≤
        let pair := explorationSet (-999999999 / 2000000000) (-999999 / 2000000)
          (1 / 1000000000) (1 / 1000000) k
        ‖farFieldChannel 1 (10 ^ 9) (10 ^ 6) 1 1
          (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0) pair.1 pair.2‖ := by
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by
      fin_cases k <;> simp
    rcases hk with rfl | rfl | rfl | rfl | rfl
    · rw [explorationSet_zero]
      rw [ce_norm_formula _ _ 1499999999 499999
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
      have habs1 : |((1499999999 : ℤ) : ℝ) + 1 / 2| = 2999999999 / 2 := by norm_num
      have habs2 : |((499999 : ℤ) : ℝ) + 1 / 2| = 999999 / 2 := by norm_num
      rw [habs1, habs2, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [explorationSet_one, clampUnit_eq_self hv_hi]
      rw [ce_norm_formula _ _ 1499999998 499999
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
      have habs1 : |((1499999998 : ℤ) : ℝ) + 1 / 2| = 2999999997 / 2 := by norm_num
      have habs2 : |((499999 : ℤ) : ℝ) + 1 / 2| = 999999 / 2 := by norm_num
      rw [habs1, habs2, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [explorationSet_two, clampUnit_eq_self hv_lo]
      rw [ce_norm_formula _ _ 1500000000 499999
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
      have habs1 : |((1500000000 : ℤ) : ℝ) + 1 / 2| = 3000000001 / 2 := by norm_num
      have habs2 : |((499999 : ℤ) : ℝ) + 1 / 2| = 999999 / 2 := by norm_num
      rw [habs1, habs2, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [explorationSet_three, clampUnit_eq_self hw_hi]
      rw [ce_norm_formula _ _ 1499999999 499998
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
      have habs1 : |((1499999999 : ℤ) : ℝ) + 1 / 2| = 2999999999 / 2 := by norm_num
      have habs2 : |((499998 : ℤ) : ℝ) + 1 / 2| = 999997 / 2 := by norm_num
      rw [habs1, habs2, le_div_iff₀ (by positivity)]
      nlinarith
    · rw [explorationSet_four, clampUnit_eq_self hw_lo]
      rw [ce_norm_formula _ _ 1499999999 500000
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
      have habs1 : |((1499999999 : ℤ) : ℝ) + 1 / 2| = 2999999999 / 2 := by norm_num
      have habs2 : |((500000 : ℤ) : ℝ) + 1 / 2| = 1000001 / 2 := by norm_num
      rw [habs1, habs2, le_div_iff₀ (by positivity)]
      nlinarith
  have hge : ∀ k : Fin 5, 9 * 10 ^ 8 ≤ ceLam k := by
    intro k
    dsimp [ceLam]
    rw [noncentralityParam_eq_mul_norm_sq (by norm_num)]
    have hsq := pow_le_pow_left₀ (by norm_num) (h_norm_ge k) 2
    nlinarith
  have h0_le : ceLam 0 ≤ 16 * 10 ^ 10 := by
    dsimp [ceLam]
    rw [noncentralityParam_eq_mul_norm_sq (by norm_num), ce_norm_formula _ _ 1499999999 499999
      (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
    have habs1 : |((1499999999 : ℤ) : ℝ) + 1 / 2| = 2999999999 / 2 := by norm_num
    have habs2 : |((499999 : ℤ) : ℝ) + 1 / 2| = 999999 / 2 := by norm_num
    rw [habs1, habs2]
    have hnorm_le :
        10 ^ 15 / (4 * Real.pi ^ 3 * (2999999999 / 2) * (999999 / 2)) ≤ 1 / 40 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_le 2
    nlinarith
  have h1_eq : ceLam 1 = (2999999999 / 2999999997 : ℝ) ^ 2 * ceLam 0 := by
    dsimp [ceLam]
    rw [noncentralityParam_eq_mul_norm_sq (by norm_num),
      noncentralityParam_eq_mul_norm_sq (by norm_num),
      clampUnit_eq_self hv_hi,
      ce_norm_formula _ _ 1499999998 499999
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num),
      ce_norm_formula _ _ 1499999999 499999
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
    have habs0 : |((1499999999 : ℤ) : ℝ) + 1 / 2| = 2999999999 / 2 := by norm_num
    have habs1 : |((1499999998 : ℤ) : ℝ) + 1 / 2| = 2999999997 / 2 := by norm_num
    have habs2 : |((499999 : ℤ) : ℝ) + 1 / 2| = 999999 / 2 := by norm_num
    rw [habs0, habs1, habs2]
    field_simp [Real.pi_ne_zero]
  have h2_le : ceLam 2 ≤ ceLam 0 := by
    dsimp [ceLam]
    rw [noncentralityParam_eq_mul_norm_sq (by norm_num),
      noncentralityParam_eq_mul_norm_sq (by norm_num),
      clampUnit_eq_self hv_lo,
      ce_norm_formula _ _ 1500000000 499999
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num),
      ce_norm_formula _ _ 1499999999 499999
        (by rw [electricalSize_def, hα₁]; norm_num) (by rw [electricalSize_def, hα₂]; norm_num)]
    have habs0 : |((1499999999 : ℤ) : ℝ) + 1 / 2| = 2999999999 / 2 := by norm_num
    have habs2x : |((1500000000 : ℤ) : ℝ) + 1 / 2| = 3000000001 / 2 := by norm_num
    have habs2y : |((499999 : ℤ) : ℝ) + 1 / 2| = 999999 / 2 := by norm_num
    rw [habs0, habs2x, habs2y]
    have hnorm_le :
        10 ^ 15 / (4 * Real.pi ^ 3 * (3000000001 / 2) * (999999 / 2)) ≤
          10 ^ 15 / (4 * Real.pi ^ 3 * (2999999999 / 2) * (999999 / 2)) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      nlinarith [pow_pos Real.pi_pos 3]
    have hsq := pow_le_pow_left₀ (by positivity) hnorm_le 2
    nlinarith
  exact ⟨hge, h0_le, h1_eq, h2_le⟩

private lemma ce_rhs_lt :
    4 * (∑ i : Fin 4, Real.exp (-(((1024 : ℕ) : ℝ) / 32) *
      (1 * ceLam i.succ / (1 + ceLam i.succ)) ^ 2)) < 1 / 4000 := by
  have hlam_ge := ceLam_bounds.1
  have hterm_le : ∀ i : Fin 4,
      Real.exp (-(((1024 : ℕ) : ℝ) / 32) * (1 * ceLam i.succ / (1 + ceLam i.succ)) ^ 2) ≤
        Real.exp (-16) := by
    intro i
    apply Real.exp_le_exp.mpr
    have hl : 9 * 10 ^ 8 ≤ ceLam i.succ := hlam_ge i.succ
    have hfrac : (4 / 5 : ℝ) ≤ ceLam i.succ / (1 + ceLam i.succ) := by
      rw [div_le_div_iff₀ (by norm_num) (by linarith)]
      linarith
    have hsq : (1 / 2 : ℝ) ≤ (ceLam i.succ / (1 + ceLam i.succ)) ^ 2 := by
      nlinarith
    rw [one_mul]
    norm_num
    linarith
  have hsum_le :
      (∑ i : Fin 4, Real.exp (-(((1024 : ℕ) : ℝ) / 32) *
        (1 * ceLam i.succ / (1 + ceLam i.succ)) ^ 2)) ≤ 4 * Real.exp (-16) := by
    calc
      (∑ i : Fin 4, Real.exp (-(((1024 : ℕ) : ℝ) / 32) *
        (1 * ceLam i.succ / (1 + ceLam i.succ)) ^ 2))
        ≤ ∑ _i : Fin 4, Real.exp (-16) := Finset.sum_le_sum fun i _ ↦ hterm_le i
      _ = 4 * Real.exp (-16) := by simp
  have hexp16 : Real.exp (-16) ≤ 1 / 65536 := by
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have he16 : (65536 : ℝ) ≤ Real.exp 16 := by
      have hpow : (2 : ℝ) ^ 16 ≤ (Real.exp 1) ^ 16 := pow_le_pow_left₀ (by norm_num) he1 16
      rw [← Real.exp_nat_mul] at hpow
      norm_num at hpow
      exact hpow
    rw [Real.exp_neg, inv_eq_one_div]
    exact div_le_div_of_nonneg_left zero_le_one (by norm_num) he16
  linarith

private noncomputable abbrev cePilotMeas : Measure (PilotSampleSpace 1024) :=
  pilotNoiseMeasure 1024 (σ_sq := 2) (by norm_num)

private def ceGrp (k : Fin 3) : Set (PilotNoiseIdx 1024) :=
  {idx | idx.1 = idx3to5 k}

private lemma mem_ceGrp (k : Fin 3) (i : Fin 1024) (b : Bool) :
    (idx3to5 k, i, b) ∈ ceGrp k := rfl

private def ceSlotGrp (k : Fin 3) (i : Fin 1024) : Set (PilotNoiseIdx 1024) :=
  {(idx3to5 k, i, false), (idx3to5 k, i, true)}

private lemma cePilotY_hasLaw (k : Fin 3) :
    HasLaw (cePilotY k)
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ((1024 : ℕ) : ℝ))
        ⟨((1024 : ℕ) : ℝ) * ceLam (idx3to5 k),
          mul_nonneg (Nat.cast_nonneg _) (noncentralityParam_nonneg (by norm_num))⟩)
      cePilotMeas := by
  set ν_var : ℝ≥0 := ⟨(2 : ℝ) / 2, by norm_num⟩
  have hprob_idx : ∀ _ : PilotNoiseIdx 1024, IsProbabilityMeasure (gaussianReal 0 ν_var) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ν_var
  have hindep_all :
      iIndepFun (fun idx : PilotNoiseIdx 1024 ↦ fun ω : PilotSampleSpace 1024 ↦ ω idx)
        cePilotMeas :=
    @iIndepFun_pi (PilotNoiseIdx 1024) inferInstance (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      _ hprob_idx (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (fun _ ↦ id)
      (fun _ ↦ measurable_id.aemeasurable)
  have hn₁ : ∀ i : Fin 1024, HasLaw (pilotNoiseRe (n := 1024) (idx3to5 k) i)
      (gaussianReal 0 ⟨(2 : ℝ) / 2, div_nonneg (by norm_num) zero_le_two⟩) cePilotMeas := by
    intro i
    have hmp := @measurePreserving_eval (PilotNoiseIdx 1024) (fun _ ↦ ℝ) inferInstance
      (fun _ ↦ inferInstance)
      (fun _ ↦ gaussianReal 0 ⟨(2 : ℝ) / 2, div_nonneg (by norm_num) zero_le_two⟩)
      hprob_idx (idx3to5 k, i, false)
    exact ⟨(measurable_pi_apply _).aemeasurable, hmp.map_eq⟩
  have hn₂ : ∀ i : Fin 1024, HasLaw (pilotNoiseIm (n := 1024) (idx3to5 k) i)
      (gaussianReal 0 ⟨(2 : ℝ) / 2, div_nonneg (by norm_num) zero_le_two⟩) cePilotMeas := by
    intro i
    have hmp := @measurePreserving_eval (PilotNoiseIdx 1024) (fun _ ↦ ℝ) inferInstance
      (fun _ ↦ inferInstance)
      (fun _ ↦ gaussianReal 0 ⟨(2 : ℝ) / 2, div_nonneg (by norm_num) zero_le_two⟩)
      hprob_idx (idx3to5 k, i, true)
    exact ⟨(measurable_pi_apply _).aemeasurable, hmp.map_eq⟩
  set pair := explorationSet (-999999999 / 2000000000) (-999999 / 2000000)
    (1 / 1000000000) (1 / 1000000) (idx3to5 k)
  set lam_nn : ℝ≥0 := noncentralityParamNN 1 (10 ^ 9) (10 ^ 6) 1 1
    (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
    (256 * 10 ^ 12) (by norm_num : (0 : ℝ) ≤ 2) pair.1 pair.2
  set X : Fin 1024 → PilotSampleSpace 1024 → ℝ := fun i ω ↦
    (2 / (2 : ℝ)) * receivedSignalSq 1 (10 ^ 9) (10 ^ 6) 1 1
      (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
      (256 * 10 ^ 12) pair.1 pair.2
      ((pilotNoiseRe (n := 1024) (idx3to5 k) i ω : ℂ) +
       (pilotNoiseIm (n := 1024) (idx3to5 k) i ω : ℂ) * Complex.I)
  have hX_law : ∀ i : Fin 1024,
      HasLaw (X i) (TauCeti.Probability.noncentralChiSquaredMeasure 2 lam_nn) cePilotMeas := by
    intro i
    have hind_pair : IndepFun (pilotNoiseRe (n := 1024) (idx3to5 k) i)
        (pilotNoiseIm (n := 1024) (idx3to5 k) i) cePilotMeas :=
      hindep_all.indepFun (i := (idx3to5 k, i, false)) (j := (idx3to5 k, i, true)) (by simp)
    exact lem_chi_dist_single (by norm_num : (0 : ℝ) ≤ 256 * 10 ^ 12)
      (by norm_num : (0 : ℝ) < 2) (hn₁ i) (hn₂ i) hind_pair
  have hdisj_slot : ∀ i₁ i₂ : Fin 1024, i₁ ≠ i₂ →
      Disjoint (ceSlotGrp k i₁) (ceSlotGrp k i₂) := by
    intro i₁ i₂ hne
    rw [Set.disjoint_left]
    intro idx h1 h2
    simp only [ceSlotGrp, Set.mem_insert_iff, Set.mem_singleton_iff] at h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with h2 | h2 <;> cases h2 <;> exact hne rfl
  let g_slot : (i : Fin 1024) → (ceSlotGrp k i → ℝ) → ℝ := fun i u ↦
    (2 / (2 : ℝ)) * receivedSignalSq 1 (10 ^ 9) (10 ^ 6) 1 1
      (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
      (256 * 10 ^ 12) pair.1 pair.2
      ((u ⟨(idx3to5 k, i, false), by simp [ceSlotGrp]⟩ : ℂ) +
       (u ⟨(idx3to5 k, i, true), by simp [ceSlotGrp]⟩ : ℂ) * Complex.I)
  have hg_slot : ∀ i : Fin 1024, Measurable (g_slot i) := by
    intro i
    simp only [g_slot, receivedSignalSq_def, receivedSignal_def]
    fun_prop
  have hX_indep : iIndepFun X cePilotMeas :=
    iIndepFun_grouped hindep_all (fun idx ↦ measurable_pi_apply idx)
      (ceSlotGrp k) hdisj_slot g_slot hg_slot
  have hsum := lem_chi_dist_sum hX_indep hX_law
  have hnc_eq : (1024 : ℕ) • lam_nn =
      ⟨((1024 : ℕ) : ℝ) * ceLam (idx3to5 k),
        mul_nonneg (Nat.cast_nonneg _) (noncentralityParam_nonneg (by norm_num))⟩ := by
    apply Subtype.ext
    simp [nsmul_eq_mul, lam_nn, ceLam, pair]
  rw [hnc_eq] at hsum
  exact hsum

private lemma cePilotY_iIndepFun :
    iIndepFun cePilotY cePilotMeas := by
  set ν_var : ℝ≥0 := ⟨(2 : ℝ) / 2, by norm_num⟩
  have hprob_idx : ∀ _ : PilotNoiseIdx 1024, IsProbabilityMeasure (gaussianReal 0 ν_var) :=
    fun _ ↦ ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 ν_var
  have hindep_all :
      iIndepFun (fun idx : PilotNoiseIdx 1024 ↦ fun ω : PilotSampleSpace 1024 ↦ ω idx)
        cePilotMeas :=
    @iIndepFun_pi (PilotNoiseIdx 1024) inferInstance (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
      _ hprob_idx (fun _ ↦ ℝ) (fun _ ↦ inferInstance) (fun _ ↦ id)
      (fun _ ↦ measurable_id.aemeasurable)
  have hdisj : ∀ k₁ k₂ : Fin 3, k₁ ≠ k₂ → Disjoint (ceGrp k₁) (ceGrp k₂) := by
    intro k₁ k₂ hne
    rw [Set.disjoint_left]
    intro idx h1 h2
    have h1' : idx.1 = idx3to5 k₁ := h1
    have h2' : idx.1 = idx3to5 k₂ := h2
    have hval : (idx3to5 k₁).1 = (idx3to5 k₂).1 := congrArg Fin.val (h1'.symm.trans h2')
    exact hne (Fin.ext hval)
  let g : (k : Fin 3) → (ceGrp k → ℝ) → ℝ := fun k u ↦
    ∑ i : Fin 1024,
      let pair := explorationSet (-999999999 / 2000000000) (-999999 / 2000000)
        (1 / 1000000000) (1 / 1000000) (idx3to5 k)
      (2 / (2 : ℝ)) * receivedSignalSq 1 (10 ^ 9) (10 ^ 6) 1 1
        (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
        (256 * 10 ^ 12) pair.1 pair.2
        ((u ⟨(idx3to5 k, i, false), mem_ceGrp k i false⟩ : ℂ) +
         (u ⟨(idx3to5 k, i, true), mem_ceGrp k i true⟩ : ℂ) * Complex.I)
  have hg : ∀ k : Fin 3, Measurable (g k) := by
    intro k
    refine Finset.measurable_sum _ fun i _ ↦ ?_
    simp only [receivedSignalSq_def, receivedSignal_def]
    fun_prop
  exact iIndepFun_grouped hindep_all (fun idx ↦ measurable_pi_apply idx) ceGrp hdisj g hg

private lemma ceCompY_hasLaw (k : Fin 3) :
    HasLaw (ceCompY k)
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ((1024 : ℕ) : ℝ))
        ⟨((1024 : ℕ) : ℝ) * ceLam (idx3to5 k),
          mul_nonneg (Nat.cast_nonneg _) (noncentralityParam_nonneg (by norm_num))⟩)
      (compMeasure 1024) := by
  have hprob3 : ∀ _ : Fin 3, IsProbabilityMeasure (compFactor 1024) :=
    fun _ ↦ isProbabilityMeasure_compFactor (by norm_num)
  have hmp := @measurePreserving_eval (Fin 3) (fun _ ↦ ℝ × ℝ) inferInstance
    (fun _ ↦ inferInstance) (fun _ ↦ compFactor 1024) hprob3 k
  have heval : HasLaw (fun ω' : Fin 3 → ℝ × ℝ ↦ ω' k) (compFactor 1024) (compMeasure 1024) :=
    ⟨(measurable_pi_apply k).aemeasurable, hmp.map_eq⟩
  exact (hasLaw_compFactor_sum (by norm_num : 1 ≤ 1024)
    (noncentralityParam_nonneg (by norm_num))).fun_comp heval

private lemma ceCompY_iIndepFun :
    iIndepFun ceCompY (compMeasure 1024) := by
  have hprob3 : ∀ _ : Fin 3, IsProbabilityMeasure (compFactor 1024) :=
    fun _ ↦ isProbabilityMeasure_compFactor (by norm_num)
  exact @iIndepFun_pi (Fin 3) inferInstance (fun _ ↦ ℝ × ℝ) (fun _ ↦ inferInstance)
    _ hprob3 (fun _ ↦ ℝ) (fun _ ↦ inferInstance)
    (fun k p ↦ (Real.sqrt (((1024 : ℕ) : ℝ) * ceLam (idx3to5 k)) + p.1) ^ 2 + p.2)
    (fun k ↦ by fun_prop)

private lemma ce_map_eq :
    cePilotMeas.map (fun ω k ↦ cePilotY k ω) =
      (compMeasure 1024).map (fun ω' k ↦ ceCompY k ω') := by
  rw [iIndepFun.map_fun_eq_pi_map (fun k ↦ (cePilotY_hasLaw k).aemeasurable) cePilotY_iIndepFun,
    iIndepFun.map_fun_eq_pi_map (fun k ↦ (ceCompY_hasLaw k).aemeasurable) ceCompY_iIndepFun]
  congr 1
  funext k
  rw [(cePilotY_hasLaw k).map_eq, (ceCompY_hasLaw k).map_eq]

private lemma ce_preimage_subset :
    let B : Set (Fin 3 → ℝ) := {v | v 1 < v 0 ∧ 2048 < v 1 ∧ v 2 < v 0 ∧ 2048 < v 2}
    (fun ω k ↦ cePilotY k ω) ⁻¹' B ⊆
      {ω | (1 : ℝ) ≤
        ((pilotTwoStageEstimate 1 (10 ^ 9) (10 ^ 6) 1 1
          (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
          (256 * 10 ^ 12) 2 (-999999999 / 2000000000) (-999999 / 2000000)
          (1 / 1000000000) (1 / 1000000) 1024 ω).1 - directionCosine₁ (Real.pi / 2) 0) ^ 2 +
        ((pilotTwoStageEstimate 1 (10 ^ 9) (10 ^ 6) 1 1
          (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
          (256 * 10 ^ 12) 2 (-999999999 / 2000000000) (-999999 / 2000000)
          (1 / 1000000000) (1 / 1000000) 1024 ω).2 - directionCosine₂ (Real.pi / 2) 0) ^ 2} := by
  dsimp only
  intro ω hω
  simp only [mem_preimage, mem_ofPred_eq] at hω ⊢
  rcases hω with ⟨h10, h1_gt, h20, h2_gt⟩
  have hα₁ : directionCosine₁ (Real.pi / 2) 0 = 1 := by
    rw [directionCosine₁_def, Real.sin_pi_div_two, Real.cos_zero, mul_one]
  set r_mat : Fin 5 → Fin 1024 → ℝ := fun k i ↦
    pilotRSS 1 (10 ^ 9) (10 ^ 6) 1 1
      (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
      (256 * 10 ^ 12) (-999999999 / 2000000000) (-999999 / 2000000)
      (1 / 1000000000) (1 / 1000000) k i ω
  have hY_emp (k : Fin 3) : cePilotY k ω = 1024 * empiricalMeanRSS r_mat (idx3to5 k) := by
    dsimp [cePilotY, r_mat]
    rw [empiricalMeanRSS_def]
    have h1 : (2 / (2 : ℝ)) = 1 := by norm_num
    simp_rw [h1, one_mul, Nat.cast_ofNat]
    field_simp
  have hY0 : cePilotY 0 ω = 1024 * empiricalMeanRSS r_mat 0 := hY_emp 0
  have hY1 : cePilotY 1 ω = 1024 * empiricalMeanRSS r_mat 1 := hY_emp 1
  have hY2 : cePilotY 2 ω = 1024 * empiricalMeanRSS r_mat 2 := hY_emp 2
  rw [hY1] at h1_gt h10
  rw [hY0] at h10 h20
  rw [hY2] at h2_gt h20
  have hm1_lo : 2 < empiricalMeanRSS r_mat 1 := by linarith
  have hm1_hi : empiricalMeanRSS r_mat 1 < empiricalMeanRSS r_mat 0 := by linarith
  have hm2_lo : 2 < empiricalMeanRSS r_mat 2 := by linarith
  have hm2_hi : empiricalMeanRSS r_mat 2 < empiricalMeanRSS r_mat 0 := by linarith
  set est₁ : ℝ := (pilotTwoStageEstimate 1 (10 ^ 9) (10 ^ 6) 1 1
    (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
    (256 * 10 ^ 12) 2 (-999999999 / 2000000000) (-999999 / 2000000)
    (1 / 1000000000) (1 / 1000000) 1024 ω).1
  have htrap : |est₁ - (-999999999 / 2000000000)| < 1 / 1000000000 := by
    dsimp [est₁]
    rw [pilotTwoStageEstimate_def, twoStagePhaseShiftEstimate_def, estimatePhaseShifts_def]
    exact abs_estimateAxis_sub_lt_of_gt (by norm_num) hm1_lo hm1_hi hm2_lo hm2_hi
  have hdist : 1 < |est₁ - directionCosine₁ (Real.pi / 2) 0| := by
    have hup := (abs_lt.mp htrap).2
    have hneg : est₁ - directionCosine₁ (Real.pi / 2) 0 < -1 := by linarith [hα₁]
    rw [abs_of_neg (by linarith)]
    linarith
  have hsq1 : (1 : ℝ) ≤ (est₁ - directionCosine₁ (Real.pi / 2) 0) ^ 2 := by
    nlinarith [sq_abs (est₁ - directionCosine₁ (Real.pi / 2) 0)]
  change (1 : ℝ) ≤ (est₁ - directionCosine₁ (Real.pi / 2) 0) ^ 2 +
    ((pilotTwoStageEstimate 1 (10 ^ 9) (10 ^ 6) 1 1
      (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
      (256 * 10 ^ 12) 2 (-999999999 / 2000000000) (-999999 / 2000000)
      (1 / 1000000000) (1 / 1000000) 1024 ω).2 - directionCosine₂ (Real.pi / 2) 0) ^ 2
  linarith [sq_nonneg ((pilotTwoStageEstimate 1 (10 ^ 9) (10 ^ 6) 1 1
    (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
    (256 * 10 ^ 12) 2 (-999999999 / 2000000000) (-999999 / 2000000)
    (1 / 1000000000) (1 / 1000000) 1024 ω).2 - directionCosine₂ (Real.pi / 2) 0)]

private lemma ceCompY_good_prob_ge :
    let B : Set (Fin 3 → ℝ) := {v | v 1 < v 0 ∧ 2048 < v 1 ∧ v 2 < v 0 ∧ 2048 < v 2}
    (1 / 2000 : ℝ) ≤ (compMeasure 1024).real ((fun ω' k ↦ ceCompY k ω') ⁻¹' B) := by
  dsimp only
  obtain ⟨hlam_ge, hlam0_le, hlam1_eq, hlam2_le⟩ := ceLam_bounds
  have hcomp_factor_prob : IsProbabilityMeasure (compFactor 1024) :=
    isProbabilityMeasure_compFactor (by norm_num)
  have : IsProbabilityMeasure (compMeasure 1024) :=
    @Measure.pi.instIsProbabilityMeasure (Fin 3) (fun _ ↦ ℝ × ℝ)
      inferInstance (fun _ ↦ inferInstance) _ (fun _ ↦ hcomp_factor_prob)
  have hdeg_pos : (0 : ℝ) ≤ 2 * ((1024 : ℕ) : ℝ) - 1 := by norm_num
  have hprob_g : IsProbabilityMeasure (gaussianReal 0 1) :=
    ProbabilityTheory.instIsProbabilityMeasureGaussianReal 0 1
  have hprob_c : IsProbabilityMeasure
      (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ((1024 : ℕ) : ℝ) - 1) 0) :=
    TauCeti.Probability.isProbabilityMeasure_noncentralChiSquaredMeasure hdeg_pos 0
  let S_Z : Fin 3 → Set (ℝ × ℝ)
    | 0 => Ioo (1 / 2) 1 ×ˢ univ
    | 1 => Ioo (-1) (-1 / 2) ×ˢ univ
    | 2 => Ioo (-1) (-1 / 2) ×ˢ univ
  let A_Z : Set (Fin 3 → ℝ × ℝ) := univ.pi S_Z
  let A_W : Fin 3 → Set (Fin 3 → ℝ × ℝ) := fun k ↦
    {ω' | 20000 ≤ |(ω' k).2 - 2047|}
  have hgood_sub :
      A_Z \ (A_W 0 ∪ (A_W 1 ∪ A_W 2)) ⊆
        (fun ω' k ↦ ceCompY k ω') ⁻¹' {v | v 1 < v 0 ∧ 2048 < v 1 ∧ v 2 < v 0 ∧ 2048 < v 2} := by
    intro ω' ⟨hZ, hnotW⟩
    simp only [A_Z, mem_univ_pi] at hZ
    simp only [mem_union, A_W, mem_ofPred_eq, not_or, not_le] at hnotW
    rcases hnotW with ⟨hW0, hW1, hW2⟩
    have hZ0 : (ω' 0).1 ∈ Ioo (1 / 2) 1 := (hZ 0).1
    have hZ1 : (ω' 1).1 ∈ Ioo (-1) (-1 / 2) := (hZ 1).1
    have hZ2 : (ω' 2).1 ∈ Ioo (-1) (-1 / 2) := (hZ 2).1
    have hW0_lo : 2047 - 20000 < (ω' 0).2 := by linarith [(abs_lt.mp hW0).1]
    have hW0_hi : (ω' 0).2 < 2047 + 20000 := by linarith [(abs_lt.mp hW0).2]
    have hW1_lo : 2047 - 20000 < (ω' 1).2 := by linarith [(abs_lt.mp hW1).1]
    have hW1_hi : (ω' 1).2 < 2047 + 20000 := by linarith [(abs_lt.mp hW1).2]
    have hW2_lo : 2047 - 20000 < (ω' 2).2 := by linarith [(abs_lt.mp hW2).1]
    have hW2_hi : (ω' 2).2 < 2047 + 20000 := by linarith [(abs_lt.mp hW2).2]
    set c0 := Real.sqrt (1024 * ceLam 0)
    set c1 := Real.sqrt (1024 * ceLam 1)
    set c2 := Real.sqrt (1024 * ceLam 2)
    have hc0_ge : 900000 ≤ c0 := by
      have hsq : (900000 : ℝ) ^ 2 ≤ 1024 * ceLam 0 := by
        have := hlam_ge 0; norm_num; linarith
      calc
        (900000 : ℝ) = Real.sqrt ((900000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ c0 := Real.sqrt_le_sqrt hsq
    have hc1_ge : 900000 ≤ c1 := by
      have hsq : (900000 : ℝ) ^ 2 ≤ 1024 * ceLam 1 := by
        have := hlam_ge 1; norm_num; linarith
      calc
        (900000 : ℝ) = Real.sqrt ((900000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ c1 := Real.sqrt_le_sqrt hsq
    have hc2_ge : 900000 ≤ c2 := by
      have hsq : (900000 : ℝ) ^ 2 ≤ 1024 * ceLam 2 := by
        have := hlam_ge 2; norm_num; linarith
      calc
        (900000 : ℝ) = Real.sqrt ((900000 : ℝ) ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ c2 := Real.sqrt_le_sqrt hsq
    have hc0_sq : c0 ^ 2 = 1024 * ceLam 0 :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (noncentralityParam_nonneg (by norm_num)))
    have hc1_sq : c1 ^ 2 = 1024 * ceLam 1 :=
      Real.sq_sqrt (mul_nonneg (by norm_num) (noncentralityParam_nonneg (by norm_num)))
    have hlam1_diff : 1024 * ceLam 1 - 1024 * ceLam 0 ≤ 410000 := by
      rw [hlam1_eq]
      have hdiff_eq :
          1024 * ((2999999999 / 2999999997 : ℝ) ^ 2 * ceLam 0) - 1024 * ceLam 0 =
            (12287999991808 / 8999999982000000009 : ℝ) * ceLam 0 := by ring
      have hcoeff : (12287999991808 / 8999999982000000009 : ℝ) ≤ 1 / 500000 := by norm_num
      have h0_nn : 0 ≤ ceLam 0 := noncentralityParam_nonneg (by norm_num)
      rw [hdiff_eq]
      norm_num at hlam0_le ⊢
      nlinarith
    have hc2_le_c0 : c2 ≤ c0 :=
      Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hlam2_le (by norm_num))
    simp only [mem_preimage, mem_ofPred_eq, ceCompY, idx3to5_zero, idx3to5_one, idx3to5_two]
    norm_num only
    have h_s1_lt_s0 : (c1 + (ω' 1).1) ^ 2 + (ω' 1).2 < (c0 + (ω' 0).1) ^ 2 + (ω' 0).2 := by
      have hpos1 : 0 < c1 + (ω' 1).1 := by linarith [hZ1.1]
      have hlt1 : c1 + (ω' 1).1 < c1 - 1 / 2 := by linarith [hZ1.2]
      have hsq1_lt : (c1 + (ω' 1).1) ^ 2 < (c1 - 1 / 2) ^ 2 :=
        pow_lt_pow_left₀ hlt1 hpos1.le (by norm_num)
      have hgt0 : c0 + 1 / 2 < c0 + (ω' 0).1 := by linarith [hZ0.1]
      have hsq0_gt : (c0 + 1 / 2) ^ 2 < (c0 + (ω' 0).1) ^ 2 :=
        pow_lt_pow_left₀ hgt0 (by linarith) (by norm_num)
      nlinarith [hc0_sq, hc1_sq]
    have h_s2_lt_s0 : (c2 + (ω' 2).1) ^ 2 + (ω' 2).2 < (c0 + (ω' 0).1) ^ 2 + (ω' 0).2 := by
      have hpos2 : 0 < c2 + (ω' 2).1 := by linarith [hZ2.1]
      have hlt2 : c2 + (ω' 2).1 < c0 - 1 / 2 := by linarith [hZ2.2]
      have hsq2_lt : (c2 + (ω' 2).1) ^ 2 < (c0 - 1 / 2) ^ 2 :=
        pow_lt_pow_left₀ hlt2 hpos2.le (by norm_num)
      have hgt0 : c0 + 1 / 2 < c0 + (ω' 0).1 := by linarith [hZ0.1]
      have hsq0_gt : (c0 + 1 / 2) ^ 2 < (c0 + (ω' 0).1) ^ 2 :=
        pow_lt_pow_left₀ hgt0 (by linarith) (by norm_num)
      nlinarith
    have h_s1_gt : 2048 < (c1 + (ω' 1).1) ^ 2 + (ω' 1).2 := by
      have : (800000 : ℝ) < c1 + (ω' 1).1 := by linarith [hZ1.1]
      nlinarith
    have h_s2_gt : 2048 < (c2 + (ω' 2).1) ^ 2 + (ω' 2).2 := by
      have : (800000 : ℝ) < c2 + (ω' 2).1 := by linarith [hZ2.1]
      nlinarith
    exact ⟨h_s1_lt_s0, h_s1_gt, h_s2_lt_s0, h_s2_gt⟩
  have hAZ_ge : (1 / 1728 : ℝ) ≤ (compMeasure 1024).real A_Z := by
    have hsigma : ∀ _ : Fin 3, SigmaFinite (compFactor 1024) := fun _ ↦ inferInstance
    have hpi : compMeasure 1024 A_Z = ∏ k : Fin 3, compFactor 1024 (S_Z k) := by
      dsimp [compMeasure, A_Z]
      exact @Measure.pi_pi (Fin 3) (fun _ ↦ ℝ × ℝ) inferInstance
        (fun _ ↦ inferInstance) (fun _ ↦ compFactor 1024) hsigma S_Z
    have hreal :
        (compMeasure 1024).real A_Z = ∏ k : Fin 3, (compFactor 1024).real (S_Z k) := by
      simp only [measureReal_def, hpi]
      exact ENNReal.toReal_prod Finset.univ (fun k ↦ compFactor 1024 (S_Z k))
    rw [hreal, Fin.prod_univ_three]
    have h0 : (compFactor 1024).real (S_Z 0) = (gaussianReal 0 1).real (Ioo (1 / 2) 1) := by
      dsimp [S_Z, compFactor]
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    have h1 : (compFactor 1024).real (S_Z 1) = (gaussianReal 0 1).real (Ioo (-1) (-1 / 2)) := by
      dsimp [S_Z, compFactor]
      rw [measureReal_def, Measure.prod_prod, measure_univ, mul_one, ← measureReal_def]
    rw [h0, h1]
    have hg0 := gaussianReal_zero_one_Ioo_half_one_ge
    have hg1 := gaussianReal_zero_one_Ioo_neg_one_neg_half_ge
    have hp0 : 0 ≤ (gaussianReal 0 1).real (Ioo (1 / 2) 1) := measureReal_nonneg
    have hq0 : 0 ≤ (gaussianReal 0 1).real (Ioo (-1) (-1 / 2)) := measureReal_nonneg
    have hpq :
        (1 / 144 : ℝ) ≤
          (gaussianReal 0 1).real (Ioo (1 / 2) 1) *
            (gaussianReal 0 1).real (Ioo (-1) (-1 / 2)) := by nlinarith
    nlinarith
  have hAW_le (k : Fin 3) : (compMeasure 1024).real (A_W k) ≤ 4094 / 20000 ^ 2 := by
    have hprob3 : ∀ _ : Fin 3, IsProbabilityMeasure (compFactor 1024) := fun _ ↦ hcomp_factor_prob
    have hmp := @measurePreserving_eval (Fin 3) (fun _ ↦ ℝ × ℝ) inferInstance
      (fun _ ↦ inferInstance) (fun _ ↦ compFactor 1024) hprob3 k
    have heval : HasLaw (fun ω' : Fin 3 → ℝ × ℝ ↦ ω' k) (compFactor 1024) (compMeasure 1024) :=
      ⟨(measurable_pi_apply k).aemeasurable, hmp.map_eq⟩
    have hsnd : HasLaw (Prod.snd : ℝ × ℝ → ℝ)
        (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ((1024 : ℕ) : ℝ) - 1) 0)
        (compFactor 1024) := by
      refine ⟨measurable_snd.aemeasurable, ?_⟩
      dsimp [compFactor]
      rw [← Measure.snd, Measure.snd_prod]
    have hW_law : HasLaw (fun ω' : Fin 3 → ℝ × ℝ ↦ (ω' k).2)
        (TauCeti.Probability.noncentralChiSquaredMeasure (2 * ((1024 : ℕ) : ℝ) - 1) 0)
        (compMeasure 1024) :=
      hsnd.fun_comp heval
    have hmean : (compMeasure 1024)[fun ω' : Fin 3 → ℝ × ℝ ↦ (ω' k).2] = 2047 := by
      rw [TauCeti.Probability.integral_of_hasLaw_noncentralChiSquaredMeasure hdeg_pos hW_law]
      norm_num
    have hvar : variance (fun ω' : Fin 3 → ℝ × ℝ ↦ (ω' k).2) (compMeasure 1024) = 4094 := by
      rw [TauCeti.Probability.variance_of_hasLaw_noncentralChiSquaredMeasure hdeg_pos hW_law]
      norm_num
    have hmem2 : MemLp (fun ω' : Fin 3 → ℝ × ℝ ↦ (ω' k).2) 2 (compMeasure 1024) := by
      rw [memLp_two_iff_integrable_sq hW_law.aemeasurable.aestronglyMeasurable]
      exact hW_law.integrable_fun_comp
        (TauCeti.Probability.integrable_pow_noncentralChiSquaredMeasure _ 0 2)
    have hcheb := meas_ge_le_variance_div_sq hmem2 (c := 20000) (by norm_num)
    have hcheb_real :
        (compMeasure 1024).real
          {ω' | 20000 ≤ |(ω' k).2 - (compMeasure 1024)[fun ω' ↦ (ω' k).2]|} ≤
          variance (fun ω' : Fin 3 → ℝ × ℝ ↦ (ω' k).2) (compMeasure 1024) / 20000 ^ 2 := by
      rw [measureReal_def]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcheb).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    rw [hmean, hvar] at hcheb_real
    exact hcheb_real
  have hsdiff :
      (compMeasure 1024).real A_Z - (compMeasure 1024).real (A_W 0 ∪ (A_W 1 ∪ A_W 2)) ≤
        (compMeasure 1024).real (A_Z \ (A_W 0 ∪ (A_W 1 ∪ A_W 2))) :=
    le_measureReal_sdiff (μ := compMeasure 1024) (measure_ne_top _ _)
  have hunion :
      (compMeasure 1024).real (A_W 0 ∪ (A_W 1 ∪ A_W 2)) ≤
        (compMeasure 1024).real (A_W 0) +
          ((compMeasure 1024).real (A_W 1) + (compMeasure 1024).real (A_W 2)) := by
    have hu1 := measureReal_union_le (μ := compMeasure 1024) (A_W 0) (A_W 1 ∪ A_W 2)
    have hu2 := measureReal_union_le (μ := compMeasure 1024) (A_W 1) (A_W 2)
    linarith
  have hmono :
      (compMeasure 1024).real (A_Z \ (A_W 0 ∪ (A_W 1 ∪ A_W 2))) ≤
        (compMeasure 1024).real
          ((fun ω' k ↦ ceCompY k ω') ⁻¹' {v | v 1 < v 0 ∧ 2048 < v 1 ∧ v 2 < v 0 ∧ 2048 < v 2}) :=
    measureReal_mono hgood_sub
  have h0 := hAW_le 0
  have h1 := hAW_le 1
  have h2 := hAW_le 2
  linarith

/-- **Erratum 3 (`Analysis.tex`, lines 29–43, Eq. (27) of Theorem 2)**: Under valid physical HMT
and exploration parameters (`F = 1, Lx = 10⁹, Ly = 10⁶, lam = 1, d₀ = 1, P = 256 · 10¹², σ² = 2`,
`θ = π / 2, φ = 0`, `β₁₀ = -999999999 / 2000000000, β₂₀ = -999999 / 2000000`, `v = 10⁻⁹, w = 10⁻⁶`,
`ε = 1`, `n = 1024`), the true error probability `ℙ((β̂₁* - α₁)² + (β̂₂* - α₂)² ≥ ε)` strictly
exceeds the claimed four-term upper bound `4 ∑_{i=2}^5 exp(-(n / 32)(ε λᵢ / (1 + λᵢ))²)`. -/
theorem erratum3_theorem2_counterexample :
    let F : ℝ := 1
    let Lx : ℝ := 10 ^ 9
    let Ly : ℝ := 10 ^ 6
    let lam : ℝ := 1
    let d₀ : ℝ := 1
    let P : ℝ := 256 * 10 ^ 12
    let σ_sq : ℝ := 2
    let θ : ℝ := Real.pi / 2
    let φ : ℝ := 0
    let α₁ : ℝ := directionCosine₁ θ φ
    let α₂ : ℝ := directionCosine₂ θ φ
    let β₁₀ : ℝ := -999999999 / 2000000000
    let β₂₀ : ℝ := -999999 / 2000000
    let v : ℝ := 1 / 1000000000
    let w : ℝ := 1 / 1000000
    let ε : ℝ := 1
    let n : ℕ := 1024
    have hσ : 0 < σ_sq := by norm_num
    (0 < F ∧ 0 < Lx ∧ 0 < Ly ∧ 0 < lam ∧ 0 < d₀ ∧ 0 < P ∧ 0 < σ_sq) ∧
      (α₁ ∈ Icc (-1) 1 ∧ α₂ ∈ Icc (-1) 1 ∧ β₁₀ ∈ Icc (-1) 1 ∧ β₂₀ ∈ Icc (-1) 1) ∧
      (v ≠ 0 ∧ w ≠ 0 ∧ |β₁₀ - v| ≤ 1 ∧ |β₁₀ + v| ≤ 1 ∧ |β₂₀ - w| ≤ 1 ∧ |β₂₀ + w| ≤ 1) ∧
      (electricalSize Lx lam * v = ((1 : ℤ) : ℝ) ∧
        electricalSize Ly lam * w = ((1 : ℤ) : ℝ)) ∧
      (∀ m : ℤ, electricalSize Lx lam * (α₁ - β₁₀) ≠ (m : ℝ)) ∧
      (∀ m : ℤ, electricalSize Ly lam * (α₂ - β₂₀) ≠ (m : ℝ)) ∧
      (α₁ - β₁₀ ≠ v / 2 ∧ α₁ - β₁₀ ≠ -(v / 2) ∧ α₂ - β₂₀ ≠ w / 2 ∧ α₂ - β₂₀ ≠ -(w / 2)) ∧
      (0 ≤ ε ∧ ε ≤ 1 ∧ 1 ≤ n) ∧
      4 * (∑ i : Fin 4,
        let pair := explorationSet β₁₀ β₂₀ v w i.succ
        let lam_i := noncentralityParam F Lx Ly lam d₀ α₁ α₂ P σ_sq pair.1 pair.2
        Real.exp (-((n : ℝ) / 32) * (ε * lam_i / (1 + lam_i)) ^ 2)) <
        (pilotNoiseMeasure n hσ.le).real
          {ω | ε ≤
            ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).1 - α₁) ^ 2 +
            ((pilotTwoStageEstimate F Lx Ly lam d₀ α₁ α₂ P σ_sq β₁₀ β₂₀ v w n ω).2 - α₂) ^ 2} := by
  dsimp only
  have hα₁ : directionCosine₁ (Real.pi / 2) 0 = 1 := by
    rw [directionCosine₁_def, Real.sin_pi_div_two, Real.cos_zero, mul_one]
  have hα₂ : directionCosine₂ (Real.pi / 2) 0 = 0 := by
    rw [directionCosine₂_def, Real.sin_zero, mul_zero]
  have hx_nonint : ∀ m : ℤ,
      electricalSize (10 ^ 9) 1 *
        (directionCosine₁ (Real.pi / 2) 0 - (-999999999 / 2000000000)) ≠ (m : ℝ) := by
    intro m hm
    have hval : electricalSize (10 ^ 9) 1 *
        (directionCosine₁ (Real.pi / 2) 0 - (-999999999 / 2000000000)) = 2999999999 / 2 := by
      rw [electricalSize_def, hα₁]; norm_num
    rw [hval] at hm
    have hm' : (2999999999 : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have hm_int : (2999999999 : ℤ) = 2 * m := Int.cast_injective hm'
    omega
  have hy_nonint : ∀ m : ℤ,
      electricalSize (10 ^ 6) 1 * (directionCosine₂ (Real.pi / 2) 0 - (-999999 / 2000000)) ≠
        (m : ℝ) := by
    intro m hm
    have hval : electricalSize (10 ^ 6) 1 *
        (directionCosine₂ (Real.pi / 2) 0 - (-999999 / 2000000)) = 999999 / 2 := by
      rw [electricalSize_def, hα₂]; norm_num
    rw [hval] at hm
    have hm' : (999999 : ℝ) = ((2 * m : ℤ) : ℝ) := by push_cast; linarith
    have hm_int : (999999 : ℤ) = 2 * m := Int.cast_injective hm'
    omega
  refine ⟨⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
      by norm_num, by norm_num⟩,
    ⟨directionCosine₁_mem_Icc _ _, directionCosine₂_mem_Icc _ _, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    ⟨by rw [electricalSize_def]; norm_num, by rw [electricalSize_def]; norm_num⟩,
    hx_nonint, hy_nonint,
    ⟨by rw [hα₁]; norm_num, by rw [hα₁]; norm_num, by rw [hα₂]; norm_num, by rw [hα₂]; norm_num⟩,
    ⟨zero_le_one, le_rfl, by norm_num⟩, ?_⟩
  let B : Set (Fin 3 → ℝ) := {v | v 1 < v 0 ∧ 2048 < v 1 ∧ v 2 < v 0 ∧ 2048 < v 2}
  have hB_meas : MeasurableSet B := by
    refine ((measurableSet_lt (measurable_pi_apply 1) (measurable_pi_apply 0)).inter
      ((measurableSet_lt measurable_const (measurable_pi_apply 1)).inter
      ((measurableSet_lt (measurable_pi_apply 2) (measurable_pi_apply 0)).inter
      (measurableSet_lt measurable_const (measurable_pi_apply 2)))))
  have heq_B :
      cePilotMeas.real ((fun ω k ↦ cePilotY k ω) ⁻¹' B) =
        (compMeasure 1024).real ((fun ω' k ↦ ceCompY k ω') ⁻¹' B) := by
    have hmY : AEMeasurable (fun ω k ↦ cePilotY k ω) cePilotMeas :=
      AEMeasurable.of_eval fun k ↦ (cePilotY_hasLaw k).aemeasurable
    have hmY' : AEMeasurable (fun ω' k ↦ ceCompY k ω') (compMeasure 1024) :=
      AEMeasurable.of_eval fun k ↦ (ceCompY_hasLaw k).aemeasurable
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hmY hB_meas,
      ← Measure.map_apply_of_aemeasurable hmY' hB_meas, ce_map_eq]
  have hpil_ge :
      (1 / 2000 : ℝ) ≤
        cePilotMeas.real
          {ω | (1 : ℝ) ≤
            ((pilotTwoStageEstimate 1 (10 ^ 9) (10 ^ 6) 1 1
              (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
              (256 * 10 ^ 12) 2 (-999999999 / 2000000000) (-999999 / 2000000)
              (1 / 1000000000) (1 / 1000000) 1024 ω).1 - directionCosine₁ (Real.pi / 2) 0) ^ 2 +
            ((pilotTwoStageEstimate 1 (10 ^ 9) (10 ^ 6) 1 1
              (directionCosine₁ (Real.pi / 2) 0) (directionCosine₂ (Real.pi / 2) 0)
              (256 * 10 ^ 12) 2 (-999999999 / 2000000000) (-999999 / 2000000)
              (1 / 1000000000) (1 / 1000000) 1024 ω).2 -
              directionCosine₂ (Real.pi / 2) 0) ^ 2} := by
    have hmono := measureReal_mono (μ := cePilotMeas) ce_preimage_subset
    rw [heq_B] at hmono
    exact ceCompY_good_prob_ge.trans hmono
  have hrhs :
      4 * (∑ i : Fin 4,
        Real.exp (-(((1024 : ℕ) : ℝ) / 32) * (1 * ceLam i.succ / (1 + ceLam i.succ)) ^ 2)) <
        1 / 4000 :=
    ce_rhs_lt
  dsimp only [ceLam] at hrhs
  linarith

end Papers.arxiv_2301_03371
