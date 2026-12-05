module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yen-Chi Lee, Yun-Feng Lo, Jen-Ming Wu,
   Min-Hsiu Hsieh, "Characterizing First Arrival Position Channels: Noise Distribution and
   Capacity Analysis", arXiv:2306.08353 (v1), https://arxiv.org/abs/2306.08353. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.ExpLogIntegral.Basic
public import PaperLib.InformationTheory.Entropy.MultivariateGaussian
public import Papers.arxiv_2306_08353.Defs

import PaperLib.Analysis.HarmonicAnalysis.DavidJourne.RadialWavelet
import PaperLib.Analysis.SpecialFunctions.ModifiedBessel.Connection
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.Probability.Distributions.InverseGaussian.Moments

/-!
# VDFAP Differential Entropy and Ancillary Monotonicity (`arXiv:2306.08353v1`, Section V & App. B–C)

This module formalizes the differential entropy formulas of Section V (`section5.tex`) together with
Appendices B (`Appendix2.tex`) and C (`Appendix3.tex`) of Lee, Lo, Wu, and Hsieh
(`arXiv:2306.08353v1`) under standard Lean axioms: general-`d` integrability of `f_N^{(d)} log
f_N^{(d)}` and the measure-to-density bridge between `multivariateDiffEntropy` and
`shannonDiffEntropy`, the closed-form 3D (`d = 2`) VDFAP differential entropy via the improper
order-`3/2` modified Bessel–logarithm integral, and the ancillary functions `g`, `h_0`, Luke's
bilateral exponential-integral inequality, and strict monotonicity of `h_0` on `(0, ∞)`.

## Main declarations

- `Papers.arxiv_2306_08353.integrable_mul_log_vdfapPDF`,
  `Papers.arxiv_2306_08353.multivariateDiffEntropy_vdfapMeasure_eq`,
  `Papers.arxiv_2306_08353.cauchyExpIntegral_neg_eq_integral_Ioi`
- `Papers.arxiv_2306_08353.integral_besselK_three_halves_log_Ioi`,
  `Papers.arxiv_2306_08353.shannonDiffEntropy_vdfapPDF_two`
- `Papers.arxiv_2306_08353.vdfapAncillaryG`, `Papers.arxiv_2306_08353.vdfapAncillaryH0`,
  `Papers.arxiv_2306_08353.shannonDiffEntropy_vdfapPDF_two_eq_h0`
- `Papers.arxiv_2306_08353.hasDerivAt_vdfapAncillaryG`,
  `Papers.arxiv_2306_08353.hasDerivAt_vdfapAncillaryH0`,
  `Papers.arxiv_2306_08353.luke_cauchyExpIntegral_bounds`
- `Papers.arxiv_2306_08353.vdfapAncillaryG_lt_frac`,
  `Papers.arxiv_2306_08353.vdfapAncillaryG_lt_two`,
  `Papers.arxiv_2306_08353.continuousOn_vdfapAncillaryH0`,
  `Papers.arxiv_2306_08353.strictMonoOn_vdfapAncillaryH0`

## Source correspondence

- `section5.tex`, lines 85–136 and `Appendix2.tex`, lines 252–291 (closed-form 3D VDFAP
  differential entropy and `Ei` integral): `integrable_mul_log_vdfapPDF`,
  `multivariateDiffEntropy_vdfapMeasure_eq`, `cauchyExpIntegral_neg_eq_integral_Ioi`,
  `integral_besselK_three_halves_log_Ioi`, `shannonDiffEntropy_vdfapPDF_two`.
- `section5.tex`, lines 412–435 and `Appendix3.tex`, lines 3–62 (ancillary functions `h_0` and
  `g`, Luke's inequality, and strict monotonicity): `vdfapAncillaryG`, `vdfapAncillaryH0`,
  `shannonDiffEntropy_vdfapPDF_two_eq_h0`, `hasDerivAt_vdfapAncillaryG`,
  `hasDerivAt_vdfapAncillaryH0`, `luke_cauchyExpIntegral_bounds`, `vdfapAncillaryG_lt_frac`,
  `vdfapAncillaryG_lt_two`, `continuousOn_vdfapAncillaryH0`, `strictMonoOn_vdfapAncillaryH0`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2306_08353

open Filter InformationTheory InnerProductSpace MeasureTheory Metric ProbabilityTheory Real Set
  TauCeti TauCeti.Probability
open scoped BigOperators ENNReal NNReal RealInnerProductSpace Topology

/-! ### Section V Preliminaries: General-`d` VDFAP Entropy Integrability and `Ei` Representation -/

section GeneralEntropy

private lemma integrable_mul_inverseGaussianPDFReal (μ c : ℝ) :
    Integrable (fun τ : ℝ ↦ τ * inverseGaussianPDFReal μ c τ) volume := by
  have hid : Integrable (id : ℝ → ℝ) (inverseGaussianMeasure μ c) :=
    memLp_one_iff_integrable.mp (memLp_id_inverseGaussianMeasure μ c 1)
  have hmeas : Measurable (inverseGaussianPDF μ c) := by
    rw [funext (inverseGaussianPDF_eq_ofReal μ c)]
    exact (measurable_inverseGaussianPDFReal μ c).ennreal_ofReal
  have hlt : ∀ᵐ x : ℝ ∂volume, inverseGaussianPDF μ c x < ∞ :=
    Eventually.of_forall fun x ↦ inverseGaussianPDF_eq_ofReal μ c x ▸ ENNReal.ofReal_lt_top
  rw [inverseGaussianMeasure_eq_withDensity, integrable_withDensity_iff hmeas hlt] at hid
  exact hid.congr (Eventually.of_forall fun τ ↦ by
    dsimp only [id_eq]
    rw [inverseGaussianPDF_eq_ofReal, ENNReal.toReal_ofReal (inverseGaussianPDFReal_nonneg μ c τ)])

private lemma measurable_uncurry_isotropicGaussianPDF (d : ℕ) :
    Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDF p.1 p.2) := by
  let S : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Ioi 0 ×ˢ univ
  have hpos : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      (2 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.2‖ ^ 2 / (2 * p.1))) :=
    ((measurable_const.mul measurable_fst).pow_const _).mul (Real.measurable_exp.comp
      ((measurable_snd.norm.pow_const 2).neg.div (measurable_const.mul measurable_fst)))
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ isotropicGaussianPDF p.1 p.2) =
      S.indicator fun p ↦ (2 * π * p.1) ^ (-(d : ℝ) / 2) * Real.exp (-‖p.2‖ ^ 2 / (2 * p.1)) := by
    ext ⟨τ, n⟩; by_cases hτ : 0 < τ
    · have hm : (τ, n) ∈ S := ⟨hτ, trivial⟩
      rw [isotropicGaussianPDF_apply hτ, indicator_of_mem hm, finrank_euclideanSpace_fin]
    · have hm : (τ, n) ∉ S := fun h ↦ hτ h.1
      rw [isotropicGaussianPDF_of_nonpos (not_lt.mp hτ), indicator_of_notMem hm]
  exact heq ▸ hpos.indicator (measurableSet_Ioi.prod MeasurableSet.univ)

private lemma integrable_norm_sq_mul_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ 2 * vdfapPDF d u lam n) volume := by
  set μ₀ : ℝ := lam / |u|; set c₀ : ℝ := lam ^ 2
  have hprod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
      inverseGaussianPDFReal μ₀ c₀ p.1 * (‖p.2‖ ^ 2 * isotropicGaussianPDF p.1 p.2))
      (volume.prod volume) := by
    have hmeas : Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        inverseGaussianPDFReal μ₀ c₀ p.1 * (‖p.2‖ ^ 2 * isotropicGaussianPDF p.1 p.2)) :=
      ((measurable_inverseGaussianPDFReal μ₀ c₀).comp measurable_fst).mul
        ((measurable_snd.norm.pow_const 2).mul (measurable_uncurry_isotropicGaussianPDF d))
    rw [integrable_prod_iff hmeas.aestronglyMeasurable]
    refine ⟨Eventually.of_forall fun τ ↦ (integrable_norm_sq_mul_isotropicGaussianPDF τ).const_mul
      (inverseGaussianPDFReal μ₀ c₀ τ), ?_⟩
    have hnorm : (fun τ : ℝ ↦ ∫ n : EuclideanSpace ℝ (Fin d),
        ‖inverseGaussianPDFReal μ₀ c₀ τ * (‖n‖ ^ 2 * isotropicGaussianPDF τ n)‖) =
        fun τ : ℝ ↦ (d : ℝ) * (τ * inverseGaussianPDFReal μ₀ c₀ τ) := by
      ext τ
      have hnn : ∀ n : EuclideanSpace ℝ (Fin d),
          0 ≤ inverseGaussianPDFReal μ₀ c₀ τ * (‖n‖ ^ 2 * isotropicGaussianPDF τ n) :=
        fun n ↦ mul_nonneg (inverseGaussianPDFReal_nonneg _ _ _)
          (mul_nonneg (sq_nonneg _) (isotropicGaussianPDF_nonneg _ _))
      simp_rw [Real.norm_of_nonneg (hnn _)]
      by_cases hτ : 0 < τ
      · rw [integral_const_mul, ← densitySecondMoment_def,
          densitySecondMoment_isotropicGaussianPDF hτ, finrank_euclideanSpace_fin]; ring
      · simp [inverseGaussianPDFReal_of_nonpos (not_lt.mp hτ)]
    exact hnorm ▸ (integrable_mul_inverseGaussianPDFReal μ₀ c₀).const_mul (d : ℝ)
  have heq : (fun n : EuclideanSpace ℝ (Fin d) ↦ ‖n‖ ^ 2 * vdfapPDF d u lam n) =
      fun n ↦ ∫ τ : ℝ, inverseGaussianPDFReal μ₀ c₀ τ * (‖n‖ ^ 2 * isotropicGaussianPDF τ n) := by
    ext n; rw [vdfapPDF_eq_inverseGaussian_mixture d hu hlam n, ← integral_const_mul]
    congr 1; ext τ; ring
  exact heq ▸ hprod.integral_prod_right

private lemma abs_log_vdfapPDF_le (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    ∃ A B : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ ∀ n : EuclideanSpace ℝ (Fin d),
      |Real.log (vdfapPDF d u lam n)| ≤ A + B * ‖n‖ ^ 2 := by
  have hau : 0 < |u| := abs_pos.mpr hu
  set ν : ℝ := ((d : ℝ) + 1) / 2
  have hν_ge : (1 / 2 : ℝ) ≤ ν := by dsimp [ν]; linarith [Nat.cast_nonneg (α := ℝ) d]
  set c_d : ℝ := 2 * lam * (|u| / √(2 * π)) ^ (d + 1) * Real.exp (lam * |u|)
  have hc_pos : 0 < c_d := by dsimp [c_d]; positivity
  set C₀ : ℝ := vdfapPDF d u lam 0
  set K₀ : ℝ := Real.log (c_d * √(π / 2)) - (ν + 3 / 2) * ((u ^ 2 * lam ^ 2 + 1) / 2)
  set B : ℝ := (ν + 3 / 2) * (u ^ 2 / 2)
  have hB : 0 ≤ B := by dsimp [B, ν]; positivity
  refine ⟨|Real.log C₀| + |K₀|, B, by positivity, hB, fun n ↦ ?_⟩
  have hupper := Real.log_le_log (vdfapPDF_pos d hu hlam n) (vdfapPDF_le_zero d hu hlam n)
  set x : ℝ := |u| * √(‖n‖ ^ 2 + lam ^ 2)
  have hx : 0 < x := mul_pos hau (sqrt_pos.mpr (by positivity))
  have hx_le : x ≤ (u ^ 2 * lam ^ 2 + 1) / 2 + (u ^ 2 / 2) * ‖n‖ ^ 2 := by
    have hx_sq : x ^ 2 = u ^ 2 * (‖n‖ ^ 2 + lam ^ 2) := by
      dsimp [x]; rw [mul_pow, sq_abs, sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (x - 1)]
  have hk_ge : √(π / 2) * Real.exp (-x) / x ^ (ν + 1 / 2) ≤ Real.besselK ν x / x ^ ν := by
    have hmono := Real.besselK_mono_left hx (by norm_num : (0 : ℝ) ≤ 1 / 2) hν_ge
    have hk12 : Real.besselK (1 / 2) x = √(π / 2) * Real.exp (-x) / x ^ (1 / 2 : ℝ) := by
      rw [Real.besselK_one_half hx, show π / (2 * x) = (π / 2) / x by ring,
        sqrt_div (by positivity), sqrt_eq_rpow x]; ring
    calc √(π / 2) * Real.exp (-x) / x ^ (ν + 1 / 2)
        = (√(π / 2) * Real.exp (-x) / x ^ (1 / 2 : ℝ)) / x ^ ν := by
          rw [rpow_add hx, div_div, mul_comm (x ^ (1 / 2 : ℝ)) (x ^ ν)]
      _ ≤ Real.besselK ν x / x ^ ν :=
          hk12 ▸ div_le_div_of_nonneg_right hmono (rpow_pos_of_pos hx ν).le
  have hpdf_ge : c_d * √(π / 2) * Real.exp (-x) / x ^ (ν + 1 / 2) ≤ vdfapPDF d u lam n := by
    rw [vdfapPDF_def]
    calc c_d * √(π / 2) * Real.exp (-x) / x ^ (ν + 1 / 2)
        = c_d * (√(π / 2) * Real.exp (-x) / x ^ (ν + 1 / 2)) := by ring
      _ ≤ c_d * (Real.besselK ν x / x ^ ν) := mul_le_mul_of_nonneg_left hk_ge hc_pos.le
  have hlower : K₀ - B * ‖n‖ ^ 2 ≤ Real.log (vdfapPDF d u lam n) := by
    have h1 := Real.log_le_log (by positivity) hpdf_ge
    rw [Real.log_div (mul_pos (mul_pos hc_pos (by positivity)) (exp_pos _)).ne'
        (rpow_pos_of_pos hx _).ne',
      Real.log_mul (mul_pos hc_pos (by positivity)).ne' (exp_pos _).ne',
      Real.log_exp, Real.log_rpow hx] at h1
    have h2 : (ν + 1 / 2) * Real.log x ≤ (ν + 1 / 2) * x :=
      mul_le_mul_of_nonneg_left ((Real.log_le_sub_one_of_pos hx).trans (by linarith))
        (by dsimp [ν]; positivity)
    have h3 : (ν + 3 / 2) * x ≤ (ν + 3 / 2) * ((u ^ 2 * lam ^ 2 + 1) / 2) + B * ‖n‖ ^ 2 :=
      (mul_le_mul_of_nonneg_left hx_le (by dsimp [ν]; positivity)).trans_eq (by dsimp [B]; ring)
    dsimp [K₀]; linarith
  exact abs_le.mpr
    ⟨by linarith [le_abs_self (-K₀), abs_neg K₀, abs_nonneg (Real.log C₀)],
      by linarith [le_abs_self (Real.log C₀), abs_nonneg K₀, mul_nonneg hB (sq_nonneg ‖n‖)]⟩

/-- Lebesgue integrability of the Shannon entropy integrand `n ↦ f(n) log f(n)` for the
`d`-dimensional VDFAP density `vdfapPDF d u lam` (`u ≠ 0`, `lam > 0`). -/
theorem integrable_mul_log_vdfapPDF (d : ℕ) {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    Integrable (fun n ↦ vdfapPDF d u lam n * Real.log (vdfapPDF d u lam n)) volume := by
  obtain ⟨A, B, _, _, hbound⟩ := abs_log_vdfapPDF_le d hu hlam
  have hdom : Integrable (fun n : EuclideanSpace ℝ (Fin d) ↦
      A * vdfapPDF d u lam n + B * (‖n‖ ^ 2 * vdfapPDF d u lam n)) volume :=
    ((integrable_vdfapPDF d hu hlam).const_mul A).add
      ((integrable_norm_sq_mul_vdfapPDF d hu hlam).const_mul B)
  have hcont : Continuous (fun n : EuclideanSpace ℝ (Fin d) ↦
      vdfapPDF d u lam n * Real.log (vdfapPDF d u lam n)) :=
    (continuous_vdfapPDF d hu hlam).mul
      ((continuous_vdfapPDF d hu hlam).log fun n ↦ (vdfapPDF_pos d hu hlam n).ne')
  refine hdom.mono' hcont.aestronglyMeasurable (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (vdfapPDF_pos d hu hlam n)]
  exact (mul_le_mul_of_nonneg_left (hbound n) (vdfapPDF_nonneg d hu hlam n)).trans_eq (by ring)

/-- Measure-theoretic differential entropy of `vdfapMeasure d u lam` agrees with the real-valued
Shannon differential entropy `shannonDiffEntropy (vdfapPDF d u lam)` for all `d : ℕ`, `u ≠ 0`, and
`lam > 0`. -/
theorem multivariateDiffEntropy_vdfapMeasure_eq (d : ℕ) {u lam : ℝ}
    (hu : u ≠ 0) (hlam : 0 < lam) :
    InformationTheory.multivariateDiffEntropy (vdfapMeasure d u lam) =
      (InformationTheory.shannonDiffEntropy (vdfapPDF d u lam) : EReal) := by
  let f_nn : EuclideanSpace ℝ (Fin d) → ℝ≥0 := fun n ↦ (vdfapPDF d u lam n).toNNReal
  have hwd : vdfapMeasure d u lam = volume.withDensity fun n ↦ (f_nn n : ℝ≥0∞) := by
    rw [vdfapMeasure_def]
    exact withDensity_congr_ae (Eventually.of_forall fun n ↦ by dsimp only [f_nn, ENNReal.ofReal])
  have hmeas : AEMeasurable f_nn volume :=
    (continuous_vdfapPDF d hu hlam).measurable.real_toNNReal.aemeasurable
  have hfun : (fun n : EuclideanSpace ℝ (Fin d) ↦ (f_nn n : ℝ) * Real.log (f_nn n)) =
      fun n ↦ vdfapPDF d u lam n * Real.log (vdfapPDF d u lam n) :=
    funext fun n ↦ by simp [f_nn, Real.coe_toNNReal _ (vdfapPDF_nonneg d hu hlam n)]
  rw [multivariateDiffEntropy_def, relDiffEntropy_def, hwd,
    TauCeti.boltzmannEntropy_withDensity hmeas, hfun,
    TauCeti.potentialEnergy_of_integrable (integrable_mul_log_vdfapPDF d hu hlam),
    shannonDiffEntropy_def, EReal.coe_neg]

/-- Improper-integral representation of the exponential integral `Real.cauchyExpIntegral` on the
negative half-line: for `x < 0`, `Ei(x) = -∫_{-x}^∞ e^{-t} / t dt`. -/
theorem cauchyExpIntegral_neg_eq_integral_Ioi {x : ℝ} (hx : x < 0) :
    Real.cauchyExpIntegral x = -∫ t in Set.Ioi (-x), Real.exp (-t) / t := by
  rw [Real.cauchyExpIntegral_eq_neg_expIntegralE1_neg hx, Real.expIntegralE1_apply]

private lemma tendsto_expIntegralE1_atTop :
    Tendsto Real.expIntegralE1 atTop (𝓝 0) := by
  refine squeeze_zero_norm' ?_ tendsto_exp_neg_atTop_nhds_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  rw [Real.norm_of_nonneg (Real.expIntegralE1_pos hx0).le]
  exact (Real.expIntegralE1_le_exp_neg_div hx0).trans (div_le_self (exp_nonneg _) hx)

end GeneralEntropy

/-! ### Appendix B: Improper Bessel–Log Integral and Closed-Form 3D VDFAP Entropy (`d = 2`) -/

section ThreeDimEntropy

private def besselLogAntideriv (ρ : ℝ) : ℝ :=
  -√(π / 2) * (Real.exp 1 * Real.cauchyExpIntegral (-1 - ρ) - 3 * Real.cauchyExpIntegral (-ρ) -
    Real.exp (-ρ) - (2 * ρ)⁻¹ * Real.exp (-ρ) *
      (6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6 + Real.log (2 / π)))

private lemma besselK_three_halves_log_eq {ρ : ℝ} (hρ : 0 < ρ) :
    (Real.besselK (3 / 2) ρ / ρ ^ (1 / 2 : ℝ)) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) =
      √(π / 2) * ((1 + ρ) / ρ ^ 2) * Real.exp (-ρ) *
        (-(1 / 2 : ℝ) * Real.log (2 / π) - ρ + Real.log (1 + ρ) - 3 * Real.log ρ) := by
  have h1ρ : 0 < 1 + ρ := by linarith
  rw [besselK_three_halves_elementary hρ]
  have hrpow2 : ρ ^ (3 / 2 : ℝ) * ρ ^ (1 / 2 : ℝ) = ρ ^ 2 := by
    rw [← rpow_add hρ, show (3 / 2 : ℝ) + 1 / 2 = ((2 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hrpow3 : ρ ^ (3 / 2 : ℝ) * ρ ^ (3 / 2 : ℝ) = ρ ^ 3 := by
    rw [← rpow_add hρ, show (3 / 2 : ℝ) + 3 / 2 = ((3 : ℕ) : ℝ) by norm_num, rpow_natCast]
  have hk1 : √(π / 2) * Real.exp (-ρ) * ((1 + ρ) / ρ ^ (3 / 2 : ℝ)) / ρ ^ (1 / 2 : ℝ) =
      √(π / 2) * ((1 + ρ) / ρ ^ 2) * Real.exp (-ρ) := by rw [mul_div_assoc, div_div, hrpow2]; ring
  have hk3 : √(π / 2) * Real.exp (-ρ) * ((1 + ρ) / ρ ^ (3 / 2 : ℝ)) / ρ ^ (3 / 2 : ℝ) =
      √(π / 2) * Real.exp (-ρ) * ((1 + ρ) / ρ ^ 3) := by rw [mul_div_assoc, div_div, hrpow3]
  have hlog_sqrt : Real.log √(π / 2) = -(1 / 2 : ℝ) * Real.log (2 / π) := by
    rw [Real.log_sqrt (by positivity), show π / 2 = (2 / π)⁻¹ by field_simp, Real.log_inv]; ring
  rw [hk1, hk3,
    Real.log_mul (mul_pos (by positivity) (exp_pos _)).ne' (div_pos h1ρ (pow_pos hρ 3)).ne',
    Real.log_mul (by positivity) (exp_pos _).ne', hlog_sqrt, Real.log_exp,
    Real.log_div h1ρ.ne' (pow_pos hρ 3).ne', Real.log_pow]; ring

private lemma hasDerivAt_besselLogAntideriv {ρ : ℝ} (hρ : 0 < ρ) :
    HasDerivAt besselLogAntideriv
      ((Real.besselK (3 / 2) ρ / ρ ^ (1 / 2 : ℝ)) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))) ρ := by
  have h1ρ : 0 < 1 + ρ := by linarith
  have hd_ei1 : HasDerivAt (fun x : ℝ ↦ Real.exp 1 * Real.cauchyExpIntegral (-1 - x))
      (Real.exp (-ρ) / (1 + ρ)) ρ := by
    have h := ((Real.hasDerivAt_cauchyExpIntegral (by linarith)).comp ρ
      ((hasDerivAt_id' ρ).const_sub (-1))).const_mul (Real.exp 1)
    refine h.congr_deriv ?_
    rw [show -1 - ρ = -(1 + ρ) by ring, exp_neg, show 1 + ρ = ρ + 1 by ring, exp_add]
    field_simp [h1ρ.ne', (exp_pos ρ).ne', (exp_pos 1).ne']
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hd_ei0 : HasDerivAt (fun x : ℝ ↦ 3 * Real.cauchyExpIntegral (-x))
      (3 * Real.exp (-ρ) / ρ) ρ := by
    have h := ((Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr hρ.ne')).comp ρ
      (hasDerivAt_neg ρ)).const_mul 3
    exact h.congr_deriv (by field_simp [hρ.ne'])
  have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (-x)) (-Real.exp (-ρ)) ρ := by
    simpa using (hasDerivAt_neg ρ).exp
  set L : ℝ → ℝ := fun x ↦ 6 * Real.log x - 2 * Real.log (1 + x) + 6 + Real.log (2 / π)
  have hd_L : HasDerivAt L (6 / ρ - 2 / (1 + ρ)) ρ := by
    have h1 := ((hasDerivAt_log hρ.ne').const_mul 6).sub
      ((((hasDerivAt_id' ρ).const_add 1).log h1ρ.ne').const_mul 2)
    have h2 := (h1.add_const 6).add_const (Real.log (2 / π))
    change HasDerivAt L _ ρ at h2
    exact h2.congr_deriv (by ring)
  have hd_pref : HasDerivAt (fun x : ℝ ↦ (2 * x)⁻¹ * Real.exp (-x))
      (-((1 + ρ) / (2 * ρ ^ 2)) * Real.exp (-ρ)) ρ := by
    have hinv : HasDerivAt (fun x : ℝ ↦ (2 * x)⁻¹) (-(2 / (2 * ρ) ^ 2)) ρ :=
      (((hasDerivAt_id' ρ).const_mul (2 : ℝ)).inv (mul_pos two_pos hρ).ne').congr_deriv (by ring)
    exact (hinv.mul hd_exp).congr_deriv (by field_simp [hρ.ne']; ring)
  have hd_all := (((hd_ei1.sub hd_ei0).sub hd_exp).sub (hd_pref.mul hd_L)).const_mul (-√(π / 2))
  refine hd_all.congr_deriv ?_
  rw [besselK_three_halves_log_eq hρ]; dsimp [L]; field_simp [hρ.ne', h1ρ.ne']; ring

private lemma tendsto_besselLogAntideriv_atTop :
    Tendsto besselLogAntideriv atTop (𝓝 0) := by
  have hei0 : Tendsto (fun x : ℝ ↦ Real.cauchyExpIntegral (-x)) atTop (𝓝 0) := by
    rw [← neg_zero]; refine tendsto_expIntegralE1_atTop.neg.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    exact (Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hx).symm
  have hei1 : Tendsto (fun x : ℝ ↦ Real.cauchyExpIntegral (-1 - x)) atTop (𝓝 0) := by
    have hcomp : (fun x : ℝ ↦ Real.cauchyExpIntegral (-1 - x)) =
        (fun y : ℝ ↦ Real.cauchyExpIntegral (-y)) ∘ (fun x : ℝ ↦ 1 + x) :=
      funext fun x ↦ by simp [sub_eq_add_neg, add_comm]
    exact hcomp ▸ hei0.comp (tendsto_const_nhds.add_atTop tendsto_id)
  have htail : Tendsto (fun ρ : ℝ ↦ (2 * ρ)⁻¹ * Real.exp (-ρ) *
      (6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6 + Real.log (2 / π))) atTop (𝓝 0) := by
    set C : ℝ := (16 + |Real.log (2 / π)|) / 2
    have hmaj : Tendsto (fun ρ : ℝ ↦ C * Real.exp (-ρ)) atTop (𝓝 0) := by
      simpa using tendsto_exp_neg_atTop_nhds_zero.const_mul C
    refine squeeze_zero_norm' ?_ hmaj
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with ρ hρ
    have hρ0 : 0 < ρ := zero_lt_one.trans_le hρ
    have hlog1 : |Real.log ρ| ≤ ρ := by
      rw [abs_of_nonneg (Real.log_nonneg hρ)]; linarith [Real.log_le_sub_one_of_pos hρ0]
    have hlog2 : |Real.log (1 + ρ)| ≤ 1 + ρ := by
      rw [abs_of_nonneg (Real.log_nonneg (by linarith))]
      linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + ρ)]
    have hL : |6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6 + Real.log (2 / π)| ≤ 2 * C * ρ := by
      have t1 := abs_add_le (6 * Real.log ρ - 2 * Real.log (1 + ρ) + 6) (Real.log (2 / π))
      have t2 := abs_add_le (6 * Real.log ρ - 2 * Real.log (1 + ρ)) 6
      have t3 := abs_sub (6 * Real.log ρ) (2 * Real.log (1 + ρ))
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6),
        abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t3
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 6)] at t2
      dsimp [C]; nlinarith [abs_nonneg (Real.log (2 / π))]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (inv_pos.mpr (by positivity)),
      abs_of_pos (exp_pos _)]
    exact (mul_le_mul_of_nonneg_left hL (by positivity)).trans_eq (by field_simp [hρ0.ne'])
  have hmul := ((((hei1.const_mul (Real.exp 1)).sub (hei0.const_mul 3)).sub
    tendsto_exp_neg_atTop_nhds_zero).sub htail).const_mul (-√(π / 2))
  simp only [sub_zero, mul_zero] at hmul; exact hmul

private lemma integrableOn_besselK_three_halves_log_Ioi {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun ρ : ℝ ↦
      (Real.besselK (3 / 2) ρ / ρ ^ (1 / 2 : ℝ)) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))) (Ioi a) := by
  set M₁ : ℝ := √(π / 2) * (1 / a ^ 2 + 1 / a)
  set M₂ : ℝ := |(1 / 2 : ℝ) * Real.log (2 / π)| + 3 * |Real.log a|
  have hM1_nn : 0 ≤ M₁ := by dsimp [M₁]; positivity
  have hdom : IntegrableOn (fun ρ : ℝ ↦ M₁ * (M₂ + 10) * Real.exp ((-1 / 2 : ℝ) * ρ)) (Ioi a) :=
    (integrableOn_exp_mul_Ioi (by norm_num : (-1 / 2 : ℝ) < 0) a).const_mul _
  have hcont : ContinuousOn (fun ρ : ℝ ↦
      (Real.besselK (3 / 2) ρ / ρ ^ (1 / 2 : ℝ)) *
        Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))) (Ioi a) := by
    have hk : ContinuousOn (Real.besselK (3 / 2)) (Ioi a) :=
      (Real.contDiffOn_besselK_Ioi (3 / 2)).continuousOn.mono (Ioi_subset_Ioi ha.le)
    have hp1 : ContinuousOn (fun ρ : ℝ ↦ ρ ^ (1 / 2 : ℝ)) (Ioi a) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
    have hp3 : ContinuousOn (fun ρ : ℝ ↦ ρ ^ (3 / 2 : ℝ)) (Ioi a) :=
      continuousOn_id.rpow_const fun _ _ ↦ Or.inr (by norm_num)
    exact (hk.div hp1 fun ρ hρ ↦ (rpow_pos_of_pos (ha.trans hρ) _).ne').mul
      ((hk.div hp3 fun ρ hρ ↦ (rpow_pos_of_pos (ha.trans hρ) _).ne').log fun ρ hρ ↦
        (div_pos (Real.besselK_pos _ (ha.trans hρ)) (rpow_pos_of_pos (ha.trans hρ) _)).ne')
  refine hdom.mono' (hcont.aestronglyMeasurable measurableSet_Ioi) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with ρ (hρ : a < ρ)
  have hρ0 : 0 < ρ := ha.trans hρ; have h1ρ : 0 < 1 + ρ := by linarith
  rw [besselK_three_halves_log_eq hρ0, Real.norm_eq_abs, abs_mul,
    abs_of_pos (mul_pos (mul_pos (by positivity) (div_pos h1ρ (pow_pos hρ0 2))) (exp_pos _))]
  have hpref_le : √(π / 2) * ((1 + ρ) / ρ ^ 2) ≤ M₁ := by
    dsimp [M₁]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show (1 + ρ) / ρ ^ 2 = 1 / ρ ^ 2 + 1 / ρ by field_simp [hρ0.ne']]
    exact add_le_add (one_div_le_one_div_of_le (pow_pos ha 2) (pow_le_pow_left₀ ha.le hρ.le 2))
      (one_div_le_one_div_of_le ha hρ.le)
  have hlog_rho : |Real.log ρ| ≤ |Real.log a| + ρ := by
    rcases le_or_gt 1 ρ with h1 | h1
    · rw [abs_of_nonneg (Real.log_nonneg h1)]
      linarith [Real.log_le_sub_one_of_pos hρ0, abs_nonneg (Real.log a)]
    · rw [abs_of_neg (Real.log_neg hρ0 h1)]
      linarith [Real.log_le_log ha hρ.le, le_abs_self (-Real.log a), abs_neg (Real.log a)]
  have hlog_1rho : |Real.log (1 + ρ)| ≤ ρ := by
    rw [abs_of_nonneg (Real.log_nonneg (by linarith))]; linarith [Real.log_le_sub_one_of_pos h1ρ]
  have hlog_bound : |-(1 / 2 : ℝ) * Real.log (2 / π) - ρ + Real.log (1 + ρ) - 3 * Real.log ρ| ≤
      M₂ + 5 * ρ := by
    have t1 := abs_sub (-(1 / 2 : ℝ) * Real.log (2 / π) - ρ + Real.log (1 + ρ)) (3 * Real.log ρ)
    have t2 := abs_add_le (-(1 / 2 : ℝ) * Real.log (2 / π) - ρ) (Real.log (1 + ρ))
    have t3 := abs_sub (-(1 / 2 : ℝ) * Real.log (2 / π)) ρ
    have t4 : |-(1 / 2 : ℝ) * Real.log (2 / π)| = |(1 / 2 : ℝ) * Real.log (2 / π)| := by
      rw [show -(1 / 2 : ℝ) * Real.log (2 / π) = -((1 / 2 : ℝ) * Real.log (2 / π)) by ring,
        abs_neg]
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t1
    rw [abs_of_pos hρ0, t4] at t3; dsimp [M₂]; linarith
  have hexp_bound : (M₂ + 5 * ρ) * Real.exp (-ρ) ≤ (M₂ + 10) * Real.exp ((-1 / 2 : ℝ) * ρ) := by
    have hrho_exp : ρ ≤ 2 * Real.exp (ρ / 2) := by linarith [add_one_le_exp (ρ / 2)]
    have h1le : 1 ≤ Real.exp (ρ / 2) := one_le_exp (by positivity)
    have hexp_split : Real.exp (ρ / 2) * Real.exp (-ρ) = Real.exp ((-1 / 2 : ℝ) * ρ) := by
      rw [← exp_add]; congr 1; ring
    exact (mul_le_mul_of_nonneg_right
      (show M₂ + 5 * ρ ≤ M₂ * Real.exp (ρ / 2) + 5 * (2 * Real.exp (ρ / 2)) by
        nlinarith [show 0 ≤ M₂ by dsimp [M₂]; positivity]) (exp_nonneg _)).trans_eq
      (by rw [show (M₂ * Real.exp (ρ / 2) + 5 * (2 * Real.exp (ρ / 2))) * Real.exp (-ρ) =
        (M₂ + 10) * (Real.exp (ρ / 2) * Real.exp (-ρ)) by ring, hexp_split])
  calc √(π / 2) * ((1 + ρ) / ρ ^ 2) * Real.exp (-ρ) *
        |-(1 / 2 : ℝ) * Real.log (2 / π) - ρ + Real.log (1 + ρ) - 3 * Real.log ρ|
      ≤ M₁ * Real.exp (-ρ) * (M₂ + 5 * ρ) :=
        mul_le_mul (mul_le_mul_of_nonneg_right hpref_le (exp_nonneg _)) hlog_bound
          (abs_nonneg _) (mul_nonneg hM1_nn (exp_nonneg _))
    _ = M₁ * ((M₂ + 5 * ρ) * Real.exp (-ρ)) := by ring
    _ ≤ M₁ * ((M₂ + 10) * Real.exp ((-1 / 2 : ℝ) * ρ)) :=
        mul_le_mul_of_nonneg_left hexp_bound hM1_nn
    _ = M₁ * (M₂ + 10) * Real.exp ((-1 / 2 : ℝ) * ρ) := by ring

/-- Exact closed-form evaluation of the improper order-`3/2` modified Bessel–logarithm integral on
`(a, ∞)` for `a > 0`. -/
theorem integral_besselK_three_halves_log_Ioi {a : ℝ} (ha : 0 < a) :
    (∫ ρ in Set.Ioi a,
        (Real.besselK (3 / 2) ρ / ρ ^ (1 / 2 : ℝ)) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))) =
      √(π / 2) *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - a) -
          3 * Real.cauchyExpIntegral (-a) - Real.exp (-a) -
          (2 * a)⁻¹ * Real.exp (-a) *
            (6 * Real.log a - 2 * Real.log (1 + a) + 6 + Real.log (2 / π))) := by
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (a := a) (f := besselLogAntideriv)
    (fun ρ (hρ : a ≤ ρ) ↦ hasDerivAt_besselLogAntideriv (ha.trans_le hρ))
    (integrableOn_besselK_three_halves_log_Ioi ha) tendsto_besselLogAntideriv_atTop
  rw [hftc, zero_sub]; dsimp [besselLogAntideriv]; ring

private lemma radial_bessel_substitution {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    (∫ r in Ioi (0 : ℝ),
        r * ((Real.besselK (3 / 2) (|u| * √(r ^ 2 + lam ^ 2)) /
            (|u| * √(r ^ 2 + lam ^ 2)) ^ (3 / 2 : ℝ)) *
          Real.log (Real.besselK (3 / 2) (|u| * √(r ^ 2 + lam ^ 2)) /
            (|u| * √(r ^ 2 + lam ^ 2)) ^ (3 / 2 : ℝ)))) =
      (u ^ 2)⁻¹ * ∫ ρ in Ioi (lam * |u|),
        (Real.besselK (3 / 2) ρ / ρ ^ (1 / 2 : ℝ)) *
          Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ)) := by
  have hau : 0 < |u| := abs_pos.mpr hu
  set φ : ℝ → ℝ := fun r ↦ |u| * √(r ^ 2 + lam ^ 2)
  have hφ_pos : ∀ r : ℝ, 0 < φ r := fun r ↦ mul_pos hau (sqrt_pos.mpr (by positivity))
  set g : ℝ → ℝ := fun ρ ↦
    (Real.besselK (3 / 2) ρ / ρ ^ (1 / 2 : ℝ)) *
      Real.log (Real.besselK (3 / 2) ρ / ρ ^ (3 / 2 : ℝ))
  have hφ_deriv : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt φ (u ^ 2 * r / φ r) (Ioi 0) r := by
    intro r _
    have hsq : HasDerivAt (fun x : ℝ ↦ x ^ 2 + lam ^ 2) (2 * r) r := by
      simpa using (hasDerivAt_pow 2 r).add_const (lam ^ 2)
    refine ((hsq.sqrt (by positivity)).const_mul |u|).hasDerivWithinAt.congr_deriv ?_
    dsimp [φ]; field_simp [hau.ne', (sqrt_pos.mpr (by positivity : 0 < r ^ 2 + lam ^ 2)).ne']
    rw [sq_abs]; ring
  have hφ_inj : InjOn φ (Ioi 0) := by
    intro r₁ (hr₁ : 0 < r₁) r₂ (hr₂ : 0 < r₂) heq
    have hsq1 : √(r₁ ^ 2 + lam ^ 2) = √(r₂ ^ 2 + lam ^ 2) := mul_left_cancel₀ hau.ne' heq
    have hsq2 : r₁ ^ 2 + lam ^ 2 = r₂ ^ 2 + lam ^ 2 := by
      rw [← sq_sqrt (by positivity : 0 ≤ r₁ ^ 2 + lam ^ 2), hsq1, sq_sqrt (by positivity)]
    nlinarith
  have hφ_img : φ '' Ioi (0 : ℝ) = Ioi (lam * |u|) := by
    ext ρ; simp only [mem_image, mem_Ioi]; refine ⟨?_, ?_⟩
    · rintro ⟨r, hr, rfl⟩; dsimp [φ]; rw [mul_comm lam |u|]
      refine mul_lt_mul_of_pos_left ?_ hau
      conv_lhs => rw [← sqrt_sq hlam.le]
      exact sqrt_lt_sqrt (by positivity) (by nlinarith [sq_pos_of_pos hr])
    · intro hρ
      have hdiv_gt : lam < ρ / |u| := (lt_div_iff₀ hau).mpr (by linarith)
      have hrad_pos : 0 < (ρ / |u|) ^ 2 - lam ^ 2 := by nlinarith
      refine ⟨√((ρ / |u|) ^ 2 - lam ^ 2), sqrt_pos.mpr hrad_pos, ?_⟩
      dsimp [φ]; rw [sq_sqrt hrad_pos.le, sub_add_cancel, sqrt_sq (hlam.trans hdiv_gt).le]
      field_simp [hau.ne']
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hφ_deriv hφ_inj g
  have hjac_simp : (∫ r in Ioi (0 : ℝ), |u ^ 2 * r / φ r| • g (φ r)) =
      u ^ 2 * ∫ r in Ioi (0 : ℝ),
        r * ((Real.besselK (3 / 2) (φ r) / (φ r) ^ (3 / 2 : ℝ)) *
          Real.log (Real.besselK (3 / 2) (φ r) / (φ r) ^ (3 / 2 : ℝ))) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hd_pos : 0 < u ^ 2 * r / φ r := div_pos (mul_pos (sq_pos_of_ne_zero hu) hr) (hφ_pos r)
    dsimp only [smul_eq_mul, g]; rw [abs_of_pos hd_pos]
    have hrpow : (φ r) ^ (3 / 2 : ℝ) = φ r * (φ r) ^ (1 / 2 : ℝ) := by
      conv_lhs => rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num]
      rw [rpow_add (hφ_pos r), rpow_one]
    rw [hrpow]; field_simp [(hφ_pos r).ne', (rpow_pos_of_pos (hφ_pos r) (1 / 2 : ℝ)).ne']
  rw [hφ_img, hjac_simp] at hjac; rw [hjac, inv_mul_cancel_left₀ (pow_ne_zero 2 hu)]

/-- Closed-form Shannon differential entropy (in nats) of the 3D VDFAP noise density
`vdfapPDF 2 u lam` (`d = 2`) for `u ≠ 0` and `lam > 0`. -/
theorem shannonDiffEntropy_vdfapPDF_two {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    shannonDiffEntropy (vdfapPDF 2 u lam) =
      Real.log (2 * π * Real.exp 3) + 2 * Real.log lam - Real.log (1 + lam * |u|) -
        lam * |u| * Real.exp (lam * |u|) *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - lam * |u|) -
            3 * Real.cauchyExpIntegral (-lam * |u|)) := by
  have hau : 0 < |u| := abs_pos.mpr hu
  set a : ℝ := lam * |u|; have ha : 0 < a := mul_pos hlam hau
  set c : ℝ := 2 * lam * (|u| / √(2 * π)) ^ 3 * Real.exp a
  have hc : 0 < c := by dsimp [c]; positivity
  set φ : ℝ → ℝ := fun r ↦ |u| * √(r ^ 2 + lam ^ 2)
  set F : ℝ → ℝ := fun r ↦ Real.besselK (3 / 2) (φ r) / (φ r) ^ (3 / 2 : ℝ)
  have hφ_pos : ∀ r : ℝ, 0 < φ r := fun r ↦ mul_pos hau (sqrt_pos.mpr (by positivity))
  have hF_pos : ∀ r : ℝ, 0 < F r := fun r ↦
    div_pos (Real.besselK_pos _ (hφ_pos r)) (rpow_pos_of_pos (hφ_pos r) _)
  have hpdf_eq : ∀ n : EuclideanSpace ℝ (Fin 2), vdfapPDF 2 u lam n = c * F ‖n‖ := fun n ↦ by
    rw [vdfapPDF_def]; norm_num [c, F, φ, a]
  have hint_tot := integrable_mul_log_vdfapPDF 2 hu hlam
  have hint_pdf := integrable_vdfapPDF 2 hu hlam
  have hsplit : (fun n : EuclideanSpace ℝ (Fin 2) ↦
      vdfapPDF 2 u lam n * Real.log (vdfapPDF 2 u lam n)) =
      fun n ↦ Real.log c * vdfapPDF 2 u lam n + c * (F ‖n‖ * Real.log (F ‖n‖)) := funext fun n ↦ by
    rw [hpdf_eq n, Real.log_mul hc.ne' (hF_pos ‖n‖).ne']; ring
  have hint_rad : Integrable (fun n : EuclideanSpace ℝ (Fin 2) ↦ F ‖n‖ * Real.log (F ‖n‖))
      volume := by
    refine ((hint_tot.sub (hint_pdf.const_mul (Real.log c))).const_mul c⁻¹).congr
      (Eventually.of_forall fun n ↦ ?_)
    dsimp only [Pi.sub_apply]
    rw [congrFun hsplit n, add_sub_cancel_left, inv_mul_cancel_left₀ hc.ne']
  have hF_cont : Continuous F := by
    have hφ_cont : Continuous φ := by dsimp [φ]; fun_prop
    exact ((Real.contDiffOn_besselK_Ioi (3 / 2)).continuousOn.comp_continuous hφ_cont hφ_pos).div
      (hφ_cont.rpow_const fun _ ↦ Or.inr (by norm_num)) fun r ↦ (rpow_pos_of_pos (hφ_pos r) _).ne'
  have hpolar : (∫ n : EuclideanSpace ℝ (Fin 2), F ‖n‖ * Real.log (F ‖n‖)) =
      2 * π * ∫ r in Ioi (0 : ℝ), r * (F r * Real.log (F r)) := by
    rw [MeasureTheory.integral_comp_norm (V := EuclideanSpace ℝ (Fin 2))
        (h := fun r ↦ F r * Real.log (F r))
        (hF_cont.mul (hF_cont.log fun r ↦ (hF_pos r).ne')).measurable hint_rad,
      finrank_euclideanSpace_fin, EuclideanSpace.volume_ball_fin_two,
      show (2 : ℕ) - 1 = 1 from rfl]
    simp only [Nat.cast_ofNat, ENNReal.ofReal_one, one_pow, one_mul,
      ENNReal.toReal_ofReal pi_pos.le, pow_one]
  have hent_split : shannonDiffEntropy (vdfapPDF 2 u lam) =
      -Real.log c - (c * (2 * π * ((u ^ 2)⁻¹ * √(π / 2)))) *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - a) -
          3 * Real.cauchyExpIntegral (-a) - Real.exp (-a) -
          (2 * a)⁻¹ * Real.exp (-a) *
            (6 * Real.log a - 2 * Real.log (1 + a) + 6 + Real.log (2 / π))) := by
    rw [shannonDiffEntropy_def, hsplit,
      integral_add (hint_pdf.const_mul (Real.log c)) (hint_rad.const_mul c),
      integral_const_mul, integral_const_mul, integral_vdfapPDF 2 hu hlam, mul_one, hpolar]
    dsimp only [F, φ]
    rw [radial_bessel_substitution hu hlam, integral_besselK_three_halves_log_Ioi ha]
    dsimp only [a]; ring
  have hc_pref : c * (2 * π * ((u ^ 2)⁻¹ * √(π / 2))) = a * Real.exp a := by
    dsimp [c, a]
    have hsqrt2pi : (√(2 * π)) ^ 3 = 2 * π * (√2 * √π) := by
      rw [pow_succ, sq_sqrt (by positivity), sqrt_mul two_pos.le]
    rw [div_pow, hsqrt2pi, sqrt_div pi_pos.le 2,
      show |u| ^ 3 = u ^ 2 * |u| by rw [pow_succ, sq_abs]]
    field_simp [hu, pi_pos.ne', (sqrt_pos.mpr two_pos).ne', (sqrt_pos.mpr pi_pos).ne']
    ring_nf; rw [sq_sqrt two_pos.le]
  have hlog_c : Real.log c = Real.log lam + 3 * Real.log |u| + a -
      (1 / 2 : ℝ) * Real.log 2 - (3 / 2 : ℝ) * Real.log π := by
    dsimp [c]
    rw [Real.log_mul (by positivity) (exp_pos _).ne', Real.log_exp,
      Real.log_mul (mul_pos two_pos hlam).ne' (pow_pos (div_pos hau (by positivity)) 3).ne',
      Real.log_mul two_pos.ne' hlam.ne', Real.log_pow,
      Real.log_div hau.ne' (sqrt_pos.mpr (by positivity)).ne',
      Real.log_sqrt (by positivity), Real.log_mul two_pos.ne' pi_pos.ne']; ring
  have hexp_cancel : Real.exp a * Real.exp (-a) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  rw [hent_split, hc_pref, hlog_c, Real.log_mul (mul_pos two_pos pi_pos).ne' (exp_pos 3).ne',
    Real.log_mul two_pos.ne' pi_pos.ne', Real.log_exp, Real.log_div two_pos.ne' pi_pos.ne']
  have hexpand : a * Real.exp a *
        (Real.exp 1 * Real.cauchyExpIntegral (-1 - a) -
          3 * Real.cauchyExpIntegral (-a) - Real.exp (-a) -
          (2 * a)⁻¹ * Real.exp (-a) *
            (6 * Real.log a - 2 * Real.log (1 + a) + 6 + (Real.log 2 - Real.log π))) =
      a * Real.exp a *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - a) - 3 * Real.cauchyExpIntegral (-a)) -
        a * (Real.exp a * Real.exp (-a)) -
        (a * (2 * a)⁻¹) * (Real.exp a * Real.exp (-a)) *
          (6 * Real.log a - 2 * Real.log (1 + a) + 6 + (Real.log 2 - Real.log π)) := by ring
  rw [hexpand, hexp_cancel, show a * (2 * a)⁻¹ = 1 / 2 by field_simp [ha.ne'],
    Real.log_mul hlam.ne' hau.ne']
  dsimp only [a]; rw [show -(lam * |u|) = -lam * |u| by ring]; ring

end ThreeDimEntropy

/-! ### Appendix C: Ancillary Functions `g`, `h_0`, Luke's Inequality, and Monotonicity -/

section AncillaryMonotonicity

/-- Ancillary exponential-integral combination
`g(s) = s e^{s + 1} Ei(-(s + 1)) - 3 s e^s Ei(-s)` governing the derivative of `h_0`. -/
def vdfapAncillaryG (s : ℝ) : ℝ :=
  s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) -
    3 * s * Real.exp s * Real.cauchyExpIntegral (-s)

/-- Definitional unfolding of `vdfapAncillaryG`. -/
theorem vdfapAncillaryG_def (s : ℝ) :
    vdfapAncillaryG s =
      s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) -
        3 * s * Real.exp s * Real.cauchyExpIntegral (-s) := rfl

/-- Ancillary scale-entropy function `h_0(s) = 2 log s - log (1 + s) - g(s)` for 3D VDFAP noise. -/
def vdfapAncillaryH0 (s : ℝ) : ℝ :=
  2 * Real.log s - Real.log (1 + s) - vdfapAncillaryG s

/-- Definitional unfolding of `vdfapAncillaryH0`. -/
theorem vdfapAncillaryH0_def (s : ℝ) :
    vdfapAncillaryH0 s = 2 * Real.log s - Real.log (1 + s) - vdfapAncillaryG s := rfl

/-- Direct exponential-integral expression for `vdfapAncillaryH0`:
`h_0(s) = 2 log s - log (1 + s) - s e^s (e Ei(-1 - s) - 3 Ei(-s))`. -/
theorem vdfapAncillaryH0_eq (s : ℝ) :
    vdfapAncillaryH0 s =
      2 * Real.log s - Real.log (1 + s) -
        s * Real.exp s *
          (Real.exp 1 * Real.cauchyExpIntegral (-1 - s) -
            3 * Real.cauchyExpIntegral (-s)) := by
  rw [vdfapAncillaryH0_def, vdfapAncillaryG_def, Real.exp_add s 1, show -(s + 1) = -1 - s by ring]
  ring

/-- Representation of the 3D VDFAP differential entropy via `vdfapAncillaryH0` (`u ≠ 0`, `lam > 0`):
`h(VDFAP^{(2)}(u, λ)) = h_0(|u| λ) + log (2π e^3) - 2 log |u|`. -/
theorem shannonDiffEntropy_vdfapPDF_two_eq_h0 {u lam : ℝ} (hu : u ≠ 0) (hlam : 0 < lam) :
    shannonDiffEntropy (vdfapPDF 2 u lam) =
      vdfapAncillaryH0 (|u| * lam) + Real.log (2 * π * Real.exp 3) - 2 * Real.log |u| := by
  rw [shannonDiffEntropy_vdfapPDF_two hu hlam, vdfapAncillaryH0_eq,
    Real.log_mul (abs_pos.mpr hu).ne' hlam.ne', show |u| * lam = lam * |u| by ring,
    show -(lam * |u|) = -lam * |u| by ring]; ring

/-- Exact derivative of `vdfapAncillaryG` on `(0, ∞)`:
`g'(s) = ((s + 1) / s) * g(s) + s / (s + 1) - 3`. -/
theorem hasDerivAt_vdfapAncillaryG {s : ℝ} (hs : 0 < s) :
    HasDerivAt vdfapAncillaryG ((s + 1) / s * vdfapAncillaryG s + s / (s + 1) - 3) s := by
  have hs1 : 0 < s + 1 := by linarith
  have hd_s_exp1 : HasDerivAt (fun x : ℝ ↦ x * Real.exp (x + 1))
      ((1 + s) * Real.exp (s + 1)) s :=
    ((hasDerivAt_id' s).mul (((hasDerivAt_id' s).add_const 1).exp)).congr_deriv (by ring)
  have hd_ei1 : HasDerivAt (fun x : ℝ ↦ Real.cauchyExpIntegral (-(x + 1)))
      (Real.exp (-(s + 1)) / (s + 1)) s := by
    have h := (Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr hs1.ne')).comp s
      (((hasDerivAt_id' s).add_const 1).neg)
    exact h.congr_deriv (by field_simp [hs1.ne'])
  have hd_s_exp0 : HasDerivAt (fun x : ℝ ↦ 3 * x * Real.exp x)
      (3 * (1 + s) * Real.exp s) s :=
    (((hasDerivAt_id' s).const_mul 3).mul (Real.hasDerivAt_exp s)).congr_deriv (by ring)
  have hd_ei0 : HasDerivAt (fun x : ℝ ↦ Real.cauchyExpIntegral (-x)) (Real.exp (-s) / s) s := by
    have h := (Real.hasDerivAt_cauchyExpIntegral (neg_ne_zero.mpr hs.ne')).comp s (hasDerivAt_neg s)
    exact h.congr_deriv (by field_simp [hs.ne'])
  have hd := (hd_s_exp1.mul hd_ei1).sub (hd_s_exp0.mul hd_ei0)
  change HasDerivAt vdfapAncillaryG _ s at hd
  refine hd.congr_deriv ?_
  have hexp1 : Real.exp (s + 1) * Real.exp (-(s + 1)) = 1 := by
    rw [← exp_add, add_neg_cancel, exp_zero]
  have hexp0 : Real.exp s * Real.exp (-s) = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
  have ht1 : s * Real.exp (s + 1) * (Real.exp (-(s + 1)) / (s + 1)) = s / (s + 1) := by
    rw [mul_div_assoc', mul_assoc, hexp1, mul_one]
  have ht2 : 3 * s * Real.exp s * (Real.exp (-s) / s) = 3 := by
    calc 3 * s * Real.exp s * (Real.exp (-s) / s)
        = 3 * s * (Real.exp s * Real.exp (-s)) / s := by ring
      _ = 3 := by rw [hexp0, mul_one]; exact mul_div_cancel_right₀ 3 hs.ne'
  rw [ht1, ht2, vdfapAncillaryG_def]; field_simp [hs.ne', hs1.ne']; ring

/-- Exact derivative of `vdfapAncillaryH0` on `(0, ∞)`:
`h_0'(s) = ((s + 1) / s) * (2 - g(s))`. -/
theorem hasDerivAt_vdfapAncillaryH0 {s : ℝ} (hs : 0 < s) :
    HasDerivAt vdfapAncillaryH0 ((s + 1) / s * (2 - vdfapAncillaryG s)) s := by
  have hs1 : 0 < 1 + s := by linarith
  have hd_log1 : HasDerivAt (fun x : ℝ ↦ 2 * Real.log x) (2 / s) s :=
    ((hasDerivAt_log hs.ne').const_mul 2).congr_deriv (by ring)
  have hd_log2 : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + s)) s :=
    (((hasDerivAt_id' s).const_add 1).log hs1.ne').congr_deriv (by ring)
  have hd := (hd_log1.sub hd_log2).sub (hasDerivAt_vdfapAncillaryG hs)
  change HasDerivAt vdfapAncillaryH0 _ s at hd
  refine hd.congr_deriv ?_
  field_simp [hs.ne', hs1.ne', (show s + 1 ≠ 0 by linarith)]; ring

private lemma pos_of_hasDerivAt_neg_Ioi {f f' : ℝ → ℝ}
    (hderiv : ∀ x > 0, HasDerivAt f (f' x) x) (hneg : ∀ x > 0, f' x < 0)
    (hlim : Tendsto f atTop (𝓝 0)) {s : ℝ} (hs : 0 < s) : 0 < f s := by
  have hanti : StrictAntiOn f (Ioi 0) :=
    strictAntiOn_of_deriv_neg (convex_Ioi 0)
      (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) fun x hx ↦ by
        rw [interior_Ioi, mem_Ioi] at hx; exact (hderiv x hx).deriv ▸ hneg x hx
  have hs1 : 0 < s + 1 := by linarith
  have hlt : f (s + 1) < f s := hanti hs hs1 (by linarith)
  have hnn : 0 ≤ f (s + 1) := le_of_tendsto hlim ((eventually_ge_atTop (s + 1)).mono fun _ hx ↦
    hanti.antitoneOn hs1 (hs1.trans_le hx) hx)
  linarith

/-- **Luke's bilateral exponential-integral inequality**: for every `s > 0`,
`s / (s + 1) < -s * e^s * Ei(-s) < (s + 1) / (s + 2)`. -/
theorem luke_cauchyExpIntegral_bounds {s : ℝ} (hs : 0 < s) :
    s / (s + 1) < -s * Real.exp s * Real.cauchyExpIntegral (-s) ∧
      -s * Real.exp s * Real.cauchyExpIntegral (-s) < (s + 1) / (s + 2) := by
  rw [Real.cauchyExpIntegral_neg_eq_neg_expIntegralE1 hs,
    show -s * Real.exp s * -Real.expIntegralE1 s = s * Real.exp s * Real.expIntegralE1 s by ring]
  let F₁ : ℝ → ℝ := fun x ↦ Real.expIntegralE1 x - Real.exp (-x) / (x + 1)
  have hF₁_deriv : ∀ x > 0, HasDerivAt F₁ (-Real.exp (-x) / (x * (x + 1) ^ 2)) x := fun x hx ↦ by
    have hx1 : 0 < x + 1 := by linarith
    have hd_num : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
      simpa using (hasDerivAt_neg x).exp
    exact ((Real.hasDerivAt_expIntegralE1 hx).sub
      (hd_num.div ((hasDerivAt_id' x).add_const 1) hx1.ne')).congr_deriv
      (by field_simp [hx.ne', hx1.ne']; ring)
  have hF₁_lim : Tendsto F₁ atTop (𝓝 0) := by
    have h2 : Tendsto (fun x : ℝ ↦ Real.exp (-x) / (x + 1)) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_exp_neg_atTop_nhds_zero
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
      rw [Real.norm_of_nonneg (div_nonneg (exp_nonneg _) (by linarith))]
      exact div_le_self (exp_nonneg _) (by linarith)
    simpa [F₁] using tendsto_expIntegralE1_atTop.sub h2
  have hF₁_pos : 0 < F₁ s := pos_of_hasDerivAt_neg_Ioi hF₁_deriv
    (fun x hx ↦ div_neg_of_neg_of_pos (neg_neg_of_pos (exp_pos _)) (by positivity)) hF₁_lim hs
  let F₂ : ℝ → ℝ := fun x ↦ Real.exp (-x) * (x + 1) / (x * (x + 2)) - Real.expIntegralE1 x
  have hF₂_deriv : ∀ x > 0, HasDerivAt F₂ (-2 * Real.exp (-x) / (x ^ 2 * (x + 2) ^ 2)) x :=
    fun x hx ↦ by
      have hx2 : 0 < x + 2 := by linarith
      have hd_e : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_neg x).exp
      have hd_num : HasDerivAt (fun u : ℝ ↦ Real.exp (-u) * (u + 1)) (-x * Real.exp (-x)) x :=
        (hd_e.mul ((hasDerivAt_id' x).add_const 1)).congr_deriv (by ring)
      have hd_den : HasDerivAt (fun u : ℝ ↦ u * (u + 2)) (2 * x + 2) x :=
        ((hasDerivAt_id' x).mul ((hasDerivAt_id' x).add_const 2)).congr_deriv (by ring)
      exact ((hd_num.div hd_den (mul_pos hx hx2).ne').sub
        (Real.hasDerivAt_expIntegralE1 hx)).congr_deriv (by field_simp [hx.ne', hx2.ne']; ring)
  have hF₂_lim : Tendsto F₂ atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ ↦ Real.exp (-x) * (x + 1) / (x * (x + 2))) atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ tendsto_exp_neg_atTop_nhds_zero
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
      have hx0 : 0 < x := zero_lt_one.trans_le hx
      rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      exact mul_le_mul_of_nonneg_left (by nlinarith) (exp_nonneg _)
    simpa [F₂] using h1.sub tendsto_expIntegralE1_atTop
  have hF₂_pos : 0 < F₂ s := pos_of_hasDerivAt_neg_Ioi hF₂_deriv
    (fun x hx ↦ div_neg_of_neg_of_pos (by linarith [exp_pos (-x)]) (by positivity)) hF₂_lim hs
  have hexp_cancel : s * Real.exp s * Real.exp (-s) = s := by
    rw [mul_assoc, ← exp_add, add_neg_cancel, exp_zero, mul_one]
  refine ⟨?_, ?_⟩
  · calc s / (s + 1)
        = s * Real.exp s * (Real.exp (-s) / (s + 1)) := by rw [mul_div_assoc', hexp_cancel]
      _ < s * Real.exp s * Real.expIntegralE1 s :=
          mul_lt_mul_of_pos_left (sub_pos.mp hF₁_pos) (mul_pos hs (exp_pos s))
  · calc s * Real.exp s * Real.expIntegralE1 s
        < s * Real.exp s * (Real.exp (-s) * (s + 1) / (s * (s + 2))) :=
          mul_lt_mul_of_pos_left (sub_pos.mp hF₂_pos) (mul_pos hs (exp_pos s))
      _ = (s * Real.exp s * Real.exp (-s)) * (s + 1) / (s * (s + 2)) := by ring
      _ = (s + 1) / (s + 2) := by rw [hexp_cancel]; exact mul_div_mul_left (s + 1) (s + 2) hs.ne'

/-- Rational upper bound `g(s) < (2s + 3) / (s + 2)` for every `s > 0`. -/
theorem vdfapAncillaryG_lt_frac {s : ℝ} (hs : 0 < s) :
    vdfapAncillaryG s < (2 * s + 3) / (s + 2) := by
  have hs1 : 0 < s + 1 := by linarith
  have hs2 : 0 < s + 2 := by linarith
  have hl_s := (luke_cauchyExpIntegral_bounds hs).2
  have hl_s1 := (luke_cauchyExpIntegral_bounds hs1).1
  rw [show s + 1 + 1 = s + 2 by ring] at hl_s1
  have hterm1 : s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) < -(s / (s + 2)) := by
    have hmul := mul_lt_mul_of_pos_left hl_s1 (div_pos hs hs1)
    have h1 : s / (s + 1) * ((s + 1) / (s + 2)) = s / (s + 2) := by field_simp [hs1.ne', hs2.ne']
    have h2 : s / (s + 1) * (-(s + 1) * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1))) =
        -(s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1))) := by field_simp [hs1.ne']
    rw [h1, h2] at hmul; linarith
  rw [vdfapAncillaryG_def]
  calc s * Real.exp (s + 1) * Real.cauchyExpIntegral (-(s + 1)) -
        3 * s * Real.exp s * Real.cauchyExpIntegral (-s)
      < -(s / (s + 2)) + 3 * ((s + 1) / (s + 2)) := by linarith
    _ = (2 * s + 3) / (s + 2) := by field_simp [hs2.ne']; ring

/-- Uniform strict upper bound `g(s) < 2` for every `s > 0`. -/
theorem vdfapAncillaryG_lt_two {s : ℝ} (hs : 0 < s) :
    vdfapAncillaryG s < 2 :=
  (vdfapAncillaryG_lt_frac hs).trans ((div_lt_iff₀ (by linarith)).mpr (by linarith))

/-- Continuity of `vdfapAncillaryH0` on `(0, ∞)`. -/
theorem continuousOn_vdfapAncillaryH0 :
    ContinuousOn vdfapAncillaryH0 (Set.Ioi 0) :=
  fun _ hs ↦ (hasDerivAt_vdfapAncillaryH0 hs).continuousAt.continuousWithinAt

/-- Strict monotonicity of `vdfapAncillaryH0` on `(0, ∞)`. -/
theorem strictMonoOn_vdfapAncillaryH0 :
    StrictMonoOn vdfapAncillaryH0 (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) continuousOn_vdfapAncillaryH0 fun s hs ↦ ?_
  rw [interior_Ioi, mem_Ioi] at hs; rw [(hasDerivAt_vdfapAncillaryH0 hs).deriv]
  exact mul_pos (div_pos (by linarith) hs) (sub_pos.mpr (vdfapAncillaryG_lt_two hs))

end AncillaryMonotonicity

end Papers.arxiv_2306_08353
end
