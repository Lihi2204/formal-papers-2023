module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitris Selimis, Kostas P. Peppas, George
   C. Alexandropoulos, Fotis I. Lazarakis, "On the Performance Analysis of RIS-Empowered
   Communications Over Nakagami-m Fading", arXiv:2309.11893 (v1),
   https://arxiv.org/abs/2309.11893. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import PaperLib.Analysis.SpecialFunctions.Hypergeometric.KummerAsymptotics
public import PaperLib.Probability.GaussianTail.MillsRatio
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Exponential
public import Papers.arxiv_2309_11893.OPSLargeN
public import Papers.arxiv_2309_11893.OPSSNRStatistics
public import Papers.arxiv_2309_11893.RPSInversion
public import Papers.arxiv_2309_11893.RPSInversionPositivity
public import Papers.arxiv_2309_11893.RPSSNRStatistics
public import Papers.arxiv_2309_11893.SystemModel
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Outage Probability, Average BER, and Diversity Order Analysis

This module formalizes Sections IV-A (Outage Probability), IV-B (Average Bit Error Rate,
Eqs. (13)–(15) and the unnumbered $P_{be, C}$ display), and IV-C (Diversity Order Analysis,
Eq. (16)) of Selimis, Peppas, Alexandropoulos, and Lazarakis, *On the Performance Analysis of
RIS-Empowered Communications Over Nakagami-$m$ Fading* (`arXiv:2309.11893v1`).

## Main declarations

- `outageProb`, `outageProb_eq_cdf`, `opsOutageProb_le_rpsOutageProb`: Outage probability
  $P_{\mathrm{out}} = F_\gamma(\gamma_{\mathrm{th}})$ and domination $P_{\mathrm{out}, C} \le
  P_{\mathrm{out}, R}$.
- `rpsLargeNOutageProb`, `opsLargeNOutageProb`: Closed-form large-$N$ outage probabilities.
- `averageBERFromCDF`, `bpskBERParams`, `bfskBERParams`, `bdpskBERParams`: CDF-based average BER
  integral (Eq. (13)).
- `averageBERFromCDF_rpsCDFIntegral_eq_fubini`, `inner_besselJ_one_gamma_integral`,
  `rpsBERSingleIntegral`, `averageBERFromCDF_rpsCDFIntegral_eq_single`: Fubini interchange
  (Eq. (14)), Gradshteyn–Ryzhik Eq. (6.621/1) Bessel-$J_1$ Mellin–Laplace identity, single-integral
  RPS BER formula (Eq. (15)) with repaired $q^{-1}$ prefactor, and
  `rpsBER_prefactor_erratum_counterexample`.
- `rpsLargeNBER`, `rpsLargeNBER_eq_averageBER`: Large-$N$ closed-form RPS BER
  $0.5 - 0.5 q^p (q + 0.5\sigma_1^{-2})^{-p}$.
- `opsBERIntegral`, `integral_inv_mul_exp_neg_sq_div_two_mul_sin`,
  `opsBERIntegral_eq_integral_gaussianQ`, `integral_gaussianQ_eq_averageBERFromCDF`,
  `opsBERIntegral_eq_averageBERFromCDF_sq`: Annamalai–Tellambura–Bhargava CHF-based OPS BER
  integral (unnumbered display after Eq. (15), citing [19, eq. (19)]) and equivalence to the
  $Q$-function expectation and Eq. (13).
- `tendsto_mul_rpsBERSingleIntegral_atTop`, `rpsDiversityOrder_eq_one`,
  `rpsDiversityOrder_rayleigh_eq_one`, `opsDiversityOrder`, `opsDiversityOrderPaper`,
  `rpsDiversityOrder_lt_opsDiversityOrder`: High-SNR RPS limit (Eq. (16)) proving diversity
  order $1$ independent of $N$ and fading parameters (with Rayleigh witness), contrasted with the
  true OPS diversity order $\sum_{n=1}^N \min\{m_{h_n}, m_{g_n}\}$ and the paper's stated formula
  $\min\{\sum_{n=1}^N m_{h_n}, \sum_{n=1}^N m_{g_n}\}$.

## Source correspondence

- Section IV-A (`RISCOMMLsubmitted.tex:194-195`): `outageProb`, `opsOutageProb_le_rpsOutageProb`,
  `rpsLargeNOutageProb`, `opsLargeNOutageProb`.
- Section IV-B (`RISCOMMLsubmitted.tex:196-225`), Eqs. (13)–(15) and unnumbered $P_{be, C}$
  display: `averageBERFromCDF`, `rpsBERSingleIntegral`, `rpsLargeNBER`, `opsBERIntegral`.
- Section IV-C (`RISCOMMLsubmitted.tex:226-235`), Eq. (16): `rpsDiversityOrder_eq_one`,
  `rpsDiversityOrder_rayleigh_eq_one`, `opsDiversityOrder`, `opsDiversityOrderPaper`,
  `rpsDiversityOrder_lt_opsDiversityOrder`.

## Formalization Notes

- `RISCOMMLsubmitted.tex:195`: the prose describes $P_{\mathrm{out}}$ as the probability that the
  instantaneous SNR `"does not fall below"` $\gamma_{\mathrm{th}}$, whereas the accompanying
  mathematical definition $P_{\mathrm{out}} = F_\gamma(\gamma_{\mathrm{th}})$ is the lower-tail
  probability $\mathbb{P}(\gamma \le \gamma_{\mathrm{th}})$.
- `RISCOMMLsubmitted.tex:212` (Eq. (15)) and `230` (Eq. (16)): the prefactor of $P_{be,R}$ is
  printed as $p q^{1-p} / (4\rho)$ instead of $p q^{-1} / (4\rho) = p / (4 q \rho)$ (missing the
  $q^p$ factor from Eq. (13) when cancelling $q^{p+1}$); see
  `rpsBER_prefactor_erratum_counterexample`.
- `RISCOMMLsubmitted.tex:222` (unnumbered $P_{be, C}$ display after Eq. (15)): prints
  $\Psi_{\gamma_R}(\sqrt{2a\rho}\,t)$ instead of $\Psi_{\gamma_C}(\sqrt{2a\rho}\,t)$ (the CHF of
  the OPS amplitude $\sqrt{\gamma_C/\rho}$).
-/

namespace Papers.arxiv_2309_11893

open MeasureTheory ProbabilityTheory Set Real Finset Filter Topology
open scoped NNReal Nat

public section

/-! ### Outage Probability (Section IV-A) -/

/-- Outage probability $P_{\mathrm{out}} = \mathbb{P}(\gamma \le \gamma_{\mathrm{th}})$ at
outage threshold $\gamma_{\mathrm{th}}$ (Section IV-A, `RISCOMMLsubmitted.tex:195`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def outageProb {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀)
    (γ : Ω₀ → ℝ) (γ_th : ℝ) : ℝ :=
  P.real {ω | γ ω ≤ γ_th}

/-- Unfolding lemma for `outageProb`. -/
theorem outageProb_def {Ω₀ : Type*} [MeasurableSpace Ω₀] (P : Measure Ω₀) (γ : Ω₀ → ℝ)
    (γ_th : ℝ) :
    outageProb P γ γ_th = P.real {ω | γ ω ≤ γ_th} :=
  rfl

/-- Outage probability coincides with the cumulative distribution function
$P_{\mathrm{out}} = F_\gamma(\gamma_{\mathrm{th}})$ for any measurable SNR random variable
$\gamma$ on a probability space (Section IV-A). -/
theorem outageProb_eq_cdf {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {γ : Ω₀ → ℝ} (hγ : AEMeasurable γ P) (γ_th : ℝ) :
    outageProb P γ γ_th = cdf (P.map γ) γ_th := by
  have hprob : IsProbabilityMeasure (P.map γ) :=
    (Measure.isProbabilityMeasure_map_iff hγ).mpr ‹IsProbabilityMeasure P›
  rw [outageProb_def, cdf_eq_real]
  simp only [measureReal_def, Measure.map_apply_of_aemeasurable hγ measurableSet_Iic]
  rfl

/-- Because $\gamma_R(\omega) \le \gamma_C(\omega)$ pointwise (`rpsSNR_le_opsSNR`), Optimal Phase
Shifting achieves a lower or equal outage probability $P_{\mathrm{out}, C} \le P_{\mathrm{out}, R}$
at every outage threshold $\gamma_{\mathrm{th}}$. -/
theorem opsOutageProb_le_rpsOutageProb {Ω₀ ι : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsFiniteMeasure P] (s : Finset ι) (ρ : ℝ) (hρ : 0 ≤ ρ)
    (hd : Ω₀ → ℝ) (h g : ι → Ω₀ → ℝ) (phiD : Ω₀ → ℝ) (phase : ι → Ω₀ → ℝ)
    (hhd : ∀ ω, 0 ≤ hd ω) (hh : ∀ n ∈ s, ∀ ω, 0 ≤ h n ω) (hg : ∀ n ∈ s, ∀ ω, 0 ≤ g n ω)
    (γ_th : ℝ) :
    outageProb P (fun ω ↦ opsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (hd ω)) γ_th ≤
      outageProb P (fun ω ↦ rpsSNR s ρ (fun n ↦ h n ω) (fun n ↦ g n ω) (fun n ↦ phase n ω)
        (hd ω) (phiD ω)) γ_th := by
  rw [outageProb_def, outageProb_def]
  refine measureReal_mono (fun ω hω ↦ ?_) (measure_ne_top P _)
  exact (rpsSNR_le_opsSNR s hρ (fun n hn ↦ hh n hn ω)
    (fun n hn ↦ hg n hn ω) (fun n ↦ phase n ω) (hhd ω) (phiD ω)).trans hω

/-- Large-$N$ closed-form RPS outage probability
$P_{\mathrm{out}, R} = 1 - \exp(-\gamma_{\mathrm{th}} / (2\sigma_1^2))$ (Section IV-A). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsLargeNOutageProb (N : ℕ) (ρ ΩH ΩG γ_th : ℝ) : ℝ :=
  1 - Real.exp (-γ_th / (2 * rpsLargeNVariance N ρ ΩH ΩG))

/-- Unfolding lemma for `rpsLargeNOutageProb`. -/
theorem rpsLargeNOutageProb_def (N : ℕ) (ρ ΩH ΩG γ_th : ℝ) :
    rpsLargeNOutageProb N ρ ΩH ΩG γ_th =
      1 - Real.exp (-γ_th / (2 * rpsLargeNVariance N ρ ΩH ΩG)) :=
  rfl

/-- Large-$N$ closed-form OPS outage probability
$P_{\mathrm{out}, C} = Q(\sqrt{\xi} - \sqrt{\gamma_{\mathrm{th}} s}) -
Q(\sqrt{\xi} + \sqrt{\gamma_{\mathrm{th}} s})$ (Section IV-A & Eq. (12)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsLargeNOutageProb (N : ℕ) (ρ meanX varX γ_th : ℝ) : ℝ :=
  opsLargeNCDF (opsLargeNNoncentrality N meanX varX) (opsLargeNScaleInv N ρ varX) γ_th

/-- Unfolding lemma for `opsLargeNOutageProb`. -/
theorem opsLargeNOutageProb_def (N : ℕ) (ρ meanX varX γ_th : ℝ) :
    opsLargeNOutageProb N ρ meanX varX γ_th =
      opsLargeNCDF (opsLargeNNoncentrality N meanX varX) (opsLargeNScaleInv N ρ varX) γ_th :=
  rfl

/-- In the large-$N$ Gaussian regime of `rpsLargeN_gaussian_sq_sum_law`, the outage probability
for threshold $\gamma_{\mathrm{th}} \ge 0$ equals $1 - \exp(-\gamma_{\mathrm{th}} /
(2\sigma_1^2))$. -/
theorem rpsLargeNOutageProb_eq_outageProb {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {YR YI : Ω₀ → ℝ} {σ₁ : ℝ} (hσ : 0 < σ₁)
    (hYR : HasLaw YR (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hYI : HasLaw YI (gaussianReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩) P)
    (hindep : IndepFun YR YI P) {γ_th : ℝ} (hγ : 0 ≤ γ_th) :
    outageProb P (fun ω ↦ YR ω ^ 2 + YI ω ^ 2) γ_th =
      1 - Real.exp (-γ_th / (2 * σ₁ ^ 2)) := by
  obtain ⟨hlaw, hcdf, _⟩ := rpsLargeN_gaussian_sq_sum_law hσ hYR hYI hindep
  rw [outageProb_eq_cdf hlaw.aemeasurable, hlaw.map_eq, hcdf γ_th hγ]

/-- In the large-$N$ Gaussian regime of `opsLargeN_gaussian_sq_law`, the OPS outage probability
for threshold $\gamma_{\mathrm{th}} \ge 0$ equals `opsLargeNOutageProb`. -/
theorem opsLargeNOutageProb_eq_outageProb {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {Ztilde : Ω₀ → ℝ} {N : ℕ} (hN : 1 ≤ N)
    {ρ meanX varX : ℝ} (hρ : 0 < ρ) (hmean : 0 ≤ meanX) (hvar : 0 < varX)
    (hZ : HasLaw Ztilde (gaussianReal ((N : ℝ) * meanX) ⟨(N : ℝ) * varX, by positivity⟩) P)
    {γ_th : ℝ} (hγ : 0 ≤ γ_th) :
    outageProb P (fun ω ↦ ρ * Ztilde ω ^ 2) γ_th =
      opsLargeNOutageProb N ρ meanX varX γ_th := by
  obtain ⟨hcdf, _, _⟩ := opsLargeN_gaussian_sq_law hN hρ hmean hvar hZ
  have hm : AEMeasurable (fun ω ↦ ρ * Ztilde ω ^ 2) P :=
    (measurable_const_mul ρ |>.comp (measurable_id.pow_const 2)).comp_aemeasurable hZ.aemeasurable
  rw [outageProb_eq_cdf hm, hcdf γ_th hγ, opsLargeNOutageProb_def]

/-! ### Average Bit Error Rate (Section IV-B, Eqs. (13)–(15) & Unnumbered $P_{be, C}$ Display) -/

/-- CDF-based average bit error rate integral for binary modulation schemes with parameters
$(p, q)$: $P_{be} = \frac{q^p}{2\Gamma(p)} \int_0^\infty \gamma^{p-1} \exp(-q\gamma)
F_\gamma(\gamma)\,\mathrm{d}\gamma$ (Section IV-B, Eq. (13)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def averageBERFromCDF (p q : ℝ) (F : ℝ → ℝ) : ℝ :=
  (q ^ p / (2 * Real.Gamma p)) *
    ∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-q * γ) * F γ

/-- Unfolding lemma for `averageBERFromCDF`. -/
theorem averageBERFromCDF_def (p q : ℝ) (F : ℝ → ℝ) :
    averageBERFromCDF p q F =
      (q ^ p / (2 * Real.Gamma p)) *
        ∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-q * γ) * F γ :=
  rfl

/-- Binary modulation parameters $(p, q) = (1/2, 1)$ for BPSK (Section IV-B). -/
@[expose, nolint defsWithUnderscore]
noncomputable def bpskBERParams : ℝ × ℝ := (1 / 2, 1)

/-- Unfolding lemma for `bpskBERParams`. -/
theorem bpskBERParams_def : bpskBERParams = (1 / 2, 1) := rfl

/-- Binary modulation parameters $(p, q) = (1/2, 1/2)$ for BFSK (Section IV-B). -/
@[expose, nolint defsWithUnderscore]
noncomputable def bfskBERParams : ℝ × ℝ := (1 / 2, 1 / 2)

/-- Unfolding lemma for `bfskBERParams`. -/
theorem bfskBERParams_def : bfskBERParams = (1 / 2, 1 / 2) := rfl

/-- Binary modulation parameters $(p, q) = (1, 1)$ for BDPSK (Section IV-B). -/
@[expose, nolint defsWithUnderscore]
noncomputable def bdpskBERParams : ℝ × ℝ := (1, 1)

/-- Unfolding lemma for `bdpskBERParams`. -/
theorem bdpskBERParams_def : bdpskBERParams = (1, 1) := rfl

private lemma integrableOn_rpow_mul_exp_neg_mul {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    IntegrableOn (fun γ : ℝ ↦ γ ^ (s - 1) * Real.exp (-q * γ)) (Ioi 0) := by
  have hint0 : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1))) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr (Real.GammaIntegral_convergent hs)
  have hsmul : Integrable ((Ioi (0 : ℝ)).indicator (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)))
      (volume.map (fun γ : ℝ ↦ q * γ)) := by
    rw [Real.map_volume_mul_left hq.ne', abs_of_pos (inv_pos.mpr hq)]
    exact hint0.smul_measure ENNReal.ofReal_ne_top
  have h_ac : volume.map (fun γ : ℝ ↦ q * γ) ≪ volume := by
    rw [Real.map_volume_mul_left hq.ne']
    exact Measure.AbsolutelyContinuous.smul_left Measure.AbsolutelyContinuous.rfl _
  have hint1 : IntegrableOn (fun γ : ℝ ↦ Real.exp (-(q * γ)) * (q * γ) ^ (s - 1)) (Ioi 0) := by
    rw [← integrable_indicator_iff measurableSet_Ioi]
    refine ((integrable_map_measure (hint0.aestronglyMeasurable.mono_ac h_ac)
      (measurable_const_mul q).aemeasurable).mp hsmul).congr (ae_of_all _ fun γ ↦ ?_)
    dsimp only [Function.comp_apply, Set.indicator, Set.mem_Ioi]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (pos_of_mul_pos_right h1 hq.le) h2
    · exact absurd (mul_pos hq h2) h1
    · rfl
  refine IntegrableOn.congr_fun (hint1.const_mul (q ^ (1 - s))) (fun γ (hγ0 : 0 < γ) ↦ ?_)
    measurableSet_Ioi
  have hq_pow : q ^ (1 - s) * q ^ (s - 1) = 1 := by rw [← rpow_add hq]; simp
  rw [mul_rpow hq.le hγ0.le]
  calc
    q ^ (1 - s) * (Real.exp (-(q * γ)) * (q ^ (s - 1) * γ ^ (s - 1)))
      = (q ^ (1 - s) * q ^ (s - 1)) * (γ ^ (s - 1) * Real.exp (-q * γ)) := by rw [neg_mul]; ring
    _ = γ ^ (s - 1) * Real.exp (-q * γ) := by rw [hq_pow, one_mul]

private lemma integral_rpow_mul_exp_neg_mul {s q : ℝ} (hs : 0 < s) (hq : 0 < q) :
    ∫ γ in Ioi (0 : ℝ), γ ^ (s - 1) * Real.exp (-q * γ) = Real.Gamma s * q ^ (-s) := by
  have hcomp := MeasureTheory.integral_comp_mul_left_Ioi
    (fun u : ℝ ↦ Real.exp (-u) * u ^ (s - 1)) (0 : ℝ) hq
  rw [mul_zero, ← Real.Gamma_eq_integral hs] at hcomp
  have hrew : ∫ γ in Ioi (0 : ℝ), γ ^ (s - 1) * Real.exp (-q * γ) =
      q ^ (1 - s) * ∫ γ in Ioi (0 : ℝ), Real.exp (-(q * γ)) * (q * γ) ^ (s - 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ0 : 0 < γ) ↦ ?_
    have hq_pow : q ^ (1 - s) * q ^ (s - 1) = 1 := by rw [← rpow_add hq]; simp
    calc
      γ ^ (s - 1) * Real.exp (-q * γ)
        = (q ^ (1 - s) * q ^ (s - 1)) * (γ ^ (s - 1) * Real.exp (-q * γ)) := by
          rw [hq_pow, one_mul]
      _ = q ^ (1 - s) * (Real.exp (-(q * γ)) * (q * γ) ^ (s - 1)) := by
          rw [mul_rpow hq.le hγ0.le, neg_mul]; ring
  rw [hrew, hcomp]
  have hq_pow : q ^ (1 - s) * q⁻¹ = q ^ (-s) := by
    rw [← rpow_neg_one, ← rpow_add hq]; congr 1; ring
  calc
    q ^ (1 - s) * (q⁻¹ * Real.Gamma s) = Real.Gamma s * (q ^ (1 - s) * q⁻¹) := by ring
    _ = Real.Gamma s * q ^ (-s) := by rw [hq_pow]

/-- Fubini interchange (Section IV-B, Eq. (14)): substituting the RPS CDF integral (Eq. (7))
into Eq. (13) yields
$P_{be, R} = \frac{q^p}{2\Gamma(p)\sqrt{\rho}} \int_0^\infty \left[\int_0^\infty
J_1\!\left(\sqrt{\frac{\gamma}{\rho}} t\right) \gamma^{p - 1/2} e^{-q\gamma}\,\mathrm{d}\gamma
\right] \mathcal{H}(t)\,\mathrm{d}t$. -/
theorem averageBERFromCDF_rpsCDFIntegral_eq_fubini {p q ρ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hρ : 0 < ρ)
    {H : ℝ → ℝ} (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi 0)))
    (hH_int : IntegrableOn H (Ioi 0)) :
    averageBERFromCDF p q (rpsCDFIntegral ρ H) =
      (q ^ p / (2 * Real.Gamma p * Real.sqrt ρ)) *
        ∫ t in Ioi (0 : ℝ),
          (∫ γ in Ioi (0 : ℝ),
            Real.besselJ 1 (Real.sqrt (γ / ρ) * t) * γ ^ (p - 1 / 2) * Real.exp (-q * γ)) *
          H t := by
  rw [averageBERFromCDF_def]
  simp_rw [rpsCDFIntegral_def]
  set μ := volume.restrict (Ioi (0 : ℝ))
  have hint_g : Integrable (fun γ : ℝ ↦ γ ^ (p - 1 / 2) * Real.exp (-q * γ)) μ := by
    have h0 := integrableOn_rpow_mul_exp_neg_mul (by positivity : 0 < p + 1 / 2) hq
    rwa [show (fun γ : ℝ ↦ γ ^ (p + 1 / 2 - 1) * Real.exp (-q * γ)) =
      fun γ : ℝ ↦ γ ^ (p - 1 / 2) * Real.exp (-q * γ) by ext γ; congr 2; ring] at h0
  have h_dom_prod : Integrable
      (fun z : ℝ × ℝ ↦ (Real.sqrt ρ)⁻¹ * (z.1 ^ (p - 1 / 2) * Real.exp (-q * z.1)) * ‖H z.2‖)
      (μ.prod μ) :=
    (hint_g.const_mul (Real.sqrt ρ)⁻¹).mul_prod hH_int.norm
  have hm_bessel : AEStronglyMeasurable
      (fun z : ℝ × ℝ ↦
        (z.1 ^ (p - 1) * Real.exp (-q * z.1) * Real.sqrt (z.1 / ρ)) *
          Real.besselJ 1 (z.2 * Real.sqrt (z.1 / ρ))) (μ.prod μ) := by
    have hm1 : Measurable fun γ : ℝ ↦ γ ^ (p - 1) * Real.exp (-q * γ) * Real.sqrt (γ / ρ) := by
      fun_prop
    have hm2 : Continuous fun z : ℝ × ℝ ↦ Real.besselJ 1 (z.2 * Real.sqrt (z.1 / ρ)) := by
      simpa [Function.comp_def] using (Real.continuous_besselJ_int 1).comp
        (continuous_snd.mul (Real.continuous_sqrt.comp (continuous_fst.div_const ρ)))
    exact ((hm1.comp measurable_fst).mul hm2.measurable).aestronglyMeasurable
  have hpow_mul : ∀ {γ : ℝ}, 0 < γ →
      γ ^ (p - 1) * Real.sqrt (γ / ρ) = (Real.sqrt ρ)⁻¹ * γ ^ (p - 1 / 2) := fun {γ} hγ0 ↦ by
    rw [Real.sqrt_div hγ0.le, Real.sqrt_eq_rpow, div_eq_mul_inv, ← mul_assoc, ← rpow_add hγ0,
      show p - 1 + 1 / 2 = p - 1 / 2 by ring]; ring
  have h_prod_int : Integrable
      (Function.uncurry fun γ t ↦
        (γ ^ (p - 1) * Real.exp (-q * γ) * Real.sqrt (γ / ρ)) *
          (Real.besselJ 1 (t * Real.sqrt (γ / ρ)) * H t)) (μ.prod μ) := by
    refine h_dom_prod.mono' ?_ ?_
    · rw [show (Function.uncurry fun γ t ↦
          (γ ^ (p - 1) * Real.exp (-q * γ) * Real.sqrt (γ / ρ)) *
            (Real.besselJ 1 (t * Real.sqrt (γ / ρ)) * H t)) =
          fun z : ℝ × ℝ ↦ ((z.1 ^ (p - 1) * Real.exp (-q * z.1) * Real.sqrt (z.1 / ρ)) *
            Real.besselJ 1 (z.2 * Real.sqrt (z.1 / ρ))) * H z.2 by ext ⟨γ, t⟩; dsimp; ring]
      exact hm_bessel.mul (hH_meas.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    · filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem measurableSet_Ioi)] with z (hγ0 : 0 < z.1)
      dsimp only [Function.uncurry_def]
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul,
        abs_of_pos (rpow_pos_of_pos hγ0 _), abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (Real.sqrt_nonneg _), Real.norm_eq_abs]
      have hb1 : |Real.besselJ 1 (z.2 * Real.sqrt (z.1 / ρ))| ≤ 1 := by
        simpa using Real.abs_besselJ_int_le_one 1 (z.2 * Real.sqrt (z.1 / ρ))
      calc
        z.1 ^ (p - 1) * Real.exp (-q * z.1) * Real.sqrt (z.1 / ρ) *
            (|Real.besselJ 1 (z.2 * Real.sqrt (z.1 / ρ))| * |H z.2|)
          ≤ z.1 ^ (p - 1) * Real.exp (-q * z.1) * Real.sqrt (z.1 / ρ) * (1 * |H z.2|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb1 (abs_nonneg _))
              (by positivity)
        _ = (Real.sqrt ρ)⁻¹ * (z.1 ^ (p - 1 / 2) * Real.exp (-q * z.1)) * |H z.2| := by
            rw [mul_right_comm (z.1 ^ (p - 1)) (Real.exp (-q * z.1)), hpow_mul hγ0]; ring
  have h_rearrange :
      (∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-q * γ) *
          (Real.sqrt (γ / ρ) *
            ∫ t in Ioi (0 : ℝ), Real.besselJ 1 (t * Real.sqrt (γ / ρ)) * H t)) =
        ∫ γ in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ),
          (γ ^ (p - 1) * Real.exp (-q * γ) * Real.sqrt (γ / ρ)) *
            (Real.besselJ 1 (t * Real.sqrt (γ / ρ)) * H t) := by
    simp_rw [← integral_const_mul, mul_assoc]
  rw [h_rearrange, integral_integral_swap h_prod_int]
  have h_pref : q ^ p / (2 * Real.Gamma p) * (Real.sqrt ρ)⁻¹ =
      q ^ p / (2 * Real.Gamma p * Real.sqrt ρ) := by
    field_simp [(Real.sqrt_ne_zero'.mpr hρ)]
  rw [← h_pref, mul_assoc]
  congr 1
  rw [← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
  rw [← integral_mul_const, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ0 : 0 < γ) ↦ ?_
  rw [mul_comm t (Real.sqrt (γ / ρ)), mul_right_comm (γ ^ (p - 1)) (Real.exp (-q * γ)),
    hpow_mul hγ0]; ring

private lemma hasSum_besselJ_one (u : ℝ) :
    HasSum (fun j : ℕ ↦
      (-1 : ℝ) ^ j / ((j.factorial : ℝ) * ((j + 1).factorial : ℝ)) * (u / 2) ^ (2 * j + 1))
      (Real.besselJ 1 u) := by
  refine (Real.hasSum_besselJ 1 u).congr_fun fun j ↦ ?_
  rw [show (j : ℝ) + 1 + 1 = ((j + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
    Real.Gamma_nat_eq_factorial,
    show 2 * (j : ℝ) + 1 = ((2 * j + 1 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]; ring

private lemma ascPochhammer_two_eval (j : ℕ) :
    (ascPochhammer ℝ j).eval 2 = ((j + 1).factorial : ℝ) := by
  induction j with
  | zero => simp
  | succ k ih => rw [ascPochhammer_succ_eval, ih, Nat.factorial_succ (k + 1)]; push_cast; ring

private lemma gamma_add_one_add_natCast {p : ℝ} (hp : 0 < p) (j : ℕ) :
    Real.Gamma (p + 1 + (j : ℝ)) = (ascPochhammer ℝ j).eval (1 + p) * p * Real.Gamma p := by
  induction j with
  | zero => simp only [Nat.cast_zero, add_zero, ascPochhammer_zero, Polynomial.eval_one, one_mul]
            rw [Real.Gamma_add_one hp.ne']
  | succ k ih =>
    have hpos : 0 < p + 1 + (k : ℝ) := by positivity
    rw [show p + 1 + ((k + 1 : ℕ) : ℝ) = (p + 1 + (k : ℝ)) + 1 by push_cast; ring,
      Real.Gamma_add_one hpos.ne', ih, ascPochhammer_succ_eval]; ring

/-- Gradshteyn–Ryzhik Eq. (6.621/1) Bessel-$J_1$ Mellin–Laplace integral identity:
$\int_0^\infty J_1\!\left(\sqrt{\frac{\gamma}{\rho}} t\right) \gamma^{p - 1/2} e^{-q\gamma}\,
\mathrm{d}\gamma = \frac{p\,\Gamma(p)\,t}{2\sqrt{\rho}\,q^{p+1}}
{}_1F_1\!\left(1 + p; 2; -\frac{t^2}{4 q \rho}\right)$ for $p > 0, q > 0, \rho > 0$,
and $t \in \mathbb{R}$ (Section IV-B, Eqs. (14)–(15)). -/
theorem inner_besselJ_one_gamma_integral {p q ρ : ℝ} (hp : 0 < p) (hq : 0 < q) (hρ : 0 < ρ)
    (t : ℝ) :
    (∫ γ in Ioi (0 : ℝ),
        Real.besselJ 1 (Real.sqrt (γ / ρ) * t) * γ ^ (p - 1 / 2) * Real.exp (-q * γ)) =
      (p * Real.Gamma p * t / (2 * Real.sqrt ρ * q ^ (p + 1))) *
        Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) := by
  let μ := volume.restrict (Ioi (0 : ℝ))
  let denom : ℕ → ℝ := fun j ↦
    (j.factorial : ℝ) * ((j + 1).factorial : ℝ) * (2 : ℝ) ^ (2 * j + 1) * ρ ^ ((j : ℝ) + 1 / 2)
  let F : ℕ → ℝ → ℝ := fun j γ ↦
    ((-1 : ℝ) ^ j * t ^ (2 * j + 1) / denom j) * (γ ^ (p + (j : ℝ)) * Real.exp (-q * γ))
  have h_rpow_int : ∀ j : ℕ,
      Integrable (fun γ : ℝ ↦ γ ^ (p + (j : ℝ)) * Real.exp (-q * γ)) μ ∧
      ∫ γ : ℝ, γ ^ (p + (j : ℝ)) * Real.exp (-q * γ) ∂μ =
        Real.Gamma (p + 1 + (j : ℝ)) * q ^ (-(p + 1 + (j : ℝ))) := fun j ↦ by
    have hs : 0 < p + 1 + (j : ℝ) := by positivity
    have heq : (fun γ : ℝ ↦ γ ^ (p + 1 + (j : ℝ) - 1) * Real.exp (-q * γ)) =
        fun γ : ℝ ↦ γ ^ (p + (j : ℝ)) * Real.exp (-q * γ) := by ext γ; congr 2; ring
    have h1 := integrableOn_rpow_mul_exp_neg_mul hs hq
    have h2 := integral_rpow_mul_exp_neg_mul hs hq
    rw [heq] at h1 h2; exact ⟨h1, h2⟩
  have h_norm_eq : ∀ j : ℕ, ∫ γ, ‖F j γ‖ ∂μ =
      (|t| ^ (2 * j + 1) / denom j) *
        (Real.Gamma (p + 1 + (j : ℝ)) * q ^ (-(p + 1 + (j : ℝ)))) := fun j ↦ by
    have hcongr : ∫ γ, ‖F j γ‖ ∂μ = ∫ γ in Ioi (0 : ℝ),
        (|t| ^ (2 * j + 1) / denom j) * (γ ^ (p + (j : ℝ)) * Real.exp (-q * γ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ0 : 0 < γ) ↦ ?_
      have hd : 0 < denom j := by dsimp only [denom]; positivity
      dsimp only [F]
      rw [Real.norm_eq_abs, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, abs_pow, abs_of_pos hd,
        abs_of_pos (mul_pos (rpow_pos_of_pos hγ0 _) (Real.exp_pos _))]
    rw [hcongr, integral_const_mul, (h_rpow_int j).2]
  have hb2 : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have h_kummer_sum : ∀ z : ℝ,
      HasSum (fun j : ℕ ↦ ((ascPochhammer ℝ j).eval (1 + p) /
          ((ascPochhammer ℝ j).eval 2 * (j.factorial : ℝ))) * z ^ j)
        (Real.kummerM (1 + p) 2 z) := fun z ↦ by
    have hb2C : ∀ n : ℕ, ((2 : ℝ) : ℂ) + n ≠ 0 := fun n ↦ by exact_mod_cast hb2 n
    have hre := Complex.reCLM.hasSum (Complex.hasSum_kummerM ((1 + p : ℝ) : ℂ) hb2C (z : ℂ))
    rw [Real.complex_kummerM_ofReal, Complex.reCLM_apply, Complex.ofReal_re] at hre
    refine hre.congr_fun fun j ↦ ?_
    have hcoe : ∀ r : ℝ,
        (ascPochhammer ℂ j).eval (r : ℂ) = (((ascPochhammer ℝ j).eval r : ℝ) : ℂ) := fun r ↦ by
      induction j with
      | zero => simp
      | succ k ih => rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, ih]; push_cast; ring
    simp only [Complex.reCLM_apply, hcoe]; norm_cast
  have h_term_alg : ∀ (u : ℝ) (j : ℕ),
      (u ^ (2 * j + 1) / denom j) * (Real.Gamma (p + 1 + (j : ℝ)) * q ^ (-(p + 1 + (j : ℝ)))) =
      (p * Real.Gamma p * u / (2 * Real.sqrt ρ * q ^ (p + 1))) *
        (((ascPochhammer ℝ j).eval (1 + p) /
          ((ascPochhammer ℝ j).eval 2 * (j.factorial : ℝ))) * (u ^ 2 / (4 * q * ρ)) ^ j) := by
    intro u j; dsimp only [denom]
    rw [gamma_add_one_add_natCast hp j, ascPochhammer_two_eval j,
      show u ^ (2 * j + 1) = u * (u ^ 2) ^ j by rw [pow_succ', pow_mul],
      show (2 : ℝ) ^ (2 * j + 1) = 2 * (4 : ℝ) ^ j by rw [pow_succ', pow_mul]; norm_num,
      show ρ ^ ((j : ℝ) + 1 / 2) = Real.sqrt ρ * ρ ^ j by
        rw [rpow_add hρ, rpow_natCast, Real.sqrt_eq_rpow]; ring,
      show q ^ (-(p + 1 + (j : ℝ))) = (q ^ (p + 1))⁻¹ * (q ^ j)⁻¹ by
        rw [show -(p + 1 + (j : ℝ)) = -(p + 1) + -((j : ℕ) : ℝ) by ring, rpow_add hq,
          rpow_neg hq.le, rpow_neg hq.le, rpow_natCast],
      div_pow, mul_pow, mul_pow]
    have hne : (j.factorial : ℝ) * ((j + 1).factorial : ℝ) * 2 * (4 : ℝ) ^ j *
        Real.sqrt ρ * ρ ^ j * q ^ (p + 1) * q ^ j ≠ 0 := by positivity
    field_simp [hne]
  have hF_norm_summable : Summable (fun j ↦ ∫ γ, ‖F j γ‖ ∂μ) := by
    refine ((h_kummer_sum (|t| ^ 2 / (4 * q * ρ))).summable.mul_left
      (p * Real.Gamma p * |t| / (2 * Real.sqrt ρ * q ^ (p + 1)))).congr fun j ↦ ?_
    rw [h_norm_eq j, h_term_alg |t| j]
  have h_sum_int := hasSum_integral_of_summable_integral_norm
    (fun j ↦ (h_rpow_int j).1.const_mul _) hF_norm_summable
  have h_tsum_eq : (∫ γ, (∑' j, F j γ) ∂μ) = ∫ γ in Ioi (0 : ℝ),
      Real.besselJ 1 (Real.sqrt (γ / ρ) * t) * γ ^ (p - 1 / 2) * Real.exp (-q * γ) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun γ (hγ0 : 0 < γ) ↦ ?_
    have hts : HasSum (fun j ↦ F j γ)
        (Real.besselJ 1 (Real.sqrt (γ / ρ) * t) * γ ^ (p - 1 / 2) * Real.exp (-q * γ)) := by
      rw [mul_assoc (Real.besselJ 1 _)]
      refine ((hasSum_besselJ_one (Real.sqrt (γ / ρ) * t)).mul_right
        (γ ^ (p - 1 / 2) * Real.exp (-q * γ))).congr_fun fun j ↦ ?_
      have harg_pow : (Real.sqrt (γ / ρ) * t / 2) ^ (2 * j + 1) =
          t ^ (2 * j + 1) / ((2 : ℝ) ^ (2 * j + 1) * ρ ^ ((j : ℝ) + 1 / 2)) *
            γ ^ ((j : ℝ) + 1 / 2) := by
        rw [div_pow, mul_pow, Real.sqrt_div hγ0.le, div_pow, Real.sqrt_eq_rpow,
          Real.sqrt_eq_rpow, ← rpow_natCast (γ ^ (1 / 2 : ℝ)), ← rpow_mul hγ0.le,
          ← rpow_natCast (ρ ^ (1 / 2 : ℝ)), ← rpow_mul hρ.le,
          show (1 / 2 : ℝ) * ((2 * j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 / 2 by push_cast; ring]; ring
      have hγ_pow : γ ^ ((j : ℝ) + 1 / 2) * γ ^ (p - 1 / 2) = γ ^ (p + (j : ℝ)) := by
        rw [← rpow_add hγ0]; congr 1; ring
      have hfac1 : (j.factorial : ℝ) ≠ 0 := by positivity
      have hfac2 : ((j + 1).factorial : ℝ) ≠ 0 := by positivity
      have hρp : ρ ^ ((j : ℝ) + 1 / 2) ≠ 0 := by positivity
      dsimp only [F, denom]
      rw [harg_pow, ← hγ_pow]
      field_simp [hfac1, hfac2, hρp]
    exact hts.tsum_eq
  rw [h_tsum_eq] at h_sum_int
  have h_target_sum : HasSum (fun j ↦ ∫ γ, F j γ ∂μ)
      ((p * Real.Gamma p * t / (2 * Real.sqrt ρ * q ^ (p + 1))) *
        Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ))) := by
    refine ((h_kummer_sum (-t ^ 2 / (4 * q * ρ))).mul_left
      (p * Real.Gamma p * t / (2 * Real.sqrt ρ * q ^ (p + 1)))).congr_fun fun j ↦ ?_
    dsimp only [F]
    rw [integral_const_mul, (h_rpow_int j).2,
      show ((-1 : ℝ) ^ j * t ^ (2 * j + 1) / denom j) *
          (Real.Gamma (p + 1 + (j : ℝ)) * q ^ (-(p + 1 + (j : ℝ)))) =
        (-1 : ℝ) ^ j * ((t ^ (2 * j + 1) / denom j) *
          (Real.Gamma (p + 1 + (j : ℝ)) * q ^ (-(p + 1 + (j : ℝ))))) by ring,
      h_term_alg t j]
    have hmul : (-1 : ℝ) ^ j * (t ^ 2 / (4 * q * ρ)) ^ j = (-t ^ 2 / (4 * q * ρ)) ^ j := by
      rw [← mul_pow]; congr 1; ring
    rw [← hmul]; ring
  exact h_sum_int.unique h_target_sum

/-- Single-integral average BER under Random Phase Shifting (Section IV-B, Eq. (15), with the
exact $q^{-1}$ prefactor $p / (4 q \rho)$ derived from Eqs. (13)–(14) and GR Eq. (6.621/1)):
$P_{be, R} = \frac{p}{4 q \rho} \int_0^\infty t\,{}_1F_1\!\left(1 + p; 2;
-\frac{t^2}{4 q \rho}\right) \mathcal{H}(t)\,\mathrm{d}t$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsBERSingleIntegral (p q ρ : ℝ) (H : ℝ → ℝ) : ℝ :=
  (p / (4 * q * ρ)) * ∫ t in Ioi (0 : ℝ), t * Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) * H t

/-- Unfolding lemma for `rpsBERSingleIntegral`. -/
theorem rpsBERSingleIntegral_def (p q ρ : ℝ) (H : ℝ → ℝ) :
    rpsBERSingleIntegral p q ρ H =
      (p / (4 * q * ρ)) *
        ∫ t in Ioi (0 : ℝ), t * Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) * H t :=
  rfl

/-- Exact derivation of the single-integral RPS BER formula `rpsBERSingleIntegral` from
`averageBERFromCDF` and `rpsCDFIntegral` (Section IV-B, Eqs. (13)–(15)). -/
theorem averageBERFromCDF_rpsCDFIntegral_eq_single {p q ρ : ℝ}
    (hp : 0 < p) (hq : 0 < q) (hρ : 0 < ρ)
    {H : ℝ → ℝ} (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi 0)))
    (hH_int : IntegrableOn H (Ioi 0)) :
    averageBERFromCDF p q (rpsCDFIntegral ρ H) = rpsBERSingleIntegral p q ρ H := by
  rw [averageBERFromCDF_rpsCDFIntegral_eq_fubini hp hq hρ hH_meas hH_int,
    rpsBERSingleIntegral_def]
  have h_inner :
      (∫ t in Ioi (0 : ℝ),
          (∫ γ in Ioi (0 : ℝ),
            Real.besselJ 1 (Real.sqrt (γ / ρ) * t) * γ ^ (p - 1 / 2) * Real.exp (-q * γ)) *
          H t) =
        (p * Real.Gamma p / (2 * Real.sqrt ρ * q ^ (p + 1))) *
          ∫ t in Ioi (0 : ℝ), t * Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) * H t := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [inner_besselJ_one_gamma_integral hp hq hρ t]; ring
  rw [h_inner, ← mul_assoc]
  congr 1
  have hgam : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hqp : q ^ (p + 1) = q ^ p * q := by rw [rpow_add hq, rpow_one]
  have hqp_ne : q ^ p ≠ 0 := (rpow_pos_of_pos hq p).ne'
  have h4ρ : (4 : ℝ) * ρ = 4 * (Real.sqrt ρ) ^ 2 := by rw [Real.sq_sqrt hρ.le]
  rw [hqp]
  calc
    q ^ p / (2 * Real.Gamma p * Real.sqrt ρ) * (p * Real.Gamma p / (2 * Real.sqrt ρ * (q ^ p * q)))
      = (p * (Real.Gamma p / Real.Gamma p) * (q ^ p / q ^ p)) / (4 * (Real.sqrt ρ) ^ 2 * q) := by
        ring
    _ = p / (4 * q * ρ) := by rw [div_self hgam, div_self hqp_ne, ← h4ρ]; ring

/-- Erratum counterexample (`RISCOMMLsubmitted.tex:212`, Eq. (15)): for BFSK
$(p, q) = (1/2, 1/2)$, $\rho = 1$, and the genuine $N = 1$ RIS Rayleigh Hankel transform
$H = \mathrm{rpsCharacteristicHankel}\ (\mathrm{Finset.univ} : \mathrm{Finset}\ (\mathrm{Fin}\ 1))
\ 1\ 1\ 1\ 1\ 1\ 1$, the paper's prefactor $p q^{1-p} / (4\rho) = 2^{-5/2}$ differs from
$p / (4 q \rho) = 1/4$, the shared integral $I$ is strictly positive, and the paper's value differs
from the exact average BER `averageBERFromCDF (1 / 2) (1 / 2) (rpsCDFIntegral 1 H)`. -/
theorem rpsBER_prefactor_erratum_counterexample :
    let p := bfskBERParams.1
    let q := bfskBERParams.2
    let ρ : ℝ := 1
    let H := rpsCharacteristicHankel (Finset.univ : Finset (Fin 1))
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 1
    let I := ∫ t in Ioi (0 : ℝ),
      t * Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) * H t
    p * q ^ (1 - p) / (4 * ρ) ≠ p / (4 * q * ρ) ∧
      0 < I ∧
      rpsBERSingleIntegral p q ρ H = averageBERFromCDF p q (rpsCDFIntegral ρ H) ∧
      (p * q ^ (1 - p) / (4 * ρ)) * I ≠ averageBERFromCDF p q (rpsCDFIntegral ρ H) := by
  simp only [bfskBERParams_def]
  have hpre : (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ (1 - (1 / 2 : ℝ)) / (4 * (1 : ℝ)) ≠
      (1 / 2 : ℝ) / (4 * (1 / 2 : ℝ) * (1 : ℝ)) := by
    norm_num
    intro h
    have h2 : (1 / 2 : ℝ) ^ (1 / 2 : ℝ) = 2 := by linarith
    have hsq : ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)) ^ 2 = (2 : ℝ) ^ 2 := congrArg (· ^ 2) h2
    rw [← rpow_natCast ((1 / 2 : ℝ) ^ (1 / 2 : ℝ)), ← rpow_mul (by norm_num)] at hsq
    norm_num at hsq
  let H : ℝ → ℝ := rpsCharacteristicHankel (Finset.univ : Finset (Fin 1))
    (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) 1 1
  obtain ⟨hH_cont, hH_int, hH_tint, _⟩ :=
    integrableOn_mul_rpsCharacteristicHankel_rayleigh (Finset.univ : Finset (Fin 1))
      (fun _ _ ↦ zero_le_one) (fun _ _ ↦ zero_le_one) zero_lt_one
  have hH_pos : ∀ t : ℝ, 0 < H t := fun t ↦ by
    dsimp only [H]
    rw [rpsCharacteristicHankel_def, nakagamiHankelTransform_def,
      Real.kummerM_self (fun n ↦ by positivity), Fin.prod_univ_one,
      doubleNakagamiHankelTransform_one_one]
    positivity
  let f : ℝ → ℝ := fun t ↦
    t * Real.kummerM (1 + (1 / 2 : ℝ)) 2 (-t ^ 2 / (4 * (1 / 2 : ℝ) * 1)) * H t
  have hf_meas : AEStronglyMeasurable f (volume.restrict (Ioi 0)) :=
    ((continuous_id.mul ((Real.continuous_kummerM (1 + (1 / 2 : ℝ))
      (fun n ↦ by positivity)).comp (by fun_prop))).mul hH_cont).aestronglyMeasurable
  have hf_pos : ∀ t ∈ Ioi (0 : ℝ), 0 < f t := fun t (ht : 0 < t) ↦
    mul_pos (mul_pos ht (Real.kummerM_pos (by norm_num) (by norm_num) _)) (hH_pos t)
  have hf_int : IntegrableOn f (Ioi 0) := by
    refine hH_tint.mono' hf_meas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    have hkm0 : 0 < Real.kummerM (1 + (1 / 2 : ℝ)) 2 (-t ^ 2 / (4 * (1 / 2 : ℝ) * 1)) :=
      Real.kummerM_pos (by norm_num) (by norm_num) _
    have hkm1 : Real.kummerM (1 + (1 / 2 : ℝ)) 2 (-t ^ 2 / (4 * (1 / 2 : ℝ) * 1)) ≤ 1 :=
      Real.kummerM_le_one (by norm_num) (by norm_num) (by rw [neg_div, neg_nonpos]; positivity)
    rw [Real.norm_of_nonneg (hf_pos t ht).le, Real.norm_of_nonneg (hH_pos t).le]
    calc
      t * Real.kummerM (1 + (1 / 2 : ℝ)) 2 (-t ^ 2 / (4 * (1 / 2 : ℝ) * 1)) * H t
        ≤ t * 1 * H t := by gcongr; exact (hH_pos t).le
      _ = t * H t := by ring
  have hI_pos : 0 < ∫ t in Ioi (0 : ℝ), f t := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ (hf_pos t ht).le) hf_int).mpr ?_
    exact lt_of_lt_of_le (by rw [Real.volume_Ioi]; exact ENNReal.zero_lt_top)
      (measure_mono fun t ht ↦ ⟨(hf_pos t ht).ne', ht⟩)
  have h_ber : rpsBERSingleIntegral (1 / 2) (1 / 2) 1 H =
      averageBERFromCDF (1 / 2) (1 / 2) (rpsCDFIntegral 1 H) :=
    (averageBERFromCDF_rpsCDFIntegral_eq_single (by norm_num) (by norm_num) zero_lt_one
      hH_cont.aestronglyMeasurable hH_int).symm
  refine ⟨hpre, hI_pos, h_ber, ?_⟩
  rw [← h_ber, rpsBERSingleIntegral_def]
  exact fun heq ↦ hpre ((mul_left_inj' hI_pos.ne').mp heq)

/-- Large-$N$ closed-form average BER under Random Phase Shifting without direct link:
$P_{be, R} = \frac{1}{2} - \frac{1}{2} q^p (q + \frac{1}{2}\sigma_1^{-2})^{-p}$
(Section IV-B, `RISCOMMLsubmitted.tex:218`). -/
@[expose, nolint defsWithUnderscore]
noncomputable def rpsLargeNBER (p q σ₁ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / 2 : ℝ) * q ^ p * (q + (1 / 2 : ℝ) * (σ₁ ^ 2)⁻¹) ^ (-p)

/-- Unfolding lemma for `rpsLargeNBER`. -/
theorem rpsLargeNBER_def (p q σ₁ : ℝ) :
    rpsLargeNBER p q σ₁ =
      (1 / 2 : ℝ) - (1 / 2 : ℝ) * q ^ p * (q + (1 / 2 : ℝ) * (σ₁ ^ 2)⁻¹) ^ (-p) :=
  rfl

/-- Exact derivation of `rpsLargeNBER` from Eq. (13) with the large-$N$ exponential CDF
$F_\gamma(\gamma) = 1 - \exp(-\gamma / (2\sigma_1^2))$. -/
theorem rpsLargeNBER_eq_averageBER {p q σ₁ : ℝ} (hp : 0 < p) (hq : 0 < q) (hσ : 0 < σ₁) :
    averageBERFromCDF p q (fun γ ↦ 1 - Real.exp (-γ / (2 * σ₁ ^ 2))) = rpsLargeNBER p q σ₁ := by
  rw [averageBERFromCDF_def, rpsLargeNBER_def]
  set rate : ℝ := 1 / (2 * σ₁ ^ 2)
  have hq_rate : 0 < q + rate := by positivity
  have hsub :
      (∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-q * γ) * (1 - Real.exp (-γ / (2 * σ₁ ^ 2)))) =
        (∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-q * γ)) -
          ∫ γ in Ioi (0 : ℝ), γ ^ (p - 1) * Real.exp (-(q + rate) * γ) := by
    rw [← integral_sub (integrableOn_rpow_mul_exp_neg_mul hp hq)
      (integrableOn_rpow_mul_exp_neg_mul hp hq_rate)]
    refine setIntegral_congr_fun measurableSet_Ioi fun γ _ ↦ ?_
    have hexp : Real.exp (-q * γ) * Real.exp (-γ / (2 * σ₁ ^ 2)) =
        Real.exp (-(q + rate) * γ) := by rw [← Real.exp_add]; congr 1; dsimp only [rate]; ring
    rw [mul_one_sub, mul_assoc (γ ^ (p - 1)), hexp]
  rw [hsub, integral_rpow_mul_exp_neg_mul hp hq, integral_rpow_mul_exp_neg_mul hp hq_rate]
  have hgam : Real.Gamma p ≠ 0 := (Real.Gamma_pos_of_pos hp).ne'
  have hqp : q ^ p * q ^ (-p) = 1 := by rw [← rpow_add hq]; simp
  rw [show (1 / 2 : ℝ) * (σ₁ ^ 2)⁻¹ = rate by dsimp only [rate]; ring]
  calc
    q ^ p / (2 * Real.Gamma p) * (Real.Gamma p * q ^ (-p) - Real.Gamma p * (q + rate) ^ (-p))
      = (1 / 2 : ℝ) * (Real.Gamma p / Real.Gamma p) * (q ^ p * q ^ (-p)) -
          (1 / 2 : ℝ) * (Real.Gamma p / Real.Gamma p) * q ^ p * (q + rate) ^ (-p) := by ring
    _ = (1 / 2 : ℝ) - (1 / 2 : ℝ) * q ^ p * (q + rate) ^ (-p) := by rw [div_self hgam, hqp]; ring

/-- Modulation parameter $a = 1$ for coherent BPSK in the unnumbered $P_{be, C}$ display after
Eq. (15) (Section IV-B, citing [19, eq. (19)]). -/
@[expose, nolint defsWithUnderscore]
def opsBPSKModulationParam : ℝ := 1

/-- Unfolding lemma for `opsBPSKModulationParam`. -/
theorem opsBPSKModulationParam_def : opsBPSKModulationParam = 1 := rfl

/-- Modulation parameter $a = 1/2$ for coherent BFSK in the unnumbered $P_{be, C}$ display after
Eq. (15) (Section IV-B, citing [19, eq. (19)]). -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsBFSKModulationParam : ℝ := 1 / 2

/-- Unfolding lemma for `opsBFSKModulationParam`. -/
theorem opsBFSKModulationParam_def : opsBFSKModulationParam = 1 / 2 := rfl

/-- Annamalai–Tellambura–Bhargava characteristic-function integral for coherent binary BER
under Optimal Phase Shifting:
$P_{be, C} = \frac{1}{2} - \frac{1}{\pi}\int_0^\infty t^{-1}\exp(-t^2/2)\,
\mathrm{Im}\{\Psi(\sqrt{2 a \rho}\,t)\}\,\mathrm{d}t$
(Section IV-B, unnumbered display after Eq. (15), citing [19, eq. (19)]). -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsBERIntegral (Ψ : ℝ → ℂ) (a ρ : ℝ) : ℝ :=
  (1 / 2 : ℝ) - (1 / Real.pi) *
    ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * (Ψ (Real.sqrt (2 * a * ρ) * t)).im

/-- Unfolding lemma for `opsBERIntegral`. -/
theorem opsBERIntegral_def (Ψ : ℝ → ℂ) (a ρ : ℝ) :
    opsBERIntegral Ψ a ρ =
      (1 / 2 : ℝ) - (1 / Real.pi) *
        ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * (Ψ (Real.sqrt (2 * a * ρ) * t)).im :=
  rfl

private lemma integrableOn_exp_neg_sq_div_two :
    IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Ioi 0) := by
  have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
  rw [show (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
    fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) by ext t; congr 1; ring] at h
  exact h.integrableOn

private lemma integral_Ioi_exp_neg_sq_div_two_mul_cos (u : ℝ) :
    ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * Real.cos (t * u) =
      (Real.sqrt (2 * Real.pi) / 2) * Real.exp (-u ^ 2 / 2) := by
  have hcf_re : (charFun (gaussianReal (0 : ℝ) 1) u).re = Real.exp (-u ^ 2 / 2) := by
    rw [charFun_gaussianReal (μ := (0 : ℝ)) (v := (1 : ℝ≥0)) u,
      show (u : ℂ) * (0 : ℝ) * Complex.I - ((1 : ℝ≥0) : ℝ) * (u : ℂ) ^ 2 / 2 =
        ((-u ^ 2 / 2 : ℝ) : ℂ) by push_cast; ring, Complex.exp_ofReal_re]
  have hintC : Integrable (fun t : ℝ ↦
      gaussianPDFReal 0 1 t • Complex.exp ((u : ℂ) * (t : ℂ) * Complex.I)) := by
    refine (integrable_gaussianPDFReal 0 1).mono'
      (((measurable_gaussianPDFReal 0 1).smul (by fun_prop)).aestronglyMeasurable) ?_
    filter_upwards with t
    rw [Complex.real_smul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (gaussianPDFReal_nonneg 0 1 t),
      show (u : ℂ) * (t : ℂ) * Complex.I = ((u * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hcf_int : (charFun (gaussianReal (0 : ℝ) 1) u).re =
      ∫ t : ℝ, gaussianPDFReal 0 1 t * Real.cos (t * u) := by
    rw [charFun_apply_real, integral_gaussianReal_eq_integral_smul one_ne_zero,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hintC]
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    simp only [Complex.reCLM_apply]
    rw [Complex.real_smul,
      show (u : ℂ) * (t : ℂ) * Complex.I = ((t * u : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have h_full : ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * Real.cos (t * u) =
      Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / 2) := by
    have hpdf : (fun t : ℝ ↦ gaussianPDFReal 0 1 t * Real.cos (t * u)) =
        fun t : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (Real.exp (-t ^ 2 / 2) * Real.cos (t * u)) := by
      ext t; rw [TauCeti.Probability.gaussianPDFReal_zero_one,
        show -(t ^ 2 / 2) = -t ^ 2 / 2 by ring]; ring
    rw [hpdf, integral_const_mul] at hcf_int
    have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    calc ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * Real.cos (t * u)
        = Real.sqrt (2 * Real.pi) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * ∫ t : ℝ, Real.exp (-t ^ 2 / 2) * Real.cos (t * u)) := by
          rw [← mul_assoc, mul_inv_cancel₀ hsq, one_mul]
      _ = Real.sqrt (2 * Real.pi) * Real.exp (-u ^ 2 / 2) := by rw [← hcf_int, hcf_re]
  have hint_full : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * Real.cos (t * u)) := by
    have h := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
    rw [show (fun t : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * t ^ 2)) =
      fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) by ext t; congr 1; ring] at h
    refine h.mono' (Continuous.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun t ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
  have hsplit := intervalIntegral.integral_Iic_add_Ioi
    (b := (0 : ℝ)) hint_full.integrableOn hint_full.integrableOn
  have heven : ∫ t in Iic (0 : ℝ), Real.exp (-t ^ 2 / 2) * Real.cos (t * u) =
      ∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * Real.cos (t * u) := by
    have hneg := integral_comp_neg_Iic (0 : ℝ)
      (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2) * Real.cos (t * u))
    simp only [neg_zero, neg_sq, neg_mul, Real.cos_neg] at hneg
    exact hneg
  rw [heven, h_full, ← two_mul] at hsplit
  linarith

/-- Standard Gaussian tail integral representation via sine Fourier transform:
$\frac{1}{2} - \frac{1}{\pi} \int_0^\infty t^{-1} e^{-t^2/2} \sin(t u)\,\mathrm{d}t = Q(u)$
for every $u \in \mathbb{R}$ (Section IV-B, unnumbered $P_{be, C}$ display after Eq. (15)). -/
theorem integral_inv_mul_exp_neg_sq_div_two_mul_sin (u : ℝ) :
    (1 / 2 : ℝ) - (1 / Real.pi) *
      ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * u) = gaussianQ u := by
  let I : ℝ → ℝ := fun w ↦ ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * w)
  let F : ℝ → ℝ := fun w ↦ (1 / 2 : ℝ) - (1 / Real.pi) * I w
  have hI_int : ∀ w : ℝ, Integrable
      (fun t : ℝ ↦ t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * w))
      (volume.restrict (Ioi 0)) := fun w ↦ by
    refine (integrableOn_exp_neg_sq_div_two.const_mul |w|).mono'
      (Measurable.aestronglyMeasurable (by fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos ht, abs_of_pos (Real.exp_pos _)]
    have hsin : |Real.sin (t * w)| ≤ t * |w| :=
      Real.abs_sin_le_abs.trans_eq (by rw [abs_mul, abs_of_pos ht])
    calc t⁻¹ * Real.exp (-t ^ 2 / 2) * |Real.sin (t * w)|
        ≤ t⁻¹ * Real.exp (-t ^ 2 / 2) * (t * |w|) := by gcongr
      _ = |w| * Real.exp (-t ^ 2 / 2) := by field_simp [ht.ne']
  have hI_deriv : ∀ w : ℝ,
      HasDerivAt I (∫ t in Ioi (0 : ℝ), Real.exp (-t ^ 2 / 2) * Real.cos (t * w)) w := fun w ↦ by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun v t : ℝ ↦ t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * v))
      (F' := fun v t : ℝ ↦ Real.exp (-t ^ 2 / 2) * Real.cos (t * v))
      (bound := fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) univ_mem
      (Eventually.of_forall fun v ↦ (hI_int v).aestronglyMeasurable) (hI_int w)
      (Continuous.aestronglyMeasurable (by fun_prop))
      (Eventually.of_forall fun t v _ ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _))
      integrableOn_exp_neg_sq_div_two ?_).2
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t) v _
    have hlin : HasDerivAt (fun x : ℝ ↦ t * x) t v := by simpa using (hasDerivAt_id' v).const_mul t
    refine (hlin.sin.const_mul (t⁻¹ * Real.exp (-t ^ 2 / 2))).congr_deriv ?_
    field_simp [ht.ne']
  have hF_deriv : ∀ w : ℝ, HasDerivAt F (-gaussianPDFReal 0 1 w) w := fun w ↦ by
    have hd := ((hI_deriv w).const_mul (1 / Real.pi)).const_sub (1 / 2 : ℝ)
    rw [integral_Ioi_exp_neg_sq_div_two_mul_cos w] at hd
    refine hd.congr_deriv ?_
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, show -(w ^ 2 / 2) = -w ^ 2 / 2 by ring]
    have hne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
    have hc : (1 / Real.pi) * (Real.sqrt (2 * Real.pi) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      apply mul_left_cancel₀ hne
      calc Real.sqrt (2 * Real.pi) * ((1 / Real.pi) * (Real.sqrt (2 * Real.pi) / 2))
          = (Real.sqrt (2 * Real.pi) * Real.sqrt (2 * Real.pi)) / (2 * Real.pi) := by ring
        _ = (2 * Real.pi) / (2 * Real.pi) := by rw [Real.mul_self_sqrt (by positivity)]
        _ = 1 := div_self (by positivity)
        _ = Real.sqrt (2 * Real.pi) * (Real.sqrt (2 * Real.pi))⁻¹ := (mul_inv_cancel₀ hne).symm
    rw [show -(1 / Real.pi * (Real.sqrt (2 * Real.pi) / 2 * Real.exp (-w ^ 2 / 2))) =
      -((1 / Real.pi) * (Real.sqrt (2 * Real.pi) / 2) * Real.exp (-w ^ 2 / 2)) by ring, hc]
  have hQ_deriv : ∀ w : ℝ, HasDerivAt gaussianQ (-gaussianPDFReal 0 1 w) w :=
    ProbabilityTheory.hasDerivAt_gaussianQ
  have hconst : F u - gaussianQ u = F 0 - gaussianQ 0 := is_const_of_deriv_eq_zero
    (fun w ↦ ((hF_deriv w).sub (hQ_deriv w)).differentiableAt)
    (fun w ↦ by rw [((hF_deriv w).sub (hQ_deriv w)).deriv, sub_self]) u 0
  have h0 : F 0 - gaussianQ 0 = 0 := by
    have hI0 : I 0 = 0 := by dsimp only [I]; simp [mul_zero, Real.sin_zero]
    dsimp only [F]; rw [hI0, ProbabilityTheory.gaussianQ_zero]; ring
  dsimp only [F, I] at hconst h0
  linarith

/-- Equivalence of the Annamalai–Tellambura–Bhargava CHF integral `opsBERIntegral` (unnumbered
display after Eq. (15), citing [19, eq. (19)]) with the conditional $Q$-function expectation
$\mathbb{E}[Q(\sqrt{2 a \rho}\,Y)]$ for any integrable random variable $Y$ on a probability
space. -/
theorem opsBERIntegral_eq_integral_gaussianQ {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → ℝ} (hY : Integrable Y P)
    (a ρ : ℝ) :
    opsBERIntegral (fun t ↦ charFun (P.map Y) t) a ρ =
      ∫ ω, gaussianQ (Real.sqrt (2 * a * ρ) * Y ω) ∂P := by
  rw [opsBERIntegral_def]
  set c : ℝ := Real.sqrt (2 * a * ρ)
  have hc_nonneg : 0 ≤ c := Real.sqrt_nonneg _
  have him_eq : ∀ t : ℝ, (charFun (P.map Y) (c * t)).im = ∫ ω, Real.sin (t * (c * Y ω)) ∂P := by
    intro t
    have hcf : charFun (P.map Y) (c * t) =
        ∫ ω, Complex.exp (((c * t : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I) ∂P := by
      rw [charFun_apply_real, integral_map hY.aemeasurable (by fun_prop)]
    have hint_cexp : Integrable
        (fun ω ↦ Complex.exp (((c * t : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I)) P := by
      have hm_exp : Continuous fun y : ℝ ↦
          Complex.exp (((c * t : ℝ) : ℂ) * (y : ℂ) * Complex.I) := by fun_prop
      refine (integrable_const (1 : ℝ)).mono'
        (hm_exp.comp_aestronglyMeasurable hY.aestronglyMeasurable) ?_
      filter_upwards with ω
      rw [show ((c * t : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I =
        ((c * t * Y ω : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
    rw [hcf, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hint_cexp]
    refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    simp only [Complex.imCLM_apply]
    rw [show ((c * t : ℝ) : ℂ) * (Y ω : ℂ) * Complex.I =
      ((t * (c * Y ω) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_im]
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hmY_prod : AEStronglyMeasurable (fun z : ℝ × Ω₀ ↦ Y z.2) (μ.prod P) :=
    hY.aestronglyMeasurable.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd
  have hm_prod : AEStronglyMeasurable
      (Function.uncurry fun t ω ↦ t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * (c * Y ω)))
      (μ.prod P) :=
    (Measurable.aestronglyMeasurable (by fun_prop)).mul
      (Real.continuous_sin.comp_aestronglyMeasurable
        (measurable_fst.aestronglyMeasurable.mul (hmY_prod.const_mul c)))
  have hprod_int : Integrable
      (Function.uncurry fun t ω ↦ t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * (c * Y ω)))
      (μ.prod P) := by
    refine ((integrableOn_exp_neg_sq_div_two.const_mul c).mul_prod hY.norm).mono' hm_prod ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with z (ht : 0 < z.1)
    dsimp only [Function.uncurry_def]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_inv, abs_of_pos ht, abs_of_pos (Real.exp_pos _),
      Real.norm_eq_abs]
    have hsin : |Real.sin (z.1 * (c * Y z.2))| ≤ z.1 * c * |Y z.2| :=
      Real.abs_sin_le_abs.trans_eq
        (by rw [abs_mul, abs_mul, abs_of_pos ht, abs_of_nonneg hc_nonneg]; ring)
    calc z.1⁻¹ * Real.exp (-z.1 ^ 2 / 2) * |Real.sin (z.1 * (c * Y z.2))|
        ≤ z.1⁻¹ * Real.exp (-z.1 ^ 2 / 2) * (z.1 * c * |Y z.2|) := by gcongr
      _ = (c * Real.exp (-z.1 ^ 2 / 2)) * |Y z.2| := by field_simp [ht.ne']
  have h_outer :
      ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * (charFun (P.map Y) (c * t)).im =
        ∫ ω, (∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * (c * Y ω))) ∂P := by
    calc ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * (charFun (P.map Y) (c * t)).im
        = ∫ t in Ioi (0 : ℝ),
            ∫ ω, t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * (c * Y ω)) ∂P := by
          refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
          rw [him_eq t, ← integral_const_mul]
      _ = ∫ ω, (∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * (c * Y ω))) ∂P :=
          integral_integral_swap hprod_int
  have hint_inner : Integrable (fun ω ↦
      ∫ t in Ioi (0 : ℝ), t⁻¹ * Real.exp (-t ^ 2 / 2) * Real.sin (t * (c * Y ω))) P :=
    hprod_int.integral_prod_right
  rw [h_outer, ← integral_const_mul, show (1 / 2 : ℝ) = ∫ _ : Ω₀, (1 / 2 : ℝ) ∂P by simp,
    ← integral_sub (integrable_const (1 / 2 : ℝ)) (hint_inner.const_mul (1 / Real.pi))]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ integral_inv_mul_exp_neg_sq_div_two_mul_sin _)

private lemma integral_Ioi_rpow_neg_half_mul_exp {a x : ℝ} (ha : 0 < a) (hx : 0 ≤ x) :
    (a ^ (1 / 2 : ℝ) / (2 * Real.Gamma (1 / 2))) *
        ∫ u in Ioi x, u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-a * u) =
      gaussianQ (Real.sqrt (2 * a * x)) := by
  let w : ℝ := Real.sqrt (2 * a * x)
  let s : Set ℝ := Ioi w
  let psi : ℝ → ℝ := fun z ↦ z ^ 2 / (2 * a)
  have hw0 : 0 ≤ w := Real.sqrt_nonneg _
  have himg : psi '' s = Ioi x := by
    ext u; simp only [mem_image, Set.mem_Ioi, s, psi, w]
    refine ⟨?_, fun (hu : x < u) ↦ ⟨Real.sqrt (2 * a * u), ?_, ?_⟩⟩
    · rintro ⟨z, (hz : Real.sqrt (2 * a * x) < z), rfl⟩
      have hz2 : 2 * a * x < z ^ 2 := by
        calc 2 * a * x = (Real.sqrt (2 * a * x)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
          _ < z ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * a * x)]) hz
      exact (lt_div_iff₀ (by positivity)).mpr (by linarith)
    · exact Real.sqrt_lt_sqrt (by positivity) (by nlinarith)
    · rw [Real.sq_sqrt (by nlinarith)]; field_simp [ha.ne']
  have hderiv : ∀ z ∈ s, HasDerivWithinAt psi (z / a) s z := fun z _ ↦ by
    refine ((hasDerivAt_pow 2 z).div_const (2 * a)).hasDerivWithinAt.congr_deriv ?_; simp; ring
  have hmono : MonotoneOn psi s := fun z₁ hz₁ z₂ hz₂ hle ↦ by
    have hz10 : 0 < z₁ := lt_of_le_of_lt hw0 hz₁
    have hz20 : 0 < z₂ := lt_of_le_of_lt hw0 hz₂
    exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hle) (by positivity)
  have hjac := integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hderiv hmono
    (fun u ↦ u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-a * u))
  rw [himg] at hjac; rw [hjac, ← integral_const_mul]
  have hcongr : ∫ z in s, (a ^ (1 / 2 : ℝ) / (2 * Real.Gamma (1 / 2))) *
      ((z / a) • ((z ^ 2 / (2 * a)) ^ ((1 / 2 : ℝ) - 1) *
        Real.exp (-a * (z ^ 2 / (2 * a))))) = ∫ z in s, gaussianPDFReal 0 1 z := by
    refine setIntegral_congr_fun measurableSet_Ioi fun z (hz : w < z) ↦ ?_
    have hz0 : 0 < z := lt_of_le_of_lt hw0 hz
    have hpow : (z ^ 2 / (2 * a)) ^ ((1 / 2 : ℝ) - 1) = Real.sqrt (2 * a) / z := by
      have hpos : 0 < z ^ 2 / (2 * a) := by positivity
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, rpow_neg hpos.le,
        ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg z), Real.sqrt_sq hz0.le, inv_div]
    rw [smul_eq_mul, hpow, TauCeti.Probability.gaussianPDFReal_zero_one, Real.Gamma_one_half_eq,
      show -a * (z ^ 2 / (2 * a)) = -(z ^ 2 / 2) by field_simp [ha.ne']]
    have hc : a ^ (1 / 2 : ℝ) / (2 * Real.sqrt Real.pi) * (z / a * (Real.sqrt (2 * a) / z)) =
        (Real.sqrt (2 * Real.pi))⁻¹ := by
      have hs2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr zero_lt_two
      have hspi : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul zero_le_two a, Real.sqrt_mul zero_le_two Real.pi]
      field_simp [ha.ne', hz0.ne', hs2, hspi]; rw [Real.sq_sqrt ha.le, Real.sq_sqrt zero_le_two]
      ring
    rw [← mul_assoc (z / a), ← mul_assoc, hc]
  rw [hcongr, TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero w]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one, zero_sub]
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    ProbabilityTheory.gaussianQ_eq_one_sub_cdf]

/-- Equivalence between the conditional $Q$-function expectation $\mathbb{E}[Q(\sqrt{2 a \gamma})]$
and the CDF-based average BER integral `averageBERFromCDF (1 / 2) a (cdf (P.map γ))` (connecting
the unnumbered $P_{be, C}$ display to Eq. (13) at $(p, q) = (1/2, a)$ for any a.s. nonnegative
SNR $\gamma$). -/
theorem integral_gaussianQ_eq_averageBERFromCDF {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {a : ℝ} (ha : 0 < a) {γ : Ω₀ → ℝ}
    (hγ : AEMeasurable γ P) (hγ_nonneg : ∀ᵐ ω ∂P, 0 ≤ γ ω) :
    ∫ ω, gaussianQ (Real.sqrt (2 * a * γ ω)) ∂P =
      averageBERFromCDF (1 / 2) a (cdf (P.map γ)) := by
  let μ : Measure ℝ := P.map γ
  have hprob : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff hγ).mpr ‹IsProbabilityMeasure P›
  have hμ_nonneg : ∀ᵐ x ∂μ, 0 ≤ x := ae_iff.mpr (by
    rw [show {x : ℝ | ¬0 ≤ x} = (Ici (0 : ℝ))ᶜ from rfl,
      Measure.map_apply_of_aemeasurable hγ measurableSet_Ici.compl]
    exact ae_iff.mp hγ_nonneg)
  have hcontQ : Continuous fun x : ℝ ↦ gaussianQ (Real.sqrt (2 * a * x)) :=
    ProbabilityTheory.continuous_gaussianQ.comp (Real.continuous_sqrt.comp (by fun_prop))
  rw [← integral_map hγ hcontQ.aestronglyMeasurable]
  let f : ℝ → ℝ := fun u ↦ u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-a * u)
  let c : ℝ := a ^ (1 / 2 : ℝ) / (2 * Real.Gamma (1 / 2))
  let ν : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  have hf_int : Integrable f ν := integrableOn_rpow_mul_exp_neg_mul (by norm_num) ha
  have hf_meas : Measurable f := (measurable_id.pow_const _).mul (by fun_prop)
  have hset_eq : ∀ {x : ℝ}, 0 ≤ x →
      ∫ u in Ioi x, f u = ∫ u in Ioi (0 : ℝ), (if x ≤ u then f u else 0) := fun {x} hx ↦ by
    have hae : (Ioi x : Set ℝ) =ᵐ[volume] (Ioi (0 : ℝ) ∩ Ici x : Set ℝ) := by
      rcases eq_or_lt_of_le hx with rfl | hx_pos
      · rw [Set.inter_eq_left.mpr Set.Ioi_subset_Ici_self]
      · rw [Set.inter_eq_right.mpr (Ici_subset_Ioi.mpr hx_pos)]; exact Ioi_ae_eq_Ici
    rw [setIntegral_congr_set hae, ← setIntegral_indicator measurableSet_Ici]
    refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_; simp [Set.indicator]
  have h_lhs_eq : ∫ x, gaussianQ (Real.sqrt (2 * a * x)) ∂μ =
      c * ∫ x, (∫ u in Ioi (0 : ℝ), (if x ≤ u then f u else 0)) ∂μ := by
    rw [← integral_const_mul]; refine integral_congr_ae ?_
    filter_upwards [hμ_nonneg] with x hx
    rw [← integral_Ioi_rpow_neg_half_mul_exp ha hx, hset_eq hx]
  have h_prod_meas : AEStronglyMeasurable
      (Function.uncurry fun u x : ℝ ↦ if x ≤ u then f u else 0) (ν.prod μ) := by
    rw [show (Function.uncurry fun u x : ℝ ↦ if x ≤ u then f u else 0) =
      {z : ℝ × ℝ | z.2 ≤ z.1}.indicator (fun z : ℝ × ℝ ↦ f z.1) by
        ext ⟨u, x⟩; simp [Set.indicator]]
    exact ((hf_meas.comp measurable_fst).indicator
      (measurableSet_le measurable_snd measurable_fst)).aestronglyMeasurable
  have h_prod_int : Integrable
      (Function.uncurry fun u x : ℝ ↦ if x ≤ u then f u else 0) (ν.prod μ) := by
    refine (hf_int.mul_prod (integrable_const (1 : ℝ))).mono' h_prod_meas ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_restrict_mem measurableSet_Ioi)] with z (hu : 0 < z.1)
    dsimp only [Function.uncurry_def]
    have hf_pos : 0 ≤ f z.1 := mul_nonneg (rpow_nonneg hu.le _) (Real.exp_pos _).le
    rw [mul_one, Real.norm_eq_abs]; split_ifs <;> simp [abs_of_nonneg hf_pos, hf_pos]
  rw [h_lhs_eq, ← integral_integral_swap h_prod_int, averageBERFromCDF_def]; congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [show (fun x : ℝ ↦ if x ≤ u then f u else 0) = (Iic u).indicator (fun _ ↦ f u) by
      ext x; simp [Set.indicator],
    integral_indicator_const _ measurableSet_Iic, smul_eq_mul, @cdf_eq_real μ hprob u, mul_comm]

/-- Direct bridge between the unnumbered $P_{be, C}$ display and Eq. (13): when
$\gamma(\omega) = \rho\,Y(\omega)^2$ with $Y \ge 0$ a.s., $a > 0$, and $\rho \ge 0$, the
Annamalai–Tellambura–Bhargava integral equals `averageBERFromCDF (1 / 2) a (cdf (P.map γ))`. -/
theorem opsBERIntegral_eq_averageBERFromCDF_sq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {Y : Ω₀ → ℝ} (hY : Integrable Y P)
    (hY_nonneg : ∀ᵐ ω ∂P, 0 ≤ Y ω) {a ρ : ℝ} (ha : 0 < a) (hρ : 0 ≤ ρ) :
    opsBERIntegral (fun t ↦ charFun (P.map Y) t) a ρ =
      averageBERFromCDF (1 / 2) a (cdf (P.map (fun ω ↦ ρ * Y ω ^ 2))) := by
  rw [opsBERIntegral_eq_integral_gaussianQ hY]
  have hm : AEMeasurable (fun ω ↦ ρ * Y ω ^ 2) P :=
    (measurable_const_mul ρ |>.comp (measurable_id.pow_const 2)).comp_aemeasurable hY.aemeasurable
  have hnn : ∀ᵐ ω ∂P, 0 ≤ ρ * Y ω ^ 2 := ae_of_all _ fun ω ↦ mul_nonneg hρ (sq_nonneg _)
  rw [← integral_gaussianQ_eq_averageBERFromCDF ha hm hnn]
  refine integral_congr_ae ?_
  filter_upwards [hY_nonneg] with ω hω
  conv_rhs => rw [show 2 * a * (ρ * Y ω ^ 2) = (2 * a * ρ) * Y ω ^ 2 by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hω]

/-! ### Diversity Order Analysis (Section IV-C, Eq. (16)) -/

/-- High-SNR asymptotic limit of $\rho \cdot P_{be, R}(\rho)$: for $0 < p \le 1$, $q > 0$, and
$t \mapsto t \|H(t)\|$ integrable on $(0, \infty)$,
$\lim_{\rho \to \infty} \rho\,P_{be, R}(\rho) = \frac{p}{4 q}\int_0^\infty t\,\mathcal{H}(t)\,
\mathrm{d}t$ (Section IV-C, Eq. (16), `RISCOMMLsubmitted.tex:228-232`). -/
theorem tendsto_mul_rpsBERSingleIntegral_atTop {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1)
    (hq : 0 < q) {H : ℝ → ℝ} (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi 0)))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0)) :
    Tendsto (fun ρ ↦ ρ * rpsBERSingleIntegral p q ρ H) atTop
      (𝓝 ((p / (4 * q)) * ∫ t in Ioi (0 : ℝ), t * H t)) := by
  have hb2 : ∀ n : ℕ, (2 : ℝ) + n ≠ 0 := fun n ↦ by positivity
  have h_kummer_bound : ∀ {z : ℝ}, z ≤ 0 → 0 ≤ Real.kummerM (1 + p) 2 z ∧
      Real.kummerM (1 + p) 2 z ≤ 1 := fun {z} hz ↦ by
    rcases lt_or_eq_of_le hp1 with hlt | rfl
    · exact ⟨(Real.kummerM_pos (by positivity) (by linarith) z).le,
        Real.kummerM_le_one (by positivity) (by linarith) hz⟩
    · norm_num; rw [Real.kummerM_self hb2 z]
      exact ⟨(Real.exp_pos z).le, Real.exp_le_one_iff.mpr hz⟩
  have h_int_lim : Tendsto (fun ρ : ℝ ↦
      ∫ t in Ioi (0 : ℝ), t * Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) * H t)
      atTop (𝓝 (∫ t in Ioi (0 : ℝ), t * H t)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun t : ℝ ↦ t * ‖H t‖) ?_ ?_ hH_int ?_
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ _
      exact (continuous_id.mul ((Real.continuous_kummerM (1 + p) hb2).comp
        (by fun_prop))).aestronglyMeasurable.mul hH_meas
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht0 : 0 < t)
      have hz : -t ^ 2 / (4 * q * ρ) ≤ 0 := by rw [neg_div, neg_nonpos]; positivity
      obtain ⟨hk0, hk1⟩ := h_kummer_bound hz
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos ht0, abs_of_nonneg hk0, Real.norm_eq_abs]
      calc t * Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) * |H t|
          ≤ t * 1 * |H t| := by gcongr
        _ = t * |H t| := by ring
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
      have h_arg : Tendsto (fun ρ : ℝ ↦ -t ^ 2 / (4 * q * ρ)) atTop (𝓝 0) := by
        simpa using tendsto_const_nhds.div_atTop
          (Tendsto.const_mul_atTop (by positivity) tendsto_id)
      have h_km : Tendsto (fun ρ : ℝ ↦ Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)))
          atTop (𝓝 1) := by
        conv_rhs => rw [← Real.kummerM_zero_right (1 + p) 2]
        exact (Real.continuous_kummerM (1 + p) hb2).continuousAt.tendsto.comp h_arg
      simpa using (tendsto_const_nhds.mul h_km).mul tendsto_const_nhds
  have h_eq : ∀ᶠ ρ in atTop, ρ * rpsBERSingleIntegral p q ρ H =
      (p / (4 * q)) *
        ∫ t in Ioi (0 : ℝ), t * Real.kummerM (1 + p) 2 (-t ^ 2 / (4 * q * ρ)) * H t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with ρ hρ
    rw [rpsBERSingleIntegral_def, ← mul_assoc]
    congr 1; field_simp [hρ.ne', hq.ne']
  exact (h_int_lim.const_mul (p / (4 * q))).congr' (h_eq.mono fun _ h ↦ h.symm)

/-- The diversity order $-\lim_{\rho \to \infty} \frac{\ln P_{be, R}(\rho)}{\ln \rho}$ of the
Random Phase Shifting scheme equals $1$, independent of the number $N$ of RIS elements and all
Nakagami-$m$ fading parameters (Section IV-C, `RISCOMMLsubmitted.tex:233`). -/
theorem rpsDiversityOrder_eq_one {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q)
    {H : ℝ → ℝ} (hH_meas : AEStronglyMeasurable H (volume.restrict (Ioi 0)))
    (hH_int : IntegrableOn (fun t ↦ t * ‖H t‖) (Ioi 0))
    (hH_pos : 0 < ∫ t in Ioi (0 : ℝ), t * H t) :
    Tendsto (fun ρ ↦ -Real.log (rpsBERSingleIntegral p q ρ H) / Real.log ρ) atTop (𝓝 1) := by
  let C : ℝ := (p / (4 * q)) * ∫ t in Ioi (0 : ℝ), t * H t
  have hC : 0 < C := mul_pos (by positivity) hH_pos
  have hlim := tendsto_mul_rpsBERSingleIntegral_atTop hp0 hp1 hq hH_meas hH_int
  have hdiv_lim : Tendsto (fun ρ ↦ Real.log (ρ * rpsBERSingleIntegral p q ρ H) / Real.log ρ)
      atTop (𝓝 0) :=
    ((Real.continuousAt_log hC.ne').tendsto.comp hlim).div_atTop Real.tendsto_log_atTop
  have h_id : ∀ᶠ ρ in atTop, -Real.log (rpsBERSingleIntegral p q ρ H) / Real.log ρ =
      1 - Real.log (ρ * rpsBERSingleIntegral p q ρ H) / Real.log ρ := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      hlim.eventually (eventually_gt_nhds (by linarith : C / 2 < C))] with ρ hρ1 hprod
    have hρ0 : 0 < ρ := zero_lt_one.trans hρ1
    have hber_pos : 0 < rpsBERSingleIntegral p q ρ H :=
      pos_of_mul_pos_right (by linarith) hρ0.le
    rw [Real.log_mul hρ0.ne' hber_pos.ne']
    field_simp [(Real.log_pos hρ1).ne']; ring
  simpa using (tendsto_const_nhds.sub hdiv_lim).congr' (h_id.mono fun _ h ↦ h.symm)

/-- Rayleigh-fading witness instantiating `rpsDiversityOrder_eq_one` on the product Hankel
transform `rpsCharacteristicHankel` with $m_{h_n} = m_{g_n} = m_{h_d} = 1$, $\Omega_{h_d} > 0$,
and $\Omega_{h_n}, \Omega_{g_n} \ge 0$ (Section IV-C). -/
theorem rpsDiversityOrder_rayleigh_eq_one {ι : Type*} (s : Finset ι) {p q : ℝ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q)
    {ΩH ΩG : ι → ℝ} (hΩH : ∀ n ∈ s, 0 ≤ ΩH n) (hΩG : ∀ n ∈ s, 0 ≤ ΩG n)
    {ΩHd : ℝ} (hΩHd : 0 < ΩHd) :
    Tendsto (fun ρ ↦ -Real.log (rpsBERSingleIntegral p q ρ
        (rpsCharacteristicHankel s (fun _ ↦ 1) (fun _ ↦ 1) ΩH ΩG 1 ΩHd)) / Real.log ρ)
      atTop (𝓝 1) := by
  obtain ⟨hH_cont, _, hH_int, hH_pos⟩ :=
    integrableOn_mul_rpsCharacteristicHankel_rayleigh s hΩH hΩG hΩHd
  exact rpsDiversityOrder_eq_one hp0 hp1 hq hH_cont.aestronglyMeasurable hH_int hH_pos

/-- General double Nakagami-$m$ no-direct-link witness instantiating `rpsDiversityOrder_eq_one`:
whenever $|s| \ge 2$, $m_{h_n}, m_{g_n}, \Omega_{h_n}, \Omega_{g_n} > 0$, and
$\sum_{n \in s} \min\{m_{h_n}, m_{g_n}\} > 1$, the RPS diversity order equals $1$ independent of
$N$ and all Nakagami-$m$ fading parameters (Section IV-C, `RISCOMMLsubmitted.tex:227-233`). -/
theorem rpsDiversityOrder_noDirect_eq_one {ι : Type*} (s : Finset ι) (hs : 2 ≤ s.card)
    {p q : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hq : 0 < q)
    {mH mG ΩH ΩG : ι → ℝ} (hmH : ∀ n ∈ s, 0 < mH n) (hmG : ∀ n ∈ s, 0 < mG n)
    (hΩH : ∀ n ∈ s, 0 < ΩH n) (hΩG : ∀ n ∈ s, 0 < ΩG n)
    (hsum : 1 < ∑ n ∈ s, min (mH n) (mG n)) :
    Tendsto (fun ρ ↦ -Real.log (rpsBERSingleIntegral p q ρ
        (rpsCharacteristicHankelNoDirect s mH mG ΩH ΩG)) / Real.log ρ)
      atTop (𝓝 1) := by
  obtain ⟨hH_cont, _, hH_int⟩ :=
    integrableOn_mul_rpsCharacteristicHankel_noDirect s hmH hmG hΩH hΩG hsum
  have hH_pos := rpsCharacteristicHankel_noDirect_integral_pos s hs hmH hmG hΩH hΩG hsum
  exact rpsDiversityOrder_eq_one hp0 hp1 hq hH_cont.aestronglyMeasurable hH_int hH_pos

/-- True diversity order of the Optimal Phase Shifting scheme without direct link over independent
double Nakagami-$m$ fading channels: $d_{\mathrm{OPS}} = \sum_{n=1}^N \min\{m_{h_n}, m_{g_n}\}$
(Section IV-C; see `opsDiversityOrderPaper` for the formula printed at `RISCOMMLsubmitted.tex:234`).
-/
@[expose, nolint defsWithUnderscore]
noncomputable def opsDiversityOrder {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ) : ℝ :=
  ∑ n ∈ s, min (mH n) (mG n)

/-- Unfolding lemma for `opsDiversityOrder`. -/
theorem opsDiversityOrder_def {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ) :
    opsDiversityOrder s mH mG = ∑ n ∈ s, min (mH n) (mG n) :=
  rfl

/-- Diversity order formula stated in `RISCOMMLsubmitted.tex:234` for Optimal Phase Shifting
without direct link:
$d_{\mathrm{OPS}}^{\mathrm{paper}} = \min\left\{\sum_{n=1}^N m_{h_n}, \sum_{n=1}^N m_{g_n}\right\}$
(Section IV-C). -/
@[expose, nolint defsWithUnderscore]
noncomputable def opsDiversityOrderPaper {ι : Type*} (s : Finset ι)
    (mH mG : ι → ℝ) : ℝ :=
  min (∑ n ∈ s, mH n) (∑ n ∈ s, mG n)

/-- Unfolding lemma for `opsDiversityOrderPaper`. -/
theorem opsDiversityOrderPaper_def {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ) :
    opsDiversityOrderPaper s mH mG = min (∑ n ∈ s, mH n) (∑ n ∈ s, mG n) :=
  rfl

/-- Nonnegativity of `opsDiversityOrder` when all fading shape parameters are nonnegative. -/
theorem opsDiversityOrder_nonneg {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ)
    (hh : ∀ n ∈ s, 0 ≤ mH n) (hg : ∀ n ∈ s, 0 ≤ mG n) :
    0 ≤ opsDiversityOrder s mH mG := by
  rw [opsDiversityOrder_def]
  exact Finset.sum_nonneg fun n hn ↦ le_min (hh n hn) (hg n hn)

/-- Agreement of `opsDiversityOrder` and `opsDiversityOrderPaper` when $m_{h_n} \le m_{g_n}$ for
every $n \in s$. -/
theorem opsDiversityOrder_eq_paper_of_le {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ)
    (hle : ∀ n ∈ s, mH n ≤ mG n) :
    opsDiversityOrder s mH mG = opsDiversityOrderPaper s mH mG := by
  rw [opsDiversityOrder_def, opsDiversityOrderPaper_def,
    Finset.sum_congr rfl fun n hn ↦ min_eq_left (hle n hn), min_eq_left (Finset.sum_le_sum hle)]

/-- Agreement of `opsDiversityOrder` and `opsDiversityOrderPaper` when $m_{g_n} \le m_{h_n}$ for
every $n \in s$. -/
theorem opsDiversityOrder_eq_paper_of_ge {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ)
    (hge : ∀ n ∈ s, mG n ≤ mH n) :
    opsDiversityOrder s mH mG = opsDiversityOrderPaper s mH mG := by
  rw [opsDiversityOrder_def, opsDiversityOrderPaper_def,
    Finset.sum_congr rfl fun n hn ↦ min_eq_right (hge n hn), min_eq_right (Finset.sum_le_sum hge)]

/-- For i.i.d. fading parameters $m_{h_n} = m_h$ and $m_{g_n} = m_g$ across $N = |s|$ elements,
the OPS diversity order scales linearly as $N \min\{m_h, m_g\}$. -/
theorem opsDiversityOrder_iid {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ) (mh mg : ℝ)
    (hh : ∀ n ∈ s, mH n = mh) (hg : ∀ n ∈ s, mG n = mg) :
    opsDiversityOrder s mH mG = (s.card : ℝ) * min mh mg := by
  rw [opsDiversityOrder_def, Finset.sum_congr rfl fun n hn ↦ by rw [hh n hn, hg n hn],
    Finset.sum_const, nsmul_eq_mul]

/-- Agreement of `opsDiversityOrder` and `opsDiversityOrderPaper` in the i.i.d. fading regime. -/
theorem opsDiversityOrder_eq_paper_iid {ι : Type*} (s : Finset ι) (mH mG : ι → ℝ)
    (mh mg : ℝ) (hh : ∀ n ∈ s, mH n = mh) (hg : ∀ n ∈ s, mG n = mg) :
    opsDiversityOrder s mH mG = opsDiversityOrderPaper s mH mG := by
  rcases le_total mh mg with hle | hge
  · exact opsDiversityOrder_eq_paper_of_le s mH mG fun n hn ↦ by rw [hh n hn, hg n hn]; exact hle
  · exact opsDiversityOrder_eq_paper_of_ge s mH mG fun n hn ↦ by rw [hh n hn, hg n hn]; exact hge

/-- Whenever $N \ge 1$ and $m_{h_n} > 1, m_{g_n} > 1$ for every element $n \in s$, Optimal Phase
Shifting achieves strictly higher diversity order than Random Phase Shifting
($1 < d_{\mathrm{OPS}}$). -/
theorem rpsDiversityOrder_lt_opsDiversityOrder {ι : Type*} (s : Finset ι) (hs : 1 ≤ s.card)
    (mH mG : ι → ℝ) (hh : ∀ n ∈ s, 1 < mH n) (hg : ∀ n ∈ s, 1 < mG n) :
    1 < opsDiversityOrder s mH mG := by
  rw [opsDiversityOrder_def]
  have hs_pos : (1 : ℝ) ≤ (s.card : ℝ) := by exact_mod_cast hs
  have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
  calc
    (1 : ℝ) ≤ (s.card : ℝ) := hs_pos
    _ = ∑ _n ∈ s, (1 : ℝ) := by simp
    _ < ∑ n ∈ s, min (mH n) (mG n) :=
      Finset.sum_lt_sum_of_nonempty hs_ne fun n hn ↦ lt_min (hh n hn) (hg n hn)

end

end Papers.arxiv_2309_11893
