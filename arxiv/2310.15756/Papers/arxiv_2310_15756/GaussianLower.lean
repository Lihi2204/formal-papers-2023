module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Longguang Li, "On the Low-SNR Asymptotic
   Capacity of Two Types of Optical Wireless Channels under Average-Intensity Constraints",
   arXiv:2310.15756 (v1), https://arxiv.org/abs/2310.15756v1. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_15756/README.md.
-/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import Papers.arxiv_2310_15756.ChannelModel
public import Papers.arxiv_2310_15756.GaussianUpper

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Binary-Input Fano Lower Bound and Theorem 1 for the Gaussian Optical Intensity Channel

Formalizes the binary-input maximum a posteriori (MAP) error probability analysis, Fano lower
bound, and low-SNR capacity limit
$\lim_{\mathcal{E} \to 0^+}
\frac{\mathsf{C}_{\mathrm{G}}(\mathcal{E})}{\mathcal{E}\sqrt{\log(1/\mathcal{E})}}
= \frac{1}{\sqrt{2}}$
for the Gaussian optical intensity channel under an average-intensity constraint under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2310_15756.gaussianLowerAmp`,
  `Papers.arxiv_2310_15756.gaussianLowerThreshold`,
  `Papers.arxiv_2310_15756.gaussianLowerErrorProb`: binary-input amplitude
  $x_0(\mathcal{E}) = a_{\mathrm{G}} \sqrt{\log(1/\mathcal{E})}$, MAP likelihood-ratio decision
  threshold $t(\mathcal{E}) = \frac{x_0(\mathcal{E})}{2} +
  \frac{\log(x_0(\mathcal{E})/\mathcal{E} - 1)}{x_0(\mathcal{E})}$, and MAP error probability
  $\mathrm{P}_{\mathrm{e}}(\mathcal{E})$ on $(t(\mathcal{E}), \infty)$.
- `Papers.arxiv_2310_15756.eventually_isAdmissibleInput_binaryInputMeasure`,
  `Papers.arxiv_2310_15756.gaussianLowerErrorProb_eq_gaussianQ`,
  `Papers.arxiv_2310_15756.gaussianLowerErrorProb_eq`: eventual admissibility of the binary
  input distribution and exact evaluation of $\mathrm{P}_{\mathrm{e}}(\mathcal{E})$ via
  `ProbabilityTheory.gaussianQ`.
- `Papers.arxiv_2310_15756.eventually_gaussianLowerErrorProb_le`,
  `Papers.arxiv_2310_15756.tendsto_binEntropy_gaussianLowerErrorProb_div`,
  `Papers.arxiv_2310_15756.le_liminf_binEntropy_gaussianLowerPrior_div`: polynomial decay
  $\mathrm{P}_{\mathrm{e}}(\mathcal{E}) \le 2 \mathcal{E}^\gamma$ with $\gamma > 1$ for
  $a_{\mathrm{G}} > \sqrt{2}$, vanishing normalized error entropy, and asymptotic prior entropy
  lower bound.
- `Papers.arxiv_2310_15756.le_liminf_gaussianChannelCapacity_div_of_gt`,
  `Papers.arxiv_2310_15756.le_liminf_gaussianChannelCapacity_div`,
  `Papers.arxiv_2310_15756.gaussianChannelCapacity_tendsto`: low-SNR capacity `liminf` lower
  bound and Theorem 1.

## Source correspondence

In `TwoOpticalChannels.tex` (`arXiv:2310.15756v1`):

- Section `\label{secteq12}`, binary input, MAP decision threshold (`eq:maprule`), and error
  probability formula (`eq:peexp2`):
  `gaussianLowerAmp`, `gaussianLowerThreshold`, `gaussianLowerErrorProb`,
  `eventually_isAdmissibleInput_binaryInputMeasure`, `gaussianLowerErrorProb_eq_gaussianQ`,
  `gaussianLowerErrorProb_eq`.
- Section `\label{secteq12}`, error probability decay (`eq:simplq`–`eq:finalpe2`) and binary
  entropy asymptotics (`eq:dpi`–`eq:EEEE2013`):
  `eventually_gaussianLowerErrorProb_le`, `tendsto_binEntropy_gaussianLowerErrorProb_div`,
  `le_liminf_binEntropy_gaussianLowerPrior_div`.
- Section `\label{secteq12}` (`eq:finalupp2`–`eq:12`) and Theorem `\label{thm1}`:
  `le_liminf_gaussianChannelCapacity_div_of_gt`, `le_liminf_gaussianChannelCapacity_div`,
  `gaussianChannelCapacity_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2310_15756

/-! ### Binary input, MAP decision threshold, and error probability -/

section BinaryInputAndErrorProb

/-- Binary-input high-level amplitude $x_0(\mathcal{E}) = a_{\mathrm{G}} \sqrt{\log(1/\mathcal{E})}$
for the Gaussian optical intensity channel low-SNR lower bound. -/
def gaussianLowerAmp (aG E : ℝ) : ℝ :=
  aG * Real.sqrt (Real.log (1 / E))

/-- Definitional unfolding of `gaussianLowerAmp`. -/
theorem gaussianLowerAmp_def (aG E : ℝ) :
    gaussianLowerAmp aG E = aG * Real.sqrt (Real.log (1 / E)) :=
  rfl

/-- MAP likelihood-ratio decision threshold
$t(\mathcal{E}) = \frac{x_0(\mathcal{E})}{2} +
\frac{\log(x_0(\mathcal{E})/\mathcal{E} - 1)}{x_0(\mathcal{E})}$
for the binary-input Gaussian optical intensity channel. -/
def gaussianLowerThreshold (aG E : ℝ) : ℝ :=
  let x₀ := gaussianLowerAmp aG E
  x₀ / 2 + Real.log (x₀ / E - 1) / x₀

/-- Definitional unfolding of `gaussianLowerThreshold`. -/
theorem gaussianLowerThreshold_def (aG E : ℝ) :
    gaussianLowerThreshold aG E =
      gaussianLowerAmp aG E / 2 +
        Real.log (gaussianLowerAmp aG E / E - 1) / gaussianLowerAmp aG E :=
  rfl

/-- MAP error probability
$\mathrm{P}_{\mathrm{e}}(\mathcal{E}) = (1 - \mathcal{E}/x_0) \Pr(Y > t \mid X = 0) +
(\mathcal{E}/x_0) \Pr(Y \le t \mid X = x_0)$
on the decision region `Set.Ioi (gaussianLowerThreshold aG E)`. -/
def gaussianLowerErrorProb (aG E : ℝ) : ℝ :=
  let x₀ := gaussianLowerAmp aG E
  let t := gaussianLowerThreshold aG E
  (1 - E / x₀) * (gaussianOpticalKernel 0).real (Set.Ioi t) +
    (E / x₀) * (gaussianOpticalKernel x₀).real (Set.Ioi t)ᶜ

/-- Definitional unfolding of `gaussianLowerErrorProb`. -/
theorem gaussianLowerErrorProb_def (aG E : ℝ) :
    gaussianLowerErrorProb aG E =
      (1 - E / gaussianLowerAmp aG E) *
          (gaussianOpticalKernel 0).real (Set.Ioi (gaussianLowerThreshold aG E)) +
        (E / gaussianLowerAmp aG E) *
          (gaussianOpticalKernel (gaussianLowerAmp aG E)).real
            (Set.Ioi (gaussianLowerThreshold aG E))ᶜ :=
  rfl

private lemma tendsto_sqrt_log_inv_nhdsGT_zero_lower :
    Tendsto (fun E : ℝ ↦ Real.sqrt (Real.log (1 / E))) (𝓝[>] 0) atTop := by
  have hinv : Tendsto (fun E : ℝ ↦ 1 / E) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun E : ℝ ↦ Real.log (1 / E)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hsqrt : Tendsto Real.sqrt atTop atTop := by
    simpa only [← Real.sqrt_eq_rpow] using tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)
  exact hsqrt.comp hlog

/-- For `aG > 0`, the binary-input amplitude `gaussianLowerAmp aG E` diverges to `+∞` as `E → 0⁺`.
-/
theorem tendsto_gaussianLowerAmp_atTop {aG : ℝ} (haG : 0 < aG) :
    Tendsto (gaussianLowerAmp aG) (𝓝[>] 0) atTop := by
  have h : Tendsto (fun E : ℝ ↦ Real.sqrt (Real.log (1 / E)) * aG) (𝓝[>] 0) atTop :=
    tendsto_sqrt_log_inv_nhdsGT_zero_lower.atTop_mul_const haG
  exact h.congr fun E ↦ mul_comm _ _

/-- For `aG > 0`, eventually as `E → 0⁺` we have `0 < gaussianLowerAmp aG E`. -/
theorem eventually_gaussianLowerAmp_pos {aG : ℝ} (haG : 0 < aG) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ), 0 < gaussianLowerAmp aG E := by
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with E hE0 hE1
  have hE0' : 0 < E := hE0
  have hE1' : E < 1 := hE1
  have hlog : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0').mpr hE1')
  rw [gaussianLowerAmp_def]
  exact mul_pos haG (Real.sqrt_pos.mpr hlog)

/-- For `aG > 0`, eventually as `E → 0⁺` the binary-input prior `p(E) = E / gaussianLowerAmp aG E`
lies strictly in `(0, 1)`. -/
theorem eventually_gaussianLowerPrior_mem_Ioo {aG : ℝ} (haG : 0 < aG) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ),
      0 < E / gaussianLowerAmp aG E ∧ E / gaussianLowerAmp aG E < 1 := by
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    (tendsto_gaussianLowerAmp_atTop haG).eventually_ge_atTop 1] with E hE0 hE1 hx₀
  have hE0' : 0 < E := hE0
  have hE1' : E < 1 := hE1
  have hx₀_pos : 0 < gaussianLowerAmp aG E := lt_of_lt_of_le zero_lt_one hx₀
  refine ⟨div_pos hE0' hx₀_pos, ?_⟩
  rw [div_lt_one hx₀_pos]
  exact hE1'.trans_le hx₀

/-- For `aG > 0`, eventually as `E → 0⁺` the binary input distribution
`binaryInputMeasure (E / gaussianLowerAmp aG E) (gaussianLowerAmp aG E)` is admissible under
average-intensity constraint `E`. -/
theorem eventually_isAdmissibleInput_binaryInputMeasure {aG : ℝ} (haG : 0 < aG) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ),
      IsAdmissibleInput E
        (binaryInputMeasure (E / gaussianLowerAmp aG E) (gaussianLowerAmp aG E)) := by
  filter_upwards [eventually_gaussianLowerPrior_mem_Ioo haG,
    eventually_gaussianLowerAmp_pos haG] with E hp hx₀
  refine isAdmissibleInput_binaryInputMeasure hp.1.le hp.2.le hx₀.le ?_
  rw [div_mul_cancel₀ E hx₀.ne']

/-- For `aG > 0`, eventually as `E → 0⁺`, `y > gaussianLowerThreshold aG E` characterizes the MAP
decision region `(1 - p) φ(y) < p φ(y - x₀)` with `p = E / x₀`. -/
theorem eventually_map_decision_iff {aG : ℝ} (haG : 0 < aG) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ), ∀ y : ℝ,
      (1 - E / gaussianLowerAmp aG E) * gaussianPDFReal 0 1 y <
        (E / gaussianLowerAmp aG E) * gaussianPDFReal (gaussianLowerAmp aG E) 1 y ↔
        gaussianLowerThreshold aG E < y := by
  filter_upwards [eventually_mem_nhdsWithin,
    eventually_gaussianLowerPrior_mem_Ioo haG,
    eventually_gaussianLowerAmp_pos haG] with E hE0 hp hx₀ y
  have hE0' : 0 < E := hE0
  set x₀ : ℝ := gaussianLowerAmp aG E
  set p : ℝ := E / x₀
  have hp0 : 0 < p := hp.1
  have hp1 : p < 1 := hp.2
  have h1mp : 0 < 1 - p := sub_pos.mpr hp1
  have hratio_eq : (1 - p) / p = x₀ / E - 1 := by
    dsimp only [p]
    field_simp [hx₀.ne', hE0'.ne']
  have hratio_pos : 0 < x₀ / E - 1 := by
    rw [← hratio_eq]
    exact div_pos h1mp hp0
  have hpdf0 : gaussianPDFReal 0 1 y =
      (Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2)) :=
    TauCeti.Probability.gaussianPDFReal_zero_one y
  have hpdfx : gaussianPDFReal x₀ 1 y =
      (Real.sqrt (2 * π))⁻¹ * Real.exp (-((y - x₀) ^ 2 / 2)) := by
    have hsub : gaussianPDFReal x₀ 1 y = gaussianPDFReal 0 1 (y - x₀) := by
      simpa using (gaussianPDFReal_sub (μ := 0) (v := 1) y x₀).symm
    rw [hsub, TauCeti.Probability.gaussianPDFReal_zero_one]
  have hsq_pos : 0 < Real.sqrt (2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hinv_pos : 0 < (Real.sqrt (2 * π))⁻¹ := inv_pos.mpr hsq_pos
  have hexp_diff : Real.exp (-((y - x₀) ^ 2 / 2)) =
      Real.exp (-(y ^ 2 / 2)) * Real.exp (x₀ * y - x₀ ^ 2 / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [hpdf0, hpdfx, hexp_diff]
  have h_iff1 :
      (1 - p) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2))) <
        p * ((Real.sqrt (2 * π))⁻¹ * (Real.exp (-(y ^ 2 / 2)) *
          Real.exp (x₀ * y - x₀ ^ 2 / 2))) ↔
      (1 - p) / p < Real.exp (x₀ * y - x₀ ^ 2 / 2) := by
    have hcomm1 : (1 - p) * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2))) =
        ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2))) * (1 - p) := by ring
    have hcomm2 :
        p * ((Real.sqrt (2 * π))⁻¹ * (Real.exp (-(y ^ 2 / 2)) *
          Real.exp (x₀ * y - x₀ ^ 2 / 2))) =
        ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(y ^ 2 / 2))) *
          (p * Real.exp (x₀ * y - x₀ ^ 2 / 2)) := by ring
    rw [hcomm1, hcomm2, mul_lt_mul_iff_of_pos_left (mul_pos hinv_pos (Real.exp_pos _)),
      div_lt_iff₀' hp0]
  rw [h_iff1, hratio_eq, ← Real.log_lt_iff_lt_exp hratio_pos, gaussianLowerThreshold_def]
  change Real.log (x₀ / E - 1) < x₀ * y - x₀ ^ 2 / 2 ↔ x₀ / 2 + Real.log (x₀ / E - 1) / x₀ < y
  constructor
  · intro h
    have h1 : Real.log (x₀ / E - 1) + x₀ ^ 2 / 2 < x₀ * y := by linarith
    have h2 : (Real.log (x₀ / E - 1) + x₀ ^ 2 / 2) / x₀ < y := (div_lt_iff₀' hx₀).mpr h1
    have h3 : (Real.log (x₀ / E - 1) + x₀ ^ 2 / 2) / x₀ =
        x₀ / 2 + Real.log (x₀ / E - 1) / x₀ := by
      field_simp [hx₀.ne']
      ring
    rwa [h3] at h2
  · intro h
    have h1 : x₀ * (x₀ / 2 + Real.log (x₀ / E - 1) / x₀) < x₀ * y :=
      mul_lt_mul_of_pos_left h hx₀
    have h2 : x₀ * (x₀ / 2 + Real.log (x₀ / E - 1) / x₀) =
        x₀ ^ 2 / 2 + Real.log (x₀ / E - 1) := by
      field_simp [hx₀.ne']
    linarith

private lemma gaussianOpticalKernel_real_compl_Ioi (x₀ t : ℝ) :
    (gaussianOpticalKernel x₀).real (Set.Ioi t)ᶜ = gaussianQ (x₀ - t) := by
  rw [gaussianOpticalKernel_apply, Set.compl_Ioi, ← cdf_eq_real,
    TauCeti.Probability.cdf_gaussianReal_eq_cdf_zero_one x₀ one_ne_zero t]
  simp only [NNReal.coe_one, Real.sqrt_one, div_one]
  rw [show t - x₀ = -(x₀ - t) by ring, gaussianQ_eq_cdf_neg]

/-- Evaluation of `gaussianLowerErrorProb aG E` via `ProbabilityTheory.gaussianQ` in terms of
`gaussianLowerThreshold aG E`. -/
theorem gaussianLowerErrorProb_eq_gaussianQ (aG E : ℝ) :
    gaussianLowerErrorProb aG E =
      (1 - E / gaussianLowerAmp aG E) * gaussianQ (gaussianLowerThreshold aG E) +
        (E / gaussianLowerAmp aG E) *
          gaussianQ (gaussianLowerAmp aG E - gaussianLowerThreshold aG E) := by
  rw [gaussianLowerErrorProb_def, gaussianOpticalKernel_apply, ← gaussianQ_eq_measureReal_Ioi,
    gaussianOpticalKernel_real_compl_Ioi]

/-- Expanded closed-form expression for `gaussianLowerErrorProb aG E` in terms of
`ProbabilityTheory.gaussianQ`. -/
theorem gaussianLowerErrorProb_eq (aG E : ℝ) :
    gaussianLowerErrorProb aG E =
      (1 - E / gaussianLowerAmp aG E) *
          gaussianQ (gaussianLowerAmp aG E / 2 +
            Real.log (gaussianLowerAmp aG E / E - 1) / gaussianLowerAmp aG E) +
        (E / gaussianLowerAmp aG E) *
          gaussianQ (gaussianLowerAmp aG E / 2 -
            Real.log (gaussianLowerAmp aG E / E - 1) / gaussianLowerAmp aG E) := by
  rw [gaussianLowerErrorProb_eq_gaussianQ, gaussianLowerThreshold_def]
  have hsub :
      gaussianLowerAmp aG E -
          (gaussianLowerAmp aG E / 2 +
            Real.log (gaussianLowerAmp aG E / E - 1) / gaussianLowerAmp aG E) =
        gaussianLowerAmp aG E / 2 -
          Real.log (gaussianLowerAmp aG E / E - 1) / gaussianLowerAmp aG E := by
    ring
  rw [hsub]

end BinaryInputAndErrorProb

/-! ### Error probability decay and binary entropy asymptotics -/

section ErrorAndEntropyAsymptotics

private lemma gaussianLowerExp_sub_one_eq {aG : ℝ} (haG : aG ≠ 0) :
    (1 / 2 : ℝ) * (aG / 2 + 1 / aG) ^ 2 - 1 = (aG ^ 2 - 2) ^ 2 / (8 * aG ^ 2) := by
  field_simp [haG]
  ring

private lemma two_lt_sq_of_sqrt_two_lt {aG : ℝ} (haG : Real.sqrt 2 < aG) : 2 < aG ^ 2 := by
  have h1 : Real.sqrt 2 ^ 2 < aG ^ 2 := pow_lt_pow_left₀ haG (Real.sqrt_nonneg 2) two_ne_zero
  rwa [Real.sq_sqrt zero_le_two] at h1

private lemma one_lt_gaussianLowerExp {aG : ℝ} (haG : Real.sqrt 2 < aG) :
    1 < (1 / 2 : ℝ) * (aG / 2 + 1 / aG) ^ 2 := by
  have haG_pos : 0 < aG := (Real.sqrt_pos.mpr two_pos).trans haG
  have h2_lt : 2 < aG ^ 2 := two_lt_sq_of_sqrt_two_lt haG
  have hnum : 0 < (aG ^ 2 - 2) ^ 2 := sq_pos_of_pos (sub_pos.mpr h2_lt)
  have hden : 0 < 8 * aG ^ 2 := by positivity
  have hdiff : 0 < (1 / 2 : ℝ) * (aG / 2 + 1 / aG) ^ 2 - 1 := by
    rw [gaussianLowerExp_sub_one_eq haG_pos.ne']
    exact div_pos hnum hden
  linarith

private lemma one_add_half_sub_sq_eq {aG : ℝ} (haG : aG ≠ 0) :
    1 + (1 / 2 : ℝ) * (aG / 2 - 1 / aG) ^ 2 = (1 / 2 : ℝ) * (aG / 2 + 1 / aG) ^ 2 := by
  field_simp [haG]
  ring

private lemma gaussianQ_le_exp_neg_sq_div_two {z : ℝ} (hz : 1 ≤ z) :
    gaussianQ z ≤ Real.exp (-(z ^ 2 / 2)) := by
  have hz_pos : 0 < z := lt_of_lt_of_le zero_lt_one hz
  have hq_nn : 0 ≤ gaussianQ z := gaussianQ_nonneg z
  have hgordon : z * gaussianQ z < gaussianPDFReal 0 1 z := mul_gaussianQ_lt_gaussianPDFReal z
  have hq_le : gaussianQ z ≤ gaussianPDFReal 0 1 z := by
    calc gaussianQ z = 1 * gaussianQ z := (one_mul _).symm
      _ ≤ z * gaussianQ z := mul_le_mul_of_nonneg_right hz hq_nn
      _ ≤ gaussianPDFReal 0 1 z := hgordon.le
  have h2le : (2 : ℝ) ≤ Real.sqrt (2 * π) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hinv_le : (Real.sqrt (2 * π))⁻¹ ≤ 1 :=
    (inv_le_one_iff₀).mpr (Or.inr (by linarith))
  have hphi_le : gaussianPDFReal 0 1 z ≤ Real.exp (-(z ^ 2 / 2)) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    exact mul_le_of_le_one_left (Real.exp_pos _).le hinv_le
  exact hq_le.trans hphi_le

/-- For `Real.sqrt 2 < aG`, eventually as `E → 0⁺` the binary MAP error probability satisfies
`gaussianLowerErrorProb aG E ≤ 2 * E ^ γ` where `γ = (1 / 2) * (aG / 2 + 1 / aG) ^ 2 > 1`. -/
theorem eventually_gaussianLowerErrorProb_le {aG : ℝ} (haG : Real.sqrt 2 < aG) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ),
      gaussianLowerErrorProb aG E ≤ 2 * E ^ ((1 / 2 : ℝ) * (aG / 2 + 1 / aG) ^ 2) := by
  have haG_pos : 0 < aG := (Real.sqrt_pos.mpr two_pos).trans haG
  have haG_sq : 2 < aG ^ 2 := two_lt_sq_of_sqrt_two_lt haG
  set c₁ : ℝ := aG / 2 + 1 / aG
  set c₂ : ℝ := aG / 2 - 1 / aG
  set γ : ℝ := (1 / 2 : ℝ) * c₁ ^ 2
  have hc₁_pos : 0 < c₁ := by dsimp only [c₁]; positivity
  have hc₂_eq : c₂ = (aG ^ 2 - 2) / (2 * aG) := by
    dsimp only [c₂]
    field_simp [haG_pos.ne']
  have hc₂_pos : 0 < c₂ := by
    rw [hc₂_eq]
    exact div_pos (sub_pos.mpr haG_sq) (by positivity)
  have hγ_eq : 1 + (1 / 2 : ℝ) * c₂ ^ 2 = γ := one_add_half_sub_sq_eq haG_pos.ne'
  have hc₂_div_le : c₂ / aG ≤ 1 := by
    have h1 : c₂ / aG = 1 / 2 - 1 / aG ^ 2 := by
      dsimp only [c₂]
      field_simp [haG_pos.ne']
    have h2 : 0 < 1 / aG ^ 2 := by positivity
    linarith
  set M : ℝ := max (2 / aG) (max (1 / c₁) (2 / c₂))
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    tendsto_sqrt_log_inv_nhdsGT_zero_lower.eventually_ge_atTop M] with E hE0 hE1 hsM
  have hE0' : 0 < E := hE0
  have hE1' : E < 1 := hE1
  set s : ℝ := Real.sqrt (Real.log (1 / E))
  set x₀ : ℝ := gaussianLowerAmp aG E
  have hx₀_eq : x₀ = aG * s := rfl
  have hlog_pos : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0').mpr hE1')
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlog_pos
  have hs_sq : s ^ 2 = Real.log (1 / E) := Real.sq_sqrt hlog_pos.le
  have hs_ge1 : 2 / aG ≤ s := (le_max_left _ _).trans hsM
  have hs_ge2 : 1 / c₁ ≤ s := ((le_max_left _ _).trans (le_max_right _ _)).trans hsM
  have hs_ge3 : 2 / c₂ ≤ s := ((le_max_right _ _).trans (le_max_right _ _)).trans hsM
  have hx₀_ge2 : 2 ≤ x₀ := by
    rw [hx₀_eq, ← div_le_iff₀' haG_pos]
    exact hs_ge1
  have hx₀_pos : 0 < x₀ := by linarith
  have hx₀mE_ge1 : 1 ≤ x₀ - E := by linarith
  have hx₀mE_pos : 0 < x₀ - E := by linarith
  have hx₀mE_le : x₀ - E ≤ x₀ := by linarith
  have hratio_eq : x₀ / E - 1 = (x₀ - E) * (1 / E) := by
    field_simp [hE0'.ne']
  have hlog_ratio : Real.log (x₀ / E - 1) = Real.log (x₀ - E) + s ^ 2 := by
    rw [hratio_eq, Real.log_mul hx₀mE_pos.ne' (one_div_pos.mpr hE0').ne', hs_sq, add_comm]
  have hlog_x₀mE_nn : 0 ≤ Real.log (x₀ - E) := Real.log_nonneg hx₀mE_ge1
  have hp_pos : 0 < E / x₀ := div_pos hE0' hx₀_pos
  have hp_lt1 : E / x₀ < 1 := (div_lt_one hx₀_pos).mpr (by linarith)
  have h1mp_pos : 0 < 1 - E / x₀ := sub_pos.mpr hp_lt1
  have h1mp_le1 : 1 - E / x₀ ≤ 1 := by linarith
  set δ : ℝ := Real.log (x₀ - E) / x₀
  have hδ_nn : 0 ≤ δ := div_nonneg hlog_x₀mE_nn hx₀_pos.le
  have hδ_le1 : δ ≤ 1 := by
    rw [div_le_one hx₀_pos]
    have hlog_le : Real.log (x₀ - E) ≤ Real.log x₀ := Real.log_le_log hx₀mE_pos hx₀mE_le
    have hlog_x₀ : Real.log x₀ ≤ x₀ - 1 := Real.log_le_sub_one_of_pos hx₀_pos
    linarith
  have harg1_eq : x₀ / 2 + Real.log (x₀ / E - 1) / x₀ = c₁ * s + δ := by
    rw [hlog_ratio, hx₀_eq]
    dsimp only [c₁, δ]
    rw [hx₀_eq]
    field_simp [haG_pos.ne', hs_pos.ne']
    ring
  have harg2_eq : x₀ / 2 - Real.log (x₀ / E - 1) / x₀ = c₂ * s - δ := by
    rw [hlog_ratio, hx₀_eq]
    dsimp only [c₂, δ]
    rw [hx₀_eq]
    field_simp [haG_pos.ne', hs_pos.ne']
    ring
  have hz₁_ge1 : 1 ≤ c₁ * s := (div_le_iff₀' hc₁_pos).mp hs_ge2
  have hz₁_le : c₁ * s ≤ x₀ / 2 + Real.log (x₀ / E - 1) / x₀ := by
    rw [harg1_eq]
    linarith
  have hq1_le : gaussianQ (x₀ / 2 + Real.log (x₀ / E - 1) / x₀) ≤ E ^ γ := by
    have hq_anti : gaussianQ (x₀ / 2 + Real.log (x₀ / E - 1) / x₀) ≤ gaussianQ (c₁ * s) :=
      antitone_gaussianQ hz₁_le
    have hq_exp : gaussianQ (c₁ * s) ≤ Real.exp (-((c₁ * s) ^ 2 / 2)) :=
      gaussianQ_le_exp_neg_sq_div_two hz₁_ge1
    have hexp_eq : Real.exp (-((c₁ * s) ^ 2 / 2)) = E ^ γ := by
      have harg : -((c₁ * s) ^ 2 / 2) = Real.log E * γ := by
        dsimp only [γ]
        rw [mul_pow, hs_sq]
        simp only [one_div, Real.log_inv]
        ring
      rw [harg, ← Real.rpow_def_of_pos hE0' γ]
    exact (hq_anti.trans hq_exp).trans_eq hexp_eq
  have hterm1_le :
      (1 - E / x₀) * gaussianQ (x₀ / 2 + Real.log (x₀ / E - 1) / x₀) ≤ E ^ γ := by
    calc (1 - E / x₀) * gaussianQ (x₀ / 2 + Real.log (x₀ / E - 1) / x₀)
        ≤ 1 * E ^ γ :=
          mul_le_mul h1mp_le1 hq1_le (gaussianQ_nonneg _) zero_le_one
      _ = E ^ γ := one_mul _
  have hz₂_ge1 : 1 ≤ c₂ * s - δ := by
    have hc₂s_ge2 : 2 ≤ c₂ * s := (div_le_iff₀' hc₂_pos).mp hs_ge3
    linarith
  have hq2_le : gaussianQ (x₀ / 2 - Real.log (x₀ / E - 1) / x₀) ≤
      E ^ ((1 / 2 : ℝ) * c₂ ^ 2) * x₀ := by
    rw [harg2_eq]
    have hq_exp : gaussianQ (c₂ * s - δ) ≤ Real.exp (-((c₂ * s - δ) ^ 2 / 2)) :=
      gaussianQ_le_exp_neg_sq_div_two hz₂_ge1
    have hquad_le : -((c₂ * s - δ) ^ 2 / 2) ≤ -((1 / 2 : ℝ) * c₂ ^ 2) * s ^ 2 + c₂ * s * δ := by
      have hsq_nn : 0 ≤ δ ^ 2 := sq_nonneg δ
      linarith [show -((c₂ * s - δ) ^ 2 / 2) =
        -((1 / 2 : ℝ) * c₂ ^ 2) * s ^ 2 + c₂ * s * δ - δ ^ 2 / 2 by ring]
    have hexp_le : Real.exp (-((c₂ * s - δ) ^ 2 / 2)) ≤
        Real.exp (-((1 / 2 : ℝ) * c₂ ^ 2) * s ^ 2) * Real.exp (c₂ * s * δ) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr hquad_le
    have hexp1 : Real.exp (-((1 / 2 : ℝ) * c₂ ^ 2) * s ^ 2) = E ^ ((1 / 2 : ℝ) * c₂ ^ 2) := by
      have harg : -((1 / 2 : ℝ) * c₂ ^ 2) * s ^ 2 = Real.log E * ((1 / 2 : ℝ) * c₂ ^ 2) := by
        rw [hs_sq]
        simp only [one_div, Real.log_inv]
        ring
      rw [harg, ← Real.rpow_def_of_pos hE0' ((1 / 2 : ℝ) * c₂ ^ 2)]
    have hexp2 : Real.exp (c₂ * s * δ) ≤ x₀ := by
      have harg : c₂ * s * δ = Real.log (x₀ - E) * (c₂ / aG) := by
        dsimp only [δ]
        rw [hx₀_eq]
        field_simp [haG_pos.ne', hs_pos.ne']
      rw [harg, ← Real.rpow_def_of_pos hx₀mE_pos (c₂ / aG)]
      have hrpow_le : (x₀ - E) ^ (c₂ / aG) ≤ (x₀ - E) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hx₀mE_ge1 hc₂_div_le
      rw [Real.rpow_one] at hrpow_le
      exact hrpow_le.trans hx₀mE_le
    have hexp1_nn : 0 ≤ Real.exp (-((1 / 2 : ℝ) * c₂ ^ 2) * s ^ 2) := (Real.exp_pos _).le
    calc gaussianQ (c₂ * s - δ)
        ≤ Real.exp (-((c₂ * s - δ) ^ 2 / 2)) := hq_exp
      _ ≤ Real.exp (-((1 / 2 : ℝ) * c₂ ^ 2) * s ^ 2) * Real.exp (c₂ * s * δ) := hexp_le
      _ ≤ E ^ ((1 / 2 : ℝ) * c₂ ^ 2) * x₀ := by
          rw [hexp1]
          exact mul_le_mul_of_nonneg_left hexp2 (Real.rpow_pos_of_pos hE0' _).le
  have hterm2_le :
      (E / x₀) * gaussianQ (x₀ / 2 - Real.log (x₀ / E - 1) / x₀) ≤ E ^ γ := by
    calc (E / x₀) * gaussianQ (x₀ / 2 - Real.log (x₀ / E - 1) / x₀)
        ≤ (E / x₀) * (E ^ ((1 / 2 : ℝ) * c₂ ^ 2) * x₀) :=
          mul_le_mul_of_nonneg_left hq2_le hp_pos.le
      _ = E ^ (1 : ℝ) * E ^ ((1 / 2 : ℝ) * c₂ ^ 2) := by
          rw [Real.rpow_one]
          field_simp [hx₀_pos.ne']
      _ = E ^ ((1 : ℝ) + (1 / 2 : ℝ) * c₂ ^ 2) := (Real.rpow_add hE0' 1 _).symm
      _ = E ^ γ := by rw [hγ_eq]
  rw [gaussianLowerErrorProb_eq]
  change (1 - E / x₀) * gaussianQ (x₀ / 2 + Real.log (x₀ / E - 1) / x₀) +
      (E / x₀) * gaussianQ (x₀ / 2 - Real.log (x₀ / E - 1) / x₀) ≤ 2 * E ^ γ
  linarith

private lemma binEntropy_le_mul_log_inv_add {u : ℝ} (hu : u ≤ 1) :
    Real.binEntropy u ≤ u * Real.log (1 / u) + u := by
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  have h1 : Real.negMulLog u = u * Real.log (1 / u) := by
    rw [Real.negMulLog_def]
    simp only [one_div, Real.log_inv]
    ring
  have h2 : Real.negMulLog (1 - u) ≤ u := by
    have h := Real.negMulLog_le_one_sub_self (sub_nonneg.mpr hu)
    linarith
  linarith

private lemma tendsto_rpow_nhdsGT_zero_lower {p : ℝ} (hp : 0 < p) :
    Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 0) := by
  have h : ContinuousWithinAt (fun x : ℝ ↦ x ^ p) (Set.Ioi 0) 0 :=
    (Real.continuousAt_rpow_const 0 p (Or.inr hp.le)).continuousWithinAt
  change Tendsto (fun x : ℝ ↦ x ^ p) (𝓝[>] 0) (𝓝 ((0 : ℝ) ^ p)) at h
  rwa [Real.zero_rpow hp.ne'] at h

/-- For `Real.sqrt 2 < aG`, the normalized binary entropy of the MAP error probability vanishes as
`E → 0⁺`. -/
theorem tendsto_binEntropy_gaussianLowerErrorProb_div {aG : ℝ} (haG : Real.sqrt 2 < aG) :
    Tendsto
      (fun E : ℝ ↦
        Real.binEntropy (gaussianLowerErrorProb aG E) / (E * Real.sqrt (Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 0) := by
  have haG_pos : 0 < aG := (Real.sqrt_pos.mpr two_pos).trans haG
  set γ : ℝ := (1 / 2 : ℝ) * (aG / 2 + 1 / aG) ^ 2
  have hγ_gt1 : 1 < γ := one_lt_gaussianLowerExp haG
  have hγ_pos : 0 < γ := zero_lt_one.trans hγ_gt1
  set δ : ℝ := γ - 1
  have hδ_pos : 0 < δ := sub_pos.mpr hγ_gt1
  have hinv : Tendsto (fun E : ℝ ↦ 1 / E) (𝓝[>] 0) atTop := by
    simpa only [one_div] using tendsto_inv_nhdsGT_zero
  have hlog_top : Tendsto (fun E : ℝ ↦ Real.log (1 / E)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hinv
  have hmaj : Tendsto
      (fun E : ℝ ↦ (2 * γ + 2) * (Real.log (1 / E) * Real.exp (-δ * Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 0) := by
    have h0 : Tendsto (fun y : ℝ ↦ y * Real.exp (-δ * y)) atTop (𝓝 0) := by
      simpa using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 δ hδ_pos
    simpa using (h0.comp hlog_top).const_mul (2 * γ + 2)
  have h2Eγ_tend : Tendsto (fun E : ℝ ↦ 2 * E ^ γ) (𝓝[>] 0) (𝓝 0) := by
    simpa using (tendsto_rpow_nhdsGT_zero_lower hγ_pos).const_mul 2
  refine squeeze_zero' ?_ ?_ hmaj
  · filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      eventually_gaussianLowerPrior_mem_Ioo haG_pos,
      eventually_gaussianLowerAmp_pos haG_pos,
      eventually_gaussianLowerErrorProb_le haG,
      h2Eγ_tend.eventually_le_const (by norm_num : (0 : ℝ) < 2⁻¹)]
      with E hE0 hE1 hp hx₀ hPe h2E
    have hE0' : 0 < E := hE0
    have hE1' : E < 1 := hE1
    have hlog_pos : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0').mpr hE1')
    have hPe_pos : 0 < gaussianLowerErrorProb aG E := by
      rw [gaussianLowerErrorProb_eq_gaussianQ]
      exact add_pos (mul_pos (sub_pos.mpr hp.2) (gaussianQ_pos _))
        (mul_pos hp.1 (gaussianQ_pos _))
    have hPe_le1 : gaussianLowerErrorProb aG E ≤ 1 := hPe.trans (h2E.trans (by norm_num))
    exact div_nonneg (Real.binEntropy_nonneg hPe_pos.le hPe_le1)
      (mul_nonneg hE0'.le (Real.sqrt_nonneg _))
  · filter_upwards [eventually_mem_nhdsWithin,
      hlog_top.eventually_gt_atTop 1,
      eventually_gaussianLowerPrior_mem_Ioo haG_pos,
      eventually_gaussianLowerAmp_pos haG_pos,
      eventually_gaussianLowerErrorProb_le haG,
      h2Eγ_tend.eventually_le_const (by norm_num : (0 : ℝ) < 2⁻¹)]
      with E hE0 hlog_gt1 hp hx₀ hPe h2E
    have hE0' : 0 < E := hE0
    have hlog_pos : 0 < Real.log (1 / E) := zero_lt_one.trans hlog_gt1
    set s : ℝ := Real.sqrt (Real.log (1 / E))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hlog_pos
    have hs_gt1 : 1 < s := (Real.lt_sqrt zero_le_one).mpr (by simpa using hlog_gt1)
    have hPe_pos : 0 < gaussianLowerErrorProb aG E := by
      rw [gaussianLowerErrorProb_eq_gaussianQ]
      exact add_pos (mul_pos (sub_pos.mpr hp.2) (gaussianQ_pos _))
        (mul_pos hp.1 (gaussianQ_pos _))
    have hPe_le_half : gaussianLowerErrorProb aG E ≤ 2⁻¹ := hPe.trans h2E
    have hent_mono : Real.binEntropy (gaussianLowerErrorProb aG E) ≤ Real.binEntropy (2 * E ^ γ) :=
      Real.binEntropy_strictMonoOn.monotoneOn ⟨hPe_pos.le, hPe_le_half⟩ ⟨by positivity, h2E⟩ hPe
    have hent_ub : Real.binEntropy (2 * E ^ γ) ≤
        (2 * E ^ γ) * Real.log (1 / (2 * E ^ γ)) + 2 * E ^ γ :=
      binEntropy_le_mul_log_inv_add (h2E.trans (by norm_num))
    have hlog_inv_le : Real.log (1 / (2 * E ^ γ)) ≤ γ * Real.log (1 / E) := by
      have h2E_pos : 0 < 2 * E ^ γ := by positivity
      rw [one_div, Real.log_inv, Real.log_mul two_ne_zero (Real.rpow_pos_of_pos hE0' γ).ne',
        Real.log_rpow hE0' γ, one_div, Real.log_inv]
      have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
      linarith
    have hmul_ub : (2 * E ^ γ) * Real.log (1 / (2 * E ^ γ)) + 2 * E ^ γ ≤
        2 * γ * E ^ γ * Real.log (1 / E) + 2 * E ^ γ := by
      have h1 := mul_le_mul_of_nonneg_left hlog_inv_le (by positivity : 0 ≤ 2 * E ^ γ)
      linarith
    have hent_full : Real.binEntropy (gaussianLowerErrorProb aG E) ≤
        2 * γ * E ^ γ * Real.log (1 / E) + 2 * E ^ γ :=
      hent_mono.trans (hent_ub.trans hmul_ub)
    have hE_rpow : E ^ γ / E = Real.exp (-δ * Real.log (1 / E)) := by
      rw [← Real.rpow_sub_one hE0'.ne' γ]
      change E ^ δ = Real.exp (-δ * Real.log (1 / E))
      rw [Real.rpow_def_of_pos hE0' δ, one_div, Real.log_inv]
      ring_nf
    have hs_le_log : s ≤ Real.log (1 / E) := by
      nlinarith [Real.sq_sqrt hlog_pos.le]
    have hinv_s_le_log : s⁻¹ ≤ Real.log (1 / E) := by
      have h1 : s⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hs_gt1.le
      linarith
    have hdiv1 : (2 * γ * E ^ γ * Real.log (1 / E)) / (E * s) ≤
        2 * γ * (Real.log (1 / E) * Real.exp (-δ * Real.log (1 / E))) := by
      have heq : (2 * γ * E ^ γ * Real.log (1 / E)) / (E * s) =
          2 * γ * (s * (E ^ γ / E)) := by
        have hlog_eq : Real.log (1 / E) = s * s := (Real.mul_self_sqrt hlog_pos.le).symm
        rw [hlog_eq]
        field_simp [hE0'.ne', hs_pos.ne']
      rw [heq, hE_rpow]
      have hexp_nn : 0 ≤ Real.exp (-δ * Real.log (1 / E)) := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le_log hexp_nn) (by positivity)
    have hdiv2 : (2 * E ^ γ) / (E * s) ≤
        2 * (Real.log (1 / E) * Real.exp (-δ * Real.log (1 / E))) := by
      have heq : (2 * E ^ γ) / (E * s) = 2 * (s⁻¹ * (E ^ γ / E)) := by
        field_simp [hE0'.ne', hs_pos.ne']
      rw [heq, hE_rpow]
      have hexp_nn : 0 ≤ Real.exp (-δ * Real.log (1 / E)) := (Real.exp_pos _).le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hinv_s_le_log hexp_nn)
        zero_le_two
    calc Real.binEntropy (gaussianLowerErrorProb aG E) / (E * s)
        ≤ (2 * γ * E ^ γ * Real.log (1 / E) + 2 * E ^ γ) / (E * s) :=
          div_le_div_of_nonneg_right hent_full (mul_pos hE0' hs_pos).le
      _ = (2 * γ * E ^ γ * Real.log (1 / E)) / (E * s) + (2 * E ^ γ) / (E * s) :=
          add_div _ _ _
      _ ≤ 2 * γ * (Real.log (1 / E) * Real.exp (-δ * Real.log (1 / E))) +
            2 * (Real.log (1 / E) * Real.exp (-δ * Real.log (1 / E))) :=
          add_le_add hdiv1 hdiv2
      _ = (2 * γ + 2) * (Real.log (1 / E) * Real.exp (-δ * Real.log (1 / E))) := by ring

private lemma prior_mul_log_inv_eq {aG E : ℝ} (haG : aG ≠ 0) (hE0 : 0 < E) (hE1 : E < 1) :
    (E / gaussianLowerAmp aG E) * Real.log (1 / E) =
      (1 / aG) * (E * Real.sqrt (Real.log (1 / E))) := by
  have hlog_pos : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0).mpr hE1)
  set s : ℝ := Real.sqrt (Real.log (1 / E))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hlog_pos
  have hlog_eq : Real.log (1 / E) = s * s := (Real.mul_self_sqrt hlog_pos.le).symm
  rw [gaussianLowerAmp_def]
  change (E / (aG * s)) * Real.log (1 / E) = (1 / aG) * (E * s)
  rw [hlog_eq]
  field_simp [haG, hs_pos.ne']

private lemma eventually_div_le_binEntropy_gaussianLowerPrior_div {aG : ℝ} (haG : 0 < aG) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ),
      1 / aG ≤
        Real.binEntropy (E / gaussianLowerAmp aG E) / (E * Real.sqrt (Real.log (1 / E))) := by
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    (tendsto_gaussianLowerAmp_atTop haG).eventually_ge_atTop 1] with E hE0 hE1 hx₀
  have hE0' : 0 < E := hE0
  have hE1' : E < 1 := hE1
  set s : ℝ := Real.sqrt (Real.log (1 / E))
  set x₀ : ℝ := gaussianLowerAmp aG E
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div hE0').mpr hE1'))
  have hp_pos : 0 < E / x₀ := div_pos hE0' hx₀_pos
  have hp_lt1 : E / x₀ < 1 := (div_lt_one hx₀_pos).mpr (hE1'.trans_le hx₀)
  have hsecond_nn : 0 ≤ Real.negMulLog (1 - E / x₀) :=
    Real.negMulLog_nonneg (sub_nonneg.mpr hp_lt1.le) (by linarith)
  have hent_ge : (E / x₀) * Real.log (E / x₀)⁻¹ ≤ Real.binEntropy (E / x₀) := by
    rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    have h1 : Real.negMulLog (E / x₀) = (E / x₀) * Real.log (E / x₀)⁻¹ := by
      rw [Real.negMulLog_def]
      simp only [Real.log_inv]
      ring
    linarith
  have hlog_inv_ge : Real.log (1 / E) ≤ Real.log (E / x₀)⁻¹ := by
    rw [inv_div, div_eq_mul_inv x₀ E, Real.log_mul hx₀_pos.ne' (inv_pos.mpr hE0').ne', one_div]
    linarith [Real.log_nonneg hx₀]
  have hlow : (1 / aG) * (E * s) ≤ Real.binEntropy (E / x₀) := by
    have h1 : (E / x₀) * Real.log (1 / E) ≤ (E / x₀) * Real.log (E / x₀)⁻¹ :=
      mul_le_mul_of_nonneg_left hlog_inv_ge hp_pos.le
    have h2 : (E / x₀) * Real.log (1 / E) = (1 / aG) * (E * s) :=
      prior_mul_log_inv_eq haG.ne' hE0' hE1'
    linarith
  exact (le_div_iff₀ (mul_pos hE0' hs_pos)).mpr hlow

private lemma eventually_binEntropy_gaussianLowerPrior_div_le {aG : ℝ} (haG : 0 < aG) :
    ∀ᶠ E in 𝓝[>] (0 : ℝ),
      Real.binEntropy (E / gaussianLowerAmp aG E) / (E * Real.sqrt (Real.log (1 / E))) ≤
        1 / aG + 2 := by
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
    (tendsto_gaussianLowerAmp_atTop haG).eventually_ge_atTop (max 1 aG)] with E hE0 hE1 hx₀
  have hE0' : 0 < E := hE0
  have hE1' : E < 1 := hE1
  set s : ℝ := Real.sqrt (Real.log (1 / E))
  set x₀ : ℝ := gaussianLowerAmp aG E
  have hx₀_ge1 : 1 ≤ x₀ := (le_max_left 1 aG).trans hx₀
  have hx₀_geaG : aG ≤ x₀ := (le_max_right 1 aG).trans hx₀
  have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.log_pos ((one_lt_div hE0').mpr hE1'))
  have hs_ge1 : 1 ≤ s := by
    change aG ≤ aG * s at hx₀_geaG
    rw [← div_le_iff₀' haG, div_self haG.ne'] at hx₀_geaG
    exact hx₀_geaG
  have hp_pos : 0 < E / x₀ := div_pos hE0' hx₀_pos
  have hp_lt1 : E / x₀ < 1 := (div_lt_one hx₀_pos).mpr (hE1'.trans_le hx₀_ge1)
  have hent_ub : Real.binEntropy (E / x₀) ≤
      (E / x₀) * Real.log (1 / (E / x₀)) + E / x₀ :=
    binEntropy_le_mul_log_inv_add hp_lt1.le
  have hlog_inv_le : Real.log (1 / (E / x₀)) ≤ Real.log (1 / E) + x₀ := by
    rw [one_div_div, div_eq_mul_inv x₀ E, Real.log_mul hx₀_pos.ne' (inv_pos.mpr hE0').ne', one_div]
    linarith [Real.log_le_sub_one_of_pos hx₀_pos]
  have hp_mul_le : (E / x₀) * Real.log (1 / (E / x₀)) ≤ (E / x₀) * Real.log (1 / E) + E := by
    have h1 := mul_le_mul_of_nonneg_left hlog_inv_le hp_pos.le
    have h2 : (E / x₀) * (Real.log (1 / E) + x₀) = (E / x₀) * Real.log (1 / E) + E := by
      field_simp [hx₀_pos.ne']
    linarith
  have hp_le_E : E / x₀ ≤ E := div_le_self hE0'.le hx₀_ge1
  have hnum_le : Real.binEntropy (E / x₀) ≤ (1 / aG) * (E * s) + 2 * E := by
    have h2 : (E / x₀) * Real.log (1 / E) = (1 / aG) * (E * s) :=
      prior_mul_log_inv_eq haG.ne' hE0' hE1'
    linarith
  have hrhs_le : (1 / aG) * (E * s) + 2 * E ≤ (1 / aG + 2) * (E * s) := by
    have hE_le : E ≤ E * s := le_mul_of_one_le_right hE0'.le hs_ge1
    linarith
  exact (div_le_iff₀ (mul_pos hE0' hs_pos)).mpr (hnum_le.trans hrhs_le)

/-- For `aG > 0`, the `liminf` as `E → 0⁺` of the normalized binary entropy of the prior
`E / gaussianLowerAmp aG E` is at least `1 / aG`. -/
theorem le_liminf_binEntropy_gaussianLowerPrior_div {aG : ℝ} (haG : 0 < aG) :
    1 / aG ≤
      Filter.liminf
        (fun E : ℝ ↦
          Real.binEntropy (E / gaussianLowerAmp aG E) / (E * Real.sqrt (Real.log (1 / E))))
        (𝓝[>] 0) := by
  refine Filter.le_liminf_of_le ?_ (eventually_div_le_binEntropy_gaussianLowerPrior_div haG)
  exact Filter.IsCoboundedUnder.of_frequently_le
    (eventually_binEntropy_gaussianLowerPrior_div_le haG).frequently

end ErrorAndEntropyAsymptotics

/-! ### Low-SNR capacity `liminf` bound and Theorem 1 -/

section CapacityLowerBoundAndTheorem1

private lemma eventually_gaussianChannelCapacity_div_nonneg :
    ∀ᶠ E in 𝓝[>] (0 : ℝ),
      0 ≤ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))) := by
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with E hE0 hE1
  have hE0' : 0 < E := hE0
  have hE1' : E < 1 := hE1
  have hlog : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0').mpr hE1')
  exact div_nonneg (gaussianChannelCapacity_nonneg E) (mul_nonneg hE0'.le (Real.sqrt_nonneg _))

private lemma isBoundedUnder_ge_gaussianChannelCapacity_div :
    (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≥ ·)
      (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E)))) :=
  Filter.isBoundedUnder_of_eventually_ge (a := 0) eventually_gaussianChannelCapacity_div_nonneg

private lemma isBoundedUnder_le_gaussianChannelCapacity_div :
    (𝓝[>] (0 : ℝ)).IsBoundedUnder (· ≤ ·)
      (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E)))) := by
  refine Filter.isBoundedUnder_of_eventually_le (a := 9) ?_
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds (Real.exp_pos (-1)))] with E hE0 hE1
  have hE0' : 0 < E := hE0
  have hE_le_exp : E ≤ Real.exp (-1) := hE1.le
  have hexp_neg1_lt1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hE1' : E < 1 := hE1.trans hexp_neg1_lt1
  have hlog_ge1 : 1 ≤ Real.log (1 / E) := by
    have hinv : Real.exp 1 ≤ 1 / E := by
      rw [le_div_iff₀ hE0']
      have h1 : E * Real.exp 1 ≤ Real.exp (-1) * Real.exp 1 :=
        mul_le_mul_of_nonneg_right hE_le_exp (Real.exp_pos 1).le
      have h2 : Real.exp (-1) * Real.exp 1 = 1 := by
        rw [← Real.exp_add]
        simp
      linarith
    have h1 := Real.log_le_log (Real.exp_pos 1) hinv
    rwa [Real.log_exp] at h1
  set s : ℝ := Real.sqrt (Real.log (1 / E))
  have hs_ge1 : 1 ≤ s := (Real.le_sqrt zero_le_one (by linarith)).mpr (by simpa using hlog_ge1)
  have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs_ge1
  have hs_sq : s ^ 2 = Real.log (1 / E) := Real.sq_sqrt (by linarith)
  set t : ℝ := 2 * s
  have ht_pos : 0 < t := by positivity
  have hexp_t : Real.exp (-(t ^ 2 / 2)) = E ^ 2 := by
    have harg : -(t ^ 2 / 2) = Real.log E * (2 : ℝ) := by
      dsimp only [t]
      rw [mul_pow, hs_sq, one_div, Real.log_inv]
      ring
    rw [harg, ← Real.rpow_def_of_pos hE0' 2]
    norm_num
  have hE2_le_half : E ^ 2 ≤ 1 / 2 := by
    have hexp_le : Real.exp (-1) ≤ 2⁻¹ := by
      rw [Real.exp_neg]
      exact inv_anti₀ zero_lt_two (by linarith [Real.add_one_le_exp (1 : ℝ)])
    have hE_le_half : E ≤ 1 / 2 := hE_le_exp.trans (by simpa [one_div] using hexp_le)
    nlinarith
  have h1mE2_ge : 1 / 2 ≤ 1 - E ^ 2 := by linarith
  have hphi_le : gaussianPDFReal 0 1 t ≤ E ^ 2 := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one, hexp_t]
    have h2le : (2 : ℝ) ≤ Real.sqrt (2 * π) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have hinv_le : (Real.sqrt (2 * π))⁻¹ ≤ 1 := (inv_le_one_iff₀).mpr (Or.inr (by linarith))
    exact mul_le_of_le_one_left (sq_nonneg E) hinv_le
  have hcap := gaussianChannelCapacity_le_of_pos hE0'.le ht_pos
  have hterm1 : Real.exp (-(t ^ 2 / 2)) / (1 - Real.exp (-(t ^ 2 / 2))) ≤ 2 * (E * s) := by
    rw [hexp_t]
    have hdiv : E ^ 2 / (1 - E ^ 2) ≤ E ^ 2 / (1 / 2) :=
      div_le_div_of_nonneg_left (sq_nonneg E) (by norm_num) h1mE2_ge
    have hE2_le : E ^ 2 ≤ E * s := by nlinarith
    linarith
  have hterm2 : (t / 2 + 1) * gaussianPDFReal 0 1 t ≤ 2 * (E * s) := by
    have ht_eq : t / 2 + 1 = s + 1 := by dsimp only [t]; ring
    rw [ht_eq]
    have h1 : (s + 1) * gaussianPDFReal 0 1 t ≤ (s + 1) * E ^ 2 :=
      mul_le_mul_of_nonneg_left hphi_le (by positivity)
    have hE1_le : E ≤ 1 := hE1'.le
    have hs1 : s + 1 ≤ 2 * s := by linarith
    have h2 : (s + 1) * E ^ 2 ≤ (2 * s) * (E * 1) := by
      rw [sq]
      gcongr
    linarith
  have hterm3 : 2 * E / t ≤ E * s := by
    have heq : 2 * E / t = E / s := by dsimp only [t]; ring
    rw [heq, div_le_iff₀ hs_pos]
    nlinarith
  have hterm4 : (2 + 1 / (2 * Real.sqrt (2 * π))) * E ≤ 3 * (E * s) := by
    have h2le : (2 : ℝ) ≤ Real.sqrt (2 * π) :=
      Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
    have hcoef : 2 + 1 / (2 * Real.sqrt (2 * π)) ≤ 3 := by
      have h1 : 1 / (2 * Real.sqrt (2 * π)) ≤ 1 :=
        div_le_one_of_le₀ (by linarith) (by positivity)
      linarith
    have hE_le : E ≤ E * s := le_mul_of_one_le_right hE0'.le hs_ge1
    nlinarith
  have hterm5 : E * t / 2 = E * s := by
    dsimp only [t]
    ring
  have hsum : gaussianChannelCapacity E ≤ 9 * (E * s) := by linarith
  exact (div_le_iff₀ (mul_pos hE0' hs_pos)).mpr hsum

/-- For every `aG > √2`, the low-SNR `liminf` of
`gaussianChannelCapacity E / (E * √(log (1 / E)))` as `E → 0⁺` is at least `1 / aG`. -/
theorem le_liminf_gaussianChannelCapacity_div_of_gt {aG : ℝ} (haG : Real.sqrt 2 < aG) :
    1 / aG ≤
      Filter.liminf
        (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))))
        (𝓝[>] 0) := by
  have haG_pos : 0 < aG := (Real.sqrt_pos.mpr two_pos).trans haG
  let f : ℝ → ℝ := fun E ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E)))
  let g : ℝ → ℝ := fun E ↦
    1 / aG - Real.binEntropy (gaussianLowerErrorProb aG E) / (E * Real.sqrt (Real.log (1 / E)))
  have hg_tend : Tendsto g (𝓝[>] 0) (𝓝 (1 / aG)) := by
    have h := (tendsto_const_nhds (x := 1 / aG)).sub
      (tendsto_binEntropy_gaussianLowerErrorProb_div haG)
    simpa [g] using h
  have hle_ev : ∀ᶠ E in 𝓝[>] (0 : ℝ), g E ≤ f E := by
    filter_upwards [eventually_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one),
      eventually_gaussianLowerPrior_mem_Ioo haG_pos,
      eventually_gaussianLowerAmp_pos haG_pos,
      eventually_isAdmissibleInput_binaryInputMeasure haG_pos,
      eventually_div_le_binEntropy_gaussianLowerPrior_div haG_pos]
      with E hE0 hE1 hp hx₀ hadm hprior
    have hE0' : 0 < E := hE0
    have hE1' : E < 1 := hE1
    have hlog_pos : 0 < Real.log (1 / E) := Real.log_pos ((one_lt_div hE0').mpr hE1')
    have hden_pos : 0 < E * Real.sqrt (Real.log (1 / E)) :=
      mul_pos hE0' (Real.sqrt_pos.mpr hlog_pos)
    have hfano := binary_fano_lower_bound gaussianOpticalKernel hp.1 hp.2 hx₀
      (measurableSet_Ioi (a := gaussianLowerThreshold aG E))
    have hcap := le_gaussianChannelCapacity (bddAbove_gaussianChannelCapacity E) hadm
    have hmi_le : Real.binEntropy (E / gaussianLowerAmp aG E) -
        Real.binEntropy (gaussianLowerErrorProb aG E) ≤ gaussianChannelCapacity E :=
      hfano.2.trans hcap
    have hdiv_le :
        Real.binEntropy (E / gaussianLowerAmp aG E) / (E * Real.sqrt (Real.log (1 / E))) -
          Real.binEntropy (gaussianLowerErrorProb aG E) / (E * Real.sqrt (Real.log (1 / E))) ≤
          f E := by
      rw [← sub_div]
      exact div_le_div_of_nonneg_right hmi_le hden_pos.le
    dsimp only [g]
    linarith
  have hliminf := Filter.liminf_le_liminf hle_ev
    hg_tend.isBoundedUnder_ge
    isBoundedUnder_le_gaussianChannelCapacity_div.isCobounded_flip
  rwa [hg_tend.liminf_eq] at hliminf

/-- **Low-SNR asymptotic capacity lower bound for the Gaussian optical intensity channel**:
`1 / √2 ≤ liminf_{E → 0⁺} gaussianChannelCapacity E / (E * √(log (1 / E)))`. -/
theorem le_liminf_gaussianChannelCapacity_div :
    1 / Real.sqrt 2 ≤
      Filter.liminf
        (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))))
        (𝓝[>] 0) := by
  let L : ℝ :=
    Filter.liminf
      (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))))
      (𝓝[>] 0)
  have hL_nonneg : 0 ≤ L :=
    Filter.le_liminf_of_le
      isBoundedUnder_le_gaussianChannelCapacity_div.isCobounded_flip
      eventually_gaussianChannelCapacity_div_nonneg
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  set b : ℝ := 1 / Real.sqrt 2 - ε
  rcases le_or_gt b 0 with hb0 | hb0
  · have hb_le : b ≤ L := hb0.trans hL_nonneg
    dsimp only [b] at hb_le
    linarith
  · have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hb_lt : b < 1 / Real.sqrt 2 := by dsimp only [b]; linarith
    have haG : Real.sqrt 2 < 1 / b := by
      rw [lt_div_iff₀ hb0]
      have h1 : b * Real.sqrt 2 < (1 / Real.sqrt 2) * Real.sqrt 2 :=
        mul_lt_mul_of_pos_right hb_lt hsqrt2_pos
      rw [one_div_mul_cancel hsqrt2_pos.ne', mul_comm] at h1
      exact h1
    have hle := le_liminf_gaussianChannelCapacity_div_of_gt haG
    rw [one_div_one_div] at hle
    change b ≤ L at hle
    dsimp only [b] at hle
    linarith

/-- **Theorem 1 (Low-SNR asymptotic capacity of the Gaussian optical intensity channel)**:
`gaussianChannelCapacity E / (E * √(log (1 / E))) → 1 / √2` as `E → 0⁺`. -/
theorem gaussianChannelCapacity_tendsto :
    Filter.Tendsto
      (fun E : ℝ ↦ gaussianChannelCapacity E / (E * Real.sqrt (Real.log (1 / E))))
      (𝓝[>] 0) (𝓝 (1 / Real.sqrt 2)) :=
  tendsto_of_le_liminf_of_limsup_le
    le_liminf_gaussianChannelCapacity_div
    limsup_gaussianChannelCapacity_div_le
    isBoundedUnder_le_gaussianChannelCapacity_div
    isBoundedUnder_ge_gaussianChannelCapacity_div

end CapacityLowerBoundAndTheorem1

end Papers.arxiv_2310_15756

end
