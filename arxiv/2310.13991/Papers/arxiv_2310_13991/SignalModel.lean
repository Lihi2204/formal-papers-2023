module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethungshan Shitiri, Ho-Shin Cho, "An
   $M$-ary Concentration Shift Keying with Common Detection Thresholds For Multitransmitter
   Molecular Communication", arXiv:2310.13991 (v2), https://arxiv.org/abs/2310.13991v2, DOI:
   https://doi.org/10.1109/JIOT.2024.3359999. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.Probability.Distributions.BinomialMoments
public import TauCeti.Probability.Distributions.Binomial.Basic
public import TauCeti.Probability.Distributions.Uniform.Finite
public import Papers.arxiv_2310_13991.DiffusionChannel
import Mathlib.Probability.Moments.Variance

/-!
# Received Signal Strength, Inter-Symbol Interference, and Gaussian Noise Model

This module formalizes the received signal model, inter-symbol interference (ISI), Binomial
molecule-counting moments, and Binomial-to-Gaussian noise approximation of Shitiri and Cho
(`arXiv:2310.13991v2`, Sections III-B, III-C, and III-D) under standard Lean axioms.

Given equiprobable $M$-ary release concentrations $Q_0, \ldots, Q_{M-1}$ modeled by the uniform
discrete law `ProbabilityTheory.uniformOn (Finset.range M : Set ℕ)` and an independent
transmitter-receiver distance $Y$ following `TauCeti.Probability.uniformMeasure` on
$(y_{\min}, y_{\max}]$ with density `TauCeti.Probability.uniformPDFReal`, product-measure Bochner
integration yields the expected intended signal strength
$\mathcal{E}_{\mathrm{sig}} = \bar{Q}\,\mathcal{H}[1]$, the expected inter-symbol interference
$\mathcal{E}_{\mathrm{isi}} = \bar{Q} \sum_{i=2}^{k+1} \mathcal{H}[i]$, and the total expected
received signal strength $\mathcal{E}_{\mathrm{tot}}$. Counting absorbed molecules via the
binomial distribution `ProbabilityTheory.binomial` (`Bin(n, p)` and `Bin(ℝ, n, p)`) recovers the
conditional means and variances, and `ProbabilityTheory.gaussianReal` models the resulting
Gaussian received signal law $\mathcal{N}(\mathcal{E}_{\mathrm{tot}|Q_j},
\sigma^2_{\mathrm{tot}|Q_j})$.

## Main declarations

* `Papers.arxiv_2310_13991.avgReleaseConc`, `Papers.arxiv_2310_13991.avgCIR`: Average release
  concentration $\bar{Q}$ and spatially averaged CIR $\mathcal{H}[i]$, together with uniform-law
  integral representations (`avgReleaseConc_eq_integral_uniformOn`,
  `avgCIR_eq_integral_uniformMeasure`), Bochner integrability
  (`integrable_channelImpulseResponse_uniformMeasure`), and unit-interval witnesses.
* `Papers.arxiv_2310_13991.receivedSignalGivenQ`,
  `Papers.arxiv_2310_13991.expectedReceivedSignal`,
  `Papers.arxiv_2310_13991.integrable_prod_receivedSignal`,
  `Papers.arxiv_2310_13991.integral_sum_receivedSignal_uniformPDFReal_eq`,
  `Papers.arxiv_2310_13991.integral_prod_receivedSignal_eq_expectedReceivedSignal`: Conditional
  and expected received signal strength without ISI via density integration and product-measure
  Bochner integration.
* `Papers.arxiv_2310_13991.expectedISI`,
  `Papers.arxiv_2310_13991.integrable_prod_isi`,
  `Papers.arxiv_2310_13991.sum_integral_prod_isi_eq_expectedISI`,
  `Papers.arxiv_2310_13991.expectedTotalReceivedSignal`: Expected inter-symbol interference and
  total expected received signal strength.
* `Papers.arxiv_2310_13991.eq_Nrx_ISI_display_integrand_neg_counterexample`: Formal Table I
  counterexample to the display error in Eq. (6) (`main.tex:241`).
* `Papers.arxiv_2310_13991.integral_id_binomial_cir`,
  `Papers.arxiv_2310_13991.variance_binomial_cir`,
  `Papers.arxiv_2310_13991.integral_id_binomial_avgCIR`,
  `Papers.arxiv_2310_13991.variance_binomial_avgCIR`: Exact binomial mean and variance grounds
  for molecular absorption.
* `Papers.arxiv_2310_13991.expectedTotalGivenSymbol`,
  `Papers.arxiv_2310_13991.signalVarianceGivenSymbol`,
  `Papers.arxiv_2310_13991.isiVariance`,
  `Papers.arxiv_2310_13991.totalVarianceGivenSymbol`,
  `Papers.arxiv_2310_13991.receivedSignalGaussianLaw`,
  `Papers.arxiv_2310_13991.integral_id_receivedSignalGaussianLaw`,
  `Papers.arxiv_2310_13991.variance_id_receivedSignalGaussianLaw`,
  `Papers.arxiv_2310_13991.conditionalSignalVariance`,
  `Papers.arxiv_2310_13991.conditionalTotalVariance`: Conditional means, variances, and exact
  moments of the Gaussian received signal law.

## Source correspondence

* Section III-B, Eq. (4): `receivedSignalGivenQ`.
* Section III-B, Eq. (5): `avgReleaseConc`, `avgCIR`,
  `integrable_channelImpulseResponse_uniformMeasure`, `expectedReceivedSignal`,
  `integrable_prod_receivedSignal`, `integral_sum_receivedSignal_eq_expectedReceivedSignal`,
  `integral_sum_receivedSignal_uniformPDFReal_eq`,
  `integral_prod_receivedSignal_eq_expectedReceivedSignal`.
* Section III-C, Eq. (6): `expectedISI`,
  `integrable_prod_isi`, `sum_integral_sum_isi_eq_expectedISI`,
  `sum_integral_prod_isi_eq_expectedISI`, `eq_Nrx_ISI_display_integrand_neg_counterexample`.
* Section III-C, Eq. (7): `expectedTotalReceivedSignal`,
  `expectedTotalReceivedSignal_eq_sum`.
* Section III-D, Eq. (8): `expectedTotalGivenSymbol`.
* Section III-D, Eqs. (9)–(11b):
  `integral_id_binomial_cir`, `variance_binomial_cir`, `integral_id_binomial_avgCIR`,
  `variance_binomial_avgCIR`, `signalVarianceGivenSymbol`, `isiVariance`,
  `totalVarianceGivenSymbol`, `receivedSignalGaussianLaw`,
  `integral_id_receivedSignalGaussianLaw`, `variance_id_receivedSignalGaussianLaw`,
  `conditionalSignalVariance`, `conditionalTotalVariance`.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real ProbabilityTheory TauCeti.Probability
open scoped Topology NNReal ProbabilityTheory unitInterval

namespace Papers.arxiv_2310_13991

/-! ### Average release concentration and spatially averaged CIR -/

/-- Average release concentration $\bar{Q} = \frac{1}{M} \sum_{j=0}^{M-1} Q_j$ over an $M$-ary
concentration constellation $Q_0, \ldots, Q_{M-1}$. -/
def avgReleaseConc (M : ℕ) (Q : ℕ → ℝ) : ℝ :=
  (∑ j ∈ Finset.range M, Q j) / (M : ℝ)

/-- Defining formula for `avgReleaseConc`. -/
theorem avgReleaseConc_def (M : ℕ) (Q : ℕ → ℝ) :
    avgReleaseConc M Q = (∑ j ∈ Finset.range M, Q j) / (M : ℝ) := by rfl

/-- When $M > 0$ and all $M$ release concentrations $Q_j$ ($j < M$) are strictly positive, the
average release concentration $\bar{Q}$ is strictly positive. -/
theorem avgReleaseConc_pos {M : ℕ} {Q : ℕ → ℝ} (hM : 0 < M) (hQ : ∀ j < M, 0 < Q j) :
    0 < avgReleaseConc M Q := by
  rw [avgReleaseConc_def]
  exact div_pos (Finset.sum_pos (fun j hj ↦ hQ j (Finset.mem_range.1 hj))
    (Finset.nonempty_range_iff.2 hM.ne')) (Nat.cast_pos.2 hM)

/-- Expectation representation of the average release concentration $\bar{Q}$ against the discrete
uniform law `ProbabilityTheory.uniformOn` on `{0, ..., M - 1}`. -/
theorem avgReleaseConc_eq_integral_uniformOn {M : ℕ} (Q : ℕ → ℝ) :
    avgReleaseConc M Q = ∫ j, Q j ∂ProbabilityTheory.uniformOn (Finset.range M : Set ℕ) := by
  rw [avgReleaseConc_def, Finset.integral_uniformOn_finset (Finset.range M) Q,
    Finset.card_range, smul_eq_mul, div_eq_inv_mul]

/-- Spatially averaged channel impulse response $\mathcal{H}[i]$ over the uniform distance
distribution $\mathcal{U}(y_{\min}, y_{\max})$:
$\mathcal{H}[i] = \frac{1}{y_{\max} - y_{\min}} \int_{y_{\min}}^{y_{\max}} h(y, i)\,dy$. -/
def avgCIR (r D tSym yMin yMax : ℝ) (i : ℕ) : ℝ :=
  (1 / (yMax - yMin)) * ∫ y in yMin..yMax, channelImpulseResponse r D tSym y i

/-- Defining formula for `avgCIR`. -/
theorem avgCIR_def (r D tSym yMin yMax : ℝ) (i : ℕ) :
    avgCIR r D tSym yMin yMax i =
      (1 / (yMax - yMin)) * ∫ y in yMin..yMax, channelImpulseResponse r D tSym y i := by rfl

/-- Explicit complementary error function integral representation of the average signal CIR
$\mathcal{H}[1]$ when $t_{\mathrm{sym}} > 0$. -/
theorem avgCIR_one_eq {r D tSym yMin yMax : ℝ} (ht : 0 < tSym) :
    avgCIR r D tSym yMin yMax 1 =
      (1 / (yMax - yMin)) *
        ∫ y in yMin..yMax,
          (r / (y + r)) * TauCeti.Real.erfc (y / Real.sqrt (4 * D * tSym)) := by
  simp_rw [avgCIR_def, channelImpulseResponse_one ht]

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $0 < y_{\min} < y_{\max}$, and $i \ge 1$, the
average channel impulse response $\mathcal{H}[i]$ is strictly positive. -/
theorem avgCIR_pos {r D tSym yMin yMax : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym)
    (hyMin : 0 < yMin) (hylim : yMin < yMax) (hi : 1 ≤ i) :
    0 < avgCIR r D tSym yMin yMax i := by
  rw [avgCIR_def]
  have hsub : 0 < 1 / (yMax - yMin) := one_div_pos.2 (sub_pos.2 hylim)
  have hint_pos : 0 < ∫ y in yMin..yMax, channelImpulseResponse r D tSym y i := by
    refine intervalIntegral.integral_pos hylim
      (continuousOn_channelImpulseResponse_dist hr hyMin i) ?_ ?_
    · exact fun y hy ↦ (channelImpulseResponse_pos hr hD ht (hyMin.trans_le hy.1.le) hi).le
    · exact ⟨yMin, Set.left_mem_Icc.2 hylim.le, channelImpulseResponse_pos hr hD ht hyMin hi⟩
  exact mul_pos hsub hint_pos

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $0 < y_{\min} < y_{\max}$, and $i \ge 1$, the
average channel impulse response $\mathcal{H}[i]$ is bounded above by the minimum-distance capture
probability $\frac{r}{y_{\min} + r}$. -/
theorem avgCIR_le_captureProb_yMin {r D tSym yMin yMax : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hi : 1 ≤ i) :
    avgCIR r D tSym yMin yMax i ≤ r / (yMin + r) := by
  rw [avgCIR_def]
  have hsub : 0 < yMax - yMin := sub_pos.2 hylim
  have hint :
      IntervalIntegrable (fun y ↦ channelImpulseResponse r D tSym y i) volume yMin yMax :=
    (continuousOn_channelImpulseResponse_dist hr hyMin i).intervalIntegrable_of_Icc hylim.le
  have hmono :
      (∫ y in yMin..yMax, channelImpulseResponse r D tSym y i) ≤
        ∫ _ in yMin..yMax, r / (yMin + r) := by
    refine intervalIntegral.integral_mono_on hylim.le hint intervalIntegrable_const fun y hy ↦ ?_
    have hy_pos : 0 < y := hyMin.trans_le hy.1
    exact (channelImpulseResponse_lt_captureProb hr hD ht hy_pos hi).le.trans
      (div_le_div_of_nonneg_left hr.le (by linarith) (by linarith [hy.1]))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
  calc
    (1 / (yMax - yMin)) * ∫ y in yMin..yMax, channelImpulseResponse r D tSym y i
      ≤ (1 / (yMax - yMin)) * ((yMax - yMin) * (r / (yMin + r))) :=
        mul_le_mul_of_nonneg_left hmono (one_div_nonneg.2 hsub.le)
    _ = r / (yMin + r) := by field_simp [hsub.ne']

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $0 < y_{\min} < y_{\max}$, and $i \ge 1$, the
average channel impulse response $\mathcal{H}[i]$ is strictly less than $1$. -/
theorem avgCIR_lt_one {r D tSym yMin yMax : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym)
    (hyMin : 0 < yMin) (hylim : yMin < yMax) (hi : 1 ≤ i) :
    avgCIR r D tSym yMin yMax i < 1 :=
  (avgCIR_le_captureProb_yMin hr hD ht hyMin hylim hi).trans_lt
    ((div_lt_one (by linarith)).2 (by linarith))

/-- Expectation representation of the spatially averaged channel impulse response $\mathcal{H}[i]$
against `TauCeti.Probability.uniformMeasure` on $(y_{\min}, y_{\max}]$ whenever
$y_{\min} \le y_{\max}$. -/
theorem avgCIR_eq_integral_uniformMeasure {r D tSym yMin yMax : ℝ} (hylim : yMin ≤ yMax) (i : ℕ) :
    avgCIR r D tSym yMin yMax i =
      ∫ y, channelImpulseResponse r D tSym y i ∂TauCeti.Probability.uniformMeasure yMin yMax := by
  rw [avgCIR_def, TauCeti.Probability.integral_uniformMeasure hylim, smul_eq_mul, one_div]

/-- For $r > 0$, $0 < y_{\min} \le y_{\max}$, and any symbol index $i$, the channel impulse
response $y \mapsto h(y, i)$ is Bochner integrable with respect to
`TauCeti.Probability.uniformMeasure` on $(y_{\min}, y_{\max}]$. -/
theorem integrable_channelImpulseResponse_uniformMeasure {r D tSym yMin yMax : ℝ} (hr : 0 < r)
    (hyMin : 0 < yMin) (hylim : yMin ≤ yMax) (i : ℕ) :
    Integrable (fun y ↦ channelImpulseResponse r D tSym y i)
      (TauCeti.Probability.uniformMeasure yMin yMax) :=
  TauCeti.Probability.integrable_uniformMeasure
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le hylim).1
      ((continuousOn_channelImpulseResponse_dist hr hyMin i).intervalIntegrable_of_Icc hylim))

/-- Whenever $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $0 < y_{\min} < y_{\max}$, and $i \ge 1$,
the spatially averaged CIR $\mathcal{H}[i]$ is realized by a probability parameter in
`unitInterval`. -/
theorem exists_unitInterval_eq_avgCIR {r D tSym yMin yMax : ℝ} {i : ℕ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hi : 1 ≤ i) :
    ∃ p : unitInterval, (p : ℝ) = avgCIR r D tSym yMin yMax i :=
  ⟨⟨avgCIR r D tSym yMin yMax i, (avgCIR_pos hr hD ht hyMin hylim hi).le,
    (avgCIR_lt_one hr hD ht hyMin hylim hi).le⟩, rfl⟩

/-- Whenever $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $y > 0$, and $i \ge 1$, the channel impulse
response $h(y, i)$ is realized by a probability parameter in `unitInterval`. -/
theorem exists_unitInterval_eq_channelImpulseResponse {r D tSym y : ℝ} {i : ℕ} (hr : 0 < r)
    (hD : 0 < D) (ht : 0 < tSym) (hy : 0 < y) (hi : 1 ≤ i) :
    ∃ p : unitInterval, (p : ℝ) = channelImpulseResponse r D tSym y i :=
  ⟨⟨channelImpulseResponse r D tSym y i, channelImpulseResponse_mem_Icc hr hD ht hy hi⟩, rfl⟩

/-! ### Received signal strength without and with inter-symbol interference -/

/-- Received signal strength $\mathcal{E}_{\mathrm{sig}|Q} = Q\,h(y, 1)$ when a transmitter at
distance $y$ releases molecule concentration $Q$. -/
def receivedSignalGivenQ (r D tSym y Q : ℝ) : ℝ :=
  Q * channelImpulseResponse r D tSym y 1

/-- Defining formula for `receivedSignalGivenQ`. -/
theorem receivedSignalGivenQ_def (r D tSym y Q : ℝ) :
    receivedSignalGivenQ r D tSym y Q = Q * channelImpulseResponse r D tSym y 1 := by rfl

/-- Expected received signal strength without inter-symbol interference,
$\mathcal{E}_{\mathrm{sig}} = \bar{Q}\,\mathcal{H}[1]$. -/
def expectedReceivedSignal (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) : ℝ :=
  avgReleaseConc M Q * avgCIR r D tSym yMin yMax 1

/-- Defining formula for `expectedReceivedSignal`. -/
theorem expectedReceivedSignal_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) :
    expectedReceivedSignal r D tSym yMin yMax M Q =
      avgReleaseConc M Q * avgCIR r D tSym yMin yMax 1 := by rfl

/-- Auxiliary finite-sum factorization for the integrand of the expected received signal and ISI
integrals. -/
private theorem sum_release_mul_cir_eq (r D tSym yMin yMax y : ℝ) (M : ℕ) (Q : ℕ → ℝ) (i : ℕ) :
    (∑ j ∈ Finset.range M,
        Q j * channelImpulseResponse r D tSym y i * (1 / (M : ℝ)) * (1 / (yMax - yMin))) =
      (avgReleaseConc M Q * (1 / (yMax - yMin))) * channelImpulseResponse r D tSym y i := by
  rw [avgReleaseConc_def]
  have h :
      (∑ j ∈ Finset.range M,
          Q j * channelImpulseResponse r D tSym y i * (1 / (M : ℝ)) * (1 / (yMax - yMin))) =
        (∑ j ∈ Finset.range M, Q j) *
          (channelImpulseResponse r D tSym y i * (1 / (M : ℝ)) * (1 / (yMax - yMin))) := by
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h]
  ring

/-- Bochner integral derivation of the expected received signal strength: integrating the joint
expectation over equiprobable release concentrations $\mathrm{Pr}(Q_j) = 1 / M$ and the uniform
distance density $1 / (y_{\max} - y_{\min})$ over $[y_{\min}, y_{\max}]$ yields
$\mathcal{E}_{\mathrm{sig}} = \bar{Q}\,\mathcal{H}[1]$. -/
theorem integral_sum_receivedSignal_eq_expectedReceivedSignal (r D tSym yMin yMax : ℝ) (M : ℕ)
    (Q : ℕ → ℝ) :
    (∫ y in yMin..yMax,
        (∑ j ∈ Finset.range M,
          Q j * channelImpulseResponse r D tSym y 1 * (1 / (M : ℝ)) * (1 / (yMax - yMin)))) =
      expectedReceivedSignal r D tSym yMin yMax M Q := by
  simp_rw [sum_release_mul_cir_eq]
  rw [intervalIntegral.integral_const_mul, expectedReceivedSignal_def, avgCIR_def, mul_assoc]

/-- Bochner integral derivation of the expected received signal strength phrased directly in terms
of `receivedSignalGivenQ` and `TauCeti.Probability.uniformPDFReal` when
$y_{\min} \le y_{\max}$. -/
theorem integral_sum_receivedSignal_uniformPDFReal_eq {r D tSym yMin yMax : ℝ}
    (hylim : yMin ≤ yMax) (M : ℕ) (Q : ℕ → ℝ) :
    (∫ y in yMin..yMax,
        (∑ j ∈ Finset.range M,
          receivedSignalGivenQ r D tSym y (Q j) * (1 / (M : ℝ)) *
            TauCeti.Probability.uniformPDFReal yMin yMax y)) =
      expectedReceivedSignal r D tSym yMin yMax M Q := by
  have hcongr :
      EqOn
        (fun y ↦ ∑ j ∈ Finset.range M,
          receivedSignalGivenQ r D tSym y (Q j) * (1 / (M : ℝ)) *
            TauCeti.Probability.uniformPDFReal yMin yMax y)
        (fun y ↦ ∑ j ∈ Finset.range M,
          Q j * channelImpulseResponse r D tSym y 1 * (1 / (M : ℝ)) * (1 / (yMax - yMin)))
        (Set.Ioc yMin yMax) := by
    intro y hy
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [receivedSignalGivenQ_def, TauCeti.Probability.uniformPDFReal_of_mem hy,
      one_div (yMax - yMin)]
  rw [intervalIntegral.integral_of_le hylim, setIntegral_congr_fun measurableSet_Ioc hcongr,
    ← intervalIntegral.integral_of_le hylim]
  exact integral_sum_receivedSignal_eq_expectedReceivedSignal r D tSym yMin yMax M Q

/-- For $r > 0$, $0 < y_{\min} \le y_{\max}$, and $M \in \mathbb{N}$, the conditional received
signal $(j, y) \mapsto \mathcal{E}_{\mathrm{sig}|Q_j}(y)$ is Bochner integrable with respect to the
product probability measure of `ProbabilityTheory.uniformOn` on `{0, ..., M - 1}` and
`TauCeti.Probability.uniformMeasure` on $(y_{\min}, y_{\max}]$. -/
theorem integrable_prod_receivedSignal {r D tSym yMin yMax : ℝ} (hr : 0 < r) (hyMin : 0 < yMin)
    (hylim : yMin ≤ yMax) (M : ℕ) (Q : ℕ → ℝ) :
    Integrable (fun p : ℕ × ℝ ↦ receivedSignalGivenQ r D tSym p.2 (Q p.1))
      ((ProbabilityTheory.uniformOn (Finset.range M : Set ℕ)).prod
        (TauCeti.Probability.uniformMeasure yMin yMax)) := by
  simp_rw [receivedSignalGivenQ_def]
  exact (Finset.integrable_uniformOn_finset (Finset.range M) Q).mul_prod
    (integrable_channelImpulseResponse_uniformMeasure hr hyMin hylim 1)

/-- Product-measure Bochner integral derivation of the expected received signal strength:
integrating $(j, y) \mapsto \mathcal{E}_{\mathrm{sig}|Q_j}(y)$ against the product probability
measure of independent uniform symbol selection and uniform distance
`TauCeti.Probability.uniformMeasure` yields
$\mathcal{E}_{\mathrm{sig}} = \bar{Q}\,\mathcal{H}[1]$. -/
theorem integral_prod_receivedSignal_eq_expectedReceivedSignal {r D tSym yMin yMax : ℝ}
    (hylim : yMin ≤ yMax) (M : ℕ) (Q : ℕ → ℝ) :
    (∫ p : ℕ × ℝ, receivedSignalGivenQ r D tSym p.2 (Q p.1)
        ∂((ProbabilityTheory.uniformOn (Finset.range M : Set ℕ)).prod
          (TauCeti.Probability.uniformMeasure yMin yMax))) =
      expectedReceivedSignal r D tSym yMin yMax M Q := by
  simp_rw [receivedSignalGivenQ_def]
  rw [MeasureTheory.integral_prod_mul Q (fun y ↦ channelImpulseResponse r D tSym y 1),
    ← avgReleaseConc_eq_integral_uniformOn Q, ← avgCIR_eq_integral_uniformMeasure hylim 1,
    expectedReceivedSignal_def]

/-- Expected inter-symbol interference $\mathcal{E}_{\mathrm{isi}} = \bar{Q} \sum_{i=2}^{k+1}
\mathcal{H}[i]$ from $k$ prior symbol transmissions. -/
def expectedISI (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k : ℕ) : ℝ :=
  avgReleaseConc M Q * ∑ i ∈ Finset.Icc 2 (k + 1), avgCIR r D tSym yMin yMax i

/-- Defining formula for `expectedISI`. -/
theorem expectedISI_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k : ℕ) :
    expectedISI r D tSym yMin yMax M Q k =
      avgReleaseConc M Q * ∑ i ∈ Finset.Icc 2 (k + 1), avgCIR r D tSym yMin yMax i := by rfl

/-- Bochner integral derivation of the expected inter-symbol interference: summing the expected
interference integrals over prior symbol periods $i \in \{2, \ldots, k + 1\}$ yields
$\mathcal{E}_{\mathrm{isi}} = \bar{Q} \sum_{i=2}^{k+1} \mathcal{H}[i]$. -/
theorem sum_integral_sum_isi_eq_expectedISI (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ)
    (k : ℕ) :
    (∑ i ∈ Finset.Icc 2 (k + 1),
        ∫ y in yMin..yMax,
          (∑ j ∈ Finset.range M,
            Q j * channelImpulseResponse r D tSym y i * (1 / (M : ℝ)) * (1 / (yMax - yMin)))) =
      expectedISI r D tSym yMin yMax M Q k := by
  simp_rw [sum_release_mul_cir_eq, intervalIntegral.integral_const_mul]
  rw [expectedISI_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [avgCIR_def, mul_assoc]

/-- For $r > 0$, $0 < y_{\min} \le y_{\max}$, and every symbol slot $i$, the interfering signal
$(j, y) \mapsto Q_j\,h(y, i)$ is Bochner integrable with respect to the product probability
measure of `ProbabilityTheory.uniformOn` and `TauCeti.Probability.uniformMeasure`. -/
theorem integrable_prod_isi {r D tSym yMin yMax : ℝ} (hr : 0 < r) (hyMin : 0 < yMin)
    (hylim : yMin ≤ yMax) (M : ℕ) (Q : ℕ → ℝ) (i : ℕ) :
    Integrable (fun p : ℕ × ℝ ↦ Q p.1 * channelImpulseResponse r D tSym p.2 i)
      ((ProbabilityTheory.uniformOn (Finset.range M : Set ℕ)).prod
        (TauCeti.Probability.uniformMeasure yMin yMax)) :=
  (Finset.integrable_uniformOn_finset (Finset.range M) Q).mul_prod
    (integrable_channelImpulseResponse_uniformMeasure hr hyMin hylim i)

/-- Product-measure Bochner integral derivation of the expected inter-symbol interference:
summing the product-measure expectations over prior symbol slots $i \in \{2, \ldots, k + 1\}$
yields $\mathcal{E}_{\mathrm{isi}} = \bar{Q} \sum_{i=2}^{k+1} \mathcal{H}[i]$. -/
theorem sum_integral_prod_isi_eq_expectedISI {r D tSym yMin yMax : ℝ} (hylim : yMin ≤ yMax)
    (M : ℕ) (Q : ℕ → ℝ) (k : ℕ) :
    (∑ i ∈ Finset.Icc 2 (k + 1),
        ∫ p : ℕ × ℝ, Q p.1 * channelImpulseResponse r D tSym p.2 i
          ∂((ProbabilityTheory.uniformOn (Finset.range M : Set ℕ)).prod
            (TauCeti.Probability.uniformMeasure yMin yMax))) =
      expectedISI r D tSym yMin yMax M Q k := by
  rw [expectedISI_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [MeasureTheory.integral_prod_mul Q (fun y ↦ channelImpulseResponse r D tSym y i),
    ← avgReleaseConc_eq_integral_uniformOn Q, ← avgCIR_eq_integral_uniformMeasure hylim i]

/-- When there are no prior interfering transmissions ($k = 0$), the expected inter-symbol
interference vanishes. -/
@[simp, grind =]
theorem expectedISI_zero (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) :
    expectedISI r D tSym yMin yMax M Q 0 = 0 := by
  rw [expectedISI_def]
  simp

/-- For valid channel parameters and positive release concentrations, the expected inter-symbol
interference $\mathcal{E}_{\mathrm{isi}}$ is nonnegative for every $k \in \mathbb{N}$. -/
theorem expectedISI_nonneg {r D tSym yMin yMax : ℝ} {M : ℕ} {Q : ℕ → ℝ} (hr : 0 < r)
    (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hM : 0 < M)
    (hQ : ∀ j < M, 0 < Q j) (k : ℕ) :
    0 ≤ expectedISI r D tSym yMin yMax M Q k := by
  rw [expectedISI_def]
  refine mul_nonneg (avgReleaseConc_pos hM hQ).le (Finset.sum_nonneg fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.1 hi).1
  exact (avgCIR_pos hr hD ht hyMin hylim hi1).le

/-- When at least one prior transmission interferes ($k \ge 1$), the expected inter-symbol
interference $\mathcal{E}_{\mathrm{isi}}$ is strictly positive. -/
theorem expectedISI_pos {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ} (hr : 0 < r)
    (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hM : 0 < M)
    (hQ : ∀ j < M, 0 < Q j) (hk : 1 ≤ k) :
    0 < expectedISI r D tSym yMin yMax M Q k := by
  rw [expectedISI_def]
  refine mul_pos (avgReleaseConc_pos hM hQ) ?_
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.1 hi).1
  exact avgCIR_pos hr hD ht hyMin hylim hi1

/-- Total expected received signal strength
$\mathcal{E}_{\mathrm{tot}} = \mathcal{E}_{\mathrm{sig}} + \mathcal{E}_{\mathrm{isi}}$
accounting for both the intended signal and inter-symbol interference from $k$ previous
transmissions. -/
def expectedTotalReceivedSignal (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k : ℕ) : ℝ :=
  expectedReceivedSignal r D tSym yMin yMax M Q + expectedISI r D tSym yMin yMax M Q k

/-- Defining formula for `expectedTotalReceivedSignal`. -/
theorem expectedTotalReceivedSignal_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k : ℕ) :
    expectedTotalReceivedSignal r D tSym yMin yMax M Q k =
      expectedReceivedSignal r D tSym yMin yMax M Q + expectedISI r D tSym yMin yMax M Q k := by
  rfl

/-- Combined summation identity for the total expected received signal strength:
$\mathcal{E}_{\mathrm{tot}} = \bar{Q} \sum_{i=1}^{k+1} \mathcal{H}[i]$. -/
theorem expectedTotalReceivedSignal_eq_sum (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ)
    (k : ℕ) :
    expectedTotalReceivedSignal r D tSym yMin yMax M Q k =
      avgReleaseConc M Q * ∑ i ∈ Finset.Icc 1 (k + 1), avgCIR r D tSym yMin yMax i := by
  have hle : 1 ≤ k + 1 := Nat.le_add_left 1 k
  have hnotmem : (1 : ℕ) ∉ Finset.Icc (1 + 1) (k + 1) := by simp
  have hsum :
      (∑ i ∈ Finset.Icc 1 (k + 1), avgCIR r D tSym yMin yMax i) =
        avgCIR r D tSym yMin yMax 1 +
          ∑ i ∈ Finset.Icc 2 (k + 1), avgCIR r D tSym yMin yMax i := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc hle, Finset.sum_insert hnotmem]
  rw [expectedTotalReceivedSignal_def, expectedReceivedSignal_def, expectedISI_def, hsum, mul_add]

/-! ### Formal counterexample for the ISI integrand display discrepancy -/

/-- Counterexample showing that the literal displayed ISI integrand in Eq. (6) with typographical
radicand $4 D - i t_{\mathrm{sym}}$ (in place of $4 D\,i\,t_{\mathrm{sym}}$) is strictly negative on
valid physical parameters ($r = 5$, $D = 79.4$, $t_{\mathrm{sym}} = 21.12$, $y = 6$, $i = 2$),
with both square-root radicands strictly positive, whereas the true channel impulse response
`channelImpulseResponse` is strictly positive. -/
theorem eq_Nrx_ISI_display_integrand_neg_counterexample :
    0 < 4 * (79.4 : ℝ) - ((2 : ℕ) : ℝ) * 21.12 ∧
      0 < 4 * (79.4 : ℝ) * ((((2 : ℕ) : ℝ) - 1) * 21.12) ∧
      ((5 : ℝ) / (6 + 5)) *
        (TauCeti.Real.erfc (6 / Real.sqrt (4 * 79.4 - ((2 : ℕ) : ℝ) * 21.12)) -
          TauCeti.Real.erfc
            (6 / Real.sqrt (4 * 79.4 * ((((2 : ℕ) : ℝ) - 1) * 21.12)))) < 0 ∧
      0 < channelImpulseResponse 5 79.4 21.12 6 2 := by
  have hrad1 : 0 < 4 * (79.4 : ℝ) - ((2 : ℕ) : ℝ) * 21.12 := by norm_num
  have hrad2 : 0 < 4 * (79.4 : ℝ) * ((((2 : ℕ) : ℝ) - 1) * 21.12) := by norm_num
  have hrad_lt :
      4 * (79.4 : ℝ) - ((2 : ℕ) : ℝ) * 21.12 <
        4 * (79.4 : ℝ) * ((((2 : ℕ) : ℝ) - 1) * 21.12) := by norm_num
  have hsqrt_lt :
      Real.sqrt (4 * (79.4 : ℝ) - ((2 : ℕ) : ℝ) * 21.12) <
        Real.sqrt (4 * (79.4 : ℝ) * ((((2 : ℕ) : ℝ) - 1) * 21.12)) :=
    Real.sqrt_lt_sqrt hrad1.le hrad_lt
  have hdiv_lt :
      (6 : ℝ) / Real.sqrt (4 * 79.4 * ((((2 : ℕ) : ℝ) - 1) * 21.12)) <
        6 / Real.sqrt (4 * 79.4 - ((2 : ℕ) : ℝ) * 21.12) :=
    div_lt_div_of_pos_left (by norm_num) (Real.sqrt_pos.2 hrad1) hsqrt_lt
  have herfc_lt :
      TauCeti.Real.erfc (6 / Real.sqrt (4 * 79.4 - ((2 : ℕ) : ℝ) * 21.12)) <
        TauCeti.Real.erfc (6 / Real.sqrt (4 * 79.4 * ((((2 : ℕ) : ℝ) - 1) * 21.12))) :=
    TauCeti.Real.strictAnti_erfc hdiv_lt
  have hneg :
      ((5 : ℝ) / (6 + 5)) *
        (TauCeti.Real.erfc (6 / Real.sqrt (4 * 79.4 - ((2 : ℕ) : ℝ) * 21.12)) -
          TauCeti.Real.erfc
            (6 / Real.sqrt (4 * 79.4 * ((((2 : ℕ) : ℝ) - 1) * 21.12)))) < 0 :=
    mul_neg_of_pos_of_neg (by norm_num) (sub_neg.2 herfc_lt)
  have hcir : 0 < channelImpulseResponse 5 79.4 21.12 6 2 :=
    channelImpulseResponse_pos (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by omega)
  exact ⟨hrad1, hrad2, hneg, hcir⟩

/-! ### Binomial absorption model, conditional moments, and Gaussian noise law -/

/-- Exact first moment (mean) of the binomial count of molecules absorbed during symbol slot $i$
from $Q_n$ independent releases at distance $y$:
$\mathbb{E}[\mathrm{Bin}(Q_n, h(y, i))] = Q_n\,h(y, i)$. -/
theorem integral_id_binomial_cir {r D tSym y : ℝ} {i Qn : ℕ} {p : unitInterval}
    (hp : (p : ℝ) = channelImpulseResponse r D tSym y i) :
    ∫ k : ℕ, (k : ℝ) ∂Bin(Qn, p) = (Qn : ℝ) * channelImpulseResponse r D tSym y i := by
  rw [ProbabilityTheory.integral_id_binomial, hp]

/-- Exact variance of the real-cast binomial count of molecules absorbed during symbol slot $i$
from $Q_n$ independent releases at distance $y$:
$\mathrm{Var}[\mathrm{Bin}(\mathbb{R}, Q_n, h(y, i))] = Q_n\,h(y, i)\,(1 - h(y, i))$. -/
theorem variance_binomial_cir {r D tSym y : ℝ} {i Qn : ℕ} {p : unitInterval}
    (hp : (p : ℝ) = channelImpulseResponse r D tSym y i) :
    variance id Bin(ℝ, Qn, p) =
      (Qn : ℝ) * channelImpulseResponse r D tSym y i *
        (1 - channelImpulseResponse r D tSym y i) := by
  rw [TauCeti.Probability.variance_id_map_cast_binomial, hp]
  ring

/-- Exact first moment (mean) of the binomial count of molecules absorbed during symbol slot $i$
under the spatially averaged CIR $\mathcal{H}[i]$:
$\mathbb{E}[\mathrm{Bin}(Q_n, \mathcal{H}[i])] = Q_n\,\mathcal{H}[i]$. -/
theorem integral_id_binomial_avgCIR {r D tSym yMin yMax : ℝ} {i Qn : ℕ} {p : unitInterval}
    (hp : (p : ℝ) = avgCIR r D tSym yMin yMax i) :
    ∫ k : ℕ, (k : ℝ) ∂Bin(Qn, p) = (Qn : ℝ) * avgCIR r D tSym yMin yMax i := by
  rw [ProbabilityTheory.integral_id_binomial, hp]

/-- Exact variance of the real-cast binomial count of molecules absorbed during symbol slot $i$
under the spatially averaged CIR $\mathcal{H}[i]$:
$\mathrm{Var}[\mathrm{Bin}(\mathbb{R}, Q_n, \mathcal{H}[i])] =
Q_n\,\mathcal{H}[i]\,(1 - \mathcal{H}[i])$. -/
theorem variance_binomial_avgCIR {r D tSym yMin yMax : ℝ} {i Qn : ℕ} {p : unitInterval}
    (hp : (p : ℝ) = avgCIR r D tSym yMin yMax i) :
    variance id Bin(ℝ, Qn, p) =
      (Qn : ℝ) * avgCIR r D tSym yMin yMax i * (1 - avgCIR r D tSym yMin yMax i) := by
  rw [TauCeti.Probability.variance_id_map_cast_binomial, hp]
  ring

/-- Expected total received signal strength conditioned on transmitting symbol $S_j$ with release
concentration $Q_j$:
$\mathcal{E}_{\mathrm{tot}|Q_j} =
Q_j\,\mathcal{H}[1] + \bar{Q} \sum_{i=2}^{k+1} \mathcal{H}[i]$. -/
def expectedTotalGivenSymbol (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) : ℝ :=
  Q j * avgCIR r D tSym yMin yMax 1 + expectedISI r D tSym yMin yMax M Q k

/-- Defining formula for `expectedTotalGivenSymbol`. -/
theorem expectedTotalGivenSymbol_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    expectedTotalGivenSymbol r D tSym yMin yMax M Q k j =
      Q j * avgCIR r D tSym yMin yMax 1 + expectedISI r D tSym yMin yMax M Q k := by rfl

/-- Signal variance conditioned on release concentration $Q_j$ under the Binomial-to-Gaussian
approximation:
$\sigma^2_{\mathrm{sig}|Q_j} = Q_j\,\mathcal{H}[1]\,(1 - \mathcal{H}[1])$. -/
def signalVarianceGivenSymbol (r D tSym yMin yMax : ℝ) (Q : ℕ → ℝ) (j : ℕ) : ℝ :=
  Q j * avgCIR r D tSym yMin yMax 1 * (1 - avgCIR r D tSym yMin yMax 1)

/-- Defining formula for `signalVarianceGivenSymbol`. -/
theorem signalVarianceGivenSymbol_def (r D tSym yMin yMax : ℝ) (Q : ℕ → ℝ) (j : ℕ) :
    signalVarianceGivenSymbol r D tSym yMin yMax Q j =
      Q j * avgCIR r D tSym yMin yMax 1 * (1 - avgCIR r D tSym yMin yMax 1) := by rfl

/-- Variance of the inter-symbol interference from $k$ previous transmissions:
$\sigma^2_{\mathrm{isi}} = \bar{Q} \sum_{i=2}^{k+1} \mathcal{H}[i]\,(1 - \mathcal{H}[i])$. -/
def isiVariance (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k : ℕ) : ℝ :=
  avgReleaseConc M Q *
    ∑ i ∈ Finset.Icc 2 (k + 1),
      avgCIR r D tSym yMin yMax i * (1 - avgCIR r D tSym yMin yMax i)

/-- Defining formula for `isiVariance`. -/
theorem isiVariance_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k : ℕ) :
    isiVariance r D tSym yMin yMax M Q k =
      avgReleaseConc M Q *
        ∑ i ∈ Finset.Icc 2 (k + 1),
          avgCIR r D tSym yMin yMax i * (1 - avgCIR r D tSym yMin yMax i) := by rfl

/-- Total variance of the received signal strength conditioned on release concentration $Q_j$:
$\sigma^2_{\mathrm{tot}|Q_j} = \sigma^2_{\mathrm{sig}|Q_j} + \sigma^2_{\mathrm{isi}}$. -/
def totalVarianceGivenSymbol (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) : ℝ :=
  signalVarianceGivenSymbol r D tSym yMin yMax Q j + isiVariance r D tSym yMin yMax M Q k

/-- Defining formula for `totalVarianceGivenSymbol`. -/
theorem totalVarianceGivenSymbol_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    totalVarianceGivenSymbol r D tSym yMin yMax M Q k j =
      signalVarianceGivenSymbol r D tSym yMin yMax Q j +
        isiVariance r D tSym yMin yMax M Q k := by rfl

/-- For valid channel parameters and $Q_j > 0$, the conditional signal variance
$\sigma^2_{\mathrm{sig}|Q_j}$ is strictly positive. -/
theorem signalVarianceGivenSymbol_pos {r D tSym yMin yMax : ℝ} {Q : ℕ → ℝ} {j : ℕ} (hr : 0 < r)
    (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hQj : 0 < Q j) :
    0 < signalVarianceGivenSymbol r D tSym yMin yMax Q j := by
  rw [signalVarianceGivenSymbol_def]
  have h1 : 0 < avgCIR r D tSym yMin yMax 1 := avgCIR_pos hr hD ht hyMin hylim le_rfl
  have h2 : 0 < 1 - avgCIR r D tSym yMin yMax 1 :=
    sub_pos.2 (avgCIR_lt_one hr hD ht hyMin hylim le_rfl)
  positivity

/-- When $k = 0$, the inter-symbol interference variance vanishes. -/
@[simp, grind =]
theorem isiVariance_zero (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) :
    isiVariance r D tSym yMin yMax M Q 0 = 0 := by
  rw [isiVariance_def]
  simp

/-- For valid channel parameters and positive release concentrations, the ISI variance
$\sigma^2_{\mathrm{isi}}$ is nonnegative for all $k \in \mathbb{N}$. -/
theorem isiVariance_nonneg {r D tSym yMin yMax : ℝ} {M : ℕ} {Q : ℕ → ℝ} (hr : 0 < r)
    (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hM : 0 < M)
    (hQ : ∀ j < M, 0 < Q j) (k : ℕ) :
    0 ≤ isiVariance r D tSym yMin yMax M Q k := by
  rw [isiVariance_def]
  refine mul_nonneg (avgReleaseConc_pos hM hQ).le (Finset.sum_nonneg fun i hi ↦ ?_)
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.1 hi).1
  have h1 : 0 < avgCIR r D tSym yMin yMax i := avgCIR_pos hr hD ht hyMin hylim hi1
  have h2 : 0 < 1 - avgCIR r D tSym yMin yMax i :=
    sub_pos.2 (avgCIR_lt_one hr hD ht hyMin hylim hi1)
  positivity

/-- When at least one prior transmission interferes ($k \ge 1$), the ISI variance
$\sigma^2_{\mathrm{isi}}$ is strictly positive. -/
theorem isiVariance_pos {r D tSym yMin yMax : ℝ} {M k : ℕ} {Q : ℕ → ℝ} (hr : 0 < r)
    (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax) (hM : 0 < M)
    (hQ : ∀ j < M, 0 < Q j) (hk : 1 ≤ k) :
    0 < isiVariance r D tSym yMin yMax M Q k := by
  rw [isiVariance_def]
  refine mul_pos (avgReleaseConc_pos hM hQ) ?_
  refine Finset.sum_pos (fun i hi ↦ ?_) ⟨2, Finset.mem_Icc.2 ⟨le_rfl, by omega⟩⟩
  have hi1 : 1 ≤ i := le_trans (by decide : 1 ≤ 2) (Finset.mem_Icc.1 hi).1
  have h1 : 0 < avgCIR r D tSym yMin yMax i := avgCIR_pos hr hD ht hyMin hylim hi1
  have h2 : 0 < 1 - avgCIR r D tSym yMin yMax i :=
    sub_pos.2 (avgCIR_lt_one hr hD ht hyMin hylim hi1)
  positivity

/-- For valid channel parameters and positive release concentrations, the total variance
$\sigma^2_{\mathrm{tot}|Q_j}$ is strictly positive. -/
theorem totalVarianceGivenSymbol_pos {r D tSym yMin yMax : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hM : 0 < M) (hQ : ∀ m < M, 0 < Q m) (hj : j < M) :
    0 < totalVarianceGivenSymbol r D tSym yMin yMax M Q k j := by
  rw [totalVarianceGivenSymbol_def]
  exact add_pos_of_pos_of_nonneg
    (signalVarianceGivenSymbol_pos hr hD ht hyMin hylim (hQ j hj))
    (isiVariance_nonneg hr hD ht hyMin hylim hM hQ k)

/-- Real Gaussian probability measure $\mathcal{N}(\mathcal{E}_{\mathrm{tot}|Q_j},
\sigma^2_{\mathrm{tot}|Q_j})$ modeling the noisy received signal strength conditioned on
release concentration $Q_j$. -/
def receivedSignalGaussianLaw (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    Measure ℝ :=
  gaussianReal (expectedTotalGivenSymbol r D tSym yMin yMax M Q k j)
    (Real.toNNReal (totalVarianceGivenSymbol r D tSym yMin yMax M Q k j))

/-- Defining formula for `receivedSignalGaussianLaw`. -/
theorem receivedSignalGaussianLaw_def (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    receivedSignalGaussianLaw r D tSym yMin yMax M Q k j =
      gaussianReal (expectedTotalGivenSymbol r D tSym yMin yMax M Q k j)
        (Real.toNNReal (totalVarianceGivenSymbol r D tSym yMin yMax M Q k j)) := by rfl

/-- The Gaussian law `receivedSignalGaussianLaw` is a probability measure on $\mathbb{R}$. -/
instance isProbabilityMeasure_receivedSignalGaussianLaw (r D tSym yMin yMax : ℝ) (M : ℕ)
    (Q : ℕ → ℝ) (k j : ℕ) :
    IsProbabilityMeasure (receivedSignalGaussianLaw r D tSym yMin yMax M Q k j) := by
  rw [receivedSignalGaussianLaw_def]
  infer_instance

/-- The expectation of the identity observable under `receivedSignalGaussianLaw` equals
$\mathcal{E}_{\mathrm{tot}|Q_j}$. -/
theorem integral_id_receivedSignalGaussianLaw (r D tSym yMin yMax : ℝ) (M : ℕ) (Q : ℕ → ℝ)
    (k j : ℕ) :
    ∫ x, x ∂receivedSignalGaussianLaw r D tSym yMin yMax M Q k j =
      expectedTotalGivenSymbol r D tSym yMin yMax M Q k j := by
  rw [receivedSignalGaussianLaw_def, ProbabilityTheory.integral_id_gaussianReal]

/-- Whenever $\sigma^2_{\mathrm{tot}|Q_j} \ge 0$, the variance of the identity observable under
`receivedSignalGaussianLaw` equals $\sigma^2_{\mathrm{tot}|Q_j}$. -/
theorem variance_id_receivedSignalGaussianLaw {r D tSym yMin yMax : ℝ} {M : ℕ} {Q : ℕ → ℝ}
    {k j : ℕ} (hv : 0 ≤ totalVarianceGivenSymbol r D tSym yMin yMax M Q k j) :
    variance id (receivedSignalGaussianLaw r D tSym yMin yMax M Q k j) =
      totalVarianceGivenSymbol r D tSym yMin yMax M Q k j := by
  rw [receivedSignalGaussianLaw_def, ProbabilityTheory.variance_id_gaussianReal,
    Real.coe_toNNReal _ hv]

/-- Transmitter-specific conditional signal variance at fixed distance $y_k$:
$\sigma^2_{\mathrm{sig}|Q_j, y_k} = Q_j\,h(y_k, 1)\,(1 - h(y_k, 1))$. -/
def conditionalSignalVariance (r D tSym y Qj : ℝ) : ℝ :=
  Qj * channelImpulseResponse r D tSym y 1 * (1 - channelImpulseResponse r D tSym y 1)

/-- Defining formula for `conditionalSignalVariance`. -/
theorem conditionalSignalVariance_def (r D tSym y Qj : ℝ) :
    conditionalSignalVariance r D tSym y Qj =
      Qj * channelImpulseResponse r D tSym y 1 * (1 - channelImpulseResponse r D tSym y 1) := by
  rfl

/-- Transmitter-specific total conditional variance at fixed distance $y_k$:
$\sigma^2_{\mathrm{tot}|Q_j, y_k} =
\sigma^2_{\mathrm{sig}|Q_j, y_k} + \sigma^2_{\mathrm{isi}}$. -/
def conditionalTotalVariance (r D tSym yMin yMax y : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) : ℝ :=
  conditionalSignalVariance r D tSym y (Q j) + isiVariance r D tSym yMin yMax M Q k

/-- Defining formula for `conditionalTotalVariance`. -/
theorem conditionalTotalVariance_def (r D tSym yMin yMax y : ℝ) (M : ℕ) (Q : ℕ → ℝ) (k j : ℕ) :
    conditionalTotalVariance r D tSym yMin yMax y M Q k j =
      conditionalSignalVariance r D tSym y (Q j) + isiVariance r D tSym yMin yMax M Q k := by
  rfl

/-- For $r > 0$, $D > 0$, $t_{\mathrm{sym}} > 0$, $y > 0$, and $Q_j > 0$, the transmitter-specific
conditional signal variance $\sigma^2_{\mathrm{sig}|Q_j, y}$ is strictly positive. -/
theorem conditionalSignalVariance_pos {r D tSym y Qj : ℝ} (hr : 0 < r) (hD : 0 < D)
    (ht : 0 < tSym) (hy : 0 < y) (hQj : 0 < Qj) :
    0 < conditionalSignalVariance r D tSym y Qj := by
  rw [conditionalSignalVariance_def]
  have h1 : 0 < channelImpulseResponse r D tSym y 1 :=
    channelImpulseResponse_pos hr hD ht hy le_rfl
  have h2 : 0 < 1 - channelImpulseResponse r D tSym y 1 :=
    sub_pos.2 (channelImpulseResponse_lt_one hr hD ht hy le_rfl)
  positivity

/-- For valid channel parameters, distance $y > 0$, and positive release concentrations, the
transmitter-specific total conditional variance $\sigma^2_{\mathrm{tot}|Q_j, y}$ is strictly
positive. -/
theorem conditionalTotalVariance_pos {r D tSym yMin yMax y : ℝ} {M k j : ℕ} {Q : ℕ → ℝ}
    (hr : 0 < r) (hD : 0 < D) (ht : 0 < tSym) (hyMin : 0 < yMin) (hylim : yMin < yMax)
    (hy : 0 < y) (hM : 0 < M) (hQ : ∀ m < M, 0 < Q m) (hj : j < M) :
    0 < conditionalTotalVariance r D tSym yMin yMax y M Q k j := by
  rw [conditionalTotalVariance_def]
  exact add_pos_of_pos_of_nonneg
    (conditionalSignalVariance_pos hr hD ht hy (hQ j hj))
    (isiVariance_nonneg hr hD ht hyMin hylim hM hQ k)

end Papers.arxiv_2310_13991

end
