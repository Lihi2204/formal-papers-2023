module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian R Sowinski, Jonathan
   Carroll-Nellenback, Robert N Markwick, Jordi Piñero, Marcelo Gleiser, Artemy Kolchinsky,
   Gourab Ghoshal, Adam Frank, "Semantic Information in a model of Resource Gathering Agents",
   arXiv:2304.03286 (v1), https://arxiv.org/abs/2304.03286, DOI:
   https://doi.org/10.1103/PRXLife.1.023003. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_03286.Model
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Sensor Noise Channel, Transfer Entropy, and Semantic Threshold

This module formalizes the noisy angular sensor channel and transfer entropy
$\mathcal{T}_{E \to A}^\eta$ (Section II.B, Eqs. (2)--(3)), the semantic threshold
$\mathcal{T}_{E \to A}^c$ and critical noise $\eta_c = \arcsin(r / R) / \pi$ from the
ray-disk collection geometry (Section III, Eq. (4), and Appendix B, Figure 5, Eq. (12)),
and the blind/random-walk minimal viability $V(0)$ (Section III, Eq. (8)) of
*Semantic Information in a model of Resource Gathering Agents* (`arXiv:2304.03286v1`),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2304_03286.isotropicAngleMeasure`,
  `Papers.arxiv_2304_03286.noisySensorMeasure`: uniform probability measures on $[-\pi, \pi]$
  and $[-\pi\eta, \pi\eta]$ representing the marginal and noise-intervened sensor angular
  kernels.
* `Papers.arxiv_2304_03286.transferEntropy`,
  `Papers.arxiv_2304_03286.transferEntropy_eq_log2_inv`: transfer entropy
  $\mathcal{T}_{E \to A}^\eta = D_{\mathrm{KL}}(\delta_\eta \parallel (2\pi)^{-1}) / \ln 2
  = \log_2(1 / \eta)$ for $0 < \eta \le 1$, together with monotonicity, small-noise blowup,
  and inverse `noiseOfTransferEntropy`.
* `Papers.arxiv_2304_03286.rayHitsCollectionDisk`,
  `Papers.arxiv_2304_03286.rayHitsCollectionDisk_iff`: geometric condition for an agent
  moving along a ray misaligned by angle $\theta$ from a resource at distance $y$ to pass
  within collection radius $r$ (Appendix B, Figure 5).
* `Papers.arxiv_2304_03286.criticalNoise`, `Papers.arxiv_2304_03286.semanticThreshold`,
  `Papers.arxiv_2304_03286.semanticThreshold_eq_transferEntropy_criticalNoise`,
  `Papers.arxiv_2304_03286.forall_rayHitsCollectionDisk_of_le_criticalNoise`,
  `Papers.arxiv_2304_03286.exists_rayMissesCollectionDisk_of_gt_criticalNoise`: critical
  noise $\eta_c = \arcsin(r / R) / \pi$, semantic threshold $\mathcal{T}_{E \to A}^c =
  \log_2 \pi - \log_2 \arcsin(r / R)$, guaranteed collection for $\eta \le \eta_c$, and
  existence of missed boundary targets for $\eta > \eta_c$.
* `Papers.arxiv_2304_03286.blindForagerEncounterRate`,
  `Papers.arxiv_2304_03286.blindForagerMinimalViability`,
  `Papers.arxiv_2304_03286.blindForager_fuel_balance_iff`,
  `Papers.arxiv_2304_03286.tendsto_blindForagerMinimalViability_nhdsLT`: blind/diffusive
  forager encounter rate $2 v r / \ell_{Re}^2$, minimal viability
  $V(0) = \frac{s_0 / \mu}{1 - v / v^\star}$, fuel-balance characterization, and divergence as
  $v \uparrow v^\star$.

## Source correspondence

* `main_arxiv.tex`:
  - Section II.B (`\label{sec: 2B}`, Eqs. (2)--(3)): `isotropicAngleMeasure`,
    `noisySensorMeasure`, `transferEntropy`, `transferEntropy_eq_log2_inv`,
    `noiseOfTransferEntropy`.
  - Section III (`\label{sec: 3}`, Eq. (4)): `semanticThreshold`,
    `semanticThreshold_eq_transferEntropy_criticalNoise`.
  - Appendix B (`\label{sec:ST}`, Figure 5 `\label{fig: target geometry 1}`, Eq. (12)):
    `rayHitsCollectionDisk`, `rayHitsCollectionDisk_iff`, `criticalNoise`,
    `sin_pi_mul_criticalNoise`, `forall_rayHitsCollectionDisk_of_le_criticalNoise`,
    `exists_rayMissesCollectionDisk_of_gt_criticalNoise`.
  - Section III (`\label{sec: 3}`, Eq. (8)): `blindForagerEncounterRate`,
    `blindForagerMinimalViability`, `blindForager_fuel_balance_iff`,
    `tendsto_blindForagerMinimalViability_nhdsLT`.

## Formalization Notes

None in this module (see `README.md#formalization-notes` for a fuel-rate prose factor note in
Section III).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2304_03286

/-! ### Sensor Noise Channel and Transfer Entropy (Section II.B, Eqs. (2)--(3)) -/

/-- Marginal isotropic angular distribution `(2π)⁻¹` on `[-π, π]` (Section II.B). -/
def isotropicAngleMeasure : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi)⁻¹) • MeasureTheory.volume.restrict (Set.Icc (-Real.pi) Real.pi)

/-- Noise-intervened sensor angular distribution `δ_η` uniform on `[-πη, πη]` for `0 < η ≤ 1`
(Section II.B, Eq. (2)). -/
def noisySensorMeasure (η : ℝ) : Measure ℝ :=
  ENNReal.ofReal ((2 * Real.pi * η)⁻¹) •
    MeasureTheory.volume.restrict (Set.Icc (-Real.pi * η) (Real.pi * η))

/-- `isotropicAngleMeasure` is a probability measure on `ℝ`. -/
theorem isotropicAngleMeasure_isProbabilityMeasure :
    IsProbabilityMeasure isotropicAngleMeasure := by
  refine ⟨?_⟩
  rw [isotropicAngleMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  have hpi : 0 < 2 * Real.pi := by positivity
  have hdiff : Real.pi - -Real.pi = 2 * Real.pi := by ring
  rw [hdiff, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpi.le), inv_mul_cancel₀ hpi.ne',
    ENNReal.ofReal_one]

/-- For every `η > 0`, `noisySensorMeasure η` is a probability measure on `ℝ`. -/
theorem noisySensorMeasure_isProbabilityMeasure {η : ℝ} (hη : 0 < η) :
    IsProbabilityMeasure (noisySensorMeasure η) := by
  refine ⟨?_⟩
  rw [noisySensorMeasure, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc]
  have hlen : 0 < 2 * Real.pi * η := by positivity
  have hdiff : Real.pi * η - -Real.pi * η = 2 * Real.pi * η := by ring
  rw [hdiff, ← ENNReal.ofReal_mul (inv_nonneg.mpr hlen.le), inv_mul_cancel₀ hlen.ne',
    ENNReal.ofReal_one]

/-- At maximal noise `η = 1`, `noisySensorMeasure 1` coincides with `isotropicAngleMeasure`. -/
theorem noisySensorMeasure_one_eq_isotropic :
    noisySensorMeasure 1 = isotropicAngleMeasure := by
  simp [noisySensorMeasure, isotropicAngleMeasure]

private lemma noisySensorMeasure_eq_smul_restrict {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    noisySensorMeasure η =
      ENNReal.ofReal η⁻¹ •
        (isotropicAngleMeasure.restrict (Set.Icc (-Real.pi * η) (Real.pi * η))) := by
  have hsub : Set.Icc (-Real.pi * η) (Real.pi * η) ⊆ Set.Icc (-Real.pi) Real.pi := by
    intro θ hθ
    rcases hθ with ⟨hθ1, hθ2⟩
    refine ⟨?_, ?_⟩
    · nlinarith [Real.pi_pos]
    · nlinarith [Real.pi_pos]
  have hrest :
      MeasureTheory.volume.restrict (Set.Icc (-Real.pi * η) (Real.pi * η)) =
        (MeasureTheory.volume.restrict (Set.Icc (-Real.pi) Real.pi)).restrict
          (Set.Icc (-Real.pi * η) (Real.pi * η)) :=
    (Measure.restrict_restrict_of_subset hsub).symm
  have hconst :
      ENNReal.ofReal ((2 * Real.pi * η)⁻¹) =
        ENNReal.ofReal η⁻¹ * ENNReal.ofReal ((2 * Real.pi)⁻¹) := by
    rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hη0.le)]
    congr 1
    field_simp
  rw [noisySensorMeasure, hrest, hconst, mul_smul, isotropicAngleMeasure, Measure.restrict_smul]

private lemma restrict_rnDeriv_self_ae {ν : Measure ℝ} [SigmaFinite ν]
    {s : Set ℝ} (hs : MeasurableSet s) :
    (ν.restrict s).rnDeriv ν =ᵐ[ν.restrict s] 1 := by
  have hwith : ν.withDensity (s.indicator 1) = ν.restrict s := by
    ext t ht
    rw [withDensity_apply _ ht, Measure.restrict_apply ht, lintegral_indicator hs]
    simp [Measure.restrict_apply hs, Set.inter_comm]
  have hrn : (ν.restrict s).rnDeriv ν =ᵐ[ν] s.indicator 1 := by
    rw [← hwith]
    exact Measure.rnDeriv_withDensity ν (measurable_const.indicator hs)
  have hrn_rest : (ν.restrict s).rnDeriv ν =ᵐ[ν.restrict s] s.indicator 1 :=
    Measure.restrict_le_self.absolutelyContinuous.ae_eq hrn
  filter_upwards [hrn_rest, ae_restrict_mem hs] with x hx hxs
  rw [hx, Set.indicator_of_mem hxs, Pi.one_apply]

/-- Transfer entropy `T_{E → A}^η` (in bits) from the environment to the agent during a
detection event at sensor noise `η` (Section II.B, Eq. (3)). -/
def transferEntropy (η : ℝ) : ℝ :=
  (InformationTheory.klDiv (noisySensorMeasure η) isotropicAngleMeasure).toReal / Real.log 2

/-- Equation (3): for `0 < η ≤ 1`, the transfer entropy equals `log₂(1 / η)`. -/
theorem transferEntropy_eq_log2_inv {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    transferEntropy η = Real.logb 2 (1 / η) := by
  have hprob₀ : IsProbabilityMeasure isotropicAngleMeasure :=
    isotropicAngleMeasure_isProbabilityMeasure
  have hprobη : IsProbabilityMeasure (noisySensorMeasure η) :=
    noisySensorMeasure_isProbabilityMeasure hη0
  let B : Set ℝ := Set.Icc (-Real.pi * η) (Real.pi * η)
  have hB_meas : MeasurableSet B := measurableSet_Icc
  let ν : Measure ℝ := isotropicAngleMeasure
  let μ_res : Measure ℝ := ν.restrict B
  have h_ac_res : μ_res ≪ ν := Measure.restrict_le_self.absolutelyContinuous
  have hη_eq : noisySensorMeasure η = ENNReal.ofReal η⁻¹ • μ_res :=
    noisySensorMeasure_eq_smul_restrict hη0 hη1
  have h_ac : noisySensorMeasure η ≪ ν := by
    rw [hη_eq]
    exact h_ac_res.smul_left _
  have hc0 : ENNReal.ofReal η⁻¹ ≠ 0 := by
    simp [ENNReal.ofReal_eq_zero, not_le.mpr (inv_pos.mpr hη0)]
  have hctop : ENNReal.ofReal η⁻¹ ≠ ∞ := ENNReal.ofReal_ne_top
  have h_llr_res : llr μ_res ν =ᵐ[μ_res] 0 := by
    filter_upwards [restrict_rnDeriv_self_ae (ν := ν) hB_meas] with x hx
    have hx' : (μ_res.rnDeriv ν) x = 1 := hx
    simp [llr, hx']
  have h_llr_smul :
      llr (ENNReal.ofReal η⁻¹ • μ_res) ν =ᵐ[μ_res] fun _ ↦ Real.log η⁻¹ := by
    filter_upwards [llr_smul_left h_ac_res (ENNReal.ofReal η⁻¹) hc0 hctop, h_llr_res] with
      x hx1 hx2
    rw [hx1, hx2, Pi.zero_apply, zero_add, ENNReal.toReal_ofReal (inv_nonneg.mpr hη0.le)]
  have h_llr_η :
      llr (noisySensorMeasure η) ν =ᵐ[noisySensorMeasure η] fun _ ↦ Real.log η⁻¹ := by
    rw [hη_eq]
    exact (Measure.smul_absolutelyContinuous).ae_eq h_llr_smul
  have huniv : (noisySensorMeasure η) Set.univ = ν Set.univ := by simp
  rw [transferEntropy, InformationTheory.toReal_klDiv_of_measure_eq h_ac huniv,
    integral_congr_ae h_llr_η, integral_const, probReal_univ, one_smul, ← one_div,
    Real.log_div_log]

/-- At maximal noise `η = 1`, zero information is transferred: `T_{E → A}^1 = 0`. -/
theorem transferEntropy_one : transferEntropy 1 = 0 := by
  rw [transferEntropy_eq_log2_inv zero_lt_one le_rfl]
  simp

/-- Transfer entropy is nonnegative throughout `0 < η ≤ 1`. -/
theorem transferEntropy_nonneg {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    0 ≤ transferEntropy η := by
  rw [transferEntropy_eq_log2_inv hη0 hη1]
  exact Real.logb_nonneg (by norm_num) (one_le_one_div hη0 hη1)

/-- Transfer entropy is strictly decreasing with respect to sensor noise `η ∈ (0, 1]`. -/
theorem transferEntropy_strictAntiOn :
    StrictAntiOn transferEntropy (Set.Ioc 0 1) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  rw [transferEntropy_eq_log2_inv hη₁.1 hη₁.2, transferEntropy_eq_log2_inv hη₂.1 hη₂.2]
  exact Real.logb_lt_logb (by norm_num) (one_div_pos.mpr hη₂.1)
    (one_div_lt_one_div_of_lt hη₁.1 hlt)

/-- As `η → 0⁺`, the transfer entropy diverges to `+∞` (Section II.B). -/
theorem tendsto_transferEntropy_nhdsGT_zero :
    Filter.Tendsto transferEntropy (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
  have hlim :
      Filter.Tendsto (fun η : ℝ ↦ Real.logb 2 (1 / η))
        (nhdsWithin 0 (Set.Ioi 0)) Filter.atTop := by
    simp only [one_div]
    exact (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_inv_nhdsGT_zero
  refine hlim.congr' ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with η hη
  exact (transferEntropy_eq_log2_inv hη.1 hη.2).symm

/-- Noise parameter `η(T) = 2^(-T)` corresponding to transfer entropy `T` in bits. -/
def noiseOfTransferEntropy (T : ℝ) : ℝ :=
  (2 : ℝ) ^ (-T)

/-- `transferEntropy` is a left inverse to `noiseOfTransferEntropy` on `[0, ∞)`. -/
theorem transferEntropy_noiseOfTransferEntropy {T : ℝ} (hT : 0 ≤ T) :
    transferEntropy (noiseOfTransferEntropy T) = T := by
  have hpos : 0 < noiseOfTransferEntropy T := Real.rpow_pos_of_pos (by norm_num) (-T)
  have hle : noiseOfTransferEntropy T ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hT)
  rw [transferEntropy_eq_log2_inv hpos hle, noiseOfTransferEntropy, one_div,
    ← Real.rpow_neg (by norm_num), neg_neg, Real.logb_rpow (by norm_num) (by norm_num)]

/-- `noiseOfTransferEntropy` is a left inverse to `transferEntropy` on `(0, 1]`. -/
theorem noiseOfTransferEntropy_transferEntropy {η : ℝ} (hη0 : 0 < η) (hη1 : η ≤ 1) :
    noiseOfTransferEntropy (transferEntropy η) = η := by
  rw [noiseOfTransferEntropy, transferEntropy_eq_log2_inv hη0 hη1,
    Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) (one_div_pos.mpr hη0),
    one_div, inv_inv]

/-! ### Ray-Disk Collection Geometry and Semantic Threshold (Section III, Eq. (4); Appendix B) -/

/-- Geometric condition that a forward ray misaligned by angle `θ` from a resource at
distance `y` enters the collection disk of radius `r` at some forward distance `t ≥ 0`
(Appendix B, Figure 5 `\label{fig: target geometry 1}`). -/
def rayHitsCollectionDisk (y r θ : ℝ) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ (y * Real.sin θ) ^ 2 + (y * Real.cos θ - t) ^ 2 ≤ r ^ 2

/-- Equivalence between `rayHitsCollectionDisk y r θ` and forward-hemisphere alignment
`0 ≤ cos θ` together with transverse impact parameter `y * |sin θ| ≤ r` when `0 < r < y`
and `|θ| ≤ π`. -/
theorem rayHitsCollectionDisk_iff {y r θ : ℝ} (hr : 0 < r) (hry : r < y) (hθ : |θ| ≤ Real.pi) :
    rayHitsCollectionDisk y r θ ↔ 0 ≤ Real.cos θ ∧ y * |Real.sin θ| ≤ r := by
  have _ := hθ
  have hy : 0 < y := hr.trans hry
  constructor
  · rintro ⟨t, ht, hdist⟩
    have hsin_sq : (y * Real.sin θ) ^ 2 ≤ r ^ 2 := by nlinarith [sq_nonneg (y * Real.cos θ - t)]
    have hsin : y * |Real.sin θ| ≤ r := by
      have habs : |y * Real.sin θ| ≤ r := by
        rw [← abs_of_pos hr]
        exact sq_le_sq.mp hsin_sq
      rwa [abs_mul, abs_of_pos hy] at habs
    refine ⟨?_, hsin⟩
    by_contra hcos
    push Not at hcos
    have hycos_neg : y * Real.cos θ < 0 := mul_neg_of_pos_of_neg hy hcos
    have hdiff_le : -y * Real.cos θ ≤ t - y * Real.cos θ := by linarith
    have hdiff_pos : 0 < -y * Real.cos θ := by linarith
    have hsq_le : (y * Real.cos θ) ^ 2 ≤ (y * Real.cos θ - t) ^ 2 := by
      have hsq : (-y * Real.cos θ) ^ 2 ≤ (t - y * Real.cos θ) ^ 2 :=
        pow_le_pow_left₀ hdiff_pos.le hdiff_le 2
      calc
        (y * Real.cos θ) ^ 2 = (-y * Real.cos θ) ^ 2 := by ring
        _ ≤ (t - y * Real.cos θ) ^ 2 := hsq
        _ = (y * Real.cos θ - t) ^ 2 := by ring
    have hpyth : (y * Real.sin θ) ^ 2 + (y * Real.cos θ) ^ 2 = y ^ 2 := by
      calc
        (y * Real.sin θ) ^ 2 + (y * Real.cos θ) ^ 2
            = y ^ 2 * (Real.sin θ ^ 2 + Real.cos θ ^ 2) := by ring
        _ = y ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    have hry_sq : r ^ 2 < y ^ 2 := pow_lt_pow_left₀ hry hr.le (by decide)
    linarith
  · rintro ⟨hcos, hsin⟩
    refine ⟨y * Real.cos θ, mul_nonneg hy.le hcos, ?_⟩
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
    have habs : |y * Real.sin θ| ≤ r := by rwa [abs_mul, abs_of_pos hy]
    calc
      (y * Real.sin θ) ^ 2 = |y * Real.sin θ| ^ 2 := (sq_abs _).symm
      _ ≤ r ^ 2 := pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Critical noise level `η_c = arcsin(r / R) / π` separating guaranteed target collection
from occasional misses (Appendix B, Eq. (12)). -/
def criticalNoise (r R : ℝ) : ℝ :=
  Real.arcsin (r / R) / Real.pi

/-- Equation (12): `sin(π * η_c) = r / R` for `0 ≤ r ≤ R` with `0 < R`. -/
theorem sin_pi_mul_criticalNoise {r R : ℝ} (hr : 0 ≤ r) (hR : 0 < R) (hrR : r ≤ R) :
    Real.sin (Real.pi * criticalNoise r R) = r / R := by
  rw [criticalNoise, mul_div_cancel₀ _ Real.pi_ne_zero]
  refine Real.sin_arcsin ?_ ((div_le_one hR).mpr hrR)
  linarith [div_nonneg hr hR.le]

/-- Semantic threshold `T_{E → A}^c = log₂ π - log₂ arcsin(r / R)` (Section III, Eq. (4)). -/
def semanticThreshold (r R : ℝ) : ℝ :=
  Real.logb 2 Real.pi - Real.logb 2 (Real.arcsin (r / R))

private lemma criticalNoise_pos {r R : ℝ} (hr : 0 < r) (hrR : r ≤ R) :
    0 < criticalNoise r R := by
  have hR : 0 < R := hr.trans_le hrR
  exact div_pos (Real.arcsin_pos.mpr (div_pos hr hR)) Real.pi_pos

private lemma criticalNoise_le_half (r R : ℝ) :
    criticalNoise r R ≤ 1 / 2 := by
  rw [criticalNoise, div_le_div_iff₀ Real.pi_pos (by norm_num)]
  linarith [Real.arcsin_le_pi_div_two (r / R)]

/-- The semantic threshold equals the transfer entropy evaluated at the critical noise `η_c`
(Section III, Eq. (4)). -/
theorem semanticThreshold_eq_transferEntropy_criticalNoise {r R : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) :
    semanticThreshold r R = transferEntropy (criticalNoise r R) := by
  have hR : 0 < R := hr.trans_le hrR
  have hη0 : 0 < criticalNoise r R := criticalNoise_pos hr hrR
  have hη1 : criticalNoise r R ≤ 1 := (criticalNoise_le_half r R).trans (by norm_num)
  have harc_pos : 0 < Real.arcsin (r / R) := Real.arcsin_pos.mpr (div_pos hr hR)
  rw [transferEntropy_eq_log2_inv hη0 hη1, criticalNoise, one_div_div,
    Real.logb_div Real.pi_ne_zero harc_pos.ne', semanticThreshold]

/-- Sub-critical guarantee (Appendix B): when `0 ≤ η ≤ η_c`, every detected resource at
distance `r < y ≤ R` and angular error `|θ| ≤ π * η` is hit by the agent's forward trajectory. -/
theorem forall_rayHitsCollectionDisk_of_le_criticalNoise {r R η y θ : ℝ}
    (hr : 0 < r) (hrR : r ≤ R) (hη0 : 0 ≤ η) (hηc : η ≤ criticalNoise r R)
    (hry : r < y) (hyR : y ≤ R) (hθ : |θ| ≤ Real.pi * η) :
    rayHitsCollectionDisk y r θ := by
  have _ := hη0
  have hR : 0 < R := hr.trans_le hrR
  have hpiη_le_arc : Real.pi * η ≤ Real.arcsin (r / R) := by
    calc
      Real.pi * η ≤ Real.pi * criticalNoise r R :=
        mul_le_mul_of_nonneg_left hηc Real.pi_pos.le
      _ = Real.arcsin (r / R) := by
        rw [criticalNoise, mul_div_cancel₀ _ Real.pi_ne_zero]
  have hpiη_le_half : Real.pi * η ≤ Real.pi / 2 :=
    hpiη_le_arc.trans (Real.arcsin_le_pi_div_two _)
  have habs_half : |θ| ≤ Real.pi / 2 := hθ.trans hpiη_le_half
  have habs_pi : |θ| ≤ Real.pi := habs_half.trans (by linarith [Real.pi_pos])
  rw [rayHitsCollectionDisk_iff hr hry habs_pi]
  obtain ⟨hθ_lo, hθ_hi⟩ := abs_le.mp habs_half
  refine ⟨Real.cos_nonneg_of_mem_Icc ⟨hθ_lo, hθ_hi⟩, ?_⟩
  have hsin_abs : |Real.sin θ| = Real.sin |θ| := by
    have hsin_nonneg : 0 ≤ Real.sin |θ| :=
      Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg θ) habs_pi
    rcases le_total 0 θ with h0 | h0
    · rw [abs_of_nonneg h0] at hsin_nonneg ⊢
      exact abs_of_nonneg hsin_nonneg
    · rw [abs_of_nonpos h0, Real.sin_neg] at hsin_nonneg ⊢
      exact abs_of_nonpos (by linarith)
  have hsin_le : |Real.sin θ| ≤ r / R := by
    rw [hsin_abs]
    calc
      Real.sin |θ| ≤ Real.sin (Real.arcsin (r / R)) :=
        Real.sin_le_sin_of_le_of_le_pi_div_two
          (by linarith [abs_nonneg θ, Real.pi_pos])
          (Real.arcsin_le_pi_div_two _)
          (hθ.trans hpiη_le_arc)
      _ = r / R := Real.sin_arcsin (by linarith [div_nonneg hr.le hR.le])
          ((div_le_one hR).mpr hrR)
  calc
    y * |Real.sin θ| ≤ R * (r / R) :=
      mul_le_mul hyR hsin_le (abs_nonneg _) hR.le
    _ = r := mul_div_cancel₀ r hR.ne'

/-- Super-critical miss witness (Appendix B): whenever `η_c < η ≤ 1` and `0 < r < R`, there
exists an admissible misalignment angle `θ ∈ [-π * η, π * η]` at which a resource on the sensor
boundary `y = R` is missed. -/
theorem exists_rayMissesCollectionDisk_of_gt_criticalNoise {r R η : ℝ}
    (hr : 0 < r) (hrR : r < R) (hηc : criticalNoise r R < η) (hη1 : η ≤ 1) :
    ∃ θ ∈ Set.Icc (-Real.pi * η) (Real.pi * η), ¬ rayHitsCollectionDisk R r θ := by
  have hR : 0 < R := hr.trans hrR
  have hc_pos : 0 < criticalNoise r R := criticalNoise_pos hr hrR.le
  have hη0 : 0 < η := hc_pos.trans hηc
  have hpiη_pos : 0 < Real.pi * η := mul_pos Real.pi_pos hη0
  have hpiη_le : Real.pi * η ≤ Real.pi := by nlinarith [Real.pi_pos]
  refine ⟨Real.pi * η, ⟨by linarith, le_rfl⟩, ?_⟩
  have habs_pi : |Real.pi * η| ≤ Real.pi := by
    rwa [abs_of_pos hpiη_pos]
  rw [rayHitsCollectionDisk_iff hr hrR habs_pi, not_and_or]
  by_cases hhalf : η ≤ 1 / 2
  · right
    push Not
    have harc_lt : Real.arcsin (r / R) < Real.pi * η := by
      calc
        Real.arcsin (r / R) = Real.pi * criticalNoise r R := by
          rw [criticalNoise, mul_div_cancel₀ _ Real.pi_ne_zero]
        _ < Real.pi * η := mul_lt_mul_of_pos_left hηc Real.pi_pos
    have hsin_gt : r / R < |Real.sin (Real.pi * η)| := by
      calc
        r / R = Real.sin (Real.arcsin (r / R)) :=
          (Real.sin_arcsin (by linarith [div_nonneg hr.le hR.le])
            ((div_le_one hR).mpr hrR.le)).symm
        _ < Real.sin (Real.pi * η) :=
          Real.sin_lt_sin_of_lt_of_le_pi_div_two
            (by linarith [Real.neg_pi_div_two_le_arcsin (r / R)])
            (by nlinarith [Real.pi_pos])
            harc_lt
        _ ≤ |Real.sin (Real.pi * η)| := le_abs_self _
    calc
      r = R * (r / R) := (mul_div_cancel₀ r hR.ne').symm
      _ < R * |Real.sin (Real.pi * η)| := mul_lt_mul_of_pos_left hsin_gt hR
  · left
    push Not at hhalf ⊢
    exact Real.cos_neg_of_pi_div_two_lt_of_lt
      (by nlinarith [Real.pi_pos])
      (by linarith [Real.pi_pos])

/-! ### Blind / Random-Walk Minimal Viability (Section III, Eq. (8)) -/

/-- Poisson resource encounter rate `2 v r / ℓ_Re²` of a completely unguided (`η = 1`)
forager (Section III). -/
def blindForagerEncounterRate (p : ForagerParams) : ℝ :=
  2 * p.v * p.r / (eqResourceSpacing p) ^ 2

/-- Minimal viability `V(0) = E₁[T] = (s₀ / μ) / (1 - v / v^⋆)` for a blind/diffusive forager
starting with initial fuel `s₀` (Section III, Eq. (8)). -/
def blindForagerMinimalViability (p : ForagerParams) (s₀ : ℝ) : ℝ :=
  (s₀ / p.μ) / (1 - p.v / upperCriticalVelocity p)

/-- Definitional unfolding of `blindForagerMinimalViability`. -/
theorem blindForagerMinimalViability_def (p : ForagerParams) (s₀ : ℝ) :
    blindForagerMinimalViability p s₀ = (s₀ / p.μ) / (1 - p.v / upperCriticalVelocity p) := by
  unfold blindForagerMinimalViability
  rfl

private lemma upperCriticalVelocity_eq_formula (p : ForagerParams) :
    upperCriticalVelocity p = p.μ * (eqResourceSpacing p) ^ 2 / (2 * p.r * p.ε) := by
  have hharv := harvestRatio_singleResource_eq_div_upperCriticalVelocity p
  have hdens := eqResourceDensity_mul_spacing_sq p
  have hmul := congrArg (· * (eqResourceSpacing p) ^ 2) hharv
  have hcancel :
      eqResourceDensity p * (2 * p.r * p.v * (p.ε / p.μ)) * (eqResourceSpacing p) ^ 2 =
        2 * p.r * p.v * (p.ε / p.μ) := by
    calc
      eqResourceDensity p * (2 * p.r * p.v * (p.ε / p.μ)) * (eqResourceSpacing p) ^ 2
          = (eqResourceDensity p * (eqResourceSpacing p) ^ 2) *
              (2 * p.r * p.v * (p.ε / p.μ)) := by ring
      _ = 2 * p.r * p.v * (p.ε / p.μ) := by rw [hdens, one_mul]
  rw [hcancel] at hmul
  have hv : p.v ≠ 0 := p.hv_pos.ne'
  have hr : p.r ≠ 0 := p.hr_pos.ne'
  have hε : p.ε ≠ 0 := p.hε_pos.ne'
  have hμ : p.μ ≠ 0 := p.hμ_pos.ne'
  have hvstar : upperCriticalVelocity p ≠ 0 := (upperCriticalVelocity_pos p).ne'
  have hℓ : (eqResourceSpacing p) ^ 2 ≠ 0 := (sq_pos_of_pos (eqResourceSpacing_pos p)).ne'
  field_simp at hmul ⊢
  linarith

/-- Fuel-balance characterization of `blindForagerMinimalViability` (Section III, Eq. (8)):
for `v ≠ v^⋆`, the expected lifetime `V` equals total expected fuel
`s₀ + ε * (2 v r / ℓ_Re²) * V` divided by metabolic rate `μ` if and only if
`V = (s₀ / μ) / (1 - v / v^⋆)`. -/
theorem blindForager_fuel_balance_iff (p : ForagerParams) (s₀ V : ℝ)
    (hv : p.v ≠ upperCriticalVelocity p) :
    V = (s₀ + p.ε * blindForagerEncounterRate p * V) / p.μ ↔
      V = blindForagerMinimalViability p s₀ := by
  have hμ : p.μ ≠ 0 := p.hμ_pos.ne'
  have hr : p.r ≠ 0 := p.hr_pos.ne'
  have hε : p.ε ≠ 0 := p.hε_pos.ne'
  have hℓ : eqResourceSpacing p ≠ 0 := (eqResourceSpacing_pos p).ne'
  have hvstar : upperCriticalVelocity p ≠ 0 := (upperCriticalVelocity_pos p).ne'
  have hsub : 1 - p.v / upperCriticalVelocity p ≠ 0 := by
    rw [sub_ne_zero]
    intro h1
    exact hv ((div_eq_one_iff_eq hvstar).mp h1.symm)
  unfold blindForagerEncounterRate blindForagerMinimalViability
  rw [upperCriticalVelocity_eq_formula p] at hsub ⊢
  have hden : p.μ * (eqResourceSpacing p) ^ 2 ≠ 0 := by positivity
  have hden2 : 2 * p.r * p.ε ≠ 0 := by positivity
  have hpoly :
      (V * (p.μ * (eqResourceSpacing p) ^ 2 - p.ε * (2 * p.v * p.r)) =
        s₀ * (eqResourceSpacing p) ^ 2) ↔
      (V = (s₀ / p.μ) /
        (1 - p.v / (p.μ * (eqResourceSpacing p) ^ 2 / (2 * p.r * p.ε)))) := by
    rw [eq_div_iff hsub]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h
  have hbal :
      (V = (s₀ + p.ε * (2 * p.v * p.r / (eqResourceSpacing p) ^ 2) * V) / p.μ) ↔
      (V * (p.μ * (eqResourceSpacing p) ^ 2 - p.ε * (2 * p.v * p.r)) =
        s₀ * (eqResourceSpacing p) ^ 2) := by
    rw [eq_div_iff hμ]
    constructor <;> intro h <;> field_simp at h ⊢ <;> linear_combination h
  exact hbal.trans hpoly

/-- As the agent speed `v` approaches the upper critical velocity `v^⋆` from below, the blind
forager minimal viability diverges to `+∞` (immortality limit, Section III). -/
theorem tendsto_blindForagerMinimalViability_nhdsLT (p : ForagerParams) {s₀ : ℝ} (hs₀ : 0 < s₀) :
    Filter.Tendsto (fun v : ℝ ↦ (s₀ / p.μ) / (1 - v / upperCriticalVelocity p))
      (nhdsWithin (upperCriticalVelocity p) (Set.Iio (upperCriticalVelocity p)))
      Filter.atTop := by
  set vStar := upperCriticalVelocity p
  have hvStar : 0 < vStar := upperCriticalVelocity_pos p
  have hfuel : 0 < s₀ / p.μ := div_pos hs₀ p.hμ_pos
  have hsub_tendsto :
      Filter.Tendsto (fun v : ℝ ↦ 1 - v / vStar)
        (nhdsWithin vStar (Set.Iio vStar)) (nhdsWithin 0 (Set.Ioi 0)) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun v : ℝ ↦ 1 - v / vStar) vStar :=
        continuousAt_const.sub (continuousAt_id.div_const vStar)
      have h0 : 1 - vStar / vStar = 0 := by rw [div_self hvStar.ne', sub_self]
      rw [← h0]
      exact hcont.continuousWithinAt
    · filter_upwards [self_mem_nhdsWithin] with v hv
      change v < vStar at hv
      change 0 < 1 - v / vStar
      rw [sub_pos, div_lt_one hvStar]
      exact hv
  have hinv_tendsto :
      Filter.Tendsto (fun v : ℝ ↦ (1 - v / vStar)⁻¹)
        (nhdsWithin vStar (Set.Iio vStar)) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsub_tendsto
  simpa [div_eq_mul_inv] using hinv_tendsto.const_mul_atTop hfuel

end Papers.arxiv_2304_03286
