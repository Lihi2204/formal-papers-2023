module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ertugrul Basar, "Kirchhoff Meets Johnson:
   In Pursuit of Unconditionally Secure Communication", arXiv:2312.02042 (v1),
   https://arxiv.org/abs/2312.02042, DOI: https://doi.org/10.1002/eng2.12958. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02042.KLJNCircuit

import PaperLib.Probability.Concentration.SubGamma
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# KLJN Threshold Detection, Exponential BEP Decay, and Voltage-Current Duality

Formalization under standard Lean axioms of statistical threshold detection, sample-variance
concentration, bit error probability (BEP) decay, and voltage-current duality for the
Kirchhoff-Law-Johnson-Noise (KLJN) key exchange scheme:

1. **Nyquist Sampling and Bit-Rate Trade-Off**: Maximum uncorrelated Nyquist sample count
   $N = 2 T_b \Delta f$ per bit duration $T_b$ and noise bandwidth $\Delta f$, bit rate
   $R_b = 1 / T_b$, product identity $N R_b = 2 \Delta f$, and strict inverse monotonicity
   between Nyquist sample count and bit rate.
2. **Sample Variance Estimator**: Unbiased estimator
   $\hat{\sigma}^2 = \frac{1}{N} \sum_{k=1}^N X_k^2$ for zero-mean i.i.d. Gaussian wire voltage
   samples $X_k \sim \mathcal{N}(0, \sigma^2)$, exact expectation $\mathbb{E}[\hat{\sigma}^2] =
   \sigma^2$, exact variance $\mathrm{Var}(\hat{\sigma}^2) = 2 \sigma^4 / N$, and Chebyshev tail
   bound.
3. **Sub-Gamma Exponential Concentration**: Exact two-sided and one-sided exponential tail
   bounds for $\hat{\sigma}^2$ via chi-squared sub-gamma cumulant bounds:
   $\mathbb{P}(|\hat{\sigma}^2 - \sigma^2| \ge \varepsilon) \le
   2 \exp\!\left(-\frac{N \varepsilon^2}{4 \sigma^2 (\sigma^2 + \varepsilon)}\right)$ and
   explicit upper-tail and lower-tail rates for threshold crossings.
4. **Threshold Detector and Exponential BEP Decay**: Two-threshold detector
   $\sigma_{00}^2 < \gamma_1 < \sigma_{01}^2 = \sigma_{10}^2 < \gamma_2 < \sigma_{11}^2$,
   exact noiseless recovery, explicit positive exponential decay rate $r > 0$, and total BEP bound
   $P_b \le 2 \exp(-r N)$ for all priors and sample counts $N \ge 1$.
5. **Dominant $00 \leftrightarrow 01/10$ Error Proximity and Current-Sample Duality**: Proof
   that both the additive variance gap and multiplicative variance ratio between $00$ and $01/10$
   are strictly smaller than between $01/10$ and $11$ (with exact gap ratio $1 / \alpha$), exact
   order reversal of loop current variances
   $\sigma_{i,11}^2 < \sigma_{i,01}^2 = \sigma_{i,10}^2 < \sigma_{i,00}^2$, exact variance-ratio
   duality between current and voltage samples, and concrete verification on
   `roomTempKLJNCircuit`.

## Main declarations

* `nyquistSampleCount`, `bitRate`, `nyquistSampleCount_mul_bitRate`,
  `nyquistSampleCount_strictMonoOn`, `bitRate_strictAntiOn`,
  `nyquistSampleCount_lt_iff_bitRate_lt`: Nyquist sampling count and bit-rate trade-off.
* `sampleVariance`, `integral_sampleVariance`, `variance_sampleVariance`,
  `chebyshev_sampleVariance`: sample variance estimator, unbiasedness, exact fourth-moment
  variance, and Chebyshev concentration.
* `measureReal_sampleVariance_sub_ge_le`, `measureReal_sampleVariance_ge_le`,
  `measureReal_sampleVariance_le_le`: exact two-sided and one-sided exponential tail bounds for
  Gaussian sample variance.
* `KLJNThresholds`, `KLJNCircuit.midpointThresholds`, `kljnThresholdDetect`,
  `kljnThresholdDetect_noiseless`, `kljnDecayRate`, `kljnDecayRate_pos`,
  `kljnDecayRate_midpointThresholds`, `kljn_bep_exponential_decay`,
  `exists_kljnWireVoltage_iid_samples`: two-threshold KLJN detector, noiseless decoding, positive
  exponential BEP decay rate, and Kirchhoff sample realization.
* `wireVoltageVar_gap_ratio_eq`, `wireVoltageVar_gap_lower_lt_upper`,
  `wireVoltageVar_ratio_upper_eq`, `wireVoltageVar_ratio_lower_lt_upper`,
  `wireCurrentVar_strict_anti_order`, `wireCurrentVar_ratio_duality`,
  `wireCurrentVar_ratio_upper_lt_lower`, `roomTempKLJNThresholds`,
  `roomTempKLJNThresholds_decayRate_eq`, `roomTempKLJNThresholds_bep_decay`,
  `roomTempKLJNThresholds_witness`: $00 \leftrightarrow 01/10$ error-proximity dominance,
  voltage-current variance duality, and room-temperature witness.

## Source correspondence

* `arXiv:2312.02042v1`, Section III.C (*Conquering the Noise: KLJN Detection*, lines 273–296) and
  Figure 2 (`Thresholds.pdf`).

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

namespace Papers.arxiv_2312_02042

section NyquistRateTradeoff

/-- Maximum number of uncorrelated Nyquist noise samples $N = 2 T_b \Delta f$ taken during bit
duration $T_b$ across noise bandwidth $\Delta f$. -/
def nyquistSampleCount (bitDuration bandwidth : ℝ) : ℝ :=
  2 * bitDuration * bandwidth

/-- Definitional unfolding of `nyquistSampleCount`. -/
lemma nyquistSampleCount_def (bitDuration bandwidth : ℝ) :
    nyquistSampleCount bitDuration bandwidth = 2 * bitDuration * bandwidth := rfl

/-- Zero bit duration yields zero Nyquist samples. -/
@[simp, grind =]
lemma nyquistSampleCount_zero_left (bandwidth : ℝ) :
    nyquistSampleCount 0 bandwidth = 0 := by
  simp [nyquistSampleCount_def]

/-- Zero noise bandwidth yields zero Nyquist samples. -/
@[simp, grind =]
lemma nyquistSampleCount_zero_right (bitDuration : ℝ) :
    nyquistSampleCount bitDuration 0 = 0 := by
  simp [nyquistSampleCount_def]

/-- Positivity of `nyquistSampleCount` for positive bit duration and positive bandwidth. -/
lemma nyquistSampleCount_pos {bitDuration bandwidth : ℝ}
    (hTb : 0 < bitDuration) (hB : 0 < bandwidth) :
    0 < nyquistSampleCount bitDuration bandwidth := by
  rw [nyquistSampleCount_def]
  positivity

/-- KLJN bit rate $R_b = 1 / T_b$ for bit duration $T_b$. -/
noncomputable def bitRate (bitDuration : ℝ) : ℝ :=
  1 / bitDuration

/-- Definitional unfolding of `bitRate`. -/
lemma bitRate_def (bitDuration : ℝ) : bitRate bitDuration = 1 / bitDuration := rfl

/-- Totalized bit rate at zero bit duration. -/
@[simp, grind =]
lemma bitRate_zero : bitRate 0 = 0 := by
  simp [bitRate_def]

/-- Unit bit duration gives unit bit rate. -/
@[simp, grind =]
lemma bitRate_one : bitRate 1 = 1 := by
  simp [bitRate_def]

/-- Positivity of `bitRate` for positive bit duration. -/
lemma bitRate_pos {bitDuration : ℝ} (hTb : 0 < bitDuration) :
    0 < bitRate bitDuration := by
  rw [bitRate_def]
  exact one_div_pos.mpr hTb

/-- Product identity $N R_b = 2 \Delta f$ relating Nyquist sample count and bit rate. -/
theorem nyquistSampleCount_mul_bitRate {bitDuration : ℝ} (hTb : bitDuration ≠ 0)
    (bandwidth : ℝ) :
    nyquistSampleCount bitDuration bandwidth * bitRate bitDuration = 2 * bandwidth := by
  rw [nyquistSampleCount_def, bitRate_def]
  field_simp

/-- For fixed positive bandwidth $\Delta f > 0$, increasing the bit duration $T_b > 0$ strictly
increases the uncorrelated Nyquist sample count $N = 2 T_b \Delta f$. -/
theorem nyquistSampleCount_strictMonoOn {bandwidth : ℝ} (hB : 0 < bandwidth) :
    StrictMonoOn (fun bitDuration ↦ nyquistSampleCount bitDuration bandwidth) (Set.Ioi 0) := by
  intro t₁ _ t₂ _ hlt
  dsimp only
  rw [nyquistSampleCount_def, nyquistSampleCount_def]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hlt two_pos) hB

/-- Increasing the bit duration $T_b > 0$ strictly decreases the bit rate $R_b = 1 / T_b$. -/
theorem bitRate_strictAntiOn : StrictAntiOn bitRate (Set.Ioi 0) := by
  intro t₁ ht₁ t₂ _ hlt
  rw [bitRate_def, bitRate_def]
  exact one_div_lt_one_div_of_lt ht₁ hlt

/-- Fundamental BER-versus-data-rate trade-off: for fixed positive bandwidth $\Delta f > 0$ and
positive bit durations $T_{b,1}, T_{b,2} > 0$, achieving a larger uncorrelated Nyquist sample
count $N_1 < N_2$ is equivalent to operating at a strictly lower bit rate $R_{b,2} < R_{b,1}$. -/
theorem nyquistSampleCount_lt_iff_bitRate_lt {bandwidth Tb₁ Tb₂ : ℝ} (hB : 0 < bandwidth)
    (h1 : 0 < Tb₁) (h2 : 0 < Tb₂) :
    nyquistSampleCount Tb₁ bandwidth < nyquistSampleCount Tb₂ bandwidth ↔
      bitRate Tb₂ < bitRate Tb₁ := by
  have hN : nyquistSampleCount Tb₁ bandwidth < nyquistSampleCount Tb₂ bandwidth ↔ Tb₁ < Tb₂ :=
    (nyquistSampleCount_strictMonoOn hB).lt_iff_lt h1 h2
  have hR : bitRate Tb₂ < bitRate Tb₁ ↔ Tb₁ < Tb₂ := by
    rw [bitRate_def, bitRate_def, one_div_lt_one_div h2 h1]
  exact hN.trans hR.symm

end NyquistRateTradeoff

section SampleVariance

/-- Sample variance estimator $\hat{\sigma}^2 = \frac{1}{N} \sum_{k=0}^{N-1} X_k^2$ for $N$
zero-mean noise samples. -/
noncomputable def sampleVariance {Ω : Type*} (N : ℕ) (X : Fin N → Ω → ℝ) (ω : Ω) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω ^ 2

/-- Definitional unfolding of `sampleVariance`. -/
lemma sampleVariance_def {Ω : Type*} (N : ℕ) (X : Fin N → Ω → ℝ) (ω : Ω) :
    sampleVariance N X ω = (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω ^ 2 := rfl

/-- Sample variance of an empty sample family vanishes. -/
@[simp, grind =]
lemma sampleVariance_zero {Ω : Type*} (X : Fin 0 → Ω → ℝ) (ω : Ω) :
    sampleVariance 0 X ω = 0 := by
  simp [sampleVariance_def]

/-- Nonnegativity of the sample variance estimator. -/
lemma sampleVariance_nonneg {Ω : Type*} (N : ℕ) (X : Fin N → Ω → ℝ) (ω : Ω) :
    0 ≤ sampleVariance N X ω := by
  rw [sampleVariance_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun k _ ↦ sq_nonneg (X k ω))

/-- Measurability of `sampleVariance N X` when each sample `X k` is measurable. -/
lemma measurable_sampleVariance {Ω : Type*} [MeasurableSpace Ω] {N : ℕ} {X : Fin N → Ω → ℝ}
    (hX : ∀ k, Measurable (X k)) :
    Measurable (sampleVariance N X) := by
  change Measurable (fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω ^ 2)
  fun_prop

/-- A.e.-measurability of `sampleVariance N X` when each sample `X k` is a.e.-measurable. -/
lemma aemeasurable_sampleVariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N : ℕ}
    {X : Fin N → Ω → ℝ} (hX : ∀ k, AEMeasurable (X k) P) :
    AEMeasurable (sampleVariance N X) P := by
  change AEMeasurable (fun ω ↦ (N : ℝ)⁻¹ * ∑ k : Fin N, X k ω ^ 2) P
  exact aemeasurable_const.mul
    (Finset.aemeasurable_fun_sum Finset.univ fun k _ ↦ (hX k).pow_const 2)

private lemma integrable_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℝ≥0} {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P) :
    Integrable (fun ω ↦ Y ω ^ 2) P := by
  have hmem : MemLp (id : ℝ → ℝ) 2 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' (μ := 0) (v := v) 2 ENNReal.ofNat_ne_top
  have hmap : Integrable (fun x : ℝ ↦ x ^ 2) (P.map Y) := by
    rw [hY.map_eq]
    exact hmem.integrable_sq
  exact (integrable_map_measure (by fun_prop) hY.aemeasurable).mp hmap

private lemma integral_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℝ≥0} {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P) :
    ∫ ω, Y ω ^ 2 ∂P = (v : ℝ) := by
  rw [← integral_map (f := fun x : ℝ ↦ x ^ 2) hY.aemeasurable (by fun_prop), hY.map_eq,
    TauCeti.Probability.integral_sq_gaussianReal]
  ring

private lemma memLp_sq_two_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℝ≥0} {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P) :
    MemLp (fun ω ↦ Y ω ^ 2) 2 P := by
  have hmem4 : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 v) :=
    memLp_id_gaussianReal' (μ := 0) (v := v) 4 ENNReal.ofNat_ne_top
  have hint4 : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (gaussianReal 0 v) := by
    have hpow := hmem4.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)
    refine hpow.congr (.of_forall fun x ↦ ?_)
    simp only [id_eq, Real.norm_eq_abs]
    rw [show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]
  have hmap : Integrable (fun x : ℝ ↦ (x ^ 2) ^ 2) (P.map Y) := by
    rw [hY.map_eq]
    exact hint4
  have hintP : Integrable (fun ω ↦ (Y ω ^ 2) ^ 2) P :=
    (integrable_map_measure (by fun_prop) hY.aemeasurable).mp hmap
  exact (memLp_two_iff_integrable_sq (hY.aemeasurable.pow_const 2).aestronglyMeasurable).2 hintP

private lemma variance_sq_of_hasLaw_gaussianReal {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℝ≥0} {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P) :
    Var[fun ω ↦ Y ω ^ 2; P] = 2 * (v : ℝ) ^ 2 := by
  have : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hmem : MemLp (fun ω ↦ Y ω ^ 2) 2 P := memLp_sq_two_of_hasLaw_gaussianReal hY
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  have h4 : ∫ ω, (Y ω ^ 2) ^ 2 ∂P = 3 * (v : ℝ) ^ 2 := by
    rw [← integral_map (f := fun x : ℝ ↦ (x ^ 2) ^ 2) hY.aemeasurable (by fun_prop), hY.map_eq]
    have hcm := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal 0 v 2
    simp only [centralMoment, Pi.sub_apply, Pi.pow_apply, id_eq, integral_id_gaussianReal,
      sub_zero] at hcm
    have hdf : Nat.doubleFactorial (2 * 2 - 1) = 3 := by norm_num [Nat.doubleFactorial]
    have h4' : ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl]
      simpa only [hdf, Nat.cast_ofNat, mul_comm] using hcm
    simpa only [show ∀ x : ℝ, (x ^ 2) ^ 2 = x ^ 4 by intro x; ring] using h4'
  have h2 : ∫ ω, Y ω ^ 2 ∂P = (v : ℝ) := integral_sq_of_hasLaw_gaussianReal hY
  rw [h4, h2]
  ring

/-- Unbiasedness of the sample variance estimator: for $N \ge 1$ and $X_k \sim \mathcal{N}(0, v)$,
$\mathbb{E}[\hat{\sigma}^2] = v$. -/
theorem integral_sampleVariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0} {X : Fin N → Ω → ℝ}
    (hX : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) :
    ∫ ω, sampleVariance N X ω ∂P = (v : ℝ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [sampleVariance_def]
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun k _ ↦ integrable_sq_of_hasLaw_gaussianReal (hX k))]
  simp_rw [integral_sq_of_hasLaw_gaussianReal (hX _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Exact variance of the sample variance estimator: for $N \ge 1$ mutually independent samples
$X_k \sim \mathcal{N}(0, v)$, $\mathrm{Var}(\hat{\sigma}^2) = 2 v^2 / N$. -/
theorem variance_sampleVariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0} {X : Fin N → Ω → ℝ}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) :
    Var[sampleVariance N X; P] = 2 * (v : ℝ) ^ 2 / N := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hfun : sampleVariance N X =
      fun ω ↦ (N : ℝ)⁻¹ * (∑ k : Fin N, fun ω' ↦ X k ω' ^ 2) ω := by
    ext ω
    simp [sampleVariance_def]
  rw [hfun, variance_const_mul]
  have hind_sq : Pairwise fun i j : Fin N ↦
      (fun ω ↦ X i ω ^ 2) ⟂ᵢ[P] (fun ω ↦ X j ω ^ 2) := by
    intro i j hij
    exact (hind.indepFun hij).comp (measurable_id.pow_const 2) (measurable_id.pow_const 2)
  rw [IndepFun.variance_sum (fun k _ ↦ memLp_sq_two_of_hasLaw_gaussianReal (hX k))
    (fun i _ j _ hij ↦ hind_sq hij)]
  simp_rw [variance_sq_of_hasLaw_gaussianReal (hX _), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- Chebyshev polynomial concentration bound for the Gaussian sample variance estimator: for
$N \ge 1$ and $\varepsilon > 0$,
$\mathbb{P}(|\hat{\sigma}^2 - v| \ge \varepsilon) \le 2 v^2 / (N \varepsilon^2)$. -/
theorem chebyshev_sampleVariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0} {ε : ℝ} (hε : 0 < ε) {X : Fin N → Ω → ℝ}
    (hind : iIndepFun X P) (hX : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) :
    P.real {ω | ε ≤ |sampleVariance N X ω - (v : ℝ)|} ≤ 2 * (v : ℝ) ^ 2 / (N * ε ^ 2) := by
  have : IsProbabilityMeasure P := (hX ⟨0, hN⟩).isProbabilityMeasure
  have hmem_sum : MemLp (fun ω ↦ ∑ k : Fin N, X k ω ^ 2) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ memLp_sq_two_of_hasLaw_gaussianReal (hX k)
  have hfun : sampleVariance N X = (N : ℝ)⁻¹ • fun ω ↦ ∑ k : Fin N, X k ω ^ 2 := by
    ext ω
    simp [sampleVariance_def, smul_eq_mul]
  have hmem : MemLp (sampleVariance N X) 2 P := by
    rw [hfun]
    exact hmem_sum.const_smul (N : ℝ)⁻¹
  have hcheb := meas_ge_le_variance_div_sq hmem hε
  rw [integral_sampleVariance hN hX, variance_sampleVariance hN hind hX] at hcheb
  have hle : P.real {ω | ε ≤ |sampleVariance N X ω - (v : ℝ)|} ≤
      2 * (v : ℝ) ^ 2 / (N : ℝ) / ε ^ 2 :=
    ENNReal.toReal_le_of_le_ofReal (by positivity) hcheb
  rwa [div_div] at hle

end SampleVariance

section ExponentialTailBounds

private lemma hasLaw_stdNormal_of_pos {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {v : ℝ≥0} (hv : 0 < v) {Y : Ω → ℝ} (hY : HasLaw Y (gaussianReal 0 v) P) :
    HasLaw (fun ω ↦ (√(v : ℝ))⁻¹ * Y ω) (gaussianReal 0 1) P := by
  have hv_pos : (0 : ℝ) < v := hv
  have hmul := gaussianReal_const_mul hY (√(v : ℝ))⁻¹
  have hmean : (√(v : ℝ))⁻¹ * 0 = 0 := mul_zero _
  have hvar : NNReal.mk ((√(v : ℝ))⁻¹ ^ 2) (sq_nonneg _) * v = 1 := by
    ext
    push_cast
    rw [inv_pow, Real.sq_sqrt hv_pos.le, inv_mul_cancel₀ hv_pos.ne']
  rwa [hmean, hvar] at hmul

/-- Two-sided sub-gamma exponential tail bound for the Gaussian sample variance estimator: for
$N \ge 1$, $v > 0$, $\varepsilon \ge 0$, and $N$ i.i.d. $\mathcal{N}(0, v)$ samples $X_k$,
$\mathbb{P}(|\hat{\sigma}^2 - v| \ge \varepsilon) \le
2 \exp\!\left(-\frac{N \varepsilon^2}{4 v (v + \varepsilon)}\right)$. -/
theorem measureReal_sampleVariance_sub_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0} (hv : 0 < v) {ε : ℝ} (hε : 0 ≤ ε)
    {X : Fin N → Ω → ℝ} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) :
    P.real {ω | ε ≤ |sampleVariance N X ω - (v : ℝ)|} ≤
      2 * Real.exp (-(N : ℝ) * ε ^ 2 / (4 * (v : ℝ) * ((v : ℝ) + ε))) := by
  have : IsProbabilityMeasure P := (hX ⟨0, hN⟩).isProbabilityMeasure
  have hv_pos : (0 : ℝ) < v := hv
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let Z : Fin N → Ω → ℝ := fun k ω ↦ (√(v : ℝ))⁻¹ * X k ω
  have hZ_law : ∀ k, HasLaw (Z k) (gaussianReal 0 1) P := fun k ↦ hasLaw_stdNormal_of_pos hv (hX k)
  have hZ_ind : iIndepFun Z P :=
    hind.comp (fun _ x ↦ (√(v : ℝ))⁻¹ * x) (fun _ ↦ by fun_prop)
  have hS_law : HasLaw (fun ω ↦ ∑ k : Fin N, Z k ω ^ 2)
      (TauCeti.Probability.chiSquaredMeasure N) P := by
    simpa only [Fintype.card_fin] using
      TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hZ_ind hZ_law
  have hS_sub : HasTwoSidedSubGammaMGF (fun ω ↦ (∑ k : Fin N, Z k ω ^ 2) - (N : ℝ))
      (2 * (N : ℝ≥0)) 2 P :=
    HasTwoSidedSubGammaMGF.of_map (X := fun x : ℝ ↦ x - (N : ℝ)) hS_law.aemeasurable
      (hS_law.map_eq ▸ hasTwoSidedSubGammaMGF_sub_chiSquaredMeasure (N : ℝ≥0))
  have hscaled := hS_sub.const_mul ((v : ℝ) / (N : ℝ))
  have hcongr : (fun ω ↦ ((v : ℝ) / (N : ℝ)) * ((∑ k : Fin N, Z k ω ^ 2) - (N : ℝ))) =ᵐ[P]
      fun ω ↦ sampleVariance N X ω - (v : ℝ) := by
    refine .of_forall fun ω ↦ ?_
    simp only [Z, sampleVariance_def, mul_pow, inv_pow, Real.sq_sqrt hv_pos.le, ← Finset.mul_sum]
    field_simp
  have hsv_sub : HasTwoSidedSubGammaMGF (fun ω ↦ sampleVariance N X ω - (v : ℝ))
      (‖(v : ℝ) / (N : ℝ)‖₊ ^ 2 * (2 * (N : ℝ≥0))) (‖(v : ℝ) / (N : ℝ)‖₊ * 2) P :=
    hscaled.congr hcongr
  have htail := hsv_sub.measureReal_abs_ge_le hε
  have hnorm : (‖(v : ℝ) / (N : ℝ)‖₊ : ℝ) = (v : ℝ) / (N : ℝ) := by
    rw [coe_nnNorm, Real.norm_of_nonneg (by positivity)]
  have hexp_eq : -ε ^ 2 / (2 * (((‖(v : ℝ) / (N : ℝ)‖₊ ^ 2 * (2 * (N : ℝ≥0)) : ℝ≥0) : ℝ) +
      ((‖(v : ℝ) / (N : ℝ)‖₊ * 2 : ℝ≥0) : ℝ) * ε)) =
      -(N : ℝ) * ε ^ 2 / (4 * (v : ℝ) * ((v : ℝ) + ε)) := by
    push_cast [hnorm]
    have hden : 4 * (v : ℝ) * ((v : ℝ) + ε) ≠ 0 := by positivity
    field_simp
    ring
  rwa [hexp_eq] at htail

/-- Positivity of the upper-tail exponential decay rate `(γ - v) ^ 2 / (4 * v * γ)` whenever
`0 < v < γ`. -/
lemma upperTailDecayRate_pos {v γ : ℝ} (hv : 0 < v) (hγ : v < γ) :
    0 < (γ - v) ^ 2 / (4 * v * γ) := by
  have hγ_pos : 0 < γ := hv.trans hγ
  have hdiff : 0 < γ - v := sub_pos.mpr hγ
  positivity

/-- Positivity of the lower-tail exponential decay rate `(v - γ) ^ 2 / (4 * v * (2 * v - γ))`
whenever `0 < v` and `γ < v`. -/
lemma lowerTailDecayRate_pos {v γ : ℝ} (hv : 0 < v) (hγ : γ < v) :
    0 < (v - γ) ^ 2 / (4 * v * (2 * v - γ)) := by
  have hdiff : 0 < v - γ := sub_pos.mpr hγ
  have h2v : 0 < 2 * v - γ := by linarith
  positivity

/-- Upper-tail exponential decay bound for Gaussian sample variance: for $N \ge 1$ and
$0 < v < \gamma$,
$\mathbb{P}(\hat{\sigma}^2 \ge \gamma) \le
2 \exp\!\left(-\frac{N (\gamma - v)^2}{4 v \gamma}\right)$. -/
theorem measureReal_sampleVariance_ge_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0} (hv : 0 < v) {γ : ℝ} (hγ : (v : ℝ) < γ)
    {X : Fin N → Ω → ℝ} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) :
    P.real {ω | γ ≤ sampleVariance N X ω} ≤
      2 * Real.exp (-(N : ℝ) * (γ - (v : ℝ)) ^ 2 / (4 * (v : ℝ) * γ)) := by
  have : IsProbabilityMeasure P := (hX ⟨0, hN⟩).isProbabilityMeasure
  have hε : 0 ≤ γ - (v : ℝ) := sub_nonneg.mpr hγ.le
  have hsub : {ω | γ ≤ sampleVariance N X ω} ⊆
      {ω | γ - (v : ℝ) ≤ |sampleVariance N X ω - (v : ℝ)|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    exact (sub_le_sub_right hω (v : ℝ)).trans (le_abs_self _)
  have htail := measureReal_sampleVariance_sub_ge_le hN hv hε hind hX
  have hadj : (v : ℝ) + (γ - (v : ℝ)) = γ := by ring
  rw [hadj] at htail
  exact (measureReal_mono hsub).trans htail

/-- Lower-tail exponential decay bound for Gaussian sample variance: for $N \ge 1$, $v > 0$, and
$\gamma < v$,
$\mathbb{P}(\hat{\sigma}^2 \le \gamma) \le
2 \exp\!\left(-\frac{N (v - \gamma)^2}{4 v (2 v - \gamma)}\right)$. -/
theorem measureReal_sampleVariance_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) {v : ℝ≥0} (hv : 0 < v) {γ : ℝ} (hγ : γ < (v : ℝ))
    {X : Fin N → Ω → ℝ} (hind : iIndepFun X P)
    (hX : ∀ k, HasLaw (X k) (gaussianReal 0 v) P) :
    P.real {ω | sampleVariance N X ω ≤ γ} ≤
      2 * Real.exp (-(N : ℝ) * ((v : ℝ) - γ) ^ 2 / (4 * (v : ℝ) * (2 * (v : ℝ) - γ))) := by
  have : IsProbabilityMeasure P := (hX ⟨0, hN⟩).isProbabilityMeasure
  have hε : 0 ≤ (v : ℝ) - γ := sub_nonneg.mpr hγ.le
  have hsub : {ω | sampleVariance N X ω ≤ γ} ⊆
      {ω | (v : ℝ) - γ ≤ |sampleVariance N X ω - (v : ℝ)|} := fun ω hω ↦ by
    simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [abs_sub_comm]
    exact (sub_le_sub_left hω (v : ℝ)).trans (le_abs_self _)
  have htail := measureReal_sampleVariance_sub_ge_le hN hv hε hind hX
  have hadj : (v : ℝ) + ((v : ℝ) - γ) = 2 * (v : ℝ) - γ := by ring
  rw [hadj] at htail
  exact (measureReal_mono hsub).trans htail

end ExponentialTailBounds

section ThresholdDetector

/-- Pair of threshold values $(\gamma_1, \gamma_2)$ separating the three KLJN wire voltage
noise variance levels $\sigma_{00}^2 < \gamma_1 < \sigma_{01}^2 = \sigma_{10}^2 < \gamma_2 <
\sigma_{11}^2$. -/
@[ext]
structure KLJNThresholds (c : KLJNCircuit) where
  /-- Lower decision threshold $\gamma_1$ between $\sigma_{00}^2$ and $\sigma_{01}^2$. -/
  gamma1 : ℝ
  /-- Upper decision threshold $\gamma_2$ between $\sigma_{01}^2$ and $\sigma_{11}^2$. -/
  gamma2 : ℝ
  /-- Strict ordering $\sigma_{00}^2 < \gamma_1$. -/
  lt_gamma1 : c.wireVoltageVar false false < gamma1
  /-- Strict ordering $\gamma_1 < \sigma_{01}^2$. -/
  gamma1_lt : gamma1 < c.wireVoltageVar false true
  /-- Strict ordering $\sigma_{01}^2 < \gamma_2$. -/
  lt_gamma2 : c.wireVoltageVar false true < gamma2
  /-- Strict ordering $\gamma_2 < \sigma_{11}^2$. -/
  gamma2_lt : gamma2 < c.wireVoltageVar true true

namespace KLJNThresholds

/-- Positivity of the lower decision threshold $\gamma_1 > 0$. -/
lemma gamma1_pos {c : KLJNCircuit} (th : KLJNThresholds c) : 0 < th.gamma1 :=
  (c.wireVoltageVar_pos false false).trans th.lt_gamma1

/-- Positivity of the upper decision threshold $\gamma_2 > 0$. -/
lemma gamma2_pos {c : KLJNCircuit} (th : KLJNThresholds c) : 0 < th.gamma2 :=
  (c.wireVoltageVar_pos false true).trans th.lt_gamma2

/-- Strict ordering $\gamma_1 < \gamma_2$ between the two KLJN thresholds. -/
lemma gamma1_lt_gamma2 {c : KLJNCircuit} (th : KLJNThresholds c) : th.gamma1 < th.gamma2 :=
  th.gamma1_lt.trans th.lt_gamma2

/-- Upper decision threshold strictly exceeds the `10` wire voltage variance $\sigma_{10}^2$. -/
lemma true_false_lt_gamma2 {c : KLJNCircuit} (th : KLJNThresholds c) :
    c.wireVoltageVar true false < th.gamma2 := by
  rw [c.wireVoltageVar_comm]
  exact th.lt_gamma2

end KLJNThresholds

namespace KLJNCircuit

/-- Canonical arithmetic-midpoint thresholds
$\gamma_1 = (\sigma_{00}^2 + \sigma_{01}^2) / 2$ and
$\gamma_2 = (\sigma_{01}^2 + \sigma_{11}^2) / 2$ for a KLJN circuit `c`. -/
noncomputable def midpointThresholds (c : KLJNCircuit) : KLJNThresholds c where
  gamma1 := (c.wireVoltageVar false false + c.wireVoltageVar false true) / 2
  gamma2 := (c.wireVoltageVar false true + c.wireVoltageVar true true) / 2
  lt_gamma1 := by linarith [c.wireVoltageVar_strict_order.1]
  gamma1_lt := by linarith [c.wireVoltageVar_strict_order.1]
  lt_gamma2 := by linarith [c.wireVoltageVar_strict_order.2.1, c.wireVoltageVar_strict_order.2.2]
  gamma2_lt := by linarith [c.wireVoltageVar_strict_order.2.1, c.wireVoltageVar_strict_order.2.2]

/-- Lower midpoint threshold value. -/
@[simp, grind =]
lemma midpointThresholds_gamma1 (c : KLJNCircuit) :
    c.midpointThresholds.gamma1 =
      (c.wireVoltageVar false false + c.wireVoltageVar false true) / 2 := rfl

/-- Upper midpoint threshold value. -/
@[simp, grind =]
lemma midpointThresholds_gamma2 (c : KLJNCircuit) :
    c.midpointThresholds.gamma2 =
      (c.wireVoltageVar false true + c.wireVoltageVar true true) / 2 := rfl

end KLJNCircuit

/-- Threshold-based KLJN partner-bit detector: given own bit `bSelf`, thresholds `th`, and
estimated wire voltage variance `σHat`, compares `σHat` against `th.gamma1` when `bSelf = false`
and against `th.gamma2` when `bSelf = true`. -/
noncomputable def kljnThresholdDetect (bSelf : Bool) {c : KLJNCircuit} (th : KLJNThresholds c)
    (σHat : ℝ) : Bool :=
  if bSelf then decide (th.gamma2 < σHat) else decide (th.gamma1 < σHat)

/-- Definitional unfolding of `kljnThresholdDetect`. -/
lemma kljnThresholdDetect_def (bSelf : Bool) {c : KLJNCircuit} (th : KLJNThresholds c)
    (σHat : ℝ) :
    kljnThresholdDetect bSelf th σHat =
      if bSelf then decide (th.gamma2 < σHat) else decide (th.gamma1 < σHat) := rfl

/-- Threshold detection when own bit is `false` tests `th.gamma1 < σHat`. -/
@[simp, grind =]
lemma kljnThresholdDetect_false {c : KLJNCircuit} (th : KLJNThresholds c) (σHat : ℝ) :
    kljnThresholdDetect false th σHat = decide (th.gamma1 < σHat) := rfl

/-- Threshold detection when own bit is `true` tests `th.gamma2 < σHat`. -/
@[simp, grind =]
lemma kljnThresholdDetect_true {c : KLJNCircuit} (th : KLJNThresholds c) (σHat : ℝ) :
    kljnThresholdDetect true th σHat = decide (th.gamma2 < σHat) := rfl

/-- Exact noiseless partner-bit recovery: evaluating `kljnThresholdDetect` at the true wire
voltage variance `c.wireVoltageVar bA bB` recovers `bB` without error for all `bA, bB : Bool`. -/
theorem kljnThresholdDetect_noiseless {c : KLJNCircuit} (th : KLJNThresholds c)
    (bA bB : Bool) :
    kljnThresholdDetect bA th (c.wireVoltageVar bA bB) = bB := by
  cases bA <;> cases bB
  · simp [th.lt_gamma1.not_gt]
  · simp [th.gamma1_lt]
  · simp [th.true_false_lt_gamma2.not_gt]
  · simp [th.gamma2_lt]

/-- Explicit exponential BEP decay rate $r > 0$ for a KLJN circuit `c` and thresholds `th`,
given by the minimum of the four conditional sub-gamma Chernoff rates across `(00, 01, 10, 11)`. -/
noncomputable def kljnDecayRate (c : KLJNCircuit) (th : KLJNThresholds c) : ℝ :=
  min
    (min
      ((th.gamma1 - c.wireVoltageVar false false) ^ 2 /
        (4 * c.wireVoltageVar false false * th.gamma1))
      ((c.wireVoltageVar false true - th.gamma1) ^ 2 /
        (4 * c.wireVoltageVar false true * (2 * c.wireVoltageVar false true - th.gamma1))))
    (min
      ((th.gamma2 - c.wireVoltageVar true false) ^ 2 /
        (4 * c.wireVoltageVar true false * th.gamma2))
      ((c.wireVoltageVar true true - th.gamma2) ^ 2 /
        (4 * c.wireVoltageVar true true * (2 * c.wireVoltageVar true true - th.gamma2))))

/-- Definitional unfolding of `kljnDecayRate`. -/
lemma kljnDecayRate_def (c : KLJNCircuit) (th : KLJNThresholds c) :
    kljnDecayRate c th =
      min
        (min
          ((th.gamma1 - c.wireVoltageVar false false) ^ 2 /
            (4 * c.wireVoltageVar false false * th.gamma1))
          ((c.wireVoltageVar false true - th.gamma1) ^ 2 /
            (4 * c.wireVoltageVar false true * (2 * c.wireVoltageVar false true - th.gamma1))))
        (min
          ((th.gamma2 - c.wireVoltageVar true false) ^ 2 /
            (4 * c.wireVoltageVar true false * th.gamma2))
          ((c.wireVoltageVar true true - th.gamma2) ^ 2 /
            (4 * c.wireVoltageVar true true * (2 * c.wireVoltageVar true true - th.gamma2)))) :=
  rfl

/-- Strict positivity of the KLJN exponential BEP decay rate `kljnDecayRate c th > 0` for every
circuit `c` and valid threshold pair `th`. -/
theorem kljnDecayRate_pos (c : KLJNCircuit) (th : KLJNThresholds c) :
    0 < kljnDecayRate c th := by
  rw [kljnDecayRate_def]
  refine lt_min (lt_min ?_ ?_) (lt_min ?_ ?_)
  · exact upperTailDecayRate_pos (c.wireVoltageVar_pos false false) th.lt_gamma1
  · exact lowerTailDecayRate_pos (c.wireVoltageVar_pos false true) th.gamma1_lt
  · exact upperTailDecayRate_pos (c.wireVoltageVar_pos true false) th.true_false_lt_gamma2
  · exact lowerTailDecayRate_pos (c.wireVoltageVar_pos true true) th.gamma2_lt

/-- Closed-form exponential BEP decay rate for midpoint thresholds: for any KLJN circuit `c`,
`kljnDecayRate c c.midpointThresholds = (c.alpha - 1) ^ 2 / (16 * c.alpha * (5 * c.alpha - 1))`,
set by the dominant $01 \leftrightarrow 00$ lower-tail error event. -/
theorem kljnDecayRate_midpointThresholds (c : KLJNCircuit) :
    kljnDecayRate c c.midpointThresholds =
      (c.alpha - 1) ^ 2 / (16 * c.alpha * (5 * c.alpha - 1)) := by
  rw [kljnDecayRate_def]
  simp only [KLJNCircuit.midpointThresholds_gamma1, KLJNCircuit.midpointThresholds_gamma2,
    c.wireVoltageVar_false_false, (c.wireVoltageVar_mixed).1, (c.wireVoltageVar_mixed).2,
    c.wireVoltageVar_true_true]
  set S : ℝ := 4 * c.boltzmannK * c.temperature * c.resLow * c.bandwidth
  have hS : S ≠ 0 := by
    have hk := c.boltzmannK_pos
    have hT := c.temperature_pos
    have hrL := c.resLow_pos
    have hf := c.bandwidth_pos
    positivity
  have hα : 1 < c.alpha := c.one_lt_alpha
  have hα_pos : 0 < c.alpha := c.alpha_pos
  have h1a : 1 + c.alpha ≠ 0 := (add_pos zero_lt_one hα_pos).ne'
  have h13a : 1 + 3 * c.alpha ≠ 0 := by linarith
  have h5a1 : 5 * c.alpha - 1 ≠ 0 := by linarith
  have h3a : 3 + c.alpha ≠ 0 := by linarith
  have h3a1 : 3 * c.alpha + 1 ≠ 0 := by linarith
  have hg1 : (S / 2 + S * (c.alpha / (1 + c.alpha))) / 2 =
      S * (1 + 3 * c.alpha) / (4 * (1 + c.alpha)) := by
    field_simp
    ring
  have hg2 : (S * (c.alpha / (1 + c.alpha)) + S * (c.alpha / 2)) / 2 =
      S * c.alpha * (3 + c.alpha) / (4 * (1 + c.alpha)) := by
    field_simp
    ring
  have h00 :
      (S * (1 + 3 * c.alpha) / (4 * (1 + c.alpha)) - S / 2) ^ 2 /
          (4 * (S / 2) * (S * (1 + 3 * c.alpha) / (4 * (1 + c.alpha)))) =
        (c.alpha - 1) ^ 2 / (8 * (1 + c.alpha) * (1 + 3 * c.alpha)) := by
    field_simp
    ring
  have h01 :
      (S * (c.alpha / (1 + c.alpha)) - S * (1 + 3 * c.alpha) / (4 * (1 + c.alpha))) ^ 2 /
          (4 * (S * (c.alpha / (1 + c.alpha))) *
            (2 * (S * (c.alpha / (1 + c.alpha))) -
              S * (1 + 3 * c.alpha) / (4 * (1 + c.alpha)))) =
        (c.alpha - 1) ^ 2 / (16 * c.alpha * (5 * c.alpha - 1)) := by
    field_simp
    ring
  have h10 :
      (S * c.alpha * (3 + c.alpha) / (4 * (1 + c.alpha)) - S * (c.alpha / (1 + c.alpha))) ^ 2 /
          (4 * (S * (c.alpha / (1 + c.alpha))) *
            (S * c.alpha * (3 + c.alpha) / (4 * (1 + c.alpha)))) =
        (c.alpha - 1) ^ 2 / (16 * (3 + c.alpha)) := by
    field_simp
    ring
  have h11 :
      (S * (c.alpha / 2) - S * c.alpha * (3 + c.alpha) / (4 * (1 + c.alpha))) ^ 2 /
          (4 * (S * (c.alpha / 2)) *
            (2 * (S * (c.alpha / 2)) - S * c.alpha * (3 + c.alpha) / (4 * (1 + c.alpha)))) =
        (c.alpha - 1) ^ 2 / (8 * (1 + c.alpha) * (1 + 3 * c.alpha)) := by
    have hn11 : S * (c.alpha / 2) - S * c.alpha * (3 + c.alpha) / (4 * (1 + c.alpha)) =
        S * c.alpha * (c.alpha - 1) / (4 * (1 + c.alpha)) := by
      field_simp
      ring
    have hd11 : 2 * (S * (c.alpha / 2)) - S * c.alpha * (3 + c.alpha) / (4 * (1 + c.alpha)) =
        S * c.alpha * (1 + 3 * c.alpha) / (4 * (1 + c.alpha)) := by
      field_simp
      ring
    rw [hn11, hd11]
    field_simp
    ring
  have hS_eq00 : 4 * c.boltzmannK * c.temperature * (c.resLow / 2) * c.bandwidth = S / 2 := by
    dsimp [S]; ring
  have hS_eq01 : 4 * c.boltzmannK * c.temperature * c.resLow *
      (c.alpha / (1 + c.alpha)) * c.bandwidth = S * (c.alpha / (1 + c.alpha)) := by
    dsimp [S]; ring
  have hS_eq11 : 4 * c.boltzmannK * c.temperature * c.resLow * (c.alpha / 2) * c.bandwidth =
      S * (c.alpha / 2) := by
    dsimp [S]; ring
  rw [hS_eq00, hS_eq01, hS_eq11, hg1, hg2, h00, h01, h10, h11]
  set r00 := (c.alpha - 1) ^ 2 / (8 * (1 + c.alpha) * (1 + 3 * c.alpha))
  set r01 := (c.alpha - 1) ^ 2 / (16 * c.alpha * (5 * c.alpha - 1))
  set r10 := (c.alpha - 1) ^ 2 / (16 * (3 + c.alpha))
  have h01_le_00 : r01 ≤ r00 := by
    dsimp [r01, r00]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    nlinarith
  have h00_le_10 : r00 ≤ r10 := by
    dsimp [r00, r10]
    refine div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) ?_
    nlinarith
  rw [min_eq_right h01_le_00, min_eq_right h00_le_10, min_eq_left h01_le_00]

private lemma wireVoltageVarNN_pos (c : KLJNCircuit) (bA bB : Bool) :
    0 < c.wireVoltageVarNN bA bB := by
  rw [← NNReal.coe_pos, c.coe_wireVoltageVarNN]
  exact c.wireVoltageVar_pos bA bB

private lemma kljn_cond_error_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (th : KLJNThresholds c) {N : ℕ} (hN : 1 ≤ N)
    (bA bB : Bool) {X : Fin N → Ω → ℝ} (hind : iIndepFun X P)
    (hX : ∀ k : Fin N, HasLaw (X k) (gaussianReal 0 (c.wireVoltageVarNN bA bB)) P) :
    P.real {ω | kljnThresholdDetect bA th (sampleVariance N X ω) ≠ bB} ≤
      2 * Real.exp (-kljnDecayRate c th * N) := by
  have : IsProbabilityMeasure P := (hX ⟨0, hN⟩).isProbabilityMeasure
  have hv_pos : 0 < c.wireVoltageVarNN bA bB := wireVoltageVarNN_pos c bA bB
  have hN_nonneg : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  cases bA <;> cases bB
  · have hsub : {ω | kljnThresholdDetect false th (sampleVariance N X ω) ≠ false} ⊆
        {ω | th.gamma1 ≤ sampleVariance N X ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, kljnThresholdDetect_false, ne_eq, decide_eq_false_iff_not,
        not_not] at hω ⊢
      exact hω.le
    have htail := measureReal_sampleVariance_ge_le hN hv_pos
      (by rw [c.coe_wireVoltageVarNN]; exact th.lt_gamma1) hind hX
    rw [c.coe_wireVoltageVarNN] at htail
    have hr : kljnDecayRate c th ≤
        (th.gamma1 - c.wireVoltageVar false false) ^ 2 /
          (4 * c.wireVoltageVar false false * th.gamma1) :=
      (min_le_left _ _).trans (min_le_left _ _)
    have hexp : -(N : ℝ) * (th.gamma1 - c.wireVoltageVar false false) ^ 2 /
        (4 * c.wireVoltageVar false false * th.gamma1) ≤ -kljnDecayRate c th * N := by
      rw [neg_mul, neg_div, mul_div_assoc]
      nlinarith
    exact (measureReal_mono hsub).trans
      (htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))
  · have hsub : {ω | kljnThresholdDetect false th (sampleVariance N X ω) ≠ true} ⊆
        {ω | sampleVariance N X ω ≤ th.gamma1} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, kljnThresholdDetect_false, ne_eq, decide_eq_true_eq,
        not_lt] at hω ⊢
      exact hω
    have htail := measureReal_sampleVariance_le_le hN hv_pos
      (by rw [c.coe_wireVoltageVarNN]; exact th.gamma1_lt) hind hX
    rw [c.coe_wireVoltageVarNN] at htail
    have hr : kljnDecayRate c th ≤
        (c.wireVoltageVar false true - th.gamma1) ^ 2 /
          (4 * c.wireVoltageVar false true * (2 * c.wireVoltageVar false true - th.gamma1)) :=
      (min_le_left _ _).trans (min_le_right _ _)
    have hexp : -(N : ℝ) * (c.wireVoltageVar false true - th.gamma1) ^ 2 /
        (4 * c.wireVoltageVar false true * (2 * c.wireVoltageVar false true - th.gamma1)) ≤
        -kljnDecayRate c th * N := by
      rw [neg_mul, neg_div, mul_div_assoc]
      nlinarith
    exact (measureReal_mono hsub).trans
      (htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))
  · have hsub : {ω | kljnThresholdDetect true th (sampleVariance N X ω) ≠ false} ⊆
        {ω | th.gamma2 ≤ sampleVariance N X ω} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, kljnThresholdDetect_true, ne_eq, decide_eq_false_iff_not,
        not_not] at hω ⊢
      exact hω.le
    have htail := measureReal_sampleVariance_ge_le hN hv_pos
      (by rw [c.coe_wireVoltageVarNN]; exact th.true_false_lt_gamma2) hind hX
    rw [c.coe_wireVoltageVarNN] at htail
    have hr : kljnDecayRate c th ≤
        (th.gamma2 - c.wireVoltageVar true false) ^ 2 /
          (4 * c.wireVoltageVar true false * th.gamma2) :=
      (min_le_right _ _).trans (min_le_left _ _)
    have hexp : -(N : ℝ) * (th.gamma2 - c.wireVoltageVar true false) ^ 2 /
        (4 * c.wireVoltageVar true false * th.gamma2) ≤ -kljnDecayRate c th * N := by
      rw [neg_mul, neg_div, mul_div_assoc]
      nlinarith
    exact (measureReal_mono hsub).trans
      (htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))
  · have hsub : {ω | kljnThresholdDetect true th (sampleVariance N X ω) ≠ true} ⊆
        {ω | sampleVariance N X ω ≤ th.gamma2} := fun ω hω ↦ by
      simp only [Set.mem_ofPred_eq, kljnThresholdDetect_true, ne_eq, decide_eq_true_eq,
        not_lt] at hω ⊢
      exact hω
    have htail := measureReal_sampleVariance_le_le hN hv_pos
      (by rw [c.coe_wireVoltageVarNN]; exact th.gamma2_lt) hind hX
    rw [c.coe_wireVoltageVarNN] at htail
    have hr : kljnDecayRate c th ≤
        (c.wireVoltageVar true true - th.gamma2) ^ 2 /
          (4 * c.wireVoltageVar true true * (2 * c.wireVoltageVar true true - th.gamma2)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hexp : -(N : ℝ) * (c.wireVoltageVar true true - th.gamma2) ^ 2 /
        (4 * c.wireVoltageVar true true * (2 * c.wireVoltageVar true true - th.gamma2)) ≤
        -kljnDecayRate c th * N := by
      rw [neg_mul, neg_div, mul_div_assoc]
      nlinarith
    exact (measureReal_mono hsub).trans
      (htail.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hexp) (by norm_num)))

/-- **Exponential decay of the KLJN Bit Error Probability (BEP)**: for any KLJN circuit `c` and
thresholds `th`, with explicit positive decay rate `r = kljnDecayRate c th > 0`, for every
$N \ge 1$, every bit-pair prior `p : PMF (Bool × Bool)`, and any four families of $N$ i.i.d.
zero-mean Gaussian wire voltage samples `X bA bB k ~ N(0, c.wireVoltageVarNN bA bB)`, the total
Bit Error Probability satisfies $P_b \le 2 \exp(-r N)$. -/
theorem kljn_bep_exponential_decay
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (c : KLJNCircuit) (th : KLJNThresholds c)
    {N : ℕ} (hN : 1 ≤ N) (p : PMF (Bool × Bool))
    {X : Bool → Bool → Fin N → Ω → ℝ}
    (hind : ∀ bA bB : Bool, iIndepFun (X bA bB) P)
    (hX : ∀ bA bB : Bool, ∀ k : Fin N,
      HasLaw (X bA bB k) (gaussianReal 0 (c.wireVoltageVarNN bA bB)) P) :
    ∑ bA : Bool, ∑ bB : Bool,
        (p (bA, bB)).toReal *
          P.real {ω | kljnThresholdDetect bA th (sampleVariance N (X bA bB) ω) ≠ bB} ≤
      2 * Real.exp (-kljnDecayRate c th * N) := by
  set B : ℝ := 2 * Real.exp (-kljnDecayRate c th * N)
  have hterm : ∀ bA bB : Bool,
      (p (bA, bB)).toReal *
          P.real {ω | kljnThresholdDetect bA th (sampleVariance N (X bA bB) ω) ≠ bB} ≤
        (p (bA, bB)).toReal * B := fun bA bB ↦
    mul_le_mul_of_nonneg_left
      (kljn_cond_error_le c th hN bA bB (hind bA bB) (hX bA bB)) ENNReal.toReal_nonneg
  have hsum_le :
      (∑ bA : Bool, ∑ bB : Bool,
        (p (bA, bB)).toReal *
          P.real {ω | kljnThresholdDetect bA th (sampleVariance N (X bA bB) ω) ≠ bB}) ≤
      ∑ bA : Bool, ∑ bB : Bool, (p (bA, bB)).toReal * B :=
    Finset.sum_le_sum fun bA _ ↦ Finset.sum_le_sum fun bB _ ↦ hterm bA bB
  have hp_sum : (∑ bA : Bool, ∑ bB : Bool, (p (bA, bB)).toReal) = 1 := by
    have htsum : (∑ ab : Bool × Bool, p ab) = 1 := by
      simpa only [tsum_fintype] using p.tsum_coe
    have hreal : (∑ ab : Bool × Bool, (p ab).toReal) = 1 := by
      rw [← ENNReal.toReal_sum (fun ab _ ↦ PMF.apply_ne_top p ab), htsum, ENNReal.toReal_one]
    simpa only [Fintype.sum_prod_type] using hreal
  refine hsum_le.trans_eq ?_
  simp_rw [← Finset.sum_mul, hp_sum, one_mul]

/-- Joint satisfiability on the Kirchhoff thermal-noise source space: for every KLJN circuit `c`
and sample count `N`, there exist a probability space `(Ω, P)` and independent Gaussian branch
thermal noise voltage sources `(vA, vB)` whose Kirchhoff wire voltages
`kljnWireVoltage (c.resistor bA) (c.resistor bB) (vA bA bB k) (vB bA bB k)` realize four i.i.d.
sample families `X bA bB` with
`HasLaw (X bA bB k) (gaussianReal 0 (c.wireVoltageVarNN bA bB)) P`. -/
theorem exists_kljnWireVoltage_iid_samples (c : KLJNCircuit) (N : ℕ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
      (vA vB : Bool → Bool → Fin N → Ω → ℝ),
      IsProbabilityMeasure P ∧
      (∀ bA bB : Bool,
        let X : Fin N → Ω → ℝ := fun k ω ↦
          kljnWireVoltage (c.resistor bA) (c.resistor bB) (vA bA bB k) (vB bA bB k) ω
        iIndepFun X P ∧
          ∀ k : Fin N, HasLaw (X k) (gaussianReal 0 (c.wireVoltageVarNN bA bB)) P) := by
  let ι := Bool × Bool × Fin N
  let Ω := ι → ℝ × ℝ
  let P : Measure Ω := Measure.pi fun i : ι ↦
    (gaussianReal 0 (c.sourceNoiseVarNN i.1)).prod (gaussianReal 0 (c.sourceNoiseVarNN i.2.1))
  let vA : Bool → Bool → Fin N → Ω → ℝ := fun bA bB k ω ↦ (ω (bA, bB, k)).1
  let vB : Bool → Bool → Fin N → Ω → ℝ := fun bA bB k ω ↦ (ω (bA, bB, k)).2
  refine ⟨Ω, inferInstance, P, vA, vB, inferInstance, fun bA bB ↦ ?_⟩
  have hpi : iIndepFun (fun i : ι ↦ fun ω : Ω ↦ ω i) P :=
    iIndepFun_pi (X := fun _ (x : ℝ × ℝ) ↦ x) fun _ ↦ aemeasurable_id
  have hcoord : ∀ i : ι,
      HasLaw (fun ω : Ω ↦ ω i)
        ((gaussianReal 0 (c.sourceNoiseVarNN i.1)).prod
          (gaussianReal 0 (c.sourceNoiseVarNN i.2.1))) P :=
    fun i ↦ ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩
  let φ : ℝ × ℝ → ℝ := fun z ↦
    kljnWireVoltage (c.resistor bA) (c.resistor bB) Prod.fst Prod.snd z
  have hφ : Measurable φ := by
    simp only [φ, kljnWireVoltage_def]
    fun_prop
  have hX_ind : iIndepFun (fun k : Fin N ↦ fun ω : Ω ↦
      kljnWireVoltage (c.resistor bA) (c.resistor bB) (vA bA bB k) (vB bA bB k) ω) P := by
    have hinj : Function.Injective (fun k : Fin N ↦ (bA, bB, k)) := fun k₁ k₂ h ↦ by
      simpa using h
    have hsub := hpi.precomp hinj
    exact hsub.comp (fun _ ↦ φ) (fun _ ↦ hφ)
  refine ⟨hX_ind, fun k ↦ ?_⟩
  have hk_law := hcoord (bA, bB, k)
  let μprod : Measure (ℝ × ℝ) :=
    (gaussianReal 0 (c.sourceNoiseVarNN bA)).prod (gaussianReal 0 (c.sourceNoiseVarNN bB))
  have hind_prod : (Prod.fst : ℝ × ℝ → ℝ) ⟂ᵢ[μprod] Prod.snd :=
    indepFun_prod₀ (μ := gaussianReal 0 (c.sourceNoiseVarNN bA))
      (ν := gaussianReal 0 (c.sourceNoiseVarNN bB))
      measurable_id.aemeasurable measurable_id.aemeasurable
  have hfst_prod : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (c.sourceNoiseVarNN bA)) μprod :=
    ⟨measurable_fst.aemeasurable, by rw [← Measure.fst, Measure.fst_prod]⟩
  have hsnd_prod : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (c.sourceNoiseVarNN bB)) μprod :=
    ⟨measurable_snd.aemeasurable, by rw [← Measure.snd, Measure.snd_prod]⟩
  have hwire_prod := hasLaw_kljnWireVoltage c bA bB hind_prod hfst_prod hsnd_prod
  simpa only [Function.comp_def, kljnWireVoltage_def, vA, vB] using hwire_prod.comp hk_law

end ThresholdDetector

section ErrorProximityAndDuality

namespace KLJNCircuit

/-- Exact ratio between the lower variance gap $\sigma_{01}^2 - \sigma_{00}^2$ and the upper
variance gap $\sigma_{11}^2 - \sigma_{01}^2$:
$(\sigma_{01}^2 - \sigma_{00}^2) / (\sigma_{11}^2 - \sigma_{01}^2) = 1 / \alpha$. -/
theorem wireVoltageVar_gap_ratio_eq (c : KLJNCircuit) :
    (c.wireVoltageVar false true - c.wireVoltageVar false false) /
      (c.wireVoltageVar true true - c.wireVoltageVar false true) = 1 / c.alpha := by
  have hk : c.boltzmannK ≠ 0 := c.boltzmannK_pos.ne'
  have hT : c.temperature ≠ 0 := c.temperature_pos.ne'
  have hrL : c.resLow ≠ 0 := c.resLow_pos.ne'
  have hf : c.bandwidth ≠ 0 := c.bandwidth_pos.ne'
  have hα_ne : c.alpha ≠ 0 := c.alpha_pos.ne'
  have hα_sub : c.alpha - 1 ≠ 0 := (sub_pos.mpr c.one_lt_alpha).ne'
  have h1a : 1 + c.alpha ≠ 0 := (add_pos zero_lt_one c.alpha_pos).ne'
  set S : ℝ := 4 * c.boltzmannK * c.temperature * c.resLow * c.bandwidth
  have hS : S ≠ 0 := by
    have hk' := c.boltzmannK_pos
    have hT' := c.temperature_pos
    have hrL' := c.resLow_pos
    have hf' := c.bandwidth_pos
    positivity
  have hnum : c.wireVoltageVar false true - c.wireVoltageVar false false =
      S * (c.alpha - 1) / (2 * (1 + c.alpha)) := by
    rw [(c.wireVoltageVar_mixed).1, c.wireVoltageVar_false_false]
    dsimp [S]
    field_simp
    ring
  have hden : c.wireVoltageVar true true - c.wireVoltageVar false true =
      S * c.alpha * (c.alpha - 1) / (2 * (1 + c.alpha)) := by
    rw [c.wireVoltageVar_true_true, (c.wireVoltageVar_mixed).1]
    dsimp [S]
    field_simp
    ring
  rw [hnum, hden]
  field_simp

/-- Additive variance-gap proximity: the gap $\sigma_{01}^2 - \sigma_{00}^2$ separating `00` from
`01/10` is strictly smaller than the gap $\sigma_{11}^2 - \sigma_{01}^2$ separating `01/10` from
`11`. -/
theorem wireVoltageVar_gap_lower_lt_upper (c : KLJNCircuit) :
    c.wireVoltageVar false true - c.wireVoltageVar false false <
      c.wireVoltageVar true true - c.wireVoltageVar false true := by
  have hupper_pos : 0 < c.wireVoltageVar true true - c.wireVoltageVar false true :=
    sub_pos.mpr (c.wireVoltageVar_strict_order.2.1 ▸ c.wireVoltageVar_strict_order.2.2)
  have hratio_lt :
      (c.wireVoltageVar false true - c.wireVoltageVar false false) /
        (c.wireVoltageVar true true - c.wireVoltageVar false true) < 1 := by
    rw [c.wireVoltageVar_gap_ratio_eq, div_lt_one c.alpha_pos]
    exact c.one_lt_alpha
  exact (div_lt_one hupper_pos).mp hratio_lt

/-- Exact ratio of high-bit variance to mixed-bit variance:
$\sigma_{11}^2 / \sigma_{01}^2 = (1 + \alpha) / 2$. -/
theorem wireVoltageVar_ratio_upper_eq (c : KLJNCircuit) :
    c.wireVoltageVar true true / c.wireVoltageVar false true = (1 + c.alpha) / 2 := by
  rw [c.wireVoltageVar_true_true, (c.wireVoltageVar_mixed).1]
  have hk : c.boltzmannK ≠ 0 := c.boltzmannK_pos.ne'
  have hT : c.temperature ≠ 0 := c.temperature_pos.ne'
  have hrL : c.resLow ≠ 0 := c.resLow_pos.ne'
  have hf : c.bandwidth ≠ 0 := c.bandwidth_pos.ne'
  have hα_ne : c.alpha ≠ 0 := c.alpha_pos.ne'
  have h1a : 1 + c.alpha ≠ 0 := (add_pos zero_lt_one c.alpha_pos).ne'
  field_simp

/-- Multiplicative variance-ratio proximity: the ratio $\sigma_{01}^2 / \sigma_{00}^2$ between
`00` and `01/10` is strictly smaller than the ratio $\sigma_{11}^2 / \sigma_{01}^2$ between
`01/10` and `11`, showing why `00 ↔ 01/10` error events dominate voltage-only detection. -/
theorem wireVoltageVar_ratio_lower_lt_upper (c : KLJNCircuit) :
    c.wireVoltageVar false true / c.wireVoltageVar false false <
      c.wireVoltageVar true true / c.wireVoltageVar false true := by
  rw [c.wireVoltageVar_ratio_mixed_eq, c.wireVoltageVar_ratio_upper_eq]
  have h1a : 0 < 1 + c.alpha := add_pos zero_lt_one c.alpha_pos
  have hdiff : 0 < (c.alpha - 1) ^ 2 := sq_pos_of_pos (sub_pos.mpr c.one_lt_alpha)
  rw [div_lt_div_iff₀ h1a two_pos]
  nlinarith

/-- Exact opposite ordering of loop current noise variances across bit combinations:
$\sigma_{i,11}^2 < \sigma_{i,01}^2 = \sigma_{i,10}^2 < \sigma_{i,00}^2$. -/
theorem wireCurrentVar_strict_anti_order (c : KLJNCircuit) :
    c.wireCurrentVar true true < c.wireCurrentVar false true ∧
      c.wireCurrentVar false true = c.wireCurrentVar true false ∧
      c.wireCurrentVar true false < c.wireCurrentVar false false := by
  have hnum : 0 < 4 * c.boltzmannK * c.temperature * c.bandwidth := by
    have hk := c.boltzmannK_pos
    have hT := c.temperature_pos
    have hf := c.bandwidth_pos
    positivity
  have hden00 : 0 < c.resLow + c.resLow := add_pos c.resLow_pos c.resLow_pos
  have hden01 : 0 < c.resLow + c.resHigh := add_pos c.resLow_pos c.resHigh_pos
  have hlt1 : c.resLow + c.resHigh < c.resHigh + c.resHigh := by linarith [c.resLow_lt_resHigh]
  have hlt2 : c.resLow + c.resLow < c.resHigh + c.resLow := by linarith [c.resLow_lt_resHigh]
  refine ⟨?_, c.wireCurrentVar_comm false true, ?_⟩
  · simp only [wireCurrentVar_def, resistor_true, resistor_false]
    exact div_lt_div_of_pos_left hnum hden01 hlt1
  · simp only [wireCurrentVar_def, resistor_true, resistor_false]
    exact div_lt_div_of_pos_left hnum hden00 hlt2

/-- Exact variance-ratio duality between loop current and wire voltage samples:
$\sigma_{i,00}^2 / \sigma_{i,01}^2 = \sigma_{11}^2 / \sigma_{01}^2$ and
$\sigma_{i,01}^2 / \sigma_{i,11}^2 = \sigma_{01}^2 / \sigma_{00}^2$. -/
theorem wireCurrentVar_ratio_duality (c : KLJNCircuit) :
    c.wireCurrentVar false false / c.wireCurrentVar false true =
        c.wireVoltageVar true true / c.wireVoltageVar false true ∧
      c.wireCurrentVar false true / c.wireCurrentVar true true =
        c.wireVoltageVar false true / c.wireVoltageVar false false := by
  have hk : c.boltzmannK ≠ 0 := c.boltzmannK_pos.ne'
  have hT : c.temperature ≠ 0 := c.temperature_pos.ne'
  have hrL : c.resLow ≠ 0 := c.resLow_pos.ne'
  have hrH : c.resHigh ≠ 0 := c.resHigh_pos.ne'
  have hf : c.bandwidth ≠ 0 := c.bandwidth_pos.ne'
  have hsumLH : c.resLow + c.resHigh ≠ 0 := (add_pos c.resLow_pos c.resHigh_pos).ne'
  have hsumLL : c.resLow + c.resLow ≠ 0 := (add_pos c.resLow_pos c.resLow_pos).ne'
  have hsumHH : c.resHigh + c.resHigh ≠ 0 := (add_pos c.resHigh_pos c.resHigh_pos).ne'
  constructor
  · simp only [wireCurrentVar_def, wireVoltageVar_def, resistor_false, resistor_true]
    field_simp
  · simp only [wireCurrentVar_def, wireVoltageVar_def, resistor_false, resistor_true]
    field_simp

/-- Dual current-sample separation inequality: in loop current variance space, the `00 ↔ 01/10`
ratio $\sigma_{i,00}^2 / \sigma_{i,01}^2$ is strictly larger than the `01/10 ↔ 11` ratio
$\sigma_{i,01}^2 / \sigma_{i,11}^2$, reversing the voltage-sample bottleneck. -/
theorem wireCurrentVar_ratio_upper_lt_lower (c : KLJNCircuit) :
    c.wireCurrentVar false true / c.wireCurrentVar true true <
      c.wireCurrentVar false false / c.wireCurrentVar false true := by
  rw [c.wireCurrentVar_ratio_duality.1, c.wireCurrentVar_ratio_duality.2]
  exact c.wireVoltageVar_ratio_lower_lt_upper

end KLJNCircuit

/-- Midpoint decision thresholds on `roomTempKLJNCircuit` ($\alpha = 10$). -/
noncomputable def roomTempKLJNThresholds : KLJNThresholds roomTempKLJNCircuit :=
  roomTempKLJNCircuit.midpointThresholds

/-- Exact rational evaluation of the exponential BEP decay rate `kljnDecayRate` on
`roomTempKLJNCircuit` with `roomTempKLJNThresholds`: $r = 81 / 7840$. -/
theorem roomTempKLJNThresholds_decayRate_eq :
    kljnDecayRate roomTempKLJNCircuit roomTempKLJNThresholds = 81 / 7840 := by
  rw [roomTempKLJNThresholds, kljnDecayRate_midpointThresholds, roomTempKLJNCircuit_alpha]
  norm_num

/-- Concrete room-temperature exponential BEP decay bound on `roomTempKLJNCircuit` with
`roomTempKLJNThresholds`: for every $N \ge 1$, every prior `p`, and any four i.i.d. wire voltage
sample families `X bA bB`, the total Bit Error Probability satisfies
$P_b \le 2 \exp(-(81 / 7840) N)$. -/
theorem roomTempKLJNThresholds_bep_decay
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℕ} (hN : 1 ≤ N) (p : PMF (Bool × Bool))
    {X : Bool → Bool → Fin N → Ω → ℝ}
    (hind : ∀ bA bB : Bool, iIndepFun (X bA bB) P)
    (hX : ∀ bA bB : Bool, ∀ k : Fin N,
      HasLaw (X bA bB k) (gaussianReal 0 (roomTempKLJNCircuit.wireVoltageVarNN bA bB)) P) :
    ∑ bA : Bool, ∑ bB : Bool,
        (p (bA, bB)).toReal *
          P.real {ω | kljnThresholdDetect bA roomTempKLJNThresholds
            (sampleVariance N (X bA bB) ω) ≠ bB} ≤
      2 * Real.exp (-(81 / 7840 : ℝ) * N) := by
  have h := kljn_bep_exponential_decay roomTempKLJNCircuit roomTempKLJNThresholds hN p hind hX
  rwa [roomTempKLJNThresholds_decayRate_eq] at h

/-- Concrete witness on `roomTempKLJNCircuit` and `roomTempKLJNThresholds`: positive exponential
BEP decay rate $81 / 7840 > 0$, exact $1 / 10$ voltage gap ratio, exact dual current variance
ratios $11 / 2$ and $20 / 11$. -/
theorem roomTempKLJNThresholds_witness :
    0 < kljnDecayRate roomTempKLJNCircuit roomTempKLJNThresholds ∧
      (roomTempKLJNCircuit.wireVoltageVar false true -
          roomTempKLJNCircuit.wireVoltageVar false false) /
        (roomTempKLJNCircuit.wireVoltageVar true true -
          roomTempKLJNCircuit.wireVoltageVar false true) = 1 / 10 ∧
      roomTempKLJNCircuit.wireCurrentVar false false /
        roomTempKLJNCircuit.wireCurrentVar false true = 11 / 2 ∧
      roomTempKLJNCircuit.wireCurrentVar false true /
        roomTempKLJNCircuit.wireCurrentVar true true = 20 / 11 := by
  refine ⟨kljnDecayRate_pos roomTempKLJNCircuit roomTempKLJNThresholds, ?_, ?_, ?_⟩
  · rw [roomTempKLJNCircuit.wireVoltageVar_gap_ratio_eq, roomTempKLJNCircuit_alpha]
  · rw [roomTempKLJNCircuit.wireCurrentVar_ratio_duality.1,
      roomTempKLJNCircuit.wireVoltageVar_ratio_upper_eq, roomTempKLJNCircuit_alpha]
    norm_num
  · rw [roomTempKLJNCircuit.wireCurrentVar_ratio_duality.2,
      roomTempKLJNCircuit.wireVoltageVar_ratio_mixed_eq, roomTempKLJNCircuit_alpha]
    norm_num

end ErrorProximityAndDuality

end Papers.arxiv_2312_02042
