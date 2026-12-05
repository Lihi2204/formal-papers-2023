module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Papers.arxiv_2308_14336.GeneralTradeoff
public import Papers.arxiv_2308_14336.SupportingTangents
public import Papers.arxiv_2308_14336.SensingOptimalDist
public import Papers.arxiv_2308_14336.MimoDetection
public import Papers.arxiv_2308_14336.OptimalWaveform
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import Mathlib.Analysis.Matrix.Spectrum

/-!
# Optimal Covariance and Waveform Distributions for MIMO Radar Detection (`arXiv:2308.14336v1`)

Lifts the 1D power analysis of `OptimalWaveform.lean` and fixed-power characterization of
`MimoDetection.lean` to the full PSD covariance cone and waveform-level optimization problem
Eq. (20) of Xiong, Liu, and Lops (`arXiv:2308.14336v1`, Sections 3.1--3.2):

1. **Unclamped PSD Covariance (`psdCovSet`)**: `psdCovSet`, `covPowerResource`, `covSensingCost`,
   `neg_covSensingCost_le_maxDetectionCurve`, and `neg_covSensingCost_eq_maxDetectionCurve_iff`.
2. **General-Multiplicity (Eq. (33)) & Necessity**: `generalOptimalCovDist`,
   global optimality across both $P_{\mathrm{FA}}$ regimes, and universal necessity
   (`ae_eigenspace_of_isSensingOptimalDist_cov*`).
3. **Multiplicity-1 (Eq. (34)) & Remark 2**: `optimalRankOneCovDist`,
   global optimality, and Remark 2 support shrinkage and uniqueness.
4. **Waveform Problem (20) on `Matrix (Fin M) (Fin T) ℂ`**:
   `waveformDetectionCost`, `waveformPowerCost`, `rankOneOptWaveform`, `optimalRankOneWaveformDist`,
   `Matrix.sampleCovariance` pushforward bridge, global optimality, necessity, and waveform
   realization for `M ≤ T` (`exists_waveform_sampleCovariance_eq_eigenspaceCov`).

## Main declarations

* `Papers.«arxiv-2308.14336».psdCovSet`, `Papers.«arxiv-2308.14336».covPowerResource`,
  `Papers.«arxiv-2308.14336».covSensingCost`,
  `Papers.«arxiv-2308.14336».neg_covSensingCost_le_maxDetectionCurve`,
  `Papers.«arxiv-2308.14336».neg_covSensingCost_eq_maxDetectionCurve_iff`
* `Papers.«arxiv-2308.14336».generalOptimalCovDist`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_generalOptimalCovDist_of_le`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_generalOptimalCovDist_of_ge`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_principalEigenspaceDiagDist_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».ae_eigenspace_of_isSensingOptimalDist_cov`,
  `Papers.«arxiv-2308.14336».ae_eigenspace_of_isSensingOptimalDist_cov_of_exp_neg_two_le`
* `Papers.«arxiv-2308.14336».optimalRankOneCovDist`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_optimalRankOneCovDist_of_le`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_optimalRankOneCovDist_of_ge`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_dirac_rankOneOptCov_of_exp_neg_two_le`,
  `Papers.«arxiv-2308.14336».eq_optimalRankOneCovDist_of_isSensingOptimalDist`,
  `Papers.«arxiv-2308.14336».eq_dirac_rankOneOptCov_of_isSensingOptimalDist_of_exp_neg_two_le`
* `Papers.«arxiv-2308.14336».waveformDetectionCost`, `Papers.«arxiv-2308.14336».waveformPowerCost`,
  `Papers.«arxiv-2308.14336».rankOneOptWaveform`,
  `Papers.«arxiv-2308.14336».optimalRankOneWaveformDist`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_optimalRankOneWaveformDist`,
  `Papers.«arxiv-2308.14336».isSensingOptimalDist_map_sampleCovariance_of_waveform`,
  `Papers.«arxiv-2308.14336».exists_waveform_sampleCovariance_eq_eigenspaceCov`

## Source correspondence

* Eq. (33) (`sync_icassp.tex`, lines 352--366): `generalOptimalCovDist`,
  `isSensingOptimalDist_generalOptimalCovDist_*`, `ae_eigenspace_of_isSensingOptimalDist_cov*`
* Eq. (34) & Remark 2 (lines 367--379): `optimalRankOneCovDist`,
  `isSensingOptimalDist_optimalRankOneCovDist_*`, `eq_optimalRankOneCovDist_of_isSensingOptimalDist`
* Eq. (20) (lines 276--278): `waveformDetectionCost`, `waveformPowerCost`,
  `rankOneOptWaveform`, `optimalRankOneWaveformDist`,
  `isSensingOptimalDist_optimalRankOneWaveformDist`,
  `isSensingOptimalDist_map_sampleCovariance_of_waveform`,
  `exists_waveform_sampleCovariance_eq_eigenspaceCov`

## Formalization notes

* **Note 2 (`sync_icassp.tex`, lines 341--376, Eqs. (32)--(34))**: Repaired weights
  `twoPointWeight₁ 0 Pt P` on `0` and `twoPointWeight₂ 0 Pt P` on $P_{\mathrm{t}}$, and power $P$
  for $P \ge P_{\mathrm{t}}$, are used in `generalOptimalCovDist`, `optimalRankOneCovDist`, and
  `optimalRankOneWaveformDist`.
* **Note 4 ($0 < P_{\mathrm{FA}} < e^{-2}$ vs. $e^{-2} \le P_{\mathrm{FA}} < 1$)**: Both regimes
  are formalized across covariance and waveform levels. See
  `Papers/arxiv-2308.14336/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_14336

open Matrix MeasureTheory
open scoped ENNReal NNReal ComplexOrder Matrix

/-! ### 1. Unclamped PSD Covariance Formulation (`psdCovSet`) -/

section UnclampedPSDCovFormulation

/-- The closed cone of positive semidefinite complex transmit covariance matrices. -/
def psdCovSet (M : ℕ) : Set (Matrix (Fin M) (Fin M) ℂ) := {R | R.PosSemidef}
theorem psdCovSet_def (M : ℕ) :
    psdCovSet M = {R : Matrix (Fin M) (Fin M) ℂ | R.PosSemidef} := by rfl
@[simp, grind =]
theorem mem_psdCovSet_iff {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ} :
    R ∈ psdCovSet M ↔ R.PosSemidef := by rfl
theorem isClosed_psdCovSet (M : ℕ) : IsClosed (psdCovSet M) := by
  rw [psdCovSet_def]; exact isClosed_posSemidef M
theorem measurableSet_psdCovSet (M : ℕ) : MeasurableSet (psdCovSet M) :=
  (isClosed_psdCovSet M).measurableSet

/-- Transmit power resource cost $c(\mathbf{R}) = \mathrm{Re}\,\mathrm{Tr}(\mathbf{R})$. -/
noncomputable def covPowerResource {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  (Matrix.trace R).re
theorem covPowerResource_def {M : ℕ} (R : Matrix (Fin M) (Fin M) ℂ) :
    covPowerResource R = (Matrix.trace R).re := by rfl
@[simp, grind =]
theorem covPowerResource_zero (M : ℕ) :
    covPowerResource (0 : Matrix (Fin M) (Fin M) ℂ) = 0 := by simp [covPowerResource_def]
theorem covPowerResource_nonneg_of_posSemidef {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) : 0 ≤ covPowerResource R := by
  rw [covPowerResource_def]; exact (Complex.nonneg_iff.mp hR.trace_nonneg).1

/-- Any positive semidefinite matrix with zero real trace is the zero matrix. -/
theorem eq_zero_of_posSemidef_of_trace_re_eq_zero {M : ℕ} {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R.PosSemidef) (htr : (Matrix.trace R).re = 0) : R = 0 := by
  have hsum : ∑ i : Fin M, (R i i).re = 0 := by
    simpa only [Matrix.trace, Matrix.diag_apply, Complex.re_sum] using htr
  have hdiag_re : ∀ i : Fin M, (R i i).re = 0 := fun i ↦ (Finset.sum_eq_zero_iff_of_nonneg
    fun j _ ↦ (Complex.nonneg_iff.mp hR.diag_nonneg).1).mp hsum i (Finset.mem_univ i)
  ext i j
  have hdiag : R i i = 0 := Complex.ext (hdiag_re i) (Complex.nonneg_iff.mp hR.diag_nonneg).2.symm
  have hdot : star (Pi.single i (1 : ℂ)) ⬝ᵥ (R *ᵥ Pi.single i (1 : ℂ)) = 0 := by
    simp [dotProduct, Matrix.mulVec, Pi.single_apply, hdiag]
  have hji : R j i = 0 := by simpa only [Matrix.mulVec_single_one, Matrix.col_apply,
    Pi.zero_apply] using congr_fun (hR.dotProduct_mulVec_zero_iff.mp hdot) j
  have hsymm : R i j = star (R j i) := by simpa only [Matrix.conjTranspose_apply] using
    (congr_fun (congr_fun hR.isHermitian i) j).symm
  rw [hsymm, hji, star_zero, Matrix.zero_apply]

theorem continuous_covPowerResource (M : ℕ) :
    Continuous (covPowerResource : Matrix (Fin M) (Fin M) ℂ → ℝ) := by
  change Continuous fun R : Matrix (Fin M) (Fin M) ℂ ↦ (Matrix.trace R).re
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]; fun_prop
theorem measurable_covPowerResource (M : ℕ) :
    Measurable (covPowerResource : Matrix (Fin M) (Fin M) ℂ → ℝ) :=
  (continuous_covPowerResource M).measurable

/-- Unclamped covariance sensing cost
$e(\mathbf{R}) = -P_{\mathrm{d}}(\rho(\mathbf{R}))$ for colocated MIMO radar detection. -/
noncomputable def covSensingCost {Ns M : ℕ} (pFA A2Bar T N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (R : Matrix (Fin M) (Fin M) ℂ) : ℝ :=
  -detectionProb pFA (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re)
theorem covSensingCost_def {Ns M : ℕ} (pFA A2Bar T N0 : ℝ) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (R : Matrix (Fin M) (Fin M) ℂ) :
    covSensingCost pFA A2Bar T N0 Hs R = -detectionProb pFA
      (radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re) := by rfl
@[simp, grind =]
theorem covSensingCost_zero {Ns M : ℕ} (pFA A2Bar T N0 : ℝ) (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    covSensingCost pFA A2Bar T N0 Hs 0 = -pFA := by simp [covSensingCost_def, radarSNR_def]

private lemma continuous_channelTrace_re {Ns M : ℕ} (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    Continuous (fun R : Matrix (Fin M) (Fin M) ℂ ↦
      (Matrix.trace (Hs * R * Hs.conjTranspose)).re) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]; fun_prop

theorem measurable_covSensingCost {Ns M : ℕ} (pFA A2Bar T N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) : Measurable (covSensingCost pFA A2Bar T N0 Hs) := by
  have hrpow : Measurable (fun x : ℝ ↦ pFA ^ x) := by
    by_cases hp : pFA = 0
    · subst hp
      rw [show (fun x : ℝ ↦ (0 : ℝ) ^ x) = fun x ↦ if x = 0 then (1 : ℝ) else 0 from funext
        fun x ↦ by by_cases hx : x = 0
                   · rw [ite_eq_left hx, hx, Real.rpow_zero]
                   · rw [ite_eq_right hx, Real.zero_rpow hx]]
      exact Measurable.ite (measurableSet_singleton 0) measurable_const measurable_const
    · exact (Real.continuous_const_rpow hp).measurable
  rw [show covSensingCost pFA A2Bar T N0 Hs = fun R ↦ -(pFA ^ (1 / (1 + (A2Bar * T / N0) *
      (Matrix.trace (Hs * R * Hs.conjTranspose)).re))) from
    funext fun R ↦ by rw [covSensingCost_def, detectionProb_def, radarSNR_def]]
  exact (hrpow.comp (measurable_const.div (measurable_const.add
    (measurable_const.mul (continuous_channelTrace_re Hs).measurable)))).neg

/-- For every PSD matrix $\mathbf{R} \in \mathrm{psdCovSet}(M)$, the detection probability is
bounded above by $f(\mathrm{Re}\,\mathrm{Tr}(\mathbf{R}))$. -/
theorem neg_covSensingCost_le_maxDetectionCurve {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1) (hA : 0 ≤ A2Bar) (hT : 0 < T)
    (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R ∈ psdCovSet M) :
    -covSensingCost pFA A2Bar T N0 Hs R ≤
      maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) (covPowerResource R) := by
  rw [covSensingCost_def, neg_neg]
  exact detectionProb_le_maxDetectionCurve hp0 hp1 hA hT hN0 Hs
    ((mem_fixedPowerCovSet_iff).mpr ⟨(mem_psdCovSet_iff).mp hR, rfl⟩)

/-- Equality characterization for `neg_covSensingCost_le_maxDetectionCurve`. -/
theorem neg_covSensingCost_eq_maxDetectionCurve_iff {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar) (hT : 0 < T)
    (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ) {R : Matrix (Fin M) (Fin M) ℂ}
    (hR : R ∈ psdCovSet M) :
    -covSensingCost pFA A2Bar T N0 Hs R =
        maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) (covPowerResource R) ↔
      (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * (Matrix.trace R).re := by
  have hR_psd := (mem_psdCovSet_iff).mp hR
  have hρ₁ : -1 < radarSNR A2Bar T N0 (Matrix.trace (Hs * R * Hs.conjTranspose)).re := by
    linarith [radarSNR_nonneg hA.le hT.le hN0.le (trace_channelCov_re_nonneg Hs hR_psd)]
  have hρ₂ : -1 < maxChannelGain A2Bar T N0 Hs * covPowerResource R := by
    linarith [mul_nonneg (maxChannelGain_nonneg hA.le hT.le hN0.le Hs)
      (covPowerResource_nonneg_of_posSemidef hR_psd)]
  rw [covSensingCost_def, neg_neg, maxDetectionCurve_def,
    (strictMonoOn_detectionProb hp0 hp1).injOn.eq_iff hρ₁ hρ₂, radarSNR_def, maxChannelGain_def,
    covPowerResource_def, mul_assoc, trace_channelCov_re_eq]
  have hcoeff : 0 < A2Bar * T / N0 := by positivity
  exact ⟨fun h ↦ mul_left_cancel₀ hcoeff.ne' h, fun h ↦ by rw [h]⟩

end UnclampedPSDCovFormulation

/-! ### 2. General-Multiplicity Optimal Covariance Distribution (Eq. (33)) -/

section GeneralMultiplicityOptimalCov

private lemma neg_affine_le_expectedSensingMetric_aux {X : Type*} [MeasurableSpace X]
    {S : Set X} {e c : X → ℝ} {C lam slope : ℝ} (hslope : 0 ≤ slope)
    (hupper : ∀ x ∈ S, -e x ≤ lam + slope * c x) {μ' : Measure X}
    (hμ' : IsSensingCostFeasible S e c C μ') :
    -(lam + slope * C) ≤ expectedSensingMetric e μ' := by
  obtain ⟨_, hS', he', hc', hcost'⟩ := (isSensingCostFeasible_iff S e c C μ').mp hμ'
  have hint_le : (∫ x, (-lam - slope * c x) ∂μ') ≤ expectedSensingMetric e μ' := by
    rw [expectedSensingMetric_def]
    exact integral_mono_ae ((integrable_const (-lam)).sub (hc'.const_mul slope)) he'
      (hS'.mono fun x hxS ↦ by dsimp only; linarith [hupper x hxS])
  have hint_eval : (∫ x, (-lam - slope * c x) ∂μ') = -lam - slope * expectedResourceCost c μ' := by
    change (∫ x, (-lam - (fun x' ↦ slope * c x') x) ∂μ') = -lam - slope * expectedResourceCost c μ'
    rw [integral_sub (integrable_const (-lam)) (hc'.const_mul slope), integral_const,
      probReal_univ, one_smul, integral_const_mul, expectedResourceCost_def]
  linarith [mul_le_mul_of_nonneg_left hcost' hslope]

private lemma continuous_eigenspaceCov_local {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) : Continuous (eigenspaceCov U_max) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp only [eigenspaceCov_apply]; fun_prop

private lemma eval_principalEigenspaceDiagDist {Ns M : ℕ} [Nonempty (Fin M)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] (pFA A2Bar T N0 Q : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {ν_Q : Measure (ι → ℝ)} [IsProbabilityMeasure ν_Q]
    (hν : ∀ᵐ d ∂ν_Q, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = Q) :
    let μ_hi := principalEigenspaceDiagDist U_max ν_Q
    IsProbabilityMeasure μ_hi ∧ (∀ᵐ R ∂μ_hi, R ∈ psdCovSet M) ∧
      Integrable (covSensingCost pFA A2Bar T N0 Hs) μ_hi ∧ Integrable covPowerResource μ_hi ∧
      expectedResourceCost covPowerResource μ_hi = Q ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs) μ_hi =
        -maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) Q := by
  intro μ_hi
  let c_hi := -maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) Q
  let S := psdCovSet M ∩ covPowerResource ⁻¹' {Q} ∩ covSensingCost pFA A2Bar T N0 Hs ⁻¹' {c_hi}
  have hS_meas : MeasurableSet S := ((measurableSet_psdCovSet M).inter
    ((measurableSet_singleton Q).preimage (measurable_covPowerResource M))).inter
    ((measurableSet_singleton c_hi).preimage (measurable_covSensingCost pFA A2Bar T N0 Hs))
  have hae : ∀ᵐ R ∂μ_hi, R ∈ S := by
    dsimp only [μ_hi]; rw [principalEigenspaceDiagDist_def]
    refine (ae_map_iff (continuous_eigenspaceCov_local U_max).measurable.aemeasurable
      hS_meas).mpr (hν.mono fun d ⟨hd, hsum⟩ ↦ ⟨⟨(mem_psdCovSet_iff).mpr
        (posSemidef_eigenspaceCov U_max hd), ?_⟩, ?_⟩)
    · change covPowerResource (eigenspaceCov U_max d) = Q
      rw [covPowerResource_def, trace_eigenspaceCov_re hU d, hsum]
    · change covSensingCost pFA A2Bar T N0 Hs (eigenspaceCov U_max d) = c_hi
      dsimp only [c_hi]
      rw [covSensingCost_def, trace_channelCov_re_eq, trace_mul_eigenspaceCov_re (Hsᴴ * Hs)
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue hU hEig d, hsum,
        radarSNR_def, maxDetectionCurve_def, maxChannelGain_def, mul_assoc]
  have hae_pow : covPowerResource =ᵐ[μ_hi] fun _ ↦ Q := hae.mono fun _ h ↦ h.1.2
  have hae_cost : covSensingCost pFA A2Bar T N0 Hs =ᵐ[μ_hi] fun _ ↦ c_hi :=
    hae.mono fun _ h ↦ h.2
  refine ⟨inferInstance, hae.mono fun _ h ↦ h.1.1, (integrable_const _).congr hae_cost.symm,
    (integrable_const Q).congr hae_pow.symm, ?_, ?_⟩ <;>
    simp [expectedResourceCost_def, expectedSensingMetric_def, integral_congr_ae hae_pow,
      integral_congr_ae hae_cost, c_hi]

/-- General-multiplicity sensing-optimal transmit covariance distribution
(Eq. (33), repaired per Note 2). -/
noncomputable def generalOptimalCovDist {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_hi : Measure (ι → ℝ)) (Pt P : ℝ) :
    Measure (Matrix (Fin M) (Fin M) ℂ) :=
  if P ≤ Pt then
    ENNReal.ofReal (twoPointWeight₁ 0 Pt P) • Measure.dirac 0 +
      ENNReal.ofReal (twoPointWeight₂ 0 Pt P) • principalEigenspaceDiagDist U_max ν_hi
  else principalEigenspaceDiagDist U_max ν_hi
theorem generalOptimalCovDist_def {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_hi : Measure (ι → ℝ)) (Pt P : ℝ) :
    generalOptimalCovDist U_max ν_hi Pt P = if P ≤ Pt then
      ENNReal.ofReal (twoPointWeight₁ 0 Pt P) • Measure.dirac 0 +
        ENNReal.ofReal (twoPointWeight₂ 0 Pt P) • principalEigenspaceDiagDist U_max ν_hi
      else principalEigenspaceDiagDist U_max ν_hi := by rfl
theorem generalOptimalCovDist_of_le {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_hi : Measure (ι → ℝ)) {Pt P : ℝ} (hP : P ≤ Pt) :
    generalOptimalCovDist U_max ν_hi Pt P =
      ENNReal.ofReal (twoPointWeight₁ 0 Pt P) • Measure.dirac 0 +
        ENNReal.ofReal (twoPointWeight₂ 0 Pt P) •
          principalEigenspaceDiagDist U_max ν_hi := ite_eq_left hP
theorem generalOptimalCovDist_of_gt {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_hi : Measure (ι → ℝ)) {Pt P : ℝ} (hP : Pt < P) :
    generalOptimalCovDist U_max ν_hi Pt P =
      principalEigenspaceDiagDist U_max ν_hi := ite_eq_right hP.not_ge
theorem generalOptimalCovDist_of_ge {M : ℕ} {ι : Type*} [Fintype ι]
    (U_max : Matrix (Fin M) ι ℂ) (ν_hi : Measure (ι → ℝ)) {Pt P : ℝ} (hPt : 0 < Pt)
    (hP : Pt ≤ P) :
    generalOptimalCovDist U_max ν_hi Pt P = principalEigenspaceDiagDist U_max ν_hi := by
  rcases eq_or_lt_of_le hP with rfl | hlt
  · rw [generalOptimalCovDist_of_le U_max ν_hi le_rfl, twoPointWeight₁_zero_left,
      twoPointWeight₂_zero_left, sub_self, zero_div, div_self hPt.ne', ENNReal.ofReal_zero,
      ENNReal.ofReal_one, zero_smul, one_smul, zero_add]
  · exact generalOptimalCovDist_of_gt U_max ν_hi hlt

private lemma neg_covSensingCost_le_tangent_zero {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) :
    ∀ R ∈ psdCovSet M, -covSensingCost pFA A2Bar T N0 Hs R ≤
      maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) 0 +
        maxDetectionCurveDeriv pFA (maxChannelGain A2Bar T N0 Hs) Pt * covPowerResource R := by
  intro R hR
  refine (neg_covSensingCost_le_maxDetectionCurve hp0 (lt_one_of_lt_exp_neg_two hp2) hA.le hT hN0
    Hs hR).trans ?_
  have h2 := maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt
    (covPowerResource_nonneg_of_posSemidef ((mem_psdCovSet_iff).mp hR))
  rwa [tangentEnvelopeLine_def] at h2

/-- **Global sensing optimality of `generalOptimalCovDist` for $0 \le P \le P_{\mathrm{t}}$
(Eq. (33))**. -/
theorem isSensingOptimalDist_generalOptimalCovDist_of_le {Ns M : ℕ} [Nonempty (Fin M)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP0 : 0 ≤ P) (hPPt : P ≤ Pt)
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {ν_Pt : Measure (ι → ℝ)} [IsProbabilityMeasure ν_Pt]
    (hν : ∀ᵐ d ∂ν_Pt, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = Pt) :
    IsProbabilityMeasure (generalOptimalCovDist U_max ν_Pt Pt P) ∧
      expectedResourceCost covPowerResource (generalOptimalCovDist U_max ν_Pt Pt P) = P ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
          (generalOptimalCovDist U_max ν_Pt Pt P) =
        -tangentEnvelopeLine pFA (maxChannelGain A2Bar T N0 Hs) Pt P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs) covPowerResource P
        (generalOptimalCovDist U_max ν_Pt Pt P) := by
  have hp1 := lt_one_of_lt_exp_neg_two hp2
  obtain ⟨hPt_pos, hPt_tan⟩ := (isTangentPoint_iff _ _ _).mp hPt
  let α := maxChannelGain A2Bar T N0 Hs; let μ_hi := principalEigenspaceDiagDist U_max ν_Pt
  have hw₁ := twoPointWeight₁_nonneg hPt_pos hPPt; have hw₂ := twoPointWeight₂_nonneg hPt_pos hP0
  obtain ⟨_, hae_psd_hi, hint_cost_hi, hint_pow_hi, hpow_hi, hcost_hi⟩ :=
    eval_principalEigenspaceDiagDist pFA A2Bar T N0 Pt Hs hU hEig hν
  rw [generalOptimalCovDist_of_le U_max ν_Pt hPPt]
  let μ := ENNReal.ofReal (twoPointWeight₁ 0 Pt P) •
      Measure.dirac (0 : Matrix (Fin M) (Fin M) ℂ) +
    ENNReal.ofReal (twoPointWeight₂ 0 Pt P) • μ_hi
  have hprob : IsProbabilityMeasure μ := ⟨by
    simp only [μ, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_add hw₁ hw₂, twoPointWeight₁_add_twoPointWeight₂ hPt_pos.ne P,
      ENNReal.ofReal_one]⟩
  have hnull_hi : μ_hi (psdCovSet M)ᶜ = 0 := ae_iff.mp hae_psd_hi
  have hae_psd : ∀ᵐ R ∂μ, R ∈ psdCovSet M := by
    rw [ae_iff]; change μ (psdCovSet M)ᶜ = 0; dsimp only [μ]
    rw [add_apply, smul_apply, smul_apply,
      Measure.dirac_apply' _ (measurableSet_psdCovSet M).compl,
      Set.indicator_of_notMem (Set.notMem_compl_iff.mpr
        ((mem_psdCovSet_iff).mpr Matrix.PosSemidef.zero)),
      hnull_hi, smul_eq_mul, smul_eq_mul, mul_zero, mul_zero, zero_add]
  have hint0 {f : Matrix (Fin M) (Fin M) ℂ → ℝ} :
      Integrable f (ENNReal.ofReal (twoPointWeight₁ 0 Pt P) • Measure.dirac 0) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  have hpow : expectedResourceCost covPowerResource μ = P := by
    rw [expectedResourceCost_def,
      integral_add_measure hint0 (hint_pow_hi.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, covPowerResource_zero,
      ← expectedResourceCost_def, hpow_hi, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂, mul_zero, zero_add,
      twoPointWeight₂_zero_left, div_mul_cancel₀ _ hPt_pos.ne']
  have hcost : expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs) μ =
      -tangentEnvelopeLine pFA α Pt P := by
    rw [expectedSensingMetric_def,
      integral_add_measure hint0 (hint_cost_hi.smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure, integral_dirac, covSensingCost_zero,
      ← expectedSensingMetric_def, hcost_hi, smul_eq_mul, smul_eq_mul,
      ENNReal.toReal_ofReal hw₁, ENNReal.toReal_ofReal hw₂, tangentEnvelopeLine_def,
      twoPointWeight₁_zero_left, twoPointWeight₂_zero_left, maxDetectionCurve_zero, ← hPt_tan,
      maxDetectionCurve_zero]
    field_simp [hPt_pos.ne']; ring
  have hfeas : IsSensingCostFeasible (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ := (isSensingCostFeasible_iff _ _ _ _ _).mpr ⟨hprob, hae_psd,
    integrable_add_measure.mpr ⟨hint0, hint_cost_hi.smul_measure ENNReal.ofReal_ne_top⟩,
    integrable_add_measure.mpr ⟨hint0, hint_pow_hi.smul_measure ENNReal.ofReal_ne_top⟩, hpow.le⟩
  refine ⟨hprob, hpow, hcost, (isSensingOptimalDist_iff _ _ _ _ _).mpr ⟨hfeas, fun μ' hμ' ↦ ?_⟩⟩
  rw [hcost, tangentEnvelopeLine_def]
  exact neg_affine_le_expectedSensingMetric_aux
    (maxDetectionCurveDeriv_pos hp0 hp1 hα hPt_pos.le).le
    (neg_covSensingCost_le_tangent_zero hp0 hp2 hA hT hN0 Hs hα hPt) hμ'

private lemma isSensingOptimalDist_principalEigenspaceDiagDist_of_tangent {Ns M : ℕ}
    [Nonempty (Fin M)] {ι : Type*} [Fintype ι] [DecidableEq ι] {pFA A2Bar T N0 P : ℝ}
    (hp0 : 0 < pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (hα : 0 < maxChannelGain A2Bar T N0 Hs) (hP0 : 0 ≤ P)
    (hupper_curve : ∀ P' ≥ 0, maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P' ≤
      maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P +
        maxDetectionCurveDeriv pFA (maxChannelGain A2Bar T N0 Hs) P * (P' - P))
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {ν_P : Measure (ι → ℝ)} [IsProbabilityMeasure ν_P]
    (hν : ∀ᵐ d ∂ν_P, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = P) :
    IsProbabilityMeasure (principalEigenspaceDiagDist U_max ν_P) ∧
      expectedResourceCost covPowerResource (principalEigenspaceDiagDist U_max ν_P) = P ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
          (principalEigenspaceDiagDist U_max ν_P) =
        -maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs) covPowerResource P
        (principalEigenspaceDiagDist U_max ν_P) := by
  let α := maxChannelGain A2Bar T N0 Hs
  obtain ⟨hprob, hae_psd, hint_cost, hint_pow, hpow, hcost⟩ :=
    eval_principalEigenspaceDiagDist pFA A2Bar T N0 P Hs hU hEig hν
  have hfeas := (isSensingCostFeasible_iff (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
    covPowerResource P (principalEigenspaceDiagDist U_max ν_P)).mpr
      ⟨hprob, hae_psd, hint_cost, hint_pow, hpow.le⟩
  refine ⟨hprob, hpow, hcost, (isSensingOptimalDist_iff _ _ _ _ _).mpr ⟨hfeas, fun μ' hμ' ↦ ?_⟩⟩
  let slope := maxDetectionCurveDeriv pFA α P
  let lam := maxDetectionCurve pFA α P - slope * P
  have hupper : ∀ R ∈ psdCovSet M,
      -covSensingCost pFA A2Bar T N0 Hs R ≤ lam + slope * covPowerResource R := fun R hR ↦ by
    have h1 := neg_covSensingCost_le_maxDetectionCurve hp0 hp1 hA.le hT hN0 Hs hR
    have h2 := hupper_curve (covPowerResource R)
      (covPowerResource_nonneg_of_posSemidef ((mem_psdCovSet_iff).mp hR))
    dsimp only [lam, slope]; linarith
  rw [hcost, show -maxDetectionCurve pFA α P = -(lam + slope * P) by dsimp only [lam, slope]; ring]
  exact neg_affine_le_expectedSensingMetric_aux
    (maxDetectionCurveDeriv_pos hp0 hp1 hα hP0).le hupper hμ'

/-- **Global sensing optimality of `generalOptimalCovDist` for $P \ge P_{\mathrm{t}}$
(Eq. (33), repaired high-power branch)**. -/
theorem isSensingOptimalDist_generalOptimalCovDist_of_ge {Ns M : ℕ} [Nonempty (Fin M)]
    {ι : Type*} [Fintype ι] [DecidableEq ι] {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP : Pt ≤ P)
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {ν_P : Measure (ι → ℝ)} [IsProbabilityMeasure ν_P]
    (hν : ∀ᵐ d ∂ν_P, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = P) :
    IsProbabilityMeasure (generalOptimalCovDist U_max ν_P Pt P) ∧
      expectedResourceCost covPowerResource (generalOptimalCovDist U_max ν_P Pt P) = P ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
          (generalOptimalCovDist U_max ν_P Pt P) =
        -maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs) covPowerResource P
        (generalOptimalCovDist U_max ν_P Pt P) := by
  obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
  rw [generalOptimalCovDist_of_ge U_max ν_P hPt_pos hP]
  exact isSensingOptimalDist_principalEigenspaceDiagDist_of_tangent hp0
    (lt_one_of_lt_exp_neg_two hp2) hA hT hN0 Hs hα (hPt_pos.le.trans hP)
    (fun _ hP' ↦ maxDetectionCurve_le_add_deriv_mul hp0 hp2 hα hPt hP hP') hU hEig hν

/-- **Global sensing optimality in the global concavity regime ($e^{-2} \le P_{\mathrm{FA}} < 1$)**:
for every $P \ge 0$, `principalEigenspaceDiagDist U_max ν_P` is sensing-optimal on `psdCovSet M`.
-/
theorem isSensingOptimalDist_principalEigenspaceDiagDist_of_exp_neg_two_le {Ns M : ℕ}
    [Nonempty (Fin M)] {ι : Type*} [Fintype ι] [DecidableEq ι] {pFA A2Bar T N0 P : ℝ}
    (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (hα : 0 < maxChannelGain A2Bar T N0 Hs) (hP : 0 ≤ P)
    {U_max : Matrix (Fin M) ι ℂ} (hU : U_maxᴴ * U_max = 1)
    (hEig : (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max)
    {ν_P : Measure (ι → ℝ)} [IsProbabilityMeasure ν_P]
    (hν : ∀ᵐ d ∂ν_P, (∀ k, 0 ≤ d k) ∧ ∑ k, d k = P) :
    IsProbabilityMeasure (principalEigenspaceDiagDist U_max ν_P) ∧
      expectedResourceCost covPowerResource (principalEigenspaceDiagDist U_max ν_P) = P ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
          (principalEigenspaceDiagDist U_max ν_P) =
        -maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs) covPowerResource P
        (principalEigenspaceDiagDist U_max ν_P) :=
  isSensingOptimalDist_principalEigenspaceDiagDist_of_tangent ((Real.exp_pos (-2)).trans_le hp2)
    hp1 hA hT hN0 Hs hα hP
    (fun _ hP' ↦ maxDetectionCurve_le_add_deriv_mul_of_exp_neg_two_le hp2 hp1 hα hP hP')
    hU hEig hν

private lemma eq_dirac_of_ae_eq_gen {α : Type*} [MeasurableSpace α]
    {a : α} {μ : Measure α} [IsProbabilityMeasure μ] (hae : ∀ᵐ x ∂μ, x = a) :
    μ = Measure.dirac a := by
  have hnull : μ {x : α | ¬ x = a} = 0 := ae_iff.mp hae
  ext s hs; rw [Measure.dirac_apply' _ hs]; by_cases ha : a ∈ s
  · rw [Set.indicator_of_mem ha, Pi.one_apply]
    have hcompl : μ sᶜ = 0 :=
      measure_mono_null (t := {x : α | ¬ x = a}) (fun x hx hEq ↦ hx (hEq ▸ ha)) hnull
    have huniv := measure_add_measure_compl (μ := μ) hs
    rwa [hcompl, add_zero, measure_univ] at huniv
  · rw [Set.indicator_of_notMem ha]
    exact measure_mono_null (t := {x : α | ¬ x = a}) (fun x hx hEq ↦ ha (hEq ▸ hx)) hnull

private lemma eq_twoPointMixtureMeasure_of_ae_mem_pair_of_cost {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {x₁ x₂ : α} (hne : x₁ ≠ x₂) (c : α → ℝ) (hc₁ : c x₁ = 0)
    {Pt : ℝ} (hc₂ : c x₂ = Pt) (hPt : 0 < Pt) (P : ℝ) {μ : Measure α} [IsProbabilityMeasure μ]
    (hpair : ∀ᵐ x ∂μ, x = x₁ ∨ x = x₂) (hmean : expectedResourceCost c μ = P) :
    μ = twoPointMixtureMeasure 0 Pt P x₁ x₂ := by
  have hs₂ : MeasurableSet ({x₂} : Set α) := measurableSet_singleton x₂
  have hnull_compl : μ ({x₁, x₂} : Set α)ᶜ = 0 := by
    rw [ae_iff] at hpair; convert hpair using 2; ext x; simp
  have hdecomp : μ = μ {x₁} • Measure.dirac x₁ + μ {x₂} • Measure.dirac x₂ := by
    ext s hs
    have hsplit : μ s = μ (s ∩ {x₁, x₂}) + μ (s \ {x₁, x₂}) :=
      (measure_inter_add_sdiff s (hs₂.insert x₁)).symm
    have hs_diff : μ (s \ {x₁, x₂}) = 0 :=
      nonpos_iff_eq_zero.mp ((measure_mono (Set.sdiff_subset_compl s _)).trans_eq hnull_compl)
    have hinter_eq : s ∩ {x₁, x₂} = (s ∩ {x₁}) ∪ (s ∩ {x₂}) := by ext y; simp [and_or_left]
    have hinter_disj : Disjoint (s ∩ {x₁}) (s ∩ {x₂}) :=
      Set.disjoint_left.mpr fun _ hy₁ hy₂ ↦ hne (hy₁.2.symm.trans hy₂.2)
    rw [hsplit, hs_diff, add_zero, hinter_eq, measure_union hinter_disj (hs.inter hs₂),
      add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.dirac_apply' _ hs, Measure.dirac_apply' _ hs]
    by_cases h1 : x₁ ∈ s <;> by_cases h2 : x₂ ∈ s <;>
      simp [h1, h2, Set.inter_singleton_eq_empty.mpr]
  have hfin₁ := measure_ne_top μ {x₁}; have hfin₂ := measure_ne_top μ {x₂}
  have hsum_real : (μ {x₁}).toReal + (μ {x₂}).toReal = 1 := by
    have h1 : μ {x₁} + μ {x₂} = 1 := by simpa only [measure_univ, add_apply, smul_apply,
      smul_eq_mul, mul_one] using (congrArg (fun m : Measure α ↦ m Set.univ) hdecomp).symm
    have h2 := congrArg ENNReal.toReal h1
    rwa [ENNReal.toReal_add hfin₁ hfin₂, ENNReal.toReal_one] at h2
  have hmean_p : (μ {x₁}).toReal * 0 + (μ {x₂}).toReal * Pt = P := by
    rw [← hmean, expectedResourceCost_def]; conv_rhs => rw [hdecomp]
    rw [integral_add_measure ((integrable_dirac eNorm_lt_top).smul_measure hfin₁)
        ((integrable_dirac eNorm_lt_top).smul_measure hfin₂),
      integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac,
      smul_eq_mul, smul_eq_mul, hc₁, hc₂]
  obtain ⟨hp₁_eq, hp₂_eq⟩ := unique_two_point_prob_weights hPt.ne hsum_real hmean_p
  rw [hdecomp, twoPointMixtureMeasure_def, ← hp₁_eq, ← hp₂_eq,
    ENNReal.ofReal_toReal hfin₁, ENNReal.ofReal_toReal hfin₂]

private lemma exists_principal_eigenvector {Ns M : ℕ} [Nonempty (Fin M)]
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    ∃ u_max : Fin M → ℂ, star u_max ⬝ᵥ u_max = 1 ∧ (Hsᴴ * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max := by
  let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  obtain ⟨i₀, hi₀⟩ := hG.isGreatest_range_eigenvalues_maxEigenvalue.1
  refine ⟨fun j ↦ (hG.eigenvectorUnitary : Matrix (Fin M) (Fin M) ℂ) j i₀,
    dotProduct_star_eigenvectorUnitary_col_self (Hsᴴ * Hs) hG i₀, ?_⟩
  rw [← hi₀]; exact mulVec_eigenvectorUnitary_col (Hsᴴ * Hs) hG i₀

private lemma rankOne_col_unit_and_eig {Ns M : ℕ} [Nonempty (Fin M)]
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : (Hsᴴ * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max) :
    let U_max : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i (_ : Fin 1) ↦ u_max i
    U_maxᴴ * U_max = 1 ∧ (Hsᴴ * Hs) * U_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • U_max := by
  intro U_max; refine ⟨?_, ?_⟩
  · ext a b; fin_cases a; fin_cases b
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, U_max, Matrix.of_apply,
      Matrix.one_apply_eq, Fin.sum_univ_one, dotProduct, Pi.star_apply] using hu
  · ext a b; fin_cases b
    simpa only [Matrix.mul_apply, U_max, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      Pi.smul_apply, Matrix.mulVec, dotProduct] using congr_fun hGu a

private lemma rankOne_dirac_nu_ae {Q : ℝ} (hQ : 0 ≤ Q) :
    ∀ᵐ d ∂(Measure.dirac (fun _ : Fin 1 ↦ Q)), (∀ k : Fin 1, 0 ≤ d k) ∧ ∑ k : Fin 1, d k = Q := by
  rw [ae_dirac_eq]; exact Filter.eventually_pure.mpr ⟨fun _ ↦ hQ, by simp⟩

/-- **General-multiplicity necessity for $0 \le P \le P_{\mathrm{t}}$ ($0 < P_{\mathrm{FA}} <
e^{-2}$)**. -/
theorem ae_eigenspace_of_isSensingOptimalDist_cov_of_le {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP0 : 0 ≤ P) (hPPt : P ≤ Pt)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    μ.map covPowerResource = optimalPowerDist Pt P ∧
      ∀ᵐ R ∂μ, R.PosSemidef ∧ ((Matrix.trace R).re = 0 ∨ (Matrix.trace R).re = Pt) ∧
        (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
          (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * (Matrix.trace R).re := by
  have hp1 := lt_one_of_lt_exp_neg_two hp2
  obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
  let α := maxChannelGain A2Bar T N0 Hs; let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  obtain ⟨u_max, hu, hGu⟩ := exists_principal_eigenvector Hs
  let U_max : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i (_ : Fin 1) ↦ u_max i
  let ν_Pt : Measure (Fin 1 → ℝ) := Measure.dirac (fun _ : Fin 1 ↦ Pt)
  obtain ⟨hU, hEig⟩ := rankOne_col_unit_and_eig Hs hu hGu
  obtain ⟨_, _, hval_eq₀, hopt₀⟩ := isSensingOptimalDist_generalOptimalCovDist_of_le hp0 hp2 hA
    hT hN0 Hs hα hPt hP0 hPPt hU hEig (rankOne_dirac_nu_ae hPt_pos.le)
  have hfeas₀ := ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt₀).1
  let lam := maxDetectionCurve pFA α 0; let slope := maxDetectionCurveDeriv pFA α Pt
  have hslope_pos := maxDetectionCurveDeriv_pos hp0 hp1 hα hPt_pos.le
  have hupper := neg_covSensingCost_le_tangent_zero hp0 hp2 hA hT hN0 Hs hα hPt
  have hval₀ : expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
      (generalOptimalCovDist U_max ν_Pt Pt P) ≤ -(lam + slope * P) := by
    rw [hval_eq₀, tangentEnvelopeLine_def]
  obtain ⟨_, hcomp, hae⟩ :=
    ae_mem_tangentContactSet_of_isSensingOptimalDist hslope_pos.le hupper hfeas₀ hval₀ hopt
  have hprob : IsProbabilityMeasure μ := ((isSensingCostFeasible_iff _ _ _ _ _).mp
    ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1).1
  have hmean : expectedResourceCost covPowerResource μ = P :=
    (mul_eq_zero.mp hcomp).resolve_left hslope_pos.ne' |> sub_eq_zero.mp
  have hae_res : ∀ᵐ R ∂μ, R.PosSemidef ∧ ((Matrix.trace R).re = 0 ∨ (Matrix.trace R).re = Pt) ∧
      (Matrix.trace (Hs.conjTranspose * Hs * R)).re = hG.maxEigenvalue * (Matrix.trace R).re := by
    filter_upwards [hae] with R ⟨hR, heq, _, _⟩
    have hR_psd := (mem_psdCovSet_iff).mp hR
    have htr_nn := covPowerResource_nonneg_of_posSemidef hR_psd
    have h1 := neg_covSensingCost_le_maxDetectionCurve hp0 hp1 hA.le hT hN0 Hs hR
    have h2 := maxDetectionCurve_le_tangentEnvelopeLine hp0 hp2 hα hPt htr_nn
    rw [tangentEnvelopeLine_def] at h2
    have h_line : maxDetectionCurve pFA α (covPowerResource R) =
        tangentEnvelopeLine pFA α Pt (covPowerResource R) := by
      rw [tangentEnvelopeLine_def]; linarith
    exact ⟨hR_psd, (maxDetectionCurve_eq_tangentEnvelopeLine_iff hp0 hp2 hα hPt htr_nn).mp h_line,
      (neg_covSensingCost_eq_maxDetectionCurve_iff hp0 hp1 hA hT hN0 Hs hR).mp (by linarith)⟩
  have hpair_map : ∀ᵐ ξ ∂(μ.map covPowerResource), ξ = 0 ∨ ξ = Pt :=
    (ae_map_iff (measurable_covPowerResource M).aemeasurable
      ((measurableSet_singleton (0 : ℝ)).union (measurableSet_singleton Pt))).mpr
      (hae_res.mono fun _ h ↦ h.2.1)
  have hmean_map : expectedResourceCost id (μ.map covPowerResource) = P := by
    rw [expectedResourceCost_def,
      integral_map (measurable_covPowerResource M).aemeasurable measurable_id.aestronglyMeasurable]
    simpa only [id_eq, expectedResourceCost_def] using hmean
  rw [optimalPowerDist_of_le hPPt]
  exact ⟨eq_twoPointMixtureMeasure_of_ae_mem_pair_of_cost hPt_pos.ne id rfl rfl hPt_pos P
    hpair_map hmean_map, hae_res⟩

/-- **Corollary (General-multiplicity `eigenspaceCov` structure for $0 \le P \le P_{\mathrm{t}}$)**.
-/
theorem ae_eigenspace_struct_of_isSensingOptimalDist_cov_of_le {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP0 : 0 ≤ P) (hPPt : P ≤ Pt)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
    let S_max := {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue}
    ∀ᵐ R ∂μ, R = 0 ∨ ∃ (_ : Fintype S_max) (_ : DecidableEq S_max)
      (U_max : Matrix (Fin M) S_max ℂ) (d : S_max → ℝ), U_maxᴴ * U_max = 1 ∧
      (Hsᴴ * Hs) * U_max = ((hG.maxEigenvalue : ℝ) : ℂ) • U_max ∧
      (∀ k, 0 ≤ d k) ∧ ∑ k, d k = Pt ∧ R = eigenspaceCov U_max d := by
  intro hG S_max
  filter_upwards [(ae_eigenspace_of_isSensingOptimalDist_cov_of_le hp0 hp2 hA hT hN0 Hs hα hPt hP0
    hPPt hopt).2] with R ⟨hR_psd, htr_or, hch_eq⟩
  rcases htr_or with h0 | hPt_eq
  · exact Or.inl (eq_zero_of_posSemidef_of_trace_re_eq_zero hR_psd h0)
  · refine Or.inr (exists_eigenspaceCov_eq_of_maximizes_channelTrace Hs
      ((mem_fixedPowerCovSet_iff).mpr ⟨hR_psd, hPt_eq⟩) ?_)
    rw [trace_channelCov_re_eq, hch_eq, hPt_eq]

private lemma ae_eigenspace_of_isSensingOptimalDist_cov_of_strict_tangent {Ns M : ℕ}
    [Nonempty (Fin M)] {pFA A2Bar T N0 P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs) (hP : 0 ≤ P)
    (hstrict : ∀ P' ≥ 0, P' ≠ P → maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P' <
      maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P +
        maxDetectionCurveDeriv pFA (maxChannelGain A2Bar T N0 Hs) P * (P' - P))
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    μ.map covPowerResource = Measure.dirac P ∧
      ∀ᵐ R ∂μ, R.PosSemidef ∧ (Matrix.trace R).re = P ∧
        (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
          (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * P := by
  let α := maxChannelGain A2Bar T N0 Hs; let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  obtain ⟨u_max, hu, hGu⟩ := exists_principal_eigenvector Hs
  let slope := maxDetectionCurveDeriv pFA α P
  let lam := maxDetectionCurve pFA α P - slope * P
  have hslope_pos := maxDetectionCurveDeriv_pos hp0 hp1 hα hP
  have hupper : ∀ R ∈ psdCovSet M,
      -covSensingCost pFA A2Bar T N0 Hs R ≤ lam + slope * covPowerResource R := fun R hR ↦ by
    have h1 := neg_covSensingCost_le_maxDetectionCurve hp0 hp1 hA.le hT hN0 Hs hR
    have htr_nn := covPowerResource_nonneg_of_posSemidef ((mem_psdCovSet_iff).mp hR)
    by_cases hne : covPowerResource R = P
    · rw [hne] at h1 ⊢; dsimp only [lam, slope]; linarith
    · have h2 := hstrict (covPowerResource R) htr_nn hne; dsimp only [lam, slope]; linarith
  have hfeas₀ := isSensingCostFeasible_dirac (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
    covPowerResource (posSemidef_rankOneOptCov hP u_max) (trace_rankOneOptCov_re P hu).le
  have hval₀ : expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
      (Measure.dirac (rankOneOptCov P u_max)) ≤ -(lam + slope * P) := by
    rw [expectedSensingMetric_dirac, covSensingCost_def,
      detectionProb_rankOneOptCov_eq_maxDetectionCurve pFA A2Bar T N0 P Hs hu hGu]
    dsimp only [lam, slope]; linarith
  obtain ⟨_, _, hae⟩ :=
    ae_mem_tangentContactSet_of_isSensingOptimalDist hslope_pos.le hupper hfeas₀ hval₀ hopt
  have hprob : IsProbabilityMeasure μ := ((isSensingCostFeasible_iff _ _ _ _ _).mp
    ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1).1
  have hae_res : ∀ᵐ R ∂μ, R.PosSemidef ∧ (Matrix.trace R).re = P ∧
      (Matrix.trace (Hs.conjTranspose * Hs * R)).re = hG.maxEigenvalue * P := by
    filter_upwards [hae] with R ⟨hR, heq, _, _⟩
    have hR_psd := (mem_psdCovSet_iff).mp hR
    have htr_nn := covPowerResource_nonneg_of_posSemidef hR_psd
    have h1 := neg_covSensingCost_le_maxDetectionCurve hp0 hp1 hA.le hT hN0 Hs hR
    have hpow_eq : covPowerResource R = P := by
      by_contra hne
      have h2 := hstrict (covPowerResource R) htr_nn hne; dsimp only [lam, slope] at heq; linarith
    have htr_eq := (neg_covSensingCost_eq_maxDetectionCurve_iff hp0 hp1 hA hT hN0 Hs hR).mp
      (by rw [hpow_eq] at heq ⊢; dsimp only [lam, slope] at heq; linarith)
    rw [covPowerResource_def] at hpow_eq; rw [hpow_eq] at htr_eq; exact ⟨hR_psd, hpow_eq, htr_eq⟩
  exact ⟨eq_dirac_of_ae_eq_gen ((ae_map_iff (measurable_covPowerResource M).aemeasurable
    (measurableSet_singleton P)).mpr (hae_res.mono fun _ h ↦ h.2.1)), hae_res⟩

/-- **General-multiplicity necessity for $P \ge P_{\mathrm{t}}$ ($0 < P_{\mathrm{FA}} < e^{-2}$)**.
-/
theorem ae_eigenspace_of_isSensingOptimalDist_cov_of_ge {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP : Pt ≤ P)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    μ.map covPowerResource = Measure.dirac P ∧
      ∀ᵐ R ∂μ, R.PosSemidef ∧ (Matrix.trace R).re = P ∧
        (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
          (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * P := by
  obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
  rcases eq_or_lt_of_le hP with rfl | hlt
  · obtain ⟨hmap, hae⟩ := ae_eigenspace_of_isSensingOptimalDist_cov_of_le hp0 hp2 hA hT hN0 Hs hα
      hPt hPt_pos.le le_rfl hopt
    rw [optimalPowerDist_of_ge hPt_pos le_rfl] at hmap
    have hprob : IsProbabilityMeasure μ := ((isSensingCostFeasible_iff _ _ _ _ _).mp
      ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1).1
    have hae_tr : ∀ᵐ R ∂μ, covPowerResource R = Pt :=
      (ae_map_iff (measurable_covPowerResource M).aemeasurable (measurableSet_singleton Pt)).mp
        (by rw [hmap, ae_dirac_eq]; exact Filter.eventually_pure.mpr rfl)
    refine ⟨hmap, hae.mp (hae_tr.mono fun R htr ⟨hR_psd, _, hch⟩ ↦ ?_)⟩
    rw [covPowerResource_def] at htr; exact ⟨hR_psd, htr, by rwa [htr] at hch⟩
  · exact ae_eigenspace_of_isSensingOptimalDist_cov_of_strict_tangent hp0
      (lt_one_of_lt_exp_neg_two hp2) hA hT hN0 Hs hα (hPt_pos.le.trans hlt.le)
      (fun _ hP' hne ↦ maxDetectionCurve_lt_add_deriv_mul_of_gt hp0 hp2 hα hPt hlt hP' hne) hopt

/-- **Corollary (General-multiplicity `eigenspaceCov` structure for $P \ge P_{\mathrm{t}}$)**. -/
theorem ae_eigenspace_struct_of_isSensingOptimalDist_cov_of_ge {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP : Pt ≤ P)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
    let S_max := {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue}
    ∀ᵐ R ∂μ, ∃ (_ : Fintype S_max) (_ : DecidableEq S_max)
      (U_max : Matrix (Fin M) S_max ℂ) (d : S_max → ℝ), U_maxᴴ * U_max = 1 ∧
      (Hsᴴ * Hs) * U_max = ((hG.maxEigenvalue : ℝ) : ℂ) • U_max ∧
      (∀ k, 0 ≤ d k) ∧ ∑ k, d k = P ∧ R = eigenspaceCov U_max d := by
  intro hG S_max
  exact (ae_eigenspace_of_isSensingOptimalDist_cov_of_ge hp0 hp2 hA hT hN0 Hs hα hPt hP
    hopt).2.mono fun R ⟨hR_psd, htr, hch⟩ ↦ exists_eigenspaceCov_eq_of_maximizes_channelTrace Hs
      ((mem_fixedPowerCovSet_iff).mpr ⟨hR_psd, htr⟩) (by rwa [trace_channelCov_re_eq])

/-- **Unified general-multiplicity necessity for $0 < P_{\mathrm{FA}} < e^{-2}$**. -/
theorem ae_eigenspace_of_isSensingOptimalDist_cov {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP0 : 0 ≤ P)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    (P ≤ Pt → μ.map covPowerResource = optimalPowerDist Pt P ∧
      ∀ᵐ R ∂μ, R.PosSemidef ∧ ((Matrix.trace R).re = 0 ∨ (Matrix.trace R).re = Pt) ∧
        (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
          (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * (Matrix.trace R).re) ∧
    (Pt ≤ P → μ.map covPowerResource = Measure.dirac P ∧
      ∀ᵐ R ∂μ, R.PosSemidef ∧ (Matrix.trace R).re = P ∧
        (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
          (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * P) :=
  ⟨fun hle ↦ ae_eigenspace_of_isSensingOptimalDist_cov_of_le hp0 hp2 hA hT hN0 Hs hα hPt hP0 hle
    hopt,
   fun hge ↦ ae_eigenspace_of_isSensingOptimalDist_cov_of_ge hp0 hp2 hA hT hN0 Hs hα hPt hge hopt⟩

/-- **General-multiplicity necessity in the global concavity regime ($e^{-2} \le P_{\mathrm{FA}} <
1$)**. -/
theorem ae_eigenspace_of_isSensingOptimalDist_cov_of_exp_neg_two_le {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 P : ℝ} (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs) (hP : 0 ≤ P)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    μ.map covPowerResource = Measure.dirac P ∧
      ∀ᵐ R ∂μ, R.PosSemidef ∧ (Matrix.trace R).re = P ∧
        (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
          (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * P :=
  ae_eigenspace_of_isSensingOptimalDist_cov_of_strict_tangent
    ((Real.exp_pos (-2)).trans_le hp2) hp1 hA hT hN0 Hs hα hP
    (fun _ hP' hne ↦ maxDetectionCurve_lt_add_deriv_mul_of_exp_neg_two_le hp2 hp1 hα hP hP' hne)
    hopt

/-- **Corollary (General-multiplicity `eigenspaceCov` structure for $e^{-2} \le P_{\mathrm{FA}} <
1$)**. -/
theorem ae_eigenspace_struct_of_isSensingOptimalDist_cov_of_exp_neg_two_le {Ns M : ℕ}
    [Nonempty (Fin M)] {pFA A2Bar T N0 P : ℝ} (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1)
    (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs) (hP : 0 ≤ P)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
    let S_max := {i : Fin M // hG.eigenvalues i = hG.maxEigenvalue}
    ∀ᵐ R ∂μ, ∃ (_ : Fintype S_max) (_ : DecidableEq S_max)
      (U_max : Matrix (Fin M) S_max ℂ) (d : S_max → ℝ), U_maxᴴ * U_max = 1 ∧
      (Hsᴴ * Hs) * U_max = ((hG.maxEigenvalue : ℝ) : ℂ) • U_max ∧
      (∀ k, 0 ≤ d k) ∧ ∑ k, d k = P ∧ R = eigenspaceCov U_max d := by
  intro hG S_max
  exact (ae_eigenspace_of_isSensingOptimalDist_cov_of_exp_neg_two_le hp2 hp1 hA hT hN0 Hs hα hP
    hopt).2.mono fun R ⟨hR_psd, htr, hch⟩ ↦ exists_eigenspaceCov_eq_of_maximizes_channelTrace Hs
      ((mem_fixedPowerCovSet_iff).mpr ⟨hR_psd, htr⟩) (by rwa [trace_channelCov_re_eq])

end GeneralMultiplicityOptimalCov

/-! ### 3. Multiplicity-1 Eq. (34) and Remark 2 Uniqueness -/

section MultiplicityOneOptimalCov

/-- Multiplicity-1 sensing-optimal transmit covariance distribution
(Eq. (34), repaired per Note 2). -/
noncomputable def optimalRankOneCovDist {M : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) :
    Measure (Matrix (Fin M) (Fin M) ℂ) :=
  if P ≤ Pt then
    twoPointMixtureMeasure 0 Pt P (0 : Matrix (Fin M) (Fin M) ℂ) (rankOneOptCov Pt u_max)
  else Measure.dirac (rankOneOptCov P u_max)
theorem optimalRankOneCovDist_def {M : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) :
    optimalRankOneCovDist Pt P u_max = if P ≤ Pt then
      twoPointMixtureMeasure 0 Pt P (0 : Matrix (Fin M) (Fin M) ℂ) (rankOneOptCov Pt u_max)
      else Measure.dirac (rankOneOptCov P u_max) := by rfl
theorem optimalRankOneCovDist_of_le {M : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) (hP : P ≤ Pt) :
    optimalRankOneCovDist Pt P u_max = twoPointMixtureMeasure 0 Pt P
      (0 : Matrix (Fin M) (Fin M) ℂ) (rankOneOptCov Pt u_max) := ite_eq_left hP
theorem optimalRankOneCovDist_of_gt {M : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) (hP : Pt < P) :
    optimalRankOneCovDist Pt P u_max =
      Measure.dirac (rankOneOptCov P u_max) := ite_eq_right hP.not_ge
theorem optimalRankOneCovDist_of_ge {M : ℕ} {Pt P : ℝ} (u_max : Fin M → ℂ) (hPt : 0 < Pt)
    (hP : Pt ≤ P) :
    optimalRankOneCovDist Pt P u_max = Measure.dirac (rankOneOptCov P u_max) := by
  rcases eq_or_lt_of_le hP with rfl | hlt
  · rw [optimalRankOneCovDist_of_le Pt Pt u_max le_rfl, twoPointMixtureMeasure_def,
      twoPointWeight₁_zero_left, twoPointWeight₂_zero_left, sub_self, zero_div, div_self hPt.ne',
      ENNReal.ofReal_zero, ENNReal.ofReal_one, zero_smul, one_smul, zero_add]
  · exact optimalRankOneCovDist_of_gt Pt P u_max hlt

/-- **Global optimality of `optimalRankOneCovDist` for $0 \le P \le P_{\mathrm{t}}$
(Eq. (34))**. -/
theorem isSensingOptimalDist_optimalRankOneCovDist_of_le {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP0 : 0 ≤ P) (hPPt : P ≤ Pt)
    {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : (Hsᴴ * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max) :
    IsProbabilityMeasure (optimalRankOneCovDist Pt P u_max) ∧
      expectedResourceCost covPowerResource (optimalRankOneCovDist Pt P u_max) = P ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
          (optimalRankOneCovDist Pt P u_max) =
        -tangentEnvelopeLine pFA (maxChannelGain A2Bar T N0 Hs) Pt P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs) covPowerResource P
        (optimalRankOneCovDist Pt P u_max) := by
  obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
  obtain ⟨hU, hEig⟩ := rankOne_col_unit_and_eig Hs hu hGu
  let U_max : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i (_ : Fin 1) ↦ u_max i
  let ν_Pt : Measure (Fin 1 → ℝ) := Measure.dirac (fun _ : Fin 1 ↦ Pt)
  have hgen := isSensingOptimalDist_generalOptimalCovDist_of_le hp0 hp2 hA hT hN0 Hs hα hPt hP0
    hPPt hU hEig (rankOne_dirac_nu_ae hPt_pos.le)
  rwa [show generalOptimalCovDist U_max ν_Pt Pt P = optimalRankOneCovDist Pt P u_max by
    rw [generalOptimalCovDist_of_le U_max ν_Pt hPPt, optimalRankOneCovDist_of_le Pt P u_max hPPt,
      principalEigenspaceDiagDist_fin_one_eq_dirac u_max Pt (ν_P := ν_Pt)
        (by rw [ae_dirac_eq]; simp), twoPointMixtureMeasure_def]] at hgen

/-- **Global optimality of `optimalRankOneCovDist` for $P \ge P_{\mathrm{t}}$
(Eq. (34))**. -/
theorem isSensingOptimalDist_optimalRankOneCovDist_of_ge {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP : Pt ≤ P)
    {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : (Hsᴴ * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max) :
    IsProbabilityMeasure (optimalRankOneCovDist Pt P u_max) ∧
      expectedResourceCost covPowerResource (optimalRankOneCovDist Pt P u_max) = P ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
          (optimalRankOneCovDist Pt P u_max) =
        -maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs) covPowerResource P
        (optimalRankOneCovDist Pt P u_max) := by
  obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
  obtain ⟨hU, hEig⟩ := rankOne_col_unit_and_eig Hs hu hGu
  let U_max : Matrix (Fin M) (Fin 1) ℂ := Matrix.of fun i (_ : Fin 1) ↦ u_max i
  let ν_P : Measure (Fin 1 → ℝ) := Measure.dirac (fun _ : Fin 1 ↦ P)
  have hgen := isSensingOptimalDist_generalOptimalCovDist_of_ge hp0 hp2 hA hT hN0 Hs hα hPt hP
    hU hEig (rankOne_dirac_nu_ae (hPt_pos.le.trans hP))
  rwa [show generalOptimalCovDist U_max ν_P Pt P = optimalRankOneCovDist Pt P u_max by
    rw [generalOptimalCovDist_of_ge U_max ν_P hPt_pos hP,
      optimalRankOneCovDist_of_ge u_max hPt_pos hP,
      principalEigenspaceDiagDist_fin_one_eq_dirac u_max P (ν_P := ν_P)
        (by rw [ae_dirac_eq]; simp)]] at hgen

/-- **Global optimality of $\delta_{P\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}}$ in the
global concavity regime ($e^{-2} \le P_{\mathrm{FA}} < 1$)**. -/
theorem isSensingOptimalDist_dirac_rankOneOptCov_of_exp_neg_two_le {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 P : ℝ} (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs) (hP : 0 ≤ P) {u_max : Fin M → ℂ}
    (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : (Hsᴴ * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max) :
    IsProbabilityMeasure (Measure.dirac (rankOneOptCov P u_max)) ∧
      expectedResourceCost covPowerResource (Measure.dirac (rankOneOptCov P u_max)) = P ∧
      expectedSensingMetric (covSensingCost pFA A2Bar T N0 Hs)
          (Measure.dirac (rankOneOptCov P u_max)) =
        -maxDetectionCurve pFA (maxChannelGain A2Bar T N0 Hs) P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs) covPowerResource P
        (Measure.dirac (rankOneOptCov P u_max)) := by
  obtain ⟨hU, hEig⟩ := rankOne_col_unit_and_eig Hs hu hGu
  let ν_P : Measure (Fin 1 → ℝ) := Measure.dirac (fun _ : Fin 1 ↦ P)
  have hgen := isSensingOptimalDist_principalEigenspaceDiagDist_of_exp_neg_two_le hp2 hp1 hA hT hN0
    Hs hα hP hU hEig (rankOne_dirac_nu_ae hP)
  rwa [principalEigenspaceDiagDist_fin_one_eq_dirac u_max P (ν_P := ν_P)
    (by rw [ae_dirac_eq]; simp)] at hgen

/-- **Remark 2 Support Shrinkage & Full Uniqueness (`sync_icassp.tex:367-379`)**: when $0 <
P_{\mathrm{FA}} < e^{-2}$ and $\lambda_{\max}(\mathbf{H}_{\mathrm{s}}^{\mathrm{H}}
\mathbf{H}_{\mathrm{s}})$ has multiplicity $1$, EVERY sensing-optimal covariance distribution $\mu$
on `psdCovSet M` under budget $P \ge 0$ equals `optimalRankOneCovDist Pt P u_max`. -/
theorem eq_optimalRankOneCovDist_of_isSensingOptimalDist {Ns M : ℕ} [Nonempty (Fin M)]
    {pFA A2Bar T N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar)
    (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar T N0 Hs) Pt) (hP0 : 0 ≤ P) {i₀ : Fin M}
    (hi₀ : (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i₀ =
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    (h_unique : ∀ i : Fin M, i ≠ i₀ →
      (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i <
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    let u_max : Fin M → ℂ := fun j ↦
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvectorUnitary :
        Matrix (Fin M) (Fin M) ℂ) j i₀
    (P ≤ Pt → (∀ᵐ R ∂μ, R = 0 ∨ R = rankOneOptCov Pt u_max) ∧
        μ = optimalRankOneCovDist Pt P u_max) ∧
      (Pt ≤ P → μ = Measure.dirac (rankOneOptCov P u_max)) ∧
      μ = optimalRankOneCovDist Pt P u_max := by
  intro u_max; obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
  let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  have hu := dotProduct_star_eigenvectorUnitary_col_self (Hsᴴ * Hs) hG i₀
  have hprob : IsProbabilityMeasure μ := ((isSensingCostFeasible_iff _ _ _ _ _).mp
    ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1).1
  have h1 : P ≤ Pt → (∀ᵐ R ∂μ, R = 0 ∨ R = rankOneOptCov Pt u_max) ∧
      μ = optimalRankOneCovDist Pt P u_max := by
    intro hle
    obtain ⟨hmap, hae⟩ :=
      ae_eigenspace_of_isSensingOptimalDist_cov_of_le hp0 hp2 hA hT hN0 Hs hα hPt hP0 hle hopt
    have hae_pair : ∀ᵐ R ∂μ, R = 0 ∨ R = rankOneOptCov Pt u_max := by
      filter_upwards [hae] with R ⟨hR_psd, htr_or, hch⟩
      rcases htr_or with h0 | hPt_eq
      · exact Or.inl (eq_zero_of_posSemidef_of_trace_re_eq_zero hR_psd h0)
      · rw [hPt_eq] at hch; exact Or.inr ((eq_rankOneOptCov_of_unique_maxEigenvalue (Hsᴴ * Hs)
          hG hi₀ h_unique hR_psd hPt_eq).mp hch)
    have hmean : expectedResourceCost covPowerResource μ = P := by
      have hid := integral_map (measurable_covPowerResource M).aemeasurable
        measurable_id.aestronglyMeasurable (μ := μ)
      rw [hmap, ← expectedResourceCost_def,
        (isSensingOptimalDist_optimalPowerDist_of_le hp0 hp2 hα hPt hP0 hle).2.1] at hid
      simpa [expectedResourceCost_def] using hid.symm
    have hne : (0 : Matrix (Fin M) (Fin M) ℂ) ≠ rankOneOptCov Pt u_max := fun heq ↦ hPt_pos.ne <| by
      have h0 := congrArg covPowerResource heq
      rwa [covPowerResource_zero, covPowerResource_def, trace_rankOneOptCov_re Pt hu] at h0
    rw [optimalRankOneCovDist_of_le Pt P u_max hle]
    exact ⟨hae_pair, eq_twoPointMixtureMeasure_of_ae_mem_pair_of_cost hne covPowerResource
      (covPowerResource_zero M) (trace_rankOneOptCov_re Pt hu) hPt_pos P hae_pair hmean⟩
  have h2 : Pt ≤ P → μ = Measure.dirac (rankOneOptCov P u_max) := fun hge ↦
    eq_dirac_of_ae_eq_gen ((ae_eigenspace_of_isSensingOptimalDist_cov_of_ge hp0 hp2 hA hT hN0 Hs
      hα hPt hge hopt).2.mono fun R ⟨hR_psd, htr, hch⟩ ↦
        (eq_rankOneOptCov_of_unique_maxEigenvalue (Hsᴴ * Hs) hG hi₀ h_unique hR_psd htr).mp hch)
  refine ⟨h1, h2, ?_⟩
  rcases le_or_gt P Pt with hle | hgt
  · exact (h1 hle).2
  · rw [optimalRankOneCovDist_of_gt Pt P u_max hgt]; exact h2 hgt.le

/-- **Multiplicity-1 uniqueness in the global concavity regime ($e^{-2} \le P_{\mathrm{FA}} <
1$)**: for all $P \ge 0$, every sensing-optimal covariance measure equals
$\delta_{P\mathbf{u}_{\max}\mathbf{u}_{\max}^{\mathrm{H}}}$. -/
theorem eq_dirac_rankOneOptCov_of_isSensingOptimalDist_of_exp_neg_two_le {Ns M : ℕ}
    [Nonempty (Fin M)] {pFA A2Bar T N0 P : ℝ} (hp2 : Real.exp (-2) ≤ pFA) (hp1 : pFA < 1)
    (hA : 0 < A2Bar) (hT : 0 < T) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar T N0 Hs) (hP : 0 ≤ P) {i₀ : Fin M}
    (hi₀ : (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i₀ =
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    (h_unique : ∀ i : Fin M, i ≠ i₀ →
      (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i <
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    {μ : Measure (Matrix (Fin M) (Fin M) ℂ)}
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar T N0 Hs)
      covPowerResource P μ) :
    let u_max : Fin M → ℂ := fun j ↦
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvectorUnitary :
        Matrix (Fin M) (Fin M) ℂ) j i₀
    μ = Measure.dirac (rankOneOptCov P u_max) := by
  intro u_max; let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
  have hprob : IsProbabilityMeasure μ := ((isSensingCostFeasible_iff _ _ _ _ _).mp
    ((isSensingOptimalDist_iff _ _ _ _ _).mp hopt).1).1
  exact eq_dirac_of_ae_eq_gen ((ae_eigenspace_of_isSensingOptimalDist_cov_of_exp_neg_two_le hp2 hp1
    hA hT hN0 Hs hα hP hopt).2.mono fun R ⟨hR_psd, htr, hch⟩ ↦
      (eq_rankOneOptCov_of_unique_maxEigenvalue (Hsᴴ * Hs) hG hi₀ h_unique hR_psd htr).mp hch)

end MultiplicityOneOptimalCov

/-! ### 4. Waveform-Level Problem (20) on `Matrix (Fin M) (Fin T) ℂ` -/

section WaveformLevelProblem

/-- Waveform-level detection sensing cost
$e(\mathbf{X}) = -P_{\mathrm{d}}(\rho(\mathbf{R}_{\mathbf{X}}))$ in Eq. (20).
-/
noncomputable def waveformDetectionCost {Ns M T : ℕ} (pFA A2Bar N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) : ℝ :=
  covSensingCost pFA A2Bar (T : ℝ) N0 Hs (Matrix.sampleCovariance X)
theorem waveformDetectionCost_def {Ns M T : ℕ} (pFA A2Bar N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (X : Matrix (Fin M) (Fin T) ℂ) :
    waveformDetectionCost pFA A2Bar N0 Hs X =
      covSensingCost pFA A2Bar (T : ℝ) N0 Hs (Matrix.sampleCovariance X) := by rfl
private lemma sampleCovariance_zero_local (M T : ℕ) :
    Matrix.sampleCovariance (0 : Matrix (Fin M) (Fin T) ℂ) = 0 := by
  ext i j; simp [Matrix.sampleCovariance_apply]
@[simp, grind =]
theorem waveformDetectionCost_zero {Ns M T : ℕ} (pFA A2Bar N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    waveformDetectionCost pFA A2Bar N0 Hs (0 : Matrix (Fin M) (Fin T) ℂ) = -pFA := by
  rw [waveformDetectionCost_def, sampleCovariance_zero_local, covSensingCost_zero]
private lemma continuous_sampleCovariance (M T : ℕ) :
    Continuous (Matrix.sampleCovariance :
      Matrix (Fin M) (Fin T) ℂ → Matrix (Fin M) (Fin M) ℂ) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ by simp only [Matrix.sampleCovariance_apply]; fun_prop
private lemma measurable_sampleCovariance (M T : ℕ) :
    Measurable (Matrix.sampleCovariance :
      Matrix (Fin M) (Fin T) ℂ → Matrix (Fin M) (Fin M) ℂ) :=
  (continuous_sampleCovariance M T).measurable
theorem measurable_waveformDetectionCost {Ns M T : ℕ} (pFA A2Bar N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    Measurable (waveformDetectionCost pFA A2Bar N0 Hs : Matrix (Fin M) (Fin T) ℂ → ℝ) :=
  (measurable_covSensingCost pFA A2Bar (T : ℝ) N0 Hs).comp (measurable_sampleCovariance M T)

/-- Waveform transmit power cost
$c(\mathbf{X}) = \mathrm{Re}\,\mathrm{Tr}(\mathbf{R}_{\mathbf{X}})$ in Eq. (20).
-/
noncomputable def waveformPowerCost {M T : ℕ} (X : Matrix (Fin M) (Fin T) ℂ) : ℝ :=
  covPowerResource (Matrix.sampleCovariance X)
theorem waveformPowerCost_def {M T : ℕ} (X : Matrix (Fin M) (Fin T) ℂ) :
    waveformPowerCost X = covPowerResource (Matrix.sampleCovariance X) := by rfl
@[simp, grind =]
theorem waveformPowerCost_zero (M T : ℕ) :
    waveformPowerCost (0 : Matrix (Fin M) (Fin T) ℂ) = 0 := by
  rw [waveformPowerCost_def, sampleCovariance_zero_local, covPowerResource_zero]
theorem waveformPowerCost_nonneg {M T : ℕ} (X : Matrix (Fin M) (Fin T) ℂ) :
    0 ≤ waveformPowerCost X := by
  rw [waveformPowerCost_def]
  exact covPowerResource_nonneg_of_posSemidef (Matrix.posSemidef_sampleCovariance X)
theorem continuous_waveformPowerCost (M T : ℕ) :
    Continuous (waveformPowerCost : Matrix (Fin M) (Fin T) ℂ → ℝ) :=
  (continuous_covPowerResource M).comp (continuous_sampleCovariance M T)
theorem measurable_waveformPowerCost (M T : ℕ) :
    Measurable (waveformPowerCost : Matrix (Fin M) (Fin T) ℂ → ℝ) :=
  (continuous_waveformPowerCost M T).measurable

/-- Deterministic rank-one transmit waveform $\mathbf{X}(P, \mathbf{u}_{\max}) \in
\mathbb{C}^{M \times T}$ with identical columns $\sqrt{P}\,\mathbf{u}_{\max}$. -/
noncomputable def rankOneOptWaveform {M T : ℕ} (P : ℝ) (u_max : Fin M → ℂ) :
    Matrix (Fin M) (Fin T) ℂ :=
  Matrix.of fun i _ ↦ ((Real.sqrt P : ℝ) : ℂ) * u_max i
theorem rankOneOptWaveform_def {M T : ℕ} (P : ℝ) (u_max : Fin M → ℂ) :
    rankOneOptWaveform P u_max =
      Matrix.of (fun i (_ : Fin T) ↦ ((Real.sqrt P : ℝ) : ℂ) * u_max i) := by rfl
@[simp, grind =]
theorem rankOneOptWaveform_apply {M T : ℕ} (P : ℝ) (u_max : Fin M → ℂ) (i : Fin M) (t : Fin T) :
    rankOneOptWaveform P u_max i t = ((Real.sqrt P : ℝ) : ℂ) * u_max i := by rfl
@[simp, grind =]
theorem rankOneOptWaveform_zero {M T : ℕ} (u_max : Fin M → ℂ) :
    (rankOneOptWaveform 0 u_max : Matrix (Fin M) (Fin T) ℂ) = 0 := by ext i t; simp

/-- For $T > 0$ and $P \ge 0$, `rankOneOptWaveform P u_max` has sample covariance matrix equal to
`rankOneOptCov P u_max`. -/
theorem sampleCovariance_rankOneOptWaveform {M T : ℕ} (hT : 0 < T) {P : ℝ} (hP : 0 ≤ P)
    (u_max : Fin M → ℂ) :
    Matrix.sampleCovariance (rankOneOptWaveform P u_max : Matrix (Fin M) (Fin T) ℂ) =
      rankOneOptCov P u_max := by
  have hT_ne : (T : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  ext i j
  simp only [Matrix.sampleCovariance_apply, rankOneOptWaveform_apply, rankOneOptCov_apply,
    Fintype.card_fin, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_natCast, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, star_mul',
    RCLike.star_def, Complex.conj_ofReal]
  have hsq : (Real.sqrt P : ℂ) * (Real.sqrt P : ℂ) = (P : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hP]
  calc _ = ((1 / (T : ℂ)) * (T : ℂ)) *
      (((Real.sqrt P : ℂ) * (Real.sqrt P : ℂ)) * (u_max i * (starRingEnd ℂ) (u_max j))) := by ring
    _ = (P : ℂ) * (u_max i * (starRingEnd ℂ) (u_max j)) := by
      rw [one_div_mul_cancel hT_ne, one_mul, hsq]

/-- Optimal rank-one waveform distribution on $\mathbb{C}^{M \times T}$ solving Problem (20)
across all $M, T > 0$. -/
noncomputable def optimalRankOneWaveformDist {M T : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) :
    Measure (Matrix (Fin M) (Fin T) ℂ) :=
  if P ≤ Pt then
    twoPointMixtureMeasure 0 Pt P (0 : Matrix (Fin M) (Fin T) ℂ) (rankOneOptWaveform Pt u_max)
  else Measure.dirac (rankOneOptWaveform P u_max)
theorem optimalRankOneWaveformDist_def {M T : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) :
    (optimalRankOneWaveformDist Pt P u_max : Measure (Matrix (Fin M) (Fin T) ℂ)) =
      if P ≤ Pt then
        twoPointMixtureMeasure 0 Pt P (0 : Matrix (Fin M) (Fin T) ℂ) (rankOneOptWaveform Pt u_max)
      else Measure.dirac (rankOneOptWaveform P u_max) := by rfl
theorem optimalRankOneWaveformDist_of_le {M T : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) (hP : P ≤ Pt) :
    (optimalRankOneWaveformDist Pt P u_max : Measure (Matrix (Fin M) (Fin T) ℂ)) =
      twoPointMixtureMeasure 0 Pt P (0 : Matrix (Fin M) (Fin T) ℂ)
        (rankOneOptWaveform Pt u_max) := ite_eq_left hP
theorem optimalRankOneWaveformDist_of_gt {M T : ℕ} (Pt P : ℝ) (u_max : Fin M → ℂ) (hP : Pt < P) :
    (optimalRankOneWaveformDist Pt P u_max : Measure (Matrix (Fin M) (Fin T) ℂ)) =
      Measure.dirac (rankOneOptWaveform P u_max) := ite_eq_right hP.not_ge
theorem optimalRankOneWaveformDist_of_ge {M T : ℕ} {Pt P : ℝ} (u_max : Fin M → ℂ) (hPt : 0 < Pt)
    (hP : Pt ≤ P) :
    (optimalRankOneWaveformDist Pt P u_max : Measure (Matrix (Fin M) (Fin T) ℂ)) =
      Measure.dirac (rankOneOptWaveform P u_max) := by
  rcases eq_or_lt_of_le hP with rfl | hlt
  · rw [optimalRankOneWaveformDist_of_le Pt Pt u_max le_rfl, twoPointMixtureMeasure_def,
      twoPointWeight₁_zero_left, twoPointWeight₂_zero_left, sub_self, zero_div, div_self hPt.ne',
      ENNReal.ofReal_zero, ENNReal.ofReal_one, zero_smul, one_smul, zero_add]
  · exact optimalRankOneWaveformDist_of_gt Pt P u_max hlt

/-- Pushing `optimalRankOneWaveformDist Pt P u_max` forward through `Matrix.sampleCovariance`
yields `optimalRankOneCovDist Pt P u_max`. -/
theorem map_sampleCovariance_optimalRankOneWaveformDist {M T : ℕ} (hT : 0 < T) {Pt P : ℝ}
    (hPt : 0 < Pt) (hP : 0 ≤ P) (u_max : Fin M → ℂ) :
    (optimalRankOneWaveformDist Pt P u_max : Measure (Matrix (Fin M) (Fin T) ℂ)).map
        Matrix.sampleCovariance = optimalRankOneCovDist Pt P u_max := by
  have hm := measurable_sampleCovariance M T
  rcases le_or_gt P Pt with hle | hgt
  · rw [optimalRankOneWaveformDist_of_le Pt P u_max hle,
      optimalRankOneCovDist_of_le Pt P u_max hle, twoPointMixtureMeasure_def,
      twoPointMixtureMeasure_def, Measure.map_add _ _ hm, Measure.map_smul _ hm.aemeasurable,
      Measure.map_smul _ hm.aemeasurable, Measure.map_dirac _, Measure.map_dirac _,
      sampleCovariance_zero_local, sampleCovariance_rankOneOptWaveform hT hPt.le u_max]
  · rw [optimalRankOneWaveformDist_of_gt Pt P u_max hgt,
      optimalRankOneCovDist_of_gt Pt P u_max hgt, Measure.map_dirac _,
      sampleCovariance_rankOneOptWaveform hT hP u_max]

private lemma map_sampleCovariance_pow_eq {M T : ℕ} (μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)) :
    (Integrable covPowerResource (μ_wf.map Matrix.sampleCovariance) ↔
      Integrable waveformPowerCost μ_wf) ∧
    expectedResourceCost covPowerResource (μ_wf.map Matrix.sampleCovariance) =
      expectedResourceCost waveformPowerCost μ_wf := by
  have hm := measurable_sampleCovariance M T; have hc := measurable_covPowerResource M
  refine ⟨integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable, ?_⟩
  rw [expectedResourceCost_def, expectedResourceCost_def,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]; rfl

private lemma map_sampleCovariance_cost_eq {Ns M T : ℕ} (pFA A2Bar N0 : ℝ)
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) (μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)) :
    (Integrable (covSensingCost pFA A2Bar (T : ℝ) N0 Hs) (μ_wf.map Matrix.sampleCovariance) ↔
      Integrable (waveformDetectionCost pFA A2Bar N0 Hs) μ_wf) ∧
    expectedSensingMetric (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
        (μ_wf.map Matrix.sampleCovariance) =
      expectedSensingMetric (waveformDetectionCost pFA A2Bar N0 Hs) μ_wf := by
  have hm := measurable_sampleCovariance M T
  have hc := measurable_covSensingCost pFA A2Bar (T : ℝ) N0 Hs
  refine ⟨integrable_map_measure hc.aestronglyMeasurable hm.aemeasurable, ?_⟩
  rw [expectedSensingMetric_def, expectedSensingMetric_def,
    integral_map hm.aemeasurable hc.aestronglyMeasurable]; rfl

/-- Any feasible waveform distribution for Problem (20) pushes forward under
`Matrix.sampleCovariance` to a feasible covariance distribution on `psdCovSet M` with identical
expected power and expected detection cost. -/
theorem map_sampleCovariance_isSensingCostFeasible {Ns M T : ℕ} {pFA A2Bar N0 P : ℝ}
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    (hfeas : IsSensingCostFeasible Set.univ (waveformDetectionCost pFA A2Bar N0 Hs)
      waveformPowerCost P μ_wf) :
    IsSensingCostFeasible (psdCovSet M) (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
        covPowerResource P (μ_wf.map Matrix.sampleCovariance) ∧
      expectedResourceCost covPowerResource (μ_wf.map Matrix.sampleCovariance) =
        expectedResourceCost waveformPowerCost μ_wf ∧
      expectedSensingMetric (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
          (μ_wf.map Matrix.sampleCovariance) =
        expectedSensingMetric (waveformDetectionCost pFA A2Bar N0 Hs) μ_wf := by
  obtain ⟨hprob, _, he_wf, hc_wf, hcost_wf⟩ := (isSensingCostFeasible_iff _ _ _ _ _).mp hfeas
  obtain ⟨hc_iff, hpow_eq⟩ := map_sampleCovariance_pow_eq μ_wf
  obtain ⟨he_iff, hsens_eq⟩ := map_sampleCovariance_cost_eq pFA A2Bar N0 Hs μ_wf
  have hS_map : ∀ᵐ R ∂(μ_wf.map Matrix.sampleCovariance), R ∈ psdCovSet M :=
    (ae_map_iff (measurable_sampleCovariance M T).aemeasurable (measurableSet_psdCovSet M)).mpr
      (Filter.Eventually.of_forall fun X ↦ (mem_psdCovSet_iff).mpr
        (Matrix.posSemidef_sampleCovariance X))
  exact ⟨(isSensingCostFeasible_iff _ _ _ _ _).mpr
    ⟨inferInstance, hS_map, he_iff.mpr he_wf, hc_iff.mpr hc_wf, hpow_eq.symm ▸ hcost_wf⟩,
    hpow_eq, hsens_eq⟩

/-- **Covariance-to-waveform optimality lift**: if `μ_wf.map Matrix.sampleCovariance` solves the
covariance problem on `psdCovSet M`, then `μ_wf` solves Problem (20) on `Set.univ`.
-/
theorem isSensingOptimalDist_waveform_of_map {Ns M T : ℕ} {pFA A2Bar N0 P : ℝ}
    (Hs : Matrix (Fin Ns) (Fin M) ℂ) {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    [IsProbabilityMeasure μ_wf]
    (hopt : IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
      covPowerResource P (μ_wf.map Matrix.sampleCovariance)) :
    IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs) waveformPowerCost P
      μ_wf := by
  obtain ⟨hfeas_map, hmin_map⟩ := (isSensingOptimalDist_iff _ _ _ _ _).mp hopt
  obtain ⟨_, _, he_map, hc_map, hcost_map⟩ := (isSensingCostFeasible_iff _ _ _ _ _).mp hfeas_map
  obtain ⟨hc_iff, hpow_eq⟩ := map_sampleCovariance_pow_eq μ_wf
  obtain ⟨he_iff, hsens_eq⟩ := map_sampleCovariance_cost_eq pFA A2Bar N0 Hs μ_wf
  have hfeas_wf := (isSensingCostFeasible_iff Set.univ (waveformDetectionCost pFA A2Bar N0 Hs)
    waveformPowerCost P μ_wf).mpr ⟨‹IsProbabilityMeasure μ_wf›,
      Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _, he_iff.mp he_map, hc_iff.mp hc_map,
      hpow_eq ▸ hcost_map⟩
  refine (isSensingOptimalDist_iff _ _ _ _ _).mpr ⟨hfeas_wf, fun μ'_wf hfeas' ↦ ?_⟩
  obtain ⟨hfeas'_map, _, hsens'_eq⟩ := map_sampleCovariance_isSensingCostFeasible Hs hfeas'
  rw [← hsens_eq, ← hsens'_eq]; exact hmin_map (μ'_wf.map Matrix.sampleCovariance) hfeas'_map

/-- **Global waveform-level optimality of `optimalRankOneWaveformDist` for Problem (20)
(`sync_icassp.tex:276-278`)** in the two-point regime ($0 < P_{\mathrm{FA}} < e^{-2}$). -/
theorem isSensingOptimalDist_optimalRankOneWaveformDist {Ns M T : ℕ} [Nonempty (Fin M)]
    (hT : 0 < T) {pFA A2Bar N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2))
    (hA : 0 < A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar (T : ℝ) N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar (T : ℝ) N0 Hs) Pt) (hP0 : 0 ≤ P)
    {u_max : Fin M → ℂ} (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : (Hsᴴ * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max) :
    IsProbabilityMeasure (optimalRankOneWaveformDist Pt P u_max :
        Measure (Matrix (Fin M) (Fin T) ℂ)) ∧
      expectedResourceCost waveformPowerCost
          (optimalRankOneWaveformDist Pt P u_max : Measure (Matrix (Fin M) (Fin T) ℂ)) = P ∧
      IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs) waveformPowerCost P
        (optimalRankOneWaveformDist Pt P u_max : Measure (Matrix (Fin M) (Fin T) ℂ)) := by
  let μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ) := optimalRankOneWaveformDist Pt P u_max
  obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
  have hT_real : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hprob : IsProbabilityMeasure μ_wf := by
    rcases le_or_gt P Pt with hle | hgt
    · rw [show μ_wf = _ from optimalRankOneWaveformDist_of_le Pt P u_max hle]
      exact isProbabilityMeasure_twoPointMixtureMeasure hPt_pos hP0 hle _ _
    · rw [show μ_wf = _ from optimalRankOneWaveformDist_of_gt Pt P u_max hgt]; infer_instance
  have hmap : μ_wf.map Matrix.sampleCovariance = optimalRankOneCovDist Pt P u_max :=
    map_sampleCovariance_optimalRankOneWaveformDist (M := M) (T := T) hT hPt_pos hP0 u_max
  have hcov : expectedResourceCost covPowerResource (optimalRankOneCovDist Pt P u_max) = P ∧
      IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
        covPowerResource P (optimalRankOneCovDist Pt P u_max) := by
    rcases le_or_gt P Pt with hle | hgt
    · have h := isSensingOptimalDist_optimalRankOneCovDist_of_le hp0 hp2 hA hT_real hN0 Hs hα hPt
        hP0 hle hu hGu; exact ⟨h.2.1, h.2.2.2⟩
    · have h := isSensingOptimalDist_optimalRankOneCovDist_of_ge hp0 hp2 hA hT_real hN0 Hs hα hPt
        hgt.le hu hGu; exact ⟨h.2.1, h.2.2.2⟩
  refine ⟨hprob, ?_, isSensingOptimalDist_waveform_of_map Hs (by rw [hmap]; exact hcov.2)⟩
  rw [← (map_sampleCovariance_pow_eq μ_wf).2, hmap]; exact hcov.1

/-- **Global waveform-level optimality in the global concavity regime ($e^{-2} \le P_{\mathrm{FA}} <
1$)**: $\delta_{\mathbf{X}(P, \mathbf{u}_{\max})}$ solves Problem (20). -/
theorem isSensingOptimalDist_dirac_rankOneOptWaveform_of_exp_neg_two_le {Ns M T : ℕ}
    [Nonempty (Fin M)] (hT : 0 < T) {pFA A2Bar N0 P : ℝ} (hp2 : Real.exp (-2) ≤ pFA)
    (hp1 : pFA < 1) (hA : 0 < A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar (T : ℝ) N0 Hs) (hP : 0 ≤ P) {u_max : Fin M → ℂ}
    (hu : star u_max ⬝ᵥ u_max = 1)
    (hGu : (Hsᴴ * Hs) *ᵥ u_max =
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue : ℂ) • u_max) :
    IsProbabilityMeasure (Measure.dirac (rankOneOptWaveform P u_max :
        Matrix (Fin M) (Fin T) ℂ)) ∧
      expectedResourceCost waveformPowerCost
          (Measure.dirac (rankOneOptWaveform P u_max : Matrix (Fin M) (Fin T) ℂ)) = P ∧
      IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs) waveformPowerCost P
        (Measure.dirac (rankOneOptWaveform P u_max : Matrix (Fin M) (Fin T) ℂ)) := by
  let R_wf : Matrix (Fin M) (Fin T) ℂ := rankOneOptWaveform P u_max
  have hmap : (Measure.dirac R_wf).map Matrix.sampleCovariance =
      Measure.dirac (rankOneOptCov P u_max) := by
    rw [Measure.map_dirac _, sampleCovariance_rankOneOptWaveform hT hP u_max]
  have hcov := isSensingOptimalDist_dirac_rankOneOptCov_of_exp_neg_two_le hp2 hp1 hA
    (Nat.cast_pos.mpr hT) hN0 Hs hα hP hu hGu
  have hpow : expectedResourceCost waveformPowerCost (Measure.dirac R_wf) = P := by
    rw [expectedResourceCost_dirac, waveformPowerCost_def,
      sampleCovariance_rankOneOptWaveform hT hP u_max, covPowerResource_def,
      trace_rankOneOptCov_re P hu]
  exact ⟨Measure.dirac.isProbabilityMeasure, hpow,
    isSensingOptimalDist_waveform_of_map Hs (by rw [hmap]; exact hcov.2.2.2)⟩

/-- **Universal waveform-to-covariance necessity for Problem (20)**: for ANY
$T > 0$, every waveform distribution $\mu_{\mathrm{wf}}$ solving Problem (20) pushes
forward via `Matrix.sampleCovariance` to an optimal covariance distribution on `psdCovSet M`. -/
theorem isSensingOptimalDist_map_sampleCovariance_of_waveform {Ns M T : ℕ} [Nonempty (Fin M)]
    (hT : 0 < T) {pFA A2Bar N0 P : ℝ} (hp0 : 0 < pFA) (hp1 : pFA < 1) (hA : 0 < A2Bar)
    (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar (T : ℝ) N0 Hs) (hP : 0 ≤ P)
    {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    (hopt_wf : IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs)
      waveformPowerCost P μ_wf) :
    IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
      covPowerResource P (μ_wf.map Matrix.sampleCovariance) := by
  have hT_real : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  obtain ⟨u_max, hu, hGu⟩ := exists_principal_eigenvector Hs
  have hex_witness : ∃ μ_star_wf : Measure (Matrix (Fin M) (Fin T) ℂ),
      IsSensingCostFeasible Set.univ (waveformDetectionCost pFA A2Bar N0 Hs) waveformPowerCost P
        μ_star_wf ∧ IsSensingOptimalDist (psdCovSet M) (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
        covPowerResource P (μ_star_wf.map Matrix.sampleCovariance) := by
    rcases lt_or_ge pFA (Real.exp (-2)) with hp2 | hp2
    · obtain ⟨Pt, hPt, _⟩ := existsUnique_isTangentPoint hp0 hp2 hα
      obtain ⟨hPt_pos, _⟩ := (isTangentPoint_iff _ _ _).mp hPt
      refine ⟨optimalRankOneWaveformDist Pt P u_max, ((isSensingOptimalDist_iff _ _ _ _ _).mp
        (isSensingOptimalDist_optimalRankOneWaveformDist hT hp0 hp2 hA hN0 Hs hα hPt
          hP hu hGu).2.2).1, ?_⟩
      rw [map_sampleCovariance_optimalRankOneWaveformDist (M := M) (T := T) hT hPt_pos hP u_max]
      rcases le_or_gt P Pt with hle | hgt
      · exact (isSensingOptimalDist_optimalRankOneCovDist_of_le hp0 hp2 hA hT_real hN0 Hs hα hPt
          hP hle hu hGu).2.2.2
      · exact (isSensingOptimalDist_optimalRankOneCovDist_of_ge hp0 hp2 hA hT_real hN0 Hs hα hPt
          hgt.le hu hGu).2.2.2
    · refine ⟨Measure.dirac (rankOneOptWaveform P u_max), ((isSensingOptimalDist_iff _ _ _ _ _).mp
        (isSensingOptimalDist_dirac_rankOneOptWaveform_of_exp_neg_two_le hT hp2 hp1 hA hN0 Hs hα
          hP hu hGu).2.2).1, ?_⟩
      rw [Measure.map_dirac _, sampleCovariance_rankOneOptWaveform hT hP u_max]
      exact (isSensingOptimalDist_dirac_rankOneOptCov_of_exp_neg_two_le hp2 hp1 hA hT_real hN0 Hs
        hα hP hu hGu).2.2.2
  obtain ⟨μ_star_wf, hfeas_star_wf, hopt_star_cov⟩ := hex_witness
  obtain ⟨hfeas_wf, hmin_wf⟩ := (isSensingOptimalDist_iff _ _ _ _ _).mp hopt_wf
  obtain ⟨hfeas_map, _, hsens_eq⟩ := map_sampleCovariance_isSensingCostFeasible Hs hfeas_wf
  obtain ⟨_, _, hsens_star_eq⟩ := map_sampleCovariance_isSensingCostFeasible Hs hfeas_star_wf
  refine (isSensingOptimalDist_iff _ _ _ _ _).mpr ⟨hfeas_map, fun μ'_cov hfeas'_cov ↦ ?_⟩
  have hle1 : expectedSensingMetric (covSensingCost pFA A2Bar (T : ℝ) N0 Hs)
      (μ_wf.map Matrix.sampleCovariance) ≤ expectedSensingMetric
      (covSensingCost pFA A2Bar (T : ℝ) N0 Hs) (μ_star_wf.map Matrix.sampleCovariance) := by
    rw [hsens_eq, hsens_star_eq]; exact hmin_wf μ_star_wf hfeas_star_wf
  exact hle1.trans (((isSensingOptimalDist_iff _ _ _ _ _).mp hopt_star_cov).2 μ'_cov hfeas'_cov)

/-- **Corollary (Multiplicity-1 waveform covariance uniqueness, $0 < P_{\mathrm{FA}} < e^{-2}$)**.
-/
theorem map_sampleCovariance_eq_optimalRankOneCovDist_of_isSensingOptimalDist {Ns M T : ℕ}
    [Nonempty (Fin M)] (hT : 0 < T) {pFA A2Bar N0 Pt P : ℝ} (hp0 : 0 < pFA)
    (hp2 : pFA < Real.exp (-2)) (hA : 0 < A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar (T : ℝ) N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar (T : ℝ) N0 Hs) Pt) (hP0 : 0 ≤ P) {i₀ : Fin M}
    (hi₀ : (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i₀ =
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    (h_unique : ∀ i : Fin M, i ≠ i₀ →
      (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i <
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    (hopt_wf : IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs)
      waveformPowerCost P μ_wf) :
    let u_max : Fin M → ℂ := fun j ↦
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvectorUnitary :
        Matrix (Fin M) (Fin M) ℂ) j i₀
    μ_wf.map Matrix.sampleCovariance = optimalRankOneCovDist Pt P u_max :=
  (eq_optimalRankOneCovDist_of_isSensingOptimalDist hp0 hp2 hA (Nat.cast_pos.mpr hT) hN0 Hs hα
    hPt hP0 hi₀ h_unique (isSensingOptimalDist_map_sampleCovariance_of_waveform hT hp0
      (lt_one_of_lt_exp_neg_two hp2) hA hN0 Hs hα hP0 hopt_wf)).2.2

/-- **Corollary (Multiplicity-1 waveform covariance uniqueness, $e^{-2} \le P_{\mathrm{FA}} <
1$)**. -/
theorem map_sampleCovariance_eq_dirac_rankOneOptCov_of_isSensingOptimalDist_of_exp_neg_two_le
    {Ns M T : ℕ} [Nonempty (Fin M)] (hT : 0 < T) {pFA A2Bar N0 P : ℝ} (hp2 : Real.exp (-2) ≤ pFA)
    (hp1 : pFA < 1) (hA : 0 < A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar (T : ℝ) N0 Hs) (hP0 : 0 ≤ P) {i₀ : Fin M}
    (hi₀ : (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i₀ =
      (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    (h_unique : ∀ i : Fin M, i ≠ i₀ →
      (Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvalues i <
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue)
    {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    (hopt_wf : IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs)
      waveformPowerCost P μ_wf) :
    let u_max : Fin M → ℂ := fun j ↦
      ((Matrix.isHermitian_conjTranspose_mul_self Hs).eigenvectorUnitary :
        Matrix (Fin M) (Fin M) ℂ) j i₀
    μ_wf.map Matrix.sampleCovariance = Measure.dirac (rankOneOptCov P u_max) :=
  eq_dirac_rankOneOptCov_of_isSensingOptimalDist_of_exp_neg_two_le hp2 hp1 hA
    (Nat.cast_pos.mpr hT) hN0 Hs hα hP0 hi₀ h_unique
    (isSensingOptimalDist_map_sampleCovariance_of_waveform hT ((Real.exp_pos (-2)).trans_le hp2)
      hp1 hA hN0 Hs hα hP0 hopt_wf)

private lemma continuous_channelGramTrace_re {Ns M : ℕ} (Hs : Matrix (Fin Ns) (Fin M) ℂ) :
    Continuous (fun R : Matrix (Fin M) (Fin M) ℂ ↦
      (Matrix.trace (Hs.conjTranspose * Hs * R)).re) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Complex.re_sum]; fun_prop

private lemma ae_waveform_of_ae_cov_eq {Ns M T : ℕ} [Nonempty (Fin M)]
    {Hs : Matrix (Fin Ns) (Fin M) ℂ} {Q : ℝ} {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    (hae : ∀ᵐ R ∂(μ_wf.map Matrix.sampleCovariance), R.PosSemidef ∧ (Matrix.trace R).re = Q ∧
      (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * Q) :
    ∀ᵐ X ∂μ_wf, (Matrix.trace (Hs.conjTranspose * Hs * Matrix.sampleCovariance X)).re =
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * Q ∧
      (Matrix.trace (Matrix.sampleCovariance X)).re = Q := by
  have hm := measurable_sampleCovariance M T
  have h1 : MeasurableSet {R : Matrix (Fin M) (Fin M) ℂ |
      (Matrix.trace (Hs.conjTranspose * Hs * R)).re =
        (Matrix.isHermitian_conjTranspose_mul_self Hs).maxEigenvalue * Q} :=
    (isClosed_eq (continuous_channelGramTrace_re Hs) continuous_const).measurableSet
  have h2 : MeasurableSet {R : Matrix (Fin M) (Fin M) ℂ | (Matrix.trace R).re = Q} :=
    (isClosed_eq (continuous_covPowerResource M) continuous_const).measurableSet
  exact ((ae_map_iff hm.aemeasurable h1).mp (hae.mono fun _ h ↦ h.2.2)).and
    ((ae_map_iff hm.aemeasurable h2).mp (hae.mono fun _ h ↦ h.2.1))

/-- **Corollary (General-multiplicity waveform necessity, $0 < P_{\mathrm{FA}} < e^{-2}$)**. -/
theorem ae_eigenspace_of_isSensingOptimalDist_waveform {Ns M T : ℕ} [Nonempty (Fin M)]
    (hT : 0 < T) {pFA A2Bar N0 Pt P : ℝ} (hp0 : 0 < pFA) (hp2 : pFA < Real.exp (-2))
    (hA : 0 < A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar (T : ℝ) N0 Hs)
    (hPt : IsTangentPoint pFA (maxChannelGain A2Bar (T : ℝ) N0 Hs) Pt) (hP0 : 0 ≤ P)
    {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    (hopt_wf : IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs)
      waveformPowerCost P μ_wf) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
    (P ≤ Pt → μ_wf.map waveformPowerCost = optimalPowerDist Pt P ∧ ∀ᵐ X ∂μ_wf,
      (Matrix.trace (Hs.conjTranspose * Hs * Matrix.sampleCovariance X)).re =
        hG.maxEigenvalue * (Matrix.trace (Matrix.sampleCovariance X)).re ∧
      ((Matrix.trace (Matrix.sampleCovariance X)).re = 0 ∨
        (Matrix.trace (Matrix.sampleCovariance X)).re = Pt)) ∧
    (Pt ≤ P → μ_wf.map waveformPowerCost = Measure.dirac P ∧ ∀ᵐ X ∂μ_wf,
      (Matrix.trace (Hs.conjTranspose * Hs * Matrix.sampleCovariance X)).re =
        hG.maxEigenvalue * P ∧ (Matrix.trace (Matrix.sampleCovariance X)).re = P) := by
  intro hG; have hp1 := lt_one_of_lt_exp_neg_two hp2
  have hT_real : 0 < (T : ℝ) := Nat.cast_pos.mpr hT
  have hopt_cov := isSensingOptimalDist_map_sampleCovariance_of_waveform hT hp0 hp1 hA hN0 Hs hα hP0
    hopt_wf
  have hm := measurable_sampleCovariance M T
  have hmap_pow : (μ_wf.map Matrix.sampleCovariance).map covPowerResource =
      μ_wf.map waveformPowerCost := by
    rw [Measure.map_map (measurable_covPowerResource M) hm]; rfl
  refine ⟨fun hle ↦ ?_, fun hge ↦ ?_⟩
  · obtain ⟨hmap, hae⟩ := ae_eigenspace_of_isSensingOptimalDist_cov_of_le hp0 hp2 hA hT_real hN0 Hs
      hα hPt hP0 hle hopt_cov
    have hch : MeasurableSet {R : Matrix (Fin M) (Fin M) ℂ |
        (Matrix.trace (Hs.conjTranspose * Hs * R)).re = hG.maxEigenvalue * (Matrix.trace R).re} :=
      (isClosed_eq (continuous_channelGramTrace_re Hs)
        (continuous_const.mul (continuous_covPowerResource M))).measurableSet
    have htr : MeasurableSet {R : Matrix (Fin M) (Fin M) ℂ |
        (Matrix.trace R).re = 0 ∨ (Matrix.trace R).re = Pt} :=
      ((isClosed_eq (continuous_covPowerResource M) continuous_const).union
        (isClosed_eq (continuous_covPowerResource M) continuous_const)).measurableSet
    exact ⟨hmap_pow.symm.trans hmap,
      ((ae_map_iff hm.aemeasurable hch).mp (hae.mono fun _ h ↦ h.2.2)).and
        ((ae_map_iff hm.aemeasurable htr).mp (hae.mono fun _ h ↦ h.2.1))⟩
  · obtain ⟨hmap, hae⟩ := ae_eigenspace_of_isSensingOptimalDist_cov_of_ge hp0 hp2 hA hT_real hN0 Hs
      hα hPt hge hopt_cov
    exact ⟨hmap_pow.symm.trans hmap, ae_waveform_of_ae_cov_eq hae⟩

/-- **Corollary (General-multiplicity waveform necessity, $e^{-2} \le P_{\mathrm{FA}} < 1$)**:
every optimal waveform distribution concentrates a.e. on the principal eigenspace at power $P$. -/
theorem ae_eigenspace_of_isSensingOptimalDist_waveform_of_exp_neg_two_le {Ns M T : ℕ}
    [Nonempty (Fin M)] (hT : 0 < T) {pFA A2Bar N0 P : ℝ} (hp2 : Real.exp (-2) ≤ pFA)
    (hp1 : pFA < 1) (hA : 0 < A2Bar) (hN0 : 0 < N0) (Hs : Matrix (Fin Ns) (Fin M) ℂ)
    (hα : 0 < maxChannelGain A2Bar (T : ℝ) N0 Hs) (hP0 : 0 ≤ P)
    {μ_wf : Measure (Matrix (Fin M) (Fin T) ℂ)}
    (hopt_wf : IsSensingOptimalDist Set.univ (waveformDetectionCost pFA A2Bar N0 Hs)
      waveformPowerCost P μ_wf) :
    let hG := Matrix.isHermitian_conjTranspose_mul_self Hs
    μ_wf.map waveformPowerCost = Measure.dirac P ∧
      ∀ᵐ X ∂μ_wf, (Matrix.trace (Hs.conjTranspose * Hs * Matrix.sampleCovariance X)).re =
          hG.maxEigenvalue * P ∧ (Matrix.trace (Matrix.sampleCovariance X)).re = P := by
  intro hG; have hp0 := (Real.exp_pos (-2)).trans_le hp2
  have hopt_cov := isSensingOptimalDist_map_sampleCovariance_of_waveform hT hp0 hp1 hA hN0 Hs hα hP0
    hopt_wf
  have hmap_pow : (μ_wf.map Matrix.sampleCovariance).map covPowerResource =
      μ_wf.map waveformPowerCost := by
    rw [Measure.map_map (measurable_covPowerResource M) (measurable_sampleCovariance M T)]; rfl
  obtain ⟨hmap, hae⟩ := ae_eigenspace_of_isSensingOptimalDist_cov_of_exp_neg_two_le hp2 hp1 hA
    (Nat.cast_pos.mpr hT) hN0 Hs hα hP0 hopt_cov
  exact ⟨hmap_pow.symm.trans hmap, ae_waveform_of_ae_cov_eq hae⟩

/-- **Waveform realization of general-multiplicity principal-eigenspace covariances**: for
$T > 0$ and $M \le T$, every `eigenspaceCov U_max d` ($\mathbf{d} \ge \mathbf{0}$) is realized by
a deterministic waveform $\mathbf{X} \in \mathbb{C}^{M \times T}$. -/
theorem exists_waveform_sampleCovariance_eq_eigenspaceCov {M T : ℕ} (hT : 0 < T) (hMT : M ≤ T)
    {ι : Type*} [Fintype ι] (U_max : Matrix (Fin M) ι ℂ) {d : ι → ℝ} (hd : ∀ k, 0 ≤ d k) :
    ∃ X : Matrix (Fin M) (Fin T) ℂ, Matrix.sampleCovariance X = eigenspaceCov U_max d :=
  exists_waveform_sampleCovariance_eq_of_posSemidef hT hMT (posSemidef_eigenspaceCov U_max hd)

end WaveformLevelProblem

end Papers.arxiv_2308_14336
