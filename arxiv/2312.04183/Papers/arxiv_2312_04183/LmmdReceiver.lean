module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amin Radbord, Italo Atzeni, Antti Tölli,
   "Enhanced Uplink Data Detection for Massive MIMO with 1-Bit ADCs: Analysis and Joint
   Detection", arXiv:2312.04183 (v3), https://arxiv.org/abs/2312.04183. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Real
public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2312_04183.ConstellationAndReceivers
public import Papers.arxiv_2312_04183.MrcExpectation

import Mathlib.Probability.Independence.Integration
import TauCeti.MeasureTheory.Function.Sign
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Distributions.TruncatedNormal.Moments

/-!
# Linear Minimum Mean Dispersion (LMMD) Receiver Design and Appendix C Derivations

Formalizes Section IV (`\label{sec:Beam}`, Eqs. `\eqref{eq:V design (1)}`,
`\eqref{eq:V design (2)}`, `\eqref{eq:WLMMD}`, `\eqref{eq:e(x)}`, `\eqref{eq:G(x)}`) and Appendix C
(`\label{sec:App C}`, Eqs. `\eqref{eq:Cyr|x (1) (App)}`, `\eqref{eq:Cyr|x (2) (App)}`,
`\eqref{eq:Ey_n sgn(y_m) (App)}`, `\eqref{eq:Cr|x (2) (App)}`, `\eqref{eq:E[rr^H] (App)}`) of Amin
Radbord, Italo Atzeni, and Antti Tölli, *"Enhanced Uplink Data Detection for Massive MIMO with 1-Bit
ADCs: Analysis and Joint Detection"* (`arXiv:2312.04183v3`).

## Main declarations

* Shifted $\mathcal{N}(0, 1/2)$ moments: `integral_sign_add_gaussianReal_half`,
  `integral_mul_sign_add_gaussianReal_half`, `integral_add_mul_sign_add_gaussianReal_half`,
  `integral_add_mul_sign_add_prod_gaussianReal_half`,
  `integral_sign_add_mul_sign_add_prod_gaussianReal_half`.
* Exact `dataNoiseLaw` conditional moments: `dataSignalMean`, `condUnquantizedDataCov`,
  `condDataMean`, `condCrossDataQuantizedCov`, `condQuantizedDataCov`, `avgQuantizedDataCov`,
  `posSemidef_condQuantizedDataCov`, `posSemidef_avgQuantizedDataCov`, `dataBussgangGain`,
  `dataDistortionVec`, `integral_dataDistortionVec_mul_star_receivedDataVec_dataNoiseLaw`.
* LMMD objectives, `Matrix.pinv` receiver, and optimality: `lmmdUnconstrainedObj`, `mrcTargetVec`,
  `lmmdStochasticDispersion`, `lmmdExactCrossMoment`, `lmmdTargetEnergy`, `lmmdDispersionObjective`,
  `lmmdCrossMoment`, `lmmdReceiver`, `lmmdReceiverExact`,
  `lmmdStochasticDispersion_eq_lmmdDispersionObjective`,
  `lmmdStochasticDispersion_strict_min_of_posDef`,
  `lmmdExactCrossMoment_sub_lmmdCrossMoment_eq_distortion`.
* Non-vacuity ($K = M = \tau = 2$): `posDef_avgQuantizedDataCov_fin_two`, `lmmd_nonvacuity_witness`.
* Formalization notes (`arXiv:2312.04183v3`, Eq. (31) and v1 regression check):
  `literalPaperCondCrossDiag`, `exists_condCrossDataQuantizedCov_diag_ne_literal_paper`,
  `exists_bussgang_condDataMean_ne`, `exists_lmmdCrossMoment_ne_exact_qam16`.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_04183

open scoped Matrix ComplexConjugate Real NNReal ComplexOrder MatrixOrder
open Matrix Complex Real MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability

/-! ### Part 1: 1D and 2D Shifted Gaussian Moments (Appendix C) -/

private abbrev halfVar : ℝ≥0 := ⟨1 / 2, by norm_num⟩
private lemma halfVar_ne_zero : halfVar ≠ 0 := fun h ↦
  absurd (congrArg NNReal.toReal h) (by change (1 / 2 : ℝ) ≠ 0; norm_num)
private lemma abs_sign_le_one (r : ℝ) : |Real.sign r| ≤ 1 := by
  rcases Real.sign_apply_eq r with h | h | h <;> simp [h]
private lemma meas_sign_add (μ : ℝ) : Measurable (fun t : ℝ ↦ Real.sign (μ + t)) :=
  TauCeti.measurable_real_sign.comp (measurable_id.const_add μ)
private lemma sign_add_eq_ind (μ z : ℝ) : Real.sign (μ + z) = (Ioi (-μ)).indicator
    (fun _ ↦ (1 : ℝ)) z - (Iio (-μ)).indicator (fun _ ↦ (1 : ℝ)) z := by
  rcases lt_trichotomy z (-μ) with h | rfl | h
  · simp [Real.sign_of_neg (by linarith : μ + z < 0), notMem_Ioi.mpr h.le, h]
  · simp
  · simp [Real.sign_of_pos (by linarith : 0 < μ + z), h, notMem_Iio.mpr h.le]
private lemma integrable_id_half : Integrable (fun z : ℝ ↦ z) (gaussianReal 0 halfVar) :=
  (memLp_id_gaussianReal' 1 (by simp)).integrable le_rfl
private lemma setIntegral_id_half (s : Set ℝ) {l r : EReal} (hlr : l < r)
    (hs₁ : Real.toEReal ⁻¹' Ioo l r ⊆ s) (hs₂ : s ⊆ Real.toEReal ⁻¹' Icc l r) :
    (∫ z in s, z ∂(gaussianReal 0 halfVar)) = (halfVar : ℝ) *
      (gaussianPDFRealEReal 0 halfVar l - gaussianPDFRealEReal 0 halfVar r) := by
  have hZ := (measureReal_gaussianReal_pos 0 halfVar_ne_zero hlr hs₁).ne'
  have ht := integral_id_truncatedNormalMeasure (m := 0) halfVar_ne_zero hlr hs₁ hs₂
  rw [truncatedNormalMeasure_def, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    ← measureReal_def, smul_eq_mul, zero_add, inv_mul_eq_div, div_eq_div_iff hZ hZ] at ht
  exact mul_right_cancel₀ hZ ht
/-- For $z \sim \mathcal{N}(0, 1/2)$ and $\mu \in \mathbb{R}$,
$\mathbb{E}[\mathrm{sgn}(\mu + z)] = \Phi(\mu)$. -/
theorem integral_sign_add_gaussianReal_half (μ : ℝ) :
    ∫ z, Real.sign (μ + z) ∂(gaussianReal 0 ⟨1 / 2, by norm_num⟩) = phiErf μ := by
  change ∫ z, Real.sign (μ + z) ∂(gaussianReal 0 halfVar) = phiErf μ
  have hna := nullSingletonClass_gaussianReal (μ := 0) halfVar_ne_zero
  rw [integral_congr_ae (ae_of_all _ fun z ↦ sign_add_eq_ind μ z), integral_sub
      ((integrable_const (1 : ℝ)).indicator measurableSet_Ioi)
      ((integrable_const (1 : ℝ)).indicator measurableSet_Iio), integral_indicator
      measurableSet_Ioi, integral_indicator measurableSet_Iio, setIntegral_const,
    setIntegral_const, smul_eq_mul, smul_eq_mul, mul_one, mul_one, measureReal_Ioi_gaussianReal 0
      halfVar_ne_zero (-μ), measureReal_congr Iio_ae_eq_Iic, ← cdf_eq_real, cdf_gaussianReal_eq 0
      halfVar_ne_zero (-μ), show √(2 * (halfVar : ℝ)) = 1 by
        change √(2 * (1 / 2 : ℝ)) = 1; norm_num, sub_zero, div_one, TauCeti.Real.erfc_def,
    TauCeti.Real.erf_neg, ← phiErf_def]; ring
/-- For $z \sim \mathcal{N}(0, 1/2)$ and $\mu \in \mathbb{R}$,
$\mathbb{E}[z\,\mathrm{sgn}(\mu + z)] = \sqrt{\frac{1}{\pi}}\,\exp(-\mu^2)$. -/
theorem integral_mul_sign_add_gaussianReal_half (μ : ℝ) :
    ∫ z, z * Real.sign (μ + z) ∂(gaussianReal 0 ⟨1 / 2, by norm_num⟩) =
      √(1 / π) * Real.exp (-μ ^ 2) := by
  change ∫ z, z * Real.sign (μ + z) ∂(gaussianReal 0 halfVar) = √(1 / π) * Real.exp (-μ ^ 2)
  rw [integral_congr_ae (ae_of_all _ fun z ↦ show z * Real.sign (μ + z) = (Ioi (-μ)).indicator
      (fun x : ℝ ↦ x) z - (Iio (-μ)).indicator (fun x : ℝ ↦ x) z from by
        rw [sign_add_eq_ind]; by_cases h1 : z ∈ Ioi (-μ) <;>
          by_cases h2 : z ∈ Iio (-μ) <;> simp [h1, h2]),
    integral_sub (integrable_id_half.indicator measurableSet_Ioi)
      (integrable_id_half.indicator measurableSet_Iio), integral_indicator measurableSet_Ioi,
    integral_indicator measurableSet_Iio, setIntegral_id_half (Ioi (-μ)) (EReal.coe_lt_top (-μ))
      (fun _ h ↦ EReal.coe_lt_coe_iff.mp h.1) (fun _ h ↦ ⟨EReal.coe_le_coe_iff.mpr h.le, le_top⟩),
    setIntegral_id_half (Iio (-μ)) (EReal.bot_lt_coe (-μ)) (fun _ h ↦ EReal.coe_lt_coe_iff.mp h.2)
      (fun _ h ↦ ⟨bot_le, EReal.coe_le_coe_iff.mpr h.le⟩)]
  simp only [gaussianPDFRealEReal_coe, gaussianPDFRealEReal_top, gaussianPDFRealEReal_bot,
    sub_zero, zero_sub, gaussianPDFReal_def]
  rw [show (halfVar : ℝ) = 1 / 2 from rfl, show (2 * π * (1 / 2 : ℝ)) = π by ring, show
    -(-μ) ^ 2 / (2 * (1 / 2 : ℝ)) = -μ ^ 2 by ring, Real.sqrt_div zero_le_one, Real.sqrt_one,
    one_div]; ring
/-- Diagonal expectation $\mathbb{E}[(\mu + z)\,\mathrm{sgn}(\mu + z)] =
\sqrt{\frac{1}{\pi}}\,\exp(-\mu^2) + \mu\,\Phi(\mu)$ (Eq. `\eqref{eq:Ey_n sgn(y_m) (App)}`). -/
theorem integral_add_mul_sign_add_gaussianReal_half (μ : ℝ) :
    ∫ z, (μ + z) * Real.sign (μ + z) ∂(gaussianReal 0 ⟨1 / 2, by norm_num⟩) =
      √(1 / π) * Real.exp (-μ ^ 2) + μ * phiErf μ := by
  change ∫ z, (μ + z) * Real.sign (μ + z) ∂(gaussianReal 0 halfVar) = _
  have hs : Integrable (fun z : ℝ ↦ Real.sign (μ + z)) (gaussianReal 0 halfVar) :=
    Integrable.of_bound (meas_sign_add μ).aestronglyMeasurable 1 <| ae_of_all _ fun _ ↦ by
      simpa [Real.norm_eq_abs] using abs_sign_le_one _
  have hms : Integrable (fun z : ℝ ↦ z * Real.sign (μ + z)) (gaussianReal 0 halfVar) :=
    integrable_id_half.mono (measurable_id.mul (meas_sign_add μ)).aestronglyMeasurable <|
      ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs, abs_mul] using
        mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le_one _)
  rw [show (fun z : ℝ ↦ (μ + z) * Real.sign (μ + z)) = fun z ↦ μ * Real.sign (μ + z) +
      z * Real.sign (μ + z) from funext fun _ ↦ by ring, integral_add (hs.const_mul μ) hms,
    integral_const_mul, integral_sign_add_gaussianReal_half,
    integral_mul_sign_add_gaussianReal_half]; ring
/-- Off-diagonal expectation $\mathbb{E}[(\mu_n + z_n)\,\mathrm{sgn}(\mu_m + z_m)] =
\mu_n\,\Phi(\mu_m)$ for independent $z_n, z_m \sim \mathcal{N}(0, 1/2)$
(Eq. `\eqref{eq:Ey_n sgn(y_m) (App)}`). -/
theorem integral_add_mul_sign_add_prod_gaussianReal_half (μ_n μ_m : ℝ) :
    ∫ z : ℝ × ℝ, (μ_n + z.1) * Real.sign (μ_m + z.2)
      ∂((gaussianReal 0 ⟨1 / 2, by norm_num⟩).prod (gaussianReal 0 ⟨1 / 2, by norm_num⟩)) =
      μ_n * phiErf μ_m := by
  change ∫ z : ℝ × ℝ, (fun x ↦ μ_n + x) z.1 * (fun y ↦ Real.sign (μ_m + y)) z.2
    ∂((gaussianReal 0 halfVar).prod (gaussianReal 0 halfVar)) = μ_n * phiErf μ_m
  rw [integral_prod_mul (fun x : ℝ ↦ μ_n + x) (fun y ↦ Real.sign (μ_m + y)),
    integral_sign_add_gaussianReal_half, integral_add (integrable_const μ_n) integrable_id_half,
    integral_const, Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul,
    integral_id_gaussianReal, add_zero]
/-- For independent $z_n, z_m \sim \mathcal{N}(0, 1/2)$,
$\mathbb{E}[\mathrm{sgn}(\mu_n + z_n)\,\mathrm{sgn}(\mu_m + z_m)] = \Phi(\mu_n)\,\Phi(\mu_m)$.
-/
theorem integral_sign_add_mul_sign_add_prod_gaussianReal_half (μ_n μ_m : ℝ) :
    ∫ z : ℝ × ℝ, Real.sign (μ_n + z.1) * Real.sign (μ_m + z.2)
      ∂((gaussianReal 0 ⟨1 / 2, by norm_num⟩).prod (gaussianReal 0 ⟨1 / 2, by norm_num⟩)) =
      phiErf μ_n * phiErf μ_m := by
  change ∫ z : ℝ × ℝ, (fun x ↦ Real.sign (μ_n + x)) z.1 * (fun y ↦ Real.sign (μ_m + y)) z.2
    ∂((gaussianReal 0 halfVar).prod (gaussianReal 0 halfVar)) = phiErf μ_n * phiErf μ_m
  rw [integral_prod_mul (fun x : ℝ ↦ Real.sign (μ_n + x)) (fun y ↦ Real.sign (μ_m + y)),
    integral_sign_add_gaussianReal_half, integral_sign_add_gaussianReal_half]

/-! ### Part 2: Measure-Theoretic Bridge to `dataNoiseLaw` and Conditional Data Moments -/

private lemma measurable_receivedDataVec_data (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (m : M_idx) :
    Measurable fun z : M_idx → ℂ ↦ receivedDataVec ρ H x z m := by
  simp_rw [receivedDataVec_apply]; exact measurable_const.add (measurable_pi_apply m)
private lemma measurable_quantizedDataVec_data (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype K_idx] (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (m : M_idx) :
    Measurable fun z : M_idx → ℂ ↦ quantizedDataVec ρ K (receivedDataVec ρ H x z) m := by
  simp_rw [quantizedDataVec_apply]
  exact (measurable_oneBitQuantizeScalar ρ K).comp (measurable_receivedDataVec_data ρ H x m)
private lemma mul_complexPhiErf_star_re (a b : ℂ) : (a * complexPhiErf (star b)).re =
    a.re * phiErf b.re + a.im * phiErf b.im := by simp [Complex.mul_re, phiErf_neg]
private lemma mul_complexPhiErf_star_im (a b : ℂ) : (a * complexPhiErf (star b)).im =
    a.im * phiErf b.re - a.re * phiErf b.im := by simp [Complex.mul_im, phiErf_neg]; ring

section DataSignalMean
variable (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx] (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ)
/-- Conditional mean $\zeta_m = \sqrt{\rho}\,(\mathbf{H}\mathbf{x})_m$ (Appendix C, line 700). -/
def dataSignalMean (m : M_idx) : ℂ := (√ρ : ℂ) * (H *ᵥ x) m
/-- Unfolding lemma for `dataSignalMean`. -/
theorem dataSignalMean_def (m : M_idx) : dataSignalMean ρ H x m = (√ρ : ℂ) * (H *ᵥ x) m := (rfl)
@[simp] theorem dataSignalMean_re (m : M_idx) :
    (dataSignalMean ρ H x m).re = √ρ * ((H *ᵥ x) m).re := by simp [dataSignalMean_def]
@[simp] theorem dataSignalMean_im (m : M_idx) :
    (dataSignalMean ρ H x m).im = √ρ * ((H *ᵥ x) m).im := by simp [dataSignalMean_def]
/-- Entrywise decomposition $y_m = \zeta_m + z_m$ of `receivedDataVec`. -/
theorem receivedDataVec_apply_eq_dataSignalMean_add (z : M_idx → ℂ) (m : M_idx) :
    receivedDataVec ρ H x z m = dataSignalMean ρ H x m + z m := by
  rw [receivedDataVec_apply, dataSignalMean_def]
end DataSignalMean

section NoiseCoords
variable {M_idx : Type*} [Fintype M_idx]
private abbrev eucl (z : M_idx → ℂ) (a : M_idx ⊕ M_idx) : ℝ := complexToRealEuclidean M_idx z a
private lemma eucl_inl (z : M_idx → ℂ) (m : M_idx) : eucl z (Sum.inl m) = (z m).re := by
  simp [eucl, complexToRealEuclidean_apply]
private lemma eucl_inr (z : M_idx → ℂ) (m : M_idx) : eucl z (Sum.inr m) = (z m).im := by
  simp [eucl, complexToRealEuclidean_apply]
private lemma measurable_coord_eucl (a : M_idx ⊕ M_idx) :
    Measurable (fun z : M_idx → ℂ ↦ eucl z a) :=
  (PiLp.continuous_apply 2 (fun _ : M_idx ⊕ M_idx ↦ ℝ) a).measurable.comp
    (complexToRealEuclidean M_idx).continuous.measurable
private lemma received_eq_mk (ρ : ℝ) {K_idx : Type*} [Fintype K_idx] (H : Matrix M_idx K_idx ℂ)
    (x : K_idx → ℂ) (z : M_idx → ℂ) (m : M_idx) : receivedDataVec ρ H x z m =
    ⟨(dataSignalMean ρ H x m).re + eucl z (Sum.inl m),
      (dataSignalMean ρ H x m).im + eucl z (Sum.inr m)⟩ :=
  Complex.ext (by rw [receivedDataVec_apply_eq_dataSignalMean_add, add_re, eucl_inl])
    (by rw [receivedDataVec_apply_eq_dataSignalMean_add, add_im, eucl_inr])
private lemma quantized_eq_mk (ρ : ℝ) (K : ℕ) {K_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (z : M_idx → ℂ) (m : M_idx) :
    quantizedDataVec ρ K (receivedDataVec ρ H x z) m = (oneBitScale ρ K : ℂ) *
      ⟨Real.sign ((dataSignalMean ρ H x m).re + eucl z (Sum.inl m)),
        Real.sign ((dataSignalMean ρ H x m).im + eucl z (Sum.inr m))⟩ :=
  Complex.ext (by simp [quantizedDataVec_apply, oneBitQuantizeScalar_re])
    (by simp [quantizedDataVec_apply, oneBitQuantizeScalar_im])
variable [DecidableEq M_idx]
private lemma integral_coord_dataNoiseLaw (a : M_idx ⊕ M_idx) {f : ℝ → ℝ} (hf : Measurable f) :
    ∫ z : M_idx → ℂ, f (eucl z a) ∂dataNoiseLaw = ∫ t : ℝ, f t ∂gaussianReal 0 halfVar := by
  rw [dataNoiseLaw_def, ← map_coord_properComplexGaussianMeasure_one (ι := M_idx) a,
    integral_map (measurable_coord_eucl a).aemeasurable hf.aestronglyMeasurable]
private lemma integral_pair_coord_dataNoiseLaw {a b : M_idx ⊕ M_idx} (hab : a ≠ b) {f : ℝ × ℝ → ℝ}
    (hf : Measurable f) : ∫ z : M_idx → ℂ, f (eucl z a, eucl z b) ∂dataNoiseLaw =
      ∫ t : ℝ × ℝ, f t ∂((gaussianReal 0 halfVar).prod (gaussianReal 0 halfVar)) := by
  rw [dataNoiseLaw_def, ← map_pair_coord_properComplexGaussianMeasure_one (ι := M_idx) hab,
    integral_map ((measurable_coord_eucl a).prodMk (measurable_coord_eucl b)).aemeasurable
      hf.aestronglyMeasurable]
private lemma ae_coord_add_ne_zero_dataNoiseLaw (μ : ℝ) (a : M_idx ⊕ M_idx) :
    ∀ᵐ z ∂(dataNoiseLaw (M_idx := M_idx)), μ + eucl z a ≠ 0 := by
  have hna := nullSingletonClass_gaussianReal (μ := 0) halfVar_ne_zero
  have hae : ∀ᵐ t ∂(gaussianReal 0 halfVar), μ + t ≠ 0 := by
    rw [ae_iff, show {t : ℝ | ¬(μ + t ≠ 0)} = {-μ} by ext; simp [eq_neg_iff_add_eq_zero,
      add_comm], measure_singleton]
  rw [← map_coord_properComplexGaussianMeasure_one (ι := M_idx) a, ← dataNoiseLaw_def] at hae
  exact (ae_map_iff (measurable_coord_eucl a).aemeasurable ((measurableSet_singleton
    (0 : ℝ)).preimage (measurable_const.add measurable_id)).compl).mp hae
private lemma integrable_z_dataNoiseLaw (m : M_idx) :
    Integrable (fun z : M_idx → ℂ ↦ z m) dataNoiseLaw :=
  dataNoiseLaw_def (M_idx := M_idx) ▸
    (memLp_apply_properComplexGaussianMeasure 0 1 m 1 (by simp)).integrable le_rfl
private lemma integrable_receivedDataVec_dataNoiseLaw (ρ : ℝ) {K_idx : Type*} [Fintype K_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (m : M_idx) :
    Integrable (fun z : M_idx → ℂ ↦ receivedDataVec ρ H x z m) dataNoiseLaw := by
  simp_rw [receivedDataVec_apply]; exact (integrable_const _).add (integrable_z_dataNoiseLaw m)
private lemma integrable_receivedDataVec_mul_star_dataNoiseLaw (ρ : ℝ) {K_idx : Type*}
    [Fintype K_idx] (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (n m : M_idx) : Integrable
    (fun z : M_idx → ℂ ↦ receivedDataVec ρ H x z n * star (receivedDataVec ρ H x z m))
    dataNoiseLaw := by
  set a := (√ρ : ℂ) * (H *ᵥ x) n; set b := (√ρ : ℂ) * (H *ᵥ x) m
  have hznm : Integrable (fun z : M_idx → ℂ ↦ z n * star (z m)) dataNoiseLaw := by
    rw [dataNoiseLaw_def]; simpa only [Pi.zero_apply, sub_zero] using
      integrable_mul_conj_sub_properComplexGaussianMeasure (0 : M_idx → ℂ) 1 n m
  rw [show (fun z : M_idx → ℂ ↦ receivedDataVec ρ H x z n * star (receivedDataVec ρ H x z m)) =
      fun z ↦ a * star b + (a * star (z m) + star b * z n) + z n * star (z m) from funext fun z ↦
        by simp only [receivedDataVec_apply, star_add]; change (a + z n) * _ = _; ring]
  exact ((integrable_const _).add (((Complex.conjCLE.toContinuousLinearMap.integrable_comp
    (integrable_z_dataNoiseLaw m)).congr (ae_of_all _ fun _ ↦ rfl) |>.const_mul a).add
    ((integrable_z_dataNoiseLaw n).const_mul (star b)))).add hznm
private lemma integrable_mul_sign_coord (μ₁ μ₂ : ℝ) (a b : M_idx ⊕ M_idx) :
    Integrable (fun z : M_idx → ℂ ↦ (μ₁ + eucl z a) * Real.sign (μ₂ + eucl z b)) dataNoiseLaw :=
  have ha : Integrable (fun z : M_idx → ℂ ↦ eucl z a) dataNoiseLaw := match a with
    | Sum.inl m => (Complex.reCLM.integrable_comp (integrable_z_dataNoiseLaw m)).congr
        (ae_of_all _ fun z ↦ by dsimp only; exact (eucl_inl z m).symm)
    | Sum.inr m => (Complex.imCLM.integrable_comp (integrable_z_dataNoiseLaw m)).congr
        (ae_of_all _ fun z ↦ by dsimp only; exact (eucl_inr z m).symm)
  ((integrable_const μ₁).add ha).mono ((((measurable_coord_eucl a).const_add μ₁).mul
    ((meas_sign_add μ₂).comp (measurable_coord_eucl b))).aestronglyMeasurable)
    (ae_of_all _ fun _ ↦ by simpa [Real.norm_eq_abs, abs_mul] using
      mul_le_of_le_one_right (abs_nonneg _) (abs_sign_le_one _))
private lemma integral_add_mul_sign_ne (μ₁ μ₂ : ℝ) {a b : M_idx ⊕ M_idx} (hab : a ≠ b) :
    ∫ z : M_idx → ℂ, (μ₁ + eucl z a) * Real.sign (μ₂ + eucl z b) ∂dataNoiseLaw = μ₁ * phiErf μ₂ :=
  by rw [integral_pair_coord_dataNoiseLaw hab ((measurable_fst.const_add μ₁).mul
    ((meas_sign_add μ₂).comp measurable_snd)) (f := fun t ↦ (μ₁ + t.1) * Real.sign (μ₂ + t.2)),
    integral_add_mul_sign_add_prod_gaussianReal_half]
private lemma integral_add_mul_sign_eq (μ : ℝ) (a : M_idx ⊕ M_idx) :
    ∫ z : M_idx → ℂ, (μ + eucl z a) * Real.sign (μ + eucl z a) ∂dataNoiseLaw =
      √(1 / π) * Real.exp (-μ ^ 2) + μ * phiErf μ := by
  rw [integral_coord_dataNoiseLaw a ((measurable_id.const_add μ).mul (meas_sign_add μ))
    (f := fun t ↦ (μ + t) * Real.sign (μ + t)), integral_add_mul_sign_add_gaussianReal_half]
private lemma integrable_sign_mul_sign_coord (μ₁ μ₂ : ℝ) (a b : M_idx ⊕ M_idx) : Integrable
    (fun z : M_idx → ℂ ↦ Real.sign (μ₁ + eucl z a) * Real.sign (μ₂ + eucl z b)) dataNoiseLaw :=
  Integrable.of_bound ((((meas_sign_add μ₁).comp (measurable_coord_eucl a)).mul
    ((meas_sign_add μ₂).comp (measurable_coord_eucl b))).aestronglyMeasurable) 1
    (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs, abs_mul] using (mul_le_mul
      (abs_sign_le_one (μ₁ + eucl z a)) (abs_sign_le_one (μ₂ + eucl z b))
      (abs_nonneg _) zero_le_one).trans_eq (one_mul 1))
private lemma integral_sign_mul_sign_ne (μ₁ μ₂ : ℝ) {a b : M_idx ⊕ M_idx} (hab : a ≠ b) :
    ∫ z : M_idx → ℂ, Real.sign (μ₁ + eucl z a) * Real.sign (μ₂ + eucl z b) ∂dataNoiseLaw =
      phiErf μ₁ * phiErf μ₂ := by
  rw [integral_pair_coord_dataNoiseLaw hab (((meas_sign_add μ₁).comp measurable_fst).mul
      ((meas_sign_add μ₂).comp measurable_snd)) (f := fun t ↦ Real.sign (μ₁ + t.1) *
      Real.sign (μ₂ + t.2)), integral_sign_add_mul_sign_add_prod_gaussianReal_half]
private lemma integral_complex_eq {f : (M_idx → ℂ) → ℂ} {w : ℂ} (hf : Integrable f dataNoiseLaw)
    (h1 : ∫ z, (f z).re ∂dataNoiseLaw = w.re) (h2 : ∫ z, (f z).im ∂dataNoiseLaw = w.im) :
    ∫ z, f z ∂dataNoiseLaw = w :=
  Complex.ext (by rw [← RCLike.re_eq_complex_re, ← integral_re hf, RCLike.re_eq_complex_re, h1])
    (by rw [← RCLike.im_eq_complex_im, ← integral_im hf, RCLike.im_eq_complex_im, h2])
private lemma integral_mul_star_re_im {f₁ f₂ g₁ g₂ : (M_idx → ℂ) → ℝ} (s : ℝ)
    (hf : Integrable (fun z ↦ (⟨f₁ z, f₂ z⟩ : ℂ) * star ((s : ℂ) * ⟨g₁ z, g₂ z⟩)) dataNoiseLaw)
    (h11 : Integrable (fun z ↦ f₁ z * g₁ z) dataNoiseLaw) (h22 : Integrable (fun z ↦ f₂ z * g₂ z)
      dataNoiseLaw) (h21 : Integrable (fun z ↦ f₂ z * g₁ z) dataNoiseLaw) (h12 : Integrable
      (fun z ↦ f₁ z * g₂ z) dataNoiseLaw) :
    ∫ z, (⟨f₁ z, f₂ z⟩ : ℂ) * star ((s : ℂ) * ⟨g₁ z, g₂ z⟩) ∂dataNoiseLaw =
      (s : ℂ) * ⟨∫ z, f₁ z * g₁ z ∂dataNoiseLaw + ∫ z, f₂ z * g₂ z ∂dataNoiseLaw,
        ∫ z, f₂ z * g₁ z ∂dataNoiseLaw - ∫ z, f₁ z * g₂ z ∂dataNoiseLaw⟩ :=
  integral_complex_eq hf
    (by simp_rw [show ∀ z, ((⟨f₁ z, f₂ z⟩ : ℂ) * star ((s : ℂ) * ⟨g₁ z, g₂ z⟩)).re = s * (f₁ z *
          g₁ z + f₂ z * g₂ z) from fun z ↦ by simp [Complex.mul_re]; ring]
        rw [integral_const_mul, integral_add h11 h22]; simp)
    (by simp_rw [show ∀ z, ((⟨f₁ z, f₂ z⟩ : ℂ) * star ((s : ℂ) * ⟨g₁ z, g₂ z⟩)).im = s * (f₂ z *
          g₁ z - f₁ z * g₂ z) from fun z ↦ by simp [Complex.mul_im]; ring]
        rw [integral_const_mul, integral_sub h21 h12]; simp)
end NoiseCoords

section CondUnquantizedCov
variable (ρ : ℝ) {M_idx K_idx : Type*} [Fintype K_idx] [DecidableEq M_idx]
  (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ)
/-- Conditional covariance $\mathbf{C}_{\mathbf{y}\mid\mathbf{x}} =
\rho\,\mathbf{H}\mathbf{x}\mathbf{x}^{\mathrm{H}}\mathbf{H}^{\mathrm{H}} + \mathbf{I}_M$
(Section IV, line 374 & Appendix C, line 700). -/
def condUnquantizedDataCov : Matrix M_idx M_idx ℂ :=
  (ρ : ℂ) • Matrix.of (fun n m ↦ (H *ᵥ x) n * star ((H *ᵥ x) m)) + 1
/-- Unfolding lemma for `condUnquantizedDataCov`. -/
theorem condUnquantizedDataCov_def : condUnquantizedDataCov ρ H x =
    (ρ : ℂ) • Matrix.of (fun n m ↦ (H *ᵥ x) n * star ((H *ᵥ x) m)) + 1 := (rfl)
@[simp] theorem condUnquantizedDataCov_apply (n m : M_idx) : condUnquantizedDataCov ρ H x n m =
    (ρ : ℂ) * ((H *ᵥ x) n * star ((H *ᵥ x) m)) + if n = m then 1 else 0 := by
  rw [condUnquantizedDataCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply,
    Matrix.one_apply, smul_eq_mul]
/-- The matrix $\mathbf{C}_{\mathbf{y}\mid\mathbf{x}}$ is Hermitian. -/
theorem isHermitian_condUnquantizedDataCov : (condUnquantizedDataCov ρ H x).IsHermitian := by
  ext n m; rw [conjTranspose_apply, condUnquantizedDataCov_apply, condUnquantizedDataCov_apply]
  by_cases hnm : n = m <;> simp [hnm, Ne.symm, mul_comm]
end CondUnquantizedCov

/-- For $\rho \ge 0$, $\mathbf{C}_{\mathbf{y}\mid\mathbf{x}}$ is positive definite. -/
theorem posDef_condUnquantizedDataCov {ρ : ℝ} (hρ : 0 ≤ ρ) {M_idx K_idx : Type*} [Finite M_idx]
    [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) :
    (condUnquantizedDataCov ρ H x).PosDef := by
  rw [show condUnquantizedDataCov ρ H x = ρ • vecMulVec (H *ᵥ x) (star (H *ᵥ x)) + 1 from by
    ext n m; simp [condUnquantizedDataCov_apply, Complex.real_smul, vecMulVec_apply, Pi.star_apply,
      Matrix.one_apply]]
  exact PosDef.posSemidef_add ((posSemidef_vecMulVec_self_star _).smul hρ) PosDef.one
/-- Exact conditional second moment $\mathbb{E}_{\mathbf{z}}[y_n y_m^* \mid \mathbf{x}] =
[\mathbf{C}_{\mathbf{y}\mid\mathbf{x}}]_{n,m}$ under `dataNoiseLaw` for $\rho \ge 0$. -/
theorem integral_receivedDataVec_mul_star_receivedDataVec_dataNoiseLaw {ρ : ℝ} (hρ : 0 ≤ ρ)
    {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (n m : M_idx) :
    ∫ z : M_idx → ℂ, receivedDataVec ρ H x z n * star (receivedDataVec ρ H x z m) ∂dataNoiseLaw =
      condUnquantizedDataCov ρ H x n m := by
  rw [integral_receivedDataVec_mul_star_dataNoiseLaw hρ H x n m, condUnquantizedDataCov_apply]

section CondDataMean
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype K_idx] (H : Matrix M_idx K_idx ℂ)
  (x : K_idx → ℂ) (m : M_idx)
/-- Conditional expectation $\mathbb{E}_{\mathbf{z}}[r_m \mid \mathbf{x}] =
\sqrt{\frac{\rho K + 1}{2}}\,\Phi(\zeta_m)$. -/
def condDataMean : ℂ := (oneBitScale ρ K : ℂ) * complexPhiErf (dataSignalMean ρ H x m)
/-- Unfolding lemma for `condDataMean`. -/
theorem condDataMean_def :
    condDataMean ρ K H x m = (oneBitScale ρ K : ℂ) * complexPhiErf (dataSignalMean ρ H x m) := (rfl)
@[simp] theorem condDataMean_re :
    (condDataMean ρ K H x m).re = oneBitScale ρ K * phiErf (dataSignalMean ρ H x m).re := by
  simp [condDataMean_def]
@[simp] theorem condDataMean_im :
    (condDataMean ρ K H x m).im = oneBitScale ρ K * phiErf (dataSignalMean ρ H x m).im := by
  simp [condDataMean_def]
end CondDataMean

/-- Bochner integrability of $r_m(\mathbf{x}, \mathbf{z})$ under `dataNoiseLaw`. -/
theorem integrable_quantizedDataVec_dataNoiseLaw (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ)
    (x : K_idx → ℂ) (m : M_idx) :
    Integrable (fun z : M_idx → ℂ ↦ quantizedDataVec ρ K (receivedDataVec ρ H x z) m)
      dataNoiseLaw :=
  Integrable.of_bound (measurable_quantizedDataVec_data ρ K H x m).aestronglyMeasurable
    (2 * oneBitScale ρ K) (ae_of_all _ fun _ ↦ by
      rw [quantizedDataVec_apply]; exact norm_oneBitQuantizeScalar_le ρ K _)
/-- Exact conditional expectation $\mathbb{E}_{\mathbf{z}}[r_m \mid \mathbf{x}] =
\sqrt{\frac{\rho K + 1}{2}}\,\Phi(\zeta_m)$ under `dataNoiseLaw`. -/
theorem integral_quantizedDataVec_dataNoiseLaw (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ)
    (x : K_idx → ℂ) (m : M_idx) :
    ∫ z : M_idx → ℂ, quantizedDataVec ρ K (receivedDataVec ρ H x z) m ∂dataNoiseLaw =
      condDataMean ρ K H x m := by
  let ζ := dataSignalMean ρ H x m
  refine integral_complex_eq (integrable_quantizedDataVec_dataNoiseLaw ρ K H x m) ?_ ?_ <;>
    simp_rw [quantized_eq_mk]
  · simp_rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [integral_const_mul, integral_coord_dataNoiseLaw (Sum.inl m) (meas_sign_add ζ.re)
      (f := fun t ↦ Real.sign (ζ.re + t)), integral_sign_add_gaussianReal_half, condDataMean_re]
  · simp_rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [integral_const_mul, integral_coord_dataNoiseLaw (Sum.inr m) (meas_sign_add ζ.im)
      (f := fun t ↦ Real.sign (ζ.im + t)), integral_sign_add_gaussianReal_half, condDataMean_im]

section CondCrossCov
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype K_idx] [DecidableEq M_idx]
  (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ)
/-- Closed-form conditional cross-covariance matrix
$\mathbf{C}_{\mathbf{y}\mathbf{r}\mid\mathbf{x}} = \mathbb{E}_{\mathbf{z}}[\mathbf{y}
\mathbf{r}^{\mathrm{H}}\mid\mathbf{x}]$ (Appendix C, Eq. `\eqref{eq:Cyr|x (2) (App)}`, with the
diagonal real-part typo corrected to $\Phi(\zeta_m^*)$). -/
def condCrossDataQuantizedCov : Matrix M_idx M_idx ℂ :=
  Matrix.of fun n m ↦ let ζ_n := dataSignalMean ρ H x n; let ζ_m := dataSignalMean ρ H x m
    (oneBitScale ρ K : ℂ) * ((if m = n then ((√(1 / π) *
      (Real.exp (-ζ_m.re ^ 2) + Real.exp (-ζ_m.im ^ 2)) : ℝ) : ℂ) else 0) +
      ζ_n * complexPhiErf (star ζ_m))
/-- Unfolding lemma for `condCrossDataQuantizedCov`. -/
theorem condCrossDataQuantizedCov_def : condCrossDataQuantizedCov ρ K H x = Matrix.of fun n m ↦
    let ζ_n := dataSignalMean ρ H x n; let ζ_m := dataSignalMean ρ H x m
    (oneBitScale ρ K : ℂ) * ((if m = n then ((√(1 / π) * (Real.exp (-ζ_m.re ^ 2) +
      Real.exp (-ζ_m.im ^ 2)) : ℝ) : ℂ) else 0) + ζ_n * complexPhiErf (star ζ_m)) := (rfl)
@[simp] theorem condCrossDataQuantizedCov_apply_diag (m : M_idx) :
    condCrossDataQuantizedCov ρ K H x m m = (oneBitScale ρ K : ℂ) *
      (((√(1 / π) * (Real.exp (-(dataSignalMean ρ H x m).re ^ 2) +
        Real.exp (-(dataSignalMean ρ H x m).im ^ 2)) : ℝ) : ℂ) +
        dataSignalMean ρ H x m * complexPhiErf (star (dataSignalMean ρ H x m))) := by
  simp [condCrossDataQuantizedCov_def]
/-- Off-diagonal entry formula for $\mathbf{C}_{\mathbf{y}\mathbf{r}\mid\mathbf{x}}$. -/
theorem condCrossDataQuantizedCov_apply_offDiag {n m : M_idx} (hmn : m ≠ n) :
    condCrossDataQuantizedCov ρ K H x n m = (oneBitScale ρ K : ℂ) *
      (dataSignalMean ρ H x n * complexPhiErf (star (dataSignalMean ρ H x m))) := by
  simp [condCrossDataQuantizedCov_def, hmn]
end CondCrossCov

private lemma integrable_receivedDataVec_mul_star_quantizedDataVec (ρ : ℝ) (K : ℕ)
    {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (n m : M_idx) : Integrable (fun z : M_idx → ℂ ↦
      receivedDataVec ρ H x z n * star (quantizedDataVec ρ K (receivedDataVec ρ H x z) m))
    dataNoiseLaw :=
  ((integrable_receivedDataVec_dataNoiseLaw ρ H x n).norm.const_mul (2 * oneBitScale ρ K)).mono'
    (((measurable_receivedDataVec_data ρ H x n).mul
      (continuous_star.measurable.comp
        (measurable_quantizedDataVec_data ρ K H x m))).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      rw [norm_mul, norm_star, quantizedDataVec_apply, mul_comm]
      exact mul_le_mul_of_nonneg_right (norm_oneBitQuantizeScalar_le ρ K _) (norm_nonneg _))
/-- Exact conditional cross-covariance $\mathbb{E}_{\mathbf{z}}[y_n r_m^* \mid \mathbf{x}] =
[\mathbf{C}_{\mathbf{y}\mathbf{r}\mid\mathbf{x}}]_{n,m}$ under `dataNoiseLaw` (Appendix C,
Eqs. `\eqref{eq:Cyr|x (1) (App)}` and corrected `\eqref{eq:Cyr|x (2) (App)}`). -/
theorem integral_receivedDataVec_mul_star_quantizedDataVec_dataNoiseLaw (ρ : ℝ) (K : ℕ)
    {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (n m : M_idx) :
    ∫ z : M_idx → ℂ, receivedDataVec ρ H x z n *
        star (quantizedDataVec ρ K (receivedDataVec ρ H x z) m) ∂dataNoiseLaw =
      condCrossDataQuantizedCov ρ K H x n m := by
  let ζ_n := dataSignalMean ρ H x n; let ζ_m := dataSignalMean ρ H x m
  have hf : Integrable (fun z : M_idx → ℂ ↦ (⟨ζ_n.re + eucl z (Sum.inl n), ζ_n.im +
      eucl z (Sum.inr n)⟩ : ℂ) * star ((oneBitScale ρ K : ℂ) * ⟨Real.sign (ζ_m.re +
      eucl z (Sum.inl m)), Real.sign (ζ_m.im + eucl z (Sum.inr m))⟩)) dataNoiseLaw :=
    (integrable_receivedDataVec_mul_star_quantizedDataVec ρ K H x n m).congr
      (ae_of_all _ fun z ↦ by dsimp only; rw [received_eq_mk, quantized_eq_mk])
  simp_rw [received_eq_mk, quantized_eq_mk]
  rw [integral_mul_star_re_im (oneBitScale ρ K) hf (integrable_mul_sign_coord _ _ _ _)
      (integrable_mul_sign_coord _ _ _ _) (integrable_mul_sign_coord _ _ _ _)
      (integrable_mul_sign_coord _ _ _ _), integral_add_mul_sign_ne ζ_n.im ζ_m.re (by simp),
    integral_add_mul_sign_ne ζ_n.re ζ_m.im (by simp)]
  by_cases hmn : m = n
  · subst hmn; rw [integral_add_mul_sign_eq ζ_m.re _, integral_add_mul_sign_eq ζ_m.im _,
      condCrossDataQuantizedCov_apply_diag]
    exact congrArg _ (Complex.ext (by
        dsimp only [ζ_m]; rw [Complex.add_re, Complex.ofReal_re, mul_complexPhiErf_star_re]; ring)
      (by dsimp only [ζ_m]; rw [Complex.add_im, Complex.ofReal_im, zero_add,
        mul_complexPhiErf_star_im]))
  · rw [integral_add_mul_sign_ne ζ_n.re ζ_m.re (by simp [Ne.symm hmn]),
      integral_add_mul_sign_ne ζ_n.im ζ_m.im (by simp [Ne.symm hmn]),
      condCrossDataQuantizedCov_apply_offDiag _ _ _ _ hmn]
    exact congrArg _ (Complex.ext (mul_complexPhiErf_star_re ζ_n ζ_m).symm
      (mul_complexPhiErf_star_im ζ_n ζ_m).symm)

section CondQuantizedCov
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype K_idx] [DecidableEq M_idx]
  (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ)
/-- Closed-form conditional covariance matrix
$\mathbf{C}_{\mathbf{r}\mid\mathbf{x}} = \mathbb{E}_{\mathbf{z}}[\mathbf{r}
\mathbf{r}^{\mathrm{H}}\mid\mathbf{x}]$ (Appendix C, Eq. `\eqref{eq:Cr|x (2) (App)}`). -/
def condQuantizedDataCov : Matrix M_idx M_idx ℂ :=
  Matrix.of fun n m ↦ if m = n then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) else
    (((ρ * (K : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (complexPhiErf (dataSignalMean ρ H x n) * complexPhiErf (star (dataSignalMean ρ H x m)))
/-- Unfolding lemma for `condQuantizedDataCov`. -/
theorem condQuantizedDataCov_def : condQuantizedDataCov ρ K H x = Matrix.of fun n m ↦
    if m = n then ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) else (((ρ * (K : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (complexPhiErf (dataSignalMean ρ H x n) * complexPhiErf (star (dataSignalMean ρ H x m))) :=
  (rfl)
@[simp] theorem condQuantizedDataCov_apply_diag (m : M_idx) :
    condQuantizedDataCov ρ K H x m m = ((ρ * (K : ℝ) + 1 : ℝ) : ℂ) := by
  simp [condQuantizedDataCov_def]
/-- Off-diagonal entry formula for $\mathbf{C}_{\mathbf{r}\mid\mathbf{x}}$. -/
theorem condQuantizedDataCov_apply_offDiag {n m : M_idx} (hmn : m ≠ n) :
    condQuantizedDataCov ρ K H x n m = (((ρ * (K : ℝ) + 1) / 2 : ℝ) : ℂ) *
      (complexPhiErf (dataSignalMean ρ H x n) * complexPhiErf (star (dataSignalMean ρ H x m))) := by
  simp [condQuantizedDataCov_def, hmn]
/-- The matrix $\mathbf{C}_{\mathbf{r}\mid\mathbf{x}}$ is Hermitian. -/
theorem isHermitian_condQuantizedDataCov : (condQuantizedDataCov ρ K H x).IsHermitian := by
  ext n m; rw [conjTranspose_apply, condQuantizedDataCov_def, Matrix.of_apply, Matrix.of_apply]
  by_cases hnm : n = m <;> simp [hnm, Ne.symm, ← complexPhiErf_conj, mul_comm]
end CondQuantizedCov

/-- Bochner integrability of $r_n(\mathbf{x}, \mathbf{z}) r_m(\mathbf{x}, \mathbf{z})^*$ under
`dataNoiseLaw`. -/
theorem integrable_quantizedDataVec_mul_star_dataNoiseLaw (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ)
    (x : K_idx → ℂ) (n m : M_idx) :
    Integrable (fun z : M_idx → ℂ ↦ quantizedDataVec ρ K (receivedDataVec ρ H x z) n *
        star (quantizedDataVec ρ K (receivedDataVec ρ H x z) m)) dataNoiseLaw :=
  Integrable.of_bound (((measurable_quantizedDataVec_data ρ K H x n).mul
    (continuous_star.measurable.comp
      (measurable_quantizedDataVec_data ρ K H x m))).aestronglyMeasurable)
    ((2 * oneBitScale ρ K) ^ 2) (ae_of_all _ fun z ↦ by
      rw [norm_mul, norm_star, quantizedDataVec_apply, quantizedDataVec_apply, sq]
      exact mul_le_mul (norm_oneBitQuantizeScalar_le ρ K _) (norm_oneBitQuantizeScalar_le ρ K _)
        (norm_nonneg _) (by positivity [oneBitScale_nonneg ρ K]))
/-- Exact conditional covariance $\mathbb{E}_{\mathbf{z}}[r_n r_m^* \mid \mathbf{x}] =
[\mathbf{C}_{\mathbf{r}\mid\mathbf{x}}]_{n,m}$ under `dataNoiseLaw` for $\rho \ge 0$
(Appendix C, Eq. `\eqref{eq:Cr|x (2) (App)}`). -/
theorem integral_quantizedDataVec_mul_star_dataNoiseLaw {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (n m : M_idx) :
    ∫ z : M_idx → ℂ, quantizedDataVec ρ K (receivedDataVec ρ H x z) n *
        star (quantizedDataVec ρ K (receivedDataVec ρ H x z) m) ∂dataNoiseLaw =
      condQuantizedDataCov ρ K H x n m := by
  by_cases hmn : m = n
  · subst hmn
    refine (integral_congr_ae ?_).trans (by rw [integral_const, Measure.real, measure_univ,
      ENNReal.toReal_one, one_smul, condQuantizedDataCov_apply_diag])
    filter_upwards [ae_coord_add_ne_zero_dataNoiseLaw (dataSignalMean ρ H x m).re (Sum.inl m),
      ae_coord_add_ne_zero_dataNoiseLaw (dataSignalMean ρ H x m).im (Sum.inr m)] with z hre him
    rw [quantizedDataVec_apply]; exact mul_star_oneBitQuantizeScalar hρ K
      (by simpa [received_eq_mk] using hre) (by simpa [received_eq_mk] using him)
  · let ζ_n := dataSignalMean ρ H x n; let ζ_m := dataSignalMean ρ H x m
    have hs : (oneBitScale ρ K : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (oneBitScale_pos hρ K).ne'
    have hq (z : M_idx → ℂ) (k : M_idx) := quantized_eq_mk ρ K H x z k
    have hfi : Integrable (fun z : M_idx → ℂ ↦ (⟨Real.sign (ζ_n.re + eucl z (Sum.inl n)),
        Real.sign (ζ_n.im + eucl z (Sum.inr n))⟩ : ℂ) * star ((oneBitScale ρ K : ℂ) *
        ⟨Real.sign (ζ_m.re + eucl z (Sum.inl m)), Real.sign (ζ_m.im + eucl z (Sum.inr m))⟩))
        dataNoiseLaw := ((integrable_quantizedDataVec_mul_star_dataNoiseLaw ρ K H x n m).const_mul
      (oneBitScale ρ K : ℂ)⁻¹).congr (ae_of_all _ fun z ↦ by
        dsimp only; rw [hq z n, hq z m, mul_assoc, inv_mul_cancel_left₀ hs])
    simp_rw [hq _ n, hq _ m, mul_assoc]; rw [integral_const_mul, integral_mul_star_re_im
        (oneBitScale ρ K) hfi (integrable_sign_mul_sign_coord _ _ _ _)
        (integrable_sign_mul_sign_coord _ _ _ _) (integrable_sign_mul_sign_coord _ _ _ _)
        (integrable_sign_mul_sign_coord _ _ _ _), integral_sign_mul_sign_ne ζ_n.re ζ_m.re
        (by simp [Ne.symm hmn]), integral_sign_mul_sign_ne ζ_n.im ζ_m.im (by simp [Ne.symm hmn]),
      integral_sign_mul_sign_ne ζ_n.im ζ_m.re (by simp), integral_sign_mul_sign_ne ζ_n.re ζ_m.im
        (by simp), condQuantizedDataCov_apply_offDiag ρ K H x hmn, ← mul_assoc,
      ← Complex.ofReal_mul, ← sq, sq_oneBitScale hρ K]
    exact congrArg _ (Complex.ext
      (by dsimp only [ζ_n, ζ_m]; rw [mul_complexPhiErf_star_re, complexPhiErf_re, complexPhiErf_im])
      (by dsimp only [ζ_n, ζ_m]; rw [mul_complexPhiErf_star_im, complexPhiErf_re,
        complexPhiErf_im]))

/-! ### Part 3: Positivity, Average Covariance, and Bussgang Decomposition -/

private lemma dotProduct_quantized_normSq_eq_sum {M_idx : Type*} [Fintype M_idx] (v q : M_idx → ℂ) :
    (∑ n, ∑ m, star (v n) * (q n * star (q m)) * v m) =
      ((Complex.normSq (star v ⬝ᵥ q) : ℝ) : ℂ) := by
  rw [← Complex.mul_conj, ← Complex.star_def, dotProduct, star_sum, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Pi.star_apply, star_mul, star_star]
  exact Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ by ring
private lemma integrable_normSq_dotProduct_quantized (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ)
    (x : K_idx → ℂ) (v : M_idx → ℂ) : Integrable (fun z ↦ Complex.normSq (star v ⬝ᵥ
      quantizedDataVec ρ K (receivedDataVec ρ H x z))) dataNoiseLaw :=
  (Complex.reCLM.integrable_comp ((funext fun _ ↦ dotProduct_quantized_normSq_eq_sum v _) ▸
    integrable_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦
      ((integrable_quantizedDataVec_mul_star_dataNoiseLaw ρ K H x n m).const_mul _).mul_const
        _)).congr (ae_of_all _ fun _ ↦ rfl)
private lemma dotProduct_condQuantizedDataCov_eq_integral {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (v : M_idx → ℂ) :
    star v ⬝ᵥ condQuantizedDataCov ρ K H x *ᵥ v = ((∫ z, Complex.normSq (star v ⬝ᵥ
      quantizedDataVec ρ K (receivedDataVec ρ H x z)) ∂dataNoiseLaw : ℝ) : ℂ) := by
  let q := fun z : M_idx → ℂ ↦ quantizedDataVec ρ K (receivedDataVec ρ H x z)
  have hint (n m) : Integrable (fun z ↦ star (v n) * (q z n * star (q z m)) * v m)
      dataNoiseLaw :=
    ((integrable_quantizedDataVec_mul_star_dataNoiseLaw ρ K H x n m).const_mul _).mul_const _
  have hc := Complex.ofRealCLM.integral_comp_comm (integrable_normSq_dotProduct_quantized ρ K H x v)
  simp only [Complex.ofRealCLM_apply] at hc
  rw [← hc, ← funext fun z ↦ dotProduct_quantized_normSq_eq_sum v (q z),
    integral_finsetSum _ fun n _ ↦ integrable_finsetSum _ fun m _ ↦ hint n m]
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun n _ ↦ by
    rw [integral_finsetSum _ fun m _ ↦ hint n m]; exact Finset.sum_congr rfl fun m _ ↦ by
      rw [integral_mul_const, integral_const_mul,
        integral_quantizedDataVec_mul_star_dataNoiseLaw hρ K H x n m, mul_assoc]
/-- For $\rho \ge 0$, $\mathbf{C}_{\mathbf{r}\mid\mathbf{x}}$ is positive semidefinite. -/
theorem posSemidef_condQuantizedDataCov {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx : Type*}
    [Finite M_idx] [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ)
    (x : K_idx → ℂ) : (condQuantizedDataCov ρ K H x).PosSemidef := by
  have instFintype : Fintype M_idx := Fintype.ofFinite M_idx
  refine posSemidef_iff_dotProduct_mulVec.mpr ⟨isHermitian_condQuantizedDataCov ρ K H x, fun v ↦ ?_⟩
  rw [dotProduct_condQuantizedDataCov_eq_integral hρ K H x v]
  exact Complex.nonneg_iff.mpr ⟨integral_nonneg fun _ ↦ Complex.normSq_nonneg _, rfl⟩

section AvgQuantCov
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
  [DecidableEq M_idx] (S : Finset ℂ) (H : Matrix M_idx K_idx ℂ)
/-- Average quantized data covariance $\mathbf{C}_{\mathbf{r}} = \frac{1}{L^K}
\sum_{\mathbf{x} \in \mathcal{S}^K} \mathbf{C}_{\mathbf{r}\mid\mathbf{x}}$
(Eq. `\eqref{eq:E[rr^H] (App)}`). -/
def avgQuantizedDataCov : Matrix M_idx M_idx ℂ :=
  ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
    ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), condQuantizedDataCov ρ K H x
/-- Unfolding lemma for `avgQuantizedDataCov`. -/
theorem avgQuantizedDataCov_def : avgQuantizedDataCov ρ K S H =
    ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), condQuantizedDataCov ρ K H x := (rfl)
/-- The average quantized data covariance matrix $\mathbf{C}_{\mathbf{r}}$ is Hermitian. -/
theorem isHermitian_avgQuantizedDataCov : (avgQuantizedDataCov ρ K S H).IsHermitian := by
  rw [avgQuantizedDataCov_def, IsHermitian, conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, conjTranspose_sum]
  exact congrArg _ (Finset.sum_congr rfl fun x _ ↦ isHermitian_condQuantizedDataCov ρ K H x)
end AvgQuantCov

/-- Under `dataNoiseLaw`, $\mathbf{C}_{\mathbf{r}} =
\mathbb{E}_{\mathbf{x},\mathbf{z}}[\mathbf{r}\mathbf{r}^{\mathrm{H}}]$ for $\rho \ge 0$
(Appendix C, Eq. `\eqref{eq:E[rr^H] (App)}`). -/
theorem avgQuantizedDataCov_eq_expectation {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq K_idx] [DecidableEq M_idx]
    (S : Finset ℂ) (H : Matrix M_idx K_idx ℂ) :
    ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), Matrix.of (fun n m ↦ ∫ z : M_idx → ℂ,
        quantizedDataVec ρ K (receivedDataVec ρ H x z) n *
          star (quantizedDataVec ρ K (receivedDataVec ρ H x z) m) ∂dataNoiseLaw) =
      avgQuantizedDataCov ρ K S H := by
  rw [avgQuantizedDataCov_def]; exact congrArg _ (Finset.sum_congr rfl fun x _ ↦
    Matrix.ext fun n m ↦ integral_quantizedDataVec_mul_star_dataNoiseLaw hρ K H x n m)
/-- For $\rho \ge 0$, $\mathbf{C}_{\mathbf{r}}$ is positive semidefinite. -/
theorem posSemidef_avgQuantizedDataCov {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx : Type*}
    [Finite M_idx] [Fintype K_idx] [DecidableEq K_idx] [DecidableEq M_idx]
    (S : Finset ℂ) (H : Matrix M_idx K_idx ℂ) : (avgQuantizedDataCov ρ K S H).PosSemidef := by
  have instFintype : Fintype M_idx := Fintype.ofFinite M_idx
  rw [show avgQuantizedDataCov ρ K S H = (1 / ((S.card : ℝ) ^ Fintype.card K_idx)) •
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), condQuantizedDataCov ρ K H x from
    Matrix.ext fun i j ↦ by simp [avgQuantizedDataCov_def, Complex.real_smul]]
  exact (Matrix.posSemidef_sum _ fun x _ ↦ posSemidef_condQuantizedDataCov hρ K H x).smul
    (by positivity)

section DataBussgang
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
  (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ)
/-- Data Bussgang gain $\mathbf{G}(\mathbf{x}) =
\mathbf{C}_{\mathbf{y}\mathbf{r}\mid\mathbf{x}}^{\mathrm{H}}
\mathbf{C}_{\mathbf{y}\mid\mathbf{x}}^{-1}$ (Section IV, Eq. `\eqref{eq:G(x)}`). -/
def dataBussgangGain : Matrix M_idx M_idx ℂ :=
  (condCrossDataQuantizedCov ρ K H x)ᴴ * (condUnquantizedDataCov ρ H x)⁻¹
/-- Unfolding lemma for `dataBussgangGain`. -/
theorem dataBussgangGain_def : dataBussgangGain ρ K H x =
    (condCrossDataQuantizedCov ρ K H x)ᴴ * (condUnquantizedDataCov ρ H x)⁻¹ := (rfl)
/-- Bussgang quantization distortion $\mathbf{d}(\mathbf{x}, \mathbf{z}) =
\mathbf{r}(\mathbf{x}, \mathbf{z}) - \mathbf{G}(\mathbf{x})\mathbf{y}(\mathbf{x}, \mathbf{z})$
(Appendix C, Eq. (67)). -/
def dataDistortionVec (z : M_idx → ℂ) : M_idx → ℂ :=
  quantizedDataVec ρ K (receivedDataVec ρ H x z) -
    dataBussgangGain ρ K H x *ᵥ receivedDataVec ρ H x z
/-- Unfolding lemma for `dataDistortionVec`. -/
theorem dataDistortionVec_def (z : M_idx → ℂ) : dataDistortionVec ρ K H x z =
    quantizedDataVec ρ K (receivedDataVec ρ H x z) -
      dataBussgangGain ρ K H x *ᵥ receivedDataVec ρ H x z := (rfl)
@[simp] theorem dataDistortionVec_apply (z : M_idx → ℂ) (m : M_idx) :
    dataDistortionVec ρ K H x z m = quantizedDataVec ρ K (receivedDataVec ρ H x z) m -
      (dataBussgangGain ρ K H x *ᵥ receivedDataVec ρ H x z) m := (rfl)
end DataBussgang

/-- For $\rho \ge 0$, $\mathbf{G}(\mathbf{x})\,\mathbf{C}_{\mathbf{y}\mid\mathbf{x}} =
\mathbf{C}_{\mathbf{y}\mathbf{r}\mid\mathbf{x}}^{\mathrm{H}}$. -/
theorem dataBussgangGain_mul_condUnquantizedDataCov {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ)
    {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) :
    dataBussgangGain ρ K H x * condUnquantizedDataCov ρ H x =
      (condCrossDataQuantizedCov ρ K H x)ᴴ := by
  have hu := (posDef_condUnquantizedDataCov hρ H x).isUnit
  rw [dataBussgangGain_def, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hu), Matrix.mul_one]
/-- **Bussgang orthogonality** (Appendix C, line 696): for $\rho \ge 0$,
$\mathbb{E}_{\mathbf{z}}[d_n y_m^* \mid \mathbf{x}] = 0$ under `dataNoiseLaw`. -/
theorem integral_dataDistortionVec_mul_star_receivedDataVec_dataNoiseLaw {ρ : ℝ} (hρ : 0 ≤ ρ)
    (K : ℕ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx]
    (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (n m : M_idx) :
    ∫ z : M_idx → ℂ, dataDistortionVec ρ K H x z n * star (receivedDataVec ρ H x z m)
        ∂dataNoiseLaw = 0 := by
  let y := receivedDataVec ρ H x; let q := fun z : M_idx → ℂ ↦ quantizedDataVec ρ K (y z)
  have hGy (l) := (integrable_receivedDataVec_mul_star_dataNoiseLaw ρ H x l m).const_mul
    (dataBussgangGain ρ K H x n l)
  have hqm := integrable_receivedDataVec_mul_star_quantizedDataVec ρ K H x m n
  have hswap (z) : star (y z m * star (q z n)) = q z n * star (y z m) := by
    rw [star_mul, star_star, mul_comm]
  have h1 : Integrable (fun z ↦ q z n * star (y z m)) dataNoiseLaw :=
    (Complex.conjCLE.toContinuousLinearMap.integrable_comp hqm).congr (ae_of_all _ hswap)
  have hc := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm hqm
  rw [integral_receivedDataVec_mul_star_quantizedDataVec_dataNoiseLaw] at hc
  have h1eq : ∫ z, q z n * star (y z m) ∂dataNoiseLaw =
      star (condCrossDataQuantizedCov ρ K H x m n) :=
    (integral_congr_ae (ae_of_all _ fun z ↦ (hswap z).symm)).trans hc
  rw [show (fun z ↦ dataDistortionVec ρ K H x z n * star (y z m)) = fun z ↦
      q z n * star (y z m) - ∑ l, dataBussgangGain ρ K H x n l * (y z l * star (y z m)) from
    funext fun z ↦ by rw [dataDistortionVec_apply, sub_mul]; congr 1; simp only [y, Matrix.mulVec,
      dotProduct, Finset.sum_mul, mul_assoc], integral_sub (f := fun z ↦ q z n * star (y z m))
      (g := fun z ↦ ∑ l, dataBussgangGain ρ K H x n l * (y z l * star (y z m))) h1
      (integrable_finsetSum _ fun l _ ↦ hGy l), h1eq, integral_finsetSum _ fun l _ ↦ hGy l]
  simp_rw [integral_const_mul, integral_receivedDataVec_mul_star_receivedDataVec_dataNoiseLaw hρ]
  rw [← Matrix.mul_apply, dataBussgangGain_mul_condUnquantizedDataCov hρ K H x,
    conjTranspose_apply, sub_self]
/-- Conditional expectation $\mathbb{E}_{\mathbf{z}}[y_m \mid \mathbf{x}] = \zeta_m$. -/
theorem integral_receivedDataVec_dataNoiseLaw (ρ : ℝ) {M_idx K_idx : Type*} [Fintype M_idx]
    [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) (m : M_idx) :
    ∫ z : M_idx → ℂ, receivedDataVec ρ H x z m ∂dataNoiseLaw = dataSignalMean ρ H x m := by
  simp_rw [receivedDataVec_apply_eq_dataSignalMean_add]
  rw [integral_add (integrable_const _) (integrable_z_dataNoiseLaw m), integral_const, Measure.real,
    measure_univ, ENNReal.toReal_one, one_smul, integral_dataNoiseLaw_eval m, add_zero]
/-- Conditional distortion expectation $\mathbb{E}_{\mathbf{z}}[d_m \mid \mathbf{x}] =
\mathbb{E}_{\mathbf{z}}[r_m \mid \mathbf{x}] -
\sqrt{\rho}\,[\mathbf{G}(\mathbf{x})\mathbf{H}\mathbf{x}]_m$. -/
theorem integral_dataDistortionVec_dataNoiseLaw (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ)
    (x : K_idx → ℂ) (m : M_idx) :
    ∫ z : M_idx → ℂ, dataDistortionVec ρ K H x z m ∂dataNoiseLaw =
      condDataMean ρ K H x m - (√ρ : ℂ) * (dataBussgangGain ρ K H x *ᵥ (H *ᵥ x)) m := by
  have hG (l) := (integrable_receivedDataVec_dataNoiseLaw ρ H x l).const_mul
    (dataBussgangGain ρ K H x m l)
  simp_rw [dataDistortionVec_apply, Matrix.mulVec, dotProduct]
  rw [integral_sub (f := fun z ↦ quantizedDataVec ρ K (receivedDataVec ρ H x z) m)
      (g := fun z ↦ ∑ l, dataBussgangGain ρ K H x m l * receivedDataVec ρ H x z l)
      (integrable_quantizedDataVec_dataNoiseLaw ρ K H x m) (integrable_finsetSum _ fun l _ ↦ hG l),
    integral_quantizedDataVec_dataNoiseLaw, integral_finsetSum _ fun l _ ↦ hG l, Finset.mul_sum]
  exact congrArg _ (Finset.sum_congr rfl fun l _ ↦ by
    rw [integral_const_mul, integral_receivedDataVec_dataNoiseLaw, dataSignalMean_def,
      mul_left_comm])

/-! ### Part 4: LMMD Objectives, `Matrix.pinv` Receiver, and Global Optimality -/

section LmmdUnconstrained
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
  [DecidableEq K_idx] [DecidableEq M_idx] (S : Finset ℂ) (C_h : K_idx → Matrix M_idx M_idx ℂ)
  (H : Matrix M_idx K_idx ℂ)
/-- Unconstrained dispersion objective
$\mathbb{E}_{\mathbf{x}, \mathbf{z}}\big[\|\mathbf{V}^{\mathrm{H}}\mathbf{r} -
\mathbb{E}_{\mathbf{H}, \mathbf{z}, \mathbf{z}_{\mathrm{p}}}[\mathbf{V}^{\mathrm{H}}\mathbf{r}
\mid \mathbf{x}]\|^2\big]$ (Section IV, Eq. `\eqref{eq:V design (1)}`). -/
def lmmdUnconstrainedObj (V : Matrix M_idx K_idx ℂ) : ℝ :=
  (1 / ((S.card : ℝ) ^ Fintype.card K_idx)) *
    ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), ∫ z : M_idx → ℂ,
      ∑ k : K_idx, ‖softEstimatedUE V (quantizedDataVec ρ K (receivedDataVec ρ H x z)) k -
        ∫ ω : (K_idx × M_idx → ℂ) × (M_idx → ℂ),
          softEstimatedUE V (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2)) k
          ∂((channelLaw C_h).prod dataNoiseLaw)‖ ^ 2 ∂dataNoiseLaw
/-- Unfolding lemma for `lmmdUnconstrainedObj`. -/
theorem lmmdUnconstrainedObj_def (V : Matrix M_idx K_idx ℂ) :
    lmmdUnconstrainedObj ρ K S C_h H V = (1 / ((S.card : ℝ) ^ Fintype.card K_idx)) *
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), ∫ z : M_idx → ℂ,
        ∑ k : K_idx, ‖softEstimatedUE V (quantizedDataVec ρ K (receivedDataVec ρ H x z)) k -
          ∫ ω : (K_idx × M_idx → ℂ) × (M_idx → ℂ),
            softEstimatedUE V (quantizedDataVec ρ K (receivedDataVec ρ (vecInv ω.1) x ω.2)) k
            ∂((channelLaw C_h).prod dataNoiseLaw)‖ ^ 2 ∂dataNoiseLaw := (rfl)
/-- The unconstrained objective `\eqref{eq:V design (1)}` is nonnegative. -/
theorem lmmdUnconstrainedObj_nonneg (V : Matrix M_idx K_idx ℂ) :
    0 ≤ lmmdUnconstrainedObj ρ K S C_h H V := by
  rw [lmmdUnconstrainedObj_def]; exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
/-- The unconstrained objective `\eqref{eq:V design (1)}` vanishes at $\mathbf{V} = \mathbf{0}$. -/
theorem lmmdUnconstrainedObj_zero : lmmdUnconstrainedObj ρ K S C_h H 0 = 0 := by
  rw [lmmdUnconstrainedObj_def]; simp [softEstimatedUE_eq_dotProduct, Pi.star_apply, dotProduct]
/-- $\mathbf{V} = \mathbf{0}$ globally minimizes Eq. `\eqref{eq:V design (1)}`. -/
theorem lmmdUnconstrainedObj_zero_le (V : Matrix M_idx K_idx ℂ) :
    lmmdUnconstrainedObj ρ K S C_h H 0 ≤ lmmdUnconstrainedObj ρ K S C_h H V := by
  rw [lmmdUnconstrainedObj_zero]; exact lmmdUnconstrainedObj_nonneg ρ K S C_h H V
end LmmdUnconstrained

section MrcTarget
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx τ_idx : Type*} [Fintype K_idx] [Fintype M_idx]
  [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq M_idx] [DecidableEq τ_idx]
  (C_h : K_idx → Matrix M_idx M_idx ℂ) (P : Matrix τ_idx K_idx ℂ)
  (A_p C_rp : Matrix (τ_idx × M_idx) (τ_idx × M_idx) ℂ) (x : K_idx → ℂ)
/-- LMMD target vector $\mathbf{e}(\mathbf{x}) =
[\mathsf{E}_1^{(\mathrm{MRC})}, \ldots, \mathsf{E}_K^{(\mathrm{MRC})}]^{\mathrm{T}} \in
\mathbb{C}^K$ (Section IV, Eq. `\eqref{eq:e(x)}`). -/
def mrcTargetVec : K_idx → ℂ := fun k ↦ expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k
/-- Unfolding lemma for `mrcTargetVec`. -/
theorem mrcTargetVec_def :
    mrcTargetVec ρ K C_h P A_p C_rp x = fun k ↦ expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k :=
  (rfl)
@[simp] theorem mrcTargetVec_apply (k : K_idx) :
    mrcTargetVec ρ K C_h P A_p C_rp x k = expectedSoftSymbolMRC ρ K C_h P A_p C_rp x k := (rfl)
end MrcTarget

/-- Closed-form Theorem 1 formula for `mrcTargetVec` (Eqs. `\eqref{eq:Ex MRC}`, `\eqref{eq:e(x)}`).
-/
theorem mrcTargetVec_canonical_eq_formula {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx τ_idx : Type*}
    [Fintype K_idx] [Fintype M_idx] [Fintype τ_idx] [DecidableEq K_idx] [DecidableEq M_idx]
    [DecidableEq τ_idx] {C_h : K_idx → Matrix M_idx M_idx ℂ} (hC : ∀ k, (C_h k).PosSemidef)
    {P : Matrix τ_idx K_idx ℂ} (hP : ∀ u k, Complex.normSq (P u k) = 1) (x : K_idx → ℂ)
    (k : K_idx) : mrcTargetVec ρ K C_h P (pilotBussgangGain ρ K C_h P)
      (quantizedPilotCovClosedForm ρ K C_h P) x k =
    (√ρ : ℂ) * Matrix.trace ((quantizedPilotCovClosedForm ρ K C_h P)⁻¹ *
      pilotBussgangGain ρ K C_h P * (kroneckerPilotUE M_idx P k).map star * C_h k *
      quantizedCrossCovClosedForm ρ K C_h P x) :=
  expectedSoftSymbolMRC_canonical_eq_formula hρ K hC hP x k

section LmmdExactCross
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
  (S : Finset ℂ) (H : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ)
/-- Exact conditional cross-moment matrix
$\mathbf{M}_{\mathbf{r}\mathbf{e}}^{\mathrm{exact}} = \frac{1}{L^K}
\sum_{\mathbf{x} \in \mathcal{S}^K} \mathbb{E}_{\mathbf{z}}[\mathbf{r}\mid\mathbf{x}]\,
\mathbf{e}(\mathbf{x})^{\mathrm{H}}$. -/
def lmmdExactCrossMoment : Matrix M_idx K_idx ℂ :=
  ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
    ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S),
      Matrix.of (fun m k ↦ condDataMean ρ K H x m * star (e x k))
/-- Unfolding lemma for `lmmdExactCrossMoment`. -/
theorem lmmdExactCrossMoment_def : lmmdExactCrossMoment ρ K S H e =
    ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S),
        Matrix.of (fun m k ↦ condDataMean ρ K H x m * star (e x k)) := (rfl)
end LmmdExactCross

/-- Average target energy $c_{\mathbf{e}} = \frac{1}{L^K}\sum_{\mathbf{x} \in \mathcal{S}^K}
\|\mathbf{e}(\mathbf{x})\|_2^2$. -/
def lmmdTargetEnergy {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) : ℝ :=
  (1 / ((S.card : ℝ) ^ Fintype.card K_idx)) *
    ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), ∑ k : K_idx, Complex.normSq (e x k)
/-- Unfolding lemma for `lmmdTargetEnergy`. -/
theorem lmmdTargetEnergy_def {K_idx : Type*} [Fintype K_idx] [DecidableEq K_idx]
    (S : Finset ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) : lmmdTargetEnergy S e =
    (1 / ((S.card : ℝ) ^ Fintype.card K_idx)) *
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), ∑ k : K_idx, Complex.normSq (e x k) := (rfl)

section LmmdClosedForm
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
  [DecidableEq K_idx] [DecidableEq M_idx] (S : Finset ℂ)
/-- Stochastic mean dispersion objective
$\mathbb{E}_{\mathbf{x},\mathbf{z}}[\|\mathbf{V}^{\mathrm{H}}\mathbf{r}(\mathbf{x},\mathbf{z}) -
\mathbf{e}(\mathbf{x})\|_2^2]$ (Section IV, Eq. `\eqref{eq:V design (2)}`). -/
def lmmdStochasticDispersion (H : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ)
    (V : Matrix M_idx K_idx ℂ) : ℝ :=
  (1 / ((S.card : ℝ) ^ Fintype.card K_idx)) *
    ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), ∫ z : M_idx → ℂ,
      ∑ k : K_idx, ‖softEstimatedUE V (quantizedDataVec ρ K (receivedDataVec ρ H x z)) k -
        e x k‖ ^ 2 ∂dataNoiseLaw
/-- Unfolding lemma for `lmmdStochasticDispersion`. -/
theorem lmmdStochasticDispersion_def (H : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ)
    (V : Matrix M_idx K_idx ℂ) : lmmdStochasticDispersion ρ K S H e V =
    (1 / ((S.card : ℝ) ^ Fintype.card K_idx)) *
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), ∫ z : M_idx → ℂ,
        ∑ k : K_idx, ‖softEstimatedUE V (quantizedDataVec ρ K (receivedDataVec ρ H x z)) k -
          e x k‖ ^ 2 ∂dataNoiseLaw := (rfl)
/-- Under `dataNoiseLaw`, `lmmdExactCrossMoment` equals
$\mathbb{E}_{\mathbf{x},\mathbf{z}}[\mathbf{r}\,\mathbf{e}(\mathbf{x})^{\mathrm{H}}]$. -/
theorem lmmdExactCrossMoment_eq_expectation (H : Matrix M_idx K_idx ℂ)
    (e : (K_idx → ℂ) → K_idx → ℂ) :
    ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), Matrix.of (fun m k ↦
        ∫ z : M_idx → ℂ, quantizedDataVec ρ K (receivedDataVec ρ H x z) m * star (e x k)
          ∂dataNoiseLaw) = lmmdExactCrossMoment ρ K S H e := by
  rw [lmmdExactCrossMoment_def]; refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
  ext m k; simp_rw [Matrix.of_apply, integral_mul_const, integral_quantizedDataVec_dataNoiseLaw]
/-- Paper's closed-form cross-moment matrix
$\mathbf{M}_{\mathbf{r}\mathbf{e}} = \frac{\sqrt{\rho}}{L^K} \sum_{\mathbf{x} \in \mathcal{S}^K}
\mathbf{G}(\mathbf{x})\,\hat{\mathbf{H}}\mathbf{x}\mathbf{e}(\mathbf{x})^{\mathrm{H}}$
(Section IV, Eq. `\eqref{eq:WLMMD}`). -/
def lmmdCrossMoment (H_hat : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) :
    Matrix M_idx K_idx ℂ :=
  ((√ρ / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
    ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S),
      dataBussgangGain ρ K H_hat x * Matrix.of (fun m k ↦ (H_hat *ᵥ x) m * star (e x k))
/-- Unfolding lemma for `lmmdCrossMoment`. -/
theorem lmmdCrossMoment_def (H_hat : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) :
    lmmdCrossMoment ρ K S H_hat e = ((√ρ / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
      ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S),
        dataBussgangGain ρ K H_hat x * Matrix.of (fun m k ↦ (H_hat *ᵥ x) m * star (e x k)) := (rfl)
/-- Paper's closed-form LMMD receiver $\mathbf{V}^{(\mathrm{LMMD})} =
\mathbf{C}_{\mathbf{r}}^{\dagger}\,\mathbf{M}_{\mathbf{r}\mathbf{e}}$ using `Matrix.pinv`
(Section IV, Eq. `\eqref{eq:WLMMD}`). -/
def lmmdReceiver (H_hat : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) :
    Matrix M_idx K_idx ℂ :=
  (avgQuantizedDataCov ρ K S H_hat).pinv * lmmdCrossMoment ρ K S H_hat e
/-- Unfolding lemma for `lmmdReceiver`. -/
theorem lmmdReceiver_def (H_hat : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) :
    lmmdReceiver ρ K S H_hat e =
      (avgQuantizedDataCov ρ K S H_hat).pinv * lmmdCrossMoment ρ K S H_hat e := (rfl)
/-- Exact dispersion-minimizing LMMD receiver $\mathbf{V}^{\star} =
\mathbf{C}_{\mathbf{r}}^{\dagger}\,\mathbf{M}_{\mathbf{r}\mathbf{e}}^{\mathrm{exact}}$. -/
def lmmdReceiverExact (H : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) :
    Matrix M_idx K_idx ℂ :=
  (avgQuantizedDataCov ρ K S H).pinv * lmmdExactCrossMoment ρ K S H e
/-- Unfolding lemma for `lmmdReceiverExact`. -/
theorem lmmdReceiverExact_def (H : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ) :
    lmmdReceiverExact ρ K S H e =
      (avgQuantizedDataCov ρ K S H).pinv * lmmdExactCrossMoment ρ K S H e := (rfl)
/-- When $\mathbf{C}_{\mathbf{r}}$ is positive definite, `lmmdReceiverExact` solves the exact
normal equation via `Matrix.IsUnit.pinv_eq_inv`. -/
theorem lmmdExactNormalEq_of_posDef (H : Matrix M_idx K_idx ℂ) (e : (K_idx → ℂ) → K_idx → ℂ)
    (hCr : (avgQuantizedDataCov ρ K S H).PosDef) :
    avgQuantizedDataCov ρ K S H * lmmdReceiverExact ρ K S H e =
      lmmdExactCrossMoment ρ K S H e := by
  rw [lmmdReceiverExact_def, ← Matrix.mul_assoc, hCr.isUnit.pinv_eq_inv,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hCr.isUnit), Matrix.one_mul]
/-- Difference between $\mathbf{M}_{\mathbf{r}\mathbf{e}}^{\mathrm{exact}}$ and
$\mathbf{M}_{\mathbf{r}\mathbf{e}}$ equals $\frac{1}{L^K}\sum_{\mathbf{x} \in \mathcal{S}^K}
\mathbb{E}_{\mathbf{z}}[\mathbf{d}\mid\mathbf{x}]\,\mathbf{e}(\mathbf{x})^{\mathrm{H}}$. -/
theorem lmmdExactCrossMoment_sub_lmmdCrossMoment_eq_distortion (H : Matrix M_idx K_idx ℂ)
    (e : (K_idx → ℂ) → K_idx → ℂ) :
    lmmdExactCrossMoment ρ K S H e - lmmdCrossMoment ρ K S H e =
      ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) •
        ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), Matrix.of (fun m k ↦
          (∫ z : M_idx → ℂ, dataDistortionVec ρ K H x z m ∂dataNoiseLaw) * star (e x k)) := by
  rw [lmmdExactCrossMoment_def, lmmdCrossMoment_def, show ((√ρ / ((S.card : ℝ) ^ Fintype.card
      K_idx) : ℝ) : ℂ) = ((1 / ((S.card : ℝ) ^ Fintype.card K_idx) : ℝ) : ℂ) * (√ρ : ℂ) by
    push_cast; ring, ← smul_smul]; conv_lhs => rhs; rhs; rw [Finset.smul_sum]
  rw [← smul_sub, ← Finset.sum_sub_distrib]
  refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ Matrix.ext fun m k ↦ ?_)
  rw [Matrix.sub_apply, Matrix.of_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.mul_apply, integral_dataDistortionVec_dataNoiseLaw, sub_mul]; congr 1
  simp only [Matrix.of_apply, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
end LmmdClosedForm

section LmmdObjective
variable {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
/-- Quadratic dispersion objective
$\Re\,\mathrm{tr}(\mathbf{V}^{\mathrm{H}}\mathbf{C}_{\mathbf{r}}\mathbf{V} -
\mathbf{V}^{\mathrm{H}}\mathbf{M}_{\mathbf{r}\mathbf{e}} -
\mathbf{M}_{\mathbf{r}\mathbf{e}}^{\mathrm{H}}\mathbf{V}) + c_{\mathbf{e}}$ (Section IV,
Eq. `\eqref{eq:V design (2)}`). -/
def lmmdDispersionObjective (C_r : Matrix M_idx M_idx ℂ) (M_re : Matrix M_idx K_idx ℂ)
    (c_e : ℝ) (V : Matrix M_idx K_idx ℂ) : ℝ :=
  (Vᴴ * C_r * V - Vᴴ * M_re - M_reᴴ * V).trace.re + c_e
/-- Unfolding lemma for `lmmdDispersionObjective`. -/
theorem lmmdDispersionObjective_def (C_r : Matrix M_idx M_idx ℂ) (M_re : Matrix M_idx K_idx ℂ)
    (c_e : ℝ) (V : Matrix M_idx K_idx ℂ) : lmmdDispersionObjective C_r M_re c_e V =
    (Vᴴ * C_r * V - Vᴴ * M_re - M_reᴴ * V).trace.re + c_e := (rfl)
/-- Completion-of-squares identity around any normal-equation solution
$\mathbf{C}_{\mathbf{r}}\mathbf{V}^{\star} = \mathbf{M}_{\mathbf{r}\mathbf{e}}$
(Appendix C, Eq. (72)). -/
theorem lmmdDispersionObjective_sub_eq_trace {C_r : Matrix M_idx M_idx ℂ} (hCr : C_r.IsHermitian)
    {M_re V_star : Matrix M_idx K_idx ℂ} (hV_star : C_r * V_star = M_re) (c_e : ℝ)
    (V : Matrix M_idx K_idx ℂ) :
    lmmdDispersionObjective C_r M_re c_e V - lmmdDispersionObjective C_r M_re c_e V_star =
      ((V - V_star)ᴴ * C_r * (V - V_star)).trace.re := by
  rw [lmmdDispersionObjective_def, lmmdDispersionObjective_def, add_sub_add_right_eq_sub,
    ← Complex.sub_re, ← trace_sub]; congr 2
  rw [show M_reᴴ = V_starᴴ * C_r by rw [← hV_star, conjTranspose_mul, hCr.eq], ← hV_star,
    conjTranspose_sub, Matrix.sub_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
  simp only [Matrix.mul_assoc]; abel
/-- Global optimality of any normal-equation solution when $\mathbf{C}_{\mathbf{r}}$ is PSD
(Section IV, Eq. `\eqref{eq:V design (2)}` & Appendix C, Eq. (72)). -/
theorem lmmdDispersionObjective_min_of_normalEq {C_r : Matrix M_idx M_idx ℂ} (hCr : C_r.PosSemidef)
    {M_re V_star : Matrix M_idx K_idx ℂ} (hV_star : C_r * V_star = M_re) (c_e : ℝ)
    (V : Matrix M_idx K_idx ℂ) :
    lmmdDispersionObjective C_r M_re c_e V_star ≤ lmmdDispersionObjective C_r M_re c_e V := by
  linarith [lmmdDispersionObjective_sub_eq_trace hCr.isHermitian hV_star c_e V,
    (Complex.nonneg_iff.mp (hCr.conjTranspose_mul_mul_same (V - V_star)).trace_nonneg).1]
/-- Strict global optimality when $\mathbf{C}_{\mathbf{r}}$ is positive definite. -/
theorem lmmdDispersionObjective_strict_min_of_posDef {C_r : Matrix M_idx M_idx ℂ} (hCr : C_r.PosDef)
    {M_re V_star : Matrix M_idx K_idx ℂ} (hV_star : C_r * V_star = M_re) (c_e : ℝ)
    {V : Matrix M_idx K_idx ℂ} (hne : V ≠ V_star) :
    lmmdDispersionObjective C_r M_re c_e V_star < lmmdDispersionObjective C_r M_re c_e V := by
  obtain ⟨m₀, k₀, hmk₀⟩ : ∃ m₀ k₀, (V - V_star) m₀ k₀ ≠ 0 := by
    by_contra h; push Not at h; exact sub_ne_zero.mpr hne (Matrix.ext h)
  let d : K_idx → M_idx → ℂ := fun k m ↦ (V - V_star) m k
  have htr : 0 < (((V - V_star)ᴴ * C_r * (V - V_star)).trace).re := by
    rw [Matrix.trace, Complex.re_sum, show ∑ k : K_idx, (((V - V_star)ᴴ * C_r *
        (V - V_star)).diag k).re = ∑ k : K_idx, (star (d k) ⬝ᵥ C_r *ᵥ d k).re from
      Finset.sum_congr rfl fun k _ ↦ congrArg Complex.re <| by
        simp [Matrix.diag_apply, Matrix.mul_assoc, Matrix.mul_apply, dotProduct, Matrix.mulVec, d]]
    exact Finset.sum_pos' (fun k _ ↦ (Complex.nonneg_iff.mp
      (hCr.posSemidef.dotProduct_mulVec_nonneg (d k))).1) ⟨k₀, Finset.mem_univ k₀,
      (Complex.pos_iff.mp (hCr.dotProduct_mulVec_pos (fun h ↦ hmk₀ (congrFun h m₀)))).1⟩
  linarith [lmmdDispersionObjective_sub_eq_trace hCr.isHermitian hV_star c_e V]
/-- Uniqueness of the global minimizer when $\mathbf{C}_{\mathbf{r}}$ is positive definite. -/
theorem lmmdDispersionObjective_unique_min_of_posDef {C_r : Matrix M_idx M_idx ℂ} (hCr : C_r.PosDef)
    {M_re V_star : Matrix M_idx K_idx ℂ} (hV_star : C_r * V_star = M_re) (c_e : ℝ)
    {V : Matrix M_idx K_idx ℂ}
    (hle : lmmdDispersionObjective C_r M_re c_e V ≤ lmmdDispersionObjective C_r M_re c_e V_star) :
    V = V_star :=
  by_contra fun hne ↦ absurd (lmmdDispersionObjective_strict_min_of_posDef hCr hV_star c_e hne)
    (not_lt.mpr hle)
end LmmdObjective

private lemma normSq_sub_eq_re (w c : ℂ) :
    ‖w - c‖ ^ 2 = Complex.normSq w - 2 * (w * star c).re + Complex.normSq c := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply,
    Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.star_def,
    Complex.conj_re, Complex.conj_im]; ring
private lemma integral_condDispersion_eq {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx : Type*}
    [Fintype M_idx] [Fintype K_idx] [DecidableEq M_idx] (H : Matrix M_idx K_idx ℂ)
    (e : (K_idx → ℂ) → K_idx → ℂ) (V : Matrix M_idx K_idx ℂ) (x : K_idx → ℂ) :
    (∫ z : M_idx → ℂ, ∑ k : K_idx, ‖softEstimatedUE V (quantizedDataVec ρ K
      (receivedDataVec ρ H x z)) k - e x k‖ ^ 2 ∂dataNoiseLaw) =
    (Vᴴ * condQuantizedDataCov ρ K H x * V - Vᴴ * Matrix.of (fun m k ↦ condDataMean ρ K H x m *
      star (e x k)) - (Matrix.of (fun m k ↦ condDataMean ρ K H x m * star (e x k)))ᴴ *
      V).trace.re + ∑ k : K_idx, Complex.normSq (e x k) := by
  let q := fun z : M_idx → ℂ ↦ quantizedDataVec ρ K (receivedDataVec ρ H x z)
  let M_x : Matrix M_idx K_idx ℂ := Matrix.of fun m k ↦ condDataMean ρ K H x m * star (e x k)
  let v : K_idx → M_idx → ℂ := fun k m ↦ V m k
  have hi2 (k) : Integrable (fun z ↦ (star (v k) ⬝ᵥ q z) * star (e x k)) dataNoiseLaw :=
    (integrable_finsetSum _ fun m _ ↦
      (integrable_quantizedDataVec_dataNoiseLaw ρ K H x m).const_mul _).mul_const _
  have h1i (k) : Integrable (fun z ↦ Complex.normSq (star (v k) ⬝ᵥ q z)) dataNoiseLaw :=
    integrable_normSq_dotProduct_quantized ρ K H x (v k)
  have h2i (k) : Integrable (fun z ↦ 2 * ((star (v k) ⬝ᵥ q z) * star (e x k)).re) dataNoiseLaw :=
    ((Complex.reCLM.integrable_comp (hi2 k)).congr (ae_of_all _ fun _ ↦ rfl)).const_mul 2
  have hk_pt (k z) : ‖softEstimatedUE V (q z) k - e x k‖ ^ 2 = Complex.normSq (star (v k) ⬝ᵥ q z)
      - 2 * ((star (v k) ⬝ᵥ q z) * star (e x k)).re + Complex.normSq (e x k) := by
    rw [softEstimatedUE_eq_dotProduct, normSq_sub_eq_re]
  have hki (k) : Integrable (fun z ↦ ‖softEstimatedUE V (q z) k - e x k‖ ^ 2) dataNoiseLaw := by
    simp_rw [hk_pt k]; exact ((h1i k).sub (h2i k)).add (integrable_const _)
  rw [integral_finsetSum _ fun k _ ↦ hki k]
  have hk_eq (k) : ∫ z, ‖softEstimatedUE V (q z) k - e x k‖ ^ 2 ∂dataNoiseLaw =
      ((Vᴴ * condQuantizedDataCov ρ K H x * V - Vᴴ * M_x - M_xᴴ * V) k k).re +
        Complex.normSq (e x k) := by
    have h1 : ∫ z, Complex.normSq (star (v k) ⬝ᵥ q z) ∂dataNoiseLaw = ((Vᴴ *
        condQuantizedDataCov ρ K H x * V) k k).re := by rw [Matrix.mul_assoc]; exact
      (congrArg Complex.re (dotProduct_condQuantizedDataCov_eq_integral hρ K H x (v k))).symm
    have h2 : ∫ z, ((star (v k) ⬝ᵥ q z) * star (e x k)).re ∂dataNoiseLaw =
        ((Vᴴ * M_x) k k).re := by
      rw [show (∫ z, ((star (v k) ⬝ᵥ q z) * star (e x k)).re ∂dataNoiseLaw) = (∫ z, (star (v k) ⬝ᵥ
          q z) * star (e x k) ∂dataNoiseLaw).re from Complex.reCLM.integral_comp_comm (hi2 k),
        integral_mul_const]; simp_rw [dotProduct, Pi.star_apply]
      rw [integral_finsetSum _ fun m _ ↦
        (integrable_quantizedDataVec_dataNoiseLaw ρ K H x m).const_mul _]
      congr 1; simp only [Matrix.mul_apply, conjTranspose_apply, M_x, Matrix.of_apply,
        Finset.sum_mul, v]; exact Finset.sum_congr rfl fun m _ ↦ by
          rw [integral_const_mul, integral_quantizedDataVec_dataNoiseLaw, mul_assoc]
    have hMx : ((M_xᴴ * V) k k).re = ((Vᴴ * M_x) k k).re := by
      rw [← Complex.conj_re ((Vᴴ * M_x) k k), ← Complex.star_def, Matrix.mul_apply,
        Matrix.mul_apply, star_sum]; simp only [conjTranspose_apply, star_mul, star_star]
    simp_rw [hk_pt k]; rw [integral_add (f := fun z ↦ Complex.normSq (star (v k) ⬝ᵥ q z) -
        2 * ((star (v k) ⬝ᵥ q z) * star (e x k)).re) (g := fun _ ↦ Complex.normSq (e x k))
      ((h1i k).sub (h2i k)) (integrable_const _), integral_sub (f := fun z ↦ Complex.normSq
        (star (v k) ⬝ᵥ q z)) (g := fun z ↦ 2 * ((star (v k) ⬝ᵥ q z) * star (e x k)).re) (h1i k)
      (h2i k), integral_const_mul, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      one_smul, h1, h2, Matrix.sub_apply, Matrix.sub_apply, Complex.sub_re, Complex.sub_re, hMx]
    ring
  simp_rw [hk_eq, Finset.sum_add_distrib, Matrix.trace, Matrix.diag_apply, Complex.re_sum]; rfl

section LmmdStochasticOpt
variable {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {M_idx K_idx : Type*} [Fintype M_idx] [Fintype K_idx]
  [DecidableEq K_idx] [DecidableEq M_idx] (S : Finset ℂ) (H : Matrix M_idx K_idx ℂ)
  (e : (K_idx → ℂ) → K_idx → ℂ)
include hρ
/-- **Exact stochastic-to-quadratic reduction (Eq. `\eqref{eq:V design (2)}`)**: for $\rho \ge 0$,
`lmmdStochasticDispersion` equals `lmmdDispersionObjective` with $\mathbf{C}_{\mathbf{r}}$,
`lmmdExactCrossMoment`, and `lmmdTargetEnergy`. -/
theorem lmmdStochasticDispersion_eq_lmmdDispersionObjective (V : Matrix M_idx K_idx ℂ) :
    lmmdStochasticDispersion ρ K S H e V = lmmdDispersionObjective
      (avgQuantizedDataCov ρ K S H) (lmmdExactCrossMoment ρ K S H e) (lmmdTargetEnergy S e) V := by
  let c : ℝ := 1 / ((S.card : ℝ) ^ Fintype.card K_idx)
  let M_of (x) : Matrix M_idx K_idx ℂ := Matrix.of fun m k ↦ condDataMean ρ K H x m * star (e x k)
  rw [lmmdStochasticDispersion_def, lmmdDispersionObjective_def, lmmdTargetEnergy_def]
  simp_rw [integral_condDispersion_eq hρ K H e V, Finset.sum_add_distrib, mul_add]; congr 1
  rw [show c * ∑ x ∈ Fintype.piFinset (fun _ : K_idx ↦ S), (Vᴴ * condQuantizedDataCov ρ K H x * V
      - Vᴴ * M_of x - (M_of x)ᴴ * V).trace.re = ((c : ℂ) • ∑ x ∈ Fintype.piFinset
      (fun _ : K_idx ↦ S), (Vᴴ * condQuantizedDataCov ρ K H x * V - Vᴴ * M_of x -
      (M_of x)ᴴ * V)).trace.re by
    rw [trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, trace_sum, Complex.re_sum]]
  congr 2; rw [avgQuantizedDataCov_def, lmmdExactCrossMoment_def]
  simp only [Finset.sum_sub_distrib, smul_sub, Matrix.mul_smul, Matrix.smul_mul, conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.mul_sum, Matrix.sum_mul, conjTranspose_sum]; rfl
/-- When $\rho \ge 0$ and $\mathbf{C}_{\mathbf{r}}$ is positive definite, `lmmdReceiverExact`
globally minimizes `lmmdStochasticDispersion`. -/
theorem lmmdStochasticDispersion_min_of_posDef (hCr : (avgQuantizedDataCov ρ K S H).PosDef)
    (V : Matrix M_idx K_idx ℂ) : lmmdStochasticDispersion ρ K S H e (lmmdReceiverExact ρ K S H e) ≤
      lmmdStochasticDispersion ρ K S H e V := by
  simp_rw [lmmdStochasticDispersion_eq_lmmdDispersionObjective hρ]
  exact lmmdDispersionObjective_min_of_normalEq hCr.posSemidef
    (lmmdExactNormalEq_of_posDef ρ K S H e hCr) _ V
/-- Strict global optimality and uniqueness of `lmmdReceiverExact` on `lmmdStochasticDispersion`
when $\rho \ge 0$ and $\mathbf{C}_{\mathbf{r}}$ is positive definite. -/
theorem lmmdStochasticDispersion_strict_min_of_posDef (hCr : (avgQuantizedDataCov ρ K S H).PosDef)
    {V : Matrix M_idx K_idx ℂ} (hne : V ≠ lmmdReceiverExact ρ K S H e) :
    lmmdStochasticDispersion ρ K S H e (lmmdReceiverExact ρ K S H e) <
      lmmdStochasticDispersion ρ K S H e V := by
  simp_rw [lmmdStochasticDispersion_eq_lmmdDispersionObjective hρ]
  exact lmmdDispersionObjective_strict_min_of_posDef hCr
    (lmmdExactNormalEq_of_posDef ρ K S H e hCr) _ hne
end LmmdStochasticOpt

/-! ### Part 5: Compiled-Source Discrepancies and Counterexamples -/

section LiteralErratum
variable (ρ : ℝ) (K : ℕ) {M_idx K_idx : Type*} [Fintype K_idx] (H : Matrix M_idx K_idx ℂ)
  (x : K_idx → ℂ) (m : M_idx)
/-- Literal diagonal entry formula printed in Appendix C, Eq. `\eqref{eq:Cyr|x (2) (App)}`
(`arXiv:2312.04183v1`, line 796), printing $\Re[\zeta_n \Phi(\zeta_m)]$ instead of
$\Re[\zeta_n \Phi(\zeta_m^*)]$. -/
def literalPaperCondCrossDiag : ℂ :=
  let ζ_m := dataSignalMean ρ H x m
  (oneBitScale ρ K : ℂ) * (((√(1 / π) * (Real.exp (-ζ_m.re ^ 2) +
    Real.exp (-ζ_m.im ^ 2)) : ℝ) : ℂ) +
      ⟨(ζ_m * complexPhiErf ζ_m).re, (ζ_m * complexPhiErf (star ζ_m)).im⟩)
/-- Unfolding lemma for `literalPaperCondCrossDiag`. -/
theorem literalPaperCondCrossDiag_def : literalPaperCondCrossDiag ρ K H x m =
    let ζ_m := dataSignalMean ρ H x m; (oneBitScale ρ K : ℂ) * (((√(1 / π) *
      (Real.exp (-ζ_m.re ^ 2) + Real.exp (-ζ_m.im ^ 2)) : ℝ) : ℂ) +
      ⟨(ζ_m * complexPhiErf ζ_m).re, (ζ_m * complexPhiErf (star ζ_m)).im⟩) := (rfl)
end LiteralErratum

/-- **Erratum 4 (`\eqref{eq:Cyr|x (2) (App)}`, `arXiv:2312.04183v1`, line 796)**: for $M = K = 1$,
$\rho = 1$, $\mathbf{H} = \mathbf{I}_1$, and $\mathbf{x} = [\frac{1+j}{\sqrt{10}}] \in \mathcal{S}$,
`literalPaperCondCrossDiag` differs strictly from the true expectation and
`condCrossDataQuantizedCov`. -/
theorem exists_condCrossDataQuantizedCov_diag_ne_literal_paper :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 1 → ℂ),
      H.PosDef ∧ (∀ k, x k ∈ qam16Constellation) ∧
        (∫ z : Fin 1 → ℂ, receivedDataVec 1 H x z 0 *
            star (quantizedDataVec 1 1 (receivedDataVec 1 H x z) 0) ∂dataNoiseLaw ≠
          literalPaperCondCrossDiag 1 1 H x 0) ∧
        condCrossDataQuantizedCov 1 1 H x 0 0 ≠ literalPaperCondCrossDiag 1 1 H x 0 := by
  let H : Matrix (Fin 1) (Fin 1) ℂ := 1; let x : Fin 1 → ℂ := fun _ ↦ qam16Point 1 1
  have hne : condCrossDataQuantizedCov 1 1 H x 0 0 ≠ literalPaperCondCrossDiag 1 1 H x 0 := by
    intro heq; have hre := congrArg Complex.re heq
    rw [condCrossDataQuantizedCov_apply_diag, literalPaperCondCrossDiag_def,
      show dataSignalMean 1 H x 0 = qam16Point 1 1 by simp [dataSignalMean_def, H, x]] at hre
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.add_re, complexPhiErf_re, complexPhiErf_im, Complex.star_def, Complex.conj_re,
      Complex.conj_im, qam16Point_re, qam16Point_im, mul_one, phiErf_neg] at hre
    have hphi : 0 < phiErf (1 / √10) := phiErf_zero ▸ strictMono_phiErf (by positivity)
    have hs := oneBitScale_pos zero_le_one 1
    linarith [show 0 < oneBitScale 1 1 * (2 * (1 / √10) * phiErf (1 / √10)) by positivity]
  exact ⟨H, x, PosDef.one, fun _ ↦ by rw [qam16Constellation_def, qam16Shell1_def]; simp [x],
    by rw [integral_receivedDataVec_mul_star_quantizedDataVec_dataNoiseLaw]; exact hne, hne⟩
private lemma integral_one_sub_half_sq_le_exp_neg_sq {a : ℝ} (ha : 0 ≤ a) (ha2 : a ^ 2 ≤ 2) :
    a * (1 - a ^ 2 / 3 + a ^ 4 / 20) ≤ ∫ t in (0 : ℝ)..a, rexp (-t ^ 2) := by
  have hi {f : ℝ → ℝ} (h : Continuous f) : IntervalIntegrable f volume 0 a :=
    h.intervalIntegrable 0 a
  have hmono := intervalIntegral.integral_mono_on ha (hi (f := fun t ↦ (1 - t ^ 2 / 2) ^ 2)
      (by fun_prop)) (hi (f := fun t ↦ rexp (-t ^ 2)) (by fun_prop)) fun t ht ↦ by
    have ht2 : t ^ 2 ≤ 2 := (sq_le_sq' (by linarith [ht.1]) ht.2).trans ha2
    have h1 : 1 - t ^ 2 / 2 ≤ rexp (-t ^ 2 / 2) := by linarith [Real.add_one_le_exp (-t ^ 2 / 2)]
    exact (pow_le_pow_left₀ (by linarith) h1 2).trans_eq (by rw [sq, ← Real.exp_add]; congr 1; ring)
  have hcalc : (∫ t in (0 : ℝ)..a, (1 - t ^ 2 / 2) ^ 2) = a * (1 - a ^ 2 / 3 + a ^ 4 / 20) := by
    rw [show (fun t : ℝ ↦ (1 - t ^ 2 / 2) ^ 2) = fun t ↦ 1 - t ^ 2 + (1 / 4 : ℝ) * t ^ 4 by
        ext; ring, intervalIntegral.integral_add (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_sub (hi (by fun_prop)) (hi (by fun_prop)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, integral_pow,
      integral_pow]; norm_num [sub_zero]; ring
  linarith
private lemma exp_neg_le_inv_sum_three {x : ℝ} (hx : 0 ≤ x) :
    rexp (-x) ≤ (1 + x + x ^ 2 / 2)⁻¹ := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, pow_zero,
    Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_succ, Nat.mul_one] at h
  rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by norm_num at h; linarith)
private lemma inv_smul_one {ι : Type*} [Fintype ι] [DecidableEq ι] {c : ℂ} (hc : c ≠ 0) :
    (c • (1 : Matrix ι ι ℂ))⁻¹ = c⁻¹ • (1 : Matrix ι ι ℂ) := Matrix.inv_eq_right_inv <| by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul, mul_inv_cancel₀ hc, one_smul]
private lemma qam16_1x1_distortion_eq (s : ℂ) : (∫ z : Fin 1 → ℂ, dataDistortionVec 1 1
    (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ s) z 0 ∂dataNoiseLaw) = (complexPhiErf s - ((√(1 / π) *
      (Real.exp (-s.re ^ 2) + Real.exp (-s.im ^ 2)) : ℝ) : ℂ) * s) /
    ((1 + Complex.normSq s : ℝ) : ℂ) := by
  have hs1 : oneBitScale 1 1 = 1 := by rw [oneBitScale_def]; norm_num
  have hζ : dataSignalMean 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ s) 0 = s := by
    simp [dataSignalMean_def]
  have hne0 : ((1 + Complex.normSq s : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (by positivity [Complex.normSq_nonneg s])
  have hCinv : (condUnquantizedDataCov 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ s))⁻¹ 0 0 =
      (((1 + Complex.normSq s)⁻¹ : ℝ) : ℂ) := by
    rw [show condUnquantizedDataCov 1 (1 : Matrix (Fin 1) (Fin 1) ℂ) (fun _ ↦ s) = ((1 +
        Complex.normSq s : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by
        ext i j; fin_cases i; fin_cases j; simp [Complex.mul_conj]; ring,
      inv_smul_one hne0, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Complex.ofReal_inv]
  rw [integral_dataDistortionVec_dataNoiseLaw, condDataMean_def, hs1, hζ, Real.sqrt_one,
    Complex.ofReal_one, one_mul, one_mul, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.one_mulVec, dataBussgangGain_def, Matrix.mul_apply, Fin.sum_univ_one,
    conjTranspose_apply, condCrossDataQuantizedCov_apply_diag, hζ, hs1, hCinv, Complex.ofReal_one,
    one_mul, Complex.star_def, map_add, Complex.conj_ofReal, map_mul, ← Complex.star_def,
    ← complexPhiErf_conj, star_star, Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_one]
  rw [Complex.ofReal_add, Complex.ofReal_one] at hne0; field_simp; rw [add_mul, mul_assoc,
    show star s * s = (Complex.normSq s : ℂ) by rw [Complex.star_def, mul_comm, Complex.mul_conj]]
  ring

/-- **Erratum 5, Part 1 (`\eqref{eq:WLMMD}`, `arXiv:2312.04183v1`, line 363)**: for $M = K = 1$,
$\rho = 1$, $\mathbf{H} = \mathbf{I}_1$, and $\mathbf{x} = [1]$,
$\mathbb{E}_{\mathbf{z}}[r \mid x] \neq \sqrt{\rho}\,\mathbf{G}(x)\mathbf{H}\mathbf{x}$ and
$\mathbb{E}_{\mathbf{z}}[d \mid x] \neq 0$. -/
theorem exists_bussgang_condDataMean_ne :
    ∃ (H : Matrix (Fin 1) (Fin 1) ℂ) (x : Fin 1 → ℂ), H.PosDef ∧ condDataMean 1 1 H x 0 ≠
      (√(1 : ℝ) : ℂ) * (dataBussgangGain 1 1 H x *ᵥ (H *ᵥ x)) 0 ∧
      ∫ z : Fin 1 → ℂ, dataDistortionVec 1 1 H x z 0 ∂dataNoiseLaw ≠ 0 := by
  let H : Matrix (Fin 1) (Fin 1) ℂ := 1; let x : Fin 1 → ℂ := fun _ ↦ 1
  have hint_ne : ∫ z : Fin 1 → ℂ, dataDistortionVec 1 1 H x z 0 ∂dataNoiseLaw ≠ 0 := by
    have hexp1 := exp_neg_le_inv_sum_three zero_le_one; norm_num at hexp1
    have hPhi_gt : √(1 / π) * (Real.exp (-1) + 1) < phiErf 1 := by
      rw [phiErf_eq_integral, Real.sqrt_div zero_le_one, Real.sqrt_one,
        show (2 / √π : ℝ) = 2 * (1 / √π) by ring]
      nlinarith [integral_one_sub_half_sq_le_exp_neg_sq zero_le_one (by norm_num),
        show (0 : ℝ) < 1 / √π by positivity [Real.pi_pos]]
    rw [show x = fun _ ↦ 1 from rfl, show H = 1 from rfl, qam16_1x1_distortion_eq]; intro h0
    have hre := congrArg Complex.re ((div_eq_zero_iff.mp h0).resolve_right
      (Complex.ofReal_ne_zero.mpr (by norm_num [Complex.normSq_one])))
    rw [Complex.sub_re, mul_one, complexPhiErf_re, Complex.ofReal_re, Complex.one_re,
      Complex.one_im, Complex.zero_re] at hre; norm_num at hre hPhi_gt; linarith
  refine ⟨H, x, PosDef.one, ?_, hint_ne⟩
  rw [integral_dataDistortionVec_dataNoiseLaw] at hint_ne; exact sub_ne_zero.mp hint_ne
private lemma phiErf_sub_coeff_pos_qam16 {a b : ℝ} (ha : a = 1 / √10 ∨ a = 3 / √10)
    (hb : b = 1 / √10 ∨ b = 3 / √10) :
    √(1 / π) * (Real.exp (-a ^ 2) + Real.exp (-b ^ 2)) * a < phiErf a := by
  have h10sq : √10 ^ 2 = (10 : ℝ) := Real.sq_sqrt (by norm_num)
  have hpi : 0 < √(1 / π) := Real.sqrt_pos.mpr (by positivity [Real.pi_pos])
  have hstep {p : ℝ} (hp : 0 < p) (hp2 : p ^ 2 ≤ 2) (hc : Real.exp (-p ^ 2) + Real.exp (-b ^ 2) <
      2 * (1 - p ^ 2 / 3 + p ^ 4 / 20)) :
      √(1 / π) * (Real.exp (-p ^ 2) + Real.exp (-b ^ 2)) * p < phiErf p := by
    have hi := integral_one_sub_half_sq_le_exp_neg_sq hp.le hp2
    have hphi : phiErf p = 2 * √(1 / π) * ∫ t in (0 : ℝ)..p, rexp (-t ^ 2) := by
      rw [phiErf_eq_integral, Real.sqrt_div zero_le_one, Real.sqrt_one]; ring
    nlinarith [mul_lt_mul_of_pos_right hc hp]
  have hb_le : Real.exp (-b ^ 2) ≤ Real.exp (-(1 / 10 : ℝ)) := Real.exp_le_exp.mpr <| by
    rcases hb with rfl | rfl <;> { rw [div_pow, h10sq]; norm_num }
  have hexp1 := exp_neg_le_inv_sum_three (by norm_num : (0 : ℝ) ≤ 1 / 10); norm_num at hexp1
  rcases ha with rfl | rfl
  · have ha2 : (1 / √10 : ℝ) ^ 2 = 1 / 10 := by rw [div_pow, one_pow, h10sq]
    exact hstep (by positivity) (by rw [ha2]; norm_num)
      (by rw [show (1 / √10 : ℝ) ^ 4 = ((1 / √10 : ℝ) ^ 2) ^ 2 by ring, ha2]; linarith)
  · have ha2 : (3 / √10 : ℝ) ^ 2 = 9 / 10 := by rw [div_pow, h10sq]; norm_num
    have hexp9 := exp_neg_le_inv_sum_three (by norm_num : (0 : ℝ) ≤ 9 / 10); norm_num at hexp9
    exact hstep (by positivity) (by rw [ha2]; norm_num)
      (by rw [show (3 / √10 : ℝ) ^ 4 = ((3 / √10 : ℝ) ^ 2) ^ 2 by ring, ha2]; linarith)
private lemma distortion_mul_star_mrc_pos_qam16 {s : ℂ} (hs : s ∈ qam16Constellation) :
    let c := √(1 / π) * (Real.exp (-s.re ^ 2) + Real.exp (-s.im ^ 2))
    let d := √(2 * (1 + Complex.normSq s))
    0 < ((complexPhiErf s - (c : ℂ) * s) / ((1 + Complex.normSq s : ℝ) : ℂ) *
      star (⟨omegaArcsin (s.re / d), omegaArcsin (s.im / d)⟩ : ℂ)).re := by
  intro c d
  have hmem : (|s.re| = 1 / √10 ∨ |s.re| = 3 / √10) ∧ (|s.im| = 1 / √10 ∨ |s.im| = 3 / √10) := by
    have hdiv (r : ℝ) (hr : r = 1 ∨ r = -1 ∨ r = 3 ∨ r = -3) : |1 / √10 * r| = 1 / √10 ∨
        |1 / √10 * r| = 3 / √10 := by rcases hr with rfl | rfl | rfl | rfl <;>
      simp [abs_mul, abs_of_nonneg (Real.sqrt_nonneg 10), div_eq_mul_inv, mul_comm]
    rw [qam16Constellation_def, qam16Shell1_def, qam16Shell2_def, qam16Shell3_def] at hs
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with (((rfl | rfl | rfl | rfl) | (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)) |
      (rfl | rfl | rfl | rfl)) <;> simp only [qam16Point_re, qam16Point_im] <;>
      exact ⟨hdiv _ (by tauto), hdiv _ (by tauto)⟩
  have hce : c = √(1 / π) * (Real.exp (-|s.re| ^ 2) + Real.exp (-|s.im| ^ 2)) := by simp [c]
  have hterm (t : ℝ) (ht : |t| = 1 / √10 ∨ |t| = 3 / √10) (hlt : c * |t| < phiErf |t|) :
      0 < (phiErf t - c * t) * omegaArcsin (t / d) := by
    have hne : t ≠ 0 := fun h0 ↦ by
      rw [h0, abs_zero] at ht; rcases ht with h | h <;> exact absurd h.symm (by positivity)
    have hpos : 0 < (phiErf |t| - c * |t|) * omegaArcsin (|t| / d) := mul_pos (sub_pos.mpr hlt)
      (omegaArcsin_def _ ▸ mul_pos (by positivity [Real.pi_pos]) (Real.arcsin_pos.mpr
        (div_pos (abs_pos.mpr hne) (Real.sqrt_pos.mpr (by positivity [Complex.normSq_nonneg s])))))
    rcases lt_or_gt_of_ne hne with h | h
    · rw [abs_of_neg h] at hpos; rwa [show phiErf t = -phiErf (-t) by rw [phiErf_neg, neg_neg],
        show omegaArcsin (t / d) = -omegaArcsin (-t / d) by rw [← omegaArcsin_neg, neg_div,
          neg_neg], show (-phiErf (-t) - c * t) * -omegaArcsin (-t / d) = (phiErf (-t) -
          c * (-t)) * omegaArcsin (-t / d) by ring]
    · rwa [abs_of_pos h] at hpos
  have hpos : 0 < ((phiErf s.re - c * s.re) * omegaArcsin (s.re / d) + (phiErf s.im - c * s.im) *
      omegaArcsin (s.im / d)) / (1 + Complex.normSq s) := div_pos (add_pos (hterm s.re hmem.1
      (hce ▸ phiErf_sub_coeff_pos_qam16 hmem.1 hmem.2)) (hterm s.im hmem.2 (hce.symm ▸ add_comm
      (Real.exp (-|s.re| ^ 2)) _ ▸ phiErf_sub_coeff_pos_qam16 hmem.2 hmem.1)))
    (by positivity [Complex.normSq_nonneg s])
  simp only [Complex.mul_re, Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.sub_re,
    Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.star_def,
    Complex.conj_re, Complex.conj_im, complexPhiErf_re, complexPhiErf_im, zero_mul, sub_zero,
    add_zero]; exact lt_of_lt_of_eq hpos (by ring)
private lemma qam16_1x1_mrcTarget (s : ℂ) :
    let C_h : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    mrcTargetVec 1 1 C_h P (pilotBussgangGain 1 1 C_h P)
        (quantizedPilotCovClosedForm 1 1 C_h P) (fun _ ↦ s) 0 =
      ((√(2 / π) : ℝ) : ℂ) * ⟨omegaArcsin (s.re / √(2 * (1 + Complex.normSq s))),
        omegaArcsin (s.im / √(2 * (1 + Complex.normSq s)))⟩ := by
  intro C_h P
  have hα : alphaParam 1 C_h 0 = 2 := by rw [alphaParam_def]; simp [C_h]; norm_num
  have hβ : betaParam 1 C_h (fun _ ↦ s) 0 = 1 + Complex.normSq s := by
    rw [betaParam_def]; simp [C_h]; ring
  have hAp : pilotBussgangGain 1 1 C_h P (0, 0) (0, 0) = ((√(2 / π) : ℝ) : ℂ) := by
    rw [pilotBussgangGain_apply_of_normSq_eq_one 1 1 C_h (fun u k ↦ by
        fin_cases u; fin_cases k; simp [P]) (0, 0), hα, show (2 / π * (1 * ((1 : ℕ) : ℝ) + 1) : ℝ)
        = (2 / π) * 2 by ring, Real.sqrt_mul (by positivity [Real.pi_pos]), mul_div_cancel_right₀ _
      (Real.sqrt_ne_zero'.mpr (by norm_num))]
  have hCrp : (quantizedPilotCovClosedForm 1 1 C_h P)⁻¹ (0, 0) (0, 0) = (1 / 2 : ℂ) := by
    rw [show quantizedPilotCovClosedForm 1 1 C_h P = (2 : ℂ) • (1 : Matrix _ _ ℂ) by
        ext ⟨u, m⟩ ⟨v, n⟩; fin_cases u; fin_cases m; fin_cases v; fin_cases n
        rw [quantizedPilotCovClosedForm_apply_diag]; simp; norm_num, inv_smul_one (by norm_num),
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]; norm_num
  rw [mrcTargetVec_canonical_eq_formula zero_le_one 1 (fun _ ↦ Matrix.PosSemidef.one)
      (fun u k ↦ by fin_cases u; fin_cases k; simp [P]) (fun _ ↦ s) 0, Real.sqrt_one,
    Complex.ofReal_one, one_mul, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_one,
    Matrix.map_apply, kroneckerPilotUE_apply, quantizedCrossCovClosedForm_apply, etaParam_def,
    hCrp, hAp, hα, hβ, C_h, P, Matrix.one_apply_eq, ↓reduceIte, star_one, mul_one, one_mul,
    Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    add_zero]; simp_rw [one_div, inv_mul_eq_div]; norm_num; ring

/-- **Erratum 5, Part 2 (`\eqref{eq:WLMMD}`, `arXiv:2312.04183v1`, line 363)**: for
$M = K = \tau = 1$, $\rho = 1$, $\mathbf{C}_{\mathbf{h}} = \mathbf{I}_1$,
$\mathbf{P} = \mathbf{I}_1$, $\hat{\mathbf{H}} = \mathbf{H} = \mathbf{I}_1$, and 16-QAM
$\mathcal{S}$ with $\mathbf{e}(\mathbf{x}) = \mathbf{e}^{(\mathrm{MRC})}(\mathbf{x})$,
$\mathbf{C}_{\mathbf{r}}$ is positive definite, yet `lmmdCrossMoment ≠ lmmdExactCrossMoment`,
`lmmdReceiver` fails the normal equation, and `lmmdReceiverExact` strictly outperforms
`lmmdReceiver`. -/
theorem exists_lmmdCrossMoment_ne_exact_qam16 :
    let C_h : Fin 1 → Matrix (Fin 1) (Fin 1) ℂ := fun _ ↦ 1
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let H : Matrix (Fin 1) (Fin 1) ℂ := 1
    let e := mrcTargetVec 1 1 C_h P (pilotBussgangGain 1 1 C_h P)
      (quantizedPilotCovClosedForm 1 1 C_h P)
    let C_r := avgQuantizedDataCov 1 1 qam16Constellation H
    C_r.PosDef ∧
      lmmdCrossMoment 1 1 qam16Constellation H e ≠
        lmmdExactCrossMoment 1 1 qam16Constellation H e ∧
      C_r * lmmdReceiver 1 1 qam16Constellation H e ≠
        lmmdExactCrossMoment 1 1 qam16Constellation H e ∧
      lmmdDispersionObjective C_r (lmmdExactCrossMoment 1 1 qam16Constellation H e)
          (lmmdTargetEnergy qam16Constellation e) (lmmdReceiverExact 1 1 qam16Constellation H e) <
        lmmdDispersionObjective C_r (lmmdExactCrossMoment 1 1 qam16Constellation H e)
          (lmmdTargetEnergy qam16Constellation e) (lmmdReceiver 1 1 qam16Constellation H e) ∧
      lmmdStochasticDispersion 1 1 qam16Constellation H e
          (lmmdReceiverExact 1 1 qam16Constellation H e) <
        lmmdStochasticDispersion 1 1 qam16Constellation H e
          (lmmdReceiver 1 1 qam16Constellation H e) := by
  intro C_h P H e C_r
  have hCr : C_r.PosDef := by
    rw [show C_r = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℂ) by
      ext i j; fin_cases i; fin_cases j; simp [C_r, avgQuantizedDataCov_def, Matrix.sum_apply,
        Fintype.card_piFinset, Finset.prod_const, card_qam16Constellation]; norm_num]
    exact (PosDef.one (n := Fin 1) (R := ℂ)).smul (by norm_num)
  have hM : lmmdCrossMoment 1 1 qam16Constellation H e ≠
      lmmdExactCrossMoment 1 1 qam16Constellation H e := by
    intro heq; have hdiff := sub_eq_zero.mpr heq.symm
    rw [lmmdExactCrossMoment_sub_lmmdCrossMoment_eq_distortion] at hdiff
    have hpos : 0 < (∑ x ∈ Fintype.piFinset (fun _ : Fin 1 ↦ qam16Constellation), (∫ z,
        dataDistortionVec 1 1 H x z 0 ∂dataNoiseLaw) * star (e x 0)).re := by
      rw [Complex.re_sum]; refine Finset.sum_pos (fun x hx ↦ ?_) ⟨fun _ ↦ qam16Point 1 1,
        Fintype.mem_piFinset.mpr fun _ ↦ by rw [qam16Constellation_def, qam16Shell1_def]; simp⟩
      have hx0 : x 0 ∈ qam16Constellation := (Fintype.mem_piFinset.mp hx) 0
      rw [show x = fun _ : Fin 1 ↦ x 0 from funext fun i ↦ by fin_cases i; rfl]; dsimp only [H, e]
      rw [qam16_1x1_distortion_eq, qam16_1x1_mrcTarget, star_mul, Complex.star_def,
        Complex.conj_ofReal, ← mul_assoc, mul_comm _ ((√(2 / π) : ℝ) : ℂ), Complex.mul_re,
        Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      exact mul_pos (Real.sqrt_pos.mpr (by positivity [Real.pi_pos]))
        (distortion_mul_star_mrc_pos_qam16 hx0)
    have hre0 := congrArg Complex.re (congrArg (fun M : Matrix (Fin 1) (Fin 1) ℂ ↦ M 0 0) hdiff)
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply, Matrix.of_apply,
      Matrix.zero_apply, Complex.zero_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, card_qam16Constellation, Fintype.card_fin, pow_one] at hre0; nlinarith
  have hNeq : C_r * lmmdReceiver 1 1 qam16Constellation H e ≠
      lmmdExactCrossMoment 1 1 qam16Constellation H e := by
    rw [lmmdReceiver_def, ← Matrix.mul_assoc, hCr.isUnit.pinv_eq_inv, Matrix.mul_nonsing_inv _
      ((Matrix.isUnit_iff_isUnit_det _).mp hCr.isUnit), Matrix.one_mul]; exact hM
  have hV : lmmdReceiver 1 1 qam16Constellation H e ≠
      lmmdReceiverExact 1 1 qam16Constellation H e :=
    fun h ↦ hNeq (h.symm ▸ lmmdExactNormalEq_of_posDef 1 1 qam16Constellation H e hCr)
  exact ⟨hCr, hM, hNeq, lmmdDispersionObjective_strict_min_of_posDef hCr
      (lmmdExactNormalEq_of_posDef 1 1 qam16Constellation H e hCr) _ hV,
    lmmdStochasticDispersion_strict_min_of_posDef zero_le_one 1 qam16Constellation H e hCr hV⟩

/-! ### Part 6: Intended-Domain Non-Vacuity Witness ($K = M = \tau = 2$) -/

private lemma posDef_fin_two_of_isHermitian_strictDiag {A : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) {d : ℝ} (h0 : (A 0 0).re = d) (h1 : (A 1 1).re = d)
    (hoff : ‖A 0 1‖ < d) : A.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hA fun v hv ↦ ?_
  have him : 0 = (star v ⬝ᵥ A *ᵥ v).im := by
    have h := congrArg Complex.im (show star (star v ⬝ᵥ A *ᵥ v) = star v ⬝ᵥ A *ᵥ v by
      rw [← star_dotProduct, star_mulVec, hA.eq, dotProduct_mulVec])
    rw [Complex.star_def, Complex.conj_im] at h; linarith
  have hdiag (i : Fin 2) : (star (v i) * A i i * v i).re = (A i i).re * ‖v i‖ ^ 2 := by
    rw [mul_assoc, mul_left_comm, Complex.star_def, mul_comm (conj (v i)) (v i), Complex.mul_conj,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      Complex.normSq_eq_norm_sq, mul_comm]
  have hcross : (star (v 1) * A 1 0 * v 0).re = (star (v 0) * A 0 1 * v 1).re := by
    rw [congrFun (congrFun hA.eq.symm 1) 0, conjTranspose_apply,
      ← Complex.conj_re (star (v 1) * star (A 0 1) * v 0), ← Complex.star_def]
    simp [mul_assoc, mul_left_comm, mul_comm]
  have hquad : (star v ⬝ᵥ A *ᵥ v).re = d * (‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) + 2 * (star (v 0) * A 0 1 *
      v 1).re := by simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fin.sum_univ_two,
    Complex.add_re, mul_add, ← mul_assoc]; rw [hdiag 0, hdiag 1, h0, h1, hcross]; ring
  have hbound : |(star (v 0) * A 0 1 * v 1).re| ≤ ‖A 0 1‖ * ((‖v 0‖ ^ 2 + ‖v 1‖ ^ 2) / 2) :=
    (Complex.abs_re_le_norm _).trans <| by
      rw [norm_mul, norm_mul, norm_star, mul_assoc, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]) (norm_nonneg _)
  have hv_pos : 0 < ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 := by
    by_contra hle; exact hv <| funext fun i ↦ norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      fin_cases i <;> (dsimp; nlinarith [sq_nonneg ‖v 0‖, sq_nonneg ‖v 1‖])
  exact Complex.pos_iff.mpr ⟨by linarith [(abs_le.mp hbound).1, mul_pos (sub_pos.mpr hoff) hv_pos],
    him⟩

/-- For any $\mathbf{H} \in \mathbb{C}^{2 \times K}$, $\rho \ge 0$, and nonempty $\mathcal{S}$,
$\mathbf{C}_{\mathbf{r}} \in \mathbb{C}^{2 \times 2}$ is positive definite. -/
theorem posDef_avgQuantizedDataCov_fin_two {ρ : ℝ} (hρ : 0 ≤ ρ) (K : ℕ) {K_idx : Type*}
    [Fintype K_idx] [DecidableEq K_idx] {S : Finset ℂ} (hS : S.Nonempty)
    (H : Matrix (Fin 2) K_idx ℂ) : (avgQuantizedDataCov ρ K S H).PosDef := by
  let G := Fintype.piFinset (fun _ : K_idx ↦ S); rcases hS with ⟨s₀, hs₀⟩
  let c : ℝ := (S.card : ℝ) ^ Fintype.card K_idx
  have hG_card : 0 < c := by have := Finset.card_pos.mpr ⟨s₀, hs₀⟩; positivity
  have hdiag (i : Fin 2) : (avgQuantizedDataCov ρ K S H i i).re = ρ * (K : ℝ) + 1 := by
    rw [avgQuantizedDataCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      Finset.sum_congr rfl fun x _ ↦ condQuantizedDataCov_apply_diag ρ K H x i, Finset.sum_const,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
      ← Complex.ofReal_natCast, Nat.cast_pow, ← Complex.ofReal_mul, one_div_mul_cancel hG_card.ne',
      Complex.ofReal_one, one_mul, Complex.ofReal_re]
  have hphi_lt (w : ℂ) : ‖complexPhiErf w‖ < √2 := by
    have hb (u : ℝ) : phiErf u ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).mpr (phiErf_def u ▸
      TauCeti.Real.abs_erf_lt_one u)
    rw [Complex.norm_def]; refine Real.sqrt_lt_sqrt (Complex.normSq_nonneg _) ?_
    rw [Complex.normSq_apply, complexPhiErf_re, complexPhiErf_im]; nlinarith [hb w.re, hb w.im]
  have hterm_lt (x : K_idx → ℂ) : ‖condQuantizedDataCov ρ K H x 0 1‖ < ρ * (K : ℝ) + 1 := by
    let z0 := dataSignalMean ρ H x 0; let z1 := star (dataSignalMean ρ H x 1)
    rw [condQuantizedDataCov_apply_offDiag ρ K H x (by decide : (1 : Fin 2) ≠ 0), norm_mul,
      norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hprod : ‖complexPhiErf z0‖ * ‖complexPhiErf z1‖ < 2 := by
      nlinarith [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2), hphi_lt z0, hphi_lt z1,
        norm_nonneg (complexPhiErf z0), norm_nonneg (complexPhiErf z1)]
    linarith [mul_lt_mul_of_pos_left hprod (by positivity : (0 : ℝ) < (ρ * (K : ℝ) + 1) / 2)]
  have hoff : ‖avgQuantizedDataCov ρ K S H 0 1‖ < ρ * (K : ℝ) + 1 := by
    rw [avgQuantizedDataCov_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hlt := mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty ⟨fun _ ↦ s₀,
      Fintype.mem_piFinset.mpr fun _ ↦ hs₀⟩ fun x _ ↦ hterm_lt x) (by positivity : 0 < 1 / c)
    rw [Finset.sum_const, nsmul_eq_mul, show G.card = S.card ^ Fintype.card K_idx by simp [G,
      Fintype.card_piFinset, Finset.prod_const, Finset.card_univ]] at hlt
    push_cast at hlt; rw [← mul_assoc, one_div_mul_cancel hG_card.ne', one_mul] at hlt
    exact (mul_le_mul_of_nonneg_left (norm_sum_le G _) (by positivity)).trans_lt hlt
  exact posDef_fin_two_of_isHermitian_strictDiag (isHermitian_avgQuantizedDataCov ρ K S H)
    (hdiag 0) (hdiag 1) hoff

/-- **Intended-domain non-vacuity witness ($K = M = \tau = 2$, 16-QAM, $\rho = 1$)**: on
`witnessChannelCov`, `witnessPilotMat`, non-diagonal $\mathbf{H} = \mathbf{C}_{\mathbf{h}_1}$,
and `witnessTransmitVec`, $\mathbf{C}_{\mathbf{y}\mid\mathbf{x}}$ and $\mathbf{C}_{\mathbf{r}}$
are positive definite (`IsUnit`), Bussgang orthogonality holds, `lmmdReceiverExact` solves the
normal equation and strictly minimizes `lmmdStochasticDispersion`, and `mrcTargetVec` matches
Theorem 1. -/
theorem lmmd_nonvacuity_witness :
    let H := witnessChannelCov 1
    let e := mrcTargetVec 1 2 witnessChannelCov witnessPilotMat
      (pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat)
      (quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat)
    let C_r := avgQuantizedDataCov 1 2 qam16Constellation H
    let V_star := lmmdReceiverExact 1 2 qam16Constellation H e
    (∀ k : Fin 2, (witnessChannelCov k).PosDef) ∧ (H 0 1).im ≠ 0 ∧
      (∀ k : Fin 2, witnessTransmitVec k ∈ qam16Constellation) ∧
      (condUnquantizedDataCov 1 H witnessTransmitVec).PosDef ∧
      (∀ n m : Fin 2, ∫ z : Fin 2 → ℂ, dataDistortionVec 1 2 H witnessTransmitVec z n *
          star (receivedDataVec 1 H witnessTransmitVec z m) ∂dataNoiseLaw = 0) ∧
      C_r.PosDef ∧ IsUnit C_r ∧ C_r * V_star = lmmdExactCrossMoment 1 2 qam16Constellation H e ∧
      (∀ V : Matrix (Fin 2) (Fin 2) ℂ, lmmdStochasticDispersion 1 2 qam16Constellation H e V_star ≤
        lmmdStochasticDispersion 1 2 qam16Constellation H e V) ∧
      (∀ V : Matrix (Fin 2) (Fin 2) ℂ, V ≠ V_star →
        lmmdStochasticDispersion 1 2 qam16Constellation H e V_star <
          lmmdStochasticDispersion 1 2 qam16Constellation H e V) ∧
      (∀ k : Fin 2, e witnessTransmitVec k = (√(1 : ℝ) : ℂ) * Matrix.trace
        ((quantizedPilotCovClosedForm 1 2 witnessChannelCov witnessPilotMat)⁻¹ *
          pilotBussgangGain 1 2 witnessChannelCov witnessPilotMat *
          (kroneckerPilotUE (Fin 2) witnessPilotMat k).map star * witnessChannelCov k *
          quantizedCrossCovClosedForm 1 2 witnessChannelCov witnessPilotMat
            witnessTransmitVec)) := by
  intro H e C_r V_star; have hC := witnessChannelCov_posDef
  have hCr := posDef_avgQuantizedDataCov_fin_two zero_le_one 2 qam16Constellation_nonempty H
  exact ⟨hC, by simp [H, witnessChannelCov_apply], witnessTransmitVec_mem_qam16Constellation,
    posDef_condUnquantizedDataCov zero_le_one H witnessTransmitVec,
    integral_dataDistortionVec_mul_star_receivedDataVec_dataNoiseLaw zero_le_one 2 H
      witnessTransmitVec, hCr, hCr.isUnit, lmmdExactNormalEq_of_posDef 1 2 qam16Constellation H
      e hCr, lmmdStochasticDispersion_min_of_posDef zero_le_one 2 qam16Constellation H e hCr,
    fun _ hne ↦ lmmdStochasticDispersion_strict_min_of_posDef zero_le_one 2 qam16Constellation H
      e hCr hne, mrcTargetVec_canonical_eq_formula zero_le_one 2 (fun j ↦ (hC j).posSemidef)
      witnessPilotMat_normSq_eq_one witnessTransmitVec⟩
end Papers.arxiv_2312_04183
end
