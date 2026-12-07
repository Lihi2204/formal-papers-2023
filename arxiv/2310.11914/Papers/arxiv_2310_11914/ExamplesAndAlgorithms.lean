module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Chopin, Francesca R. Crucinio, Anna
   Korba, "A connection between Tempering and Entropic Mirror Descent", arXiv:2310.11914 (v3),
   https://arxiv.org/abs/2310.11914. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Nonparametric.HigherMoments
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2310_11914.Defs
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Tilted
import TauCeti.MeasureTheory.Measure.PiWithDensity
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Examples of Tempering Sequences and Algorithmic Approximations

Formalization of i.i.d. dimension scaling, closed-form Gaussian tempering examples and their
continuous-time ODEs, Sequential Monte Carlo (SMC) importance weight identities, effective sample
size (ESS) bounds, empirical KL and Fisher information estimators, and particle / kernel density
approximations from *A connection between Tempering and Entropic Mirror Descent*
(`arXiv:2310.11914v3`), proved under standard Lean axioms.

## Source correspondence

* Section 3.1 (`main_arxiv.tex:295-298`): `temperedMeasure_pi`, `temperingFisherInfo_pi`,
  `adaptiveStepSize_pi`, `adaptiveStepSize_inv_pi`.
* Section 3.2 (`sub:examples_sequences`, `main_arxiv.tex:322-340`):
  `logDensityRatio_gaussian_var`, `logPartition_gaussian_var`, `temperedMeasure_gaussian_var`,
  `temperingFisherInfo_gaussian_var`, `hasDerivAt_gaussian_var_ode`,
  `hasDerivAt_gaussian_var_ode_canonical`, `stepSizeOfSchedule_neg_exp`,
  `not_hasDerivAt_neg_exp_ode`, `not_hasDerivAt_pos_exp_ode`, `logDensityRatio_gaussian_mean`,
  `logPartition_gaussian_mean`, `temperedMeasure_gaussian_mean`,
  `temperingFisherInfo_gaussian_mean`, `hasDerivAt_gaussian_mean_ode`,
  `hasDerivAt_gaussian_mean_ode_linear`.
* Section 4 (`eq:smc_weight`, `eq:smc_pmd_weight`, `main_arxiv.tex:399-426`, `458-473`):
  `smcWeight_eq_rpow_rnDeriv`, `smcWeight_eq_ratio_ae`, `smcWeight_eq_ratio_ae_initial`,
  `smcWeight_eq_mirror_weight_ae`, `one_le_effectiveSampleSize`, `effectiveSampleSize_le_card`,
  `effectiveSampleSize_eq_card_iff`, `card_div_effectiveSampleSize_sub_one`,
  `empiricalKL_nonneg`, `empiricalKL_eq_zero_iff`, `empiricalFisherInfo_eq_variance`,
  `empiricalFisherInfo_nonneg`.
* Appendix D (`alg:smc`, `eq:kde_pmd`, `eq:pmd_weight`, `eq:mu_tilde`, `eq:kde_srais`,
  `eq:srais_weights`, `main_arxiv.tex:411`, `883`, `906-984`):
  `isProbabilityMeasure_empiricalParticleMeasure`, `integral_empiricalParticleMeasure`,
  `kdeEstimate_nonneg`, `integral_kdeEstimate`, `integral_kdeEstimate_varying`,
  `tendsto_pmd_weight_of_tendsto_density`.
-/

open MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11914

public section

noncomputable section

section TiltedAndIIDScaling

variable {α : Type*} [MeasurableSpace α]

private theorem integral_exp_pos_of_integrable {μ : Measure α} [NeZero μ] {f : α → ℝ}
    (hf : Integrable (fun x ↦ Real.exp (f x)) μ) : 0 < ∫ x, Real.exp (f x) ∂μ := by
  have hnonneg : 0 ≤ᵐ[μ.restrict Set.univ] fun x ↦ Real.exp (f x) :=
    Filter.Eventually.of_forall fun x ↦ (Real.exp_pos (f x)).le
  have hsupp : Function.support (fun x ↦ Real.exp (f x)) = Set.univ := by
    ext x; simp [(Real.exp_pos (f x)).ne']
  rw [← setIntegral_univ, setIntegral_pos_iff_support_of_nonneg_ae hnonneg hf.integrableOn]
  simp [hsupp, NeZero.ne μ]

private theorem ae_rnDeriv_ne_zero_self {μ ν : Measure α} [SigmaFinite μ] [SigmaFinite ν]
    (hμν : μ ≪ ν) : ∀ᵐ x ∂μ, μ.rnDeriv ν x ≠ 0 := by
  have hs : MeasurableSet {x | μ.rnDeriv ν x = 0} :=
    measurableSet_eq_fun (Measure.measurable_rnDeriv μ ν) measurable_const
  have h0 : μ {x | μ.rnDeriv ν x = 0} = 0 := by
    nth_rw 1 [← Measure.withDensity_rnDeriv_eq μ ν hμν]
    rw [withDensity_apply _ hs]; exact setLIntegral_eq_zero hs fun _ hx ↦ hx
  exact ae_iff.mpr (by simpa using h0)

private theorem temperingFisherInfo_nonneg {β : Type*} [MeasurableSpace β] (π μ₀ : Measure β)
    (lam : ℝ) : 0 ≤ temperingFisherInfo π μ₀ lam := by
  rw [temperingFisherInfo_apply]; exact variance_nonneg _ _

private theorem temperedMeasure_eq_tilted_aux (π μ₀ : Measure α) [NeZero μ₀] (lam : ℝ)
    (h_int : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    temperedMeasure π μ₀ lam = μ₀.tilted (fun x ↦ lam * logDensityRatio π μ₀ x) := by
  have hZ : 0 < ∫ x, Real.exp (lam * logDensityRatio π μ₀ x) ∂μ₀ :=
    integral_exp_pos_of_integrable h_int
  rw [temperedMeasure_def, tilted_eq_withDensity_nnreal]; congr 1; ext x
  rw [logPartition_apply, Real.exp_sub, Real.exp_log hZ, ENNReal.ofReal]
  congr 1; ext; exact Real.coe_toNNReal _ (div_nonneg (Real.exp_pos _).le hZ.le)

private theorem isProbabilityMeasure_temperedMeasure_aux (π μ₀ : Measure α) [NeZero μ₀] (lam : ℝ)
    (h_int : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    IsProbabilityMeasure (temperedMeasure π μ₀ lam) := by
  rw [temperedMeasure_eq_tilted_aux π μ₀ lam h_int]; exact isProbabilityMeasure_tilted h_int

/-- `temperedMeasure π μ₀ lam` is absolutely continuous with respect to `μ₀`. -/
theorem temperedMeasure_absolutelyContinuous (π μ₀ : Measure α) (lam : ℝ) :
    temperedMeasure π μ₀ lam ≪ μ₀ := by
  rw [temperedMeasure_def]; exact withDensity_absolutelyContinuous μ₀ _

/-- On a `d`-fold i.i.d. product of mutually absolutely continuous probability measures `π` and
`μ₀`, the product log-density ratio equals the sum of coordinate log-density ratios a.e. -/
theorem ae_logDensityRatio_pi {d : ℕ} (π μ₀ : Measure α) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ₀] (hπ : π ≪ μ₀) (hμ₀ : μ₀ ≪ π) :
    logDensityRatio (Measure.pi fun _ : Fin d ↦ π) (Measure.pi fun _ : Fin d ↦ μ₀)
      =ᵐ[Measure.pi fun _ : Fin d ↦ μ₀]
      fun x ↦ ∑ j : Fin d, logDensityRatio π μ₀ (x j) := by
  set μd : Measure (Fin d → α) := Measure.pi fun _ : Fin d ↦ μ₀
  set πd : Measure (Fin d → α) := Measure.pi fun _ : Fin d ↦ π
  have hπd_eq : πd = μd.withDensity (fun x ↦ ∏ j : Fin d, π.rnDeriv μ₀ (x j)) := by
    have hwd : μ₀.withDensity (π.rnDeriv μ₀) = π := Measure.withDensity_rnDeriv_eq π μ₀ hπ
    have hsf : ∀ _ : Fin d, SigmaFinite (μ₀.withDensity (π.rnDeriv μ₀)) := fun _ ↦ by
      rw [hwd]; infer_instance
    calc
      πd = Measure.pi fun _ : Fin d ↦ μ₀.withDensity (π.rnDeriv μ₀) := by simp only [πd, hwd]
      _ = μd.withDensity (fun x ↦ ∏ j : Fin d, π.rnDeriv μ₀ (x j)) :=
        TauCeti.pi_withDensity (fun _ : Fin d ↦ μ₀) (fun _ ↦ Measure.measurable_rnDeriv π μ₀)
  have hrn : πd.rnDeriv μd =ᵐ[μd] fun x ↦ ∏ j : Fin d, π.rnDeriv μ₀ (x j) := by
    rw [hπd_eq]
    exact Measure.rnDeriv_withDensity μd (Finset.measurable_prod _ fun j _ ↦
      (Measure.measurable_rnDeriv π μ₀).comp (measurable_pi_apply j))
  have hcoord : ∀ᵐ y ∂μ₀, π.rnDeriv μ₀ y ≠ 0 ∧ π.rnDeriv μ₀ y ≠ ⊤ :=
    Filter.Eventually.and (hμ₀.ae_le (ae_rnDeriv_ne_zero_self hπ)) (Measure.rnDeriv_ne_top π μ₀)
  have hall : ∀ᵐ x ∂μd, ∀ j : Fin d, π.rnDeriv μ₀ (x j) ≠ 0 ∧ π.rnDeriv μ₀ (x j) ≠ ⊤ :=
    ae_all_iff.mpr fun j ↦ (Measure.quasiMeasurePreserving_eval (fun _ : Fin d ↦ μ₀) j).ae hcoord
  filter_upwards [hrn, hall] with x hrx hx
  simp only [logDensityRatio_apply, llr_def, hrx, ENNReal.toReal_prod,
    Real.log_prod fun j _ ↦ ENNReal.toReal_ne_zero.mpr (hx j)]

/-- The log-partition function of a `d`-fold i.i.d. product scales linearly with `d`. -/
theorem logPartition_pi {d : ℕ} (π μ₀ : Measure α) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ₀] (hπ : π ≪ μ₀) (hμ₀ : μ₀ ≪ π) (lam : ℝ) :
    logPartition (Measure.pi fun _ : Fin d ↦ π) (Measure.pi fun _ : Fin d ↦ μ₀) lam =
      (d : ℝ) * logPartition π μ₀ lam := by
  have hcongr : (fun x : Fin d → α ↦ Real.exp (lam * logDensityRatio
      (Measure.pi fun _ : Fin d ↦ π) (Measure.pi fun _ : Fin d ↦ μ₀) x))
      =ᵐ[Measure.pi fun _ : Fin d ↦ μ₀]
      fun x ↦ ∏ j : Fin d, Real.exp (lam * logDensityRatio π μ₀ (x j)) := by
    filter_upwards [ae_logDensityRatio_pi (d := d) π μ₀ hπ hμ₀] with x hx
    rw [hx, Finset.mul_sum, Real.exp_sum]
  rw [logPartition_apply, integral_congr_ae hcongr,
    integral_fintype_prod_eq_pow (f := fun y ↦ Real.exp (lam * logDensityRatio π μ₀ y)),
    Fintype.card_fin, Real.log_pow, logPartition_apply]

/-- The tempered measure of a `d`-fold i.i.d. product is the `d`-fold product of the univariate
tempered measure. -/
theorem temperedMeasure_pi {d : ℕ} (π μ₀ : Measure α) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ₀] (hπ : π ≪ μ₀) (hμ₀ : μ₀ ≪ π) (lam : ℝ)
    (h_int : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀) :
    temperedMeasure (Measure.pi fun _ : Fin d ↦ π) (Measure.pi fun _ : Fin d ↦ μ₀) lam =
      Measure.pi fun _ : Fin d ↦ temperedMeasure π μ₀ lam := by
  set μd : Measure (Fin d → α) := Measure.pi fun _ : Fin d ↦ μ₀
  set πd : Measure (Fin d → α) := Measure.pi fun _ : Fin d ↦ π
  have hprob : IsProbabilityMeasure (temperedMeasure π μ₀ lam) :=
    isProbabilityMeasure_temperedMeasure_aux π μ₀ lam h_int
  have hdens : (fun x ↦ ENNReal.ofReal
      (Real.exp (lam * logDensityRatio πd μd x - logPartition πd μd lam))) =ᵐ[μd]
      fun x ↦ ∏ j : Fin d, ENNReal.ofReal
        (Real.exp (lam * logDensityRatio π μ₀ (x j) - logPartition π μ₀ lam)) := by
    filter_upwards [ae_logDensityRatio_pi (d := d) π μ₀ hπ hμ₀] with x hx
    rw [hx, logPartition_pi (d := d) π μ₀ hπ hμ₀ lam, Finset.mul_sum]
    have hsum : (∑ j : Fin d, lam * logDensityRatio π μ₀ (x j)) - (d : ℝ) * logPartition π μ₀ lam =
        ∑ j : Fin d, (lam * logDensityRatio π μ₀ (x j) - logPartition π μ₀ lam) := by
      simp [Finset.sum_sub_distrib]
    rw [hsum, Real.exp_sum, ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (Real.exp_pos _).le]
  have hmeas : Measurable fun y ↦
      ENNReal.ofReal (Real.exp (lam * logDensityRatio π μ₀ y - logPartition π μ₀ lam)) := by
    have hs : Measurable (logDensityRatio π μ₀) := by
      rw [logDensityRatio_def]; exact measurable_llr π μ₀
    exact (((measurable_const.mul hs).sub measurable_const).exp).ennreal_ofReal
  have hsf : ∀ _ : Fin d, SigmaFinite (μ₀.withDensity fun y ↦
      ENNReal.ofReal (Real.exp (lam * logDensityRatio π μ₀ y - logPartition π μ₀ lam))) := by
    intro _; rw [← temperedMeasure_def]; infer_instance
  rw [temperedMeasure_def, withDensity_congr_ae hdens,
    ← TauCeti.pi_withDensity (fun _ : Fin d ↦ μ₀) (fun _ ↦ hmeas)]
  simp [temperedMeasure_def]

/-- Tempering Fisher information scales linearly with dimension `d` on `d`-fold i.i.d. product
distributions: `I_d(λ) = d · I₁(λ)`. -/
theorem temperingFisherInfo_pi {d : ℕ} (π μ₀ : Measure α) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ₀] (hπ : π ≪ μ₀) (hμ₀ : μ₀ ≪ π) (lam : ℝ)
    (h_int : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (h_mem : MemLp (logDensityRatio π μ₀) 2 (temperedMeasure π μ₀ lam)) :
    temperingFisherInfo (Measure.pi fun _ : Fin d ↦ π) (Measure.pi fun _ : Fin d ↦ μ₀) lam =
      (d : ℝ) * temperingFisherInfo π μ₀ lam := by
  have hprob : IsProbabilityMeasure (temperedMeasure π μ₀ lam) :=
    isProbabilityMeasure_temperedMeasure_aux π μ₀ lam h_int
  have hs := (temperedMeasure_absolutelyContinuous
    (Measure.pi fun _ : Fin d ↦ π) (Measure.pi fun _ : Fin d ↦ μ₀) lam).ae_eq
    (ae_logDensityRatio_pi (d := d) π μ₀ hπ hμ₀)
  rw [temperingFisherInfo_apply, variance_congr hs,
    temperedMeasure_pi (d := d) π μ₀ hπ hμ₀ lam h_int]
  have hsum_fn : (fun x : Fin d → α ↦ ∑ j : Fin d, logDensityRatio π μ₀ (x j)) =
      ∑ j : Fin d, fun x : Fin d → α ↦ logDensityRatio π μ₀ (x j) := by ext x; simp
  rw [hsum_fn, variance_sum_pi (μ := fun _ : Fin d ↦ temperedMeasure π μ₀ lam)
    (X := fun _ : Fin d ↦ logDensityRatio π μ₀) (fun _ ↦ h_mem)]
  simp [temperingFisherInfo_apply]

/-- Adaptive tempering step size `c · I_d(λ)^{-1/2}` scales as `d^{-1/2}` on i.i.d. products. -/
theorem adaptiveStepSize_pi {d : ℕ} (π μ₀ : Measure α) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ₀] (hπ : π ≪ μ₀) (hμ₀ : μ₀ ≪ π) (lam c : ℝ)
    (h_int : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (h_mem : MemLp (logDensityRatio π μ₀) 2 (temperedMeasure π μ₀ lam)) :
    c * (temperingFisherInfo (Measure.pi fun _ : Fin d ↦ π)
        (Measure.pi fun _ : Fin d ↦ μ₀) lam) ^ (-(1 / 2 : ℝ)) =
      c * (d : ℝ) ^ (-(1 / 2 : ℝ)) * (temperingFisherInfo π μ₀ lam) ^ (-(1 / 2 : ℝ)) := by
  rw [temperingFisherInfo_pi (d := d) π μ₀ hπ hμ₀ lam h_int h_mem,
    Real.mul_rpow (Nat.cast_nonneg d) (temperingFisherInfo_nonneg π μ₀ lam), mul_assoc]

/-- Inverse-square-root form: `c · (I_d(λ)⁻¹)^{1/2} = c · d^{-1/2} · (I₁(λ)⁻¹)^{1/2}`. -/
theorem adaptiveStepSize_inv_pi {d : ℕ} (π μ₀ : Measure α) [IsProbabilityMeasure π]
    [IsProbabilityMeasure μ₀] (hπ : π ≪ μ₀) (hμ₀ : μ₀ ≪ π) (lam c : ℝ)
    (h_int : Integrable (fun x ↦ Real.exp (lam * logDensityRatio π μ₀ x)) μ₀)
    (h_mem : MemLp (logDensityRatio π μ₀) 2 (temperedMeasure π μ₀ lam)) :
    c * ((temperingFisherInfo (Measure.pi fun _ : Fin d ↦ π)
        (Measure.pi fun _ : Fin d ↦ μ₀) lam)⁻¹) ^ (1 / 2 : ℝ) =
      c * (d : ℝ) ^ (-(1 / 2 : ℝ)) * ((temperingFisherInfo π μ₀ lam)⁻¹) ^ (1 / 2 : ℝ) := by
  have h1 : ∀ x : ℝ, 0 ≤ x → (x⁻¹) ^ (1 / 2 : ℝ) = x ^ (-(1 / 2 : ℝ)) := fun x hx ↦ by
    rw [Real.inv_rpow hx, Real.rpow_neg hx]
  rw [h1 _ (temperingFisherInfo_nonneg _ _ _), h1 _ (temperingFisherInfo_nonneg _ _ _)]
  exact adaptiveStepSize_pi (d := d) π μ₀ hπ hμ₀ lam c h_int h_mem

end TiltedAndIIDScaling

section GaussianExamples

private theorem logDensityRatio_gaussianReal_ae {m₁ m₂ : ℝ} {v₁ v₂ : ℝ≥0}
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    logDensityRatio (gaussianReal m₂ v₂) (gaussianReal m₁ v₁) =ᵐ[gaussianReal m₁ v₁]
      fun x ↦ Real.log (gaussianPDFReal m₂ v₂ x / gaussianPDFReal m₁ v₁ x) := by
  have hmeas : Measurable fun x ↦
      ENNReal.ofReal (gaussianPDFReal m₂ v₂ x / gaussianPDFReal m₁ v₁ x) :=
    ((measurable_gaussianPDFReal m₂ v₂).div (measurable_gaussianPDFReal m₁ v₁)).ennreal_ofReal
  have hwd : gaussianReal m₂ v₂ = (gaussianReal m₁ v₁).withDensity
      fun x ↦ ENNReal.ofReal (gaussianPDFReal m₂ v₂ x / gaussianPDFReal m₁ v₁ x) := by
    rw [gaussianReal_of_var_ne_zero m₂ hv₂, gaussianReal_of_var_ne_zero m₁ hv₁,
      ← withDensity_mul volume (measurable_gaussianPDF m₁ v₁) hmeas]
    congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg m₁ v₁ x),
      mul_div_cancel₀ _ (gaussianPDFReal_pos m₁ v₁ x hv₁).ne']
  have hrn : (gaussianReal m₂ v₂).rnDeriv (gaussianReal m₁ v₁) =ᵐ[gaussianReal m₁ v₁]
      fun x ↦ ENNReal.ofReal (gaussianPDFReal m₂ v₂ x / gaussianPDFReal m₁ v₁ x) := by
    rw [hwd]; exact Measure.rnDeriv_withDensity (gaussianReal m₁ v₁) hmeas
  filter_upwards [hrn] with x hx
  simp only [logDensityRatio_apply, llr_def, hx, ENNReal.toReal_ofReal
    (div_nonneg (gaussianPDFReal_nonneg m₂ v₂ x) (gaussianPDFReal_nonneg m₁ v₁ x))]

private theorem memLp_sq_gaussianReal (v : ℝ≥0) :
    MemLp (fun x : ℝ ↦ x ^ 2) 2 (gaussianReal 0 v) := by
  have h4 : MemLp (id : ℝ → ℝ) (4 : ℝ≥0∞) (gaussianReal 0 v) := by
    simpa using memLp_id_gaussianReal (μ := 0) (v := v) 4
  have hinv : (4 : ℝ≥0∞)⁻¹ + (4 : ℝ≥0∞)⁻¹ = (2 : ℝ≥0∞)⁻¹ := by
    have hnn : ((4 : ℝ≥0)⁻¹ + (4 : ℝ≥0)⁻¹ : ℝ≥0) = (2 : ℝ≥0)⁻¹ := by norm_num
    have hcoe := congrArg ((↑) : ℝ≥0 → ℝ≥0∞) hnn
    simpa [ENNReal.coe_inv] using hcoe
  have htriple : (4 : ℝ≥0∞).HolderTriple 4 2 := ⟨hinv⟩
  have heq : (fun x : ℝ ↦ x ^ 2) = (id : ℝ → ℝ) * id := by ext x; simp [sq]
  rw [heq]; exact h4.mul h4

private theorem logPartition_and_temperedMeasure_of_gaussian_tilt
    {π : Measure ℝ} {lam Z m' : ℝ} {v' : ℝ≥0} {s : ℝ → ℝ} (hv' : v' ≠ 0) (hZ : 0 < Z)
    (hs : logDensityRatio π (gaussianReal 0 1) =ᵐ[gaussianReal 0 1] s)
    (htilt : ∀ x, gaussianPDFReal 0 1 x * Real.exp (lam * s x) = Z * gaussianPDFReal m' v' x) :
    logPartition π (gaussianReal 0 1) lam = Real.log Z ∧
      temperedMeasure π (gaussianReal 0 1) lam = gaussianReal m' v' := by
  have hψ : logPartition π (gaussianReal 0 1) lam = Real.log Z := by
    have hcongr : (fun x ↦ Real.exp (lam * logDensityRatio π (gaussianReal 0 1) x))
        =ᵐ[gaussianReal 0 1] fun x ↦ Real.exp (lam * s x) := by
      filter_upwards [hs] with x hx; rw [hx]
    rw [logPartition_apply, integral_congr_ae hcongr,
      integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, htilt]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one m' hv', mul_one]
  refine ⟨hψ, ?_⟩
  have hdens :
      (fun x ↦ ENNReal.ofReal (Real.exp (lam * logDensityRatio π (gaussianReal 0 1) x -
          logPartition π (gaussianReal 0 1) lam))) =ᵐ[gaussianReal 0 1]
        fun x ↦ ENNReal.ofReal (gaussianPDFReal m' v' x / gaussianPDFReal 0 1 x) := by
    filter_upwards [hs] with x hx
    rw [hx, hψ, Real.exp_sub, Real.exp_log hZ]; congr 1
    have hg : gaussianPDFReal 0 1 x ≠ 0 := (gaussianPDFReal_pos 0 1 x one_ne_zero).ne'
    rw [div_eq_div_iff hZ.ne' hg, mul_comm (Real.exp _), htilt x, mul_comm]
  have hmeas : Measurable fun x ↦
      ENNReal.ofReal (gaussianPDFReal m' v' x / gaussianPDFReal 0 1 x) :=
    ((measurable_gaussianPDFReal m' v').div (measurable_gaussianPDFReal 0 1)).ennreal_ofReal
  rw [temperedMeasure_def, withDensity_congr_ae hdens, gaussianReal_of_var_ne_zero 0 one_ne_zero,
    ← withDensity_mul volume (measurable_gaussianPDF 0 1) hmeas,
    gaussianReal_of_var_ne_zero m' hv']
  congr 1; ext x; simp only [Pi.mul_apply, gaussianPDF_def]
  rw [← ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x),
    mul_div_cancel₀ _ (gaussianPDFReal_pos 0 1 x one_ne_zero).ne']

private theorem gaussian_var_tilt_identity {τ lam : ℝ} (hτ : 0 < τ)
    (hβ : 0 < 1 + (1 / τ ^ 2 - 1) * lam) (x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (lam * (x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ)) =
      (Real.exp (-lam * Real.log τ) / Real.sqrt (1 + (1 / τ ^ 2 - 1) * lam)) *
        gaussianPDFReal 0 ⟨(1 + (1 / τ ^ 2 - 1) * lam)⁻¹, inv_nonneg.mpr hβ.le⟩ x := by
  set β : ℝ := 1 + (1 / τ ^ 2 - 1) * lam
  set vβ : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  have hvβ_coe : (vβ : ℝ) = β⁻¹ := rfl
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, hvβ_coe]
  have hsq : Real.sqrt (2 * Real.pi * β⁻¹) = Real.sqrt (2 * Real.pi) / Real.sqrt β := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_inv, div_eq_mul_inv]
  have hsqrtβ : Real.sqrt β ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
  have hexp :
      Real.exp (-x ^ 2 / 2) * Real.exp (lam * (x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ)) =
        Real.exp (-lam * Real.log τ) * Real.exp (-x ^ 2 / (2 * β⁻¹)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; simp only [β]
    field_simp [hβ.ne', hτ.ne']; ring
  have hβeq : Real.sqrt (1 + (1 / τ ^ 2 - 1) * lam) = Real.sqrt β := rfl
  rw [hsq, inv_div, mul_assoc, hexp, hβeq, ← mul_assoc (Real.exp (-lam * Real.log τ) / Real.sqrt β),
    div_mul_div_comm, mul_comm (Real.exp (-lam * Real.log τ)) (Real.sqrt β),
    mul_div_mul_left _ _ hsqrtβ, div_eq_inv_mul]
  ring

private theorem gaussian_mean_tilt_identity (m lam x : ℝ) :
    gaussianPDFReal 0 1 x * Real.exp (lam * (m * x - m ^ 2 / 2)) =
      Real.exp ((lam ^ 2 - lam) * m ^ 2 / 2) * gaussianPDFReal (lam * m) 1 x := by
  simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have hexp :
      Real.exp (-x ^ 2 / 2) * Real.exp (lam * (m * x - m ^ 2 / 2)) =
        Real.exp ((lam ^ 2 - lam) * m ^ 2 / 2) * Real.exp (-(x - lam * m) ^ 2 / 2) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [mul_assoc, hexp]; ring

/-- Log-density ratio between centered Gaussians `N(0, τ²)` and `N(0, 1)`:
`s(x) = x² · (1 - 1 / τ²) / 2 - log τ` almost everywhere. -/
theorem logDensityRatio_gaussian_var {τ : ℝ} (hτ : 0 < τ) :
    logDensityRatio (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1)
      =ᵐ[gaussianReal 0 1]
      fun x ↦ x ^ 2 * (1 - 1 / τ ^ 2) / 2 - Real.log τ := by
  set vτ : ℝ≥0 := ⟨τ ^ 2, sq_nonneg τ⟩
  have hvτ_coe : (vτ : ℝ) = τ ^ 2 := rfl
  have hv : vτ ≠ 0 := fun h ↦ (pow_pos hτ 2).ne' (congrArg Subtype.val h)
  filter_upwards [logDensityRatio_gaussianReal_ae (m₁ := 0) (m₂ := 0) one_ne_zero hv] with x hx
  rw [hx]; simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one, hvτ_coe]
  have hsqrt : Real.sqrt (2 * Real.pi * τ ^ 2) = Real.sqrt (2 * Real.pi) * τ := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hτ.le]
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  have hrat :
      ((Real.sqrt (2 * Real.pi * τ ^ 2))⁻¹ * Real.exp (-x ^ 2 / (2 * τ ^ 2))) /
          ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x ^ 2 / 2)) =
        τ⁻¹ * Real.exp (x ^ 2 * (1 - 1 / τ ^ 2) / 2) := by
    rw [hsqrt, mul_inv, mul_div_mul_comm, mul_div_cancel_left₀ _ hpi, ← Real.exp_sub]
    congr 2; field_simp [hτ.ne']; ring
  rw [hrat, Real.log_mul (inv_ne_zero hτ.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]
  ring

/-- Log-partition function for tempering from `N(0, 1)` to `N(0, τ²)`. -/
theorem logPartition_gaussian_var {τ lam : ℝ} (hτ : 0 < τ)
    (hβ : 0 < 1 + (1 / τ ^ 2 - 1) * lam) :
    logPartition (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1) lam =
      -lam * Real.log τ - Real.log (Real.sqrt (1 + (1 / τ ^ 2 - 1) * lam)) := by
  have h := (logPartition_and_temperedMeasure_of_gaussian_tilt
    (fun h ↦ (inv_pos.mpr hβ).ne' (congrArg Subtype.val h))
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hβ))
    (logDensityRatio_gaussian_var hτ) (gaussian_var_tilt_identity hτ hβ)).1
  rw [h, Real.log_div (Real.exp_pos _).ne' (Real.sqrt_pos.mpr hβ).ne', Real.log_exp]

/-- Closed-form tempered distribution between `N(0, 1)` and `N(0, τ²)`. -/
theorem temperedMeasure_gaussian_var {τ lam : ℝ} (hτ : 0 < τ)
    (hβ : 0 < 1 + (1 / τ ^ 2 - 1) * lam) :
    temperedMeasure (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1) lam =
      gaussianReal 0 ⟨(1 + (1 / τ ^ 2 - 1) * lam)⁻¹, inv_nonneg.mpr hβ.le⟩ :=
  (logPartition_and_temperedMeasure_of_gaussian_tilt
    (fun h ↦ (inv_pos.mpr hβ).ne' (congrArg Subtype.val h))
    (div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hβ))
    (logDensityRatio_gaussian_var hτ) (gaussian_var_tilt_identity hτ hβ)).2

/-- Closed-form Fisher information for Gaussian tempering (same mean, different variances). -/
theorem temperingFisherInfo_gaussian_var {τ lam : ℝ} (hτ : 0 < τ)
    (hβ : 0 < 1 + (1 / τ ^ 2 - 1) * lam) :
    temperingFisherInfo (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1) lam =
      (1 / τ ^ 2 - 1) ^ 2 / (2 * (1 + (1 / τ ^ 2 - 1) * lam) ^ 2) := by
  set α : ℝ := 1 / τ ^ 2 - 1
  set β : ℝ := 1 + α * lam
  set vβ : ℝ≥0 := ⟨β⁻¹, inv_nonneg.mpr hβ.le⟩
  have hvβ_coe : (vβ : ℝ) = β⁻¹ := rfl
  have hvβ : vβ ≠ 0 := fun h ↦ (inv_pos.mpr hβ).ne' (congrArg Subtype.val h)
  have hac : gaussianReal 0 vβ ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous 0 hvβ).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hs : logDensityRatio (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1)
      =ᵐ[gaussianReal 0 vβ] fun x ↦ -(α / 2) * x ^ 2 - Real.log τ := by
    filter_upwards [hac.ae_eq (logDensityRatio_gaussian_var hτ)] with x hx
    rw [hx]; simp only [α]; ring
  have hmeas_mul : AEStronglyMeasurable (fun x : ℝ ↦ -(α / 2) * x ^ 2) (gaussianReal 0 vβ) :=
    (measurable_const.mul (measurable_id.pow_const 2)).aestronglyMeasurable
  rw [temperingFisherInfo_apply, temperedMeasure_gaussian_var hτ hβ, variance_congr hs,
    variance_sub_const hmeas_mul, variance_const_mul, variance_eq_sub (memLp_sq_gaussianReal vβ)]
  have h4 : (∫ x, ((fun x : ℝ ↦ x ^ 2) ^ 2) x ∂gaussianReal 0 vβ) = 3 * (vβ : ℝ) ^ 2 := by
    have heq : (fun x : ℝ ↦ ((fun y : ℝ ↦ y ^ 2) ^ 2) x) = fun x : ℝ ↦ (x - 0) ^ 4 := by
      ext x; simp only [Pi.pow_apply, sub_zero]; ring
    rw [heq, TauCeti.Probability.integral_sub_pow_four_gaussianReal 0 vβ]
  have h2 : (∫ x, x ^ 2 ∂gaussianReal 0 vβ) = (vβ : ℝ) := by
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 vβ]; ring
  rw [h4, h2, hvβ_coe]; field_simp [hβ.ne']; ring

/-- Exact continuous-time ODE solution for Gaussian tempering (same mean, different variances):
for `τ > 0` (`τ ≠ 1`), `c > 0`, `α = 1 / τ² - 1`, `c' = c · √2 / |α|`,
`λ(t) = (exp(c' · α · t) - 1) / α` solves `dλ/dt = c · I(λ(t))^{-1/2}` with `λ(0) = 0`. -/
theorem hasDerivAt_gaussian_var_ode {τ c : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) (hc : 0 < c) :
    let α : ℝ := 1 / τ ^ 2 - 1
    let c' : ℝ := c * Real.sqrt 2 / |α|
    let lam : ℝ → ℝ := fun t ↦ (Real.exp (c' * α * t) - 1) / α
    lam 0 = 0 ∧ (∀ t : ℝ, 0 < 1 + α * lam t) ∧
      (∀ t : ℝ, 0 < c * (temperingFisherInfo (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩)
        (gaussianReal 0 1) (lam t)) ^ (-(1 / 2 : ℝ))) ∧
      ∀ t : ℝ, HasDerivAt lam
        (c * (temperingFisherInfo (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩)
          (gaussianReal 0 1) (lam t)) ^ (-(1 / 2 : ℝ))) t := by
  intro α c' lam
  have hα : α ≠ 0 := fun h ↦ by
    have h1 : 1 / τ ^ 2 = 1 := sub_eq_zero.mp h
    field_simp [hτ.ne'] at h1; exact hτ1 (by nlinarith)
  have hβt : ∀ t : ℝ, 1 + α * lam t = Real.exp (c' * α * t) := fun t ↦ by
    simp only [lam]; field_simp [hα]; ring
  have hpos : ∀ t : ℝ, 0 < 1 + α * lam t := fun t ↦ by rw [hβt t]; exact Real.exp_pos _
  have hrpow : ∀ t : ℝ,
      (temperingFisherInfo (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1) (lam t)) ^
          (-(1 / 2 : ℝ)) = Real.sqrt 2 * (1 + α * lam t) / |α| := fun t ↦ by
    have hI : temperingFisherInfo (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩) (gaussianReal 0 1) (lam t) =
        (|α| / (Real.sqrt 2 * (1 + α * lam t))) ^ 2 := by
      rw [temperingFisherInfo_gaussian_var hτ (hpos t), div_pow, mul_pow, sq_abs,
        Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hbase : 0 < |α| / (Real.sqrt 2 * (1 + α * lam t)) :=
      div_pos (abs_pos.mpr hα) (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hpos t))
    rw [hI, ← Real.rpow_natCast, ← Real.rpow_mul hbase.le]; norm_num
    rw [Real.rpow_neg_one, inv_div]
  refine ⟨by simp [lam], hpos, fun t ↦ ?_, fun t ↦ ?_⟩
  · rw [hrpow t]
    exact mul_pos hc (div_pos (mul_pos (Real.sqrt_pos.mpr (by norm_num)) (hpos t)) (abs_pos.mpr hα))
  · have hlin : HasDerivAt (fun s : ℝ ↦ c' * α * s) (c' * α) t := by
      simpa using (hasDerivAt_id t).const_mul (c' * α)
    rw [hrpow t, hβt t]
    convert (hlin.exp.sub_const 1).div_const α using 1; simp only [c']; field_simp [hα]

/-- Canonical specialization of `hasDerivAt_gaussian_var_ode` with `c = |α| / √2`:
`λ(t) = (exp(α · t) - 1) / α` solves `dλ/dt = 1 + α · λ(t) = c · I(λ(t))^{-1/2}`. -/
theorem hasDerivAt_gaussian_var_ode_canonical {τ : ℝ} (hτ : 0 < τ) (hτ1 : τ ≠ 1) :
    let α : ℝ := 1 / τ ^ 2 - 1
    let c : ℝ := |α| / Real.sqrt 2
    let lam : ℝ → ℝ := fun t ↦ (Real.exp (α * t) - 1) / α
    lam 0 = 0 ∧ (∀ t : ℝ, HasDerivAt lam (1 + α * lam t) t) ∧
      ∀ t : ℝ, HasDerivAt lam
        (c * (temperingFisherInfo (gaussianReal 0 ⟨τ ^ 2, sq_nonneg τ⟩)
          (gaussianReal 0 1) (lam t)) ^ (-(1 / 2 : ℝ))) t := by
  intro α c lam
  have hα : α ≠ 0 := fun h ↦ by
    have h1 : 1 / τ ^ 2 = 1 := sub_eq_zero.mp h
    field_simp [hτ.ne'] at h1; exact hτ1 (by nlinarith)
  have hc : 0 < c := div_pos (abs_pos.mpr hα) (Real.sqrt_pos.mpr (by norm_num))
  have hc' : c * Real.sqrt 2 / |α| = 1 := by
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    simp only [c]; field_simp [abs_ne_zero.mpr hα, hs2]
  have hmain := hasDerivAt_gaussian_var_ode hτ hτ1 hc
  have hfn :
      (fun t : ℝ ↦ (Real.exp (c * Real.sqrt 2 / |1 / τ ^ 2 - 1| * (1 / τ ^ 2 - 1) * t) - 1) /
        (1 / τ ^ 2 - 1)) = lam := by
    ext t; simp only [lam, α]; rw [hc', one_mul]
  refine ⟨by simp [lam], fun t ↦ ?_, fun t ↦ ?_⟩
  · have h1 : 1 + α * lam t = Real.exp (α * t) := by simp only [lam]; field_simp [hα]; ring
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    rw [h1]; convert (hlin.exp.sub_const 1).div_const α using 1; field_simp [hα]
  · have hd := hmain.2.2.2 t; rw [hfn] at hd; exact hd

/-- The discrete schedule `λ_n = 1 - exp(α · n)` has constant step size `1 - exp(α)`. -/
theorem stepSizeOfSchedule_neg_exp (α : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    stepSizeOfSchedule (fun k ↦ 1 - Real.exp (α * k)) n = 1 - Real.exp α := by
  rw [stepSizeOfSchedule_apply, Nat.cast_sub hn, Nat.cast_one]
  have hexp : Real.exp (α * (n : ℝ)) = Real.exp (α * ((n : ℝ) - 1)) * Real.exp α := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp, show 1 - (1 - Real.exp (α * ((n : ℝ) - 1))) = Real.exp (α * ((n : ℝ) - 1)) by ring,
    show (1 - Real.exp (α * ((n : ℝ) - 1)) * Real.exp α) - (1 - Real.exp (α * ((n : ℝ) - 1))) =
      Real.exp (α * ((n : ℝ) - 1)) * (1 - Real.exp α) by ring,
    mul_div_cancel_left₀ _ (Real.exp_pos _).ne']

/-- Counterexample: for `τ > 1` (`α = 1 / τ² - 1 ∈ (-1, 0)`), `λ(t) = 1 - exp(α · t)` does not
solve `dλ/dt = c · (1 + α · λ(t))` for any `c : ℝ` (missing prefactor `(-α)⁻¹`). -/
theorem not_hasDerivAt_neg_exp_ode {τ : ℝ} (hτ : 1 < τ) (c : ℝ) :
    let α : ℝ := 1 / τ ^ 2 - 1
    ¬ ∀ t : ℝ, HasDerivAt (fun s ↦ 1 - Real.exp (α * s))
        (c * (1 + α * (1 - Real.exp (α * t)))) t := by
  intro α hode
  have hτ_pos : 0 < τ := by linarith
  have hα_neg : α < 0 := by
    have : 1 / τ ^ 2 < 1 := (div_lt_one (by positivity)).mpr (by nlinarith); linarith
  have h1α : 1 + α ≠ 0 := by
    have : 0 < 1 / τ ^ 2 := by positivity
    have : 1 + α = 1 / τ ^ 2 := by simp only [α]; ring
    linarith
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ 1 - Real.exp (α * s)) (-α * Real.exp (α * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    convert (hasDerivAt_const t (1 : ℝ)).sub hlin.exp using 1; ring
  have heq : ∀ t : ℝ, -α * Real.exp (α * t) = c * (1 + α * (1 - Real.exp (α * t))) :=
    fun t ↦ (hderiv t).unique (hode t)
  have hc : c = -α := by have h0 := heq 0; simp at h0; linarith
  have h1 := heq 1; rw [hc, mul_one] at h1
  have hexp_lt : Real.exp α < 1 := Real.exp_lt_one_iff.mpr hα_neg
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hα_neg.ne) h1α) (by linarith)
    (show (-α) * (1 + α) * (1 - Real.exp α) = 0 by linarith)

/-- Counterexample: for `0 < τ < 1` with `τ² ≠ 1 / 2` (`α = 1 / τ² - 1 > 0`, `α ≠ 1`),
`λ(t) = exp(α · t) - 1` does not solve `dλ/dt = c · (1 + α · λ(t))` for any `c : ℝ`. -/
theorem not_hasDerivAt_pos_exp_ode {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (hτ2 : τ ^ 2 ≠ 1 / 2)
    (c : ℝ) :
    let α : ℝ := 1 / τ ^ 2 - 1
    ¬ ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (α * s) - 1)
        (c * (1 + α * (Real.exp (α * t) - 1))) t := by
  intro α hode
  have hα_pos : 0 < α := by
    have : 1 < 1 / τ ^ 2 := (one_lt_div (by positivity)).mpr (by nlinarith); linarith
  have hα_ne1 : α ≠ 1 := fun h ↦ by
    have h1 : 1 / τ ^ 2 = 2 := by simp only [α] at h; linarith
    apply hτ2; field_simp [hτ0.ne'] at h1 ⊢; linarith
  have hderiv : ∀ t : ℝ, HasDerivAt (fun s ↦ Real.exp (α * s) - 1) (α * Real.exp (α * t)) t := by
    intro t
    have hlin : HasDerivAt (fun s : ℝ ↦ α * s) α t := by simpa using (hasDerivAt_id t).const_mul α
    simpa [mul_comm] using hlin.exp.sub_const 1
  have heq : ∀ t : ℝ, α * Real.exp (α * t) = c * (1 + α * (Real.exp (α * t) - 1)) :=
    fun t ↦ (hderiv t).unique (hode t)
  have hc : c = α := by have h0 := heq 0; simp at h0; linarith
  have h1 := heq 1; rw [hc, mul_one] at h1
  have hexp_gt : 1 < Real.exp α := Real.one_lt_exp_iff.mpr hα_pos
  exact mul_ne_zero (mul_ne_zero hα_pos.ne' (sub_ne_zero.mpr hα_ne1.symm)) (by linarith)
    (show α * (1 - α) * (Real.exp α - 1) = 0 by linarith)

/-- Log-density ratio between `N(m, 1)` and `N(0, 1)`: `s(x) = m · x - m² / 2` a.e. -/
theorem logDensityRatio_gaussian_mean (m : ℝ) :
    logDensityRatio (gaussianReal m 1) (gaussianReal 0 1) =ᵐ[gaussianReal 0 1]
      fun x ↦ m * x - m ^ 2 / 2 := by
  filter_upwards [logDensityRatio_gaussianReal_ae (m₁ := 0) (m₂ := m) one_ne_zero one_ne_zero]
    with x hx
  rw [hx]; simp only [gaussianPDFReal_def, sub_zero, NNReal.coe_one, mul_one]
  have hpi : (Real.sqrt (2 * Real.pi))⁻¹ ≠ 0 :=
    inv_ne_zero (Real.sqrt_pos.mpr (by positivity)).ne'
  rw [mul_div_mul_left _ _ hpi, ← Real.exp_sub, Real.log_exp]; ring

/-- Log-partition function for tempering from `N(0, 1)` to `N(m, 1)`. -/
theorem logPartition_gaussian_mean (m lam : ℝ) :
    logPartition (gaussianReal m 1) (gaussianReal 0 1) lam = (lam ^ 2 - lam) * m ^ 2 / 2 := by
  have h := (logPartition_and_temperedMeasure_of_gaussian_tilt (v' := 1) one_ne_zero
    (Real.exp_pos _) (logDensityRatio_gaussian_mean m) (gaussian_mean_tilt_identity m lam)).1
  rw [h, Real.log_exp]

/-- Closed-form tempered distribution between `N(0, 1)` and `N(m, 1)`: `μ_λ = N(λ · m, 1)`. -/
theorem temperedMeasure_gaussian_mean (m lam : ℝ) :
    temperedMeasure (gaussianReal m 1) (gaussianReal 0 1) lam = gaussianReal (lam * m) 1 :=
  (logPartition_and_temperedMeasure_of_gaussian_tilt (v' := 1) one_ne_zero
    (Real.exp_pos _) (logDensityRatio_gaussian_mean m) (gaussian_mean_tilt_identity m lam)).2

/-- Constant Fisher information for unit-variance shifted Gaussians: `I(λ) = m²`. -/
theorem temperingFisherInfo_gaussian_mean (m lam : ℝ) :
    temperingFisherInfo (gaussianReal m 1) (gaussianReal 0 1) lam = m ^ 2 := by
  have hac : gaussianReal (lam * m) 1 ≪ gaussianReal 0 1 :=
    (gaussianReal_absolutelyContinuous (lam * m) one_ne_zero).trans
      (gaussianReal_absolutelyContinuous' 0 one_ne_zero)
  have hmeas : AEStronglyMeasurable (fun x : ℝ ↦ m * x) (gaussianReal (lam * m) 1) :=
    (measurable_const.mul measurable_id).aestronglyMeasurable
  rw [temperingFisherInfo_apply, temperedMeasure_gaussian_mean m lam,
    variance_congr (hac.ae_eq (logDensityRatio_gaussian_mean m)), variance_sub_const hmeas,
    variance_const_mul, variance_fun_id_gaussianReal]
  simp

/-- Linear continuous-time ODE solution for unit-variance shifted Gaussians:
for `m ≠ 0`, `λ(t) = (c / |m|) · t` satisfies `λ(0) = 0`, `0 < I(λ(t))`, and
`dλ/dt = c · I(λ(t))^{-1/2}`. -/
theorem hasDerivAt_gaussian_mean_ode {m : ℝ} (hm : m ≠ 0) (c : ℝ) :
    let lam : ℝ → ℝ := fun t ↦ (c / |m|) * t
    lam 0 = 0 ∧
      (∀ t : ℝ, 0 < temperingFisherInfo (gaussianReal m 1) (gaussianReal 0 1) (lam t)) ∧
      ∀ t : ℝ, HasDerivAt lam
        (c * (temperingFisherInfo (gaussianReal m 1) (gaussianReal 0 1) (lam t)) ^
          (-(1 / 2 : ℝ))) t := by
  intro lam
  refine ⟨by simp [lam],
    fun t ↦ by rw [temperingFisherInfo_gaussian_mean]; exact sq_pos_of_ne_zero hm,
    fun t ↦ ?_⟩
  rw [temperingFisherInfo_gaussian_mean]
  have hrpow : (m ^ 2) ^ (-(1 / 2 : ℝ)) = |m|⁻¹ := by
    rw [← sq_abs m, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg m)]; norm_num
    exact Real.rpow_neg_one |m|
  rw [hrpow, ← div_eq_mul_inv]
  simpa [lam] using (hasDerivAt_id t).const_mul (c / |m|)

/-- Specialization of `hasDerivAt_gaussian_mean_ode` to `0 < m`, `c = m²`: `λ(t) = m · t`. -/
theorem hasDerivAt_gaussian_mean_ode_linear {m : ℝ} (hm : 0 < m) :
    let lam : ℝ → ℝ := fun t ↦ m * t
    lam 0 = 0 ∧
      ∀ t : ℝ, HasDerivAt lam
        (m ^ 2 * (temperingFisherInfo (gaussianReal m 1) (gaussianReal 0 1) (lam t)) ^
          (-(1 / 2 : ℝ))) t := by
  intro lam
  have h := hasDerivAt_gaussian_mean_ode hm.ne' (m ^ 2)
  have hdiv : m ^ 2 / |m| = m := by rw [abs_of_pos hm, sq, mul_div_cancel_right₀ _ hm.ne']
  exact ⟨by simp [lam], fun t ↦ by simpa [hdiv] using h.2.2 t⟩

end GaussianExamples

section SMCWeights

variable {α : Type*} [MeasurableSpace α]

/-- Pointwise power form of the incremental SMC weight for positive finite `dπ/dμ₀(x)`. -/
theorem smcWeight_eq_rpow_rnDeriv (π μ₀ : Measure α) (lamPrev lamCurr : ℝ) {x : α}
    (hpos : 0 < (π.rnDeriv μ₀ x).toReal) :
    smcWeight π μ₀ lamPrev lamCurr x = (π.rnDeriv μ₀ x).toReal ^ (lamCurr - lamPrev) := by
  rw [smcWeight_apply, logDensityRatio_apply, llr_def, Real.rpow_def_of_pos hpos, mul_comm]

/-- Almost-everywhere ratio representation of the incremental SMC weight with respect to a
dominating reference measure `ref`. -/
theorem smcWeight_eq_ratio_ae (π μ₀ ref : Measure α) [SigmaFinite π] [SigmaFinite μ₀]
    [SigmaFinite ref] (hπμ : π ≪ μ₀) (hμ₀ref : μ₀ ≪ ref) (lamPrev lamCurr : ℝ) :
    smcWeight π μ₀ lamPrev lamCurr =ᵐ[π]
      fun x ↦ ((π.rnDeriv ref x).toReal / (μ₀.rnDeriv ref x).toReal) ^ (lamCurr - lamPrev) := by
  have hπref : π ≪ ref := hπμ.trans hμ₀ref
  filter_upwards [hπref.ae_eq (Measure.rnDeriv_mul_rnDeriv hπμ), ae_rnDeriv_ne_zero_self hπref,
    hπμ.ae_le (ae_rnDeriv_ne_zero_self hμ₀ref), hπref.ae_le (Measure.rnDeriv_ne_top π ref),
    hπref.ae_le (Measure.rnDeriv_ne_top μ₀ ref)] with x hcx hπ0 hμ0 hπt hμt
  have hmul : (π.rnDeriv μ₀ x).toReal * (μ₀.rnDeriv ref x).toReal = (π.rnDeriv ref x).toReal := by
    rw [← ENNReal.toReal_mul]; exact congrArg ENNReal.toReal hcx
  have hμ_rpos : 0 < (μ₀.rnDeriv ref x).toReal := ENNReal.toReal_pos hμ0 hμt
  have hdiv : (π.rnDeriv μ₀ x).toReal = (π.rnDeriv ref x).toReal / (μ₀.rnDeriv ref x).toReal :=
    eq_div_of_mul_eq hμ_rpos.ne' hmul
  rw [smcWeight_eq_rpow_rnDeriv π μ₀ lamPrev lamCurr
    (hdiv ▸ div_pos (ENNReal.toReal_pos hπ0 hπt) hμ_rpos), hdiv]

/-- Under mutual absolute continuity `μ₀ ≪ π`, the SMC ratio identity also holds `μ₀`-a.e. -/
theorem smcWeight_eq_ratio_ae_initial (π μ₀ ref : Measure α) [SigmaFinite π] [SigmaFinite μ₀]
    [SigmaFinite ref] (hπμ : π ≪ μ₀) (hμ₀π : μ₀ ≪ π) (hμ₀ref : μ₀ ≪ ref)
    (lamPrev lamCurr : ℝ) :
    smcWeight π μ₀ lamPrev lamCurr =ᵐ[μ₀]
      fun x ↦ ((π.rnDeriv ref x).toReal / (μ₀.rnDeriv ref x).toReal) ^ (lamCurr - lamPrev) :=
  hμ₀π.ae_eq (smcWeight_eq_ratio_ae π μ₀ ref hπμ hμ₀ref lamPrev lamCurr)

/-- Mirror-descent proportionality identity for SMC weights with
`γ = (λ_n - λ_{n-1}) / (1 - λ_{n-1})`: `w_n(x) = exp(-γ · ψ(λ_{n-1})) · (dπ/dμ_{n-1}(x))^γ`. -/
theorem smcWeight_eq_mirror_weight_ae (π μ₀ : Measure α) [SigmaFinite π] [SigmaFinite μ₀]
    [NeZero μ₀] (hπμ : π ≪ μ₀) (lamPrev lamCurr : ℝ) (hlam : lamPrev ≠ 1)
    (h_int : Integrable (fun x ↦ Real.exp (lamPrev * logDensityRatio π μ₀ x)) μ₀) :
    let γ : ℝ := (lamCurr - lamPrev) / (1 - lamPrev)
    smcWeight π μ₀ lamPrev lamCurr =ᵐ[π]
      fun x ↦ Real.exp (-γ * logPartition π μ₀ lamPrev) *
        Real.exp (γ * llr π (temperedMeasure π μ₀ lamPrev) x) := by
  intro γ
  have h1m : 1 - lamPrev ≠ 0 := sub_ne_zero.mpr hlam.symm
  have hllr : llr π (temperedMeasure π μ₀ lamPrev) =ᵐ[π]
      fun x ↦ -(lamPrev * logDensityRatio π μ₀ x) + logPartition π μ₀ lamPrev +
        logDensityRatio π μ₀ x := by
    rw [temperedMeasure_eq_tilted_aux π μ₀ lamPrev h_int]
    filter_upwards [llr_tilted_right hπμ h_int] with x hx
    rw [hx, logPartition_apply, logDensityRatio_apply]
  filter_upwards [hllr] with x hx
  rw [smcWeight_apply, hx, ← Real.exp_add]; congr 1; simp only [γ]; field_simp [h1m]; ring

end SMCWeights

section EffectiveSampleSize

private theorem sum_sq_sub_mean {N : ℕ} (hN : 0 < N) (f : Fin N → ℝ) :
    ∑ i : Fin N, (f i - (1 / (N : ℝ)) * ∑ j : Fin N, f j) ^ 2 =
      (∑ i : Fin N, f i ^ 2) - (1 / (N : ℝ)) * (∑ i : Fin N, f i) ^ 2 := by
  set m : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, f j
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hsum : ∑ i : Fin N, f i = (N : ℝ) * m := by simp only [m]; field_simp [hNne]
  have hexp : ∀ i : Fin N, (f i - m) ^ 2 = f i ^ 2 - 2 * m * f i + m ^ 2 := fun i ↦ by ring
  simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [hsum]; field_simp [hNne]; ring

private theorem sum_sq_pos_of_exists_pos {N : ℕ} {w : Fin N → ℝ} (hpos : ∃ i : Fin N, 0 < w i) :
    0 < ∑ i : Fin N, w i ^ 2 := by
  rcases hpos with ⟨i₀, hi₀⟩
  exact Finset.sum_pos' (fun i _ ↦ sq_nonneg (w i)) ⟨i₀, Finset.mem_univ i₀, sq_pos_of_pos hi₀⟩

/-- Lower bound on the effective sample size: `1 ≤ ESS(w)` for nonnegative nonzero weights. -/
theorem one_le_effectiveSampleSize {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hpos : ∃ i : Fin N, 0 < w i) : 1 ≤ effectiveSampleSize w := by
  rw [effectiveSampleSize_def]
  exact ProbabilityTheory.one_le_effectiveSampleSize_normalizeWeights hw hpos

/-- Upper bound on the effective sample size: `ESS(w) ≤ N` by `EnsembleFilter`. -/
theorem effectiveSampleSize_le_card {N : ℕ} {w : Fin N → ℝ} (hpos : ∃ i : Fin N, 0 < w i) :
    effectiveSampleSize w ≤ (N : ℝ) := by
  rcases hpos with ⟨i₀, hi₀⟩
  have habs_le : effectiveSampleSize w ≤ effectiveSampleSize (fun i ↦ |w i|) := by
    simp only [effectiveSampleSize_apply, sq_abs]
    exact div_le_div_of_nonneg_right
      (sq_le_sq.mpr (by simpa [abs_of_nonneg (Finset.sum_nonneg fun i _ ↦ abs_nonneg (w i))]
        using Finset.abs_sum_le_sum_abs w Finset.univ))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg (w i))
  have hcard := ProbabilityTheory.effectiveSampleSize_normalizeWeights_le_card
    (wHat := fun i : Fin N ↦ |w i|) (fun _ ↦ abs_nonneg _) ⟨i₀, abs_pos.mpr hi₀.ne'⟩
  rw [← effectiveSampleSize_def, Fintype.card_fin] at hcard
  exact habs_le.trans hcard

/-- Equality characterization: `ESS(w) = N` if and only if all weights are equal. -/
theorem effectiveSampleSize_eq_card_iff {N : ℕ} {w : Fin N → ℝ}
    (hpos : ∃ i : Fin N, 0 < w i) :
    effectiveSampleSize w = (N : ℝ) ↔ ∀ i j : Fin N, w i = w j := by
  rcases hpos with ⟨i₀, hi₀⟩
  have hN : 0 < N := Fin.pos i₀
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  set m : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, w j
  rw [effectiveSampleSize_apply, div_eq_iff (sum_sq_pos_of_exists_pos ⟨i₀, hi₀⟩).ne']
  constructor
  · intro heq
    have hzero : ∑ i : Fin N, (w i - m) ^ 2 = 0 := by
      rw [sum_sq_sub_mean hN w, heq]; field_simp [hNne]; ring
    have hwm : ∀ i : Fin N, w i = m := fun i ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (w j - m)).mp hzero i
        (Finset.mem_univ i)))
    intro i j; rw [hwm i, hwm j]
  · intro heq
    have hconst : ∀ i : Fin N, w i = w i₀ := fun i ↦ heq i i₀
    simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring

/-- Exact empirical `χ²` identity: `N / ESS(w) - 1 = (1 / N) ∑_i (w_i / w̄ - 1)²`. -/
theorem card_div_effectiveSampleSize_sub_one {N : ℕ} {w : Fin N → ℝ} (hw : ∀ i, 0 ≤ w i)
    (hpos : ∃ i : Fin N, 0 < w i) :
    (N : ℝ) / effectiveSampleSize w - 1 =
      (1 / (N : ℝ)) * ∑ i : Fin N, (w i / ((1 / (N : ℝ)) * ∑ j : Fin N, w j) - 1) ^ 2 := by
  rcases hpos with ⟨i₀, hi₀⟩
  have hN : 0 < N := Fin.pos i₀
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsq_pos : 0 < ∑ i : Fin N, w i ^ 2 := sum_sq_pos_of_exists_pos ⟨i₀, hi₀⟩
  set m : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, w j
  have hm_pos : 0 < m := mul_pos (one_div_pos.mpr hNpos)
    (Finset.sum_pos' (fun i _ ↦ hw i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩)
  have hterm : ∀ i : Fin N, (w i / m - 1) ^ 2 = (1 / m ^ 2) * (w i - m) ^ 2 := fun i ↦ by
    field_simp [hm_pos.ne']
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_sq_sub_mean hN w, effectiveSampleSize_apply,
    show ∑ j : Fin N, w j = (N : ℝ) * m by simp only [m]; field_simp [hNpos.ne']]
  field_simp [hNpos.ne', hm_pos.ne', hsq_pos.ne']

end EffectiveSampleSize

section EmpiricalEstimators

private theorem log_eq_sub_one_iff_of_pos {x : ℝ} (hx : 0 < x) : Real.log x = x - 1 ↔ x = 1 := by
  constructor
  · intro h; by_contra hne
    have hlt : (x - 1) + 1 < Real.exp (x - 1) := Real.add_one_lt_exp (sub_ne_zero.mpr hne)
    rw [← h, Real.exp_log hx] at hlt; linarith
  · rintro rfl; simp

private theorem empiricalKL_eq_sum_sub_log {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ}
    (hw : ∀ i, 0 < w i) :
    let m : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, w j
    empiricalKL w = (1 / (N : ℝ)) * ∑ i : Fin N, (w i / m - 1 - Real.log (w i / m)) := by
  intro m
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsum_pos : 0 < ∑ j : Fin N, w j :=
    Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩
  have hm_pos : 0 < m := mul_pos (one_div_pos.mpr hNpos) hsum_pos
  have hlog : ∀ i : Fin N, Real.log (w i / m) = Real.log (w i) - Real.log m := fun i ↦
    Real.log_div (hw i).ne' hm_pos.ne'
  have hdivm : (∑ i : Fin N, w i) / m = (N : ℝ) := by
    simp only [m]; field_simp [hNpos.ne', hsum_pos.ne']
  rw [empiricalKL_apply]
  change -(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (w i) + Real.log m = _
  simp_rw [hlog, Finset.sum_sub_distrib, ← Finset.sum_div, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hdivm]
  field_simp [hNpos.ne']; ring

/-- The empirical log-weight KL estimator is nonnegative for positive weights `w_i > 0`. -/
theorem empiricalKL_nonneg {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    0 ≤ empiricalKL w := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hm_pos : 0 < (1 / (N : ℝ)) * ∑ j : Fin N, w j := mul_pos (one_div_pos.mpr hNpos)
    (Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  rw [empiricalKL_eq_sum_sub_log hN hw]
  exact mul_nonneg (one_div_nonneg.mpr hNpos.le) (Finset.sum_nonneg fun i _ ↦ by
    linarith [Real.log_le_sub_one_of_pos (div_pos (hw i) hm_pos)])

/-- The empirical log-weight KL estimator vanishes if and only if all weights are equal. -/
theorem empiricalKL_eq_zero_iff {N : ℕ} (hN : 0 < N) {w : Fin N → ℝ} (hw : ∀ i, 0 < w i) :
    empiricalKL w = 0 ↔ ∀ i j : Fin N, w i = w j := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  set m : ℝ := (1 / (N : ℝ)) * ∑ j : Fin N, w j
  have hm_pos : 0 < m := mul_pos (one_div_pos.mpr hNpos)
    (Finset.sum_pos (fun j _ ↦ hw j) ⟨⟨0, hN⟩, Finset.mem_univ _⟩)
  have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin N)),
      0 ≤ w i / m - 1 - Real.log (w i / m) := fun i _ ↦ by
    linarith [Real.log_le_sub_one_of_pos (div_pos (hw i) hm_pos)]
  rw [empiricalKL_eq_sum_sub_log hN hw, mul_eq_zero, or_iff_right (one_div_ne_zero hNpos.ne'),
    Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  constructor
  · intro hall i j
    have hwi : ∀ k : Fin N, w k = m := fun k ↦ by
      have hk := hall k (Finset.mem_univ k)
      exact (div_eq_one_iff_eq hm_pos.ne').mp
        ((log_eq_sub_one_iff_of_pos (div_pos (hw k) hm_pos)).mp (by linarith))
    rw [hwi i, hwi j]
  · intro heq i _
    have hm_eq : m = w i := by
      have hconst : ∀ j : Fin N, w j = w i := fun j ↦ heq j i
      simp only [m, hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']
    rw [hm_eq, div_self (hw i).ne']; simp

/-- The empirical Fisher information estimator equals the sample variance of `s`. -/
theorem empiricalFisherInfo_eq_variance {N : ℕ} (hN : 0 < N) (s : Fin N → ℝ) :
    empiricalFisherInfo s =
      (1 / (N : ℝ)) * ∑ i : Fin N, (s i - (1 / (N : ℝ)) * ∑ j : Fin N, s j) ^ 2 := by
  rw [empiricalFisherInfo_apply, sum_sq_sub_mean hN s]
  field_simp [Nat.cast_ne_zero.mpr hN.ne']

/-- The empirical Fisher information estimator is always nonnegative for `N ≥ 1`. -/
theorem empiricalFisherInfo_nonneg {N : ℕ} (hN : 0 < N) (s : Fin N → ℝ) :
    0 ≤ empiricalFisherInfo s := by
  rw [empiricalFisherInfo_eq_variance hN s]
  exact mul_nonneg (one_div_nonneg.mpr (Nat.cast_nonneg N))
    (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)

/-- The empirical Fisher information estimator coincides unconditionally with
`ProbabilityTheory.sampleVariance`. -/
theorem empiricalFisherInfo_eq_sampleVariance {N : ℕ} (s : Fin N → ℝ) :
    empiricalFisherInfo s = ProbabilityTheory.sampleVariance s := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp [empiricalFisherInfo_apply, ProbabilityTheory.sampleVariance_of_isEmpty]
  · rw [empiricalFisherInfo_eq_variance hN s, ProbabilityTheory.sampleVariance_def,
      ProbabilityTheory.sampleCentralMoment_def]
    simp only [ProbabilityTheory.sampleMean_apply, Fintype.card_fin, div_eq_mul_inv, one_mul]
    rw [mul_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

end EmpiricalEstimators

section ParticleAndKDE

/-- An empirical particle measure with nonnegative weights summing to `1` is a probability
measure. -/
theorem isProbabilityMeasure_empiricalParticleMeasure {α : Type*} [MeasurableSpace α] {N : ℕ}
    (weights : Fin N → ℝ) (particles : Fin N → α) (hw : ∀ i, 0 ≤ weights i)
    (hsum : ∑ i : Fin N, weights i = 1) :
    IsProbabilityMeasure (empiricalParticleMeasure weights particles) := by
  refine ⟨?_⟩
  rw [empiricalParticleMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
    ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ hw i, hsum, ENNReal.ofReal_one]

/-- Integration against an empirical weighted particle measure equals the weighted particle sum. -/
theorem integral_empiricalParticleMeasure {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] {N : ℕ} (weights : Fin N → ℝ) (particles : Fin N → α)
    (hw : ∀ i, 0 ≤ weights i) (φ : α → ℝ) :
    ∫ x, φ x ∂(empiricalParticleMeasure weights particles) =
      ∑ i : Fin N, weights i * φ (particles i) := by
  rw [empiricalParticleMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · intro i _; exact (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top

/-- Pointwise nonnegativity of the kernel density estimate for nonnegative weights and kernel. -/
theorem kdeEstimate_nonneg {E : Type*} [Sub E] {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → E) (kernel : E → ℝ) (hw : ∀ i, 0 ≤ weights i)
    (hK : ∀ x, 0 ≤ kernel x) (x : E) : 0 ≤ kdeEstimate weights particles kernel x := by
  rw [kdeEstimate_apply]
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (hK (x - particles i))

/-- Normalization of the SRAIS varying-bandwidth kernel density estimate
`q_n(x) = ∑_i U_i K_{h_i}(x - X_i)` under any right-translation invariant measure `μ`. -/
theorem integral_kdeEstimate_varying {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → E) (kernels : Fin N → E → ℝ) (hsum : ∑ i : Fin N, weights i = 1)
    (hK_int : ∀ i, Integrable (kernels i) μ) (hK_one : ∀ i, ∫ x, kernels i x ∂μ = 1) :
    ∫ x, (∑ i : Fin N, weights i * kernels i (x - particles i)) ∂μ = 1 := by
  rw [integral_finsetSum]
  · simp_rw [integral_const_mul, integral_sub_right_eq_self, hK_one, mul_one]; exact hsum
  · intro i _; exact ((hK_int i).comp_sub_right (particles i)).const_mul (weights i)

/-- Normalization of the PMD kernel density estimate under any right-translation invariant
measure `μ`: if `∑_i V_i = 1` and `∫ K dμ = 1`, then `∫ q_n dμ = 1`. -/
theorem integral_kdeEstimate {E : Type*} [AddGroup E] [MeasurableSpace E] [MeasurableAdd E]
    {μ : Measure E} [μ.IsAddRightInvariant] {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → E) (kernel : E → ℝ) (hsum : ∑ i : Fin N, weights i = 1)
    (hK_int : Integrable kernel μ) (hK_one : ∫ x, kernel x ∂μ = 1) :
    ∫ x, kdeEstimate weights particles kernel x ∂μ = 1 := by
  rw [kdeEstimate_def]
  exact integral_kdeEstimate_varying weights particles (fun _ ↦ kernel) hsum
    (fun _ ↦ hK_int) (fun _ ↦ hK_one)

/-- Convergence of the idealized PMD weight `(π(x) / q_h(x))^γ` to `(π(x) / μ_{n-1}(x))^γ`
whenever `q_h(x) → μ_{n-1}(x) > 0` and `π(x) > 0`. -/
theorem tendsto_pmd_weight_of_tendsto_density {ι : Type*} {l : Filter ι} {q : ι → ℝ}
    {πx μx γ : ℝ} (hπ : 0 < πx) (hμ : 0 < μx) (hq : Tendsto q l (𝓝 μx)) :
    Tendsto (fun h ↦ (πx / q h) ^ γ) l (𝓝 ((πx / μx) ^ γ)) :=
  (tendsto_const_nhds.div hq hμ.ne').rpow_const (Or.inl (div_pos hπ hμ).ne')

end ParticleAndKDE

end

end

end Papers.arxiv_2310_11914
