module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhyung Park, Simon Buchholz, Bernhard
   Schölkopf, Krikamol Muandet, "A Measure-Theoretic Axiomatisation of Causality",
   arXiv:2305.17139 (v1), https://arxiv.org/abs/2305.17139. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17139.TwoCoordGaussian
public import Papers.arxiv_2305_17139.Sources

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.Basic

/-!
# Altitude and Temperature Causal Space (Example 2.5 and Appendix D)

This module formalizes Example 2.5 and the source/non-source
analysis of Example 2.5 in Appendix D (`\label{Ssource}`, line 672) of Park, Buchholz, Schölkopf,
and Muandet, *A Measure-Theoretic Axiomatisation of Causality* (`arXiv:2305.17139v1`), on top of
`ProbabilityTheory.CausalSpace` (`PaperLib.Statistics.Causal.CausalSpace`),
`Papers.arxiv_2305_17139.TwoCoordGaussian`, and `Papers.arxiv_2305_17139.Sources`, under
standard Lean axioms:

1. **Joint Gaussian distribution and causal space (`altitudeTempCausalSpace`)**: jointly Gaussian
   observational distribution `altitudeTempP` with mean `(1000, 10)` and covariance matrix
   `[[300, -15], [-15, 1]]`, Gaussian conditional temperature kernel with mean `(1200 - e₁) / 20`
   and variance `1 / 4`, marginal altitude kernel `gaussianReal 1000 300`, exact marginals,
   expectations, variances, and negative covariance `-15`.
2. **Interventional marginals (`altitudeTempCausalSpace_interveneObs_zero_dirac`,
   `altitudeTempCausalSpace_interveneObs_one`)**: intervening on altitude at `1000`m yields a
   Gaussian temperature marginal `gaussianReal 10 (1 / 4)`, whereas intervening on temperature via
   any probability measure `Q` leaves the altitude marginal equal to `gaussianReal 1000 300`.
3. **Asymmetric causal effects and source $\sigma$-algebras**: altitude `{0}` has an active
   causal effect on temperature (`altitudeTempCausalSpace_active_zero_one`), temperature `{1}` has
   a trivial causal kernel (`altitudeTempCausalSpace_isTrivialCausalKernel_one`), altitude `{0}`
   is a global source (`altitudeTempCausalSpace_isGlobalSource_zero`) and a local source of
   temperature (`altitudeTempCausalSpace_isSourceOn_zero_one`), and temperature `{1}` is neither a
   local source of altitude (`altitudeTempCausalSpace_not_isSourceOn_one_zero`) nor a global
   source (`altitudeTempCausalSpace_not_isGlobalSource_one`).

## Main declarations

- `Papers.arxiv_2305_17139.altitudeTempCovMatrix`
- `Papers.arxiv_2305_17139.posSemidef_altitudeTempCovMatrix`
- `Papers.arxiv_2305_17139.altitudeTempP`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_obs`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_obs_map_fst`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_obs_map_snd`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_mean`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_cov`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_interveneObs_zero_dirac`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_interveneObs_one`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_active_zero_one`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_isTrivialCausalKernel_one`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_isGlobalSource_zero`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_isSourceOn_zero_one`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_not_isSourceOn_one_zero`
- `Papers.arxiv_2305_17139.altitudeTempCausalSpace_not_isGlobalSource_one`
-/

public section

namespace Papers.arxiv_2305_17139

open MeasureTheory ProbabilityTheory Set Matrix
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Altitude and Temperature (Example 2.5 and Appendix D) -/

section AltitudeTemperature

/-- Covariance matrix `[[300, -15], [-15, 1]]` of altitude and temperature. -/
def altitudeTempCovMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![300, -15], ![-15, 1]]

/-- Positive semidefiniteness of `altitudeTempCovMatrix` (`300 x₀² - 30 x₀ x₁ + x₁² =
(15 x₀ - x₁)² + 75 x₀² ≥ 0`). -/
theorem posSemidef_altitudeTempCovMatrix : altitudeTempCovMatrix.PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [altitudeTempCovMatrix]
  · simp [Fin.sum_univ_two, dotProduct, mulVec, altitudeTempCovMatrix]
    nlinarith [sq_nonneg (15 * x 0 - x 1), sq_nonneg (x 0)]

/-- Jointly Gaussian observational distribution of altitude (`0`) and temperature (`1`) with mean
`(1000, 10)` and covariance matrix `[[300, -15], [-15, 1]]`. -/
noncomputable def altitudeTempP : Measure (Fin 2 → ℝ) :=
  bivariateGaussianPi ![1000, 10] altitudeTempCovMatrix

instance instIsProbabilityMeasureAltitudeTempP : IsProbabilityMeasure altitudeTempP :=
  instIsProbabilityMeasureBivariateGaussianPi _ _

/-- Causal space for altitude (`0`) and temperature (`1`), where fixing altitude `e₁` induces a
Gaussian temperature distribution `gaussianReal ((1200 - e₁) / 20) (1 / 4)`, while fixing
temperature leaves the altitude distribution equal to `gaussianReal 1000 300`. -/
noncomputable def altitudeTempCausalSpace : CausalSpace (fun _ : Fin 2 ↦ ℝ) :=
  twoCoordCausalSpace altitudeTempP
    (gaussianKernel (fun x ↦ (1200 - x) / 20) (by fun_prop) (1 / 4))
    (Kernel.const ℝ (gaussianReal 1000 300))

@[simp]
theorem altitudeTempCausalSpace_obs : altitudeTempCausalSpace.obs = altitudeTempP :=
  twoCoordCausalSpace_obs _ _ _

/-- Observational altitude marginal is `gaussianReal 1000 300`. -/
theorem altitudeTempCausalSpace_obs_map_fst :
    altitudeTempCausalSpace.obs.map (fun ω ↦ ω 0) = gaussianReal 1000 300 := by
  rw [altitudeTempCausalSpace_obs, altitudeTempP,
    bivariateGaussianPi_map_eval posSemidef_altitudeTempCovMatrix 0]
  norm_num [altitudeTempCovMatrix]

/-- Observational temperature marginal is `gaussianReal 10 1`. -/
theorem altitudeTempCausalSpace_obs_map_snd :
    altitudeTempCausalSpace.obs.map (fun ω ↦ ω 1) = gaussianReal 10 1 := by
  rw [altitudeTempCausalSpace_obs, altitudeTempP,
    bivariateGaussianPi_map_eval posSemidef_altitudeTempCovMatrix 1]
  norm_num [altitudeTempCovMatrix]

/-- Observational mean vector `(1000, 10)` of `altitudeTempCausalSpace.obs`. -/
theorem altitudeTempCausalSpace_mean :
    (∫ ω, ω 0 ∂altitudeTempCausalSpace.obs) = 1000 ∧
      (∫ ω, ω 1 ∂altitudeTempCausalSpace.obs) = 10 :=
  ⟨by simpa [altitudeTempP] using
      integral_eval_bivariateGaussianPi posSemidef_altitudeTempCovMatrix (μ := ![1000, 10]) 0,
   by simpa [altitudeTempP] using
      integral_eval_bivariateGaussianPi posSemidef_altitudeTempCovMatrix (μ := ![1000, 10]) 1⟩

/-- Observational variances (`300` and `1`) and negative covariance (`-15`) of altitude and
temperature. -/
theorem altitudeTempCausalSpace_cov :
    Var[fun ω ↦ ω 0; altitudeTempCausalSpace.obs] = 300 ∧
      Var[fun ω ↦ ω 1; altitudeTempCausalSpace.obs] = 1 ∧
      cov[fun ω ↦ ω 0, fun ω ↦ ω 1; altitudeTempCausalSpace.obs] = -15 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [altitudeTempP, altitudeTempCovMatrix] using
      variance_eval_bivariateGaussianPi posSemidef_altitudeTempCovMatrix (μ := ![1000, 10]) 0
  · simpa [altitudeTempP, altitudeTempCovMatrix] using
      variance_eval_bivariateGaussianPi posSemidef_altitudeTempCovMatrix (μ := ![1000, 10]) 1
  · simpa [altitudeTempP, altitudeTempCovMatrix] using
      covariance_eval_bivariateGaussianPi posSemidef_altitudeTempCovMatrix (μ := ![1000, 10]) 0 1

/-- Intervening on altitude at `1000`m via `δ_{1000}` yields a Gaussian temperature marginal with
mean `10` and variance `1 / 4`. -/
theorem altitudeTempCausalSpace_interveneObs_zero_dirac (y₀ : ℝ) :
    (altitudeTempCausalSpace.interveneObs {0}
      (@Measure.dirac _ (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}) ![1000, y₀])).map
        (fun ω ↦ ω 1) =
      gaussianReal 10 (1 / 4) := by
  have hdo : altitudeTempCausalSpace.interveneObs {0}
      (@Measure.dirac _ (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}) ![1000, y₀]) =
      altitudeTempCausalSpace.kernel {0} ![1000, y₀] := by
    ext B hB
    rw [altitudeTempCausalSpace.interveneObs_apply {0} _ hB,
      @lintegral_dirac' _ (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}) ![1000, y₀] _
        ((altitudeTempCausalSpace.kernel {0}).measurable_coe hB)]
  rw [hdo, altitudeTempCausalSpace, twoCoordCausalSpace_kernel_zero_map_snd, gaussianKernel_apply]
  norm_num

/-- Intervening on temperature via any probability measure `Q` on `cylinderEvents _ {1}` leaves the
altitude marginal equal to `gaussianReal 1000 300`. -/
theorem altitudeTempCausalSpace_interveneObs_one
    (Q : @Measure (Fin 2 → ℝ) (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}))
    [hQ : @IsProbabilityMeasure _ (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}) Q] :
    (altitudeTempCausalSpace.interveneObs {1} Q).map (fun ω ↦ ω 0) = gaussianReal 1000 300 := by
  ext B hB
  rw [Measure.map_apply (measurable_pi_apply 0) hB,
    altitudeTempCausalSpace.interveneObs_apply {1} Q (measurable_pi_apply 0 hB)]
  have hconst : ∀ ω : Fin 2 → ℝ,
      altitudeTempCausalSpace.kernel {1} ω ((fun v : Fin 2 → ℝ ↦ v 0) ⁻¹' B) =
        gaussianReal 1000 300 B := by
    intro ω
    rw [← Measure.map_apply (measurable_pi_apply 0) hB, altitudeTempCausalSpace,
      twoCoordCausalSpace_kernel_one_map_fst, Kernel.const_apply]
  simp_rw [hconst]
  let _ : MeasurableSpace (Fin 2 → ℝ) := cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}
  rw [lintegral_const, measure_univ, mul_one]

/-- Altitude `{0}` has an active causal effect on temperature `cylinderEvents _ {1}`. -/
theorem altitudeTempCausalSpace_active_zero_one :
    altitudeTempCausalSpace.HasActiveCausalEffectSigma {0}
      (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}) := by
  refine hasActiveCausalEffect_coord_of_map_ne altitudeTempCausalSpace {0} 1
    (ω₁ := ![1000, 0]) (ω₂ := ![1200, 0]) ?_
  change ((altitudeTempCausalSpace.kernel {0} ![1000, 0]).map fun v ↦ v 1) ≠
    ((altitudeTempCausalSpace.kernel {0} ![1200, 0]).map fun v ↦ v 1)
  rw [altitudeTempCausalSpace, twoCoordCausalSpace_kernel_zero_map_snd,
    twoCoordCausalSpace_kernel_zero_map_snd, gaussianKernel_apply, gaussianKernel_apply, ne_eq,
    gaussianReal_ext_iff]
  norm_num

/-- Temperature `{1}` has a trivial causal kernel (no causal effect on altitude `{0}`). -/
theorem altitudeTempCausalSpace_isTrivialCausalKernel_one :
    IsTrivialCausalKernel altitudeTempCausalSpace {1} := by
  rw [altitudeTempCausalSpace]
  refine twoCoordCausalSpace_isTrivialCausalKernel_one _ _ _ fun y ↦ ?_
  rw [Kernel.const_apply, ← altitudeTempCausalSpace_obs]
  exact altitudeTempCausalSpace_obs_map_fst.symm

/-- Pushing `(gaussianReal 1000 300).prod (gaussianReal 0 (1 / 4))` along the structural affine map
`(x, ε) ↦ ![x, (1200 - x) / 20 + ε]` recovers `altitudeTempP`. -/
private theorem map_prod_gaussianReal_eq_altitudeTempP :
    ((gaussianReal 1000 300).prod (gaussianReal 0 (1 / 4))).map
        (fun p : ℝ × ℝ ↦ (![p.1, (1200 - p.1) / 20 + p.2] : Fin 2 → ℝ)) =
      altitudeTempP := by
  let ν : Measure (ℝ × ℝ) := (gaussianReal 1000 300).prod (gaussianReal 0 (1 / 4))
  let L₀ : (ℝ × ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.comp
      ((ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm.toContinuousLinearMap.comp
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          ((-((1 : ℝ) / 20)) • ContinuousLinearMap.fst ℝ ℝ ℝ + ContinuousLinearMap.snd ℝ ℝ ℝ)))
  let c₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 60]
  have hmeas_ofLp : Measurable (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) :=
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable
  have hL₀_apply : ∀ p : ℝ × ℝ, WithLp.ofLp (c₀ + L₀ p) = ![p.1, (1200 - p.1) / 20 + p.2] := by
    intro ⟨x, ε⟩
    ext i
    fin_cases i
    · simp [c₀, L₀]
    · simp [c₀, L₀]; ring
  have hcomp : (fun p : ℝ × ℝ ↦ (![p.1, (1200 - p.1) / 20 + p.2] : Fin 2 → ℝ)) =
      WithLp.ofLp ∘ (fun v : EuclideanSpace ℝ (Fin 2) ↦ c₀ + v) ∘ L₀ := by
    ext p i; simp [Function.comp_apply, ← hL₀_apply]
  rw [hcomp, ← Measure.map_map hmeas_ofLp (by fun_prop),
    ← Measure.map_map (measurable_const_add c₀) L₀.measurable,
    altitudeTempP, bivariateGaussianPi_def]
  congr 1
  let μ₁ : Measure (EuclideanSpace ℝ (Fin 2)) := (ν.map L₀).map (fun v ↦ c₀ + v)
  have : IsGaussian ν := inferInstance
  have : IsGaussian (ν.map L₀) := inferInstance
  have : IsGaussian μ₁ := inferInstance
  have hfst : MeasurePreserving Prod.fst ν (gaussianReal 1000 300) :=
    ⟨measurable_fst, by simp [ν]⟩
  have hsnd : MeasurePreserving Prod.snd ν (gaussianReal 0 (1 / 4)) :=
    ⟨measurable_snd, by simp [ν]⟩
  have hind : IndepFun Prod.fst Prod.snd ν := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s₁ s₂ hs₁ hs₂
    have hrect : (Prod.fst ⁻¹' s₁) ∩ (Prod.snd ⁻¹' s₂) = s₁ ×ˢ s₂ := rfl
    rw [hrect, Measure.prod_prod, ← Measure.map_apply measurable_fst hs₁,
      ← Measure.map_apply measurable_snd hs₂, hfst.map_eq, hsnd.map_eq]
  have hm2_fst : MemLp Prod.fst 2 ν := (memLp_id_gaussianReal 2).comp_measurePreserving hfst
  have hm2_snd : MemLp Prod.snd 2 ν := (memLp_id_gaussianReal 2).comp_measurePreserving hsnd
  have hint_fst : Integrable Prod.fst ν := hm2_fst.integrable one_le_two
  have hint_snd : Integrable Prod.snd ν := hm2_snd.integrable one_le_two
  have hmean_fst : ∫ p, p.1 ∂ν = 1000 := by
    rw [← integral_id_gaussianReal (μ := 1000) (v := 300), ← hfst.map_eq]
    exact
      (integral_map (f := id) measurable_fst.aemeasurable measurable_id'.aestronglyMeasurable).symm
  have hmean_snd : ∫ p, p.2 ∂ν = 0 := by
    rw [← integral_id_gaussianReal (μ := 0) (v := 1 / 4), ← hsnd.map_eq]
    exact
      (integral_map (f := id) measurable_snd.aemeasurable measurable_id'.aestronglyMeasurable).symm
  have hvar_fst : Var[Prod.fst; ν] = 300 := by
    rw [← variance_id_map measurable_fst.aemeasurable, hfst.map_eq, variance_id_gaussianReal]
    norm_num
  have hvar_snd : Var[Prod.snd; ν] = 1 / 4 := by
    rw [← variance_id_map measurable_snd.aemeasurable, hsnd.map_eq, variance_id_gaussianReal]
    norm_num
  have hcov_zero : cov[Prod.fst, Prod.snd; ν] = 0 := hind.covariance_eq_zero hm2_fst hm2_snd
  change μ₁ = multivariateGaussian (WithLp.toLp 2 ![1000, 10]) altitudeTempCovMatrix
  apply IsGaussian.ext
  · rw [integral_id_multivariateGaussian']
    ext i
    have hmap_int : (∫ v, id v ∂μ₁) i = ∫ p, (c₀ + L₀ p) i ∂ν := by
      let heval : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj i
      calc (∫ v, id v ∂μ₁) i = heval (∫ v, v ∂μ₁) := rfl
        _ = ∫ v, heval v ∂μ₁ :=
            (heval.integral_comp_comm IsGaussian.integrable_id).symm
        _ = ∫ u, heval (c₀ + u) ∂(ν.map L₀) :=
            integral_map (measurable_const_add c₀).aemeasurable
              heval.measurable.aestronglyMeasurable
        _ = ∫ p, heval (c₀ + L₀ p) ∂ν :=
            integral_map L₀.measurable.aemeasurable
              (heval.measurable.comp (measurable_const_add c₀)).aestronglyMeasurable
        _ = ∫ p, (c₀ + L₀ p) i ∂ν := rfl
    rw [hmap_int]
    let g : ℝ × ℝ → ℝ := (-(1 / 20 : ℝ)) • Prod.fst + Prod.snd
    have hm_smul : Integrable ((-(1 / 20 : ℝ)) • Prod.fst) ν :=
      (hm2_fst.const_smul _).integrable one_le_two
    have hg_int : Integrable g ν := hm_smul.add hint_snd
    fin_cases i <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
    · have heq : (fun p : ℝ × ℝ ↦ (c₀ + L₀ p).ofLp 0) = Prod.fst := by
        ext ⟨x, ε⟩
        have h0 := congr_fun (hL₀_apply (x, ε)) 0
        simpa using h0
      rw [heq, hmean_fst]
      simp
    · have heq : (fun p : ℝ × ℝ ↦ (c₀ + L₀ p).ofLp 1) = fun p ↦ g p + 60 := by
        ext ⟨x, ε⟩
        have h1 := congr_fun (hL₀_apply (x, ε)) 1
        simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
        simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        linarith
      rw [heq, integral_add hg_int (integrable_const 60),
        integral_const, probReal_univ, smul_eq_mul, one_mul]
      change ∫ p, ((-(1 / 20 : ℝ)) • Prod.fst) p + Prod.snd p ∂ν + 60 = ![1000, 10] 1
      rw [integral_add hm_smul hint_snd]
      dsimp only [Pi.smul_apply]
      rw [integral_smul, hmean_fst, hmean_snd]
      norm_num
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis fun i j ↦ ?_
    rw [ContinuousLinearMap.toBilinForm_apply, ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian posSemidef_altitudeTempCovMatrix]
    have hinner : ∀ k : Fin 2, (fun v : EuclideanSpace ℝ (Fin 2) ↦
        @inner ℝ _ _ ((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis k) v) = fun v ↦ v k := by
      intro k; ext v; simp [PiLp.inner_apply]
    rw [hinner i, hinner j]
    have hcov_pull : cov[fun v : EuclideanSpace ℝ (Fin 2) ↦ v i, fun v ↦ v j; μ₁] =
        cov[fun p : ℝ × ℝ ↦ (c₀ + L₀ p) i, fun p ↦ (c₀ + L₀ p) j; ν] := by
      dsimp [μ₁]
      rw [covariance_map (by fun_prop) (by fun_prop) (measurable_const_add c₀).aemeasurable,
        covariance_map (by fun_prop) (by fun_prop) L₀.measurable.aemeasurable]
      rfl
    rw [hcov_pull]
    let g : ℝ × ℝ → ℝ := (-(1 / 20 : ℝ)) • Prod.fst + Prod.snd
    have hg_m2 : MemLp g 2 ν := (hm2_fst.const_smul _).add hm2_snd
    have hg_int : Integrable g ν := hg_m2.integrable one_le_two
    have hf0 : (fun p : ℝ × ℝ ↦ (c₀ + L₀ p).ofLp 0) = Prod.fst := by
      ext ⟨x, ε⟩; have := congr_fun (hL₀_apply (x, ε)) 0; simpa using this
    have hf1 : (fun p : ℝ × ℝ ↦ (c₀ + L₀ p).ofLp 1) = fun p ↦ g p + 60 := by
      ext ⟨x, ε⟩
      have h1 := congr_fun (hL₀_apply (x, ε)) 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h1
      simp only [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [Fin.zero_eta, Fin.mk_one]
    · rw [hf0, covariance_self measurable_fst.aemeasurable, hvar_fst]
      simp [altitudeTempCovMatrix]
    · rw [hf0, hf1, covariance_add_const_right hg_int 60]
      dsimp only [g]
      rw [covariance_add_right hm2_fst (hm2_fst.const_smul _) hm2_snd,
        covariance_smul_right, covariance_self measurable_fst.aemeasurable, hvar_fst, hcov_zero]
      simp [altitudeTempCovMatrix]; ring
    · rw [hf1, hf0, covariance_add_const_left hg_int 60]
      dsimp only [g]
      rw [covariance_add_left (hm2_fst.const_smul _) hm2_snd hm2_fst,
        covariance_smul_left, covariance_self measurable_fst.aemeasurable,
        covariance_comm Prod.snd Prod.fst, hvar_fst, hcov_zero]
      simp [altitudeTempCovMatrix]; ring
    · rw [hf1, covariance_self (hg_m2.aemeasurable.add_const 60),
        variance_add_const hg_m2.aestronglyMeasurable]
      dsimp only [g]
      rw [variance_add (hm2_fst.const_smul _) hm2_snd,
        covariance_smul_left, hcov_zero]
      have hvsmul : Var[(-(1 / 20 : ℝ)) • Prod.fst; ν] = (-(1 / 20 : ℝ)) ^ 2 * Var[Prod.fst; ν] :=
        variance_const_mul (-(1 / 20 : ℝ)) Prod.fst ν
      rw [hvsmul, hvar_fst, hvar_snd]
      simp [altitudeTempCovMatrix]; ring

/-- In `altitudeTempCausalSpace`, altitude `{0}` is a **global source**, since its causal kernel
coincides with the conditional Gaussian distribution of temperature given altitude. -/
theorem altitudeTempCausalSpace_isGlobalSource_zero :
    altitudeTempCausalSpace.IsGlobalSource {0} := by
  have hdo : altitudeTempCausalSpace.interveneObs {0}
      (altitudeTempCausalSpace.obs.trim cylinderEvents_le_pi) =
      altitudeTempCausalSpace.obs := by
    let φ : ℝ × ℝ → Fin 2 → ℝ := fun p ↦ ![p.1, (1200 - p.1) / 20 + p.2]
    have hmeas_φ : Measurable φ := by
      refine measurable_pi_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact measurable_fst
      · exact (((measurable_const.sub measurable_fst).div_const 20).add measurable_snd)
    ext D hD
    conv_lhs => rw [altitudeTempCausalSpace.interveneObs_apply {0} _ hD]
    conv_rhs =>
      rw [altitudeTempCausalSpace_obs, ← map_prod_gaussianReal_eq_altitudeTempP,
        Measure.map_apply hmeas_φ hD, Measure.prod_apply (hmeas_φ hD)]
    have hinner : ∀ x : ℝ, (gaussianReal 0 (1 / 4)) (Prod.mk x ⁻¹' (φ ⁻¹' D)) =
        (altitudeTempCausalSpace.kernel {0} ![x, 0]) D := by
      intro x
      rw [altitudeTempCausalSpace, twoCoordCausalSpace_kernel_singleton_zero, gaussianKernel_apply]
      simp only [Matrix.cons_val_zero]
      have hmeas_inj : Measurable (fun y : ℝ ↦ (![x, y] : Fin 2 → ℝ)) :=
        measurable_vecTwo.comp (measurable_const.prodMk measurable_id)
      have hmeas_shift : Measurable (fun ε : ℝ ↦ (1200 - x) / 20 + ε) :=
        measurable_const_add ((1200 - x) / 20)
      have hadd : gaussianReal ((1200 - x) / 20) (1 / 4) =
          (gaussianReal 0 (1 / 4)).map (fun ε ↦ (1200 - x) / 20 + ε) := by
        simpa using (gaussianReal_map_const_add (μ := 0) (v := 1 / 4) ((1200 - x) / 20)).symm
      rw [hadd, Measure.map_map hmeas_inj hmeas_shift,
        Measure.map_apply (hmeas_inj.comp hmeas_shift) hD]
      rfl
    simp_rw [hinner]
    have hmeas_eval0 : Measurable[cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}, inferInstance]
        (fun ω : Fin 2 → ℝ ↦ ω 0) := measurable_cylinderEvent_apply (mem_singleton 0)
    have hK_comp : ∀ ω : Fin 2 → ℝ,
        altitudeTempCausalSpace.kernel {0} ω D =
          altitudeTempCausalSpace.kernel {0} ![ω 0, 0] D := by
      intro ω
      refine congr_arg (fun μ : Measure (Fin 2 → ℝ) ↦ μ D)
        (altitudeTempCausalSpace.kernel_congr (S := {0}) fun i hi ↦ ?_)
      rcases mem_singleton_iff.mp hi with rfl
      rfl
    have hLHS :
        @lintegral _ (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0})
          (altitudeTempCausalSpace.obs.trim cylinderEvents_le_pi)
          (fun ω ↦ altitudeTempCausalSpace.kernel {0} ω D) =
        @lintegral _ (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0})
          (altitudeTempCausalSpace.obs.trim cylinderEvents_le_pi)
          (fun ω ↦ altitudeTempCausalSpace.kernel {0} ![ω 0, 0] D) :=
      @lintegral_congr _ (cylinderEvents {0}) _ _ _ hK_comp
    rw [hLHS]
    have hg_meas : Measurable (fun x : ℝ ↦ altitudeTempCausalSpace.kernel {0} ![x, 0] D) := by
      have hsec : Measurable[inferInstance, cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}]
          (fun x : ℝ ↦ (![x, 0] : Fin 2 → ℝ)) := by
        rw [measurable_cylinderEvents_iff]
        intro i hi
        rcases mem_singleton_iff.mp hi with rfl
        exact measurable_id
      exact ((altitudeTempCausalSpace.kernel {0}).measurable_coe hD).comp hsec
    rw [← altitudeTempCausalSpace_obs_map_fst, lintegral_map hg_meas (measurable_pi_apply 0)]
    exact lintegral_trim cylinderEvents_le_pi (hg_meas.comp hmeas_eval0)
  rw [CausalSpace.isGlobalSource_iff]
  intro A hA
  rw [isLocalSource_iff_forall_setLIntegral_eq altitudeTempCausalSpace hA]
  intro B hB
  have hBm : MeasurableSet B := cylinderEvents_le_pi B hB
  calc
    ∫⁻ ω in B, altitudeTempCausalSpace.kernel {0} ω A ∂altitudeTempCausalSpace.obs
      = ∫⁻ ω, B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * altitudeTempCausalSpace.kernel {0} ω A
          ∂altitudeTempCausalSpace.obs := by
        rw [← lintegral_indicator hBm]
        refine lintegral_congr fun ω ↦ ?_
        by_cases hω : ω ∈ B
        · rw [indicator_of_mem hω, indicator_of_mem hω, one_mul]
        · rw [indicator_of_notMem hω, indicator_of_notMem hω, zero_mul]
    _ = @lintegral _ (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0})
          (altitudeTempCausalSpace.obs.trim cylinderEvents_le_pi)
          (fun ω ↦ altitudeTempCausalSpace.kernel {0} ω (A ∩ B)) := by
        have hmeas_ind : Measurable[cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}]
            (fun ω : Fin 2 → ℝ ↦
              B.indicator (fun _ ↦ (1 : ℝ≥0∞)) ω * altitudeTempCausalSpace.kernel {0} ω A) :=
          ((measurable_const.indicator hB).mul
            ((altitudeTempCausalSpace.kernel {0}).measurable_coe hA))
        rw [← lintegral_trim cylinderEvents_le_pi hmeas_ind]
        refine @lintegral_congr _ (cylinderEvents {0}) _ _ _ fun ω ↦ ?_
        rw [inter_comm, altitudeTempCausalSpace.kernel_inter_eq_indicator_mul {0} ω hB hA]
        rfl
    _ = altitudeTempCausalSpace.interveneObs {0}
          (altitudeTempCausalSpace.obs.trim cylinderEvents_le_pi) (A ∩ B) :=
        (altitudeTempCausalSpace.interveneObs_apply {0} _ (hA.inter hBm)).symm
    _ = altitudeTempCausalSpace.obs (A ∩ B) := by rw [hdo]

/-- In `altitudeTempCausalSpace`, altitude `{0}` is a local source of temperature
`cylinderEvents _ {1}`. -/
theorem altitudeTempCausalSpace_isSourceOn_zero_one :
    altitudeTempCausalSpace.IsSourceOn {0} (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}) :=
  isSourceOn_mono cylinderEvents_le_pi
    (altitudeTempCausalSpace.isGlobalSource_iff.mp altitudeTempCausalSpace_isGlobalSource_zero)

/-- In `altitudeTempCausalSpace`, temperature `{1}` is **not** a local source of altitude
`cylinderEvents _ {0}`. -/
theorem altitudeTempCausalSpace_not_isSourceOn_one_zero :
    ¬ altitudeTempCausalSpace.IsSourceOn {1} (cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}) := by
  intro hsrc
  have hind : IndepFun (fun ω : Fin 2 → ℝ ↦ ω 0) (fun ω ↦ ω 1) altitudeTempCausalSpace.obs := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul]
    intro s₀ s₁ hs₀ hs₁
    let A : Set (Fin 2 → ℝ) := (fun ω : Fin 2 → ℝ ↦ ω 0) ⁻¹' s₀
    let B : Set (Fin 2 → ℝ) := (fun ω : Fin 2 → ℝ ↦ ω 1) ⁻¹' s₁
    have hA0 : MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {0}] A :=
      measurable_cylinderEvent_apply (mem_singleton 0) hs₀
    have hB1 : MeasurableSet[cylinderEvents (X := fun _ : Fin 2 ↦ ℝ) {1}] B :=
      measurable_cylinderEvent_apply (mem_singleton 1) hs₁
    have hAm : MeasurableSet A := cylinderEvents_le_pi A hA0
    have htriv := altitudeTempCausalSpace_isTrivialCausalKernel_one
    rw [isTrivialCausalKernel_iff, CausalSpace.hasNoCausalEffectSigma_iff] at htriv
    have hcompl : (univ : Set (Fin 2)) \ {1} = {0} := by ext i; fin_cases i <;> simp
    rw [hcompl] at htriv
    have hno : altitudeTempCausalSpace.HasNoCausalEffect {1} A := htriv hA0
    have hsetL := (isLocalSource_iff_forall_setLIntegral_eq altitudeTempCausalSpace hAm).mp
      (CausalSpace.isSourceOn_iff.mp hsrc hA0) hB1
    rw [← hsetL]
    simp_rw [hasNoCausalEffect_apply_eq_obs hno _]
    rw [lintegral_const, Measure.restrict_apply .univ, univ_inter]
  have hm0 : MemLp (fun ω : Fin 2 → ℝ ↦ ω 0) 2 altitudeTempCausalSpace.obs := by
    rw [altitudeTempCausalSpace_obs]
    exact memLp_two_eval_bivariateGaussianPi posSemidef_altitudeTempCovMatrix 0
  have hm1 : MemLp (fun ω : Fin 2 → ℝ ↦ ω 1) 2 altitudeTempCausalSpace.obs := by
    rw [altitudeTempCausalSpace_obs]
    exact memLp_two_eval_bivariateGaussianPi posSemidef_altitudeTempCovMatrix 1
  have hzero := hind.covariance_eq_zero hm0 hm1
  have hcov := altitudeTempCausalSpace_cov.2.2
  linarith

/-- In `altitudeTempCausalSpace`, temperature `{1}` is not a global source. -/
theorem altitudeTempCausalSpace_not_isGlobalSource_one :
    ¬ altitudeTempCausalSpace.IsGlobalSource {1} :=
  fun hg ↦ altitudeTempCausalSpace_not_isSourceOn_one_zero
    (isSourceOn_mono cylinderEvents_le_pi
      (altitudeTempCausalSpace.isGlobalSource_iff.mp hg))

end AltitudeTemperature

end Papers.arxiv_2305_17139
