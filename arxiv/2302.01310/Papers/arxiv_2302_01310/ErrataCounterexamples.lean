module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack M. Buckingham, Sebastian Rojas
   Gonzalez, Juergen Branke, "Knowledge Gradient for Multi-Objective Bayesian Optimization with
   Decoupled Evaluations", arXiv:2302.01310 (v3), https://arxiv.org/abs/2302.01310, DOI:
   https://doi.org/10.1007/978-981-96-3538-2_9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2302_01310.Acquisitions

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.ConditionalExpectation
import Mathlib.Probability.Distributions.Gaussian.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Covariance

/-!
# Counterexample to the Noise-Inclusive Filtration in Appendix A.1

Concrete multi-output continuous-path Gaussian process model satisfying every standing assumption
of Appendix A.1 (`arXiv:2302.01310v3`, `paper.tex` lines 895–912), demonstrating that including
the unobserved observation noise $\varepsilon_{1, m_1}$ in the filtration
$\mathcal{F}_1^{\mathrm{err}}$ (`paper.tex` line 912) falsifies `eq:app-anxn-1` and
`eq:app-anxn-2` (`paper.tex` lines 978–990) by the strict factor $1 / \sqrt{2} < 1$, whereas
omitting $\varepsilon_{1, m_1}$ restores the exact one-step identity.

## Main declarations

* Concrete multi-output GP model: `errDomain`, `errΩ`, `errP`, `errGP`, `errCov`, `errNoiseScale`,
  `errCost`, `errQuery`, `errObs`, `errRho`, `errSigma1`, `corrSigma1`, `errResidUncert0`,
  `errResidUncert1` (together with `_def`/`_apply` evaluation lemmas).
* Model validity certificates: `errP_isProbabilityMeasure`, `continuous_errCov`,
  `measurable_errGP`, `errGP_isMeanCovMultiGaussianProcess`, `errNoiseScale_pos`, `errCost_pos`,
  `errNoise_hasLaw`, `errGP_indepFun_noise`, `errRho_isProbabilityMeasure`,
  `errRho_ae_mem_stdSimplex`, `errRho_ball_inter_stdSimplex_pos`.
* Main erratum counterexamples and corrected identities:
  `errResidUncert0_sub_integral_errResidUncert1`,
  `eq_app_anxn_1_fails_with_noise_in_filtration`, `eq_app_anxn_1_fails_in_stdSimplex`,
  `eq_app_anxn_2_fails_with_noise_in_filtration`,
  `eq_app_anxn_1_holds_without_noise_in_filtration`,
  `eq_app_anxn_2_holds_without_noise_in_filtration`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

/-! ### 1. Concrete Continuous-Path Multi-Output GP Model -/

/-- Compact nonempty domain `X = [0, 1] ⊂ ℝ`. -/
abbrev errDomain : Type := Set.Icc (0 : ℝ) 1

/-- Product sample space `ℝ² × ℝ²` carrying latent GP weights `ω.1` and observation noise `ω.2`. -/
abbrev errΩ : Type := EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)

/-- Product standard Gaussian probability measure on `errΩ`. -/
def errP : Measure errΩ :=
  (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod (stdGaussian (EuclideanSpace ℝ (Fin 2)))

/-- Continuous-path 2-output GP `f(ω)(x) = (x · ω.1 0, x · ω.1 1)`. -/
def errGP (ω : errΩ) : C(errDomain, EuclideanSpace ℝ (Fin 2)) where
  toFun x := WithLp.toLp 2 fun i : Fin 2 ↦ x.1 * ω.1 i
  continuous_toFun := (PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun _ ↦ continuous_subtype_val.mul continuous_const)

/-- Prior diagonal covariance kernel `K₀(x, x') = diag(x · x', x · x')`. -/
def errCov (x x' : errDomain) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then x.1 * x'.1 else 0

/-- Strictly positive observation noise standard deviations `σ_m = 1`. -/
def errNoiseScale : Fin 2 → ℝ := fun _ ↦ 1

/-- Strictly positive evaluation costs `c_m = 1`. -/
def errCost : Fin 2 → ℝ := fun _ ↦ 1

/-- First query point `x₁ = 1 ∈ [0, 1]`. -/
def errQuery : errDomain := ⟨1, by norm_num⟩

/-- Noisy scalar observation `y₁ = f_0(x₁) + ε_{1, 0} = ω.1 0 + ω.2 0`. -/
def errObs (ω : errΩ) : ℝ := (errGP ω errQuery).ofLp 0 + ω.2 0

/-- Uniform simplex preference measure pushed forward from `[0, 1]` via `t ↦ (t, 1 - t)`. -/
def errRho : Measure (EuclideanSpace ℝ (Fin 2)) :=
  (volume.restrict (Set.Icc (0 : ℝ) 1)).map (fun t : ℝ ↦ WithLp.toLp 2 ![t, 1 - t])

/-- Literal `paper.tex` line 912 σ-algebra at `n = 1`, including the unobserved noise `ω.2 0`. -/
@[instance_reducible]
def errSigma1 : MeasurableSpace errΩ :=
  MeasurableSpace.comap (fun ω : errΩ ↦ (errObs ω, ω.2 0)) inferInstance

/-- Corrected stage-1 observation σ-algebra `σ(y₁)`, omitting the unobserved noise `ω.2 0`. -/
@[instance_reducible]
def corrSigma1 : MeasurableSpace errΩ :=
  MeasurableSpace.comap errObs inferInstance

/-- Stage-0 residual uncertainty `H_0(λ)` for the counterexample model. -/
def errResidUncert0 (lam : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (∫ ω, maxScalarized (errGP ω) lam ∂errP) -
    maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam

/-- Stage-1 residual uncertainty `H_1^{err}(λ)` under the noise-inclusive filtration `errSigma1`. -/
def errResidUncert1 (lam : EuclideanSpace ℝ (Fin 2)) (ω : errΩ) : ℝ :=
  errP[fun ω' ↦ maxScalarized (errGP ω') lam | errSigma1] ω -
    ⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0

theorem errP_def :
    errP = (stdGaussian (EuclideanSpace ℝ (Fin 2))).prod
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) := by rfl

@[simp]
theorem errGP_apply (ω : errΩ) (x : errDomain) (i : Fin 2) :
    (errGP ω x).ofLp i = x.1 * ω.1 i := by rfl

@[simp]
theorem errCov_apply (x x' : errDomain) (i j : Fin 2) :
    errCov x x' i j = if i = j then x.1 * x'.1 else 0 := by rfl

@[simp]
theorem errNoiseScale_apply (m : Fin 2) : errNoiseScale m = 1 := by rfl

@[simp]
theorem errCost_apply (m : Fin 2) : errCost m = 1 := by rfl

@[simp]
theorem errQuery_val : errQuery.1 = 1 := by rfl

@[simp]
theorem errObs_eq (ω : errΩ) : errObs ω = ω.1 0 + ω.2 0 := by
  simp [errObs]

theorem errRho_def :
    errRho = (volume.restrict (Set.Icc (0 : ℝ) 1)).map
      (fun t : ℝ ↦ WithLp.toLp 2 ![t, 1 - t]) := by rfl

theorem errSigma1_def :
    errSigma1 = MeasurableSpace.comap (fun ω : errΩ ↦ (errObs ω, ω.2 0)) inferInstance := by rfl

theorem corrSigma1_def :
    corrSigma1 = MeasurableSpace.comap errObs inferInstance := by rfl

theorem errResidUncert0_def (lam : EuclideanSpace ℝ (Fin 2)) :
    errResidUncert0 lam =
      (∫ ω, maxScalarized (errGP ω) lam ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam := by rfl

theorem errResidUncert1_def (lam : EuclideanSpace ℝ (Fin 2)) (ω : errΩ) :
    errResidUncert1 lam ω =
      errP[fun ω' ↦ maxScalarized (errGP ω') lam | errSigma1] ω -
        ⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0 := by rfl

theorem errNoiseScale_pos (m : Fin 2) : 0 < errNoiseScale m := by simp

theorem errCost_pos (m : Fin 2) : 0 < errCost m := by simp

/-! ### 2. Standing-Assumption Verification on the Concrete Model -/

theorem errP_isProbabilityMeasure : IsProbabilityMeasure errP := by
  dsimp [errP]; infer_instance

private local instance instIsProbabilityMeasureErrP : IsProbabilityMeasure errP :=
  errP_isProbabilityMeasure

private local instance instIsGaussianErrP : IsGaussian errP := by
  dsimp [errP]; infer_instance

private lemma posSemidef_one_fin2 : (1 : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg Matrix.isHermitian_one fun z ↦ by
    simp only [dotProduct, Matrix.mulVec, Matrix.one_apply, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.star_apply, RCLike.star_def, conj_trivial]
    exact Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma errP_map_fst : errP.map Prod.fst = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  simp [errP, Measure.map_fst_prod]

private lemma errP_map_snd : errP.map Prod.snd = stdGaussian (EuclideanSpace ℝ (Fin 2)) := by
  simp [errP, Measure.map_snd_prod]

private lemma indepFun_fst_snd_errP :
    IndepFun (Prod.fst : errΩ → EuclideanSpace ℝ (Fin 2)) Prod.snd errP := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable measurable_snd.aemeasurable]
  simp [errP, Measure.map_fst_prod, Measure.map_snd_prod]

private lemma mp_std2_coord (i : Fin 2) :
    MeasurePreserving (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) (gaussianReal 0 1) := by
  have h := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    posSemidef_one_fin2 (i := i)
  simpa only [multivariateGaussian_zero_one, PiLp.zero_apply, Matrix.one_apply_eq,
    Real.toNNReal_one] using h

private lemma hasLaw_fst_coord (i : Fin 2) :
    HasLaw (fun ω : errΩ ↦ ω.1 i) (gaussianReal 0 1) errP where
  aemeasurable := by fun_prop
  map_eq := by
    rw [show (fun ω : errΩ ↦ ω.1 i) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) ∘ Prod.fst from rfl,
      ← Measure.map_map (by fun_prop) measurable_fst, errP_map_fst, (mp_std2_coord i).map_eq]

private lemma hasLaw_snd_coord (i : Fin 2) :
    HasLaw (fun ω : errΩ ↦ ω.2 i) (gaussianReal 0 1) errP where
  aemeasurable := by fun_prop
  map_eq := by
    rw [show (fun ω : errΩ ↦ ω.2 i) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) ∘ Prod.snd from rfl,
      ← Measure.map_map (by fun_prop) measurable_snd, errP_map_snd, (mp_std2_coord i).map_eq]

private lemma hasGaussianLaw_fst_coord (i : Fin 2) :
    HasGaussianLaw (fun ω : errΩ ↦ ω.1 i) errP :=
  ⟨(hasLaw_fst_coord i).aemeasurable, by rw [(hasLaw_fst_coord i).map_eq]; infer_instance⟩

private lemma hasGaussianLaw_snd_coord (i : Fin 2) :
    HasGaussianLaw (fun ω : errΩ ↦ ω.2 i) errP :=
  ⟨(hasLaw_snd_coord i).aemeasurable, by rw [(hasLaw_snd_coord i).map_eq]; infer_instance⟩

private lemma integral_fst_coord (i : Fin 2) : ∫ ω : errΩ, ω.1 i ∂errP = 0 := by
  rw [(hasLaw_fst_coord i).integral_eq, integral_id_gaussianReal]

private lemma integral_snd_coord (i : Fin 2) : ∫ ω : errΩ, ω.2 i ∂errP = 0 := by
  rw [(hasLaw_snd_coord i).integral_eq, integral_id_gaussianReal]

private lemma cov_std2 (i j : Fin 2) :
    cov[fun v : EuclideanSpace ℝ (Fin 2) ↦ v i, fun v ↦ v j;
      stdGaussian (EuclideanSpace ℝ (Fin 2))] = if i = j then 1 else 0 := by
  rw [← multivariateGaussian_zero_one, covariance_eval_multivariateGaussian posSemidef_one_fin2 i j,
    Matrix.one_apply]

private lemma cov_fst_fst (i j : Fin 2) :
    cov[fun ω : errΩ ↦ ω.1 i, fun ω : errΩ ↦ ω.1 j; errP] = if i = j then 1 else 0 := by
  rw [show (fun ω : errΩ ↦ ω.1 i) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) ∘ Prod.fst from rfl,
    show (fun ω : errΩ ↦ ω.1 j) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) ∘ Prod.fst from rfl,
    ← covariance_map (by fun_prop) (by fun_prop) measurable_fst.aemeasurable, errP_map_fst,
    cov_std2]

private lemma cov_snd_snd (i j : Fin 2) :
    cov[fun ω : errΩ ↦ ω.2 i, fun ω : errΩ ↦ ω.2 j; errP] = if i = j then 1 else 0 := by
  rw [show (fun ω : errΩ ↦ ω.2 i) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) ∘ Prod.snd from rfl,
    show (fun ω : errΩ ↦ ω.2 j) = (fun v : EuclideanSpace ℝ (Fin 2) ↦ v j) ∘ Prod.snd from rfl,
    ← covariance_map (by fun_prop) (by fun_prop) measurable_snd.aemeasurable, errP_map_snd,
    cov_std2]

private lemma indepFun_fst_snd_coord (i j : Fin 2) :
    IndepFun (fun ω : errΩ ↦ ω.1 i) (fun ω : errΩ ↦ ω.2 j) errP :=
  indepFun_fst_snd_errP.comp
    (show Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ v i by fun_prop)
    (show Measurable fun v : EuclideanSpace ℝ (Fin 2) ↦ v j by fun_prop)

private lemma cov_fst_snd (i j : Fin 2) :
    cov[fun ω : errΩ ↦ ω.1 i, fun ω : errΩ ↦ ω.2 j; errP] = 0 :=
  (indepFun_fst_snd_coord i j).covariance_eq_zero (hasGaussianLaw_fst_coord i).memLp_two
    (hasGaussianLaw_snd_coord j).memLp_two

private def errGPLin : EuclideanSpace ℝ (Fin 2) →L[ℝ] C(errDomain, EuclideanSpace ℝ (Fin 2)) where
  toFun v :=
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ x.1 * v i
      continuous_toFun := (PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun _ ↦ continuous_subtype_val.mul continuous_const) }
  map_add' _ _ := by ext x i; exact mul_add _ _ _
  map_smul' c v := by ext x i; change x.1 * (c * v i) = c * (x.1 * v i); ring
  cont := ContinuousMap.continuous_of_continuous_uncurry _ ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ (continuous_subtype_val.comp continuous_snd).mul
      (((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp continuous_fst)))

theorem continuous_errCov : Continuous fun p : errDomain × errDomain ↦ errCov p.1 p.2 :=
  continuous_matrix fun i j ↦ by
    dsimp [errCov]; split_ifs
    · exact (continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd)
    · exact continuous_const

theorem measurable_errGP : Measurable errGP :=
  (errGPLin.continuous.comp continuous_fst).measurable

/-- The counterexample process `errGP` is a genuine continuous-path 2-output Gaussian process with
mean `0` and diagonal covariance `errCov`. -/
theorem errGP_isMeanCovMultiGaussianProcess :
    IsMeanCovMultiGaussianProcess (fun x ω ↦ errGP ω x) 0 errCov errP := by
  rw [isMeanCovMultiGaussianProcess_iff]
  refine ⟨⟨fun I ↦ ?_⟩, ?_, ?_⟩
  · classical
    let L_I : errΩ →L[ℝ] (I → ℝ) := ContinuousLinearMap.pi fun p : I ↦
      p.1.1.1 • ((EuclideanSpace.proj p.1.2).comp (ContinuousLinearMap.fst ℝ _ _))
    rw [show (fun ω : errΩ ↦ I.restrict (flattenMultiProcess (fun x ω ↦ errGP ω x) · ω)) = L_I
      from by ext ω p; rfl]
    exact (IsGaussian.hasGaussianLaw_id (μ := errP)).map L_I
  · rintro ⟨x, i⟩
    change ∫ ω : errΩ, x.1 * ω.1 i ∂errP = 0
    rw [integral_const_mul, integral_fst_coord, mul_zero]
  · rintro ⟨x, i⟩ ⟨x', j⟩
    change cov[fun ω : errΩ ↦ x.1 * ω.1 i, fun ω : errΩ ↦ x'.1 * ω.1 j; errP] = errCov x x' i j
    rw [covariance_const_mul_left x.1, covariance_const_mul_right x'.1, cov_fst_fst i j]
    simp [errCov, mul_ite]

theorem errNoise_hasLaw (m : Fin 2) :
    HasLaw (fun ω : errΩ ↦ ω.2 m) (gaussianReal 0 ((errNoiseScale m) ^ 2).toNNReal) errP := by
  simpa [errNoiseScale] using hasLaw_snd_coord m

theorem errGP_indepFun_noise : IndepFun errGP (fun ω : errΩ ↦ ω.2) errP :=
  indepFun_fst_snd_errP.comp errGPLin.continuous.measurable measurable_id

private def simplexParam (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![t, 1 - t]

private lemma errRho_eq_map : errRho = (volume.restrict (Set.Icc (0 : ℝ) 1)).map simplexParam := rfl

private lemma continuous_simplexParam : Continuous simplexParam :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ by
    fin_cases i
    · exact continuous_id
    · exact continuous_const.sub continuous_id)

private lemma simplexParam_mem_stdSimplex {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    simplexParam t ∈ Optimization.stdSimplex (Fin 2) := by
  refine ⟨fun i ↦ ?_, ?_⟩
  · fin_cases i
    · simpa [simplexParam] using ht.1
    · simpa [simplexParam] using sub_nonneg.2 ht.2
  · simp [simplexParam, Fin.sum_univ_two]

theorem errRho_isProbabilityMeasure : IsProbabilityMeasure errRho := by
  have : IsProbabilityMeasure (volume.restrict (Set.Icc (0 : ℝ) 1)) :=
    ⟨by simp [Real.volume_Icc]⟩
  rw [errRho_eq_map]
  exact (Measure.isProbabilityMeasure_map_iff continuous_simplexParam.aemeasurable).2 inferInstance

theorem errRho_ae_mem_stdSimplex : ∀ᵐ lam ∂errRho, lam ∈ Optimization.stdSimplex (Fin 2) := by
  rw [errRho_eq_map, ae_map_iff continuous_simplexParam.aemeasurable
    (p := fun lam ↦ lam ∈ Optimization.stdSimplex (Fin 2))
    Optimization.isClosed_stdSimplex.measurableSet]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  exact simplexParam_mem_stdSimplex ht

theorem errRho_ball_inter_stdSimplex_pos :
    ∀ lam ∈ Optimization.stdSimplex (Fin 2), ∀ r > 0,
      0 < errRho (Metric.ball lam r ∩ Optimization.stdSimplex (Fin 2)) := by
  intro lam hlam r hr
  have hsum : lam 0 + lam 1 = 1 := by simpa [Fin.sum_univ_two] using hlam.2
  have ht0 : lam 0 ∈ Set.Icc (0 : ℝ) 1 := ⟨hlam.1 0, by linarith [hlam.1 1]⟩
  have hlam_eq : simplexParam (lam 0) = lam := by
    ext i; fin_cases i
    · simp [simplexParam]
    · simp [simplexParam]; linarith
  have hmem0 : lam 0 ∈ simplexParam ⁻¹' Metric.ball lam r := by
    simp [Set.mem_preimage, hlam_eq, Metric.mem_ball_self hr]
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 (Metric.isOpen_ball.preimage continuous_simplexParam)
    (lam 0) hmem0
  set a : ℝ := max 0 (lam 0 - δ / 2)
  set b : ℝ := min 1 (lam 0 + δ / 2)
  have ha0 : 0 ≤ a := le_max_left _ _
  have ha1 : lam 0 - δ / 2 ≤ a := le_max_right _ _
  have hb1 : b ≤ 1 := min_le_left _ _
  have hb2 : b ≤ lam 0 + δ / 2 := min_le_right _ _
  have hab : a < b := by
    refine lt_min (max_lt zero_lt_one ?_) (max_lt ?_ ?_) <;> linarith [ht0.1, ht0.2]
  have hsub_Icc : Set.Ioo a b ⊆ Set.Icc (0 : ℝ) 1 := fun _ ht ↦
    ⟨ha0.trans ht.1.le, ht.2.le.trans hb1⟩
  have hsub_pre : Set.Ioo a b ⊆
      simplexParam ⁻¹' (Metric.ball lam r ∩ Optimization.stdSimplex (Fin 2)) := fun t ht ↦ by
    refine ⟨hball ?_, simplexParam_mem_stdSimplex (hsub_Icc ht)⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hmeas : MeasurableSet (Metric.ball lam r ∩ Optimization.stdSimplex (Fin 2)) :=
    Metric.isOpen_ball.measurableSet.inter Optimization.isClosed_stdSimplex.measurableSet
  rw [errRho_eq_map, Measure.map_apply continuous_simplexParam.measurable hmeas]
  have hvol_pos : (0 : ℝ≥0∞) < volume (Set.Ioo a b) := by
    rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.2 (sub_pos.2 hab)
  refine lt_of_lt_of_le hvol_pos ?_
  calc volume (Set.Ioo a b)
      = volume (Set.Ioo a b ∩ Set.Icc (0 : ℝ) 1) := by rw [Set.inter_eq_left.2 hsub_Icc]
    _ = volume.restrict (Set.Icc (0 : ℝ) 1) (Set.Ioo a b) :=
          (Measure.restrict_apply measurableSet_Ioo).symm
    _ ≤ volume.restrict (Set.Icc (0 : ℝ) 1)
          (simplexParam ⁻¹' (Metric.ball lam r ∩ Optimization.stdSimplex (Fin 2))) :=
          measure_mono hsub_pre

/-! ### 3. Closed-Form Supremum, Integrals, and Gaussian Independence Helpers -/

private lemma iSup_Icc_mul (a : ℝ) : (⨆ x : errDomain, x.1 * a) = max a 0 := by
  have hle : ∀ x : errDomain, x.1 * a ≤ max a 0 := fun x ↦ by
    by_cases ha : 0 ≤ a
    · nlinarith [x.2.1, x.2.2, le_max_left a 0]
    · nlinarith [x.2.1, x.2.2, le_max_right a 0]
  have hbdd : BddAbove (Set.range fun x : errDomain ↦ x.1 * a) :=
    ⟨max a 0, by rintro _ ⟨x, rfl⟩; exact hle x⟩
  refine le_antisymm (ciSup_le hle) (max_le ?_ ?_)
  · simpa using le_ciSup hbdd (⟨1, by norm_num⟩ : errDomain)
  · simpa using le_ciSup hbdd (⟨0, by norm_num⟩ : errDomain)

private lemma maxScalarized_zero (lam : EuclideanSpace ℝ (Fin 2)) :
    maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam = 0 := by
  simp [maxScalarized_def]

private lemma linearScalarize_gpStepMean_err (lam : EuclideanSpace ℝ (Fin 2)) (y : ℝ)
    (x' : errDomain) :
    linearScalarize lam (gpStepMean 0 errCov errQuery 0 1 y x') = x'.1 * (lam 0 * (y / 2)) := by
  rw [linearScalarize_apply, Fin.sum_univ_two]
  simp [gpStepMean_apply, errCov, errQuery]; ring

private lemma maxScalarized_gpStepMean_err (lam : EuclideanSpace ℝ (Fin 2)) (y : ℝ) :
    maxScalarized (gpStepMean 0 errCov errQuery 0 1 y) lam = max (lam 0 * (y / 2)) 0 := by
  simp_rw [maxScalarized_def, linearScalarize_gpStepMean_err]
  exact iSup_Icc_mul _

private lemma integrable_max_zero_gaussian :
    Integrable (fun z : ℝ ↦ max z 0) (gaussianReal 0 1) := by
  refine (IsGaussian.hasGaussianLaw_id (μ := gaussianReal 0 1)).integrable.norm.mono'
    (continuous_id.max continuous_const).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right z 0), Real.norm_eq_abs]
  exact max_le (le_abs_self z) (abs_nonneg z)

private lemma integral_max_zero_gaussian_pos : 0 < ∫ z : ℝ, max z 0 ∂gaussianReal 0 1 := by
  have hle1 : ∫ _ in Set.Icc (1 : ℝ) 2, (1 : ℝ) ∂gaussianReal 0 1 ≤
      ∫ z in Set.Icc (1 : ℝ) 2, max z 0 ∂gaussianReal 0 1 :=
    setIntegral_mono_on (integrableOn_const (by simp))
      integrable_max_zero_gaussian.integrableOn measurableSet_Icc fun z hz ↦
        hz.1.trans (le_max_left z 0)
  have hle2 : ∫ z in Set.Icc (1 : ℝ) 2, max z 0 ∂gaussianReal 0 1 ≤
      ∫ z : ℝ, max z 0 ∂gaussianReal 0 1 :=
    setIntegral_le_integral integrable_max_zero_gaussian (ae_of_all _ fun z ↦ le_max_right z 0)
  have hmeas_pos : 0 < (gaussianReal 0 1 (Set.Icc (1 : ℝ) 2)).toReal := by
    refine ENNReal.toReal_pos (fun h0 ↦ ?_) (measure_ne_top _ _)
    have hv0 : volume (Set.Icc (1 : ℝ) 2) = 0 :=
      gaussianReal_absolutelyContinuous' 0 one_ne_zero h0
    simp [Real.volume_Icc] at hv0
  have hconst : ∫ _ in Set.Icc (1 : ℝ) 2, (1 : ℝ) ∂gaussianReal 0 1 =
      (gaussianReal 0 1 (Set.Icc (1 : ℝ) 2)).toReal := by simp [Measure.real]
  linarith

private lemma integral_max_zero_gaussian_two :
    ∫ y : ℝ, max y 0 ∂gaussianReal 0 2 = Real.sqrt 2 * ∫ z : ℝ, max z 0 ∂gaussianReal 0 1 := by
  have hmap : (gaussianReal 0 1).map (Real.sqrt 2 * ·) = gaussianReal 0 2 := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; apply NNReal.eq; simp [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcont : Continuous fun y : ℝ ↦ max y 0 := continuous_id.max continuous_const
  rw [← hmap, integral_map (by fun_prop) hcont.aestronglyMeasurable]
  simp_rw [show ∀ z : ℝ, max (Real.sqrt 2 * z) 0 = Real.sqrt 2 * max z 0 from fun z ↦ by
    simpa [mul_zero] using (mul_max_of_nonneg z 0 (Real.sqrt_nonneg 2)).symm]
  exact integral_const_mul _ _

private lemma cmokg_err_eq {lam : EuclideanSpace ℝ (Fin 2)} (hlam0 : 0 ≤ lam 0) :
    errCost 0 * cmokgOf 0 errCov errNoiseScale errCost errQuery 0 lam =
      (Real.sqrt 2 / 2) * (lam 0 * ∫ z : ℝ, max z 0 ∂gaussianReal 0 1) := by
  have hv : (errCov errQuery errQuery 0 0 + (errNoiseScale 0) ^ 2).toNNReal = 2 := by
    apply NNReal.eq; norm_num [errCov, errQuery, errNoiseScale]
  rw [cmokgOf_def, mokgOf_def, hv]
  simp only [errCost, inv_one, one_mul, Pi.zero_apply, PiLp.zero_apply, errNoiseScale, one_pow,
    maxScalarized_zero, sub_zero, maxScalarized_gpStepMean_err]
  simp_rw [show ∀ y : ℝ, max (lam 0 * (y / 2)) 0 = (lam 0 / 2) * max y 0 from fun y ↦ by
    rw [show lam 0 * (y / 2) = (lam 0 / 2) * y by ring]
    simpa [mul_zero] using (mul_max_of_nonneg y 0 (div_nonneg hlam0 zero_le_two)).symm]
  rw [integral_const_mul, integral_max_zero_gaussian_two]; ring

private lemma err_rhs_eq {lam : EuclideanSpace ℝ (Fin 2)} (hlam0 : 0 ≤ lam 0) :
    (∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
      maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam =
      lam 0 * ∫ z : ℝ, max z 0 ∂gaussianReal 0 1 := by
  rw [maxScalarized_zero, sub_zero]
  simp_rw [show ∀ ω : errΩ, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) = lam 0 * max (ω.1 0) 0 from
    fun ω ↦ by
      rw [show (fun x' : errDomain ↦ lam 0 * x'.1 * ω.1 0) = fun x' ↦ x'.1 * (lam 0 * ω.1 0) by
        ext x'; ring, iSup_Icc_mul]
      simpa [mul_zero] using (mul_max_of_nonneg (ω.1 0) 0 hlam0).symm]
  have hcont : Continuous fun z : ℝ ↦ max z 0 := continuous_id.max continuous_const
  rw [integral_const_mul, show ∫ a : errΩ, max (a.1 0) 0 ∂errP =
      ∫ z : ℝ, max z 0 ∂gaussianReal 0 1 from
    (hasLaw_fst_coord 0).integral_comp hcont.aestronglyMeasurable]

private lemma measurable_errObs : Measurable errObs := by
  rw [show errObs = fun ω : errΩ ↦ ω.1 0 + ω.2 0 from funext errObs_eq]; fun_prop

private lemma errSigma1_le : errSigma1 ≤ (inferInstance : MeasurableSpace errΩ) :=
  (measurable_errObs.prodMk (by fun_prop)).comap_le

private lemma corrSigma1_le : corrSigma1 ≤ (inferInstance : MeasurableSpace errΩ) :=
  measurable_errObs.comap_le

private lemma indepFun_fst1_errObs_snd0 :
    IndepFun (fun ω : errΩ ↦ ω.1 1) (fun ω : errΩ ↦ (errObs ω, ω.2 0)) errP := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let L : errΩ →L[ℝ] (Unit → ℝ) × (Fin 2 → ℝ) :=
    (ContinuousLinearMap.pi fun _ : Unit ↦
      (EuclideanSpace.proj (1 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2)).prod
    (ContinuousLinearMap.pi fun j : Fin 2 ↦
      if j = 0 then
        (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2) +
          (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2)
      else (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2))
  have hgauss : HasGaussianLaw (fun ω : errΩ ↦ (fun _ : Unit ↦ ω.1 1,
      fun j : Fin 2 ↦ if j = 0 then errObs ω else ω.2 0)) errP := by
    have heq : (fun ω : errΩ ↦ (fun _ : Unit ↦ ω.1 1,
        fun j : Fin 2 ↦ if j = 0 then errObs ω else ω.2 0)) = L := by
      ext ω j
      · rfl
      · fin_cases j <;> simp [L, errObs_eq]
    rw [heq]; exact (IsGaussian.hasGaussianLaw_id (μ := errP)).map L
  have hind := hgauss.indepFun_of_covariance_eval fun _ j ↦ by
    fin_cases j
    · simp only [Fin.zero_eta, ↓reduceIte, errObs_eq]
      rw [show (fun ω : errΩ ↦ ω.1 0 + ω.2 0) = (fun ω ↦ ω.1 0) + (fun ω ↦ ω.2 0) from rfl,
        covariance_add_right (hasGaussianLaw_fst_coord 1).memLp_two
          (hasGaussianLaw_fst_coord 0).memLp_two (hasGaussianLaw_snd_coord 0).memLp_two,
        cov_fst_fst 1 0, cov_fst_snd 1 0]; simp
    · simpa using cov_fst_snd 1 0
  exact hind.comp (measurable_pi_apply ())
    ((measurable_pi_apply (0 : Fin 2)).prodMk (measurable_pi_apply (1 : Fin 2)))

private lemma indepFun_diff_errObs :
    IndepFun (fun ω : errΩ ↦ (ω.1 0 - ω.2 0) / 2) errObs errP := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let L : errΩ →L[ℝ] ℝ × ℝ :=
    ((2 : ℝ)⁻¹ • ((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2) -
      (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2))).prod
    ((EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.fst ℝ E2 E2) +
      (EuclideanSpace.proj (0 : Fin 2)).comp (ContinuousLinearMap.snd ℝ E2 E2))
  have hgauss : HasGaussianLaw (fun ω : errΩ ↦ ((ω.1 0 - ω.2 0) / 2, errObs ω)) errP := by
    have heq : (fun ω : errΩ ↦ ((ω.1 0 - ω.2 0) / 2, errObs ω)) = L := by
      ext ω <;> simp [L, errObs_eq, div_eq_inv_mul]
    rw [heq]; exact (IsGaussian.hasGaussianLaw_id (μ := errP)).map L
  refine hgauss.indepFun_of_covariance_eq_zero ?_
  have h1 := (hasGaussianLaw_fst_coord 0).memLp_two
  have h2 := (hasGaussianLaw_snd_coord 0).memLp_two
  rw [show errObs = (fun ω : errΩ ↦ ω.1 0) + (fun ω ↦ ω.2 0) from funext errObs_eq,
    show (fun ω : errΩ ↦ (ω.1 0 - ω.2 0) / 2) = fun ω ↦ (2 : ℝ)⁻¹ * (ω.1 0 - ω.2 0) from
      funext fun _ ↦ div_eq_inv_mul _ _,
    covariance_const_mul_left, covariance_fun_sub_left h1 h2 (h1.add h2),
    covariance_add_right h1 h1 h2, covariance_add_right h2 h1 h2,
    cov_fst_fst 0 0, cov_fst_snd 0 0, covariance_comm (fun ω : errΩ ↦ ω.2 0), cov_fst_snd 0 0,
    cov_snd_snd 0 0]
  norm_num

theorem errResidUncert0_sub_integral_errResidUncert1 (lam : EuclideanSpace ℝ (Fin 2)) :
    errResidUncert0 lam - ∫ ω, errResidUncert1 lam ω ∂errP =
      (∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam := by
  have hint_sup : Integrable (fun ω : errΩ ↦ ⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) errP := by
    simp_rw [show ∀ ω : errΩ, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) = max (lam 0 * ω.1 0) 0 from
      fun ω ↦ by
        rw [show (fun x' : errDomain ↦ lam 0 * x'.1 * ω.1 0) = fun x' ↦ x'.1 * (lam 0 * ω.1 0) by
          ext x'; ring, iSup_Icc_mul]]
    refine ((hasGaussianLaw_fst_coord 0).integrable.const_mul (lam 0)).norm.mono'
      (by fun_prop) (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _), Real.norm_eq_abs]
    exact max_le (le_abs_self _) (abs_nonneg _)
  dsimp [errResidUncert0, errResidUncert1]
  rw [integral_sub integrable_condExp hint_sup, integral_condExp errSigma1_le]
  ring

/-! ### 4. Main Counterexample Theorems and Corrected Filtration Identity -/

/-- **Counterexample to `eq:app-anxn-1` (`paper.tex` lines 912 and 978–984)**:
when the observation noise `ε_{1, 0} = ω.2 0` is included in `errSigma1`, conditioning on
`errSigma1` recovers `f_0` noiselessly (`lam 0 * x'.1 * ω.1 0`) rather than the Bayesian posterior
mean, making `c_0 * α_{C-MOKG}^0(x₁, 0; λ, c)` strictly smaller than
`H_0(λ) - E[H_1^{err}(λ)]` (by the exact factor `1 / √2 < 1`) for every `λ` with `0 < λ_0`. -/
theorem eq_app_anxn_1_fails_with_noise_in_filtration
    {lam : EuclideanSpace ℝ (Fin 2)} (hlam0 : 0 < lam 0) :
    (∀ x' : errDomain,
      errP[fun ω ↦ linearScalarize lam (errGP ω x') | errSigma1] =ᵐ[errP]
        fun ω ↦ lam 0 * x'.1 * ω.1 0) ∧
    errCost 0 * cmokgOf 0 errCov errNoiseScale errCost errQuery 0 lam <
      (∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam ∧
    errCost 0 * cmokgOf 0 errCov errNoiseScale errCost errQuery 0 lam ≠
      errResidUncert0 lam - ∫ ω, errResidUncert1 lam ω ∂errP := by
  have hcond : ∀ x' : errDomain,
      errP[fun ω ↦ linearScalarize lam (errGP ω x') | errSigma1] =ᵐ[errP]
        fun ω ↦ lam 0 * x'.1 * ω.1 0 := fun x' ↦ by
    have hsplit : (fun ω : errΩ ↦ linearScalarize lam (errGP ω x')) =
        (fun ω ↦ lam 0 * x'.1 * ω.1 0) + (fun ω ↦ lam 1 * x'.1 * ω.1 1) := by
      ext ω; rw [linearScalarize_apply, Fin.sum_univ_two]; simp [mul_assoc]
    have h1_int : Integrable (fun ω : errΩ ↦ lam 0 * x'.1 * ω.1 0) errP :=
      (hasGaussianLaw_fst_coord 0).integrable.const_mul _
    have h2_int : Integrable (fun ω : errΩ ↦ lam 1 * x'.1 * ω.1 1) errP :=
      (hasGaussianLaw_fst_coord 1).integrable.const_mul _
    have h1_sm : StronglyMeasurable[errSigma1] (fun ω : errΩ ↦ lam 0 * x'.1 * ω.1 0) := by
      have heq : (fun ω : errΩ ↦ lam 0 * x'.1 * ω.1 0) =
          (fun p : ℝ × ℝ ↦ lam 0 * x'.1 * (p.1 - p.2)) ∘ (fun ω : errΩ ↦ (errObs ω, ω.2 0)) := by
        ext ω; simp [errObs_eq]
      rw [heq]
      exact ((by fun_prop : Measurable fun p : ℝ × ℝ ↦ lam 0 * x'.1 * (p.1 - p.2)).comp
        (comap_measurable _)).stronglyMeasurable
    have h1_ce : errP[fun ω ↦ lam 0 * x'.1 * ω.1 0 | errSigma1] =
        fun ω ↦ lam 0 * x'.1 * ω.1 0 :=
      condExp_of_stronglyMeasurable errSigma1_le h1_sm h1_int
    have h2_ind : IndepFun (fun ω : errΩ ↦ lam 1 * x'.1 * ω.1 1)
        (fun ω : errΩ ↦ (errObs ω, ω.2 0)) errP :=
      indepFun_fst1_errObs_snd0.comp (measurable_const_mul _) measurable_id
    have h2_ce : errP[fun ω ↦ lam 1 * x'.1 * ω.1 1 | errSigma1] =ᵐ[errP] 0 := by
      filter_upwards [condExp_indep_eq (by fun_prop : Measurable fun ω : errΩ ↦
        lam 1 * x'.1 * ω.1 1).comap_le errSigma1_le
        (comap_measurable _).stronglyMeasurable h2_ind] with ω hω
      rw [hω, integral_const_mul, integral_fst_coord, mul_zero]; rfl
    rw [hsplit]
    filter_upwards [condExp_add h1_int h2_int errSigma1, h2_ce] with ω hadd h0
    rw [hadd, Pi.add_apply, h1_ce, h0, Pi.zero_apply, add_zero]
  have hlt : errCost 0 * cmokgOf 0 errCov errNoiseScale errCost errQuery 0 lam <
      (∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam := by
    rw [cmokg_err_eq hlam0.le, err_rhs_eq hlam0.le]
    have hsqrt : Real.sqrt 2 / 2 < 1 := by
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hpos : 0 < lam 0 * ∫ z : ℝ, max z 0 ∂gaussianReal 0 1 :=
      mul_pos hlam0 integral_max_zero_gaussian_pos
    nlinarith
  exact ⟨hcond, hlt, by rw [errResidUncert0_sub_integral_errResidUncert1]; exact hlt.ne⟩

/-- Explicit simplex-vertex specialization of `eq_app_anxn_1_fails_with_noise_in_filtration` at
`λ = (1, 0) ∈ Optimization.stdSimplex (Fin 2)`. -/
theorem eq_app_anxn_1_fails_in_stdSimplex :
    ∃ lam ∈ Optimization.stdSimplex (Fin 2),
      (∀ x' : errDomain,
        errP[fun ω ↦ linearScalarize lam (errGP ω x') | errSigma1] =ᵐ[errP]
          fun ω ↦ lam 0 * x'.1 * ω.1 0) ∧
      errCost 0 * cmokgOf 0 errCov errNoiseScale errCost errQuery 0 lam <
        (∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
          maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam := by
  refine ⟨WithLp.toLp 2 ![1, 0], ?_, ?_⟩
  · simp [Fin.sum_univ_two]
  · have h := eq_app_anxn_1_fails_with_noise_in_filtration (lam := WithLp.toLp 2 ![1, 0]) (by simp)
    exact ⟨h.1, h.2.1⟩

/-- **Counterexample to `eq:app-anxn-2` (`paper.tex` lines 912 and 986–990)**:
integrating over `λ ~ errRho`, the expectation-over-scalarizations C-MOKG value is strictly smaller
than `H̄_0 - E[H̄_1^{err}]` under `errSigma1`. -/
theorem eq_app_anxn_2_fails_with_noise_in_filtration :
    errCost 0 * cmokgExpOf errRho 0 errCov errNoiseScale errCost errQuery 0 <
      ∫ lam, ((∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam) ∂errRho ∧
    errCost 0 * cmokgExpOf errRho 0 errCov errNoiseScale errCost errQuery 0 ≠
      ∫ lam, (errResidUncert0 lam - ∫ ω, errResidUncert1 lam ω ∂errP) ∂errRho := by
  set I : ℝ := ∫ z : ℝ, max z 0 ∂gaussianReal 0 1
  have hI : 0 < I := integral_max_zero_gaussian_pos
  have hlhs : errCost 0 * cmokgExpOf errRho 0 errCov errNoiseScale errCost errQuery 0 =
      (Real.sqrt 2 / 2) * (I * ∫ lam, lam 0 ∂errRho) := by
    rw [cmokgExpOf_def, ← integral_const_mul]
    have hcongr : (fun lam ↦ errCost 0 * cmokgOf 0 errCov errNoiseScale errCost errQuery 0 lam)
        =ᵐ[errRho] fun lam ↦ (Real.sqrt 2 / 2 * I) * lam 0 := by
      filter_upwards [errRho_ae_mem_stdSimplex] with lam hlam
      rw [cmokg_err_eq (hlam.1 0)]; ring
    rw [integral_congr_ae hcongr, integral_const_mul]; ring
  have hrhs : ∫ lam, ((∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam) ∂errRho =
      I * ∫ lam, lam 0 ∂errRho := by
    have hcongr : (fun lam ↦ (∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam) =ᵐ[errRho]
        fun lam ↦ I * lam 0 := by
      filter_upwards [errRho_ae_mem_stdSimplex] with lam hlam
      rw [err_rhs_eq (hlam.1 0)]; ring
    rw [integral_congr_ae hcongr, integral_const_mul]
  have hlam0_pos : 0 < ∫ lam, lam 0 ∂errRho := by
    rw [errRho_eq_map, integral_map continuous_simplexParam.aemeasurable (by fun_prop)]
    have hfun : (fun t : ℝ ↦ (simplexParam t) 0) = id := by ext t; simp [simplexParam]
    rw [hfun]
    have hint : IntegrableOn id (Set.Icc (0 : ℝ) 1) volume := continuousOn_id.integrableOn_Icc
    have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 :=
      Set.Icc_subset_Icc (by norm_num) le_rfl
    have h1 : ∫ _ in Set.Icc (1 / 2 : ℝ) 1, (1 / 2 : ℝ) ∂volume ≤
        ∫ t in Set.Icc (1 / 2 : ℝ) 1, id t ∂volume :=
      setIntegral_mono_on (integrableOn_const (by simp [Real.volume_Icc]))
        (hint.mono_set hsub) measurableSet_Icc fun _ ht ↦ ht.1
    have h2 : ∫ t in Set.Icc (1 / 2 : ℝ) 1, id t ∂volume ≤
        ∫ t in Set.Icc (0 : ℝ) 1, id t ∂volume :=
      setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Icc fun _ ht ↦ ht.1)
        hsub.eventuallySubset
    have hconst : ∫ _ in Set.Icc (1 / 2 : ℝ) 1, (1 / 2 : ℝ) ∂volume = 1 / 4 := by
      simp [Measure.real, Real.volume_Icc]; norm_num
    linarith
  have hlt : errCost 0 * cmokgExpOf errRho 0 errCov errNoiseScale errCost errQuery 0 <
      ∫ lam, ((∫ ω, (⨆ x' : errDomain, lam 0 * x'.1 * ω.1 0) ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam) ∂errRho := by
    rw [hlhs, hrhs]
    have hsqrt : Real.sqrt 2 / 2 < 1 := by
      have : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      linarith
    have hpos : 0 < I * ∫ lam, lam 0 ∂errRho := mul_pos hI hlam0_pos
    nlinarith
  refine ⟨hlt, ?_⟩
  simp_rw [errResidUncert0_sub_integral_errResidUncert1]
  exact hlt.ne

/-- **Restored identity under the corrected filtration `corrSigma1 = σ(y₁)`**:
omitting the unobserved noise `ω.2 0` from the stage-1 σ-algebra restores both the exact Bayesian
posterior mean `P[λ · f(x') | σ(y₁)] = λ · μ₁(x')` a.s. and the exact one-step C-MOKG identity
`eq:app-anxn-1` for every scalarization weight `λ` (in particular every
`λ ∈ Optimization.stdSimplex (Fin 2)`). -/
theorem eq_app_anxn_1_holds_without_noise_in_filtration (lam : EuclideanSpace ℝ (Fin 2)) :
    errCost 0 * cmokgOf 0 errCov errNoiseScale errCost errQuery 0 lam =
      (∫ ω, maxScalarized (gpStepMean 0 errCov errQuery 0 1 (errObs ω)) lam ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam ∧
    ∀ x' : errDomain,
      errP[fun ω ↦ linearScalarize lam (errGP ω x') | corrSigma1] =ᵐ[errP]
        fun ω ↦ linearScalarize lam (gpStepMean 0 errCov errQuery 0 1 (errObs ω) x') := by
  constructor
  · have hobs_law : errP.map errObs = gaussianReal 0 2 := by
      have hadd := gaussianReal_add_gaussianReal_of_indepFun (indepFun_fst_snd_coord 0 0)
        (hasLaw_fst_coord 0) (hasLaw_snd_coord 0)
      have hsum : ((fun ω : errΩ ↦ ω.1 0) + (fun ω : errΩ ↦ ω.2 0)) = errObs := by
        ext ω; simp [errObs_eq]
      rw [hsum, zero_add, show (1 : ℝ≥0) + 1 = 2 by norm_num] at hadd
      exact hadd
    have hv : (errCov errQuery errQuery 0 0 + (errNoiseScale 0) ^ 2).toNNReal = 2 := by
      apply NNReal.eq; norm_num [errCov, errQuery, errNoiseScale]
    rw [cmokgOf_def, mokgOf_def, hv]
    simp only [errCost, inv_one, one_mul, Pi.zero_apply, PiLp.zero_apply, errNoiseScale, one_pow]
    rw [← hobs_law, integral_map measurable_errObs.aemeasurable (by
      simp_rw [maxScalarized_gpStepMean_err]; fun_prop)]
  · intro x'
    have hsplit : (fun ω : errΩ ↦ linearScalarize lam (errGP ω x')) =
        (fun ω ↦ lam 0 * x'.1 * (errObs ω / 2)) +
          ((fun ω ↦ lam 0 * x'.1 * ((ω.1 0 - ω.2 0) / 2)) +
            (fun ω ↦ lam 1 * x'.1 * ω.1 1)) := by
      ext ω; rw [linearScalarize_apply, Fin.sum_univ_two]; simp [errObs_eq]; ring
    have h1_int : Integrable (fun ω : errΩ ↦ lam 0 * x'.1 * (errObs ω / 2)) errP :=
      ((((hasGaussianLaw_fst_coord 0).integrable.add
        (hasGaussianLaw_snd_coord 0).integrable).div_const 2).const_mul (lam 0 * x'.1)).congr
        (ae_of_all _ fun ω ↦ by simp [errObs_eq])
    have h2_int : Integrable (fun ω : errΩ ↦ lam 0 * x'.1 * ((ω.1 0 - ω.2 0) / 2)) errP :=
      (((hasGaussianLaw_fst_coord 0).integrable.sub
        (hasGaussianLaw_snd_coord 0).integrable).div_const 2).const_mul (lam 0 * x'.1)
    have h3_int : Integrable (fun ω : errΩ ↦ lam 1 * x'.1 * ω.1 1) errP :=
      (hasGaussianLaw_fst_coord 1).integrable.const_mul (lam 1 * x'.1)
    have h1_sm : StronglyMeasurable[corrSigma1] (fun ω : errΩ ↦ lam 0 * x'.1 * (errObs ω / 2)) :=
      ((by fun_prop : Measurable fun y : ℝ ↦ lam 0 * x'.1 * (y / 2)).comp
        (comap_measurable _)).stronglyMeasurable
    have h1_ce : errP[fun ω ↦ lam 0 * x'.1 * (errObs ω / 2) | corrSigma1] =
        fun ω ↦ lam 0 * x'.1 * (errObs ω / 2) :=
      condExp_of_stronglyMeasurable corrSigma1_le h1_sm h1_int
    have h2_ce : errP[fun ω ↦ lam 0 * x'.1 * ((ω.1 0 - ω.2 0) / 2) | corrSigma1] =ᵐ[errP] 0 := by
      have hind := indepFun_diff_errObs.comp (measurable_const_mul (lam 0 * x'.1)) measurable_id
      filter_upwards [condExp_indep_eq (by fun_prop : Measurable fun ω : errΩ ↦
        lam 0 * x'.1 * ((ω.1 0 - ω.2 0) / 2)).comap_le corrSigma1_le
        (comap_measurable _).stronglyMeasurable hind] with ω hω
      rw [hω, integral_const_mul, integral_div,
        integral_sub (hasGaussianLaw_fst_coord 0).integrable
          (hasGaussianLaw_snd_coord 0).integrable,
        integral_fst_coord, integral_snd_coord, sub_self, zero_div, mul_zero]; rfl
    have h3_ce : errP[fun ω ↦ lam 1 * x'.1 * ω.1 1 | corrSigma1] =ᵐ[errP] 0 := by
      have hind := indepFun_fst1_errObs_snd0.comp (measurable_const_mul (lam 1 * x'.1))
        measurable_fst
      filter_upwards [condExp_indep_eq (by fun_prop : Measurable fun ω : errΩ ↦
        lam 1 * x'.1 * ω.1 1).comap_le corrSigma1_le
        (comap_measurable _).stronglyMeasurable hind] with ω hω
      rw [hω, integral_const_mul, integral_fst_coord, mul_zero]; rfl
    rw [hsplit]
    filter_upwards [condExp_add h1_int (h2_int.add h3_int) corrSigma1,
      condExp_add h2_int h3_int corrSigma1, h2_ce, h3_ce] with ω hadd1 hadd2 h02 h03
    rw [hadd1, Pi.add_apply, h1_ce, hadd2, Pi.add_apply, h02, h03, Pi.zero_apply, add_zero,
      add_zero, linearScalarize_gpStepMean_err]
    ring

/-- **Restored expectation-over-scalarizations identity `eq:app-anxn-2` under `corrSigma1`**:
integrating `eq_app_anxn_1_holds_without_noise_in_filtration` over `λ ~ errRho` restores exact
equality for the expectation-over-scalarizations acquisition function. -/
theorem eq_app_anxn_2_holds_without_noise_in_filtration :
    errCost 0 * cmokgExpOf errRho 0 errCov errNoiseScale errCost errQuery 0 =
      ∫ lam, ((∫ ω, maxScalarized (gpStepMean 0 errCov errQuery 0 1 (errObs ω)) lam ∂errP) -
        maxScalarized (0 : errDomain → EuclideanSpace ℝ (Fin 2)) lam) ∂errRho := by
  rw [cmokgExpOf_def, ← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun lam ↦
    (eq_app_anxn_1_holds_without_noise_in_filtration lam).1)

end Papers.arxiv_2302_01310
