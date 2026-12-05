module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Grabchak, Xingnan Zhang,
   "Representation and Simulation of Multivariate Dickman Distributions and Vervaat
   Perpetuities", arXiv:2305.18634, https://arxiv.org/abs/2305.18634. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2305_18634.AlphaStarCgf
public import Papers.arxiv_2305_18634.AlphaStarMoments
public import Papers.arxiv_2305_18634.AlphaStarProperties
public import Papers.arxiv_2305_18634.Defs
public import Papers.arxiv_2305_18634.MomentsAndSelfDecomp
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.UniformSpace.Compact
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Spectral Discretization and Bivariate Simulation Models for Multivariate Dickman Laws

Formalization of the spectral discretization theory and simulation-study models from Sections 4–5
of Grabchak and Zhang (`arXiv:2305.18634`) using standard Lean axioms:

- Admissibility (`IsFiniteBDLM 1 σ`, `HasFiniteVarLevyMeasure (bdlmMeasure 1 σ)`) and $L^p$
  moment existence for sphere-supported spectral measures $\sigma$ on $\mathbb{S}^{d-1}$.
- Weak convergence of $\mathrm{MD}(\sigma_n) = L^*_1(\sigma_n, 0)$ under weak convergence of
  sphere-supported finite spectral measures (proving Xia & Grabchak 2022, Theorem 7.1
  unconditionally).
- Existence of finitely supported approximations $\sigma_n = \sum_{i=1}^{k_n}
  a_{n,i}\delta_{s_{n,i}}$ on $\mathbb{S}^{d-1}$ converging weakly to $\sigma$, with
  $\mathrm{MD}(\sigma_n) \Rightarrow \mathrm{MD}(\sigma)$.
- Explicit evenly spaced bivariate angular discretization `bivariateDiscretization σ' k` on
  $\mathbb{S}^1$ and weak convergence of both the spectral measures and the corresponding
  multivariate Dickman laws.
- Concrete Section 5 spectral models: the beta angular model `betaSpectralMeasure α β` (including
  the $\alpha = \beta = 1$ uniform reduction), the uniform discrete model
  `uniformDiscreteSpectralMeasure r`, and properties of `momentTotalError`.

## Main declarations

- `Papers.«arxiv-2305.18634».isFiniteBDLM_one_of_unitSphere`,
  `Papers.«arxiv-2305.18634».memLp_id_of_unitSphere`: admissibility and $L^p$ integrability for
  spectral measures on $\mathbb{S}^{d-1}$.
- `Papers.«arxiv-2305.18634».tendsto_charFun_alphaStarLaw_of_tendsto_finiteMeasure`,
  `Papers.«arxiv-2305.18634».tendsto_alphaStarLaw_of_tendsto_finiteMeasure`,
  `Papers.«arxiv-2305.18634».tendstoInDistribution_alphaStarLaw_of_tendsto_finiteMeasure`:
  weak convergence of $L^*_1(\sigma_n, 0)$ under spectral measure convergence.
- `Papers.«arxiv-2305.18634».exists_discreteSpectralMeasure_tendsto`: finitely supported weak
  approximation on $\mathbb{S}^{d-1}$.
- `Papers.«arxiv-2305.18634».bivariateDiscretization_univ`,
  `Papers.«arxiv-2305.18634».tendsto_bivariateDiscretization`,
  `Papers.«arxiv-2305.18634».tendsto_alphaStarLaw_bivariateDiscretization`: bivariate angular
  discretization convergence.
- `Papers.«arxiv-2305.18634».betaSpectralMeasure_eq_map_betaMeasure`,
  `Papers.«arxiv-2305.18634».betaAngularDensity_one_one`,
  `Papers.«arxiv-2305.18634».integral_uniformDiscreteSpectralMeasure`,
  `Papers.«arxiv-2305.18634».momentTotalError_eq_zero_iff`: Section 5 spectral models and error.

## Source correspondence

- `GrabchakZhangArXiv.tex` lines 272–287 (`eq: sigma k`, weak convergence of $\mathrm{MD}(\sigma_k)$
  to $\mathrm{MD}(\sigma)$, bivariate polar representation).
- `GrabchakZhangArXiv.tex` lines 316–358 (explicit discretization $\sigma_k$, beta spectral model
  $\sigma^{\alpha,\beta}$, `eq:total error`, uniform discrete spectral model).
-/

open MeasureTheory Set Filter ProbabilityTheory BoundedContinuousFunction
open scoped NNReal ENNReal Topology ProbabilityTheory RealInnerProductSpace

namespace Papers.arxiv_2305_18634

public section

/-! ### 1. Sphere-Supported Spectral Measures and Moments -/

/-- Any finite measure supported on `unitSphere d` satisfies `IsBDLM α` and `IsFiniteBDLM α`
for every $\alpha \in \mathbb{R}$. -/
theorem isFiniteBDLM_of_unitSphere {d : ℕ} (α : ℝ) {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) : IsFiniteBDLM α σ := by
  refine (isFiniteBDLM_iff).mpr ⟨inferInstance, (isBDLM_iff).mpr ⟨?_, ?_⟩⟩
  · have hsub : ({0} : Set (Vec d)) ⊆ (unitSphere d)ᶜ := by
      intro x hx
      rw [Set.mem_singleton_iff] at hx
      rw [Set.mem_compl_iff, mem_unitSphere_iff, hx, norm_zero]
      norm_num
    exact measure_mono_null hsub hσ
  · refine ENNReal.add_lt_top.mpr ⟨?_, ?_⟩
    · have hm2 : MeasurableSet {x : Vec d | ‖x‖ ≤ 2} :=
        measurableSet_le measurable_norm measurable_const
      calc ∫⁻ x in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal (‖x‖ ^ 2) ∂σ
          ≤ ∫⁻ _ in {x : Vec d | ‖x‖ ≤ 2}, ENNReal.ofReal 4 ∂σ := by
            refine setLIntegral_mono' hm2 fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
            have hx2 : ‖x‖ ≤ 2 := hx
            nlinarith [norm_nonneg x]
        _ = ENNReal.ofReal 4 * σ {x : Vec d | ‖x‖ ≤ 2} := setLIntegral_const _ _
        _ ≤ ENNReal.ofReal 4 * σ Set.univ :=
            mul_le_mul_of_nonneg_left (measure_mono (subset_univ _)) bot_le
        _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top σ Set.univ)
    · have hsub : {x : Vec d | 2 < ‖x‖} ⊆ (unitSphere d)ᶜ := by
        intro x hx
        rw [Set.mem_compl_iff, mem_unitSphere_iff]
        have hx2 : 2 < ‖x‖ := hx
        linarith
      have hzero : σ {x : Vec d | 2 < ‖x‖} = 0 := measure_mono_null hsub hσ
      rw [setLIntegral_measure_zero {x : Vec d | 2 < ‖x‖} _ hzero]
      exact ENNReal.zero_lt_top

/-- Any finite measure supported on `unitSphere d` satisfies `IsFiniteBDLM 1 σ`. -/
theorem isFiniteBDLM_one_of_unitSphere {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) : IsFiniteBDLM 1 σ :=
  isFiniteBDLM_of_unitSphere 1 hσ

/-- Any finite measure supported on `unitSphere d` has a finite-variation background driving
Lévy measure `bdlmMeasure 1 σ`. -/
theorem hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere {d : ℕ} {σ : Measure (Vec d)}
    [IsFiniteMeasure σ] (hσ : σ (unitSphere d)ᶜ = 0) :
    HasFiniteVarLevyMeasure (bdlmMeasure 1 σ) :=
  hasFiniteVarLevyMeasure_bdlmMeasure zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ)

/-- A finite measure supported on `unitSphere d` puts the identity map in $L^p$ for every
$p \in [0, \infty]$. -/
theorem memLp_id_of_unitSphere {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) (p : ℝ≥0∞) : MemLp id p σ := by
  refine MemLp.of_bound aestronglyMeasurable_id 1 ?_
  have hae : ∀ᵐ x ∂σ, x ∈ unitSphere d := ae_iff.mpr hσ
  filter_upwards [hae] with x hx
  simp only [id_eq]
  exact le_of_eq (mem_unitSphere_iff.mp hx)

/-- Every finite measure supported on `unitSphere d` has finite first moment. -/
theorem integrable_id_of_unitSphere {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) : Integrable id σ :=
  (memLp_id_of_unitSphere hσ 1).integrable le_rfl

/-- Every finite measure supported on `unitSphere d` lies in $L^2$. -/
theorem memLp_two_id_of_unitSphere {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) : MemLp id 2 σ :=
  memLp_id_of_unitSphere hσ 2

/-- Every multivariate Dickman law $L^*_1(\sigma, \gamma)$ with sphere-supported finite spectral
measure $\sigma$ has finite first moment. -/
theorem integrable_id_alphaStarLaw_of_unitSphere {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) (hM : HasFiniteVarLevyMeasure (bdlmMeasure 1 σ)) (γ : Vec d) :
    Integrable id (alphaStarLaw 1 σ hM γ) :=
  integrable_id_alphaStarLaw zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ) hM γ
    (integrable_id_of_unitSphere hσ)

/-- Every multivariate Dickman law $L^*_1(\sigma, \gamma)$ with sphere-supported finite spectral
measure $\sigma$ lies in $L^2$. -/
theorem memLp_two_id_alphaStarLaw_of_unitSphere {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ : σ (unitSphere d)ᶜ = 0) (hM : HasFiniteVarLevyMeasure (bdlmMeasure 1 σ)) (γ : Vec d) :
    MemLp id 2 (alphaStarLaw 1 σ hM γ) :=
  memLp_two_id_alphaStarLaw zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ) hM γ
    (memLp_two_id_of_unitSphere hσ)

/-! ### 2. Weak Convergence of $L^*_1(\sigma, 0)$ under Spectral Measure Convergence -/

private noncomputable def clampUnit {d : ℕ} (y : Vec d) : Vec d :=
  (max 1 ‖y‖)⁻¹ • y

private lemma continuous_clampUnit {d : ℕ} : Continuous (clampUnit (d := d)) := by
  have hden : Continuous fun y : Vec d ↦ max (1 : ℝ) ‖y‖ :=
    continuous_const.max continuous_norm
  have hne : ∀ y : Vec d, max (1 : ℝ) ‖y‖ ≠ 0 := fun y ↦
    ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖y‖))
  exact (hden.inv₀ hne).smul continuous_id

private lemma norm_clampUnit_le_one {d : ℕ} (y : Vec d) : ‖clampUnit y‖ ≤ 1 := by
  rw [clampUnit, norm_smul, Real.norm_eq_abs, abs_inv]
  have hpos : 0 < max (1 : ℝ) ‖y‖ := lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖y‖)
  rw [abs_of_pos hpos, inv_mul_le_one₀ hpos]
  exact le_max_right 1 ‖y‖

private lemma clampUnit_eq_self_of_norm_le_one {d : ℕ} {y : Vec d} (hy : ‖y‖ ≤ 1) :
    clampUnit y = y := by
  rw [clampUnit, max_eq_left hy, inv_one, one_smul]

private noncomputable def alphaOneKernel {d : ℕ} (z y : Vec d) : ℂ :=
  ∫ r in Ioo (0 : ℝ) 1,
    (Complex.exp (((r * ⟪z, y⟫ : ℝ) : ℂ) * Complex.I) - 1) * ((r⁻¹ : ℝ) : ℂ)

private lemma norm_alphaOneIntegrand_le {d : ℕ} (z y : Vec d) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    ‖(Complex.exp (((r * ⟪z, y⟫ : ℝ) : ℂ) * Complex.I) - 1) * ((r⁻¹ : ℝ) : ℂ)‖ ≤
      ‖z‖ * ‖y‖ := by
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr.1)]
  have hexp :
      ‖Complex.exp (((r * ⟪z, y⟫ : ℝ) : ℂ) * Complex.I) - 1‖ ≤ |r * ⟪z, y⟫| := by
    simpa only [mul_comm Complex.I, Real.norm_eq_abs] using
      (Real.norm_exp_I_mul_ofReal_sub_one_le (x := r * ⟪z, y⟫))
  calc ‖Complex.exp (((r * ⟪z, y⟫ : ℝ) : ℂ) * Complex.I) - 1‖ * r⁻¹
      ≤ |r * ⟪z, y⟫| * r⁻¹ := mul_le_mul_of_nonneg_right hexp (inv_pos.mpr hr.1).le
    _ = (r * |⟪z, y⟫|) * r⁻¹ := by rw [abs_mul, abs_of_pos hr.1]
    _ = |⟪z, y⟫| := by rw [mul_right_comm, mul_inv_cancel₀ hr.1.ne', one_mul]
    _ ≤ ‖z‖ * ‖y‖ := abs_real_inner_le_norm z y

private noncomputable def alphaOneKernelBCF {d : ℕ} (z : Vec d) : Vec d →ᵇ ℂ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun y ↦ alphaOneKernel z (clampUnit y))
    (by
      let F : Vec d → ℝ → ℂ := fun y r ↦
        (Complex.exp (((r * ⟪z, clampUnit y⟫ : ℝ) : ℂ) * Complex.I) - 1) * ((r⁻¹ : ℝ) : ℂ)
      have hmeas : ∀ y : Vec d, AEStronglyMeasurable (F y) (volume.restrict (Ioo (0 : ℝ) 1)) :=
        fun _ ↦ (by fun_prop : Measurable _).aestronglyMeasurable
      have hbound : ∀ y : Vec d, ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), ‖F y r‖ ≤ ‖z‖ := by
        intro y
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
        calc ‖F y r‖ ≤ ‖z‖ * ‖clampUnit y‖ := norm_alphaOneIntegrand_le z (clampUnit y) hr
          _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (norm_clampUnit_le_one y) (norm_nonneg z)
          _ = ‖z‖ := mul_one _
      have hint : Integrable (fun _ : ℝ ↦ ‖z‖) (volume.restrict (Ioo (0 : ℝ) 1)) := by
        rw [← IntegrableOn, integrableOn_const_iff]
        exact Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)
      have hcont : ∀ᵐ r ∂(volume.restrict (Ioo (0 : ℝ) 1)), Continuous fun y : Vec d ↦ F y r := by
        refine Filter.Eventually.of_forall fun r ↦ ?_
        have h1 : Continuous fun y : Vec d ↦ ((r * ⟪z, clampUnit y⟫ : ℝ) : ℂ) * Complex.I :=
          (Complex.continuous_ofReal.comp (continuous_const.mul
            (continuous_const.inner continuous_clampUnit))).mul continuous_const
        exact ((Complex.continuous_exp.comp h1).sub continuous_const).mul continuous_const
      exact MeasureTheory.continuous_of_dominated hmeas hbound hint hcont)
    ‖z‖
    (fun y ↦ by
      have hconst : ∫ _ in Ioo (0 : ℝ) 1, ‖z‖ = ‖z‖ := by
        simp [Measure.real_def, Real.volume_Ioo]
      rw [alphaOneKernel, ← hconst]
      refine norm_integral_le_of_norm_le (by
        rw [← IntegrableOn, integrableOn_const_iff]
        exact Or.inr (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top)) ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioo fun r hr ↦ ?_
      calc ‖(Complex.exp (((r * ⟪z, clampUnit y⟫ : ℝ) : ℂ) * Complex.I) - 1) * ((r⁻¹ : ℝ) : ℂ)‖
          ≤ ‖z‖ * ‖clampUnit y‖ := norm_alphaOneIntegrand_le z (clampUnit y) hr
        _ ≤ ‖z‖ * 1 := mul_le_mul_of_nonneg_left (norm_clampUnit_le_one y) (norm_nonneg z)
        _ = ‖z‖ := mul_one _)

private lemma charFun_alphaStarLaw_one_zero_eq_exp_integral_bcf {d : ℕ} {σ : Measure (Vec d)}
    [IsFiniteMeasure σ] (hσ : σ (unitSphere d)ᶜ = 0) (z : Vec d) :
    charFun (alphaStarLaw 1 σ (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ) 0) z =
      Complex.exp (∫ y, alphaOneKernelBCF z y ∂σ) := by
  rw [charFun_alphaStarLaw zero_lt_one (isFiniteBDLM_one_of_unitSphere hσ)
    (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ) 0 z]
  congr 1
  simp only [inner_zero_left, Complex.ofReal_zero, zero_mul, zero_add, sub_self, Real.rpow_zero,
    one_mul]
  have hae : ∀ᵐ y ∂σ, y ∈ unitSphere d := ae_iff.mpr hσ
  refine integral_congr_ae (hae.mono fun y hy ↦ ?_)
  have hc : clampUnit y = y := clampUnit_eq_self_of_norm_le_one (mem_unitSphere_iff.mp hy).le
  change alphaOneKernel z y = alphaOneKernel z (clampUnit y)
  rw [hc]

/-- If a sequence of sphere-supported finite measures converges weakly to a sphere-supported
finite measure, then the characteristic functions of the corresponding $\mathrm{MD}(\sigma_n) =
L^*_1(\sigma_n, 0)$ laws converge pointwise (Xia & Grabchak 2022, Theorem 7.1). -/
theorem tendsto_charFun_alphaStarLaw_of_tendsto_finiteMeasure {d : ℕ}
    {σs : ℕ → FiniteMeasure (Vec d)} {σ : FiniteMeasure (Vec d)}
    (hσs : Tendsto σs atTop (𝓝 σ))
    (hσs_sph : ∀ n, (σs n : Measure (Vec d)) (unitSphere d)ᶜ = 0)
    (hσ_sph : (σ : Measure (Vec d)) (unitSphere d)ᶜ = 0) (z : Vec d) :
    Tendsto (fun n ↦ charFun (alphaStarLaw 1 (σs n : Measure (Vec d))
      (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere (hσs_sph n)) 0) z)
      atTop
      (𝓝 (charFun (alphaStarLaw 1 (σ : Measure (Vec d))
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ_sph) 0) z)) := by
  simp_rw [fun n ↦ charFun_alphaStarLaw_one_zero_eq_exp_integral_bcf (hσs_sph n) z,
    charFun_alphaStarLaw_one_zero_eq_exp_integral_bcf hσ_sph z]
  have hint := (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).mp hσs
    (alphaOneKernelBCF z)
  exact (Complex.continuous_exp.continuousAt.tendsto).comp hint

/-- Weak convergence of `alphaStarLaw 1 (σs n) _ 0` to `alphaStarLaw 1 σ _ 0` in
`ProbabilityMeasure (Vec d)` when `σs → σ` in `FiniteMeasure (Vec d)` and all spectral measures
are supported on `unitSphere d`. -/
theorem tendsto_alphaStarLaw_of_tendsto_finiteMeasure {d : ℕ}
    {σs : ℕ → FiniteMeasure (Vec d)} {σ : FiniteMeasure (Vec d)}
    (hσs : Tendsto σs atTop (𝓝 σ))
    (hσs_sph : ∀ n, (σs n : Measure (Vec d)) (unitSphere d)ᶜ = 0)
    (hσ_sph : (σ : Measure (Vec d)) (unitSphere d)ᶜ = 0) :
    Tendsto (β := ProbabilityMeasure (Vec d))
      (fun n ↦ ⟨alphaStarLaw 1 (σs n : Measure (Vec d))
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere (hσs_sph n)) 0,
        inferInstance⟩)
      atTop
      (𝓝 ⟨alphaStarLaw 1 (σ : Measure (Vec d))
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ_sph) 0,
        inferInstance⟩) :=
  ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    (tendsto_charFun_alphaStarLaw_of_tendsto_finiteMeasure hσs hσs_sph hσ_sph)

/-- Convergence in distribution of `alphaStarLaw 1 (σs n) _ 0` to `alphaStarLaw 1 σ _ 0`
when `σs → σ` in `FiniteMeasure (Vec d)` and all spectral measures are supported on
`unitSphere d`. -/
theorem tendstoInDistribution_alphaStarLaw_of_tendsto_finiteMeasure {d : ℕ}
    {σs : ℕ → FiniteMeasure (Vec d)} {σ : FiniteMeasure (Vec d)}
    (hσs : Tendsto σs atTop (𝓝 σ))
    (hσs_sph : ∀ n, (σs n : Measure (Vec d)) (unitSphere d)ᶜ = 0)
    (hσ_sph : (σ : Measure (Vec d)) (unitSphere d)ᶜ = 0) :
    TendstoInDistribution (fun _ ↦ (id : Vec d → Vec d)) atTop id
      (fun n ↦ alphaStarLaw 1 (σs n : Measure (Vec d))
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere (hσs_sph n)) 0)
      (alphaStarLaw 1 (σ : Measure (Vec d))
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ_sph) 0) :=
  TendstoInDistribution.of_tendsto_charFun (fun _ ↦ aemeasurable_id) aemeasurable_id fun z ↦ by
    simpa only [Measure.map_id] using
      tendsto_charFun_alphaStarLaw_of_tendsto_finiteMeasure hσs hσs_sph hσ_sph z

/-! ### 3. Discrete Spectral Measures and Approximation on $\mathbb{S}^{d-1}$ -/

/-- Every finitely supported spectral measure `discreteSpectralMeasure a s` is a finite measure. -/
instance isFiniteMeasure_discreteSpectralMeasure {d k : ℕ} (a : Fin k → ℝ) (s : Fin k → Vec d) :
    IsFiniteMeasure (discreteSpectralMeasure a s) := by
  rw [discreteSpectralMeasure_def]
  exact Finset.sum_induction _ (fun μ ↦ IsFiniteMeasure μ)
    (fun _ _ h₁ h₂ ↦ @MeasureTheory.isFiniteMeasureAdd _ _ _ _ h₁ h₂) isFiniteMeasureZero
    (fun i _ ↦ Measure.smul_finite (Measure.dirac (s i)) ENNReal.ofReal_ne_top)

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α] (S : Finset ι)
    (μ : ι → Measure α) (B : Set α) : (∑ i ∈ S, μ i) B = ∑ i ∈ S, μ i B := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert _ _ ha ih => simp [ha, ih]

/-- Evaluation of `discreteSpectralMeasure a s` on any set. -/
theorem discreteSpectralMeasure_apply {d k : ℕ} (a : Fin k → ℝ) (s : Fin k → Vec d)
    (B : Set (Vec d)) :
    discreteSpectralMeasure a s B = ∑ i : Fin k, ENNReal.ofReal (a i) * Measure.dirac (s i) B := by
  rw [discreteSpectralMeasure_def, measure_finset_sum_apply]
  simp

/-- A discrete spectral measure whose atoms all lie on `unitSphere d` assigns zero mass to the
complement `(unitSphere d)ᶜ`. -/
theorem discreteSpectralMeasure_unitSphere {d k : ℕ} (a : Fin k → ℝ) {s : Fin k → Vec d}
    (hs : ∀ i, s i ∈ unitSphere d) : discreteSpectralMeasure a s (unitSphere d)ᶜ = 0 := by
  rw [discreteSpectralMeasure_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [Measure.dirac_apply' _ (measurableSet_unitSphere d).compl]
  simp [hs i]

/-- Bochner integral against `discreteSpectralMeasure a s` when all weights are nonnegative. -/
theorem integral_discreteSpectralMeasure {d k : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] {a : Fin k → ℝ} (ha : ∀ i, 0 ≤ a i) (s : Fin k → Vec d)
    (f : Vec d → E) :
    ∫ x, f x ∂(discreteSpectralMeasure a s) = ∑ i : Fin k, a i • f (s i) := by
  rw [discreteSpectralMeasure_def, integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (ha i)]
  · intro i _
    exact ((integrable_const (f (s i))).congr (ae_eq_dirac f).symm).smul_measure
      ENNReal.ofReal_ne_top

private lemma exists_discreteSpectralMeasure_step {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ_sph : σ (unitSphere d)ᶜ = 0) (hσ_ne : σ ≠ 0) (n : ℕ) :
    ∃ (k : ℕ) (a : Fin k → ℝ) (s : Fin k → Vec d),
      0 < k ∧ (∀ i, 0 < a i) ∧ (∀ i, s i ∈ unitSphere d) ∧
        ∀ (f : Vec d →ᵇ ℝ) (ε : ℝ),
          (∀ x ∈ unitSphere d, ∀ y ∈ unitSphere d,
            dist x y < 1 / ((n : ℝ) + 1) → |f x - f y| ≤ ε) →
          0 ≤ ε →
          |∫ x, f x ∂(discreteSpectralMeasure a s) - ∫ x, f x ∂σ| ≤ ε * σ.real Set.univ := by
  let r : ℝ := 1 / ((n : ℝ) + 1)
  have hr_pos : 0 < r := by positivity
  have hcomp : IsCompact (unitSphere d) := by
    rw [unitSphere_def]
    exact _root_.isCompact_sphere (0 : Vec d) 1
  obtain ⟨T, hT_sub, hT_fin, hT_cov⟩ :=
    hcomp.elim_finite_subcover_image
      (fun (y : Vec d) _ ↦ Metric.isOpen_ball)
      (fun y hy ↦ mem_biUnion hy (Metric.mem_ball_self hr_pos))
  let Tf : Finset (Vec d) := hT_fin.toFinset
  let m : ℕ := Tf.card
  let e := Tf.equivFin
  let c : Fin m → Vec d := fun i ↦ (e.symm i : Vec d)
  have hc_sph : ∀ i : Fin m, c i ∈ unitSphere d := fun i ↦
    hT_sub (hT_fin.mem_toFinset.mp (e.symm i).2)
  have hc_cov : unitSphere d ⊆ ⋃ i : Fin m, Metric.ball (c i) r := by
    intro x hx
    obtain ⟨y, hyT, hyx⟩ := mem_iUnion₂.mp (hT_cov hx)
    refine mem_iUnion.mpr ⟨e ⟨y, hT_fin.mem_toFinset.mpr hyT⟩, ?_⟩
    simpa only [c, Equiv.symm_apply_apply] using hyx
  let E : Fin m → Set (Vec d) := fun i ↦
    (unitSphere d ∩ Metric.ball (c i) r) \ ⋃ (j : Fin m) (_ : j < i), Metric.ball (c j) r
  have hE_meas : ∀ i : Fin m, MeasurableSet (E i) := fun i ↦
    ((measurableSet_unitSphere d).inter Metric.isOpen_ball.measurableSet).diff
      (MeasurableSet.iUnion fun _ ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
  have hE_sub : ∀ i : Fin m, E i ⊆ unitSphere d ∩ Metric.ball (c i) r := fun _ ↦ sdiff_subset
  have hE_disj : Pairwise (Function.onFun Disjoint E) := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact Set.disjoint_left.mpr fun x hxi hxj ↦
        hxj.2 (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hlt, (hE_sub i hxi).2⟩⟩)
    · exact absurd rfl hij
    · exact Set.disjoint_right.mpr fun x hxj hxi ↦
        hxi.2 (mem_iUnion.mpr ⟨j, mem_iUnion.mpr ⟨hgt, (hE_sub j hxj).2⟩⟩)
  have hE_union : ⋃ i : Fin m, E i = unitSphere d := by
    classical
    refine Subset.antisymm (iUnion_subset fun i ↦ (hE_sub i).trans inter_subset_left) fun x hx ↦ ?_
    let S : Finset (Fin m) := Finset.univ.filter fun i ↦ x ∈ Metric.ball (c i) r
    have hS_ne : S.Nonempty := by
      obtain ⟨i, hi⟩ := mem_iUnion.mp (hc_cov hx)
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let i₀ := S.min' hS_ne
    have hi₀ := Finset.mem_filter.mp (S.min'_mem hS_ne)
    refine mem_iUnion.mpr ⟨i₀, ⟨hx, hi₀.2⟩, fun hx_prev ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp hx_prev
    obtain ⟨hj_lt, hj_ball⟩ := mem_iUnion.mp hj
    have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_ball⟩
    exact absurd (S.min'_le j hjS) (not_le.mpr hj_lt)
  have hσ_sph_eq : σ.real (unitSphere d) = σ.real Set.univ := by
    rw [← measureReal_add_measureReal_compl (measurableSet_unitSphere d) (μ := σ)]
    simp [Measure.real_def, hσ_sph]
  have hσ_sum : ∑ i : Fin m, σ.real (E i) = σ.real Set.univ := by
    rw [← hσ_sph_eq, ← hE_union]
    have hbi := measureReal_biUnion_finset (μ := σ) (s := (Finset.univ : Finset (Fin m)))
      (fun i _ j _ hij ↦ hE_disj hij) (fun i _ ↦ hE_meas i)
    simp only [Finset.mem_univ, iUnion_true] at hbi
    exact hbi.symm
  let P : Finset (Fin m) := Finset.univ.filter fun i ↦ 0 < σ.real (E i)
  have hP_ne : P.Nonempty := by
    by_contra hP_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hP_empty
    have hzero_all : ∀ i : Fin m, σ.real (E i) = 0 := by
      intro i
      have hi : i ∉ P := hP_empty ▸ Finset.notMem_empty i
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
      exact le_antisymm hi measureReal_nonneg
    have hsum0 : ∑ i : Fin m, σ.real (E i) = 0 := Finset.sum_eq_zero fun i _ ↦ hzero_all i
    rw [hσ_sum] at hsum0
    have hpos : 0 < σ.real Set.univ := ENNReal.toReal_pos
      (Measure.measure_univ_eq_zero.not.mpr hσ_ne) (measure_ne_top σ Set.univ)
    linarith
  let k : ℕ := P.card
  let eP := P.equivFin
  let idx : Fin k → Fin m := fun j ↦ (eP.symm j : Fin m)
  let a : Fin k → ℝ := fun j ↦ σ.real (E (idx j))
  let s : Fin k → Vec d := fun j ↦ c (idx j)
  refine ⟨k, a, s, Finset.card_pos.mpr hP_ne, ?_, ?_, ?_⟩
  · intro j
    exact (Finset.mem_filter.mp (eP.symm j).2).2
  · intro j
    exact hc_sph (idx j)
  · intro f ε hε_unif hε_nn
    have hf_disc : ∫ x, f x ∂(discreteSpectralMeasure a s) =
        ∑ i : Fin m, σ.real (E i) * f (c i) := by
      rw [integral_discreteSpectralMeasure (fun j ↦ measureReal_nonneg)]
      have hP_sum : ∑ j : Fin k, a j • f (s j) = ∑ i ∈ P, σ.real (E i) * f (c i) := by
        simpa only [a, s, idx, smul_eq_mul] using
          (Fintype.sum_equiv eP.symm (fun j ↦ σ.real (E (eP.symm j).1) * f (c (eP.symm j).1))
            (fun i : P ↦ σ.real (E i.1) * f (c i.1)) (fun _ ↦ rfl)).trans
            (Finset.sum_coe_sort P fun i ↦ σ.real (E i) * f (c i))
      rw [hP_sum]
      refine Finset.sum_subset (Finset.subset_univ P) fun i _ hiP ↦ ?_
      have hi0 : σ.real (E i) = 0 := by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hiP
        exact le_antisymm hiP measureReal_nonneg
      rw [hi0, zero_mul]
    have hf_int : Integrable f σ := f.integrable σ
    have hf_σ : ∫ x, f x ∂σ = ∑ i : Fin m, ∫ x in E i, f x ∂σ := by
      have hres : ∫ x, f x ∂σ = ∫ x in unitSphere d, f x ∂σ := by
        rw [← setIntegral_univ, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ_sph)]
        exact setIntegral_univ
      rw [hres, ← hE_union]
      have hbi := integral_biUnion_finset (μ := σ) (f := f) Finset.univ
        (fun i _ ↦ hE_meas i) (fun i _ j _ hij ↦ hE_disj hij)
        (fun i _ ↦ hf_int.integrableOn)
      simpa only [Finset.mem_univ, iUnion_true] using hbi
    have hconst_E : ∀ i : Fin m, σ.real (E i) * f (c i) = ∫ _ in E i, f (c i) ∂σ := by
      intro i
      rw [setIntegral_const, smul_eq_mul]
    have hdiff_eq :
        ∫ x, f x ∂(discreteSpectralMeasure a s) - ∫ x, f x ∂σ =
          ∑ i : Fin m, ∫ x in E i, (f (c i) - f x) ∂σ := by
      rw [hf_disc, hf_σ, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hconst_E i, ← integral_sub (integrableOn_const (hs := measure_ne_top σ (E i)))
        hf_int.integrableOn]
    rw [hdiff_eq]
    calc |∑ i : Fin m, ∫ x in E i, (f (c i) - f x) ∂σ|
        ≤ ∑ i : Fin m, |∫ x in E i, (f (c i) - f x) ∂σ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : Fin m, ε * σ.real (E i) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [← Real.norm_eq_abs]
          refine norm_setIntegral_le_of_norm_le_const (measure_lt_top σ (E i)) fun x hx ↦ ?_
          rw [Real.norm_eq_abs]
          have hx_sph : x ∈ unitSphere d := (hE_sub i hx).1
          have hx_ball : dist x (c i) < r := Metric.mem_ball.mp (hE_sub i hx).2
          exact hε_unif (c i) (hc_sph i) x hx_sph (dist_comm x (c i) ▸ hx_ball)
      _ = ε * ∑ i : Fin m, σ.real (E i) := (Finset.mul_sum _ _ _).symm
      _ = ε * σ.real Set.univ := by rw [hσ_sum]

/-- **Existence of finitely supported spectral approximations on $\mathbb{S}^{d-1}$**
(`GrabchakZhangArXiv.tex:282`): for any nonzero finite measure $\sigma$ supported on
`unitSphere d`, there exists a sequence of finitely supported measures $\sigma_n = \sum_{i=1}^{k_n}
a_{n,i} \delta_{s_{n,i}}$ on `unitSphere d` with $k_n > 0$ and $a_{n,i} > 0$ converging weakly
to $\sigma$, and the corresponding Dickman laws `alphaStarLaw 1 σ_n 0` converge weakly to
`alphaStarLaw 1 σ 0`. -/
theorem exists_discreteSpectralMeasure_tendsto {d : ℕ} {σ : Measure (Vec d)} [IsFiniteMeasure σ]
    (hσ_sph : σ (unitSphere d)ᶜ = 0) (hσ_ne : σ ≠ 0) :
    ∃ (k : ℕ → ℕ) (a : ∀ n, Fin (k n) → ℝ) (s : ∀ n, Fin (k n) → Vec d),
      (∀ n, 0 < k n) ∧
      (∀ n i, 0 < a n i) ∧
      (∀ n i, s n i ∈ unitSphere d) ∧
      Tendsto (β := FiniteMeasure (Vec d))
        (fun n ↦ (⟨discreteSpectralMeasure (a n) (s n),
          isFiniteMeasure_discreteSpectralMeasure (a n) (s n)⟩ : FiniteMeasure (Vec d)))
        atTop (𝓝 (⟨σ, inferInstance⟩ : FiniteMeasure (Vec d))) ∧
      (∀ hMs : ∀ n, HasFiniteVarLevyMeasure (bdlmMeasure 1 (discreteSpectralMeasure (a n) (s n))),
        Tendsto (β := ProbabilityMeasure (Vec d))
          (fun n ↦ ⟨alphaStarLaw 1 (discreteSpectralMeasure (a n) (s n)) (hMs n) 0,
            inferInstance⟩)
          atTop (𝓝 ⟨alphaStarLaw 1 σ
            (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere hσ_sph) 0,
            inferInstance⟩)) := by
  choose k a s hk ha hs happrox using fun n ↦ exists_discreteSpectralMeasure_step hσ_sph hσ_ne n
  have hσ_tend :
      Tendsto (β := FiniteMeasure (Vec d))
        (fun n ↦ (⟨discreteSpectralMeasure (a n) (s n),
          isFiniteMeasure_discreteSpectralMeasure (a n) (s n)⟩ : FiniteMeasure (Vec d)))
        atTop (𝓝 (⟨σ, inferInstance⟩ : FiniteMeasure (Vec d))) := by
    refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hcomp : IsCompact (unitSphere d) := by
      rw [unitSphere_def]
      exact _root_.isCompact_sphere (0 : Vec d) 1
    have hunif : UniformContinuousOn f (unitSphere d) :=
      hcomp.uniformContinuousOn_of_continuous f.continuous.continuousOn
    let M : ℝ := σ.real Set.univ
    have hM_pos : 0 < M := ENNReal.toReal_pos
      (Measure.measure_univ_eq_zero.not.mpr hσ_ne) (measure_ne_top σ Set.univ)
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp hunif (ε / (2 * M)) (by positivity)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_lt : 1 / ((n : ℝ) + 1) < δ := by
      calc 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
        _ < δ := hN
    have hbound := happrox n f (ε / (2 * M))
      (fun x hx y hy hxy ↦ (hδ x hx y hy (hxy.trans hn_lt)).le) (by positivity)
    have hε2 : (ε / (2 * M)) * σ.real Set.univ = ε / 2 := by
      change (ε / (2 * M)) * M = ε / 2
      field_simp [hM_pos.ne']
    rw [Real.dist_eq]
    calc |∫ x, f x ∂(discreteSpectralMeasure (a n) (s n)) - ∫ x, f x ∂σ|
        ≤ (ε / (2 * M)) * σ.real Set.univ := hbound
      _ = ε / 2 := hε2
      _ < ε := half_lt_self hε
  refine ⟨k, a, s, hk, ha, hs, hσ_tend, fun hMs ↦ ?_⟩
  exact tendsto_alphaStarLaw_of_tendsto_finiteMeasure hσ_tend
    (fun n ↦ discreteSpectralMeasure_unitSphere (a n) (hs n)) hσ_sph

/-! ### 4. Explicit Bivariate Angular Discretization -/

/-- Continuity of the polar angle map $\phi \mapsto (\cos \phi, \sin \phi) \in \mathbb{S}^1$. -/
theorem continuous_bivariateAngleMap : Continuous bivariateAngleMap := by
  have hfn : bivariateAngleMap = fun φ : ℝ ↦ WithLp.toLp 2 ![Real.cos φ, Real.sin φ] :=
    funext bivariateAngleMap_def
  have hpi : Continuous fun φ : ℝ ↦ (![Real.cos φ, Real.sin φ] : Fin 2 → ℝ) :=
    continuous_pi fun i ↦ by fin_cases i <;> [exact Real.continuous_cos; exact Real.continuous_sin]
  rw [hfn]
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

/-- Measurability of the polar angle map `bivariateAngleMap`. -/
theorem measurable_bivariateAngleMap : Measurable bivariateAngleMap :=
  continuous_bivariateAngleMap.measurable

/-- Every `bivariateDiscretization σ' k` is a finite measure. -/
instance isFiniteMeasure_bivariateDiscretization (σ' : Measure ℝ) (k : ℕ) :
    IsFiniteMeasure (bivariateDiscretization σ' k) := by
  rw [bivariateDiscretization_def]
  exact isFiniteMeasure_discreteSpectralMeasure _ _

/-- `bivariateDiscretization σ' k` is supported on the unit circle `unitSphere 2`. -/
theorem bivariateDiscretization_unitSphere (σ' : Measure ℝ) (k : ℕ) :
    (bivariateDiscretization σ' k) (unitSphere 2)ᶜ = 0 := by
  rw [bivariateDiscretization_def]
  exact discreteSpectralMeasure_unitSphere _ fun i ↦ bivariateAngleMap_mem_unitSphere _

private lemma disjoint_bivariateCells (k : ℕ) :
    Pairwise (Function.onFun Disjoint fun i : Fin k ↦
      Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k)) := by
  intro i j hij
  wlog hlt : i < j
  · exact (this k hij.symm ((ne_iff_lt_or_gt.mp hij).resolve_left hlt)).symm
  refine Set.disjoint_left.mpr fun φ hφi hφj ↦ ?_
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_le_of_lt (Nat.zero_le i.1) i.isLt)
  have hij_le : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
  have hbound : 2 * Real.pi * ((i : ℝ) + 1) / k ≤ 2 * Real.pi * (j : ℝ) / k := by
    gcongr
  linarith [hφi.2, hφj.1]

private lemma iUnion_bivariateCells {k : ℕ} (hk : 0 < k) :
    (⋃ i : Fin k, Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k)) =
      Ico 0 (2 * Real.pi) := by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  ext φ
  simp only [mem_iUnion, mem_Ico]
  constructor
  · rintro ⟨i, hlo, hhi⟩
    have hi_le : (i : ℝ) + 1 ≤ k := by exact_mod_cast i.isLt
    refine ⟨le_trans (by positivity) hlo, lt_of_lt_of_le hhi ?_⟩
    calc 2 * Real.pi * ((i : ℝ) + 1) / k
        ≤ 2 * Real.pi * (k : ℝ) / k := by gcongr
      _ = 2 * Real.pi := mul_div_cancel_right₀ _ hk_pos.ne'
  · rintro ⟨hφ0, hφ2pi⟩
    let t : ℝ := (k : ℝ) * φ / (2 * Real.pi)
    have ht0 : 0 ≤ t := by positivity
    have htk : t < k := by
      rw [div_lt_iff₀ h2pi_pos]
      exact mul_lt_mul_of_pos_left hφ2pi hk_pos
    let n : ℕ := Nat.floor t
    have hn_lt : n < k := by
      have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht0
      exact_mod_cast hn_le.trans_lt htk
    refine ⟨⟨n, hn_lt⟩, ?_, ?_⟩
    · have hn_le : (n : ℝ) ≤ t := Nat.floor_le ht0
      rw [div_le_iff₀ hk_pos]
      calc 2 * Real.pi * ((⟨n, hn_lt⟩ : Fin k) : ℝ)
          = 2 * Real.pi * (n : ℝ) := rfl
        _ ≤ 2 * Real.pi * t := mul_le_mul_of_nonneg_left hn_le h2pi_pos.le
        _ = φ * k := by dsimp only [t]; field_simp [h2pi_pos.ne']
    · have ht_lt : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
      rw [lt_div_iff₀ hk_pos]
      calc φ * k
          = 2 * Real.pi * t := by dsimp only [t]; field_simp [h2pi_pos.ne']
        _ < 2 * Real.pi * ((n : ℝ) + 1) := mul_lt_mul_of_pos_left ht_lt h2pi_pos

/-- For any finite measure $\sigma'$ on $[0, 2\pi)$ and $k > 0$, the evenly spaced angular
discretization `bivariateDiscretization σ' k` preserves total mass. -/
theorem bivariateDiscretization_univ {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) {k : ℕ} (hk : 0 < k) :
    (bivariateDiscretization σ' k) Set.univ = σ' Set.univ := by
  rw [bivariateDiscretization_def, discreteSpectralMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, Measure.real_def, ENNReal.ofReal_toReal (measure_ne_top σ' _)]
  have hm : ∀ i ∈ (Finset.univ : Finset (Fin k)),
      MeasurableSet (Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k)) :=
    fun _ _ ↦ measurableSet_Ico
  have hbi := measure_biUnion_finset (μ := σ') (s := (Finset.univ : Finset (Fin k)))
    ((disjoint_bivariateCells k).set_pairwise _) hm
  simp only [Finset.mem_univ, iUnion_true] at hbi
  rw [← hbi, iUnion_bivariateCells hk]
  have hadd := measure_add_measure_compl (μ := σ')
    (measurableSet_Ico (a := (0 : ℝ)) (b := 2 * Real.pi))
  rw [hσ', add_zero] at hadd
  exact hadd

/-- Bochner integral against `bivariateDiscretization σ' k`. -/
theorem integral_bivariateDiscretization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (σ' : Measure ℝ) (k : ℕ) (f : Vec 2 → E) :
    ∫ s, f s ∂(bivariateDiscretization σ' k) =
      ∑ i : Fin k,
        σ'.real (Ico (2 * Real.pi * (i : ℝ) / k) (2 * Real.pi * ((i : ℝ) + 1) / k)) •
          f (bivariateAngleMap (2 * Real.pi * (i : ℝ) / k)) := by
  rw [bivariateDiscretization_def]
  exact integral_discreteSpectralMeasure (fun _ ↦ measureReal_nonneg) _ _

/-- **Weak convergence of explicit bivariate angular discretizations**
(`GrabchakZhangArXiv.tex:316-320`): `bivariateDiscretization σ' (k + 1)` converges weakly as
finite Borel measures on $\mathbb{R}^2$ to the pushforward `σ'.map bivariateAngleMap`. -/
theorem tendsto_bivariateDiscretization {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) :
    Tendsto (β := FiniteMeasure (Vec 2))
      (fun k ↦ (⟨bivariateDiscretization σ' (k + 1),
        isFiniteMeasure_bivariateDiscretization σ' (k + 1)⟩ : FiniteMeasure (Vec 2)))
      atTop (𝓝 (⟨σ'.map bivariateAngleMap, inferInstance⟩ : FiniteMeasure (Vec 2))) := by
  refine FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr fun f ↦ ?_
  let h : ℝ → ℝ := fun φ ↦ f (bivariateAngleMap φ)
  have hh_cont : Continuous h := f.continuous.comp continuous_bivariateAngleMap
  have hh_unif : UniformContinuousOn h (Icc 0 (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hh_cont.continuousOn
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℝ := σ'.real Set.univ + 1
  have hM_pos : 0 < M := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.uniformContinuousOn_iff.mp hh_unif (ε / (2 * M)) (by positivity)
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt (div_pos hδ_pos h2pi_pos)
  refine ⟨K, fun k hk ↦ ?_⟩
  let n : ℕ := k + 1
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.succ_pos k)
  let I : Fin n → Set ℝ := fun i ↦
    Ico (2 * Real.pi * (i : ℝ) / n) (2 * Real.pi * ((i : ℝ) + 1) / n)
  let φ₀ : Fin n → ℝ := fun i ↦ 2 * Real.pi * (i : ℝ) / n
  have hI_meas : ∀ i : Fin n, MeasurableSet (I i) := fun _ ↦ measurableSet_Ico
  have hI_union : (⋃ i : Fin n, I i) = Ico 0 (2 * Real.pi) :=
    iUnion_bivariateCells (Nat.succ_pos k)
  have hI_sub : ∀ i : Fin n, I i ⊆ Icc 0 (2 * Real.pi) := fun i ↦ by
    refine Subset.trans ?_ Ico_subset_Icc_self
    rw [← hI_union]
    exact subset_iUnion I i
  have hφ₀_mem : ∀ i : Fin n, φ₀ i ∈ Icc 0 (2 * Real.pi) := fun i ↦ by
    refine hI_sub i ⟨le_rfl, ?_⟩
    dsimp only [φ₀]
    have : (i : ℝ) < (i : ℝ) + 1 := lt_add_one _
    gcongr
  have hmap_int : ∫ s, f s ∂(σ'.map bivariateAngleMap) =
      ∑ i : Fin n, ∫ φ in I i, h φ ∂σ' := by
    rw [integral_map measurable_bivariateAngleMap.aemeasurable f.continuous.aestronglyMeasurable]
    have hh_int : Integrable h σ' := by
      refine (integrable_const ‖f‖).mono' hh_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun φ ↦ ?_)
      rw [Real.norm_eq_abs]
      exact f.norm_coe_le_norm (bivariateAngleMap φ)
    have hres : ∫ φ, h φ ∂σ' = ∫ φ in Ico 0 (2 * Real.pi), h φ ∂σ' := by
      rw [← setIntegral_univ, Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hσ')]
      exact setIntegral_univ
    rw [hres, ← hI_union]
    have hbi := integral_biUnion_finset (μ := σ') (f := h) Finset.univ
      (fun i _ ↦ hI_meas i) (fun i _ j _ hij ↦ disjoint_bivariateCells n hij)
      (fun i _ ↦ hh_int.integrableOn)
    simpa only [Finset.mem_univ, iUnion_true] using hbi
  have hdisc_int : ∫ s, f s ∂(bivariateDiscretization σ' n) =
      ∑ i : Fin n, ∫ _ in I i, h (φ₀ i) ∂σ' := by
    rw [integral_bivariateDiscretization]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [setIntegral_const, smul_eq_mul]
  have hdiff_eq :
      ∫ s, f s ∂(bivariateDiscretization σ' n) - ∫ s, f s ∂(σ'.map bivariateAngleMap) =
        ∑ i : Fin n, ∫ φ in I i, (h (φ₀ i) - h φ) ∂σ' := by
    rw [hdisc_int, hmap_int, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hh_int : Integrable h σ' :=
      (integrable_const ‖f‖).mono' hh_cont.aestronglyMeasurable
        (Filter.Eventually.of_forall fun φ ↦ f.norm_coe_le_norm (bivariateAngleMap φ))
    rw [← integral_sub (integrableOn_const (hs := measure_ne_top σ' (I i))) hh_int.integrableOn]
  have hwidth : 2 * Real.pi / n < δ := by
    have hle : 1 / (n : ℝ) ≤ 1 / ((K : ℝ) + 1) := by
      have : (K : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
      exact one_div_le_one_div_of_le (by positivity) this
    have hlt := (lt_div_iff₀ h2pi_pos).mp (hle.trans_lt hK)
    calc 2 * Real.pi / n = (1 / (n : ℝ)) * (2 * Real.pi) := by ring
      _ < δ := hlt
  have hσ_sum : ∑ i : Fin n, σ'.real (I i) = σ'.real Set.univ := by
    have hσ_ico : σ'.real (Ico 0 (2 * Real.pi)) = σ'.real Set.univ := by
      rw [← measureReal_add_measureReal_compl
        (measurableSet_Ico (a := (0 : ℝ)) (b := 2 * Real.pi)) (μ := σ')]
      simp [Measure.real_def, hσ']
    rw [← hσ_ico, ← hI_union]
    have hbi := measureReal_biUnion_finset (μ := σ') (s := (Finset.univ : Finset (Fin n)))
      (fun i _ j _ hij ↦ disjoint_bivariateCells n hij) (fun i _ ↦ hI_meas i)
    simp only [Finset.mem_univ, iUnion_true] at hbi
    dsimp only [I]
    exact hbi.symm
  rw [Real.dist_eq]
  change |∫ s, f s ∂(bivariateDiscretization σ' n) - ∫ s, f s ∂(σ'.map bivariateAngleMap)| < ε
  rw [hdiff_eq]
  calc |∑ i : Fin n, ∫ φ in I i, (h (φ₀ i) - h φ) ∂σ'|
      ≤ ∑ i : Fin n, |∫ φ in I i, (h (φ₀ i) - h φ) ∂σ'| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin n, (ε / (2 * M)) * σ'.real (I i) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        rw [← Real.norm_eq_abs]
        refine norm_setIntegral_le_of_norm_le_const (measure_lt_top σ' (I i)) fun φ hφ ↦ ?_
        rw [Real.norm_eq_abs]
        have hdist : dist (φ₀ i) φ < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hφ.1), neg_sub]
          have hgap : φ - φ₀ i < 2 * Real.pi / n := by
            dsimp only [φ₀]
            have hhi : φ < 2 * Real.pi * ((i : ℝ) + 1) / n := hφ.2
            linarith [show 2 * Real.pi * ((i : ℝ) + 1) / n - 2 * Real.pi * (i : ℝ) / n =
              2 * Real.pi / n by ring]
          exact hgap.trans hwidth
        exact (hδ (φ₀ i) (hφ₀_mem i) φ (hI_sub i hφ) hdist).le
    _ = (ε / (2 * M)) * ∑ i : Fin n, σ'.real (I i) := (Finset.mul_sum _ _ _).symm
    _ = (ε / (2 * M)) * σ'.real Set.univ := by rw [hσ_sum]
    _ < (ε / (2 * M)) * M := by
        refine mul_lt_mul_of_pos_left (lt_add_one _) (by positivity)
    _ = ε / 2 := by field_simp [hM_pos.ne']
    _ < ε := half_lt_self hε

/-- The pushforward of any measure on $\mathbb{R}$ by `bivariateAngleMap` is supported on
`unitSphere 2`. -/
theorem map_bivariateAngleMap_unitSphere (σ' : Measure ℝ) :
    (σ'.map bivariateAngleMap) (unitSphere 2)ᶜ = 0 := by
  rw [Measure.map_apply measurable_bivariateAngleMap (measurableSet_unitSphere 2).compl]
  have hemp : bivariateAngleMap ⁻¹' (unitSphere 2)ᶜ = ∅ := by
    ext φ
    simp [bivariateAngleMap_mem_unitSphere φ]
  rw [hemp, measure_empty]

/-- Weak convergence of `alphaStarLaw 1 (bivariateDiscretization σ' (k + 1)) _ 0` to
`alphaStarLaw 1 (σ'.map bivariateAngleMap) _ 0` in `ProbabilityMeasure (Vec 2)`. -/
theorem tendsto_alphaStarLaw_bivariateDiscretization {σ' : Measure ℝ} [IsFiniteMeasure σ']
    (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) :
    Tendsto (β := ProbabilityMeasure (Vec 2))
      (fun k ↦ ⟨alphaStarLaw 1 (bivariateDiscretization σ' (k + 1))
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere
          (bivariateDiscretization_unitSphere σ' (k + 1))) 0,
        inferInstance⟩)
      atTop
      (𝓝 ⟨alphaStarLaw 1 (σ'.map bivariateAngleMap)
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere
          (map_bivariateAngleMap_unitSphere σ')) 0,
        inferInstance⟩) :=
  tendsto_alphaStarLaw_of_tendsto_finiteMeasure (tendsto_bivariateDiscretization hσ')
    (fun k ↦ bivariateDiscretization_unitSphere σ' (k + 1)) (map_bivariateAngleMap_unitSphere σ')

/-- Convergence in distribution of `alphaStarLaw 1 (bivariateDiscretization σ' (k + 1)) _ 0` to
`alphaStarLaw 1 (σ'.map bivariateAngleMap) _ 0`. -/
theorem tendstoInDistribution_alphaStarLaw_bivariateDiscretization {σ' : Measure ℝ}
    [IsFiniteMeasure σ'] (hσ' : σ' (Ico 0 (2 * Real.pi))ᶜ = 0) :
    TendstoInDistribution (fun _ ↦ (id : Vec 2 → Vec 2)) atTop id
      (fun k ↦ alphaStarLaw 1 (bivariateDiscretization σ' (k + 1))
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere
          (bivariateDiscretization_unitSphere σ' (k + 1))) 0)
      (alphaStarLaw 1 (σ'.map bivariateAngleMap)
        (hasFiniteVarLevyMeasure_bdlmMeasure_one_of_unitSphere
          (map_bivariateAngleMap_unitSphere σ')) 0) :=
  tendstoInDistribution_alphaStarLaw_of_tendsto_finiteMeasure
    (tendsto_bivariateDiscretization hσ')
    (fun k ↦ bivariateDiscretization_unitSphere σ' (k + 1)) (map_bivariateAngleMap_unitSphere σ')

/-! ### 5. Section 5 Spectral Models and Moment Error Metric -/

/-- The angular measure with density `betaAngularDensity α β` on $[0, 2\pi)$ equals the
pushforward of `ProbabilityTheory.betaMeasure α β` under $t \mapsto 2\pi t$. -/
theorem betaAngularMeasure_eq_map_betaMeasure (α β : ℝ) :
    (volume.withDensity fun x ↦ ENNReal.ofReal (betaAngularDensity α β x)) =
      (ProbabilityTheory.betaMeasure α β).map (fun t ↦ 2 * Real.pi * t) := by
  have h2pi_pos : 0 < 2 * Real.pi := mul_pos zero_lt_two Real.pi_pos
  let φ : ℝ → ℝ := fun t ↦ 2 * Real.pi * t
  have hφ_meas : Measurable φ := measurable_const.mul measurable_id
  have hmap_vol : Measure.map φ volume = ENNReal.ofReal (2 * Real.pi)⁻¹ • volume := by
    have hv := Real.map_volume_mul_left (a := 2 * Real.pi) h2pi_pos.ne'
    simpa only [φ, abs_inv, abs_of_pos h2pi_pos] using hv
  have heq_map : (ProbabilityTheory.betaMeasure α β).map φ =
      volume.withDensity fun x ↦ ENNReal.ofReal ((2 * Real.pi)⁻¹ *
        ProbabilityTheory.betaPDFReal α β (x / (2 * Real.pi))) := by
    rw [TauCeti.Probability.betaMeasure_eq_withDensity_ofReal]
    ext B hB
    rw [Measure.map_apply hφ_meas hB, withDensity_apply _ (hφ_meas hB),
      withDensity_apply _ hB, ← lintegral_indicator (hφ_meas hB), ← lintegral_indicator hB]
    have hind : (fun t : ℝ ↦ (φ ⁻¹' B).indicator
        (fun t ↦ ENNReal.ofReal (ProbabilityTheory.betaPDFReal α β t)) t) =
        fun t ↦ B.indicator (fun x ↦
          ENNReal.ofReal (ProbabilityTheory.betaPDFReal α β (x / (2 * Real.pi)))) (φ t) := by
      ext t
      by_cases ht : φ t ∈ B
      · have ht' : t ∈ φ ⁻¹' B := ht
        rw [Set.indicator_of_mem ht', Set.indicator_of_mem ht]
        simp only [φ, mul_div_cancel_left₀ t h2pi_pos.ne']
      · have ht' : t ∉ φ ⁻¹' B := ht
        rw [Set.indicator_of_notMem ht', Set.indicator_of_notMem ht]
    rw [hind, ← lintegral_map _ hφ_meas]
    · rw [hmap_vol, lintegral_smul_measure, smul_eq_mul, ← lintegral_const_mul _ _]
      · refine lintegral_congr fun x ↦ ?_
        by_cases hx : x ∈ B
        · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx,
            ← ENNReal.ofReal_mul (inv_nonneg.mpr h2pi_pos.le)]
        · simp [hx]
      · exact (ENNReal.measurable_ofReal.comp
          ((ProbabilityTheory.measurable_betaPDFReal α β).comp
            (measurable_id.div_const (2 * Real.pi)))).indicator hB
    · exact (ENNReal.measurable_ofReal.comp
        ((ProbabilityTheory.measurable_betaPDFReal α β).comp
          (measurable_id.div_const (2 * Real.pi)))).indicator hB
  rw [heq_map]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne (2 * Real.pi)]
    with x hx0 hx2pi
  congr 1
  rw [betaAngularDensity_def, ProbabilityTheory.betaPDFReal]
  by_cases hmem : x ∈ Ioo (0 : ℝ) (2 * Real.pi)
  · have hx_pos : 0 < x := hmem.1
    have hx_lt : x < 2 * Real.pi := hmem.2
    have ht_pos : 0 < x / (2 * Real.pi) := div_pos hx_pos h2pi_pos
    have ht_lt : x / (2 * Real.pi) < 1 := (div_lt_one h2pi_pos).mpr hx_lt
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hx_pos.le, hx_lt⟩ h),
      ite_eq_left_iff.mpr (fun h ↦ absurd ⟨ht_pos, ht_lt⟩ h)]
    have h1_sub : 1 - x / (2 * Real.pi) = (2 * Real.pi - x) / (2 * Real.pi) := by
      field_simp [h2pi_pos.ne']
    rw [h1_sub, Real.div_rpow hx_pos.le h2pi_pos.le,
      Real.div_rpow (sub_pos.mpr hx_lt).le h2pi_pos.le]
    have hp1 : (2 * Real.pi) ^ (1 - α - β) =
        (2 * Real.pi)⁻¹ * ((2 * Real.pi) ^ (α - 1))⁻¹ * ((2 * Real.pi) ^ (β - 1))⁻¹ := by
      rw [← Real.rpow_neg h2pi_pos.le, ← Real.rpow_neg h2pi_pos.le, ← Real.rpow_neg_one,
        ← Real.rpow_add h2pi_pos, ← Real.rpow_add h2pi_pos]
      congr 1
      ring
    rw [hp1]
    ring_nf
  · have hx_n1 : ¬ (0 ≤ x ∧ x < 2 * Real.pi) := by
      rintro ⟨h0, h2⟩
      exact hmem ⟨lt_of_le_of_ne h0 hx0.symm, h2⟩
    have hx_n2 : ¬ (0 < x / (2 * Real.pi) ∧ x / (2 * Real.pi) < 1) := by
      rintro ⟨h0, h2⟩
      rw [lt_div_iff₀ h2pi_pos, zero_mul] at h0
      rw [div_lt_one h2pi_pos] at h2
      exact hmem ⟨h0, h2⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hx_n1),
      ite_eq_right_iff.mpr (fun h ↦ absurd h hx_n2), mul_zero]

/-- **Beta spectral measure as scaled beta pushforward** (`GrabchakZhangArXiv.tex:327-331`):
for $\alpha, \beta \in \mathbb{R}$, `betaSpectralMeasure α β` is the pushforward of
`ProbabilityTheory.betaMeasure α β` under $t \mapsto (\cos(2\pi t), \sin(2\pi t))$. -/
theorem betaSpectralMeasure_eq_map_betaMeasure (α β : ℝ) :
    betaSpectralMeasure α β =
      ((ProbabilityTheory.betaMeasure α β).map (fun t ↦ 2 * Real.pi * t)).map
        bivariateAngleMap := by
  rw [betaSpectralMeasure_def, betaAngularMeasure_eq_map_betaMeasure α β]

/-- `betaSpectralMeasure α β` is a probability measure for $\alpha, \beta > 0$. -/
theorem isProbabilityMeasure_betaSpectralMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsProbabilityMeasure (betaSpectralMeasure α β) := by
  rw [betaSpectralMeasure_eq_map_betaMeasure α β]
  have hprob : IsProbabilityMeasure (ProbabilityTheory.betaMeasure α β) :=
    ProbabilityTheory.isProbabilityMeasureBeta hα hβ
  infer_instance

/-- `betaSpectralMeasure α β` is supported on `unitSphere 2`. -/
theorem betaSpectralMeasure_unitSphere (α β : ℝ) :
    (betaSpectralMeasure α β) (unitSphere 2)ᶜ = 0 := by
  rw [betaSpectralMeasure_def]
  exact map_bivariateAngleMap_unitSphere _

/-- `betaSpectralMeasure α β` is nonzero for $\alpha, \beta > 0$. -/
theorem betaSpectralMeasure_ne_zero {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    betaSpectralMeasure α β ≠ 0 := by
  have hprob : IsProbabilityMeasure (betaSpectralMeasure α β) :=
    isProbabilityMeasure_betaSpectralMeasure hα hβ
  exact IsProbabilityMeasure.ne_zero (betaSpectralMeasure α β)

/-- `betaSpectralMeasure α β` satisfies `IsFiniteBDLM 1` for $\alpha, \beta > 0$. -/
theorem isFiniteBDLM_betaSpectralMeasure {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    IsFiniteBDLM 1 (betaSpectralMeasure α β) := by
  have hprob : IsProbabilityMeasure (betaSpectralMeasure α β) :=
    isProbabilityMeasure_betaSpectralMeasure hα hβ
  exact isFiniteBDLM_one_of_unitSphere (betaSpectralMeasure_unitSphere α β)

/-- When $\alpha = \beta = 1$, `betaAngularDensity 1 1` reduces to the uniform density
`(2 * Real.pi)⁻¹` on $[0, 2\pi)$ (`GrabchakZhangArXiv.tex:331`). -/
theorem betaAngularDensity_one_one (x : ℝ) :
    betaAngularDensity 1 1 x = if 0 ≤ x ∧ x < 2 * Real.pi then (2 * Real.pi)⁻¹ else 0 := by
  rw [betaAngularDensity_def]
  have hbeta : ProbabilityTheory.beta 1 1 = 1 := by
    rw [ProbabilityTheory.beta, Real.Gamma_one, mul_one, one_add_one_eq_two, Real.Gamma_two,
      div_one]
  rw [hbeta]
  split_ifs with hx
  · simp [sub_self, Real.rpow_zero, Real.rpow_neg_one]
  · rfl

/-- When $\alpha = \beta = 1$, the beta angular measure equals `TauCeti.Probability.uniformMeasure 0
(2 * Real.pi)`. -/
theorem betaAngularMeasure_one_one :
    (volume.withDensity fun x ↦ ENNReal.ofReal (betaAngularDensity 1 1 x)) =
      TauCeti.Probability.uniformMeasure 0 (2 * Real.pi) := by
  rw [TauCeti.Probability.uniformMeasure_eq_withDensity]
  refine withDensity_congr_ae ?_
  filter_upwards [(volume : Measure ℝ).ae_ne 0, (volume : Measure ℝ).ae_ne (2 * Real.pi)]
    with x hx0 hx2pi
  rw [TauCeti.Probability.uniformPDF_eq_ofReal_uniformPDFReal, betaAngularDensity_one_one]
  congr 1
  by_cases hmem : x ∈ Ioo (0 : ℝ) (2 * Real.pi)
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hmem.1.le, hmem.2⟩ h),
      TauCeti.Probability.uniformPDFReal_of_mem ⟨hmem.1, hmem.2.le⟩, sub_zero]
  · have h1 : ¬ (0 ≤ x ∧ x < 2 * Real.pi) := fun ⟨h0, h2⟩ ↦
      hmem ⟨lt_of_le_of_ne h0 hx0.symm, h2⟩
    have h2 : x ∉ Ioc 0 (2 * Real.pi) := fun ⟨h0, h2⟩ ↦
      hmem ⟨h0, lt_of_le_of_ne h2 hx2pi⟩
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h1), TauCeti.Probability.uniformPDFReal_of_notMem h2]

/-- When $\alpha = \beta = 1$, `betaSpectralMeasure 1 1` is the pushforward of the uniform
distribution on $[0, 2\pi)$ under `bivariateAngleMap`. -/
theorem betaSpectralMeasure_one_one :
    betaSpectralMeasure 1 1 =
      (TauCeti.Probability.uniformMeasure 0 (2 * Real.pi)).map bivariateAngleMap := by
  rw [betaSpectralMeasure_def, betaAngularMeasure_one_one]

/-- Every `uniformDiscreteSpectralMeasure r` is a finite measure. -/
instance isFiniteMeasure_uniformDiscreteSpectralMeasure (r : ℕ) :
    IsFiniteMeasure (uniformDiscreteSpectralMeasure r) := by
  rw [uniformDiscreteSpectralMeasure_def]
  exact isFiniteMeasure_discreteSpectralMeasure _ _

/-- `uniformDiscreteSpectralMeasure r` is a probability measure whenever `0 < r`. -/
theorem isProbabilityMeasure_uniformDiscreteSpectralMeasure {r : ℕ} (hr : 0 < r) :
    IsProbabilityMeasure (uniformDiscreteSpectralMeasure r) := by
  refine ⟨?_⟩
  rw [uniformDiscreteSpectralMeasure_def, discreteSpectralMeasure_apply]
  simp only [Measure.dirac_apply' _ MeasurableSet.univ, mem_univ, Set.indicator_of_mem,
    Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg r),
    mul_one_div_cancel hr_pos.ne', ENNReal.ofReal_one]

/-- `uniformDiscreteSpectralMeasure r` is supported on `unitSphere 2`. -/
theorem uniformDiscreteSpectralMeasure_unitSphere (r : ℕ) :
    (uniformDiscreteSpectralMeasure r) (unitSphere 2)ᶜ = 0 := by
  rw [uniformDiscreteSpectralMeasure_def]
  exact discreteSpectralMeasure_unitSphere _ fun _ ↦ bivariateAngleMap_mem_unitSphere _

/-- `uniformDiscreteSpectralMeasure r` is nonzero whenever `0 < r`. -/
theorem uniformDiscreteSpectralMeasure_ne_zero {r : ℕ} (hr : 0 < r) :
    uniformDiscreteSpectralMeasure r ≠ 0 := by
  have hprob : IsProbabilityMeasure (uniformDiscreteSpectralMeasure r) :=
    isProbabilityMeasure_uniformDiscreteSpectralMeasure hr
  exact IsProbabilityMeasure.ne_zero (uniformDiscreteSpectralMeasure r)

/-- `uniformDiscreteSpectralMeasure r` satisfies `IsFiniteBDLM 1`. -/
theorem isFiniteBDLM_uniformDiscreteSpectralMeasure (r : ℕ) :
    IsFiniteBDLM 1 (uniformDiscreteSpectralMeasure r) :=
  isFiniteBDLM_one_of_unitSphere (uniformDiscreteSpectralMeasure_unitSphere r)

/-- Bochner integral against `uniformDiscreteSpectralMeasure r`
(`GrabchakZhangArXiv.tex:352`). -/
theorem integral_uniformDiscreteSpectralMeasure {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (r : ℕ) (f : Vec 2 → E) :
    ∫ s, f s ∂(uniformDiscreteSpectralMeasure r) =
      (r : ℝ)⁻¹ • ∑ i : Fin r, f (bivariateAngleMap (2 * Real.pi * (i : ℝ) / r)) := by
  rw [uniformDiscreteSpectralMeasure_def,
    integral_discreteSpectralMeasure (fun _ ↦ by positivity), Finset.smul_sum]
  simp only [one_div]

/-- Nonnegativity of `momentTotalError`. -/
theorem momentTotalError_nonneg (xbar1 xbar2 s1sq s2sq s12 m1 m2 σ1sq σ2sq σ12 : ℝ) :
    0 ≤ momentTotalError xbar1 xbar2 s1sq s2sq s12 m1 m2 σ1sq σ2sq σ12 := by
  rw [momentTotalError_def]
  exact Real.sqrt_nonneg _

/-- Vanishing characterization of `momentTotalError`: the total error vanishes if and only if
every empirical moment matches its theoretical counterpart. -/
theorem momentTotalError_eq_zero_iff (xbar1 xbar2 s1sq s2sq s12 m1 m2 σ1sq σ2sq σ12 : ℝ) :
    momentTotalError xbar1 xbar2 s1sq s2sq s12 m1 m2 σ1sq σ2sq σ12 = 0 ↔
      xbar1 = m1 ∧ xbar2 = m2 ∧ s1sq = σ1sq ∧ s2sq = σ2sq ∧ s12 = σ12 := by
  rw [momentTotalError_def, Real.sqrt_eq_zero (by positivity)]
  constructor
  · intro h
    have h1 : (xbar1 - m1) ^ 2 = 0 := by
      nlinarith [sq_nonneg (xbar1 - m1), sq_nonneg (xbar2 - m2), sq_nonneg (s1sq - σ1sq),
        sq_nonneg (s2sq - σ2sq), sq_nonneg (s12 - σ12)]
    have h2 : (xbar2 - m2) ^ 2 = 0 := by
      nlinarith [sq_nonneg (xbar1 - m1), sq_nonneg (xbar2 - m2), sq_nonneg (s1sq - σ1sq),
        sq_nonneg (s2sq - σ2sq), sq_nonneg (s12 - σ12)]
    have h3 : (s1sq - σ1sq) ^ 2 = 0 := by
      nlinarith [sq_nonneg (xbar1 - m1), sq_nonneg (xbar2 - m2), sq_nonneg (s1sq - σ1sq),
        sq_nonneg (s2sq - σ2sq), sq_nonneg (s12 - σ12)]
    have h4 : (s2sq - σ2sq) ^ 2 = 0 := by
      nlinarith [sq_nonneg (xbar1 - m1), sq_nonneg (xbar2 - m2), sq_nonneg (s1sq - σ1sq),
        sq_nonneg (s2sq - σ2sq), sq_nonneg (s12 - σ12)]
    have h5 : (s12 - σ12) ^ 2 = 0 := by
      nlinarith [sq_nonneg (xbar1 - m1), sq_nonneg (xbar2 - m2), sq_nonneg (s1sq - σ1sq),
        sq_nonneg (s2sq - σ2sq), sq_nonneg (s12 - σ12)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2),
      sub_eq_zero.mp (sq_eq_zero_iff.mp h3), sub_eq_zero.mp (sq_eq_zero_iff.mp h4),
      sub_eq_zero.mp (sq_eq_zero_iff.mp h5)⟩
  · rintro ⟨rfl, rfl, rfl, rfl, rfl⟩
    norm_num

end

end Papers.arxiv_2305_18634
