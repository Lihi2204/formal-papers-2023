module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaxin Geng, Heping Wang, "On the power of
   standard information for tractability for $L_\infty$ approximation of periodic functions in
   the worst case setting", arXiv:2304.14748, https://arxiv.org/abs/2304.14748. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14748.Defs
public import Papers.arxiv_2304_14748.TractabilityDefs
public import Papers.arxiv_2304_14748.PeriodicApprox
public import Papers.arxiv_2304_14748.AverageCaseGaussian
public import Papers.arxiv_2304_14748.AverageCaseCubeSpectral
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import PaperLib.Probability.Distributions.HilbertGaussian

import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import PaperLib.Probability.StochasticProcess.ContinuousGaussianMoments
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily

/-!
# Average-Case $L_2$ Approximation Equivalence on $C([0,1]^d, \mathbb{R})$ (Section 5)

Formalizes the average-case $L_2$ equivalence claim from Section 5 of Geng and Wang
(`arXiv:2304.14748v1`, `main.tex:1278-1344`): equipping the space $C([0,1]^d, \mathbb{R})$ of
continuous real-valued functions on $[0,1]^d$ with the centered Gaussian Borel probability measure
$\mu_d$ whose covariance kernel is $K_d^\omega(\mathbf{x}, \mathbf{y}) =
\sum_{\mathbf{h} \in \mathbb{Z}^d} \omega(\mathbf{h})^{-2} \cos(2\pi \mathbf{h} \cdot
(\mathbf{x} - \mathbf{y}))$, and approximating $\tilde I_d : C([0,1]^d, \mathbb{R}) \to
L_2([0,1]^d, \mathbb{R})$ by algorithms using $n$ continuous linear functionals on
$C([0,1]^d, \mathbb{R})$, the $n$-th minimal average-case error satisfies
$$e^{\mathrm{avg}}(n, \tilde I_d)
  = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}
  = e(n, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}).$$

Both `_of_measure` theorems (valid for *any* centered Gaussian Borel probability measure $\mu$ on
$C([0,1]^d, \mathbb{R})$ with covariance kernel $K_d^\omega$) and concrete theorems specialized to
the constructed canonical measure `periodicGaussianMeasure` (under symmetry $\omega(-\mathbf{h}) =
\omega(\mathbf{h})$ and Hölder increment summability, which holds for both Korobov weight families
in Subsections 5.1–5.2) are provided.

## Main declarations

* `Papers.arxiv_2304_14748.periodicGaussianMeasure`: unique centered Gaussian Borel probability
  measure $\mu_d$ on $C([0,1]^d, \mathbb{R})$ with covariance kernel `periodicRealKernelOnCube`.
* `Papers.arxiv_2304_14748.avgCase_cov_kernel_eigenpair`,
  `Papers.arxiv_2304_14748.avgCase_cov_kernel_eigenpair_of_measure`: spectral eigenpairs and trace
  of the $L_2([0,1]^d, \mathbb{R})$ pushforward covariance operator.
* `Papers.arxiv_2304_14748.avgCaseErr`, `eMinAvgCaseErrSq`, `minAvgCaseErr`,
  `avgInitialErr`, `avgInfoComplexity`: average-case error and information complexity for
  $\tilde I_d : C([0,1]^d, \mathbb{R}) \to L_2([0,1]^d, \mathbb{R})$.
* `Papers.arxiv_2304_14748.avgCase_initialErr_eq`, `avgCase_minErr_eq_sqrt_tail`,
  `avgCase_minErr_eq_worstCase_all`, `avgCase_infoComplexity_eq`,
  `avgCase_tractability_iff_worstCase_all`: exact equality of initial errors, minimal errors,
  information complexity, all twelve tractability notions, and all four tractability exponents
  between average-case $L_2$ approximation and worst-case $\Lambda^{\mathrm{all}}$.

## Source correspondence

From `main.tex` (`arXiv:2304.14748v1`, Section 5, `main.tex:1278-1344`):
* `periodicGaussianMeasure`, `avgCase_cov_kernel_eigenpair`, `avgCaseErr`, `eMinAvgCaseErrSq`,
  `minAvgCaseErr`, `avgInitialErr`, `avgInfoComplexity`, `avgCase_initialErr_eq`,
  `avgCase_minErr_eq_sqrt_tail`, `avgCase_minErr_eq_worstCase_all`, `avgCase_infoComplexity_eq`,
  `avgCase_tractability_iff_worstCase_all`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ProbabilityTheory

namespace Papers.arxiv_2304_14748

/-! ### 1. Centered Periodic Gaussian Measure on $C([0,1]^d, \mathbb{R})$ -/

section GaussianMeasureCube

private noncomputable abbrev L2Cube (d : ℕ) :=
  Lp ℝ 2 (volume : Measure (UnitCube d))

private noncomputable def cubeEmbedL2 (d : ℕ) : C(UnitCube d, ℝ) →L[ℝ] L2Cube d :=
  ContinuousMap.toLp (E := ℝ) 2 volume ℝ

/-- Unique centered Gaussian Borel probability measure $\mu_d$ on $C([0,1]^d, \mathbb{R})$ with
covariance kernel $K_d^\omega(\mathbf{x}, \mathbf{y}) = \sum_{\mathbf{h} \in \mathbb{Z}^d}
\omega(\mathbf{h})^{-2} \cos(2\pi \mathbf{h} \cdot (\mathbf{x} - \mathbf{y}))$, constructed under
Hölder increment summability. -/
noncomputable def periodicGaussianMeasure (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    Measure C(UnitCube d, ℝ) :=
  Classical.choose (exists_periodicGaussianMeasure d ω hω_reg)

/-- `periodicGaussianMeasure` is a Borel probability measure on $C([0,1]^d, \mathbb{R})$. -/
scoped instance periodicGaussianMeasure_isProbability (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    IsProbabilityMeasure (periodicGaussianMeasure d ω hω_reg) :=
  (Classical.choose_spec (exists_periodicGaussianMeasure d ω hω_reg)).1

/-- Coordinate evaluations under `periodicGaussianMeasure` form a centered Gaussian process with
covariance kernel `periodicRealKernelOnCube d ω`. -/
theorem periodicGaussianMeasure_isMeanCovGaussianProcess (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω)
      (periodicGaussianMeasure d ω hω_reg) :=
  (Classical.choose_spec (exists_periodicGaussianMeasure d ω hω_reg)).2

/-- `periodicGaussianMeasure` is Banach-space `IsGaussian` on $C([0,1]^d, \mathbb{R})$. -/
theorem periodicGaussianMeasure_isGaussian (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    ProbabilityTheory.IsGaussian (periodicGaussianMeasure d ω hω_reg) :=
  isGaussian_of_isMeanCovGaussianProcess
    (periodicGaussianMeasure_isMeanCovGaussianProcess d ω hω_reg)

/-- Any centered continuous-path Gaussian measure on $C([0,1]^d, \mathbb{R})$ with covariance
kernel `periodicRealKernelOnCube d ω` equals `periodicGaussianMeasure d ω hω_reg`. -/
theorem periodicGaussianMeasure_eq_of_isMeanCovGaussianProcess (d : ℕ) (ω : (Fin d → ℤ) → ℝ)
    [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ))
    {μ : Measure C(UnitCube d, ℝ)}
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) :
    μ = periodicGaussianMeasure d ω hω_reg :=
  periodicGaussianMeasure_unique d ω hμ
    (periodicGaussianMeasure_isMeanCovGaussianProcess d ω hω_reg)

/-- **Pushforward covariance kernel eigenpair and trace identity** for any centered Gaussian Borel
probability measure $\mu$ on $C([0,1]^d, \mathbb{R})$ with covariance kernel $K_d^\omega$. -/
theorem avgCase_cov_kernel_eigenpair_of_measure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) :
    let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := borel _
    have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := ⟨rfl⟩
    let ι : C(UnitCube d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (UnitCube d)) :=
      ContinuousMap.toLp 2 volume ℝ
    let ν := μ.map ι
    let eb := periodicRealCubeBasis d hd ω
    ProbabilityTheory.IsGaussian μ ∧
      ProbabilityTheory.IsGaussian ν ∧
      ν[id] = 0 ∧
      (∀ k : ℕ,
        ProbabilityTheory.centeredCovarianceOperator ν (eb k) =
          periodicEigenvalue d hd ω k • eb k) ∧
      (∫ z : Lp ℝ 2 (volume : Measure (UnitCube d)), ‖z‖ ^ 2 ∂ν) =
        ∑' k : ℕ, periodicEigenvalue d hd ω k ∧
      (∀ φ ψ : Lp ℝ 2 (volume : Measure (UnitCube d)),
        (∫ f : C(UnitCube d, ℝ), ⟪φ, ι f⟫_ℝ * ⟪ψ, ι f⟫_ℝ ∂μ) =
          ∑' k : ℕ, periodicEigenvalue d hd ω k * ⟪eb k, φ⟫_ℝ * ⟪eb k, ψ⟫_ℝ) :=
  centeredCovarianceOperator_cube_pushforward d hd ω hω_sym hμ

/-- **Covariance kernel eigenpair, trace, and bilinear covariance identity** for
`periodicGaussianMeasure d ω hω_reg` pushed forward to $L_2([0,1]^d, \mathbb{R})$. -/
theorem avgCase_cov_kernel_eigenpair (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := borel _
    have : BorelSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := ⟨rfl⟩
    let μ := periodicGaussianMeasure d ω hω_reg
    let ι : C(UnitCube d, ℝ) →L[ℝ] Lp ℝ 2 (volume : Measure (UnitCube d)) :=
      ContinuousMap.toLp 2 volume ℝ
    let ν := μ.map ι
    let eb := periodicRealCubeBasis d hd ω
    ProbabilityTheory.IsGaussian μ ∧
      ProbabilityTheory.IsGaussian ν ∧
      ν[id] = 0 ∧
      (∀ k : ℕ,
        ProbabilityTheory.centeredCovarianceOperator ν (eb k) =
          periodicEigenvalue d hd ω k • eb k) ∧
      (∫ z : Lp ℝ 2 (volume : Measure (UnitCube d)), ‖z‖ ^ 2 ∂ν) =
        ∑' k : ℕ, periodicEigenvalue d hd ω k ∧
      (∀ φ ψ : Lp ℝ 2 (volume : Measure (UnitCube d)),
        (∫ f : C(UnitCube d, ℝ), ⟪φ, ι f⟫_ℝ * ⟪ψ, ι f⟫_ℝ ∂μ) =
          ∑' k : ℕ, periodicEigenvalue d hd ω k * ⟪eb k, φ⟫_ℝ * ⟪eb k, ψ⟫_ℝ) :=
  avgCase_cov_kernel_eigenpair_of_measure d hd ω hω_sym
    (periodicGaussianMeasure_isMeanCovGaussianProcess d ω hω_reg)

end GaussianMeasureCube

/-! ### 2. Average-Case Error Definitions and Initial Error on $C([0,1]^d, \mathbb{R})$ -/

section AvgCaseDefs

/-- Average-case $L_2$ approximation error
$e^{\mathrm{avg}}(A) = (\int_{C([0,1]^d, \mathbb{R})} \|\tilde I_d(f) - A(f)\|_{L_2([0,1]^d)}^2
\, \mathrm{d}\mu(f))^{1/2}$ of an algorithm $A : C([0,1]^d, \mathbb{R}) \to
L_2([0,1]^d, \mathbb{R})$. -/
noncomputable def avgCaseErr (d : ℕ) (μ : Measure C(UnitCube d, ℝ))
    (A : C(UnitCube d, ℝ) → Lp ℝ 2 (volume : Measure (UnitCube d))) : ℝ :=
  Real.sqrt (∫⁻ f : C(UnitCube d, ℝ),
    ‖ContinuousMap.toLp (E := ℝ) 2 volume ℝ f - A f‖ₑ ^ 2 ∂μ).toReal

/-- Extended squared $n$-th minimal average-case error $e^{\mathrm{avg}}(n, \tilde I_d)^2$ in
`ℝ≥0∞`, minimizing over all $n$ continuous linear functionals $L_i \in C([0,1]^d, \mathbb{R})^*$
and measurable recovery maps $\varphi : \mathbb{R}^n \to L_2([0,1]^d, \mathbb{R})$. -/
noncomputable def eMinAvgCaseErrSq (d : ℕ) (μ : Measure C(UnitCube d, ℝ)) (n : ℕ) : ℝ≥0∞ :=
  let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := borel _
  ⨅ (L : Fin n → StrongDual ℝ C(UnitCube d, ℝ))
    (φ : (Fin n → ℝ) → Lp ℝ 2 (volume : Measure (UnitCube d)))
    (_ : Measurable φ),
    ∫⁻ f : C(UnitCube d, ℝ),
      ‖ContinuousMap.toLp (E := ℝ) 2 volume ℝ f - φ fun i ↦ L i f‖ₑ ^ 2 ∂μ

/-- $n$-th minimal average-case $L_2$ error $e^{\mathrm{avg}}(n, \tilde I_d)$. -/
noncomputable def minAvgCaseErr (d : ℕ) (μ : Measure C(UnitCube d, ℝ)) (n : ℕ) : ℝ :=
  Real.sqrt (eMinAvgCaseErrSq d μ n).toReal

/-- Average-case initial error $e^{\mathrm{avg}}(0, \tilde I_d) := e^{\mathrm{avg}}(0)$. -/
noncomputable def avgInitialErr (d : ℕ) (μ : Measure C(UnitCube d, ℝ)) : ℝ :=
  avgCaseErr d μ 0

/-- Average-case information complexity $n^{\mathrm{avg}, \star}(\varepsilon, \tilde I_d)$ for
error criterion `star : ErrorCriterion`. -/
noncomputable def avgInfoComplexity (d : ℕ) (μ : Measure C(UnitCube d, ℝ))
    (star : ErrorCriterion) (ε : ℝ) : ℕ :=
  infoComplexity (minAvgCaseErr d μ) star (avgInitialErr d μ) ε

/-- Definitional unfolding of `avgCaseErr`. -/
theorem avgCaseErr_def (d : ℕ) (μ : Measure C(UnitCube d, ℝ))
    (A : C(UnitCube d, ℝ) → Lp ℝ 2 (volume : Measure (UnitCube d))) :
    avgCaseErr d μ A =
      Real.sqrt (∫⁻ f : C(UnitCube d, ℝ),
        ‖ContinuousMap.toLp (E := ℝ) 2 volume ℝ f - A f‖ₑ ^ 2 ∂μ).toReal := by rfl

/-- Definitional unfolding of `eMinAvgCaseErrSq`. -/
theorem eMinAvgCaseErrSq_def (d : ℕ) (μ : Measure C(UnitCube d, ℝ)) (n : ℕ) :
    eMinAvgCaseErrSq d μ n =
      let _ : MeasurableSpace (Lp ℝ 2 (volume : Measure (UnitCube d))) := borel _
      ⨅ (L : Fin n → StrongDual ℝ C(UnitCube d, ℝ))
        (φ : (Fin n → ℝ) → Lp ℝ 2 (volume : Measure (UnitCube d)))
        (_ : Measurable φ),
        ∫⁻ f : C(UnitCube d, ℝ),
          ‖ContinuousMap.toLp (E := ℝ) 2 volume ℝ f - φ fun i ↦ L i f‖ₑ ^ 2 ∂μ := by rfl

/-- Definitional unfolding of `minAvgCaseErr`. -/
theorem minAvgCaseErr_def (d : ℕ) (μ : Measure C(UnitCube d, ℝ)) (n : ℕ) :
    minAvgCaseErr d μ n = Real.sqrt (eMinAvgCaseErrSq d μ n).toReal := by rfl

/-- Definitional unfolding of `avgInitialErr`. -/
theorem avgInitialErr_def (d : ℕ) (μ : Measure C(UnitCube d, ℝ)) :
    avgInitialErr d μ = avgCaseErr d μ 0 := by rfl

/-- Definitional unfolding of `avgInfoComplexity`. -/
theorem avgInfoComplexity_def (d : ℕ) (μ : Measure C(UnitCube d, ℝ))
    (star : ErrorCriterion) (ε : ℝ) :
    avgInfoComplexity d μ star ε =
      infoComplexity (minAvgCaseErr d μ) star (avgInitialErr d μ) ε := by rfl

private lemma integral_norm_sq_cube_pushforward (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) :
    (∫ f : C(UnitCube d, ℝ), ‖cubeEmbedL2 d f‖ ^ 2 ∂μ) =
      ∑' k : ℕ, periodicEigenvalue d hd ω k := by
  let _ : MeasurableSpace (L2Cube d) := borel (L2Cube d)
  have : BorelSpace (L2Cube d) := ⟨rfl⟩
  obtain ⟨_, _, _, _, htr, _⟩ := avgCase_cov_kernel_eigenpair_of_measure d hd ω hω_sym hμ
  rw [← htr]
  exact (integral_map (cubeEmbedL2 d).continuous.aemeasurable
    (continuous_norm.pow 2).aestronglyMeasurable).symm

/-- **Exact initial error equality** for any centered Gaussian measure $\mu$ on
$C([0,1]^d, \mathbb{R})$ with covariance kernel $K_d^\omega$:
$e^{\mathrm{avg}}(0, \tilde I_d) = e(0, \mathrm{APP}_{\infty, d})$. -/
theorem avgCase_initialErr_eq_of_measure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) :
    avgInitialErr d μ = initialErr ℂ (periodicEmbeddingInfty d ω) := by
  have hint : Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖cubeEmbedL2 d f‖ ^ 2) μ := by
    have hmem : MemLp (id : C(UnitCube d, ℝ) → C(UnitCube d, ℝ)) 2 μ :=
      hμ.isGaussianProcess.memLp_continuousMap (f := id) (by simp)
    exact ((cubeEmbedL2 d).comp_memLp' hmem).integrable_norm_pow (by norm_num)
  have h_enn : (∫⁻ f : C(UnitCube d, ℝ), ‖cubeEmbedL2 d f‖ₑ ^ 2 ∂μ) =
      ENNReal.ofReal (∫ f : C(UnitCube d, ℝ), ‖cubeEmbedL2 d f‖ ^ 2 ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ ↦ sq_nonneg _)]
    refine lintegral_congr fun f ↦ ?_
    simp [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  have h0 : (∫⁻ f : C(UnitCube d, ℝ),
      ‖ContinuousMap.toLp (E := ℝ) 2 volume ℝ f - (0 : C(UnitCube d, ℝ) → L2Cube d) f‖ₑ ^ 2 ∂μ) =
      ∫⁻ f : C(UnitCube d, ℝ), ‖cubeEmbedL2 d f‖ₑ ^ 2 ∂μ := by
    refine lintegral_congr fun f ↦ ?_
    simp [cubeEmbedL2]
  rw [avgInitialErr, avgCaseErr, h0, h_enn,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
    integral_norm_sq_cube_pushforward d hd ω hω_sym hμ, tsum_periodicEigenvalue,
    initialErr_periodicEmbeddingInfty d hd ω]

/-- **Exact initial error equality**: $e^{\mathrm{avg}}(0, \tilde I_d) =
e(0, \mathrm{APP}_{\infty, d})$. -/
theorem avgCase_initialErr_eq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    avgInitialErr d (periodicGaussianMeasure d ω hω_reg) =
      initialErr ℂ (periodicEmbeddingInfty d ω) :=
  avgCase_initialErr_eq_of_measure d hd ω hω_sym
    (periodicGaussianMeasure_isMeanCovGaussianProcess d ω hω_reg)

end AvgCaseDefs

/-! ### 3. Minimal Average-Case Error Equals Worst-Case Error for $\Lambda^{\mathrm{all}}$ -/

section MinAvgErr

private lemma integral_norm_sq_inner_cube_eq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ)
    (w : L2Cube d) :
    (∫ f : C(UnitCube d, ℝ), ⟪w, cubeEmbedL2 d f⟫_ℝ ^ 2 ∂μ) =
      ∑' k : ℕ, periodicEigenvalue d hd ω k * ⟪periodicRealCubeBasis d hd ω k, w⟫_ℝ ^ 2 := by
  let _ : MeasurableSpace (L2Cube d) := borel (L2Cube d)
  have : BorelSpace (L2Cube d) := ⟨rfl⟩
  obtain ⟨_, _, _, _, _, hcov⟩ := avgCase_cov_kernel_eigenpair_of_measure d hd ω hω_sym hμ
  simpa only [cubeEmbedL2, sq, mul_assoc] using hcov w w

private lemma sum_range_add_tsum_tail (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)] (n : ℕ) :
    (∑ k ∈ Finset.range n, periodicEigenvalue d hd ω k) +
      (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) =
      ∑' k : ℕ, periodicEigenvalue d hd ω k := by
  have hsplit := (summable_periodicEigenvalue d hd ω).sum_add_tsum_nat_add n
  have hshift : (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) =
      ∑' k : ℕ, periodicEigenvalue d hd ω (k + n) := by
    have hinj : (∑' k : ℕ, if n ≤ k + n then periodicEigenvalue d hd ω (k + n) else 0) =
        ∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0 :=
      (add_left_injective n).tsum_eq
        (f := fun k ↦ if n ≤ k then periodicEigenvalue d hd ω k else 0) fun k hk ↦ by
          rw [Function.mem_support] at hk
          have hnk : n ≤ k := by by_contra h; exact hk (ite_eq_right h)
          exact ⟨k - n, Nat.sub_add_cancel hnk⟩
    rw [← hinj]
    exact tsum_congr fun k ↦ ite_eq_left (Nat.le_add_left n k)
  linarith

private lemma eMinAvgCaseErrSq_le_of_measure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) (n : ℕ) :
    eMinAvgCaseErrSq d μ n ≤
      ENNReal.ofReal (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) := by
  let _ : MeasurableSpace (L2Cube d) := borel (L2Cube d)
  have : BorelSpace (L2Cube d) := ⟨rfl⟩
  let ι : C(UnitCube d, ℝ) →L[ℝ] L2Cube d := cubeEmbedL2 d
  let eb := periodicRealCubeBasis d hd ω
  let lam := periodicEigenvalue d hd ω
  let L : Fin n → StrongDual ℝ C(UnitCube d, ℝ) := fun i ↦ (innerSL ℝ (eb i.1)).comp ι
  let φ : (Fin n → ℝ) → L2Cube d := fun y ↦ ∑ i : Fin n, y i • eb i.1
  have φ_cont : Continuous φ := continuous_finsetSum Finset.univ fun i _ ↦
    (continuous_apply i).smul continuous_const
  have hφ : Measurable φ := φ_cont.measurable
  refine (iInf₂_le_of_le L φ (iInf_le _ hφ)).trans ?_
  have hpt (f : C(UnitCube d, ℝ)) :
      ‖ι f - φ fun i ↦ L i f‖ ^ 2 = ‖ι f‖ ^ 2 - ∑ i : Fin n, ⟪eb i.1, ι f⟫_ℝ ^ 2 := by
    let p := φ fun i ↦ L i f
    have horth : ⟪p, ι f - p⟫_ℝ = 0 := by
      simp only [p, φ, sum_inner]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [inner_smul_left, inner_sub_right]
      have hip : ⟪eb i.1, p⟫_ℝ = ⟪eb i.1, ι f⟫_ℝ := by
        simp only [p, φ, inner_sum]
        rw [Finset.sum_eq_single i (fun j _ hji ↦ by
          rw [inner_smul_right, eb.orthonormal.2 (Fin.val_ne_of_ne hji.symm), mul_zero])
          (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
        rw [inner_smul_right, real_inner_self_eq_norm_sq, eb.orthonormal.1 i.1]
        simp [L]
      rw [hip, sub_self, mul_zero]
    have hp_sq : ‖p‖ ^ 2 = ∑ i : Fin n, ‖L i f • eb i.1‖ ^ 2 := by
      have hpw : Pairwise fun i j : Fin n ↦ ⟪L i f • eb i.1, L j f • eb j.1⟫_ℝ = 0 :=
        fun i j hij ↦ by
          dsimp only
          rw [inner_smul_left, inner_smul_right, eb.orthonormal.2 (Fin.val_ne_of_ne hij)]
          simp
      exact TauCeti.norm_sum_sq_eq_sum_norm_sq_of_pairwise_inner_eq_zero (hpw.set_pairwise _)
    have hp_sq' : ‖p‖ ^ 2 = ∑ i : Fin n, ⟪eb i.1, ι f⟫_ℝ ^ 2 := by
      rw [hp_sq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [norm_smul, eb.orthonormal.1 i.1, mul_one, Real.norm_eq_abs, sq_abs]
      rfl
    have hpyth := @norm_add_sq ℝ (L2Cube d) _ _ _ p (ι f - p)
    rw [add_sub_cancel, horth, RCLike.zero_re, mul_zero, add_zero, hp_sq'] at hpyth
    linarith
  have hmem_μ : MemLp (id : C(UnitCube d, ℝ) → C(UnitCube d, ℝ)) 2 μ :=
    hμ.isGaussianProcess.memLp_continuousMap (f := id) (by simp)
  have hmem_ι : MemLp ι 2 μ := ι.comp_memLp' hmem_μ
  have hint_z : Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖ι f‖ ^ 2) μ :=
    hmem_ι.integrable_norm_pow (by norm_num)
  have hint_i (i : Fin n) : Integrable (fun f : C(UnitCube d, ℝ) ↦ ⟪eb i.1, ι f⟫_ℝ ^ 2) μ := by
    have h1 := ((L i).comp_memLp' hmem_μ).integrable_norm_pow (by norm_num)
    simpa [L] using h1
  have hint_diff : Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖ι f - φ fun i ↦ L i f‖ ^ 2) μ := by
    simp_rw [hpt]
    exact hint_z.sub (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i)
  have hnorm_z : (∫ f : C(UnitCube d, ℝ), ‖ι f‖ ^ 2 ∂μ) = ∑' k : ℕ, lam k :=
    integral_norm_sq_cube_pushforward d hd ω hω_sym hμ
  have heval_i (i : Fin n) : (∫ f : C(UnitCube d, ℝ), ⟪eb i.1, ι f⟫_ℝ ^ 2 ∂μ) = lam i.1 := by
    rw [integral_norm_sq_inner_cube_eq d hd ω hω_sym hμ (eb i.1), tsum_eq_single i.1]
    · rw [real_inner_self_eq_norm_sq, eb.orthonormal.1 i.1, one_pow, one_pow, mul_one]
    · intro k hk
      rw [eb.orthonormal.2 hk]
      simp
  have hint_eq : (∫ f : C(UnitCube d, ℝ), ‖ι f - φ fun i ↦ L i f‖ ^ 2 ∂μ) =
      ∑' k : ℕ, if n ≤ k then lam k else 0 := by
    simp_rw [hpt]
    rw [integral_sub hint_z (integrable_finsetSum Finset.univ fun i _ ↦ hint_i i),
      integral_finsetSum Finset.univ fun i _ ↦ hint_i i, hnorm_z]
    simp_rw [heval_i]
    rw [Fin.sum_univ_eq_sum_range]
    have hsplit := sum_range_add_tsum_tail d hd ω n
    linarith
  rw [← hint_eq, ofReal_integral_eq_lintegral_ofReal hint_diff (ae_of_all _ fun _ ↦ sq_nonneg _)]
  exact le_of_eq (lintegral_congr fun f ↦ by
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl)

private lemma tail_le_integral_sub_starProjection_cube (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ)
    (n : ℕ) (E : Submodule ℝ (L2Cube d)) [FiniteDimensional ℝ E]
    [E.HasOrthogonalProjection] (hE_fin : Module.finrank ℝ E ≤ n) :
    let _ : MeasurableSpace (L2Cube d) := borel (L2Cube d)
    (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
      ∫ z : L2Cube d, ‖z - E.starProjection z‖ ^ 2 ∂(μ.map (cubeEmbedL2 d)) := by
  dsimp only
  let _ : MeasurableSpace (L2Cube d) := borel (L2Cube d)
  have : BorelSpace (L2Cube d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Cube d) := secondCountable_l2Cube d
  obtain ⟨_, hGν, _, _, htr, _⟩ := avgCase_cov_kernel_eigenpair_of_measure d hd ω hω_sym hμ
  let ι : C(UnitCube d, ℝ) →L[ℝ] L2Cube d := cubeEmbedL2 d
  let ν := μ.map ι
  let eb := periodicRealCubeBasis d hd ω
  let lam := periodicEigenvalue d hd ω
  let p : ℕ := Module.finrank ℝ E
  let w : OrthonormalBasis (Fin p) ℝ E := stdOrthonormalBasis ℝ E
  let R : L2Cube d →L[ℝ] L2Cube d := E.starProjection
  have hR_sq (z : L2Cube d) :
      ‖z - R z‖ ^ 2 = ‖z‖ ^ 2 - ∑ j : Fin p, ⟪(w j : L2Cube d), z⟫_ℝ ^ 2 := by
    let uE : E := E.orthogonalProjectionOnto z
    have huE_coe : (uE : L2Cube d) = R z := E.coe_orthogonalProjectionOnto_apply z
    have hnorm_uE : ‖R z‖ ^ 2 = ∑ j : Fin p, ⟪(w j : L2Cube d), z⟫_ℝ ^ 2 := by
      have h1 : ‖(uE : L2Cube d)‖ ^ 2 = ‖w.repr uE‖ ^ 2 := by
        change ‖uE‖ ^ 2 = _; rw [w.repr.norm_map]
      rw [← huE_coe, h1, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [w.repr_apply_apply]
      have horth : ⟪(w j : L2Cube d), z - R z⟫_ℝ = 0 :=
        Submodule.inner_right_of_mem_orthogonal (w j).2 (E.sub_starProjection_mem_orthogonal z)
      rw [inner_sub_right, sub_eq_zero] at horth
      change ‖⟪(w j : L2Cube d), (uE : L2Cube d)⟫_ℝ‖ ^ 2 = _
      rw [huE_coe, horth, Real.norm_eq_abs, sq_abs]
    have horth2 : ⟪R z, z - R z⟫_ℝ = 0 :=
      Submodule.inner_right_of_mem_orthogonal (E.starProjection_apply_mem z)
        (E.sub_starProjection_mem_orthogonal z)
    have hpyth : ‖z‖ ^ 2 = ‖R z‖ ^ 2 + ‖z - R z‖ ^ 2 := by
      conv_lhs => rw [show z = R z + (z - R z) by abel]
      rw [norm_add_sq (𝕜 := ℝ), horth2, RCLike.zero_re, mul_zero, add_zero]
    linarith
  have hLp : MemLp id 2 ν := ProbabilityTheory.IsGaussian.memLp_id ν 2 (by simp)
  have hint_z : Integrable (fun z : L2Cube d ↦ ‖z‖ ^ 2) ν := hLp.integrable_norm_pow (by norm_num)
  have hint_w (j : Fin p) : Integrable (fun z : L2Cube d ↦ ⟪(w j : L2Cube d), z⟫_ℝ ^ 2) ν := by
    have h1 := ((innerSL ℝ (w j : L2Cube d)).comp_memLp' hLp).integrable_norm_pow (by norm_num)
    simpa using h1
  have hint_R : Integrable (fun z : L2Cube d ↦ ‖z - R z‖ ^ 2) ν := by
    simp_rw [hR_sq]
    exact hint_z.sub (integrable_finsetSum Finset.univ fun j _ ↦ hint_w j)
  let α : ℕ → ℝ := fun k ↦ ∑ j : Fin p, ⟪eb k, (w j : L2Cube d)⟫_ℝ ^ 2
  have hα_nonneg (k : ℕ) : 0 ≤ α k := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hα_le_one (k : ℕ) : α k ≤ 1 := by
    have horth_w : Orthonormal ℝ (fun j : Fin p ↦ (w j : L2Cube d)) :=
      ⟨fun j ↦ w.orthonormal.1 j, fun i j hij ↦ w.orthonormal.2 hij⟩
    have hbes := horth_w.sum_inner_products_le (s := Finset.univ) (x := eb k)
    have heq : (∑ j : Fin p, ‖⟪(w j : L2Cube d), eb k⟫_ℝ‖ ^ 2) = α k :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [real_inner_comm, Real.norm_eq_abs, sq_abs]
    rw [← heq]
    exact hbes.trans (by rw [eb.orthonormal.1 k, one_pow])
  have hsum_j (j : Fin p) : Summable fun k : ℕ ↦ ⟪eb k, (w j : L2Cube d)⟫_ℝ ^ 2 := by
    have hlp := lp.hasSum_inner (𝕜 := ℝ) (eb.repr (w j : L2Cube d)) (eb.repr (w j : L2Cube d))
    refine hlp.summable.congr fun k ↦ ?_
    rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, HilbertBasis.repr_apply_apply]
  have htsum_j (j : Fin p) : ∑' k : ℕ, ⟪eb k, (w j : L2Cube d)⟫_ℝ ^ 2 = 1 := by
    have hlp := lp.hasSum_inner (𝕜 := ℝ) (eb.repr (w j : L2Cube d)) (eb.repr (w j : L2Cube d))
    rw [eb.repr.inner_map_map] at hlp
    have hL : (fun k ↦ ⟪eb.repr (w j : L2Cube d) k, eb.repr (w j : L2Cube d) k⟫_ℝ) =
        fun k ↦ ⟪eb k, (w j : L2Cube d)⟫_ℝ ^ 2 := funext fun k ↦ by
      rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs, HilbertBasis.repr_apply_apply]
    have hR : ⟪(w j : L2Cube d), (w j : L2Cube d)⟫_ℝ = 1 := by
      rw [real_inner_self_eq_norm_sq]
      change ‖w j‖ ^ 2 = 1
      rw [w.orthonormal.1 j, one_pow]
    rw [hL, hR] at hlp
    exact hlp.tsum_eq
  have hα_sum : Summable α := summable_sum fun j _ ↦ hsum_j j
  have hα_tsum : ∑' k : ℕ, α k ≤ (n : ℝ) := by
    rw [Summable.tsum_finsetSum fun j _ ↦ hsum_j j]
    simp only [htsum_j, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact_mod_cast hE_fin
  have habel := abel_tail_bound n (fun k ↦ (periodicEigenvalue_pos d hd ω k).le)
    (periodicEigenvalue_antitone d hd ω) (summable_periodicEigenvalue d hd ω)
    hα_nonneg hα_le_one hα_sum hα_tsum
  have htail_split := sum_range_add_tsum_tail d hd ω n
  have hinner_nu (j : Fin p) :
      (∫ z : L2Cube d, ⟪(w j : L2Cube d), z⟫_ℝ ^ 2 ∂ν) =
        ∑' k : ℕ, lam k * ⟪eb k, (w j : L2Cube d)⟫_ℝ ^ 2 := by
    rw [integral_map ι.continuous.aemeasurable (by fun_prop)]
    exact integral_norm_sq_inner_cube_eq d hd ω hω_sym hμ (w j : L2Cube d)
  have hint_R_val :
      (∫ z : L2Cube d, ‖z - R z‖ ^ 2 ∂ν) = (∑' k : ℕ, lam k) - ∑' k : ℕ, lam k * α k := by
    simp_rw [hR_sq]
    have htr' : (∫ z : L2Cube d, ‖z‖ ^ 2 ∂ν) = ∑' k : ℕ, lam k := htr
    rw [integral_sub hint_z (integrable_finsetSum Finset.univ fun j _ ↦ hint_w j),
      integral_finsetSum Finset.univ fun j _ ↦ hint_w j, htr']
    rw [show (∑ j : Fin p, ∫ z : L2Cube d, ⟪(w j : L2Cube d), z⟫_ℝ ^ 2 ∂ν) =
        ∑ j : Fin p, ∑' k : ℕ, lam k * ⟪eb k, (w j : L2Cube d)⟫_ℝ ^ 2 from
      Finset.sum_congr rfl fun j _ ↦ hinner_nu j]
    have hsum_lam_j (j : Fin p) :
        Summable fun k : ℕ ↦ lam k * ⟪eb k, (w j : L2Cube d)⟫_ℝ ^ 2 :=
      (summable_periodicEigenvalue d hd ω).of_nonneg_of_le
        (fun k ↦ mul_nonneg (periodicEigenvalue_pos d hd ω k).le (sq_nonneg _))
        fun k ↦ mul_le_of_le_one_right (periodicEigenvalue_pos d hd ω k).le
          ((Finset.single_le_sum (fun i _ ↦ sq_nonneg ⟪eb k, (w i : L2Cube d)⟫_ℝ)
            (Finset.mem_univ j)).trans (hα_le_one k))
    rw [← Summable.tsum_finsetSum fun j _ ↦ hsum_lam_j j]
    congr 1; exact tsum_congr fun k ↦ (Finset.mul_sum _ _ _).symm
  calc (∑' k : ℕ, if n ≤ k then lam k else 0)
      ≤ (∑' k : ℕ, lam k) - ∑' k : ℕ, lam k * α k := by linarith
    _ = ∫ z : L2Cube d, ‖z - R z‖ ^ 2 ∂ν := hint_R_val.symm

private lemma lp_coeFn_finset_sum {α : Type*} [MeasurableSpace α] (μ : Measure α)
    {ι : Type*} (s : Finset ι) (f : ι → Lp ℝ 2 μ) :
    ((∑ i ∈ s, f i : Lp ℝ 2 μ) : α → ℝ) =ᵐ[μ] fun x ↦ ∑ i ∈ s, (f i : α → ℝ) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    exact (Lp.coeFn_zero ℝ 2 μ).trans (EventuallyEq.of_eq rfl)
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (f a) (∑ i ∈ s, f i), ih] with x hx1 hx2
    rw [hx1, Pi.add_apply, hx2]

private lemma le_eMinAvgCaseErrSq_of_measure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) (n : ℕ) :
    ENNReal.ofReal (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
      eMinAvgCaseErrSq d μ n := by
  let _ : MeasurableSpace (L2Cube d) := borel (L2Cube d)
  have : BorelSpace (L2Cube d) := ⟨rfl⟩
  have : SecondCountableTopology (L2Cube d) := secondCountable_l2Cube d
  have hGμ : ProbabilityTheory.IsGaussian μ := isGaussian_of_isMeanCovGaussianProcess hμ
  let ι : C(UnitCube d, ℝ) →L[ℝ] L2Cube d := cubeEmbedL2 d
  have hmem_μ : MemLp (id : C(UnitCube d, ℝ) → C(UnitCube d, ℝ)) 2 μ :=
    hμ.isGaussianProcess.memLp_continuousMap (f := id) (by simp)
  have hmean_μ : (∫ f : C(UnitCube d, ℝ), f ∂μ) = 0 := by
    ext x
    change (∫ f : C(UnitCube d, ℝ), id f ∂μ) x = (0 : C(UnitCube d, ℝ)) x
    rw [hμ.isGaussianProcess.integral_continuousMap_apply (f := id) x]
    simpa using hμ.integral_eq x
  have hnorm_sq : Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖f‖ ^ 2) μ :=
    hμ.isGaussianProcess.integrable_norm_pow_continuousMap (f := id) 2
  refine le_iInf fun L ↦ le_iInf fun φ ↦ le_iInf fun hφ ↦ ?_
  have hg_mem (j : Fin n) : MemLp (L j) 2 μ := by
    simpa only [Function.comp_def, id_eq] using (L j).comp_memLp' hmem_μ
  let g : Fin n → Lp ℝ 2 μ := fun j ↦ (hg_mem j).toLp (L j)
  let W : Submodule ℝ (Lp ℝ 2 μ) := Submodule.span ℝ (Set.range g)
  have : FiniteDimensional ℝ W := FiniteDimensional.span_of_finite ℝ (Set.finite_range g)
  let m : ℕ := Module.finrank ℝ W
  have hm_le : m ≤ n := by
    classical
    calc m = Module.finrank ℝ W := rfl
      _ ≤ (Set.range g).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin n) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = n := Fintype.card_fin n
  let bW : OrthonormalBasis (Fin m) ℝ W := stdOrthonormalBasis ℝ W
  have hc_ex (i : Fin m) : ∃ ci : Fin n → ℝ, (bW i : Lp ℝ 2 μ) = ∑ j : Fin n, ci j • g j := by
    have hmem : (bW i : Lp ℝ 2 μ) ∈ W := (bW i).2
    dsimp only [W] at hmem
    rw [Submodule.mem_span_range_iff_exists_fun] at hmem
    rcases hmem with ⟨ci, hci⟩
    exact ⟨ci, hci.symm⟩
  let c : Fin m → Fin n → ℝ := fun i ↦ Classical.choose (hc_ex i)
  have hc_eq (i : Fin m) : (bW i : Lp ℝ 2 μ) = ∑ j : Fin n, c i j • g j :=
    Classical.choose_spec (hc_ex i)
  let L_orth : Fin m → StrongDual ℝ C(UnitCube d, ℝ) := fun i ↦ ∑ j : Fin n, c i j • L j
  have hL_orth_ae (i : Fin m) : ((bW i : Lp ℝ 2 μ) : C(UnitCube d, ℝ) → ℝ) =ᵐ[μ] L_orth i := by
    rw [hc_eq i]
    have hsum := lp_coeFn_finset_sum μ Finset.univ (fun j ↦ c i j • g j)
    have hsmul (j : Fin n) :
        ((c i j • g j : Lp ℝ 2 μ) : C(UnitCube d, ℝ) → ℝ) =ᵐ[μ] fun f ↦ c i j * L j f := by
      have hs := Lp.coeFn_smul (c i j) (g j)
      have hg := (hg_mem j).coeFn_toLp
      filter_upwards [hs, hg] with f hf1 hf2
      simp only [Pi.smul_apply, smul_eq_mul] at hf1 ⊢
      rw [hf1, hf2]
    refine hsum.trans ?_
    have hall : ∀ᵐ f ∂μ, ∀ j : Fin n,
        ((c i j • g j : Lp ℝ 2 μ) : C(UnitCube d, ℝ) → ℝ) f = c i j * L j f :=
      ae_all_iff.2 hsmul
    filter_upwards [hall] with f hf
    simp only [L_orth, FunLike.coe_sum, FunLike.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ hf j
  have hL_orth_orth (i k : Fin m) :
      (∫ f : C(UnitCube d, ℝ), L_orth i f * L_orth k f ∂μ) = if i = k then 1 else 0 := by
    have hinner : ⟪(bW i : Lp ℝ 2 μ), (bW k : Lp ℝ 2 μ)⟫_ℝ =
        ∫ f : C(UnitCube d, ℝ), L_orth i f * L_orth k f ∂μ := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hL_orth_ae i, hL_orth_ae k] with f hf1 hf2
      rw [hf1, hf2, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [← hinner]
    change ⟪bW i, bW k⟫_ℝ = _
    exact (orthonormal_iff_ite.1 bW.orthonormal) i k
  have hL_decomp (j : Fin n) :
      (L j : C(UnitCube d, ℝ) → ℝ) =ᵐ[μ]
        fun f ↦ ∑ i : Fin m, ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ * L_orth i f := by
    have hgj : g j ∈ W := Submodule.subset_span ⟨j, rfl⟩
    let wj : W := ⟨g j, hgj⟩
    have hrep : wj = ∑ i : Fin m, ⟪bW i, wj⟫_ℝ • bW i := (bW.sum_repr' wj).symm
    have hrep_lp : g j = ∑ i : Fin m, ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ • (bW i : Lp ℝ 2 μ) := by
      have h1 := congrArg (fun x : W ↦ (x : Lp ℝ 2 μ)) hrep
      simp only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_inner] at h1
      exact h1
    have hg_ae := (hg_mem j).coeFn_toLp
    have hsum_ae := lp_coeFn_finset_sum μ Finset.univ
      (fun i : Fin m ↦ ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ • (bW i : Lp ℝ 2 μ))
    have hsmul_ae (i : Fin m) :
        ((⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ • (bW i : Lp ℝ 2 μ) : Lp ℝ 2 μ) :
          C(UnitCube d, ℝ) → ℝ) =ᵐ[μ] fun f ↦ ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ * L_orth i f := by
      have hs := Lp.coeFn_smul ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ (bW i : Lp ℝ 2 μ)
      filter_upwards [hs, hL_orth_ae i] with f hf1 hf2
      simp only [Pi.smul_apply, smul_eq_mul] at hf1 ⊢
      rw [hf1, hf2]
    have hall : ∀ᵐ f ∂μ, ∀ i : Fin m,
        ((⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ • (bW i : Lp ℝ 2 μ) : Lp ℝ 2 μ) :
          C(UnitCube d, ℝ) → ℝ) f = ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ * L_orth i f :=
      ae_all_iff.2 hsmul_ae
    filter_upwards [hg_ae, hsum_ae, hall] with f hf1 hf2 hf3
    rw [← hf1]
    calc ((g j : Lp ℝ 2 μ) : C(UnitCube d, ℝ) → ℝ) f
        = ((∑ i : Fin m, ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ • (bW i : Lp ℝ 2 μ) : Lp ℝ 2 μ) :
            C(UnitCube d, ℝ) → ℝ) f :=
          congrArg (fun u : Lp ℝ 2 μ ↦ (u : C(UnitCube d, ℝ) → ℝ) f) hrep_lp
      _ = ∑ i : Fin m, ((⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ • (bW i : Lp ℝ 2 μ) : Lp ℝ 2 μ) :
            C(UnitCube d, ℝ) → ℝ) f := hf2
      _ = ∑ i : Fin m, ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ * L_orth i f :=
          Finset.sum_congr rfl fun i _ ↦ hf3 i
  have hint_prod_clm (M₁ M₂ : StrongDual ℝ C(UnitCube d, ℝ)) :
      Integrable (fun f : C(UnitCube d, ℝ) ↦ M₁ f * M₂ f) μ := by
    refine (hnorm_sq.const_mul (‖M₁‖ * ‖M₂‖)).mono' (by fun_prop) (ae_of_all _ fun f ↦ ?_)
    rw [Real.norm_eq_abs, abs_mul]
    calc |M₁ f| * |M₂ f|
        ≤ (‖M₁‖ * ‖f‖) * (‖M₂‖ * ‖f‖) :=
          mul_le_mul (M₁.le_opNorm f) (M₂.le_opNorm f) (abs_nonneg _) (by positivity)
      _ = ‖M₁‖ * ‖M₂‖ * ‖f‖ ^ 2 := by ring
  have hint_v (i : Fin m) : Integrable (fun f : C(UnitCube d, ℝ) ↦ L_orth i f • ι f) μ := by
    refine (hnorm_sq.const_mul (‖L_orth i‖ * ‖ι‖)).mono' (by fun_prop) (ae_of_all _ fun f ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs]
    calc |L_orth i f| * ‖ι f‖
        ≤ (‖L_orth i‖ * ‖f‖) * (‖ι‖ * ‖f‖) :=
          mul_le_mul ((L_orth i).le_opNorm f) (ι.le_opNorm f) (norm_nonneg _) (by positivity)
      _ = ‖L_orth i‖ * ‖ι‖ * ‖f‖ ^ 2 := by ring
  let v : Fin m → L2Cube d := fun i ↦ ∫ f : C(UnitCube d, ℝ), L_orth i f • ι f ∂μ
  let Q : C(UnitCube d, ℝ) →L[ℝ] L2Cube d := ∑ i : Fin m, (L_orth i).smulRight (v i)
  let Q₀ : (Fin n → ℝ) →L[ℝ] L2Cube d :=
    ∑ i : Fin m, (∑ j : Fin n, c i j • ContinuousLinearMap.proj j).smulRight (v i)
  have hQ_eq (f : C(UnitCube d, ℝ)) : Q f = Q₀ (fun j ↦ L j f) := by
    simp only [Q, Q₀, FunLike.coe_sum, Finset.sum_apply,
      ContinuousLinearMap.smulRight_apply, L_orth, FunLike.coe_smul, Pi.smul_apply,
      ContinuousLinearMap.proj_apply]
  have hv_inner (i : Fin m) (w : L2Cube d) :
      ⟪w, v i⟫_ℝ = ∫ f : C(UnitCube d, ℝ), L_orth i f * ⟪w, ι f⟫_ℝ ∂μ := by
    dsimp only [v]
    change (innerSL ℝ w) (∫ f : C(UnitCube d, ℝ), L_orth i f • ι f ∂μ) = _
    rw [← (innerSL ℝ w).integral_comp_comm (hint_v i)]
    refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
    simp
  have horth_L_orth (i : Fin m) (w : L2Cube d) :
      (∫ f : C(UnitCube d, ℝ), L_orth i f * ⟪w, ι f - Q f⟫_ℝ ∂μ) = 0 := by
    have hpt (f : C(UnitCube d, ℝ)) :
        L_orth i f * ⟪w, ι f - Q f⟫_ℝ =
          L_orth i f * ⟪w, ι f⟫_ℝ - ∑ k : Fin m, (L_orth i f * L_orth k f) * ⟪w, v k⟫_ℝ := by
      simp only [Q, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
      rw [inner_sub_right, inner_sum, mul_sub, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [inner_smul_right]
      ring
    simp_rw [hpt]
    have h1 : Integrable (fun f : C(UnitCube d, ℝ) ↦ L_orth i f * ⟪w, ι f⟫_ℝ) μ :=
      hint_prod_clm (L_orth i) ((innerSL ℝ w).comp ι)
    have h2 (k : Fin m) :
        Integrable (fun f : C(UnitCube d, ℝ) ↦ (L_orth i f * L_orth k f) * ⟪w, v k⟫_ℝ) μ :=
      (hint_prod_clm (L_orth i) (L_orth k)).mul_const ⟪w, v k⟫_ℝ
    rw [integral_sub h1 (integrable_finsetSum Finset.univ fun k _ ↦ h2 k),
      integral_finsetSum Finset.univ fun k _ ↦ h2 k]
    simp_rw [integral_mul_const, hL_orth_orth i]
    rw [Finset.sum_eq_single i (fun k _ hki ↦ by simp [hki.symm])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
    simp [hv_inner i w]
  have horth_L (j : Fin n) (w : L2Cube d) :
      (∫ f : C(UnitCube d, ℝ), L j f * ⟪w, ι f - Q f⟫_ℝ ∂μ) = 0 := by
    have hae : (fun f : C(UnitCube d, ℝ) ↦ L j f * ⟪w, ι f - Q f⟫_ℝ) =ᵐ[μ]
        fun f ↦ ∑ i : Fin m, ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ * (L_orth i f * ⟪w, ι f - Q f⟫_ℝ) := by
      filter_upwards [hL_decomp j] with f hf
      rw [hf, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hint_i (i : Fin m) : Integrable
        (fun f ↦ ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ * (L_orth i f * ⟪w, ι f - Q f⟫_ℝ)) μ := by
      change Integrable (fun f ↦ ⟪(bW i : Lp ℝ 2 μ), g j⟫_ℝ *
        (L_orth i f * ((innerSL ℝ w).comp (ι - Q)) f)) μ
      exact (hint_prod_clm (L_orth i) ((innerSL ℝ w).comp (ι - Q))).const_mul _
    rw [integral_congr_ae hae, integral_finsetSum Finset.univ fun i _ ↦ hint_i i]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [integral_const_mul, horth_L_orth i w, mul_zero]
  let E := (Fin n → ℝ) × L2Cube d
  let _ : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have : SecondCountableTopology E := inferInstance
  let Ψ : C(UnitCube d, ℝ) →L[ℝ] E := (ContinuousLinearMap.pi fun j ↦ L j).prod (ι - Q)
  let R : E →L[ℝ] E :=
    { toFun := fun p ↦ (p.1, -p.2)
      map_add' := fun p q ↦ Prod.ext rfl (neg_add _ _)
      map_smul' := fun r p ↦ Prod.ext rfl (smul_neg r _).symm
      cont := continuous_fst.prodMk (continuous_neg.comp continuous_snd) }
  let P : Measure E := μ.map Ψ
  have hGP : ProbabilityTheory.IsGaussian P := ProbabilityTheory.isGaussian_map Ψ
  have hGPR : ProbabilityTheory.IsGaussian (P.map R) := ProbabilityTheory.isGaussian_map R
  have hPR_eq : P.map R = P := by
    refine Measure.ext_of_charFunDual (funext fun Λ ↦ ?_)
    rw [ProbabilityTheory.IsGaussian.charFunDual_eq,
      ProbabilityTheory.IsGaussian.charFunDual_eq]
    let Λ_y : (Fin n → ℝ) →L[ℝ] ℝ := Λ.comp (.inl ℝ (Fin n → ℝ) (L2Cube d))
    let Λ_z : L2Cube d →L[ℝ] ℝ := Λ.comp (.inr ℝ (Fin n → ℝ) (L2Cube d))
    let A : StrongDual ℝ C(UnitCube d, ℝ) := Λ_y.comp (ContinuousLinearMap.pi fun j ↦ L j)
    let B : StrongDual ℝ C(UnitCube d, ℝ) := Λ_z.comp (ι - Q)
    have hΛΨ : Λ.comp Ψ = A + B := by
      ext f
      change Λ (fun j ↦ L j f, ι f - Q f) =
        Λ (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (L2Cube d) (fun j ↦ L j f)) +
        Λ (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (L2Cube d) (ι f - Q f))
      rw [← map_add]
      congr 1
      simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      exact Prod.ext (by rw [Prod.fst_add, add_zero]) (by rw [Prod.snd_add, zero_add])
    have hΛRΨ : Λ.comp (R.comp Ψ) = A - B := by
      ext f
      change Λ (fun j ↦ L j f, -(ι f - Q f)) =
        Λ (ContinuousLinearMap.inl ℝ (Fin n → ℝ) (L2Cube d) (fun j ↦ L j f)) -
        Λ (ContinuousLinearMap.inr ℝ (Fin n → ℝ) (L2Cube d) (ι f - Q f))
      rw [← map_sub]
      congr 1
      simp only [ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply]
      exact Prod.ext (by rw [Prod.fst_sub, sub_zero]) (by rw [Prod.snd_sub, zero_sub])
    have hint_clm (M : StrongDual ℝ C(UnitCube d, ℝ)) : (∫ f, M f ∂μ) = 0 := by
      have h1 := M.integral_comp_comm (hμ.isGaussianProcess.integrable_continuousMap (f := id))
      change (∫ f : C(UnitCube d, ℝ), M f ∂μ) = M (∫ f : C(UnitCube d, ℝ), f ∂μ) at h1
      rw [h1, hmean_μ, map_zero]
    have hm1 : (P.map R)[Λ] = 0 := by
      rw [integral_map R.continuous.aemeasurable Λ.continuous.aestronglyMeasurable]
      change ∫ x : E, (Λ.comp R) x ∂(μ.map Ψ) = 0
      rw [integral_map Ψ.continuous.aemeasurable (Λ.comp R).continuous.aestronglyMeasurable]
      exact hint_clm (Λ.comp (R.comp Ψ))
    have hm2 : P[Λ] = 0 := by
      rw [integral_map Ψ.continuous.aemeasurable Λ.continuous.aestronglyMeasurable]
      exact hint_clm (Λ.comp Ψ)
    have hA_eq (f : C(UnitCube d, ℝ)) : A f = ∑ j : Fin n, Λ_y (Pi.single j 1) * L j f := by
      have hpi : (fun j : Fin n ↦ L j f) = ∑ j : Fin n, L j f • Pi.single j (1 : ℝ) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      change Λ_y (fun j : Fin n ↦ L j f) = _
      rw [hpi, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
    let w : L2Cube d := (InnerProductSpace.toDual ℝ (L2Cube d)).symm Λ_z
    have hB_eq (f : C(UnitCube d, ℝ)) : B f = ⟪w, ι f - Q f⟫_ℝ := by
      change Λ_z (ι f - Q f) = _
      exact (InnerProductSpace.toDual_symm_apply (𝕜 := ℝ)).symm
    have hAB_zero : (∫ f : C(UnitCube d, ℝ), A f * B f ∂μ) = 0 := by
      simp_rw [hA_eq, hB_eq, Finset.sum_mul]
      have hint_j (j : Fin n) :
          Integrable (fun f ↦ Λ_y (Pi.single j 1) * L j f * ⟪w, ι f - Q f⟫_ℝ) μ := by
        have h' : Integrable
            (fun f ↦ Λ_y (Pi.single j 1) * (L j f * ((innerSL ℝ w).comp (ι - Q)) f)) μ :=
          (hint_prod_clm (L j) ((innerSL ℝ w).comp (ι - Q))).const_mul _
        change Integrable (fun f ↦ Λ_y (Pi.single j 1) * (L j f * ⟪w, ι f - Q f⟫_ℝ)) μ at h'
        simpa only [mul_assoc] using h'
      rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp_rw [mul_assoc]
      rw [integral_const_mul, horth_L j w, mul_zero]
    have hv1 : Var[Λ; P.map R] = ∫ f : C(UnitCube d, ℝ), (A f - B f) ^ 2 ∂μ := by
      rw [ProbabilityTheory.variance_map Λ.continuous.aemeasurable R.continuous.aemeasurable,
        ProbabilityTheory.variance_map (Λ.continuous.comp R.continuous).aemeasurable
          Ψ.continuous.aemeasurable]
      have h0 : (∫ f : C(UnitCube d, ℝ), (Λ ∘ R ∘ Ψ) f ∂μ) = 0 := hint_clm (Λ.comp (R.comp Ψ))
      have hint2 : Integrable (fun f : C(UnitCube d, ℝ) ↦ ((Λ ∘ R ∘ Ψ) f) ^ 2) μ := by
        have h' := (ProbabilityTheory.IsGaussian.memLp_dual μ (Λ.comp (R.comp Ψ)) 2
          (by simp)).integrable_norm_pow (by norm_num)
        change Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖(Λ ∘ R ∘ Ψ) f‖ ^ 2) μ at h'
        simpa only [Real.norm_eq_abs, sq_abs] using h'
      rw [ProbabilityTheory.variance, ProbabilityTheory.evariance]
      have hev : (∫⁻ f : C(UnitCube d, ℝ), ‖(Λ ∘ R ∘ Ψ) f - ∫ x, (Λ ∘ R ∘ Ψ) x ∂μ‖ₑ ^ 2 ∂μ) =
          ENNReal.ofReal (∫ f : C(UnitCube d, ℝ), ((Λ ∘ R ∘ Ψ) f) ^ 2 ∂μ) := by
        simp_rw [h0, sub_zero]
        rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun f ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      change (∫⁻ f : C(UnitCube d, ℝ),
          ‖(Λ ∘ R ∘ Ψ) f - ∫ x, (Λ ∘ R ∘ Ψ) x ∂μ‖ₑ ^ 2 ∂μ).toReal = _
      rw [hev, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
      have hf : (Λ ∘ R ∘ Ψ) f = A f - B f := by
        simpa [Function.comp_def] using congrArg (fun M : StrongDual ℝ C(UnitCube d, ℝ) ↦ M f) hΛRΨ
      dsimp only
      rw [hf]
    have hv2 : Var[Λ; P] = ∫ f : C(UnitCube d, ℝ), (A f + B f) ^ 2 ∂μ := by
      rw [ProbabilityTheory.variance_map Λ.continuous.aemeasurable Ψ.continuous.aemeasurable]
      have h0 : (∫ f : C(UnitCube d, ℝ), (Λ ∘ Ψ) f ∂μ) = 0 := hint_clm (Λ.comp Ψ)
      have hint2 : Integrable (fun f : C(UnitCube d, ℝ) ↦ ((Λ ∘ Ψ) f) ^ 2) μ := by
        have h' := (ProbabilityTheory.IsGaussian.memLp_dual μ (Λ.comp Ψ) 2
          (by simp)).integrable_norm_pow (by norm_num)
        change Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖(Λ ∘ Ψ) f‖ ^ 2) μ at h'
        simpa only [Real.norm_eq_abs, sq_abs] using h'
      rw [ProbabilityTheory.variance, ProbabilityTheory.evariance]
      have hev : (∫⁻ f : C(UnitCube d, ℝ), ‖(Λ ∘ Ψ) f - ∫ x, (Λ ∘ Ψ) x ∂μ‖ₑ ^ 2 ∂μ) =
          ENNReal.ofReal (∫ f : C(UnitCube d, ℝ), ((Λ ∘ Ψ) f) ^ 2 ∂μ) := by
        simp_rw [h0, sub_zero]
        rw [ofReal_integral_eq_lintegral_ofReal hint2 (ae_of_all _ fun _ ↦ sq_nonneg _)]
        refine lintegral_congr fun f ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [hev, ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
      refine integral_congr_ae (ae_of_all _ fun f ↦ ?_)
      have hf : (Λ ∘ Ψ) f = A f + B f := by
        simpa [Function.comp_def] using congrArg (fun M : StrongDual ℝ C(UnitCube d, ℝ) ↦ M f) hΛΨ
      dsimp only
      rw [hf]
    have hv_eq : Var[Λ; P.map R] = Var[Λ; P] := by
      rw [hv1, hv2]
      have hint_AA : Integrable (fun f : C(UnitCube d, ℝ) ↦ A f ^ 2) μ := by
        simpa [sq] using hint_prod_clm A A
      have hint_BB : Integrable (fun f : C(UnitCube d, ℝ) ↦ B f ^ 2) μ := by
        simpa [sq] using hint_prod_clm B B
      have hint_sum : Integrable (fun f : C(UnitCube d, ℝ) ↦ A f ^ 2 + B f ^ 2) μ :=
        hint_AA.add hint_BB
      have hint_2AB : Integrable (fun f : C(UnitCube d, ℝ) ↦ 2 * (A f * B f)) μ :=
        (hint_prod_clm A B).const_mul 2
      have hsub_sq : (fun f : C(UnitCube d, ℝ) ↦ (A f - B f) ^ 2) =
          fun f ↦ (A f ^ 2 + B f ^ 2) - 2 * (A f * B f) := funext fun f ↦ by ring
      have hadd_sq : (fun f : C(UnitCube d, ℝ) ↦ (A f + B f) ^ 2) =
          fun f ↦ (A f ^ 2 + B f ^ 2) + 2 * (A f * B f) := funext fun f ↦ by ring
      rw [hsub_sq, hadd_sq, integral_sub hint_sum hint_2AB,
        integral_add hint_sum hint_2AB, integral_const_mul, hAB_zero, mul_zero]
      ring
    have hcm1 : (∫ x : E, (Λ x : ℂ) ∂(P.map R)) = 0 := by
      have hint : Integrable (fun x : E ↦ Λ x) (P.map R) :=
        (ProbabilityTheory.IsGaussian.memLp_dual (P.map R) Λ 1 (by simp)).integrable le_rfl
      have hcc := Complex.ofRealCLM.integral_comp_comm hint
      simp only [Complex.ofRealCLM_apply] at hcc
      rw [hcc, hm1, Complex.ofReal_zero]
    have hcm2 : (∫ x : E, (Λ x : ℂ) ∂P) = 0 := by
      have hint : Integrable (fun x : E ↦ Λ x) P :=
        (ProbabilityTheory.IsGaussian.memLp_dual P Λ 1 (by simp)).integrable le_rfl
      have hcc := Complex.ofRealCLM.integral_comp_comm hint
      simp only [Complex.ofRealCLM_apply] at hcc
      rw [hcc, hm2, Complex.ofReal_zero]
    rw [hcm1, hcm2, hv_eq]
  have hpara (p : E) :
      2 * ‖p.2‖ₑ ^ 2 ≤ ‖p.2 - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 + ‖(-p.2) - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 := by
    have hreal : 2 * ‖p.2‖ ^ 2 ≤
        ‖p.2 - (φ p.1 - Q₀ p.1)‖ ^ 2 + ‖(-p.2) - (φ p.1 - Q₀ p.1)‖ ^ 2 := by
      have hpl := parallelogram_law_with_norm ℝ (p.2 - (φ p.1 - Q₀ p.1)) ((-p.2) - (φ p.1 - Q₀ p.1))
      have hdiff : (p.2 - (φ p.1 - Q₀ p.1)) - ((-p.2) - (φ p.1 - Q₀ p.1)) = (2 : ℝ) • p.2 := by
        rw [two_smul]; abel
      rw [hdiff, norm_smul (2 : ℝ), Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), mul_pow] at hpl
      nlinarith [sq_nonneg ‖(p.2 - (φ p.1 - Q₀ p.1)) + ((-p.2) - (φ p.1 - Q₀ p.1))‖]
    have h_enn := ENNReal.ofReal_le_ofReal hreal
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ENNReal.ofReal_pow (norm_nonneg _),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, ofReal_norm, ofReal_norm] at h_enn
    exact h_enn
  have hmeas_alg : Measurable fun p : E ↦ ‖p.2 - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 := by
    have h1 : Measurable fun p : E ↦ p.2 := continuous_snd.measurable
    have h2 : Measurable fun p : E ↦ φ p.1 - Q₀ p.1 :=
      (hφ.comp continuous_fst.measurable).sub (Q₀.continuous.comp continuous_fst).measurable
    exact ((h1.sub h2).eNorm).pow_const 2
  have hint_Q_le_P : (∫⁻ p : E, ‖p.2‖ₑ ^ 2 ∂P) ≤
      ∫⁻ p : E, ‖p.2 - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 ∂P := by
    have h1 : (∫⁻ p : E, 2 * ‖p.2‖ₑ ^ 2 ∂P) ≤
        ∫⁻ p : E, ‖p.2 - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 + ‖(-p.2) - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 ∂P :=
      lintegral_mono hpara
    have hmeas_snd : Measurable fun p : E ↦ ‖p.2‖ₑ ^ 2 :=
      (continuous_snd.measurable.eNorm).pow_const 2
    have hneg_eq : (∫⁻ p : E, ‖(-p.2) - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 ∂P) =
        ∫⁻ p : E, ‖p.2 - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 ∂P := by
      have h1' : (∫⁻ p : E, ‖(-p.2) - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 ∂P) =
          ∫⁻ q : E, ‖q.2 - (φ q.1 - Q₀ q.1)‖ₑ ^ 2 ∂(P.map R) :=
        (lintegral_map hmeas_alg R.continuous.measurable).symm
      rw [h1', hPR_eq]
    rw [lintegral_const_mul (2 : ENNReal) hmeas_snd, lintegral_add_left hmeas_alg,
      hneg_eq, ← two_mul] at h1
    exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by norm_num)).1 h1
  have hint_Q_le : (∫⁻ f : C(UnitCube d, ℝ), ‖ι f - Q f‖ₑ ^ 2 ∂μ) ≤
      ∫⁻ f : C(UnitCube d, ℝ), ‖ι f - φ fun i ↦ L i f‖ₑ ^ 2 ∂μ := by
    have hL_eq : (∫⁻ f : C(UnitCube d, ℝ), ‖ι f - Q f‖ₑ ^ 2 ∂μ) = ∫⁻ p : E, ‖p.2‖ₑ ^ 2 ∂P := by
      have hmeas_snd : Measurable fun p : E ↦ ‖p.2‖ₑ ^ 2 :=
        (continuous_snd.measurable.eNorm).pow_const 2
      rw [lintegral_map hmeas_snd Ψ.continuous.measurable]
      rfl
    have hR_eq : (∫⁻ f : C(UnitCube d, ℝ), ‖ι f - φ fun i ↦ L i f‖ₑ ^ 2 ∂μ) =
        ∫⁻ p : E, ‖p.2 - (φ p.1 - Q₀ p.1)‖ₑ ^ 2 ∂P := by
      rw [lintegral_map hmeas_alg Ψ.continuous.measurable]
      refine lintegral_congr fun f ↦ ?_
      have hsub : (Ψ f).2 - (φ (Ψ f).1 - Q₀ (Ψ f).1) = ι f - φ fun i ↦ L i f := by
        change (ι f - Q f) - (φ (fun j ↦ L j f) - Q₀ (fun j ↦ L j f)) = _
        rw [hQ_eq f]
        abel
      rw [hsub]
    rw [hL_eq, hR_eq]
    exact hint_Q_le_P
  let F : Submodule ℝ (L2Cube d) := Submodule.span ℝ (Set.range v)
  have : FiniteDimensional ℝ F := FiniteDimensional.span_of_finite ℝ (Set.finite_range v)
  have hF_closed : IsClosed (F : Set (L2Cube d)) := Submodule.isClosed_of_finiteDimensional F
  let _ : CompleteSpace F := hF_closed.completeSpace_coe
  let _ : F.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace F
  have hF_fin : Module.finrank ℝ F ≤ n := by
    classical
    calc Module.finrank ℝ F
        ≤ (Set.range v).toFinset.card := finrank_span_le_card _
      _ ≤ Fintype.card (Fin m) := by rw [Set.toFinset_range]; exact Finset.card_image_le
      _ = m := Fintype.card_fin m
      _ ≤ n := hm_le
  let Proj : L2Cube d →L[ℝ] L2Cube d := F.starProjection
  have hQ_mem (f : C(UnitCube d, ℝ)) : Q f ∈ F := by
    simp only [Q, FunLike.coe_sum, Finset.sum_apply, ContinuousLinearMap.smulRight_apply]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hProj_le_Q (f : C(UnitCube d, ℝ)) : ‖ι f - Proj (ι f)‖ ^ 2 ≤ ‖ι f - Q f‖ ^ 2 := by
    have horth : ⟪ι f - Proj (ι f), Proj (ι f) - Q f⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact Submodule.inner_right_of_mem_orthogonal
        (Submodule.sub_mem F (Submodule.starProjection_apply_mem F (ι f)) (hQ_mem f))
        (F.sub_starProjection_mem_orthogonal (ι f))
    have hpyth : ‖ι f - Q f‖ ^ 2 = ‖ι f - Proj (ι f)‖ ^ 2 + ‖Proj (ι f) - Q f‖ ^ 2 := by
      rw [show ι f - Q f = (ι f - Proj (ι f)) + (Proj (ι f) - Q f) by abel,
        norm_add_sq (𝕜 := ℝ), horth, RCLike.zero_re, mul_zero, add_zero]
    linarith [sq_nonneg ‖Proj (ι f) - Q f‖]
  have hint_Q : Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖ι f - Q f‖ ^ 2) μ :=
    ((ι - Q).comp_memLp' hmem_μ).integrable_norm_pow (by norm_num)
  have hint_Proj : Integrable (fun f : C(UnitCube d, ℝ) ↦ ‖ι f - Proj (ι f)‖ ^ 2) μ :=
    (((ContinuousLinearMap.id ℝ (L2Cube d) - Proj).comp ι).comp_memLp' hmem_μ).integrable_norm_pow
      (by norm_num)
  have hnu_proj : (∫ z : L2Cube d, ‖z - Proj z‖ ^ 2 ∂(μ.map ι)) =
      ∫ f : C(UnitCube d, ℝ), ‖ι f - Proj (ι f)‖ ^ 2 ∂μ :=
    integral_map ι.continuous.aemeasurable
      ((continuous_norm.comp (continuous_id.sub Proj.continuous)).pow 2).aestronglyMeasurable
  have hreal_tail :
      (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) ≤
        ∫ f : C(UnitCube d, ℝ), ‖ι f - Q f‖ ^ 2 ∂μ := by
    have h1 := tail_le_integral_sub_starProjection_cube d hd ω hω_sym hμ n F hF_fin
    dsimp only at h1
    rw [show cubeEmbedL2 d = ι from rfl, show F.starProjection = Proj from rfl, hnu_proj] at h1
    exact h1.trans (integral_mono hint_Proj hint_Q hProj_le_Q)
  have hQ_enn : ENNReal.ofReal (∫ f : C(UnitCube d, ℝ), ‖ι f - Q f‖ ^ 2 ∂μ) =
      ∫⁻ f : C(UnitCube d, ℝ), ‖ι f - Q f‖ₑ ^ 2 ∂μ := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_Q (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact lintegral_congr fun f ↦ by rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hreal_tail).trans ?_
  rw [hQ_enn]
  exact hint_Q_le.trans (le_of_eq (lintegral_congr fun f ↦ rfl))

/-- **Exact $n$-th minimal average-case error (tail eigenvalue formula)** for any centered Gaussian
Borel probability measure $\mu$ on $C([0,1]^d, \mathbb{R})$ with covariance kernel $K_d^\omega$:
$$e^{\mathrm{avg}}(n, \tilde I_d) = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}.$$ -/
theorem avgCase_minErr_eq_sqrt_tail_of_measure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) (n : ℕ) :
    minAvgCaseErr d μ n =
      Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) := by
  have heq : eMinAvgCaseErrSq d μ n =
      ENNReal.ofReal (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) :=
    le_antisymm (eMinAvgCaseErrSq_le_of_measure d hd ω hω_sym hμ n)
      (le_eMinAvgCaseErrSq_of_measure d hd ω hω_sym hμ n)
  have hnn : 0 ≤ ∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0 :=
    tsum_nonneg fun k ↦ by split_ifs <;> [exact (periodicEigenvalue_pos d hd ω k).le; exact le_rfl]
  rw [minAvgCaseErr, heq, ENNReal.toReal_ofReal hnn]

/-- **Exact $n$-th minimal average-case error (tail eigenvalue formula)**:
$$e^{\mathrm{avg}}(n, \tilde I_d) = \Big(\sum_{k=n+1}^\infty \lambda_{k,d}\Big)^{1/2}.$$ -/
theorem avgCase_minErr_eq_sqrt_tail (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ))
    (n : ℕ) :
    minAvgCaseErr d (periodicGaussianMeasure d ω hω_reg) n =
      Real.sqrt (∑' k : ℕ, if n ≤ k then periodicEigenvalue d hd ω k else 0) :=
  avgCase_minErr_eq_sqrt_tail_of_measure d hd ω hω_sym
    (periodicGaussianMeasure_isMeanCovGaussianProcess d ω hω_reg) n

/-- **Exact $n$-th minimal average-case error equals worst-case $\Lambda^{\mathrm{all}}$ error**
for any centered Gaussian Borel probability measure $\mu$ on $C([0,1]^d, \mathbb{R})$ with
covariance kernel $K_d^\omega$. -/
theorem avgCase_minErr_eq_worstCase_all_of_measure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ) (n : ℕ) :
    minAvgCaseErr d μ n =
      minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d ω) n InfoClass.all := by
  rw [avgCase_minErr_eq_sqrt_tail_of_measure d hd ω hω_sym hμ n,
    minWorstCaseErr_all_periodicEmbeddingInfty d hd ω n]

/-- **Exact $n$-th minimal average-case error equals worst-case $\Lambda^{\mathrm{all}}$ error**:
$$e^{\mathrm{avg}}(n, \tilde I_d) = e(n, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}).$$ -/
theorem avgCase_minErr_eq_worstCase_all (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ))
    (n : ℕ) :
    minAvgCaseErr d (periodicGaussianMeasure d ω hω_reg) n =
      minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
        (periodicEmbeddingInfty d ω) n InfoClass.all :=
  avgCase_minErr_eq_worstCase_all_of_measure d hd ω hω_sym
    (periodicGaussianMeasure_isMeanCovGaussianProcess d ω hω_reg) n

end MinAvgErr

/-! ### 4. Information Complexity and Tractability Equivalence -/

section AvgTractability

/-- **Exact equality of average-case and worst-case $\Lambda^{\mathrm{all}}$ information
complexity** for any centered Gaussian measure $\mu$ on $C([0,1]^d, \mathbb{R})$ with covariance
kernel $K_d^\omega$. -/
theorem avgCase_infoComplexity_eq_of_measure (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    {μ : Measure C(UnitCube d, ℝ)} [IsProbabilityMeasure μ]
    (hμ : ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d ω) μ)
    (star : ErrorCriterion) (ε : ℝ) :
    avgInfoComplexity d μ star ε =
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d ω) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d ω)) ε := by
  rw [avgInfoComplexity, avgCase_initialErr_eq_of_measure d hd ω hω_sym hμ]
  congr 1
  exact funext (avgCase_minErr_eq_worstCase_all_of_measure d hd ω hω_sym hμ)

/-- **Exact equality of average-case and worst-case $\Lambda^{\mathrm{all}}$ information
complexity**:
$$n^{\mathrm{avg}, \star}(\varepsilon, \tilde I_d)
  = n^\star(\varepsilon, \mathrm{APP}_{\infty, d}; \Lambda^{\mathrm{all}}).$$ -/
theorem avgCase_infoComplexity_eq (d : ℕ) (hd : 1 ≤ d) (ω : (Fin d → ℤ) → ℝ)
    [Fact (∀ h, 0 < ω h ^ 2)] [Fact (Summable fun h ↦ (ω h ^ 2)⁻¹)]
    (hω_sym : ∀ h : Fin d → ℤ, ω (-h) = ω h)
    (hω_reg : ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ))
    (star : ErrorCriterion) (ε : ℝ) :
    avgInfoComplexity d (periodicGaussianMeasure d ω hω_reg) star ε =
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d ω) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d ω) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d ω)) ε :=
  avgCase_infoComplexity_eq_of_measure d hd ω hω_sym
    (periodicGaussianMeasure_isMeanCovGaussianProcess d ω hω_reg) star ε

/-- **Section 5 Average-Case vs. Worst-Case $\Lambda^{\mathrm{all}}$ Tractability Equivalence**
for any family of centered Gaussian Borel probability measures $\mu_d$ on $C([0,1]^d, \mathbb{R})$
with covariance kernels $K_d^{\omega_d}$. -/
theorem avgCase_tractability_iff_worstCase_all_of_measure (star : ErrorCriterion)
    (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (hω_sym : ∀ d (h : Fin d → ℤ), ω d (-h) = ω d h)
    (μ : (d : ℕ) → Measure C(UnitCube d, ℝ))
    [∀ d, IsProbabilityMeasure (μ d)]
    (hμ : ∀ d, ProbabilityTheory.IsMeanCovGaussianProcess
      (fun x (f : C(UnitCube d, ℝ)) ↦ f x) 0 (periodicRealKernelOnCube d (ω d)) (μ d)) :
    let nAvg : ℕ → ℝ → ℕ := fun d ε ↦
      if 1 ≤ d then avgInfoComplexity d (μ d) star ε else 0
    let nAll : ℕ → ℝ → ℕ := fun d ε ↦
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε
    (IsAlgSPT nAvg ↔ IsAlgSPT nAll) ∧
    (IsAlgPT nAvg ↔ IsAlgPT nAll) ∧
    (IsAlgQPT nAvg ↔ IsAlgQPT nAll) ∧
    (IsAlgWT nAvg ↔ IsAlgWT nAll) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsAlgSTWT nAvg s t ↔ IsAlgSTWT nAll s t)) ∧
    (IsAlgUWT nAvg ↔ IsAlgUWT nAll) ∧
    (IsExpSPT nAvg ↔ IsExpSPT nAll) ∧
    (IsExpPT nAvg ↔ IsExpPT nAll) ∧
    (IsExpQPT nAvg ↔ IsExpQPT nAll) ∧
    (IsExpWT nAvg ↔ IsExpWT nAll) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsExpSTWT nAvg s t ↔ IsExpSTWT nAll s t)) ∧
    (IsExpUWT nAvg ↔ IsExpUWT nAll) ∧
    algSPTExponent nAvg = algSPTExponent nAll ∧
    expSPTExponent nAvg = expSPTExponent nAll ∧
    algQPTExponent nAvg = algQPTExponent nAll ∧
    expQPTExponent nAvg = expQPTExponent nAll := by
  intro nAvg nAll
  have hEq :
      ∀ (d : ℕ) (ε : ℝ), 1 ≤ d → 0 < ε → ε < 1 → nAvg d ε = nAll d ε := fun d ε hd _ _ ↦ by
    simp only [nAvg, nAll, hd, ↓reduceIte]
    exact avgCase_infoComplexity_eq_of_measure d hd (ω d) (hω_sym d) (hμ d) star ε
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact exists₂_congr fun C p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₃_congr fun C p q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₂_congr fun C t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · intro s t _ _
    exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₄_congr fun α β _ _ ↦ forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₂_congr fun C p ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₃_congr fun C p q ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact exists₂_congr fun C t ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · intro s t _ _
    exact forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · exact forall₄_congr fun α β _ _ ↦ forall₂_congr fun δ _ ↦ exists_congr fun M ↦
      forall₅_congr fun d ε hd hε hε1 ↦ imp_congr_right fun _ ↦ by rw [hEq d ε hd hε hε1]
  · refine iInf_congr fun p ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl
  · refine iInf_congr fun p ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl
  · refine iInf_congr fun t ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl
  · refine iInf_congr fun t ↦ iInf_congr_Prop (exists_congr fun C ↦ and_congr_right fun _ ↦
      forall₅_congr fun d ε hd hε hε1 ↦ by rw [hEq d ε hd hε hε1]) fun _ ↦ rfl

/-- **Section 5 Average-Case vs. Worst-Case $\Lambda^{\mathrm{all}}$ Tractability Equivalence**:
for any error criterion `star : ErrorCriterion` and symmetric Hölder-regular weight family `ω`, all
twelve algebraic and exponential tractability notions (`SPT`, `PT`, `QPT`, `WT`, `(s,t)-WT`, `UWT`)
and all four tractability exponents (`algSPTExponent`, `expSPTExponent`, `algQPTExponent`,
`expQPTExponent`) coincide between average-case $L_2$ approximation $\tilde I$ on
$C([0,1]^d, \mathbb{R})$ and worst-case $\Lambda^{\mathrm{all}}$ approximation
$\mathrm{APP} = \{\mathrm{APP}_{\infty, d}\}_{d \ge 1}$. -/
theorem avgCase_tractability_iff_worstCase_all (star : ErrorCriterion)
    (ω : (d : ℕ) → (Fin d → ℤ) → ℝ)
    [∀ d, Fact (∀ h, 0 < ω d h ^ 2)]
    [∀ d, Fact (Summable fun h ↦ (ω d h ^ 2)⁻¹)]
    (hω_sym : ∀ d (h : Fin d → ℤ), ω d (-h) = ω d h)
    (hω_reg : ∀ d, ∃ γ : ℝ, 0 < γ ∧ γ ≤ 1 ∧
      Summable fun h : Fin d → ℤ ↦ (ω d h ^ 2)⁻¹ * ∑ j : Fin d, |(h j : ℝ)| ^ (2 * γ)) :
    let nAvg : ℕ → ℝ → ℕ := fun d ε ↦
      if 1 ≤ d then avgInfoComplexity d (periodicGaussianMeasure d (ω d) (hω_reg d))
        star ε else 0
    let nAll : ℕ → ℝ → ℕ := fun d ε ↦
      infoComplexity
        (fun n ↦ minWorstCaseErr ℂ (PeriodicSobolevSpace d (ω d)) (UnitAddTorus (Fin d))
          (periodicEmbeddingInfty d (ω d)) n InfoClass.all)
        star (initialErr ℂ (periodicEmbeddingInfty d (ω d))) ε
    (IsAlgSPT nAvg ↔ IsAlgSPT nAll) ∧
    (IsAlgPT nAvg ↔ IsAlgPT nAll) ∧
    (IsAlgQPT nAvg ↔ IsAlgQPT nAll) ∧
    (IsAlgWT nAvg ↔ IsAlgWT nAll) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsAlgSTWT nAvg s t ↔ IsAlgSTWT nAll s t)) ∧
    (IsAlgUWT nAvg ↔ IsAlgUWT nAll) ∧
    (IsExpSPT nAvg ↔ IsExpSPT nAll) ∧
    (IsExpPT nAvg ↔ IsExpPT nAll) ∧
    (IsExpQPT nAvg ↔ IsExpQPT nAll) ∧
    (IsExpWT nAvg ↔ IsExpWT nAll) ∧
    (∀ s t : ℝ, 0 < s → 0 < t → (IsExpSTWT nAvg s t ↔ IsExpSTWT nAll s t)) ∧
    (IsExpUWT nAvg ↔ IsExpUWT nAll) ∧
    algSPTExponent nAvg = algSPTExponent nAll ∧
    expSPTExponent nAvg = expSPTExponent nAll ∧
    algQPTExponent nAvg = algQPTExponent nAll ∧
    expQPTExponent nAvg = expQPTExponent nAll :=
  avgCase_tractability_iff_worstCase_all_of_measure star ω hω_sym
    (fun d ↦ periodicGaussianMeasure d (ω d) (hω_reg d))
    (fun d ↦ periodicGaussianMeasure_isMeanCovGaussianProcess d (ω d) (hω_reg d))

end AvgTractability

end Papers.arxiv_2304_14748
