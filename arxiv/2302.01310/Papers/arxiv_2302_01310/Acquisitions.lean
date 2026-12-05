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

public import Papers.arxiv_2302_01310.Model

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Kernel.CondDistrib

/-!
# C-MOKG Acquisition Functions, Residual Uncertainty, Approximations, and Regret

Definitions and structural bridges for the single-objective knowledge gradient
(`eq:knowledge-gradient`), multi-objective and cost-weighted knowledge gradient acquisition
functions (`eq:mokg`, `eq:mokg-e`, `eq:mokg-costs`, `eq:app-cmokg`), residual uncertainty
(`defn:app-resid-uncert`), discrete and
quasi-Monte-Carlo approximations (`eq:mokg-discrete`–`eq:mokg-e-discrete`), the R2 and Bayesian
regret performance metrics (`eq:bayes-regret`–`eq:bayes-regret-mc-pt2`), $\eta$-quasi-SUR
sequential designs (`eq:app-quasi-sur`), and posterior-mean recommendations
(`eq:kg-recommendations`, `eq:app-cmokg-recommendations`).

## Main declarations

* Acquisition functions: `mokgOf`, `kgOf`, `cmokgOf`, `mokgExpOf`, `cmokgExpOf`, `cmokgAt`,
  `cmokgExpAt`, `supCmokgAt`, `supCmokgExpAt`.
* Residual uncertainty: `residUncertOf`, `residUncertAt`, `residUncertExpAt`,
  `residUncertAt_ae_eq_condExp`.
* Discrete and qMC approximations: `gpStepMean_scalarized_affine`, `mokgDiscreteOf`,
  `cmokgDiscreteOf`, `cmokgDiscreteQmcOf`, `iSup_cmokgDiscreteOf_eq`.
* Regret, recommendations, and quasi-SUR designs: `r2Metric`, `recUtility`, `bayesRegret`,
  `bayesRegret_nonneg`, `bayesRegretMcApprox`, `IsRecMaximizer`, `exists_isRecMaximizer`,
  `IsQuasiSurRandom`, `IsQuasiSurExpectation`.
-/

public section

noncomputable section

open Filter Finset Matrix MeasureTheory Optimization ProbabilityTheory Set TopologicalSpace
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2302_01310

/-! ### 1. C-MOKG Acquisition Functions and Residual Uncertainty -/

section Acquisitions

variable {X : Type*} {M : ℕ}

/-- Multi-objective knowledge gradient `α_MOKG(x, m; λ)` for a GP posterior `(μ, K)` and noise
standard deviations `σ` (`eq:mokg`). -/
def mokgOf (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∫ y, maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam
    ∂gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal) -
  maxScalarized μ lam

theorem mokgOf_def (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) :
    mokgOf μ K σ x m lam =
      (∫ y, maxScalarized (gpStepMean μ K x m ((σ m) ^ 2) y) lam
        ∂gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal) -
      maxScalarized μ lam := by rfl

/-- Single-objective knowledge gradient `α_KG(x)` (`eq:knowledge-gradient`) as the `M = 1`
specialization of `mokgOf` with unit preference vector `λ = (1)`. -/
def kgOf (μ : X → EuclideanSpace ℝ (Fin 1)) (K : X → X → Matrix (Fin 1) (Fin 1) ℝ)
    (σ : Fin 1 → ℝ) (x : X) : ℝ :=
  mokgOf μ K σ x 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ))

theorem kgOf_def (μ : X → EuclideanSpace ℝ (Fin 1)) (K : X → X → Matrix (Fin 1) (Fin 1) ℝ)
    (σ : Fin 1 → ℝ) (x : X) :
    kgOf μ K σ x = mokgOf μ K σ x 0 (WithLp.toLp 2 fun _ : Fin 1 ↦ (1 : ℝ)) := by rfl

/-- Cost-weighted multi-objective knowledge gradient `α_{C-MOKG}(x, m; λ, c) = c_m⁻¹ α_MOKG`
(`eq:mokg-costs-r`, `eq:app-cmokg-r`). -/
def cmokgOf (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (c m)⁻¹ * mokgOf μ K σ x m lam

theorem cmokgOf_def (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) :
    cmokgOf μ K σ c x m lam = (c m)⁻¹ * mokgOf μ K σ x m lam := by rfl

/-- Expectation-over-scalarizations MOKG `ᾱ_MOKG(x, m) = E_{λ ~ ρ}[α_MOKG(x, m; λ)]`
(`eq:mokg-e`). -/
def mokgExpOf (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (x : X) (m : Fin M) : ℝ :=
  ∫ lam, mokgOf μ K σ x m lam ∂ρ

theorem mokgExpOf_def (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (x : X) (m : Fin M) :
    mokgExpOf ρ μ K σ x m = ∫ lam, mokgOf μ K σ x m lam ∂ρ := by rfl

/-- Expectation-over-scalarizations C-MOKG `ᾱ_{C-MOKG}(x, m; c)` (`eq:mokg-costs-e`,
`eq:app-cmokg-e`). -/
def cmokgExpOf (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (x : X) (m : Fin M) : ℝ :=
  ∫ lam, cmokgOf μ K σ c x m lam ∂ρ

theorem cmokgExpOf_def (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (x : X) (m : Fin M) :
    cmokgExpOf ρ μ K σ c x m = ∫ lam, cmokgOf μ K σ c x m lam ∂ρ := by rfl

theorem cmokgExpOf_eq_inv_mul_mokgExpOf (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (x : X) (m : Fin M) :
    cmokgExpOf ρ μ K σ c x m = (c m)⁻¹ * mokgExpOf ρ μ K σ x m := by
  simp [cmokgExpOf, cmokgOf, mokgExpOf, integral_const_mul]

/-- Residual uncertainty `H(ν, μ; λ) = E_{γ ~ ν}[max_{x'} λ · γ(x')] - max_{x'} λ · μ(x')`
(`defn:app-resid-uncert`). -/
def residUncertOf [TopologicalSpace X]
    (ν : Measure C(X, EuclideanSpace ℝ (Fin M)))
    (μ : X → EuclideanSpace ℝ (Fin M)) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∫ γ, maxScalarized γ lam ∂ν) - maxScalarized μ lam

theorem residUncertOf_def [TopologicalSpace X]
    (ν : Measure C(X, EuclideanSpace ℝ (Fin M)))
    (μ : X → EuclideanSpace ℝ (Fin M)) (lam : EuclideanSpace ℝ (Fin M)) :
    residUncertOf ν μ lam = (∫ γ, maxScalarized γ lam ∂ν) - maxScalarized μ lam := by rfl

section StageN

variable {Ω : Type*}

/-- Stage-`n` C-MOKG acquisition value `α_{C-MOKG}^n(x, m; λ, c)` evaluated at the realized history
`histVal n ω`. -/
def cmokgAt [TopologicalSpace X] (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  cmokgOf (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
    (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) σ c x m lam

theorem cmokgAt_def [TopologicalSpace X] (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) :
    cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m lam =
      cmokgOf (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) σ c x m lam := by rfl

/-- Stage-`n` expectation-over-scalarizations C-MOKG `ᾱ_{C-MOKG}^n(x, m; c)`. -/
def cmokgExpAt [TopologicalSpace X] (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (x : X) (m : Fin M) : ℝ :=
  cmokgExpOf ρ (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
    (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) σ c x m

theorem cmokgExpAt_def [TopologicalSpace X] (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (x : X) (m : Fin M) :
    cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω x m =
      cmokgExpOf ρ (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
        (postCov K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) σ c x m := by rfl

/-- Uniform supremum `sup_{x ∈ X, m ∈ [M]} α_{C-MOKG}^n(x, m; λ, c)`. -/
def supCmokgAt [TopologicalSpace X] (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  ⨆ p : X × Fin M, cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam

theorem supCmokgAt_def [TopologicalSpace X] (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (lam : EuclideanSpace ℝ (Fin M)) :
    supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω lam =
      ⨆ p : X × Fin M, cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 lam := by rfl

/-- Uniform supremum `sup_{x ∈ X, m ∈ [M]} ᾱ_{C-MOKG}^n(x, m; c)`. -/
def supCmokgExpAt [TopologicalSpace X] (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) : ℝ :=
  ⨆ p : X × Fin M, cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2

theorem supCmokgExpAt_def [TopologicalSpace X] (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) :
    supCmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω =
      ⨆ p : X × Fin M, cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω p.1 p.2 := by rfl

/-- Stage-`n` residual uncertainty `H_n(λ)` computed via the regular conditional distribution
`condDistrib f (histVal n) P` (`defn:app-resid-uncert`). -/
def residUncertAt [MetricSpace X] [CompactSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  have := standardBorel_continuousMap_euclidean X (Fin M)
  residUncertOf
    (condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
      (histVal f lamSeq εSeq xRule mRule n ω))
    (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) lam

theorem residUncertAt_def [MetricSpace X] [CompactSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) (lam : EuclideanSpace ℝ (Fin M)) :
    residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam =
      (have := standardBorel_continuousMap_euclidean X (Fin M)
       residUncertOf
         (condDistrib f (histVal f lamSeq εSeq xRule mRule n) P
           (histVal f lamSeq εSeq xRule mRule n ω))
         (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω)) lam) := by rfl

/-- Stage-`n` expectation-over-scalarizations residual uncertainty
`H̄_n = E_{λ ~ ρ}[H_n(λ)]` (`defn:app-resid-uncert`). -/
def residUncertExpAt [MetricSpace X] [CompactSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) : ℝ :=
  ∫ lam, residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam ∂ρ

theorem residUncertExpAt_def [MetricSpace X] [CompactSpace X] [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P]
    (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (n : ℕ) (ω : Ω) :
    residUncertExpAt P ρ f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω =
      ∫ lam, residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam ∂ρ := by rfl

/-- Bridge between the regular-conditional-distribution residual uncertainty `residUncertAt` and
Bochner conditional expectation `P[max_{x'} λ · f(x') | ℱ_n] - max_{x'} λ · μ_n(x')`. -/
theorem residUncertAt_ae_eq_condExp
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → C(X, EuclideanSpace ℝ (Fin M))}
    {μ₀ : X → EuclideanSpace ℝ (Fin M)} {K₀ : X → X → Matrix (Fin M) (Fin M) ℝ}
    {σ : Fin M → ℝ}
    {lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)} {εSeq : ℕ → Ω → Fin M → ℝ}
    {xRule : ∀ n, Hist M n → X} {mRule : ∀ n, Hist M n → Fin M}
    (hf : Measurable f) (hgp : IsMeanCovMultiGaussianProcess (fun x ω ↦ f ω x) μ₀ K₀ P)
    (hlam : ∀ k, Measurable (lamSeq k)) (hε : ∀ k, Measurable (εSeq k))
    (hx : ∀ n, Measurable (xRule n)) (hm : ∀ n, Measurable (mRule n))
    (n : ℕ) (lam : EuclideanSpace ℝ (Fin M)) :
    (fun ω ↦ residUncertAt P f μ₀ K₀ σ lamSeq εSeq xRule mRule n ω lam) =ᵐ[P]
      fun ω ↦ P[fun ω' ↦ maxScalarized (f ω') lam | obsFiltration hf hlam hε hx hm n] ω -
        maxScalarized (postMean μ₀ K₀ σ xRule mRule n (histVal f lamSeq εSeq xRule mRule n ω))
          lam := by
  have := standardBorel_continuousMap_euclidean X (Fin M)
  have hgl : HasGaussianLaw f P := hgp.hasGaussianLaw_continuousMap
  have hint : Integrable (fun ω ↦ maxScalarized (f ω) lam) P := by
    refine ((hgl.memLp_norm_continuousMap (p := 1) (by simp)).integrable le_rfl |>.const_mul
      ‖lam‖).mono' ((continuous_maxScalarized_path lam).measurable.comp hf).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    simpa [Real.norm_eq_abs] using abs_maxScalarized_le_mul_norm (f ω) lam
  have hcd := condExp_ae_eq_integral_condDistrib
    (f := fun γ : C(X, EuclideanSpace ℝ (Fin M)) ↦ maxScalarized γ lam)
    (measurable_histVal hf hlam hε hx hm n) hf.aemeasurable
    (continuous_maxScalarized_path lam).stronglyMeasurable hint
  filter_upwards [hcd] with ω hω
  simp only [residUncertAt, residUncertOf, obsFiltration_apply]
  rw [hω]

end StageN

end Acquisitions

/-! ### 2. Discrete / qMC Approximations, R2 / Bayesian Regret, Quasi-SUR, and Recommendations -/

section DiscreteAndRegret

variable {X : Type*} {M : ℕ}

/-- Affine formula for the scalarized one-step posterior mean (`eq:mokg-discrete-2`):
`λ · μ_{n+}(x'; x, m, y)` is an affine function of `y` with slope
`(λ · K_{:, m}(x', x)) / (K_{m,m}(x, x) + σ_m²)`. -/
theorem gpStepMean_scalarized_affine
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (x x' : X) (m : Fin M) (y : ℝ) (lam : EuclideanSpace ℝ (Fin M)) :
    linearScalarize lam (gpStepMean μ K x m ((σ m) ^ 2) y x') =
      linearScalarize lam (μ x') +
        (∑ i : Fin M, lam i * K x' x i m) *
          ((y - (μ x).ofLp m) / (K x x m m + (σ m) ^ 2)) := by
  simp only [linearScalarize_apply, gpStepMean_apply]
  calc ∑ i : Fin M, lam i *
          ((μ x').ofLp i + K x' x i m / (K x x m m + (σ m) ^ 2) * (y - (μ x).ofLp m))
      = ∑ i : Fin M, (lam i * (μ x').ofLp i +
          (lam i * K x' x i m) * ((y - (μ x).ofLp m) / (K x x m m + (σ m) ^ 2))) := by
        refine Finset.sum_congr rfl fun i _ ↦ by ring
    _ = (∑ i : Fin M, lam i * (μ x').ofLp i) +
        (∑ i : Fin M, lam i * K x' x i m) * ((y - (μ x).ofLp m) / (K x x m m + (σ m) ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_mul]

/-- Discrete approximation `α̂_MOKG(x, m; λ)` over a finite subset `Xdisc ⊆ X` (`eq:mokg-discrete`).
-/
def mokgDiscreteOf (Xdisc : Finset X)
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ : Fin M → ℝ) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (∫ y, (⨆ x' : Xdisc, linearScalarize lam (gpStepMean μ K x m ((σ m) ^ 2) y x'.1))
    ∂gaussianReal ((μ x).ofLp m) (K x x m m + (σ m) ^ 2).toNNReal) -
  (⨆ x' : Xdisc, linearScalarize lam (μ x'.1))

/-- Cost-weighted discrete approximation `α̂_{C-MOKG}(x, m; λ, c) = c_m⁻¹ α̂_MOKG(x, m; λ)`
(`eq:cmokg-discrete`). -/
def cmokgDiscreteOf (Xdisc : Finset X)
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (x : X) (m : Fin M) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  (c m)⁻¹ * mokgDiscreteOf Xdisc μ K σ x m lam

/-- Quasi-Monte-Carlo approximation `Q⁻¹ ∑_j α̂_{C-MOKG}(x, m; λ^{(j)}, c)` (`eq:mokg-e-discrete`).
-/
def cmokgDiscreteQmcOf {Q : ℕ} (Xdisc : Finset X)
    (lams : Fin Q → EuclideanSpace ℝ (Fin M))
    (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (x : X) (m : Fin M) : ℝ :=
  (Q : ℝ)⁻¹ * ∑ j : Fin Q, cmokgDiscreteOf Xdisc μ K σ c x m (lams j)

/-- Decoupled optimization identity (`eq:cmokg-discrete`): maximizing `α̂_{C-MOKG}(x, m; λ, c)`
over `(x, m)` factors into maximizing `α̂_MOKG(x, m; λ)` over `x` for each `m` and dividing by
`c_m`. -/
theorem iSup_cmokgDiscreteOf_eq [Nonempty X] [NeZero M]
    (Xdisc : Finset X) (μ : X → EuclideanSpace ℝ (Fin M)) (K : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (hc : ∀ m, 0 < c m) (lam : EuclideanSpace ℝ (Fin M))
    (hbdd : ∀ m, BddAbove (Set.range fun x : X ↦ mokgDiscreteOf Xdisc μ K σ x m lam)) :
    (⨆ p : X × Fin M, cmokgDiscreteOf Xdisc μ K σ c p.1 p.2 lam) =
      ⨆ m : Fin M, (c m)⁻¹ * ⨆ x : X, mokgDiscreteOf Xdisc μ K σ x m lam := by
  have hbdd_prod : BddAbove (Set.range fun p : X × Fin M ↦
      cmokgDiscreteOf Xdisc μ K σ c p.1 p.2 lam) := by
    have hfin : (Set.range fun m : Fin M ↦
        (c m)⁻¹ * ⨆ x : X, mokgDiscreteOf Xdisc μ K σ x m lam).Finite := Set.finite_range _
    obtain ⟨B, hB⟩ := hfin.bddAbove
    refine ⟨B, ?_⟩
    rintro _ ⟨⟨x, m⟩, rfl⟩
    calc cmokgDiscreteOf Xdisc μ K σ c x m lam
        = (c m)⁻¹ * mokgDiscreteOf Xdisc μ K σ x m lam := rfl
      _ ≤ (c m)⁻¹ * ⨆ x' : X, mokgDiscreteOf Xdisc μ K σ x' m lam :=
          mul_le_mul_of_nonneg_left (le_ciSup (hbdd m) x) (inv_nonneg.2 (hc m).le)
      _ ≤ B := hB ⟨m, rfl⟩
  have hbdd_m : BddAbove (Set.range fun m : Fin M ↦
      (c m)⁻¹ * ⨆ x : X, mokgDiscreteOf Xdisc μ K σ x m lam) := (Set.finite_range _).bddAbove
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun ⟨x, m⟩ ↦ ?_
    calc cmokgDiscreteOf Xdisc μ K σ c x m lam
        = (c m)⁻¹ * mokgDiscreteOf Xdisc μ K σ x m lam := rfl
      _ ≤ (c m)⁻¹ * ⨆ x' : X, mokgDiscreteOf Xdisc μ K σ x' m lam :=
          mul_le_mul_of_nonneg_left (le_ciSup (hbdd m) x) (inv_nonneg.2 (hc m).le)
      _ ≤ ⨆ m' : Fin M, (c m')⁻¹ * ⨆ x' : X, mokgDiscreteOf Xdisc μ K σ x' m' lam :=
          le_ciSup hbdd_m m
  · refine ciSup_le fun m ↦ ?_
    rw [Real.mul_iSup_of_nonneg (inv_nonneg.2 (hc m).le)]
    refine ciSup_le fun x ↦ ?_
    exact le_ciSup hbdd_prod (x, m)

/-- R2 expected-utility indicator `R2(S) = E_{λ ~ ρ}[max_{x ∈ S} λ · f*(x)]` (Section 5). -/
def r2Metric (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (fTrue : X → EuclideanSpace ℝ (Fin M)) (S : Set X) : ℝ :=
  ∫ lam, (⨆ x : S, linearScalarize lam (fTrue x.1)) ∂ρ

/-- True scalarized utility `U_N(λ) = λ · f*(x*_{N, λ})` of a recommendation rule `xRec`
(Section 5). -/
def recUtility (fTrue : X → EuclideanSpace ℝ (Fin M))
    (xRec : EuclideanSpace ℝ (Fin M) → X) (lam : EuclideanSpace ℝ (Fin M)) : ℝ :=
  linearScalarize lam (fTrue (xRec lam))

/-- Bayesian regret `R_N = E_{λ ~ ρ}[max_{x ∈ X} λ · f*(x) - U_N(λ)]` (`eq:bayes-regret`). -/
def bayesRegret (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (fTrue : X → EuclideanSpace ℝ (Fin M)) (xRec : EuclideanSpace ℝ (Fin M) → X) : ℝ :=
  ∫ lam, (maxScalarized fTrue lam - recUtility fTrue xRec lam) ∂ρ

theorem bayesRegret_nonneg [TopologicalSpace X] [CompactSpace X]
    (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (fTrue : C(X, EuclideanSpace ℝ (Fin M))) (xRec : EuclideanSpace ℝ (Fin M) → X) :
    0 ≤ bayesRegret ρ fTrue xRec :=
  integral_nonneg fun lam ↦ sub_nonneg.2 (le_maxScalarized fTrue lam (xRec lam))

/-- Quasi-Monte-Carlo approximation to `bayesRegret` (`eq:bayes-regret-mc-pt1` minus
`eq:bayes-regret-mc-pt2`). -/
def bayesRegretMcApprox {Nlam : ℕ} (lams : Fin Nlam → EuclideanSpace ℝ (Fin M))
    (fTrue : X → EuclideanSpace ℝ (Fin M)) (paretoTrue : Finset X)
    (xRec : Fin Nlam → X) : ℝ :=
  ((Nlam : ℝ)⁻¹ * ∑ j : Fin Nlam, ⨆ x : paretoTrue, linearScalarize (lams j) (fTrue x.1)) -
  ((Nlam : ℝ)⁻¹ * ∑ j : Fin Nlam, linearScalarize (lams j) (fTrue (xRec j)))

/-- Posterior-mean recommendation maximizer predicate `x* ∈ argmax_{x ∈ X} λ · μ(x)`
(`eq:kg-recommendations`, `eq:app-cmokg-recommendations`). -/
def IsRecMaximizer (μ : X → EuclideanSpace ℝ (Fin M)) (lam : EuclideanSpace ℝ (Fin M))
    (xStar : X) : Prop :=
  linearScalarize lam (μ xStar) = maxScalarized μ lam

@[simp]
theorem isRecMaximizer_iff (μ : X → EuclideanSpace ℝ (Fin M)) (lam : EuclideanSpace ℝ (Fin M))
    (xStar : X) :
    IsRecMaximizer μ lam xStar ↔ linearScalarize lam (μ xStar) = maxScalarized μ lam := by rfl

theorem exists_isRecMaximizer [TopologicalSpace X] [CompactSpace X] [Nonempty X]
    (μ : C(X, EuclideanSpace ℝ (Fin M))) (lam : EuclideanSpace ℝ (Fin M)) :
    ∃ xStar : X, IsRecMaximizer μ lam xStar :=
  exists_eq_maxScalarized μ lam

/-- `η`-quasi-SUR sequential design condition for C-MOKG with random scalarizations
(`eq:app-quasi-sur-1`). -/
def IsQuasiSurRandom {Ω : Type*} [TopologicalSpace X]
    [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (η : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ n, ∀ᵐ ω ∂P,
      supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω (lamSeq n ω) - η n <
        cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (lamSeq n ω)

theorem isQuasiSurRandom_iff {Ω : Type*} [TopologicalSpace X]
    [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (η : ℕ → ℝ) :
    IsQuasiSurRandom P f μ₀ K₀ σ c lamSeq εSeq xRule mRule η ↔
      (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ ω ∂P,
          supCmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω (lamSeq n ω) - η n <
            cmokgAt f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
              (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
              (mRule n (histVal f lamSeq εSeq xRule mRule n ω))
              (lamSeq n ω) := by rfl

/-- `η`-quasi-SUR sequential design condition for C-MOKG with expectation over scalarizations
(`eq:app-quasi-sur-2`). -/
def IsQuasiSurExpectation {Ω : Type*} [TopologicalSpace X]
    [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (η : ℕ → ℝ) : Prop :=
  (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
    ∀ n, ∀ᵐ ω ∂P,
      supCmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω - η n <
        cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
          (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
          (mRule n (histVal f lamSeq εSeq xRule mRule n ω))

theorem isQuasiSurExpectation_iff {Ω : Type*} [TopologicalSpace X]
    [MeasurableSpace Ω] (P : Measure Ω)
    (ρ : Measure (EuclideanSpace ℝ (Fin M)))
    (f : Ω → C(X, EuclideanSpace ℝ (Fin M)))
    (μ₀ : X → EuclideanSpace ℝ (Fin M)) (K₀ : X → X → Matrix (Fin M) (Fin M) ℝ)
    (σ c : Fin M → ℝ) (lamSeq : ℕ → Ω → EuclideanSpace ℝ (Fin M)) (εSeq : ℕ → Ω → Fin M → ℝ)
    (xRule : ∀ n, Hist M n → X) (mRule : ∀ n, Hist M n → Fin M)
    (η : ℕ → ℝ) :
    IsQuasiSurExpectation P ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule η ↔
      (∀ n, 0 ≤ η n) ∧ Tendsto η atTop (𝓝 0) ∧
        ∀ n, ∀ᵐ ω ∂P,
          supCmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω - η n <
            cmokgExpAt ρ f μ₀ K₀ σ c lamSeq εSeq xRule mRule n ω
              (xRule n (histVal f lamSeq εSeq xRule mRule n ω))
              (mRule n (histVal f lamSeq εSeq xRule mRule n ω)) := by rfl

end DiscreteAndRegret

end Papers.arxiv_2302_01310
