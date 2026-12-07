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

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Moments.Variance
public import PaperLib.Probability.Filtering.EnsembleFilter

/-!
# Core Definitions for Tempering and Entropic Mirror Descent

Core mathematical definitions and API lemmas for *A connection between Tempering and Entropic
Mirror Descent* (`arXiv:2310.11914v3`), stated on canonical `Mathlib` and `PaperLib`
carriers (`MeasureTheory.Measure`, `InformationTheory.klDiv`, `ProbabilityTheory.variance`, and
`ProbabilityTheory.effectiveSampleSize`).

## Main declarations

* `Papers.arxiv_2310_11914.HasFirstVariationOn`: First variation of a functional on a convex
  set of measures.
* `Papers.arxiv_2310_11914.bregmanDivOn`: $\phi$-Bregman divergence on measures.
* `Papers.arxiv_2310_11914.IsRelativelySmoothOn`,
  `Papers.arxiv_2310_11914.IsRelativelyStronglyConvexOn`: Relative smoothness and relative
  strong convexity with respect to a reference functional $\phi$.
* `Papers.arxiv_2310_11914.IsMirrorDescentStep`: Proximal Bregman mirror descent update.
* `Papers.arxiv_2310_11914.negEntropy`: Differential negative entropy relative to a reference
  measure.
* `Papers.arxiv_2310_11914.logDensityRatio`, `Papers.arxiv_2310_11914.logPartition`,
  `Papers.arxiv_2310_11914.temperedMeasure`, `Papers.arxiv_2310_11914.temperingFisherInfo`:
  Exponential-family tempering path, log-partition function, and Fisher information.
* `Papers.arxiv_2310_11914.stepSizeOfSchedule`, `Papers.arxiv_2310_11914.scheduleOfStepSize`:
  Bijection between tempering temperature schedules and mirror descent step sizes.
* `Papers.arxiv_2310_11914.rateCoeffGeneral`, `Papers.arxiv_2310_11914.rateCoeffDecreasing`:
  Convergence rate coefficients for mirror descent with varying step sizes.
* `Papers.arxiv_2310_11914.smcWeight`, `Papers.arxiv_2310_11914.effectiveSampleSize`,
  `Papers.arxiv_2310_11914.empiricalKL`, `Papers.arxiv_2310_11914.empiricalFisherInfo`,
  `Papers.arxiv_2310_11914.empiricalParticleMeasure`, `Papers.arxiv_2310_11914.kdeEstimate`:
  Sequential Monte Carlo weights, effective sample size, empirical estimators, and particle
  approximations.

## Source correspondence

* `def:first_var`, `eq:first_var` (`main_arxiv.tex:142-150`): `HasFirstVariationOn`.
* `eq:breg_probas` (`main_arxiv.tex:152-159`): `bregmanDivOn`.
* `eq:prox_algo` (`main_arxiv.tex:162-164`): `IsMirrorDescentStep`.
* `eq:entropy` (`main_arxiv.tex:174-176`): `negEntropy`.
* `prop:rate_md`, `eq:rate_md` (`main_arxiv.tex:191-201`, `724`, `763`): `rateCoeffGeneral`,
  `rateCoeffDecreasing`.
* `eq:tempering`, `eq:connection_lambda_gamma`, `eq:exp_fam` (`main_arxiv.tex:226-260`,
  `790-804`): `logDensityRatio`, `logPartition`, `temperedMeasure`, `temperingFisherInfo`,
  `stepSizeOfSchedule`, `scheduleOfStepSize`.
* `eq:smc_weight`, `eq:kde_pmd`, `eq:kde_srais` (`main_arxiv.tex:399-473`, `883`, `906`, `957`):
  `smcWeight`, `effectiveSampleSize`, `empiricalKL`, `empiricalFisherInfo`,
  `empiricalParticleMeasure`, `kdeEstimate`.
-/

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2310_11914

@[expose] public section

noncomputable section

section MeasureMirrorDescent

variable {α : Type*} [MeasurableSpace α]

/-- First variation of a functional `F : Measure α → ℝ` at `ν` on a set `C` of measures:
for every `μ ∈ C`, the directional right derivative of `F` along `(1 - ε) • ν + ε • μ` at
`ε = 0⁺` equals `∫ x, g x ∂μ - ∫ x, g x ∂ν`. -/
def HasFirstVariationOn (F : Measure α → ℝ) (C : Set (Measure α)) (ν : Measure α)
    (g : α → ℝ) : Prop :=
  ∀ μ ∈ C,
    HasDerivWithinAt
      (fun ε : ℝ ↦
        F (ENNReal.ofReal (1 - ε) • ν + ENNReal.ofReal ε • μ))
      (∫ x, g x ∂μ - ∫ x, g x ∂ν) (Set.Ici 0) 0

theorem hasFirstVariationOn_def (F : Measure α → ℝ) (C : Set (Measure α)) (ν : Measure α)
    (g : α → ℝ) :
    HasFirstVariationOn F C ν g =
      ∀ μ ∈ C,
        HasDerivWithinAt
          (fun ε : ℝ ↦
            F (ENNReal.ofReal (1 - ε) • ν + ENNReal.ofReal ε • μ))
          (∫ x, g x ∂μ - ∫ x, g x ∂ν) (Set.Ici 0) 0 :=
  rfl

@[simp]
theorem hasFirstVariationOn_iff {F : Measure α → ℝ} {C : Set (Measure α)} {ν : Measure α}
    {g : α → ℝ} :
    HasFirstVariationOn F C ν g ↔
      ∀ μ ∈ C,
        HasDerivWithinAt
          (fun ε : ℝ ↦
            F (ENNReal.ofReal (1 - ε) • ν + ENNReal.ofReal ε • μ))
          (∫ x, g x ∂μ - ∫ x, g x ∂ν) (Set.Ici 0) 0 :=
  Iff.rfl

/-- The `φ`-Bregman divergence `B_φ(ν | μ) = φ(ν) - φ(μ) - (∫ g dν - ∫ g dμ)` induced by a
functional `φ : Measure α → ℝ` and a first-variation representative `g = ∇φ(μ)`. -/
def bregmanDivOn (φ : Measure α → ℝ) (g : α → ℝ) (ν μ : Measure α) : ℝ :=
  φ ν - φ μ - (∫ x, g x ∂ν - ∫ x, g x ∂μ)

theorem bregmanDivOn_def (φ : Measure α → ℝ) (g : α → ℝ) (ν μ : Measure α) :
    bregmanDivOn φ g ν μ = φ ν - φ μ - (∫ x, g x ∂ν - ∫ x, g x ∂μ) :=
  rfl

@[simp]
theorem bregmanDivOn_apply (φ : Measure α → ℝ) (g : α → ℝ) (ν μ : Measure α) :
    bregmanDivOn φ g ν μ = φ ν - φ μ - (∫ x, g x ∂ν - ∫ x, g x ∂μ) :=
  rfl

theorem bregmanDivOn_self (φ : Measure α → ℝ) (g : α → ℝ) (μ : Measure α) :
    bregmanDivOn φ g μ μ = 0 := by
  simp

/-- Relative `L`-smoothness of `F` with respect to `φ` on `C` using first-variation fields
`gradF` and `gradφ`: `B_F(ν | μ) ≤ L * B_φ(ν | μ)` for all `ν, μ ∈ C`. -/
def IsRelativelySmoothOn (F φ : Measure α → ℝ) (gradF gradφ : Measure α → α → ℝ)
    (C : Set (Measure α)) (L : ℝ) : Prop :=
  ∀ ν ∈ C, ∀ μ ∈ C,
    bregmanDivOn F (gradF μ) ν μ ≤ L * bregmanDivOn φ (gradφ μ) ν μ

theorem isRelativelySmoothOn_def (F φ : Measure α → ℝ) (gradF gradφ : Measure α → α → ℝ)
    (C : Set (Measure α)) (L : ℝ) :
    IsRelativelySmoothOn F φ gradF gradφ C L =
      ∀ ν ∈ C, ∀ μ ∈ C,
        bregmanDivOn F (gradF μ) ν μ ≤ L * bregmanDivOn φ (gradφ μ) ν μ :=
  rfl

@[simp]
theorem isRelativelySmoothOn_iff {F φ : Measure α → ℝ} {gradF gradφ : Measure α → α → ℝ}
    {C : Set (Measure α)} {L : ℝ} :
    IsRelativelySmoothOn F φ gradF gradφ C L ↔
      ∀ ν ∈ C, ∀ μ ∈ C,
        bregmanDivOn F (gradF μ) ν μ ≤ L * bregmanDivOn φ (gradφ μ) ν μ :=
  Iff.rfl

/-- Relative `l`-strong convexity of `F` with respect to `φ` on `C` using first-variation fields
`gradF` and `gradφ`: `l * B_φ(ν | μ) ≤ B_F(ν | μ)` for all `ν, μ ∈ C`. -/
def IsRelativelyStronglyConvexOn (F φ : Measure α → ℝ) (gradF gradφ : Measure α → α → ℝ)
    (C : Set (Measure α)) (l : ℝ) : Prop :=
  ∀ ν ∈ C, ∀ μ ∈ C,
    l * bregmanDivOn φ (gradφ μ) ν μ ≤ bregmanDivOn F (gradF μ) ν μ

theorem isRelativelyStronglyConvexOn_def (F φ : Measure α → ℝ) (gradF gradφ : Measure α → α → ℝ)
    (C : Set (Measure α)) (l : ℝ) :
    IsRelativelyStronglyConvexOn F φ gradF gradφ C l =
      ∀ ν ∈ C, ∀ μ ∈ C,
        l * bregmanDivOn φ (gradφ μ) ν μ ≤ bregmanDivOn F (gradF μ) ν μ :=
  rfl

@[simp]
theorem isRelativelyStronglyConvexOn_iff {F φ : Measure α → ℝ} {gradF gradφ : Measure α → α → ℝ}
    {C : Set (Measure α)} {l : ℝ} :
    IsRelativelyStronglyConvexOn F φ gradF gradφ C l ↔
      ∀ ν ∈ C, ∀ μ ∈ C,
        l * bregmanDivOn φ (gradφ μ) ν μ ≤ bregmanDivOn F (gradF μ) ν μ :=
  Iff.rfl

/-- Proximal Bregman mirror descent update `μNext ∈ C` from `μCurr` with step size `γ > 0`:
`μNext` minimizes `ν ↦ F(μCurr) + ⟨gradF μCurr, ν - μCurr⟩ + γ⁻¹ * B_φ(ν | μCurr)` over `C`. -/
def IsMirrorDescentStep (F φ : Measure α → ℝ) (gradF gradφ : Measure α → α → ℝ)
    (C : Set (Measure α)) (γ : ℝ) (μCurr μNext : Measure α) : Prop :=
  μNext ∈ C ∧
    ∀ ν ∈ C,
      F μCurr + (∫ x, gradF μCurr x ∂μNext - ∫ x, gradF μCurr x ∂μCurr) +
          γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μNext μCurr ≤
        F μCurr + (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
          γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr

theorem isMirrorDescentStep_def (F φ : Measure α → ℝ) (gradF gradφ : Measure α → α → ℝ)
    (C : Set (Measure α)) (γ : ℝ) (μCurr μNext : Measure α) :
    IsMirrorDescentStep F φ gradF gradφ C γ μCurr μNext =
      (μNext ∈ C ∧
        ∀ ν ∈ C,
          F μCurr + (∫ x, gradF μCurr x ∂μNext - ∫ x, gradF μCurr x ∂μCurr) +
              γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μNext μCurr ≤
            F μCurr + (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
              γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr) :=
  rfl

@[simp]
theorem isMirrorDescentStep_iff {F φ : Measure α → ℝ} {gradF gradφ : Measure α → α → ℝ}
    {C : Set (Measure α)} {γ : ℝ} {μCurr μNext : Measure α} :
    IsMirrorDescentStep F φ gradF gradφ C γ μCurr μNext ↔
      μNext ∈ C ∧
        ∀ ν ∈ C,
          F μCurr + (∫ x, gradF μCurr x ∂μNext - ∫ x, gradF μCurr x ∂μCurr) +
              γ⁻¹ * bregmanDivOn φ (gradφ μCurr) μNext μCurr ≤
            F μCurr + (∫ x, gradF μCurr x ∂ν - ∫ x, gradF μCurr x ∂μCurr) +
              γ⁻¹ * bregmanDivOn φ (gradφ μCurr) ν μCurr :=
  Iff.rfl

/-- Differential negative entropy `φ(μ) = ∫ x, log(dμ/dref(x)) dμ(x)` relative to a reference
measure `ref`. -/
def negEntropy (ref μ : Measure α) : ℝ :=
  ∫ x, llr μ ref x ∂μ

theorem negEntropy_def (ref μ : Measure α) :
    negEntropy ref μ = ∫ x, llr μ ref x ∂μ :=
  rfl

@[simp]
theorem negEntropy_apply (ref μ : Measure α) :
    negEntropy ref μ = ∫ x, llr μ ref x ∂μ :=
  rfl

end MeasureMirrorDescent

section TemperingDefs

variable {α : Type*} [MeasurableSpace α]

/-- Log-density ratio `s(x) = log(dπ/dμ₀(x)) = llr π μ₀ x` along the tempering path between
initial distribution `μ₀` and target distribution `π`. -/
def logDensityRatio (π μ₀ : Measure α) (x : α) : ℝ :=
  llr π μ₀ x

theorem logDensityRatio_def (π μ₀ : Measure α) :
    logDensityRatio π μ₀ = llr π μ₀ :=
  rfl

@[simp]
theorem logDensityRatio_apply (π μ₀ : Measure α) (x : α) :
    logDensityRatio π μ₀ x = llr π μ₀ x :=
  rfl

/-- Log-partition function `ψ(λ) = log ∫ exp(λ * s(x)) dμ₀(x)` of the exponential family
connecting `μ₀` (`λ = 0`) and `π` (`λ = 1`). -/
def logPartition (π μ₀ : Measure α) (lam : ℝ) : ℝ :=
  Real.log (∫ x, Real.exp (lam * logDensityRatio π μ₀ x) ∂μ₀)

theorem logPartition_def (π μ₀ : Measure α) (lam : ℝ) :
    logPartition π μ₀ lam =
      Real.log (∫ x, Real.exp (lam * logDensityRatio π μ₀ x) ∂μ₀) :=
  rfl

@[simp]
theorem logPartition_apply (π μ₀ : Measure α) (lam : ℝ) :
    logPartition π μ₀ lam =
      Real.log (∫ x, Real.exp (lam * logDensityRatio π μ₀ x) ∂μ₀) :=
  rfl

/-- Tempered probability measure `μ_λ` with density `x ↦ exp(λ * s(x) - ψ(λ))` with respect
to `μ₀`, corresponding to `μ_λ ∝ μ₀^{1-λ} π^λ`. -/
def temperedMeasure (π μ₀ : Measure α) (lam : ℝ) : Measure α :=
  μ₀.withDensity fun x ↦
    ENNReal.ofReal (Real.exp (lam * logDensityRatio π μ₀ x - logPartition π μ₀ lam))

theorem temperedMeasure_def (π μ₀ : Measure α) (lam : ℝ) :
    temperedMeasure π μ₀ lam =
      μ₀.withDensity fun x ↦
        ENNReal.ofReal (Real.exp (lam * logDensityRatio π μ₀ x - logPartition π μ₀ lam)) :=
  rfl

/-- Score function `t_λ(x) = s(x) - ψ'(λ)` of the tempering exponential family at `λ`. -/
def scoreAt (π μ₀ : Measure α) (lam : ℝ) (x : α) : ℝ :=
  logDensityRatio π μ₀ x - deriv (logPartition π μ₀) lam

theorem scoreAt_def (π μ₀ : Measure α) (lam : ℝ) :
    scoreAt π μ₀ lam = fun x ↦ logDensityRatio π μ₀ x - deriv (logPartition π μ₀) lam :=
  rfl

@[simp]
theorem scoreAt_apply (π μ₀ : Measure α) (lam : ℝ) (x : α) :
    scoreAt π μ₀ lam x = logDensityRatio π μ₀ x - deriv (logPartition π μ₀) lam :=
  rfl

/-- Fisher information `I(λ) = Var_{μ_λ}[s(X)]` along the tempering path at temperature `λ`. -/
def temperingFisherInfo (π μ₀ : Measure α) (lam : ℝ) : ℝ :=
  ProbabilityTheory.variance (logDensityRatio π μ₀) (temperedMeasure π μ₀ lam)

theorem temperingFisherInfo_def (π μ₀ : Measure α) (lam : ℝ) :
    temperingFisherInfo π μ₀ lam =
      ProbabilityTheory.variance (logDensityRatio π μ₀) (temperedMeasure π μ₀ lam) :=
  rfl

@[simp]
theorem temperingFisherInfo_apply (π μ₀ : Measure α) (lam : ℝ) :
    temperingFisherInfo π μ₀ lam =
      ProbabilityTheory.variance (logDensityRatio π μ₀) (temperedMeasure π μ₀ lam) :=
  rfl

end TemperingDefs

section ScheduleAndRates

/-- Mirror descent step size `γ_n = (λ_n - λ_{n-1}) / (1 - λ_{n-1})` corresponding to a
tempering temperature schedule `λ : ℕ → ℝ` (for `n ≥ 1`, using index `n - 1` and `n`). -/
def stepSizeOfSchedule (lam : ℕ → ℝ) (n : ℕ) : ℝ :=
  (lam n - lam (n - 1)) / (1 - lam (n - 1))

theorem stepSizeOfSchedule_def (lam : ℕ → ℝ) (n : ℕ) :
    stepSizeOfSchedule lam n = (lam n - lam (n - 1)) / (1 - lam (n - 1)) :=
  rfl

@[simp]
theorem stepSizeOfSchedule_apply (lam : ℕ → ℝ) (n : ℕ) :
    stepSizeOfSchedule lam n = (lam n - lam (n - 1)) / (1 - lam (n - 1)) :=
  rfl

/-- Tempering temperature `λ_n = 1 - ∏_{k=1}^n (1 - γ_k)` generated by mirror descent step
sizes `γ : ℕ → ℝ` (indexed 1-based on `{1, ..., n}` via `Finset.Icc 1 n`). -/
def scheduleOfStepSize (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  1 - ∏ k ∈ Finset.Icc 1 n, (1 - γ k)

theorem scheduleOfStepSize_def (γ : ℕ → ℝ) (n : ℕ) :
    scheduleOfStepSize γ n = 1 - ∏ k ∈ Finset.Icc 1 n, (1 - γ k) :=
  rfl

@[simp]
theorem scheduleOfStepSize_apply (γ : ℕ → ℝ) (n : ℕ) :
    scheduleOfStepSize γ n = 1 - ∏ k ∈ Finset.Icc 1 n, (1 - γ k) :=
  rfl

theorem scheduleOfStepSize_zero (γ : ℕ → ℝ) :
    scheduleOfStepSize γ 0 = 0 := by
  simp

/-- Convergence rate coefficient `C_n = (∑_{k=1}^n (γ_k / γ_1) ∏_{i=1}^k (1 - γ_i l)⁻¹)⁻¹`
for general varying step sizes `(γ_k)_{k ≥ 1}` and relative strong-convexity modulus `l`. -/
def rateCoeffGeneral (l : ℝ) (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i * l)⁻¹)⁻¹

theorem rateCoeffGeneral_def (l : ℝ) (γ : ℕ → ℝ) (n : ℕ) :
    rateCoeffGeneral l γ n =
      (∑ k ∈ Finset.Icc 1 n, (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i * l)⁻¹)⁻¹ :=
  rfl

@[simp]
theorem rateCoeffGeneral_apply (l : ℝ) (γ : ℕ → ℝ) (n : ℕ) :
    rateCoeffGeneral l γ n =
      (∑ k ∈ Finset.Icc 1 n, (γ k / γ 1) * ∏ i ∈ Finset.Icc 1 k, (1 - γ i * l)⁻¹)⁻¹ :=
  rfl

/-- Convergence rate coefficient `C_n^{(2)} = (∑_{k=1}^n (1 - γ_k l)^{-k})⁻¹` for constant or
suitably bounded nonincreasing step sizes `(γ_k)_{k ≥ 1}`. -/
def rateCoeffDecreasing (l : ℝ) (γ : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.Icc 1 n, (1 - γ k * l)⁻¹ ^ k)⁻¹

theorem rateCoeffDecreasing_def (l : ℝ) (γ : ℕ → ℝ) (n : ℕ) :
    rateCoeffDecreasing l γ n = (∑ k ∈ Finset.Icc 1 n, (1 - γ k * l)⁻¹ ^ k)⁻¹ :=
  rfl

@[simp]
theorem rateCoeffDecreasing_apply (l : ℝ) (γ : ℕ → ℝ) (n : ℕ) :
    rateCoeffDecreasing l γ n = (∑ k ∈ Finset.Icc 1 n, (1 - γ k * l)⁻¹ ^ k)⁻¹ :=
  rfl

end ScheduleAndRates

section AlgorithmicDefs

variable {α : Type*} [MeasurableSpace α]

/-- Unnormalized incremental SMC importance weight
`w_n(x) = exp((λ_n - λ_{n-1}) * log(π(x) / μ₀(x)))`. -/
def smcWeight (π μ₀ : Measure α) (lamPrev lamCurr : ℝ) (x : α) : ℝ :=
  Real.exp ((lamCurr - lamPrev) * logDensityRatio π μ₀ x)

theorem smcWeight_def (π μ₀ : Measure α) (lamPrev lamCurr : ℝ) :
    smcWeight π μ₀ lamPrev lamCurr = fun x ↦
      Real.exp ((lamCurr - lamPrev) * logDensityRatio π μ₀ x) :=
  rfl

@[simp]
theorem smcWeight_apply (π μ₀ : Measure α) (lamPrev lamCurr : ℝ) (x : α) :
    smcWeight π μ₀ lamPrev lamCurr x =
      Real.exp ((lamCurr - lamPrev) * logDensityRatio π μ₀ x) :=
  rfl

/-- Effective sample size
`ESS(w) = ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) =`
`(∑_{i=1}^N w_i)^2 / (∑_{i=1}^N w_i^2)` of a particle weight vector `w : Fin N → ℝ`. -/
def effectiveSampleSize {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w)

theorem effectiveSampleSize_def {N : ℕ} (w : Fin N → ℝ) :
    effectiveSampleSize w =
      ProbabilityTheory.effectiveSampleSize (ProbabilityTheory.normalizeWeights w) :=
  rfl

@[simp]
theorem effectiveSampleSize_apply {N : ℕ} (w : Fin N → ℝ) :
    effectiveSampleSize w = (∑ i : Fin N, w i) ^ 2 / ∑ i : Fin N, w i ^ 2 := by
  rw [effectiveSampleSize_def, ProbabilityTheory.effectiveSampleSize_apply]
  simp only [ProbabilityTheory.normalizeWeights_apply, div_pow, ← Finset.sum_div]
  by_cases hS : ∑ l : Fin N, w l = 0
  · simp [hS]
  · rw [inv_div]

/-- Log-weight estimator of `KL(μ_{n-1} | μ_n)` from unnormalized weights `w : Fin N → ℝ`:
`-(1 / N) ∑_i log(w_i) + log((1 / N) ∑_i w_i)`. -/
def empiricalKL {N : ℕ} (w : Fin N → ℝ) : ℝ :=
  -(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (w i) +
    Real.log ((1 / (N : ℝ)) * ∑ i : Fin N, w i)

theorem empiricalKL_def {N : ℕ} (w : Fin N → ℝ) :
    empiricalKL w =
      -(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (w i) +
        Real.log ((1 / (N : ℝ)) * ∑ i : Fin N, w i) :=
  rfl

@[simp]
theorem empiricalKL_apply {N : ℕ} (w : Fin N → ℝ) :
    empiricalKL w =
      -(1 / (N : ℝ)) * ∑ i : Fin N, Real.log (w i) +
        Real.log ((1 / (N : ℝ)) * ∑ i : Fin N, w i) :=
  rfl

/-- Empirical Fisher information estimator
`I_hat = (1 / N) ∑_{i=1}^N s_i^2 - ((1 / N) ∑_{i=1}^N s_i)^2` from particle log-ratios `s`. -/
def empiricalFisherInfo {N : ℕ} (s : Fin N → ℝ) : ℝ :=
  (1 / (N : ℝ)) * ∑ i : Fin N, s i ^ 2 - ((1 / (N : ℝ)) * ∑ i : Fin N, s i) ^ 2

theorem empiricalFisherInfo_def {N : ℕ} (s : Fin N → ℝ) :
    empiricalFisherInfo s =
      (1 / (N : ℝ)) * ∑ i : Fin N, s i ^ 2 - ((1 / (N : ℝ)) * ∑ i : Fin N, s i) ^ 2 :=
  rfl

@[simp]
theorem empiricalFisherInfo_apply {N : ℕ} (s : Fin N → ℝ) :
    empiricalFisherInfo s =
      (1 / (N : ℝ)) * ∑ i : Fin N, s i ^ 2 - ((1 / (N : ℝ)) * ∑ i : Fin N, s i) ^ 2 :=
  rfl

/-- Empirical weighted particle measure `q_n^{SMC} = ∑_{i=1}^N W_i δ_{X_i}`. -/
def empiricalParticleMeasure {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → α) : Measure α :=
  ∑ i : Fin N, ENNReal.ofReal (weights i) • Measure.dirac (particles i)

theorem empiricalParticleMeasure_def {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → α) :
    empiricalParticleMeasure weights particles =
      ∑ i : Fin N, ENNReal.ofReal (weights i) • Measure.dirac (particles i) :=
  rfl

@[simp]
theorem empiricalParticleMeasure_apply {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → α) (s : Set α) :
    empiricalParticleMeasure weights particles s =
      ∑ i : Fin N, ENNReal.ofReal (weights i) * Measure.dirac (particles i) s := by
  simp [empiricalParticleMeasure_def]

/-- Kernel density estimate `q_n(x) = ∑_{i=1}^N V_i K_h(x - X_i)` used in Particle Mirror
Descent (PMD) and Safe and Regularized Adaptive Importance Sampling (SRAIS). -/
def kdeEstimate {E : Type*} [Sub E] {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → E) (kernel : E → ℝ) (x : E) : ℝ :=
  ∑ i : Fin N, weights i * kernel (x - particles i)

theorem kdeEstimate_def {E : Type*} [Sub E] {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → E) (kernel : E → ℝ) :
    kdeEstimate weights particles kernel = fun x ↦
      ∑ i : Fin N, weights i * kernel (x - particles i) :=
  rfl

@[simp]
theorem kdeEstimate_apply {E : Type*} [Sub E] {N : ℕ} (weights : Fin N → ℝ)
    (particles : Fin N → E) (kernel : E → ℝ) (x : E) :
    kdeEstimate weights particles kernel x =
      ∑ i : Fin N, weights i * kernel (x - particles i) :=
  rfl

end AlgorithmicDefs

end

end

end Papers.arxiv_2310_11914
