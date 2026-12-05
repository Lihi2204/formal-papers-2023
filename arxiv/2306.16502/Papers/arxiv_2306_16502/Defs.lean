module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanouil-Vasileios Vlatakis-Gkaragkounis,
   Angeliki Giannou, Yudong Chen, Qiaomin Xie, "Stochastic Methods in Variational Inequalities:
   Ergodicity, Bias and Refinements", arXiv:2306.16502 (v1), https://arxiv.org/abs/2306.16502v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.Prod
public import Mathlib.Probability.Process.Filtration
public import Papers.arxiv_2306_16502.ProblemDefs

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Stochastic Oracles, Noise Assumptions, Algorithms, Energy, and Cesàro Averages

Stochastic oracle and noise regularity assumptions (`IsFilteredSGDAOracle`, `IsFilteredSEGOracle`,
`IsZeroMeanBoundedVarNoise`, `HasDecomposedUniformBoundedDensity`, `LiteralWeakUniformBound`,
`meritGap`, `dualityGap`, `noiseCovOp`, `HasFourthOrderSmoothNoise`), SGDA and double step-size SEG
updates and Markov transition kernels (`sgdaStep`, `segHalfStep`, `segStep`, `sgdaKernel`,
`segKernel`), Lyapunov energy (`lyapunovEnergy`), and Cesàro averages (`cesaroSum`, `cesaroMean`,
`cesaroSumIcc`, `cesaroMeanIcc`), formalized under standard Lean axioms.

## Main declarations

- **Stochastic oracle and noise assumptions**: `IsFilteredSGDAOracle`, `IsFilteredSEGOracle`,
  `IsZeroMeanBoundedVarNoise`, `HasDecomposedUniformBoundedDensity`, `LiteralWeakUniformBound`,
  `meritGap`, `dualityGap`, `noiseCovOp`, `HasFourthOrderSmoothNoise`.
- **SGDA and SEG updates, Markov transition kernels, energy, and Cesàro means**:
  `IsLipschitzOp.measurable`, `sgdaStep`, `segHalfStep`, `segStep`, `sgdaKernel`, `segKernel`,
  `lyapunovEnergy`, `cesaroSum`, `cesaroMean`, `cesaroSumIcc`, `cesaroMeanIcc`.

## Source correspondence

Anchored to `arXiv:2306.16502v1`:
- `Body/Prelims.tex`: `\label{asm:oracle}`, `\label{cor:energy}`.
- `Body/Results.tex`: `\label{asm:uniformbound}`, Cesàro mean definition.
- `Body/Games.tex`: restricted merit function and convex-concave duality gap.
- `Body/Extra.tex`: `\label{asm:fourth_noise}`.

## Formalization Notes

1. In `\label{asm:uniformbound}` (`Body/Results.tex:25`), deriving a positive Lebesgue minorization
   for `U_t(x) = U_t^a(x) + U_t^b(x)` on bounded sets requires independence of
   `(U_t^a(x), U_t^b(x))` with uniform density positivity of `U_t^a(x)` on bounded sets and
   tightness of `U_t^b(x)` on bounded sets (`HasDecomposedUniformBoundedDensity`), refining the
   unguarded coupling statement (`LiteralWeakUniformBound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_16502

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal BigOperators Topology MeasureTheory ProbabilityTheory

/-! ### 1. Stochastic-Oracle and Noise Regularity Assumptions -/

section StochasticAssumptions

variable {d d₁ d₂ : ℕ}

/-- Filtered stochastic oracle assumption for SGDA: `(x t)` is `ℱ t`-adapted, `(ξ t)` is
`ℱ (t + 1)`-adapted and square-integrable with `P[ξ t | ℱ t] =ᵐ[P] 0` and conditional variance
`P[fun ω ↦ ‖ξ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] sigma ^ 2`. -/
def IsFilteredSGDAOracle {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (sigma : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < sigma ∧
    (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
    (∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) ∧
    (∀ t, MemLp (ξ t) 2 P) ∧
    (∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) ∧
    ∀ t, P[fun ω ↦ ‖ξ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ sigma ^ 2

/-- Definitional unfolding of `IsFilteredSGDAOracle`. -/
theorem isFilteredSGDAOracle_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (sigma : ℝ) :
    IsFilteredSGDAOracle P ℱ x ξ sigma =
      (IsProbabilityMeasure P ∧ 0 < sigma ∧
        (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) ∧
        (∀ t, MemLp (ξ t) 2 P) ∧
        (∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) ∧
        ∀ t, P[fun ω ↦ ‖ξ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ sigma ^ 2) := by
  rfl

@[simp, grind =]
theorem isFilteredSGDAOracle_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {sigma : ℝ} :
    IsFilteredSGDAOracle P ℱ x ξ sigma ↔
      IsProbabilityMeasure P ∧ 0 < sigma ∧
        (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ t)) ∧
        (∀ t, MemLp (ξ t) 2 P) ∧
        (∀ t, P[ξ t | ℱ t] =ᵐ[P] 0) ∧
        ∀ t, P[fun ω ↦ ‖ξ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ sigma ^ 2 := by
  rfl

/-- Filtered two-stage stochastic oracle assumption for SEG with intermediate σ-algebras
`ℱ t ≤ 𝒢 t ≤ ℱ (t + 1)`, zero conditional means, and conditional second moments bounded by
`sigma ^ 2`. -/
def IsFilteredSEGOracle {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (sigma : ℝ) : Prop :=
  IsProbabilityMeasure P ∧ 0 < sigma ∧
    (∀ t, ℱ t ≤ 𝒢 t ∧ 𝒢 t ≤ ℱ (t + 1)) ∧
    (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
    (∀ t, StronglyMeasurable[𝒢 t] (ξ₁ t)) ∧
    (∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ₂ t)) ∧
    (∀ t, MemLp (ξ₁ t) 2 P ∧ MemLp (ξ₂ t) 2 P) ∧
    (∀ t, P[ξ₁ t | ℱ t] =ᵐ[P] 0) ∧
    (∀ t, P[ξ₂ t | 𝒢 t] =ᵐ[P] 0) ∧
    (∀ t, P[fun ω ↦ ‖ξ₁ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ sigma ^ 2) ∧
    ∀ t, P[fun ω ↦ ‖ξ₂ t ω‖ ^ 2 | 𝒢 t] ≤ᵐ[P] fun _ ↦ sigma ^ 2

/-- Definitional unfolding of `IsFilteredSEGOracle`. -/
theorem isFilteredSEGOracle_def {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    (ℱ : Filtration ℕ mΩ) (𝒢 : ℕ → MeasurableSpace Ω)
    (x : ℕ → Ω → EuclideanSpace ℝ (Fin d))
    (ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (sigma : ℝ) :
    IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma =
      (IsProbabilityMeasure P ∧ 0 < sigma ∧
        (∀ t, ℱ t ≤ 𝒢 t ∧ 𝒢 t ≤ ℱ (t + 1)) ∧
        (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
        (∀ t, StronglyMeasurable[𝒢 t] (ξ₁ t)) ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ₂ t)) ∧
        (∀ t, MemLp (ξ₁ t) 2 P ∧ MemLp (ξ₂ t) 2 P) ∧
        (∀ t, P[ξ₁ t | ℱ t] =ᵐ[P] 0) ∧
        (∀ t, P[ξ₂ t | 𝒢 t] =ᵐ[P] 0) ∧
        (∀ t, P[fun ω ↦ ‖ξ₁ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ sigma ^ 2) ∧
        ∀ t, P[fun ω ↦ ‖ξ₂ t ω‖ ^ 2 | 𝒢 t] ≤ᵐ[P] fun _ ↦ sigma ^ 2) := by
  rfl

@[simp, grind =]
theorem isFilteredSEGOracle_iff {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {ℱ : Filtration ℕ mΩ} {𝒢 : ℕ → MeasurableSpace Ω}
    {x : ℕ → Ω → EuclideanSpace ℝ (Fin d)}
    {ξ₁ ξ₂ : ℕ → Ω → EuclideanSpace ℝ (Fin d)} {sigma : ℝ} :
    IsFilteredSEGOracle P ℱ 𝒢 x ξ₁ ξ₂ sigma ↔
      IsProbabilityMeasure P ∧ 0 < sigma ∧
        (∀ t, ℱ t ≤ 𝒢 t ∧ 𝒢 t ≤ ℱ (t + 1)) ∧
        (∀ t, StronglyMeasurable[ℱ t] (x t)) ∧
        (∀ t, StronglyMeasurable[𝒢 t] (ξ₁ t)) ∧
        (∀ t, StronglyMeasurable[ℱ (t + 1)] (ξ₂ t)) ∧
        (∀ t, MemLp (ξ₁ t) 2 P ∧ MemLp (ξ₂ t) 2 P) ∧
        (∀ t, P[ξ₁ t | ℱ t] =ᵐ[P] 0) ∧
        (∀ t, P[ξ₂ t | 𝒢 t] =ᵐ[P] 0) ∧
        (∀ t, P[fun ω ↦ ‖ξ₁ t ω‖ ^ 2 | ℱ t] ≤ᵐ[P] fun _ ↦ sigma ^ 2) ∧
        ∀ t, P[fun ω ↦ ‖ξ₂ t ω‖ ^ 2 | 𝒢 t] ≤ᵐ[P] fun _ ↦ sigma ^ 2 := by
  rfl

/-- State-dependent i.i.d. random-field noise kernel assumption: `νU` is a Markov kernel with zero
mean `∫ u, u ∂(νU x) = 0` and uniformly bounded second moment `∫ u, ‖u‖ ^ 2 ∂(νU x) ≤ sigma ^ 2`
(`0 < sigma`) at every state `x`. -/
def IsZeroMeanBoundedVarNoise
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (sigma : ℝ) : Prop :=
  IsMarkovKernel νU ∧ 0 < sigma ∧
    (∀ x, Integrable id (νU x) ∧ ∫ u, u ∂(νU x) = 0) ∧
    ∀ x, Integrable (fun u ↦ ‖u‖ ^ 2) (νU x) ∧ ∫ u, ‖u‖ ^ 2 ∂(νU x) ≤ sigma ^ 2

/-- Definitional unfolding of `IsZeroMeanBoundedVarNoise`. -/
theorem isZeroMeanBoundedVarNoise_def
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) (sigma : ℝ) :
    IsZeroMeanBoundedVarNoise νU sigma =
      (IsMarkovKernel νU ∧ 0 < sigma ∧
        (∀ x, Integrable id (νU x) ∧ ∫ u, u ∂(νU x) = 0) ∧
        ∀ x, Integrable (fun u ↦ ‖u‖ ^ 2) (νU x) ∧ ∫ u, ‖u‖ ^ 2 ∂(νU x) ≤ sigma ^ 2) := by
  rfl

@[simp, grind =]
theorem isZeroMeanBoundedVarNoise_iff
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} {sigma : ℝ} :
    IsZeroMeanBoundedVarNoise νU sigma ↔
      IsMarkovKernel νU ∧ 0 < sigma ∧
        (∀ x, Integrable id (νU x) ∧ ∫ u, u ∂(νU x) = 0) ∧
        ∀ x, Integrable (fun u ↦ ‖u‖ ^ 2) (νU x) ∧ ∫ u, ‖u‖ ^ 2 ∂(νU x) ≤ sigma ^ 2 := by
  rfl

/-- Independent additive noise decomposition `U(x) = U^a(x) + U^b(x)` where `U^a(x)` admits a
jointly measurable Lebesgue density `p x` uniformly bounded away from zero on bounded sets `C, K`,
and `U^b(x)` puts uniformly positive mass on a closed ball over bounded sets `C`. -/
def HasDecomposedUniformBoundedDensity
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (νUa νUb : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
    Measurable (Function.uncurry p) ∧ (∀ x z, 0 ≤ p x z) ∧
      IsMarkovKernel νUa ∧ IsMarkovKernel νUb ∧
      (∀ x, νU x = ((νUa x).prod (νUb x)).map (fun q ↦ q.1 + q.2)) ∧
      (∀ x, νUa x = volume.withDensity (fun z ↦ ENNReal.ofReal (p x z))) ∧
      (∀ C K : Set (EuclideanSpace ℝ (Fin d)),
        Bornology.IsBounded C → Bornology.IsBounded K →
          ∃ c > 0, ∀ x ∈ C, ∀ z ∈ K, c ≤ p x z) ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded C →
        ∃ R_b ≥ 0, ∃ q_b > 0, ∀ x ∈ C, ENNReal.ofReal q_b ≤ νUb x (Metric.closedBall 0 R_b)

/-- Definitional unfolding of `HasDecomposedUniformBoundedDensity`. -/
theorem hasDecomposedUniformBoundedDensity_def
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    HasDecomposedUniformBoundedDensity νU =
      (∃ (νUa νUb : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable (Function.uncurry p) ∧ (∀ x z, 0 ≤ p x z) ∧
          IsMarkovKernel νUa ∧ IsMarkovKernel νUb ∧
          (∀ x, νU x = ((νUa x).prod (νUb x)).map (fun q ↦ q.1 + q.2)) ∧
          (∀ x, νUa x = volume.withDensity (fun z ↦ ENNReal.ofReal (p x z))) ∧
          (∀ C K : Set (EuclideanSpace ℝ (Fin d)),
            Bornology.IsBounded C → Bornology.IsBounded K →
              ∃ c > 0, ∀ x ∈ C, ∀ z ∈ K, c ≤ p x z) ∧
          ∀ C : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded C →
            ∃ R_b ≥ 0, ∃ q_b > 0, ∀ x ∈ C,
              ENNReal.ofReal q_b ≤ νUb x (Metric.closedBall 0 R_b)) := by
  rfl

@[simp, grind =]
theorem hasDecomposedUniformBoundedDensity_iff
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} :
    HasDecomposedUniformBoundedDensity νU ↔
      ∃ (νUa νUb : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
        (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable (Function.uncurry p) ∧ (∀ x z, 0 ≤ p x z) ∧
          IsMarkovKernel νUa ∧ IsMarkovKernel νUb ∧
          (∀ x, νU x = ((νUa x).prod (νUb x)).map (fun q ↦ q.1 + q.2)) ∧
          (∀ x, νUa x = volume.withDensity (fun z ↦ ENNReal.ofReal (p x z))) ∧
          (∀ C K : Set (EuclideanSpace ℝ (Fin d)),
            Bornology.IsBounded C → Bornology.IsBounded K →
              ∃ c > 0, ∀ x ∈ C, ∀ z ∈ K, c ≤ p x z) ∧
          ∀ C : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded C →
            ∃ R_b ≥ 0, ∃ q_b > 0, ∀ x ∈ C,
              ENNReal.ofReal q_b ≤ νUb x (Metric.closedBall 0 R_b) := by
  rfl

/-- Unguarded joint-coupling decomposition `U(x) = U^a(x) + U^b(x)` omitting independence of
`(U^a(x), U^b(x))` (allowing `U^b(x) = -U^a(x)`), with density lower bound `inf_{x ∈ C} p x z > 0`
for every bounded set `C` and pointwise for every `z : EuclideanSpace ℝ (Fin d)`. -/
def LiteralWeakUniformBound
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) : Prop :=
  ∃ (νJoint : Kernel (EuclideanSpace ℝ (Fin d))
      (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
    (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
    Measurable (Function.uncurry p) ∧ (∀ x z, 0 ≤ p x z) ∧
      IsMarkovKernel νJoint ∧
      (∀ x, νU x = (νJoint x).map (fun q ↦ q.1 + q.2)) ∧
      (∀ x, (νJoint x).map Prod.fst = volume.withDensity (fun z ↦ ENNReal.ofReal (p x z))) ∧
      ∀ C : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded C →
        ∀ z : EuclideanSpace ℝ (Fin d), ∃ c > 0, ∀ x ∈ C, c ≤ p x z

/-- Definitional unfolding of `LiteralWeakUniformBound`. -/
theorem literalWeakUniformBound_def
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    LiteralWeakUniformBound νU =
      (∃ (νJoint : Kernel (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable (Function.uncurry p) ∧ (∀ x z, 0 ≤ p x z) ∧
          IsMarkovKernel νJoint ∧
          (∀ x, νU x = (νJoint x).map (fun q ↦ q.1 + q.2)) ∧
          (∀ x, (νJoint x).map Prod.fst = volume.withDensity (fun z ↦ ENNReal.ofReal (p x z))) ∧
          ∀ C : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded C →
            ∀ z : EuclideanSpace ℝ (Fin d), ∃ c > 0, ∀ x ∈ C, c ≤ p x z) := by
  rfl

@[simp, grind =]
theorem literalWeakUniformBound_iff
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} :
    LiteralWeakUniformBound νU ↔
      ∃ (νJoint : Kernel (EuclideanSpace ℝ (Fin d))
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)))
        (p : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ),
        Measurable (Function.uncurry p) ∧ (∀ x z, 0 ≤ p x z) ∧
          IsMarkovKernel νJoint ∧
          (∀ x, νU x = (νJoint x).map (fun q ↦ q.1 + q.2)) ∧
          (∀ x, (νJoint x).map Prod.fst = volume.withDensity (fun z ↦ ENNReal.ofReal (p x z))) ∧
          ∀ C : Set (EuclideanSpace ℝ (Fin d)), Bornology.IsBounded C →
            ∀ z : EuclideanSpace ℝ (Fin d), ∃ c > 0, ∀ x ∈ C, c ≤ p x z := by
  rfl

/-- Every kernel satisfying `HasDecomposedUniformBoundedDensity` also satisfies
`LiteralWeakUniformBound` via the product kernel `νUa ×ₖ νUb`. -/
theorem HasDecomposedUniformBoundedDensity.literalWeakUniformBound
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    (h : HasDecomposedUniformBoundedDensity νU) :
    LiteralWeakUniformBound νU := by
  obtain ⟨νUa, νUb, p, hp_meas, hp_nonneg, hMa, hMb, hsum, hdens, hlb, -⟩ := h
  refine ⟨νUa ×ₖ νUb, p, hp_meas, hp_nonneg, inferInstance, fun x ↦ ?_, fun x ↦ ?_,
    fun C hC z ↦ ?_⟩
  · rw [Kernel.prod_apply, hsum x]
  · rw [Kernel.prod_apply, Measure.map_fst_prod, measure_univ, one_smul, hdens x]
  · obtain ⟨c, hc_pos, hc⟩ := hlb C {z} hC Bornology.isBounded_singleton
    exact ⟨c, hc_pos, fun x hx ↦ hc x hx z rfl⟩

/-- Restricted merit function `sup_{xStar ∈ viSolutions V} inner ℝ (V x) (x - xStar)`. -/
def meritGap (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup ((fun xStar ↦ inner ℝ (V x) (x - xStar)) '' viSolutions V)

/-- Definitional unfolding of `meritGap`. -/
theorem meritGap_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    meritGap V = fun x ↦ sSup ((fun xStar ↦ inner ℝ (V x) (x - xStar)) '' viSolutions V) := by
  rfl

@[simp, grind =]
theorem meritGap_apply (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    meritGap V x = sSup ((fun xStar ↦ inner ℝ (V x) (x - xStar)) '' viSolutions V) := by
  rfl

/-- Primal-dual optimality (Nash) duality gap `sup_{φ'} f θ φ' - inf_{θ'} f θ' φ` of a two-player
zero-sum objective `f`. -/
def dualityGap (f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) (φ : EuclideanSpace ℝ (Fin d₂)) : ℝ :=
  sSup ((fun φ' ↦ f θ φ') '' Set.univ) - sInf ((fun θ' ↦ f θ' φ) '' Set.univ)

/-- Definitional unfolding of `dualityGap`. -/
theorem dualityGap_def (f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) (φ : EuclideanSpace ℝ (Fin d₂)) :
    dualityGap f θ φ =
      sSup ((fun φ' ↦ f θ φ') '' Set.univ) - sInf ((fun θ' ↦ f θ' φ) '' Set.univ) := by
  rfl

@[simp, grind =]
theorem dualityGap_apply (f : EuclideanSpace ℝ (Fin d₁) → EuclideanSpace ℝ (Fin d₂) → ℝ)
    (θ : EuclideanSpace ℝ (Fin d₁)) (φ : EuclideanSpace ℝ (Fin d₂)) :
    dualityGap f θ φ =
      sSup ((fun φ' ↦ f θ φ') '' Set.univ) - sInf ((fun θ' ↦ f θ' φ) '' Set.univ) := by
  rfl

private def rankOneTensor (u : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).smulRight u

private lemma continuous_rankOneTensor :
    Continuous (rankOneTensor (d := d)) := by
  unfold rankOneTensor
  exact ((ContinuousLinearMap.smulRightL ℝ (EuclideanSpace ℝ (Fin d))
    (EuclideanSpace ℝ (Fin d))).continuous.comp
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).continuous).clm_apply
    continuous_id

private lemma norm_rankOneTensor_le (u : EuclideanSpace ℝ (Fin d)) :
    ‖rankOneTensor u‖ ≤ ‖u‖ ^ 2 := by
  unfold rankOneTensor
  rw [sq]
  exact (ContinuousLinearMap.norm_smulRight_apply _ u).le.trans_eq
    (by rw [(InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).norm_map])

/-- State-dependent noise covariance operator `x ↦ ∫ u, (u ⊗ u) ∂(νU x)` acting on `v` as
`∫ u, inner ℝ u v • u ∂(νU x)`. -/
def noiseCovOp (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ∫ u, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).smulRight u ∂(νU x)

/-- Definitional unfolding of `noiseCovOp`. -/
theorem noiseCovOp_def (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (x : EuclideanSpace ℝ (Fin d)) :
    noiseCovOp νU x =
      ∫ u, (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d)) u).smulRight u ∂(νU x) := by
  rfl

/-- For any square-integrable noise law `νU x`, `noiseCovOp νU x` acts on `v` by
`∫ u, inner ℝ u v • u ∂(νU x)`. -/
theorem noiseCovOp_apply {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (fun u ↦ ‖u‖ ^ 2) (νU x))
    (v : EuclideanSpace ℝ (Fin d)) :
    noiseCovOp νU x v = ∫ u, inner ℝ u v • u ∂(νU x) := by
  have h_int_op : Integrable (rankOneTensor (d := d)) (νU x) :=
    hint.mono' continuous_rankOneTensor.aestronglyMeasurable
      (Filter.Eventually.of_forall norm_rankOneTensor_le)
  have heval := (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin d)) v).integral_comp_comm
    h_int_op
  simpa [noiseCovOp, rankOneTensor] using heval.symm

/-- Operator-norm bound `‖noiseCovOp νU x‖ ≤ ∫ u, ‖u‖ ^ 2 ∂(νU x)` under square-integrability. -/
theorem norm_noiseCovOp_le {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {x : EuclideanSpace ℝ (Fin d)} (hint : Integrable (fun u ↦ ‖u‖ ^ 2) (νU x)) :
    ‖noiseCovOp νU x‖ ≤ ∫ u, ‖u‖ ^ 2 ∂(νU x) := by
  have h_int_op : Integrable (rankOneTensor (d := d)) (νU x) :=
    hint.mono' continuous_rankOneTensor.aestronglyMeasurable
      (Filter.Eventually.of_forall norm_rankOneTensor_le)
  exact (norm_integral_le_integral_norm _).trans
    (integral_mono h_int_op.norm hint norm_rankOneTensor_le)

/-- Fourth-order smoothness and bounded-kurtosis assumption for Richardson–Romberg bias
extrapolation: `V` is `ell`-Lipschitz and `C^4` with bounded derivatives of orders `1..4`, `νU` is
a Markov kernel whose fourth noise moment is strictly below `deltaKyrt ^ 4` (`0 < deltaKyrt`),
and `noiseCovOp νU` is `C^3` with derivatives of orders `1..3` strictly bounded by `G`. -/
def HasFourthOrderSmoothNoise (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (ell deltaKyrt G : ℝ) : Prop :=
  IsLipschitzOp V ell ∧ ContDiff ℝ 4 V ∧
    (∀ i ∈ ({1, 2, 3, 4} : Set ℕ), ∃ B_i ≥ 0, ∀ x, ‖iteratedFDeriv ℝ i V x‖ ≤ B_i) ∧
    (0 < deltaKyrt ∧ IsMarkovKernel νU) ∧
    (∀ x, Integrable (fun u ↦ ‖u‖ ^ 4) (νU x) ∧ ∫ u, ‖u‖ ^ 4 ∂(νU x) < deltaKyrt ^ 4) ∧
    0 < G ∧ ContDiff ℝ 3 (noiseCovOp νU) ∧
    ∀ i ∈ ({1, 2, 3} : Set ℕ), ∀ x, ‖iteratedFDeriv ℝ i (noiseCovOp νU) x‖ < G

/-- Definitional unfolding of `HasFourthOrderSmoothNoise`. -/
theorem hasFourthOrderSmoothNoise_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (ell deltaKyrt G : ℝ) :
    HasFourthOrderSmoothNoise V νU ell deltaKyrt G =
      (IsLipschitzOp V ell ∧ ContDiff ℝ 4 V ∧
        (∀ i ∈ ({1, 2, 3, 4} : Set ℕ), ∃ B_i ≥ 0, ∀ x, ‖iteratedFDeriv ℝ i V x‖ ≤ B_i) ∧
        (0 < deltaKyrt ∧ IsMarkovKernel νU) ∧
        (∀ x, Integrable (fun u ↦ ‖u‖ ^ 4) (νU x) ∧ ∫ u, ‖u‖ ^ 4 ∂(νU x) < deltaKyrt ^ 4) ∧
        0 < G ∧ ContDiff ℝ 3 (noiseCovOp νU) ∧
        ∀ i ∈ ({1, 2, 3} : Set ℕ), ∀ x, ‖iteratedFDeriv ℝ i (noiseCovOp νU) x‖ < G) := by
  rfl

@[simp, grind =]
theorem hasFourthOrderSmoothNoise_iff {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {ell deltaKyrt G : ℝ} :
    HasFourthOrderSmoothNoise V νU ell deltaKyrt G ↔
      IsLipschitzOp V ell ∧ ContDiff ℝ 4 V ∧
        (∀ i ∈ ({1, 2, 3, 4} : Set ℕ), ∃ B_i ≥ 0, ∀ x, ‖iteratedFDeriv ℝ i V x‖ ≤ B_i) ∧
        (0 < deltaKyrt ∧ IsMarkovKernel νU) ∧
        (∀ x, Integrable (fun u ↦ ‖u‖ ^ 4) (νU x) ∧ ∫ u, ‖u‖ ^ 4 ∂(νU x) < deltaKyrt ^ 4) ∧
        0 < G ∧ ContDiff ℝ 3 (noiseCovOp νU) ∧
        ∀ i ∈ ({1, 2, 3} : Set ℕ), ∀ x, ‖iteratedFDeriv ℝ i (noiseCovOp νU) x‖ < G := by
  rfl

/-- Under `HasFourthOrderSmoothNoise`, the noise kernel `νU` is a Markov kernel. -/
theorem HasFourthOrderSmoothNoise.isMarkovKernel
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} {ell deltaKyrt G : ℝ}
    (h : HasFourthOrderSmoothNoise V νU ell deltaKyrt G) : IsMarkovKernel νU :=
  (hasFourthOrderSmoothNoise_iff.mp h).2.2.2.1.2

/-- Under `HasFourthOrderSmoothNoise`, `‖u‖ ^ 2` is integrable against `νU x` for every `x`. -/
theorem HasFourthOrderSmoothNoise.integrable_sq
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} {ell deltaKyrt G : ℝ}
    (h : HasFourthOrderSmoothNoise V νU ell deltaKyrt G) :
    ∀ x, Integrable (fun u ↦ ‖u‖ ^ 2) (νU x) := by
  have : IsMarkovKernel νU := h.isMarkovKernel
  have h4 := (hasFourthOrderSmoothNoise_iff.mp h).2.2.2.2.1
  intro x
  refine ((integrable_const (1 : ℝ)).add (h4 x).1).mono'
    (continuous_norm.pow 2).aestronglyMeasurable (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg ‖u‖)]
  dsimp only [Pi.add_apply]
  rw [show ‖u‖ ^ 4 = (‖u‖ ^ 2) ^ 2 by ring]
  nlinarith [sq_nonneg (‖u‖ ^ 2 - 1)]

end StochasticAssumptions

/-! ### 2. SGDA and SEG Updates, Markov Transition Kernels, Energy, and Cesàro Averages -/

section Algorithms

variable {d : ℕ}

/-- Every `IsLipschitzOp` operator is Borel measurable. -/
theorem IsLipschitzOp.measurable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {ell : ℝ} (h : IsLipschitzOp V ell) : Measurable V :=
  h.continuous.measurable

/-- One-step update map `x - gamma • (V x + u)` of Stochastic Gradient Descent Ascent (SGDA). -/
def sgdaStep (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gamma : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - gamma • (V x + u)

/-- Definitional unfolding of `sgdaStep`. -/
theorem sgdaStep_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gamma : ℝ) :
    sgdaStep V gamma = fun x u ↦ x - gamma • (V x + u) := by
  rfl

@[simp, grind =]
theorem sgdaStep_apply (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gamma : ℝ)
    (x u : EuclideanSpace ℝ (Fin d)) :
    sgdaStep V gamma x u = x - gamma • (V x + u) := by
  rfl

/-- Extrapolation look-ahead step `x - gamma • (V x + u₁)` of Stochastic Extragradient (SEG). -/
def segHalfStep (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gamma : ℝ)
    (x u₁ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - gamma • (V x + u₁)

/-- Definitional unfolding of `segHalfStep`. -/
theorem segHalfStep_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gamma : ℝ) :
    segHalfStep V gamma = fun x u₁ ↦ x - gamma • (V x + u₁) := by
  rfl

@[simp, grind =]
theorem segHalfStep_apply (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gamma : ℝ)
    (x u₁ : EuclideanSpace ℝ (Fin d)) :
    segHalfStep V gamma x u₁ = x - gamma • (V x + u₁) := by
  rfl

/-- Full double step-size update `x - (alpha * gamma) • (V (segHalfStep V gamma x u₁) + u₂)` of
Stochastic Extragradient (SEG). -/
def segStep (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (alpha gamma : ℝ)
    (x u₁ u₂ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  x - (alpha * gamma) • (V (segHalfStep V gamma x u₁) + u₂)

/-- Definitional unfolding of `segStep`. -/
theorem segStep_def (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (alpha gamma : ℝ) :
    segStep V alpha gamma =
      fun x u₁ u₂ ↦ x - (alpha * gamma) • (V (segHalfStep V gamma x u₁) + u₂) := by
  rfl

@[simp, grind =]
theorem segStep_apply (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (alpha gamma : ℝ)
    (x u₁ u₂ : EuclideanSpace ℝ (Fin d)) :
    segStep V alpha gamma x u₁ u₂ =
      x - (alpha * gamma) • (V (segHalfStep V gamma x u₁) + u₂) := by
  rfl

/-- Joint Borel measurability of `sgdaStep` in `(x, u)` when `V` is measurable. -/
theorem measurable_uncurry_sgdaStep {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (gamma : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      sgdaStep V gamma p.1 p.2) :=
  measurable_fst.sub (((hV.comp measurable_fst).add measurable_snd).const_smul gamma)

/-- Joint Borel measurability of `segHalfStep` in `(x, u₁)` when `V` is measurable. -/
theorem measurable_uncurry_segHalfStep
    {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hV : Measurable V) (gamma : ℝ) :
    Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      segHalfStep V gamma p.1 p.2) :=
  measurable_uncurry_sgdaStep hV gamma

/-- Joint Borel measurability of `segStep` in `((x, u₁), u₂)` when `V` is measurable. -/
theorem measurable_segStep_triple {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (alpha gamma : ℝ) :
    Measurable (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      segStep V alpha gamma q.1.1 q.1.2 q.2) :=
  (measurable_fst.comp measurable_fst).sub
    (((hV.comp ((measurable_uncurry_segHalfStep hV gamma).comp measurable_fst)).add
      measurable_snd).const_smul (alpha * gamma))

/-- Time-homogeneous Markov transition kernel on `EuclideanSpace ℝ (Fin d)` induced by constant
step-size SGDA with state-dependent noise kernel `νU` (defaulting to `Measure.dirac 0` if `V` is
not Borel measurable so `IsMarkovKernel` holds unconditionally). -/
def sgdaKernel (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if Measurable V then
    (Kernel.id ×ₖ νU).map (fun p ↦ sgdaStep V gamma p.1 p.2)
  else
    Kernel.const _ (Measure.dirac 0)

/-- Definitional unfolding of `sgdaKernel` when `V` is Borel measurable. -/
theorem sgdaKernel_eq_of_measurable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    sgdaKernel V gamma νU = (Kernel.id ×ₖ νU).map (fun p ↦ sgdaStep V gamma p.1 p.2) := by
  classical
  simp [sgdaKernel, hV]

/-- `sgdaKernel` is a Markov kernel whenever `νU` is a Markov kernel. -/
instance instIsMarkovKernelSgdaKernel (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (gamma : ℝ) (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel νU] : IsMarkovKernel (sgdaKernel V gamma νU) := by
  classical
  unfold sgdaKernel
  split_ifs with hV
  · exact Kernel.IsMarkovKernel.map _ (measurable_uncurry_sgdaStep hV gamma)
  · infer_instance

/-- Pointwise measure formula for `sgdaKernel`: from state `x`, the next state is the pushforward
of `νU x` along `u ↦ sgdaStep V gamma x u`. -/
@[simp]
theorem sgdaKernel_apply {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel νU]
    (x : EuclideanSpace ℝ (Fin d)) :
    sgdaKernel V gamma νU x = (νU x).map (sgdaStep V gamma x) := by
  have hm := measurable_uncurry_sgdaStep hV gamma
  have hmk : Measurable (Prod.mk x :
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) :=
    measurable_const.prodMk measurable_id
  rw [sgdaKernel_eq_of_measurable hV gamma νU, Kernel.map_apply _ hm, Kernel.prod_apply,
    Kernel.id_apply, Measure.dirac_prod, Measure.map_map hm hmk]
  rfl

/-- Transition probability `sgdaKernel V gamma νU x B` on a measurable set `B`. -/
theorem sgdaKernel_apply_set {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel νU]
    (x : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    sgdaKernel V gamma νU x B = (νU x) {u | sgdaStep V gamma x u ∈ B} := by
  have hm : Measurable (sgdaStep V gamma x) :=
    (measurable_uncurry_sgdaStep hV gamma).comp (measurable_const.prodMk measurable_id)
  rw [sgdaKernel_apply hV gamma νU x, Measure.map_apply hm hB]
  rfl

/-- Time-homogeneous Markov transition kernel on `EuclideanSpace ℝ (Fin d)` induced by double
step-size SEG with independent two-stage noise draws from `νU`. -/
def segKernel (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (alpha gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)) := by
  classical
  exact if hV : Measurable V then
    (((Kernel.id ×ₖ νU.comap (fun p ↦ segHalfStep V gamma p.1 p.2)
        (measurable_uncurry_segHalfStep hV gamma)).map
      (fun q ↦ segStep V alpha gamma q.1.1 q.1.2 q.2)) ∘ₖ (Kernel.id ×ₖ νU))
  else
    Kernel.const _ (Measure.dirac 0)

/-- Definitional unfolding of `segKernel` when `V` is Borel measurable. -/
theorem segKernel_eq_of_measurable {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (alpha gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) :
    segKernel V alpha gamma νU =
      (((Kernel.id ×ₖ νU.comap (fun p ↦ segHalfStep V gamma p.1 p.2)
          (measurable_uncurry_segHalfStep hV gamma)).map
        (fun q ↦ segStep V alpha gamma q.1.1 q.1.2 q.2)) ∘ₖ (Kernel.id ×ₖ νU)) := by
  classical
  simp [segKernel, hV]

/-- `segKernel` is a Markov kernel whenever `νU` is a Markov kernel. -/
instance instIsMarkovKernelSegKernel (V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (alpha gamma : ℝ) (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    [IsMarkovKernel νU] : IsMarkovKernel (segKernel V alpha gamma νU) := by
  classical
  unfold segKernel
  split_ifs with hV
  · have : IsMarkovKernel
        ((Kernel.id ×ₖ νU.comap
            (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
              segHalfStep V gamma p.1 p.2)
            (measurable_uncurry_segHalfStep hV gamma)).map
          (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
              EuclideanSpace ℝ (Fin d) ↦
            segStep V alpha gamma q.1.1 q.1.2 q.2)) :=
      Kernel.IsMarkovKernel.map _ (measurable_segStep_triple hV alpha gamma)
    infer_instance
  · infer_instance

/-- Pointwise measure formula for `segKernel` at state `x` via two-stage `Measure.bind` over `u₁`
and pushforward over `u₂`. -/
@[simp]
theorem segKernel_apply {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (alpha gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel νU]
    (x : EuclideanSpace ℝ (Fin d)) :
    segKernel V alpha gamma νU x =
      (νU x).bind (fun u₁ ↦ (νU (segHalfStep V gamma x u₁)).map (segStep V alpha gamma x u₁)) := by
  have hhalf := measurable_uncurry_segHalfStep hV gamma
  have htri := measurable_segStep_triple hV alpha gamma
  let κ₂ := (Kernel.id ×ₖ νU.comap
    (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      segHalfStep V gamma p.1 p.2) hhalf).map
    (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
        EuclideanSpace ℝ (Fin d) ↦
      segStep V alpha gamma q.1.1 q.1.2 q.2)
  have hκ₂_apply : ∀ p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d),
      κ₂ p = (νU (segHalfStep V gamma p.1 p.2)).map (segStep V alpha gamma p.1 p.2) := fun p ↦ by
    have hmk : Measurable (Prod.mk p :
        EuclideanSpace ℝ (Fin d) →
          (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
      measurable_const.prodMk measurable_id
    simp only [κ₂, Kernel.map_apply _ htri, Kernel.prod_apply, Kernel.id_apply, Kernel.comap_apply]
    rw [Measure.dirac_prod, Measure.map_map htri hmk]
    rfl
  rw [segKernel_eq_of_measurable hV alpha gamma νU, Kernel.comp_apply, Kernel.prod_apply,
    Kernel.id_apply]
  change ((Measure.dirac x).prod (νU x)).bind κ₂ = _
  rw [Measure.dirac_prod,
    Measure.bind_map (measurable_const.prodMk measurable_id : Measurable (Prod.mk x)).aemeasurable
      κ₂.measurable.aemeasurable]
  exact Measure.bind_congr_right (Filter.Eventually.of_forall fun u₁ ↦ hκ₂_apply (x, u₁))

/-- Transition probability `segKernel V alpha gamma νU x B` on a measurable set `B`. -/
theorem segKernel_apply_set {V : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hV : Measurable V) (alpha gamma : ℝ)
    (νU : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsSFiniteKernel νU]
    (x : EuclideanSpace ℝ (Fin d)) {B : Set (EuclideanSpace ℝ (Fin d))} (hB : MeasurableSet B) :
    segKernel V alpha gamma νU x B =
      ∫⁻ u₁, νU (segHalfStep V gamma x u₁) {u₂ | segStep V alpha gamma x u₁ u₂ ∈ B} ∂(νU x) := by
  have htri := measurable_segStep_triple hV alpha gamma
  have hmeas_map : Measurable (fun u₁ : EuclideanSpace ℝ (Fin d) ↦
      (νU (segHalfStep V gamma x u₁)).map (segStep V alpha gamma x u₁)) := by
    let κ₂ := (Kernel.id ×ₖ νU.comap
      (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        segHalfStep V gamma p.1 p.2)
      (measurable_uncurry_segHalfStep hV gamma)).map
      (fun q : (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) ×
          EuclideanSpace ℝ (Fin d) ↦
        segStep V alpha gamma q.1.1 q.1.2 q.2)
    have heq : (fun u₁ ↦ (νU (segHalfStep V gamma x u₁)).map (segStep V alpha gamma x u₁)) =
        fun u₁ ↦ κ₂ (x, u₁) := by
      ext1 u₁
      have hmk : Measurable (Prod.mk (x, u₁) :
          EuclideanSpace ℝ (Fin d) →
            (EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)) :=
        measurable_const.prodMk measurable_id
      simp only [κ₂, Kernel.map_apply _ htri, Kernel.prod_apply, Kernel.id_apply,
        Kernel.comap_apply]
      rw [Measure.dirac_prod, Measure.map_map htri hmk]
      rfl
    rw [heq]
    exact κ₂.measurable.comp (measurable_const.prodMk measurable_id)
  rw [segKernel_apply hV alpha gamma νU x, Measure.bind_apply hB hmeas_map.aemeasurable]
  refine lintegral_congr fun u₁ ↦ ?_
  have hm₂ : Measurable (segStep V alpha gamma x u₁) :=
    htri.comp ((measurable_const.prodMk measurable_const).prodMk measurable_id)
  rw [Measure.map_apply hm₂ hB]
  rfl

/-- Quadratic Lyapunov energy function `‖x - xStar‖ ^ 2 + 1` anchored at `xStar`. -/
def lyapunovEnergy (xStar x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ‖x - xStar‖ ^ 2 + 1

/-- Definitional unfolding of `lyapunovEnergy`. -/
theorem lyapunovEnergy_def (xStar : EuclideanSpace ℝ (Fin d)) :
    lyapunovEnergy xStar = fun x ↦ ‖x - xStar‖ ^ 2 + 1 := by
  rfl

@[simp, grind =]
theorem lyapunovEnergy_apply (xStar x : EuclideanSpace ℝ (Fin d)) :
    lyapunovEnergy xStar x = ‖x - xStar‖ ^ 2 + 1 := by
  rfl

/-- `lyapunovEnergy xStar x` is bounded below by `1` everywhere. -/
theorem one_le_lyapunovEnergy (xStar x : EuclideanSpace ℝ (Fin d)) :
    1 ≤ lyapunovEnergy xStar x := by
  rw [lyapunovEnergy_apply]
  linarith [sq_nonneg ‖x - xStar‖]

/-- Strict positivity of `lyapunovEnergy`. -/
theorem lyapunovEnergy_pos (xStar x : EuclideanSpace ℝ (Fin d)) :
    0 < lyapunovEnergy xStar x :=
  zero_lt_one.trans_le (one_le_lyapunovEnergy xStar x)

/-- Continuity of `lyapunovEnergy xStar`. -/
theorem continuous_lyapunovEnergy (xStar : EuclideanSpace ℝ (Fin d)) :
    Continuous (lyapunovEnergy xStar) := by
  rw [lyapunovEnergy_def]
  exact (((continuous_id.sub continuous_const).norm).pow 2).add continuous_const

/-- Borel measurability of `lyapunovEnergy xStar`. -/
theorem measurable_lyapunovEnergy (xStar : EuclideanSpace ℝ (Fin d)) :
    Measurable (lyapunovEnergy xStar) :=
  (continuous_lyapunovEnergy xStar).measurable

/-- Cumulative observable sum `∑ t ∈ Finset.range (T + 1), phi (x t)` starting at `t = 0`. -/
def cesaroSum (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.range (T + 1), phi (x t)

/-- Definitional unfolding of `cesaroSum`. -/
theorem cesaroSum_def (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroSum phi x T = ∑ t ∈ Finset.range (T + 1), phi (x t) := by
  rfl

@[simp, grind =]
theorem cesaroSum_apply (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroSum phi x T = ∑ t ∈ Finset.range (T + 1), phi (x t) := by
  rfl

/-- Normalized Cesàro mean `(T : ℝ)⁻¹ * cesaroSum phi x T` over `0 ≤ t ≤ T`. -/
def cesaroMean (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * cesaroSum phi x T

/-- Definitional unfolding of `cesaroMean`. -/
theorem cesaroMean_def (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroMean phi x T = (T : ℝ)⁻¹ * cesaroSum phi x T := by
  rfl

@[simp, grind =]
theorem cesaroMean_apply (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroMean phi x T = (T : ℝ)⁻¹ * cesaroSum phi x T := by
  rfl

/-- Positive-time cumulative sum `∑ t ∈ Finset.Icc 1 T, phi (x t)` over `1 ≤ t ≤ T`. -/
def cesaroSumIcc (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc 1 T, phi (x t)

/-- Definitional unfolding of `cesaroSumIcc`. -/
theorem cesaroSumIcc_def (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroSumIcc phi x T = ∑ t ∈ Finset.Icc 1 T, phi (x t) := by
  rfl

@[simp, grind =]
theorem cesaroSumIcc_apply (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroSumIcc phi x T = ∑ t ∈ Finset.Icc 1 T, phi (x t) := by
  rfl

/-- Normalized positive-time Cesàro mean `(T : ℝ)⁻¹ * cesaroSumIcc phi x T` over `1 ≤ t ≤ T`. -/
def cesaroMeanIcc (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * cesaroSumIcc phi x T

/-- Definitional unfolding of `cesaroMeanIcc`. -/
theorem cesaroMeanIcc_def (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroMeanIcc phi x T = (T : ℝ)⁻¹ * cesaroSumIcc phi x T := by
  rfl

@[simp, grind =]
theorem cesaroMeanIcc_apply (phi : EuclideanSpace ℝ (Fin d) → ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d))
    (T : ℕ) :
    cesaroMeanIcc phi x T = (T : ℝ)⁻¹ * cesaroSumIcc phi x T := by
  rfl

end Algorithms

end Papers.arxiv_2306_16502
