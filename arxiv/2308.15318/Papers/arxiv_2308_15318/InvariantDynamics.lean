module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason J. Bramburger, Giovanni Fantuzzi,
   "Data-driven Discovery of Invariant Measures", arXiv:2308.15318,
   https://arxiv.org/abs/2308.15318, DOI: https://doi.org/10.1098/rspa.2023.0627. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Dynamics.Ergodic.Ergodic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Analysis.Convex.Basic
import Mathlib.Dynamics.Ergodic.Extreme
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Topology.ContinuousMap.Compact
import TauCeti.MeasureTheory.Integral.Bind

/-!
# Invariant Measures, Koopman and Perron–Frobenius Operators, and Lie Derivatives

This module formalizes the dynamical-systems foundations of Bramburger and Fantuzzi:

* **Invariant probability measures, Koopman and Perron–Frobenius operators**:
  characterization of invariant Borel probability measures via fixed points of the
  Perron–Frobenius pushforward operator and via vanishing integrals of `𝒦 g - g` for all
  continuous observables `g ∈ C(X, ℝ)` on compact metrizable spaces.
* **Convexity and ergodic measures**: convexity of the set of invariant Borel probability
  measures and equivalence between ergodicity and membership in its extreme points.
* **Physical measures and Birkhoff polynomial averages**: finite-time polynomial Birkhoff
  averages, convergence to moments for physical measures, and the quadratic moment-matching
  objective `F(y) = ∑_{α ∈ I} (y_α - ỹ_α)^2`.
* **Continuous-time and stochastic Lie derivatives**: Lie derivatives for autonomous ODEs,
  discrete-time stochastic maps (with stationary integral vanishing), Itô SDEs, and finite-step
  approximate Lie derivative matrices `L_{k,ℓ} = τ⁻¹ (K_{k,ℓ} - Θ_{k,ℓ})`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Matrix Topology

namespace Papers.arxiv_2308_15318

/-! ### Invariant Probability Measures, Koopman and Perron–Frobenius Operators -/

/-- A Borel probability measure `μ` on `X` is invariant under `f : X → X` if `f` is
measure-preserving with respect to `μ`, i.e. `μ (f ⁻¹' A) = μ A` for every measurable set `A`. -/
@[nolint defsWithUnderscore]
def IsInvariantProbMeasure {X : Type*} [MeasurableSpace X]
    (f : X → X) (μ : ProbabilityMeasure X) : Prop :=
  MeasurePreserving f (μ : Measure X) (μ : Measure X)

theorem isInvariantProbMeasure_def {X : Type*} [MeasurableSpace X]
    (f : X → X) (μ : ProbabilityMeasure X) :
    IsInvariantProbMeasure f μ = MeasurePreserving f (μ : Measure X) (μ : Measure X) := by
  unfold IsInvariantProbMeasure
  rfl

@[simp]
theorem isInvariantProbMeasure_iff {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : ProbabilityMeasure X} :
    IsInvariantProbMeasure f μ ↔ MeasurePreserving f (μ : Measure X) (μ : Measure X) :=
  Iff.rfl

theorem isInvariantProbMeasure_measure_preimage {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : ProbabilityMeasure X} (hμ : IsInvariantProbMeasure f μ)
    {A : Set X} (hA : MeasurableSet A) :
    (μ : Measure X) (f ⁻¹' A) = (μ : Measure X) A :=
  MeasurePreserving.measure_preimage (isInvariantProbMeasure_iff.mp hμ) hA.nullMeasurableSet

/-- The Koopman operator `𝒦 : C(X, ℝ) →ₗ[ℝ] C(X, ℝ)` associated to a continuous map `f : X → X`,
acting on continuous observables `g` by precomposition `(𝒦 g)(x) = g(f(x))`. -/
@[nolint defsWithUnderscore]
def koopmanOp {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f) :
    C(X, ℝ) →ₗ[ℝ] C(X, ℝ) where
  toFun g := g.comp ⟨f, hf⟩
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl

theorem koopmanOp_def {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f) :
    ⇑(koopmanOp hf) = fun g : C(X, ℝ) ↦ g.comp ⟨f, hf⟩ := by
  unfold koopmanOp
  rfl

@[simp]
theorem koopmanOp_apply {X : Type*} [TopologicalSpace X] {f : X → X} (hf : Continuous f)
    (g : C(X, ℝ)) (x : X) :
    koopmanOp hf g x = g (f x) := by
  unfold koopmanOp
  rfl

/-- The Perron–Frobenius operator `𝒫` associated to `f : X → X`, sending a measure `μ` to its
pushforward `Measure.map f μ` so that `(𝒫 μ)(A) = μ(f ⁻¹' A)` on measurable sets `A`. -/
@[nolint defsWithUnderscore]
noncomputable def perronFrobeniusOp {X : Type*} [MeasurableSpace X]
    (f : X → X) (μ : Measure X) : Measure X :=
  Measure.map f μ

theorem perronFrobeniusOp_def {X : Type*} [MeasurableSpace X]
    (f : X → X) (μ : Measure X) :
    perronFrobeniusOp f μ = Measure.map f μ := by
  unfold perronFrobeniusOp
  rfl

@[simp]
theorem perronFrobeniusOp_apply {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) (μ : Measure X) {A : Set X} (hA : MeasurableSet A) :
    perronFrobeniusOp f μ A = μ (f ⁻¹' A) := by
  rw [perronFrobeniusOp_def, Measure.map_apply hf hA]

/-- A Borel probability measure `μ` is invariant under a measurable map `f` if and only if
`μ` is a fixed point of the Perron–Frobenius operator, `𝒫 μ = μ`. -/
theorem isInvariantProbMeasure_iff_perronFrobenius {X : Type*} [MeasurableSpace X]
    {f : X → X} (hf : Measurable f) (μ : ProbabilityMeasure X) :
    IsInvariantProbMeasure f μ ↔ perronFrobeniusOp f (μ : Measure X) = (μ : Measure X) := by
  rw [isInvariantProbMeasure_iff, perronFrobeniusOp_def]
  exact ⟨fun h ↦ h.map_eq, fun h ↦ ⟨hf, h⟩⟩

private theorem integrable_continuousMap_of_compact {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (ν : Measure X) [IsFiniteMeasure ν] (g : C(X, ℝ)) :
    Integrable g ν :=
  (BoundedContinuousFunction.mkOfCompact g).integrable ν

/-- On a compact metrizable space `X`, a Borel probability measure `μ` is invariant under a
continuous map `f : X → X` if and only if `∫ (𝒦 g - g) dμ = 0` for every continuous observable
`g ∈ C(X, ℝ)`. -/
theorem isInvariantProbMeasure_iff_koopman_integral
    {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [TopologicalSpace.PseudoMetrizableSpace X] [MeasurableSpace X] [BorelSpace X]
    {f : X → X} (hf : Continuous f) (μ : ProbabilityMeasure X) :
    IsInvariantProbMeasure f μ ↔
      ∀ g : C(X, ℝ), ∫ x : X, (koopmanOp hf g x - g x) ∂(μ : Measure X) = 0 := by
  constructor
  · intro hμ g
    have hmp : MeasurePreserving f (μ : Measure X) (μ : Measure X) :=
      isInvariantProbMeasure_iff.mp hμ
    have hg : Integrable g (μ : Measure X) :=
      integrable_continuousMap_of_compact (μ : Measure X) g
    have hkg : Integrable (koopmanOp hf g) (μ : Measure X) :=
      integrable_continuousMap_of_compact (μ : Measure X) (koopmanOp hf g)
    rw [integral_sub hkg hg]
    have hmap : ∫ x : X, g (f x) ∂(μ : Measure X) = ∫ y : X, g y ∂(μ : Measure X) := by
      rw [← MeasureTheory.integral_map hf.aemeasurable g.continuous.aestronglyMeasurable,
        hmp.map_eq]
    simpa [koopmanOp_apply, sub_eq_zero] using hmap
  · intro hint
    rw [isInvariantProbMeasure_iff_perronFrobenius hf.measurable μ, perronFrobeniusOp_def]
    have hprob : IsProbabilityMeasure (Measure.map f (μ : Measure X)) :=
      (Measure.isProbabilityMeasure_map_iff hf.aemeasurable).mpr inferInstance
    apply MeasureTheory.ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro b
    let g : C(X, ℝ) := b.toContinuousMap
    have hg : Integrable g (μ : Measure X) :=
      integrable_continuousMap_of_compact (μ : Measure X) g
    have hkg : Integrable (koopmanOp hf g) (μ : Measure X) :=
      integrable_continuousMap_of_compact (μ : Measure X) (koopmanOp hf g)
    have h0 := hint g
    rw [integral_sub hkg hg, sub_eq_zero] at h0
    rw [MeasureTheory.integral_map hf.aemeasurable b.continuous.aestronglyMeasurable]
    exact h0

/-- Specialization of `isInvariantProbMeasure_iff_koopman_integral` to a compact subset
`X ⊆ ℝⁿ`. -/
theorem isInvariantProbMeasure_iff_koopman_integral_of_isCompact {n : ℕ}
    {X : Set (Fin n → ℝ)} (hX : IsCompact X) {f : X → X} (hf : Continuous f)
    (μ : ProbabilityMeasure X) :
    IsInvariantProbMeasure f μ ↔
      ∀ g : C(X, ℝ), ∫ x : X, (koopmanOp hf g x - g x) ∂(μ : Measure X) = 0 := by
  have : CompactSpace X := isCompact_iff_compactSpace.mp hX
  exact isInvariantProbMeasure_iff_koopman_integral hf μ

/-! ### Convexity and Ergodic Measures as Extreme Points -/

/-- The set of all `f`-invariant Borel probability measures on `X`. -/
@[nolint defsWithUnderscore]
def invariantProbMeasureSet {X : Type*} [MeasurableSpace X] (f : X → X) : Set (Measure X) :=
  {μ | IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ}

theorem invariantProbMeasureSet_def {X : Type*} [MeasurableSpace X] (f : X → X) :
    invariantProbMeasureSet f = {μ | IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ} := by
  unfold invariantProbMeasureSet
  rfl

@[simp]
theorem mem_invariantProbMeasureSet_iff {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} :
    μ ∈ invariantProbMeasureSet f ↔ IsProbabilityMeasure μ ∧ MeasurePreserving f μ μ :=
  Iff.rfl

/-- The set of invariant Borel probability measures of any measurable self-map is convex. -/
theorem convex_invariantProbMeasureSet {X : Type*} [MeasurableSpace X] (f : X → X) :
    Convex ℝ≥0∞ (invariantProbMeasureSet f) := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  rcases hμ₁ with ⟨hprob₁, hmp₁⟩
  rcases hμ₂ with ⟨hprob₂, hmp₂⟩
  refine ⟨⟨?_⟩, ⟨hmp₁.measurable, ?_⟩⟩
  · simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hprob₁.measure_univ, hprob₂.measure_univ, mul_one, hab]
  · ext s hs
    simp only [Measure.map_apply hmp₁.measurable hs, FunLike.coe_add, Pi.add_apply,
      FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      hmp₁.measure_preimage hs.nullMeasurableSet, hmp₂.measure_preimage hs.nullMeasurableSet]

/-- Convexity of `invariantProbMeasureSet f` stated with real coefficients `a, b ≥ 0`,
`a + b = 1` acting via `ENNReal.ofReal`. -/
theorem convex_real_invariantProbMeasureSet {X : Type*} [MeasurableSpace X] (f : X → X) :
    ∀ ⦃μ₁⦄, μ₁ ∈ invariantProbMeasureSet f →
      ∀ ⦃μ₂⦄, μ₂ ∈ invariantProbMeasureSet f →
      ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
        ENNReal.ofReal a • μ₁ + ENNReal.ofReal b • μ₂ ∈ invariantProbMeasureSet f := by
  intro μ₁ hμ₁ μ₂ hμ₂ a b ha hb hab
  refine convex_invariantProbMeasureSet f hμ₁ hμ₂ (bot_le : (0 : ℝ≥0∞) ≤ _)
    (bot_le : (0 : ℝ≥0∞) ≤ _) ?_
  rw [← ENNReal.ofReal_add ha hb, hab, ENNReal.ofReal_one]

/-- An invariant Borel probability measure is ergodic if and only if it is an extreme point of
the convex set of all invariant Borel probability measures. -/
theorem ergodic_iff_mem_extremePoints {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} [IsProbabilityMeasure μ] :
    Ergodic f μ ↔ μ ∈ Set.extremePoints ℝ≥0∞ (invariantProbMeasureSet f) := by
  rw [Ergodic.iff_mem_extremePoints]
  have hset : invariantProbMeasureSet f =
      {ν | MeasurePreserving f ν ν ∧ IsProbabilityMeasure ν} := by
    ext ν
    simp only [mem_invariantProbMeasureSet_iff, Set.mem_ofPred_eq, and_comm]
  rw [hset]

/-- Variant of `ergodic_iff_mem_extremePoints` taking explicit membership
`μ ∈ invariantProbMeasureSet f`. -/
theorem ergodic_iff_mem_extremePoints_of_mem {X : Type*} [MeasurableSpace X]
    {f : X → X} {μ : Measure X} (hμ : μ ∈ invariantProbMeasureSet f) :
    Ergodic f μ ↔ μ ∈ Set.extremePoints ℝ≥0∞ (invariantProbMeasureSet f) := by
  have : IsProbabilityMeasure μ := (mem_invariantProbMeasureSet_iff.mp hμ).1
  exact ergodic_iff_mem_extremePoints

/-! ### Physical Measures and Birkhoff Polynomial Averages -/

/-- The finite-time Birkhoff average `(1 / N) ∑_{k=0}^{N-1} (f^[k] x₀)^α` of the monomial
`x ↦ ∏ i, (x i) ^ (α i)` along the trajectory of `x₀` under `f`. -/
@[nolint defsWithUnderscore]
noncomputable def birkhoffPolyAverage {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (α : Fin n →₀ ℕ) (N : ℕ) (x₀ : Fin n → ℝ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∏ i : Fin n, (f^[k] x₀ i) ^ α i

theorem birkhoffPolyAverage_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (α : Fin n →₀ ℕ) (N : ℕ) (x₀ : Fin n → ℝ) :
    birkhoffPolyAverage f α N x₀ =
      (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ∏ i : Fin n, (f^[k] x₀ i) ^ α i := by
  unfold birkhoffPolyAverage
  rfl

@[simp]
theorem birkhoffPolyAverage_zero {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (α : Fin n →₀ ℕ) (x₀ : Fin n → ℝ) :
    birkhoffPolyAverage f α 0 x₀ = 0 := by
  simp [birkhoffPolyAverage_def]

/-- A Borel probability measure `μ` on `X ⊆ ℝⁿ` is a physical measure for `f : X → X` if for
Lebesgue-almost-every `x ∈ X` and every continuous observable `g ∈ C(X, ℝ)`, the Birkhoff
time averages `(1 / N) ∑_{k=0}^{N-1} g(f^[k](x))` converge to `∫ y, g y ∂μ` as `N → ∞`. -/
@[nolint defsWithUnderscore]
def IsPhysicalMeasure {n : ℕ} (X : Set (Fin n → ℝ)) (f : X → X)
    (μ : ProbabilityMeasure X) : Prop :=
  ∀ᵐ x : X ∂(Measure.comap Subtype.val volume), ∀ g : C(X, ℝ),
    Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (f^[k] x))
      Filter.atTop (nhds (∫ y : X, g y ∂(μ : Measure X)))

theorem isPhysicalMeasure_def {n : ℕ} (X : Set (Fin n → ℝ)) (f : X → X)
    (μ : ProbabilityMeasure X) :
    IsPhysicalMeasure X f μ =
      ∀ᵐ x : X ∂(Measure.comap Subtype.val volume), ∀ g : C(X, ℝ),
        Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (f^[k] x))
          Filter.atTop (nhds (∫ y : X, g y ∂(μ : Measure X))) := by
  unfold IsPhysicalMeasure
  rfl

@[simp]
theorem isPhysicalMeasure_iff {n : ℕ} {X : Set (Fin n → ℝ)} {f : X → X}
    {μ : ProbabilityMeasure X} :
    IsPhysicalMeasure X f μ ↔
      ∀ᵐ x : X ∂(Measure.comap Subtype.val volume), ∀ g : C(X, ℝ),
        Filter.Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, g (f^[k] x))
          Filter.atTop (nhds (∫ y : X, g y ∂(μ : Measure X))) :=
  Iff.rfl

private theorem iterate_val_eq_of_eq {n : ℕ} {X : Set (Fin n → ℝ)}
    {f : X → X} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ∀ x : X, F (x : Fin n → ℝ) = (f x : Fin n → ℝ)) (x₀ : X) :
    ∀ k : ℕ, F^[k] (x₀ : Fin n → ℝ) = ((f^[k] x₀ : X) : Fin n → ℝ)
  | 0 => rfl
  | k + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_val_eq_of_eq hF x₀ k, hF]

/-- For a physical measure `μ` of `f : X → X` and any ambient extension `F : ℝⁿ → ℝⁿ` of `f`,
the finite-time polynomial Birkhoff averages `birkhoffPolyAverage F α N x₀` converge for
Lebesgue-almost-every `x₀ ∈ X` to the `α`-moment `∫ x, x^α dμ(x)`. -/
theorem birkhoffPolyAverage_tendsto_of_isPhysicalMeasure {n : ℕ} {X : Set (Fin n → ℝ)}
    {f : X → X} {F : (Fin n → ℝ) → (Fin n → ℝ)}
    (hF : ∀ x : X, F (x : Fin n → ℝ) = (f x : Fin n → ℝ))
    {μ : ProbabilityMeasure X} (hμ : IsPhysicalMeasure X f μ) (α : Fin n →₀ ℕ) :
    ∀ᵐ x₀ : X ∂(Measure.comap Subtype.val volume),
      Filter.Tendsto (fun N : ℕ ↦ birkhoffPolyAverage F α N (x₀ : Fin n → ℝ))
        Filter.atTop
        (nhds (∫ y : X, ∏ i : Fin n, ((y : Fin n → ℝ) i) ^ α i ∂(μ : Measure X))) := by
  have hprod_cont : ∀ s : Finset (Fin n),
      Continuous (fun y : X ↦ ∏ i ∈ s, ((y : Fin n → ℝ) i) ^ α i) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      simpa using (continuous_const : Continuous fun _ : X ↦ (1 : ℝ))
    | @insert i s hi ih =>
      have hterm : Continuous (fun y : X ↦ ((y : Fin n → ℝ) i) ^ α i) :=
        ((continuous_apply i).comp continuous_subtype_val).pow (α i)
      have hmul : Continuous (fun y : X ↦
          ((y : Fin n → ℝ) i) ^ α i * ∏ j ∈ s, ((y : Fin n → ℝ) j) ^ α j) :=
        hterm.mul ih
      simpa [Finset.prod_insert hi] using hmul
  let gα : C(X, ℝ) :=
    ⟨fun y : X ↦ ∏ i : Fin n, ((y : Fin n → ℝ) i) ^ α i, hprod_cont Finset.univ⟩
  filter_upwards [isPhysicalMeasure_iff.mp hμ] with x₀ hx₀
  have hlim := hx₀ gα
  have heq : (fun N : ℕ ↦ birkhoffPolyAverage F α N (x₀ : Fin n → ℝ)) =
      (fun N : ℕ ↦ (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, gα (f^[k] x₀)) := by
    ext N
    simp [birkhoffPolyAverage_def, gα, iterate_val_eq_of_eq hF x₀]
  rw [heq]
  exact hlim

/-- The quadratic moment-matching objective `F(y) = ∑_{α ∈ I} (y(α) - ỹ(α))^2` used to target
a physical measure from empirical Birkhoff moment approximations `ỹ`. -/
@[nolint defsWithUnderscore]
def physicalMomentCost {n : ℕ} (I : Finset (Fin n →₀ ℕ))
    (yTilde : (Fin n →₀ ℕ) → ℝ) (y : (Fin n →₀ ℕ) → ℝ) : ℝ :=
  ∑ α ∈ I, (y α - yTilde α) ^ 2

theorem physicalMomentCost_def {n : ℕ} (I : Finset (Fin n →₀ ℕ))
    (yTilde : (Fin n →₀ ℕ) → ℝ) (y : (Fin n →₀ ℕ) → ℝ) :
    physicalMomentCost I yTilde y = ∑ α ∈ I, (y α - yTilde α) ^ 2 := by
  unfold physicalMomentCost
  rfl

@[simp]
theorem physicalMomentCost_apply {n : ℕ} (I : Finset (Fin n →₀ ℕ))
    (yTilde : (Fin n →₀ ℕ) → ℝ) (y : (Fin n →₀ ℕ) → ℝ) :
    physicalMomentCost I yTilde y = ∑ α ∈ I, (y α - yTilde α) ^ 2 := by
  unfold physicalMomentCost
  rfl

theorem physicalMomentCost_nonneg {n : ℕ} (I : Finset (Fin n →₀ ℕ))
    (yTilde y : (Fin n →₀ ℕ) → ℝ) :
    0 ≤ physicalMomentCost I yTilde y :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- The physical-measure moment-matching cost `y ↦ ∑_{α ∈ I} (y_α - ỹ_α)^2` is convex. -/
theorem convexOn_physicalMomentCost {n : ℕ} (I : Finset (Fin n →₀ ℕ))
    (yTilde : (Fin n →₀ ℕ) → ℝ) :
    ConvexOn ℝ Set.univ (physicalMomentCost I yTilde) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [physicalMomentCost_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun α _ ↦ ?_
  have hsq : ConvexOn ℝ Set.univ (fun t : ℝ ↦ t ^ 2) :=
    Even.convexOn_pow (by decide : Even 2)
  have hlin : a * x α + b * y α - yTilde α =
      a * (x α - yTilde α) + b * (y α - yTilde α) := by
    calc
      a * x α + b * y α - yTilde α =
          a * x α + b * y α - (a + b) * yTilde α := by rw [hab, one_mul]
      _ = a * (x α - yTilde α) + b * (y α - yTilde α) := by ring
  rw [hlin]
  simpa [smul_eq_mul] using
    hsq.2 (Set.mem_univ (x α - yTilde α)) (Set.mem_univ (y α - yTilde α)) ha hb hab

/-! ### Continuous-Time and Stochastic Lie Derivatives -/

/-- The Lie derivative `ℒ g = f · ∇g` of a differentiable observable `g : (Fin n → ℝ) → ℝ`
along an autonomous ordinary differential equation `dx/dt = f(x)`. -/
@[nolint defsWithUnderscore]
noncomputable def odeLieDerivative {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, f x i * fderiv ℝ g x (Pi.single i 1)

theorem odeLieDerivative_def {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    odeLieDerivative f g x = ∑ i : Fin n, f x i * fderiv ℝ g x (Pi.single i 1) := by
  unfold odeLieDerivative
  rfl

@[simp]
theorem odeLieDerivative_apply {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    odeLieDerivative f g x = ∑ i : Fin n, f x i * fderiv ℝ g x (Pi.single i 1) := by
  unfold odeLieDerivative
  rfl

/-- The coordinate Lie derivative `∑ i, f(x)_i ∂_i g(x)` equals the directional Fréchet
derivative `Dg(x)(f(x))`. -/
theorem odeLieDerivative_eq_fderiv {n : ℕ} (f : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    odeLieDerivative f g x = fderiv ℝ g x (f x) := by
  have hdecomp : f x = ∑ i : Fin n, f x i • Pi.single i (1 : ℝ) := by
    ext j
    simp [Pi.single_apply]
  conv_rhs => rw [hdecomp, map_sum]
  rw [odeLieDerivative_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- The Lie derivative `(ℒ g)(x) = ∫_Ω g(f(ω, x)) dπ(ω) - g(x)` of a continuous observable
`g ∈ C(X, ℝ)` for a discrete-time stochastic map `x_{n+1} = f(ω_n, x_n)` driven by a
probability space `(Ω, π)`. -/
@[nolint defsWithUnderscore]
noncomputable def stochasticMapLieDerivative {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] (π : Measure Ω) (f : Ω → X → X) (g : C(X, ℝ)) (x : X) : ℝ :=
  ∫ ω : Ω, g (f ω x) ∂π - g x

theorem stochasticMapLieDerivative_def {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] (π : Measure Ω) (f : Ω → X → X) (g : C(X, ℝ)) (x : X) :
    stochasticMapLieDerivative π f g x = ∫ ω : Ω, g (f ω x) ∂π - g x := by
  unfold stochasticMapLieDerivative
  rfl

@[simp]
theorem stochasticMapLieDerivative_apply {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] (π : Measure Ω) (f : Ω → X → X) (g : C(X, ℝ)) (x : X) :
    stochasticMapLieDerivative π f g x = ∫ ω : Ω, g (f ω x) ∂π - g x := by
  unfold stochasticMapLieDerivative
  rfl

/-- If `μ` is a stationary Borel probability measure on a compact space `X` for the Markov
kernel `x ↦ Measure.map (fun ω ↦ f ω x) π`, then `∫ x, ℒ g(x) dμ(x) = 0` for every continuous
observable `g ∈ C(X, ℝ)`. -/
theorem integral_stochasticMapLieDerivative_eq_zero {Ω X : Type*} [MeasurableSpace Ω]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {π : Measure Ω} [IsProbabilityMeasure π]
    {f : Ω → X → X} (hf : Measurable (Function.uncurry f))
    {μ : ProbabilityMeasure X}
    (hμ : Measure.bind (μ : Measure X) (fun x ↦ Measure.map (fun ω ↦ f ω x) π) =
      (μ : Measure X))
    (g : C(X, ℝ)) :
    ∫ x : X, stochasticMapLieDerivative π f g x ∂(μ : Measure X) = 0 := by
  let K : X → Measure X := fun x ↦ Measure.map (fun ω ↦ f ω x) π
  have hK : Measurable K := by
    refine Measure.measurable_of_measurable_coe K fun s hs ↦ ?_
    have hpre : MeasurableSet (Function.uncurry f ⁻¹' s) := hf hs
    have hmeas : Measurable fun x : X ↦
        ∫⁻ ω : Ω, (Function.uncurry f ⁻¹' s).indicator 1 (ω, x) ∂π :=
      Measurable.lintegral_prod_left' (measurable_one.indicator hpre)
    have heq : (fun x : X ↦ K x s) =
        fun x : X ↦ ∫⁻ ω : Ω, (Function.uncurry f ⁻¹' s).indicator 1 (ω, x) ∂π := by
      ext x
      have hfx : Measurable (fun ω : Ω ↦ f ω x) :=
        hf.comp (measurable_id.prodMk measurable_const)
      rw [Measure.map_apply hfx hs, ← lintegral_indicator_one (hfx hs)]
      refine lintegral_congr fun ω ↦ ?_
      by_cases hmem : f ω x ∈ s
      · simp [Set.indicator_of_mem, hmem]
      · simp [Set.indicator_of_notMem, hmem]
    rw [heq]
    exact hmeas
  have hg_μ : Integrable g (μ : Measure X) :=
    integrable_continuousMap_of_compact (μ : Measure X) g
  have hg_bind : Integrable g ((μ : Measure X).bind K) := by
    rw [hμ]
    exact hg_μ
  have hK_eq : (fun x : X ↦ ∫ y : X, g y ∂K x) = fun x : X ↦ ∫ ω : Ω, g (f ω x) ∂π := by
    ext x
    have hfx : Measurable (fun ω : Ω ↦ f ω x) :=
      hf.comp (measurable_id.prodMk measurable_const)
    exact MeasureTheory.integral_map hfx.aemeasurable g.continuous.aestronglyMeasurable
  have hint_exp : Integrable (fun x : X ↦ ∫ ω : Ω, g (f ω x) ∂π) (μ : Measure X) := by
    rw [← hK_eq]
    exact Measure.integrable_integral_bind hK hg_bind
  have hbind_eq : ∫ x : X, (∫ ω : Ω, g (f ω x) ∂π) ∂(μ : Measure X) =
      ∫ y : X, g y ∂(μ : Measure X) := by
    rw [← hK_eq, ← Measure.integral_bind hK.aemeasurable hg_bind, hμ]
  simp only [stochasticMapLieDerivative_def]
  rw [integral_sub hint_exp hg_μ, hbind_eq, sub_self]

/-- The Lie derivative `ℒ g = a · ∇g + (1/2) ⟨b bᵀ, ∇²g⟩` of a twice-differentiable observable
`g : (Fin n → ℝ) → ℝ` for an Itô stochastic differential equation `dX_t = a(X_t) dt + b(X_t) dW_t`
with drift `a : ℝⁿ → ℝⁿ` and diffusion matrix `b : ℝⁿ → ℝ^{n × k}`. -/
@[nolint defsWithUnderscore]
noncomputable def sdeLieDerivative {n k : ℕ} (a : (Fin n → ℝ) → (Fin n → ℝ))
    (b : (Fin n → ℝ) → Matrix (Fin n) (Fin k) ℝ) (g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, a x i * fderiv ℝ g x (Pi.single i 1) +
    (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
      (b x * (b x)ᵀ) i j * fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single i 1)

theorem sdeLieDerivative_def {n k : ℕ} (a : (Fin n → ℝ) → (Fin n → ℝ))
    (b : (Fin n → ℝ) → Matrix (Fin n) (Fin k) ℝ) (g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    sdeLieDerivative a b g x =
      ∑ i : Fin n, a x i * fderiv ℝ g x (Pi.single i 1) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (b x * (b x)ᵀ) i j *
            fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single i 1) := by
  unfold sdeLieDerivative
  rfl

@[simp]
theorem sdeLieDerivative_apply {n k : ℕ} (a : (Fin n → ℝ) → (Fin n → ℝ))
    (b : (Fin n → ℝ) → Matrix (Fin n) (Fin k) ℝ) (g : (Fin n → ℝ) → ℝ)
    (x : Fin n → ℝ) :
    sdeLieDerivative a b g x =
      ∑ i : Fin n, a x i * fderiv ℝ g x (Pi.single i 1) +
        (1 / 2 : ℝ) * ∑ i : Fin n, ∑ j : Fin n,
          (b x * (b x)ᵀ) i j *
            fderiv ℝ (fun y ↦ fderiv ℝ g y (Pi.single j 1)) x (Pi.single i 1) := by
  unfold sdeLieDerivative
  rfl

/-- When the diffusion coefficient vanishes (`b = 0`), the SDE Lie derivative reduces to the
autonomous ODE Lie derivative `odeLieDerivative a g x`. -/
theorem sdeLieDerivative_zero_diffusion {n k : ℕ} (a : (Fin n → ℝ) → (Fin n → ℝ))
    (g : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    sdeLieDerivative a (0 : (Fin n → ℝ) → Matrix (Fin n) (Fin k) ℝ) g x =
      odeLieDerivative a g x := by
  simp

/-- The finite-timestep approximate Lie derivative matrix `L_{k,ℓ} = τ⁻¹ (K_{k,ℓ} - Θ_{k,ℓ})`
built from the EDMD Koopman approximation `K_{k,ℓ}` at sampling step `τ > 0` and the
polynomial basis projection matrix `Θ_{k,ℓ}`. -/
@[nolint defsWithUnderscore]
noncomputable def finiteStepApproxLieMatrix {k_x l_x : ℕ} (τ : ℝ)
    (K Theta : Matrix (Fin k_x) (Fin l_x) ℝ) : Matrix (Fin k_x) (Fin l_x) ℝ :=
  τ⁻¹ • (K - Theta)

theorem finiteStepApproxLieMatrix_def {k_x l_x : ℕ} (τ : ℝ)
    (K Theta : Matrix (Fin k_x) (Fin l_x) ℝ) :
    finiteStepApproxLieMatrix τ K Theta = τ⁻¹ • (K - Theta) := by
  unfold finiteStepApproxLieMatrix
  rfl

@[simp]
theorem finiteStepApproxLieMatrix_apply {k_x l_x : ℕ} (τ : ℝ)
    (K Theta : Matrix (Fin k_x) (Fin l_x) ℝ) (i : Fin k_x) (j : Fin l_x) :
    finiteStepApproxLieMatrix τ K Theta i j = τ⁻¹ * (K i j - Theta i j) := by
  unfold finiteStepApproxLieMatrix
  rfl

/-- In the discrete-time stochastic setting (`τ = 1`), the approximate Lie derivative matrix
reduces to `K - Θ`. -/
@[simp]
theorem finiteStepApproxLieMatrix_one {k_x l_x : ℕ}
    (K Theta : Matrix (Fin k_x) (Fin l_x) ℝ) :
    finiteStepApproxLieMatrix 1 K Theta = K - Theta := by
  simp [finiteStepApproxLieMatrix_def]

end Papers.arxiv_2308_15318
