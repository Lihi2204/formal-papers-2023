module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ashwin K Seshadri, "Convergent estimators
   of variance of a spatial mean in the presence of missing observations", arXiv:2304.04249 (v1),
   https://arxiv.org/abs/2304.04249v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Percolation.BernoulliProduct
public import Mathlib.Data.Finset.Max
public import Mathlib.Probability.Moments.Variance

/-!
# Convergent Estimators of Variance of a Spatial Mean: Foundational Definitions

This module defines the foundational measure-theoretic carriers, reporting indicators, bivariate
Taylor series terms, and moment/variance functionals for the formalization of
Ashwin K Seshadri, *"Convergent estimators of variance of a spatial mean in the presence of
missing observations"* (`arXiv:2304.04249v1`).

## Main declarations

- **Spatial average and reporting random variables**:
  `weightedNumerator` ($R$), `weightedDenominator` ($S$), `spatialMean` ($r = R / S$),
  `ratioMap` ($f(R, S) = R / S$), and `uniformWeight` ($\beta_i = 1 / |\iota|$).
- **Boolean reporting indicators and concrete product model**:
  `IsBernoulliIndicator`, its $L^p$, moment, and variance API, expectation and support bounds
  for `weightedDenominator`, zero-denominator cancellation lemmas, and the canonical Boolean
  product space realization `boolIndicator` on `ι → Bool` under `bernoulliHomMeasure`.
- **Taylor series terms and variance functionals**:
  `taylorTermA` ($a_n$), `taylorTermB` ($b_n$), `taylorTermC` ($c_n = a_n + b_n$),
  `secondOrderTaylor`, `secondOrderVarMomentFormula`, `paperEq15Formula`, and single-epoch
  `spatialVariance` ($\sigma_s^2$).

## Source correspondence

- `manuscript_arXiv.tex` (`arXiv:2304.04249v1`):
  - Section 1, Eq. (1) (lines 74–92): `weightedNumerator`, `weightedDenominator`,
    `spatialMean`, `ratioMap`.
  - Section 2.1, Eqs. (3)–(4) (lines 160–188): `IsBernoulliIndicator`,
    `taylorTermA`, `taylorTermB`, `taylorTermC`, `taylorTermC_eq`.
  - Section 2.2, Eqs. (14)–(15) (lines 298–316): `secondOrderTaylor`,
    `secondOrderVarMomentFormula`, `paperEq15Formula`.
  - Section 3 (lines 398–405) and Simplifications, Eq. (49) (lines 1058–1065):
    `uniformWeight`, `spatialVariance`.

## Formalization Notes

- Equation (15) in `manuscript_arXiv.tex` (Section 2.2,
  lines 307–311) omits the term $-2 \frac{\mathbf{E}R}{(\mathbf{E}S)^5}
  \mathbf{E}[(R - \mathbf{E}R)(S - \mathbf{E}S)^3]$ from the variance of the second-order Taylor
  approximation. Both the exact expression `secondOrderVarMomentFormula` and the literal
  manuscript expression `paperEq15Formula` are defined here; the discrepancy identity is proved in
  `Papers.arxiv_2304_04249.Moments` and the explicit counterexample in
  `Papers.arxiv_2304_04249.MomentsErrata`.
-/

public section

namespace Papers.arxiv_2304_04249

open MeasureTheory ProbabilityTheory
open scoped ENNReal Finset unitInterval

/-! ### Spatial average and reporting random variables -/

section SpatialMean

variable {ι Ω : Type*} [Fintype ι]

/-- Weighted sum of reported observations $R(\omega) = \sum_{i \in \iota} \beta_i s_i(\omega)
r_i(\omega)$. -/
def weightedNumerator (β : ι → ℝ) (s r : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, β i * s i ω * r i ω

/-- Definitional equation for `weightedNumerator`. -/
theorem weightedNumerator_def (β : ι → ℝ) (s r : ι → Ω → ℝ) :
    weightedNumerator β s r = fun ω ↦ ∑ i, β i * s i ω * r i ω := by rfl

/-- Evaluation of `weightedNumerator` at a sample point $\omega$. -/
@[simp, grind =]
theorem weightedNumerator_apply (β : ι → ℝ) (s r : ι → Ω → ℝ) (ω : Ω) :
    weightedNumerator β s r ω = ∑ i, β i * s i ω * r i ω := by rfl

/-- Weighted sum of reporting indicators $S(\omega) = \sum_{i \in \iota} \beta_i s_i(\omega)$. -/
def weightedDenominator (β : ι → ℝ) (s : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  ∑ i, β i * s i ω

/-- Definitional equation for `weightedDenominator`. -/
theorem weightedDenominator_def (β : ι → ℝ) (s : ι → Ω → ℝ) :
    weightedDenominator β s = fun ω ↦ ∑ i, β i * s i ω := by rfl

/-- Evaluation of `weightedDenominator` at a sample point $\omega$. -/
@[simp, grind =]
theorem weightedDenominator_apply (β : ι → ℝ) (s : ι → Ω → ℝ) (ω : Ω) :
    weightedDenominator β s ω = ∑ i, β i * s i ω := by rfl

/-- Evaluating `weightedNumerator` on the zero observation field yields $0$. -/
theorem weightedNumerator_zero_right (β : ι → ℝ) (s : ι → Ω → ℝ) (ω : Ω) :
    weightedNumerator β s (fun _ _ ↦ 0) ω = 0 := by
  simp

/-- Evaluating `weightedNumerator` with zero reporting indicators yields $0$. -/
theorem weightedNumerator_zero_left (β : ι → ℝ) (r : ι → Ω → ℝ) (ω : Ω) :
    weightedNumerator β (fun _ _ ↦ 0) r ω = 0 := by
  simp

/-- Additivity of `weightedNumerator` in the observation field $r$. -/
theorem weightedNumerator_add_right (β : ι → ℝ) (s r₁ r₂ : ι → Ω → ℝ) (ω : Ω) :
    weightedNumerator β s (fun i ω' ↦ r₁ i ω' + r₂ i ω') ω =
      weightedNumerator β s r₁ ω + weightedNumerator β s r₂ ω := by
  simp only [weightedNumerator_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `weightedNumerator` in the observation field $r$. -/
theorem weightedNumerator_const_mul_right (β : ι → ℝ) (s r : ι → Ω → ℝ) (c : ℝ) (ω : Ω) :
    weightedNumerator β s (fun i ω' ↦ c * r i ω') ω = c * weightedNumerator β s r ω := by
  simp only [weightedNumerator_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Evaluating `weightedNumerator` on a spatially constant field $r_i \equiv c$ factors as
$c \cdot S(\omega)$. -/
theorem weightedNumerator_const (β : ι → ℝ) (s : ι → Ω → ℝ) (c : ℝ) (ω : Ω) :
    weightedNumerator β s (fun _ _ ↦ c) ω = c * weightedDenominator β s ω := by
  simp only [weightedNumerator_apply, weightedDenominator_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- When all indicators equal $1$, `weightedDenominator` equals the total weight
$\sum_{i \in \iota} \beta_i$. -/
theorem weightedDenominator_const_one (β : ι → ℝ) (ω : Ω) :
    weightedDenominator β (fun _ _ ↦ 1) ω = ∑ i, β i := by
  simp

/-- Spatial average over reported observations $r(\omega) = R(\omega) / S(\omega)$ (returning $0$
when $S(\omega) = 0$ by Lean's division convention). -/
noncomputable def spatialMean (β : ι → ℝ) (s r : ι → Ω → ℝ) (ω : Ω) : ℝ :=
  weightedNumerator β s r ω / weightedDenominator β s ω

/-- Definitional equation for `spatialMean`. -/
theorem spatialMean_def (β : ι → ℝ) (s r : ι → Ω → ℝ) :
    spatialMean β s r = fun ω ↦ weightedNumerator β s r ω / weightedDenominator β s ω := by rfl

/-- Evaluation of `spatialMean` at a sample point $\omega$. -/
@[simp, grind =]
theorem spatialMean_apply (β : ι → ℝ) (s r : ι → Ω → ℝ) (ω : Ω) :
    spatialMean β s r ω = weightedNumerator β s r ω / weightedDenominator β s ω := by rfl

/-- If the denominator $S(\omega)$ vanishes, then `spatialMean` evaluates to $0$. -/
theorem spatialMean_eq_zero_of_denominator_eq_zero {β : ι → ℝ} {s r : ι → Ω → ℝ} {ω : Ω}
    (hS : weightedDenominator β s ω = 0) :
    spatialMean β s r ω = 0 := by
  rw [spatialMean_apply, hS, div_zero]

/-- On a spatially constant field $r_i \equiv c$, `spatialMean` equals $c$ whenever
$S(\omega) \neq 0$. -/
theorem spatialMean_const {β : ι → ℝ} {s : ι → Ω → ℝ} {c : ℝ} {ω : Ω}
    (hS : weightedDenominator β s ω ≠ 0) :
    spatialMean β s (fun _ _ ↦ c) ω = c := by
  rw [spatialMean_apply, weightedNumerator_const, mul_div_cancel_right₀ c hS]

/-- Ratio map $f(R, S) = R / S$ on $\mathbb{R} \times \mathbb{R}$. -/
noncomputable def ratioMap (p : ℝ × ℝ) : ℝ := p.1 / p.2

/-- Definitional equation for `ratioMap`. -/
theorem ratioMap_def : ratioMap = fun p : ℝ × ℝ ↦ p.1 / p.2 := by rfl

/-- Evaluation of `ratioMap` at a pair $(R, S)$. -/
@[simp, grind =]
theorem ratioMap_apply (p : ℝ × ℝ) : ratioMap p = p.1 / p.2 := by rfl

/-- Factorization of `spatialMean` through `ratioMap`. -/
theorem spatialMean_eq_ratioMap (β : ι → ℝ) (s r : ι → Ω → ℝ) (ω : Ω) :
    spatialMean β s r ω = ratioMap (weightedNumerator β s r ω, weightedDenominator β s ω) := by rfl

end SpatialMean

section UniformWeights

/-- Uniform weights $\beta_i = |\iota|^{-1}$ on a finite index set $\iota$. -/
noncomputable def uniformWeight (ι : Type*) [Fintype ι] (_ : ι) : ℝ := (Fintype.card ι : ℝ)⁻¹

/-- Definitional equation for `uniformWeight`. -/
theorem uniformWeight_def (ι : Type*) [Fintype ι] :
    uniformWeight ι = fun _ ↦ (Fintype.card ι : ℝ)⁻¹ := by rfl

/-- Evaluation of `uniformWeight` at an index $i \in \iota$. -/
@[simp, grind =]
theorem uniformWeight_apply (ι : Type*) [Fintype ι] (i : ι) :
    uniformWeight ι i = (Fintype.card ι : ℝ)⁻¹ := by rfl

/-- Specialization of `uniformWeight` to `Fin N`. -/
theorem uniformWeight_fin (N : ℕ) (i : Fin N) :
    uniformWeight (Fin N) i = (N : ℝ)⁻¹ := by
  simp [uniformWeight_apply]

/-- Uniform weights are non-negative. -/
theorem uniformWeight_nonneg (ι : Type*) [Fintype ι] (i : ι) : 0 ≤ uniformWeight ι i := by
  simp

/-- Uniform weights are strictly positive on any nonempty finite index set. -/
theorem uniformWeight_pos (ι : Type*) [Fintype ι] [Nonempty ι] (i : ι) :
    0 < uniformWeight ι i := by
  simp [Fintype.card_pos]

/-- Uniform weights on any nonempty finite index set sum to $1$. -/
theorem sum_uniformWeight (ι : Type*) [Fintype ι] [Nonempty ι] :
    ∑ i : ι, uniformWeight ι i = 1 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [uniformWeight_apply, hcard]

/-- Sum of squared uniform weights equals $|\iota|^{-1}$. -/
theorem sum_sq_uniformWeight (ι : Type*) [Fintype ι] :
    ∑ i : ι, uniformWeight ι i ^ 2 = (Fintype.card ι : ℝ)⁻¹ := by
  simp only [uniformWeight_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  by_cases hcard : (Fintype.card ι : ℝ) = 0
  · simp [hcard]
  · field_simp [hcard]

end UniformWeights

/-! ### Boolean reporting indicators and concrete Bernoulli product realization -/

section BernoulliIndicators

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Predicate asserting that $X : \Omega \to \mathbb{R}$ is an a.e. $\{0, 1\}$-valued
a.e.-measurable indicator random variable under $\mu$ with expectation $\alpha$. -/
def IsBernoulliIndicator (μ : Measure Ω) (α : ℝ) (X : Ω → ℝ) : Prop :=
  AEMeasurable X μ ∧ (∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) ∧ ∫ ω, X ω ∂μ = α

/-- Definitional characterization of `IsBernoulliIndicator`. -/
@[grind =]
theorem isBernoulliIndicator_iff (μ : Measure Ω) (α : ℝ) (X : Ω → ℝ) :
    IsBernoulliIndicator μ α X ↔
      AEMeasurable X μ ∧ (∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1) ∧ ∫ ω, X ω ∂μ = α :=
  Iff.rfl

namespace IsBernoulliIndicator

variable {μ : Measure Ω} {α : ℝ} {X : Ω → ℝ}

/-- An `IsBernoulliIndicator` random variable is a.e.-measurable. -/
theorem aemeasurable (hX : IsBernoulliIndicator μ α X) : AEMeasurable X μ := hX.1

/-- An `IsBernoulliIndicator` random variable takes values in $\{0, 1\}$ almost everywhere. -/
theorem ae_eq_zero_or_one (hX : IsBernoulliIndicator μ α X) :
    ∀ᵐ ω ∂μ, X ω = 0 ∨ X ω = 1 := hX.2.1

/-- An `IsBernoulliIndicator` random variable has expectation $\alpha$. -/
theorem integral_eq (hX : IsBernoulliIndicator μ α X) : ∫ ω, X ω ∂μ = α := hX.2.2

/-- An `IsBernoulliIndicator` takes values in $[0, 1]$ almost everywhere. -/
theorem mem_Icc_ae (hX : IsBernoulliIndicator μ α X) :
    ∀ᵐ ω ∂μ, X ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [hX.ae_eq_zero_or_one] with ω hω
  rcases hω with h0 | h1
  · simp [h0]
  · simp [h1]

/-- An `IsBernoulliIndicator` is non-negative almost everywhere. -/
theorem nonneg_ae (hX : IsBernoulliIndicator μ α X) : ∀ᵐ ω ∂μ, 0 ≤ X ω := by
  filter_upwards [hX.mem_Icc_ae] with ω hω
  exact hω.1

/-- An `IsBernoulliIndicator` is bounded above by $1$ almost everywhere. -/
theorem le_one_ae (hX : IsBernoulliIndicator μ α X) : ∀ᵐ ω ∂μ, X ω ≤ 1 := by
  filter_upwards [hX.mem_Icc_ae] with ω hω
  exact hω.2

/-- An `IsBernoulliIndicator` has absolute value at most $1$ almost everywhere. -/
theorem abs_le_one_ae (hX : IsBernoulliIndicator μ α X) : ∀ᵐ ω ∂μ, |X ω| ≤ 1 := by
  filter_upwards [hX.mem_Icc_ae] with ω hω
  exact abs_le.mpr ⟨by linarith [hω.1], hω.2⟩

/-- On any finite measure space, an `IsBernoulliIndicator` belongs to $L^p(\mu)$ for every
$p \in [0, \infty]$. -/
theorem memLp [IsFiniteMeasure μ] (hX : IsBernoulliIndicator μ α X) (p : ℝ≥0∞) :
    MemLp X p μ := by
  refine MemLp.of_bound hX.aemeasurable.aestronglyMeasurable 1 ?_
  filter_upwards [hX.abs_le_one_ae] with ω hω
  simpa [Real.norm_eq_abs] using hω

/-- On any finite measure space, an `IsBernoulliIndicator` is Bochner integrable. -/
theorem integrable [IsFiniteMeasure μ] (hX : IsBernoulliIndicator μ α X) :
    Integrable X μ :=
  (hX.memLp 1).integrable le_rfl

/-- Under a probability measure, the reporting probability $\alpha$ satisfies $0 \le \alpha$. -/
theorem alpha_nonneg (hX : IsBernoulliIndicator μ α X) : 0 ≤ α := by
  rw [← hX.integral_eq]
  exact integral_nonneg_of_ae hX.nonneg_ae

/-- Under a probability measure, the reporting probability $\alpha$ satisfies $\alpha \le 1$. -/
theorem alpha_le_one [IsProbabilityMeasure μ] (hX : IsBernoulliIndicator μ α X) : α ≤ 1 := by
  rw [← hX.integral_eq]
  calc
    ∫ ω, X ω ∂μ ≤ ∫ _ : Ω, (1 : ℝ) ∂μ :=
      integral_mono_ae hX.integrable (integrable_const (1 : ℝ)) hX.le_one_ae
    _ = 1 := by simp

/-- Every nonzero natural power of an `IsBernoulliIndicator` agrees with $X$ almost
everywhere. -/
theorem pow_ae_eq (hX : IsBernoulliIndicator μ α X) :
    ∀ᵐ ω ∂μ, ∀ l : ℕ, l ≠ 0 → X ω ^ l = X ω := by
  filter_upwards [hX.ae_eq_zero_or_one] with ω hω l hl
  rcases hω with h0 | h1
  · simp [h0, zero_pow hl]
  · simp [h1]

/-- For every natural number $l$, $\int X^l \, d\mu = 1$ if $l = 0$ and $\alpha$ if $l \ne 0$. -/
theorem integral_pow [IsProbabilityMeasure μ] (hX : IsBernoulliIndicator μ α X) (l : ℕ) :
    ∫ ω, X ω ^ l ∂μ = if l = 0 then 1 else α := by
  split_ifs with hl
  · subst hl; simp
  · have hcongr : (fun ω ↦ X ω ^ l) =ᵐ[μ] X := by
      filter_upwards [hX.pow_ae_eq] with ω hω
      exact hω l hl
    rw [integral_congr_ae hcongr, hX.integral_eq]

/-- The square of an `IsBernoulliIndicator` equals $X$ almost everywhere. -/
theorem sq_ae_eq (hX : IsBernoulliIndicator μ α X) : (fun ω ↦ X ω ^ 2) =ᵐ[μ] X := by
  filter_upwards [hX.pow_ae_eq] with ω hω
  exact hω 2 (by norm_num)

/-- Under a probability measure, $\int X^2 \, d\mu = \alpha$. -/
theorem integral_sq [IsProbabilityMeasure μ] (hX : IsBernoulliIndicator μ α X) :
    ∫ ω, X ω ^ 2 ∂μ = α := by
  simpa using hX.integral_pow 2

/-- Under a probability measure, the variance of an `IsBernoulliIndicator` with mean $\alpha$ is
$\alpha (1 - \alpha)$. -/
theorem variance_eq [IsProbabilityMeasure μ] (hX : IsBernoulliIndicator μ α X) :
    variance X μ = α * (1 - α) := by
  rw [variance_eq_sub (hX.memLp 2)]
  change (∫ ω, X ω ^ 2 ∂μ) - (∫ ω, X ω ∂μ) ^ 2 = α * (1 - α)
  rw [hX.integral_sq, hX.integral_eq]
  ring

end IsBernoulliIndicator

end BernoulliIndicators

section WeightedDenominatorProperties

variable {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] {μ : Measure Ω}

/-- If every $s_i$ and $r_i$ is a.e.-measurable, then `weightedNumerator β s r` is
a.e.-measurable. -/
theorem aemeasurable_weightedNumerator {β : ι → ℝ} {s r : ι → Ω → ℝ}
    (hs : ∀ i, AEMeasurable (s i) μ) (hr : ∀ i, AEMeasurable (r i) μ) :
    AEMeasurable (weightedNumerator β s r) μ := by
  simp_rw [weightedNumerator_def]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
    ((hs i).const_mul (β i)).mul (hr i)

/-- If every $s_i$ is a.e.-measurable, then `weightedDenominator β s` is a.e.-measurable. -/
theorem aemeasurable_weightedDenominator {β : ι → ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, AEMeasurable (s i) μ) :
    AEMeasurable (weightedDenominator β s) μ := by
  simp_rw [weightedDenominator_def]
  exact Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦ (hs i).const_mul (β i)

/-- If every $s_i$ and $r_i$ is a.e.-measurable, then `spatialMean β s r` is a.e.-measurable. -/
theorem aemeasurable_spatialMean {β : ι → ℝ} {s r : ι → Ω → ℝ}
    (hs : ∀ i, AEMeasurable (s i) μ) (hr : ∀ i, AEMeasurable (r i) μ) :
    AEMeasurable (spatialMean β s r) μ := by
  simp_rw [spatialMean_def]
  exact (aemeasurable_weightedNumerator hs hr).div (aemeasurable_weightedDenominator hs)

/-- On a finite measure space, if each $s_i$ is an `IsBernoulliIndicator`, then
`weightedDenominator β s` belongs to $L^p(\mu)$ for every $p$. -/
theorem memLp_weightedDenominator [IsFiniteMeasure μ] {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) (p : ℝ≥0∞) :
    MemLp (weightedDenominator β s) p μ := by
  simp_rw [weightedDenominator_def]
  exact memLp_finsetSum Finset.univ fun i _ ↦ ((hs i).memLp p).const_mul (β i)

/-- On a finite measure space, if each $s_i$ is an `IsBernoulliIndicator`, then
`weightedDenominator β s` is Bochner integrable. -/
theorem integrable_weightedDenominator [IsFiniteMeasure μ] {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    Integrable (weightedDenominator β s) μ :=
  (memLp_weightedDenominator hs 1).integrable le_rfl

/-- If each $s_i$ is an `IsBernoulliIndicator` with expectation $\alpha$, then
$\mathbf{E}[S] = \alpha \sum_i \beta_i$. -/
theorem integral_weightedDenominator [IsFiniteMeasure μ] {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator β s ω ∂μ = α * ∑ i, β i := by
  simp_rw [weightedDenominator_apply]
  rw [integral_finsetSum Finset.univ fun i _ ↦ ((hs i).integrable).const_mul (β i)]
  have hterm : ∀ i : ι, ∫ ω, β i * s i ω ∂μ = α * β i := fun i ↦ by
    rw [integral_const_mul, (hs i).integral_eq, mul_comm]
  simp_rw [hterm, ← Finset.mul_sum]

/-- When $\sum_i \beta_i = 1$ and each $s_i$ is an `IsBernoulliIndicator` with expectation
$\alpha$, $\mathbf{E}[S] = \alpha$. -/
theorem integral_weightedDenominator_eq_alpha [IsFiniteMeasure μ] {β : ι → ℝ} {α : ℝ}
    {s : ι → Ω → ℝ} (hβ : ∑ i, β i = 1) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∫ ω, weightedDenominator β s ω ∂μ = α := by
  rw [integral_weightedDenominator hs, hβ, mul_one]

/-- When weights are non-negative and each $s_i$ is an `IsBernoulliIndicator`,
$0 \le S(\omega)$ almost everywhere. -/
theorem weightedDenominator_nonneg_ae {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∀ᵐ ω ∂μ, 0 ≤ weightedDenominator β s ω := by
  have hall : ∀ᵐ ω ∂μ, ∀ i : ι, 0 ≤ s i ω :=
    ae_all_iff.mpr fun i ↦ (hs i).nonneg_ae
  filter_upwards [hall] with ω hω
  exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hβ i) (hω i)

/-- When weights are non-negative and each $s_i$ is an `IsBernoulliIndicator`,
$S(\omega) \le \sum_i \beta_i$ almost everywhere. -/
theorem weightedDenominator_le_sum_ae {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hβ : ∀ i, 0 ≤ β i) (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∀ᵐ ω ∂μ, weightedDenominator β s ω ≤ ∑ i, β i := by
  have hall : ∀ᵐ ω ∂μ, ∀ i : ι, s i ω ≤ 1 :=
    ae_all_iff.mpr fun i ↦ (hs i).le_one_ae
  filter_upwards [hall] with ω hω
  refine Finset.sum_le_sum fun i _ ↦ ?_
  calc
    β i * s i ω ≤ β i * 1 := mul_le_mul_of_nonneg_left (hω i) (hβ i)
    _ = β i := mul_one _

/-- When weights are non-negative, sum to $1$, and each $s_i$ is an `IsBernoulliIndicator`,
$S(\omega) \in [0, 1]$ almost everywhere. -/
theorem weightedDenominator_mem_Icc_ae {β : ι → ℝ} {α : ℝ} {s : ι → Ω → ℝ}
    (hβ_nonneg : ∀ i, 0 ≤ β i) (hβ_sum : ∑ i, β i = 1)
    (hs : ∀ i, IsBernoulliIndicator μ α (s i)) :
    ∀ᵐ ω ∂μ, weightedDenominator β s ω ∈ Set.Icc (0 : ℝ) 1 := by
  filter_upwards [weightedDenominator_nonneg_ae hβ_nonneg hs,
    weightedDenominator_le_sum_ae hβ_nonneg hs] with ω h0 h1
  exact ⟨h0, h1.trans_eq hβ_sum⟩

end WeightedDenominatorProperties

section WeightedDenominatorPointwise

variable {ι Ω : Type*} [Fintype ι]

/-- For strictly positive weights and $\{0, 1\}$-valued indicators at $\omega$, $S(\omega) = 0$
if and only if every $s_i(\omega) = 0$. -/
theorem weightedDenominator_eq_zero_iff {β : ι → ℝ} {s : ι → Ω → ℝ} {ω : Ω}
    (hβ : ∀ i, 0 < β i) (hs : ∀ i, s i ω = 0 ∨ s i ω = 1) :
    weightedDenominator β s ω = 0 ↔ ∀ i, s i ω = 0 := by
  constructor
  · intro hS i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ β j * s j ω := fun j _ ↦ by
      rcases hs j with hj | hj
      · simp [hj]
      · simp [hj, (hβ j).le]
    have hterm : β i * s i ω = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hS i (Finset.mem_univ i)
    exact (mul_eq_zero.mp hterm).resolve_left (hβ i).ne'
  · intro hall
    simp [weightedDenominator_apply, hall]

/-- For strictly positive weights and $\{0, 1\}$-valued indicators at $\omega$, if
$S(\omega) = 0$ then $R(\omega) = 0$ as well. -/
theorem weightedNumerator_eq_zero_of_weightedDenominator_eq_zero {β : ι → ℝ} {s r : ι → Ω → ℝ}
    {ω : Ω} (hβ : ∀ i, 0 < β i) (hs : ∀ i, s i ω = 0 ∨ s i ω = 1)
    (hS : weightedDenominator β s ω = 0) :
    weightedNumerator β s r ω = 0 := by
  have hall := (weightedDenominator_eq_zero_iff hβ hs).mp hS
  simp [weightedNumerator_apply, hall]

/-- On a nonempty finite index set with strictly positive weights and $\{0, 1\}$-valued
indicators at $\omega$, any nonzero denominator satisfies $\min_i \beta_i \le S(\omega)$. -/
theorem inf'_le_weightedDenominator_of_ne_zero [Nonempty ι] {β : ι → ℝ} {s : ι → Ω → ℝ} {ω : Ω}
    (hβ : ∀ i, 0 < β i) (hs : ∀ i, s i ω = 0 ∨ s i ω = 1)
    (hS : weightedDenominator β s ω ≠ 0) :
    Finset.inf' Finset.univ Finset.univ_nonempty β ≤ weightedDenominator β s ω := by
  have hnot : ¬ ∀ i, s i ω = 0 := mt (weightedDenominator_eq_zero_iff hβ hs).mpr hS
  obtain ⟨i₀, hi₀⟩ := not_forall.mp hnot
  have hi₀_one : s i₀ ω = 1 := (hs i₀).resolve_left hi₀
  have hinf : Finset.inf' Finset.univ Finset.univ_nonempty β ≤ β i₀ :=
    Finset.inf'_le β (Finset.mem_univ i₀)
  have hnonneg : ∀ j ∈ (Finset.univ : Finset ι), 0 ≤ β j * s j ω := fun j _ ↦ by
    rcases hs j with hj | hj
    · simp [hj]
    · simp [hj, (hβ j).le]
  have hsingle : β i₀ * s i₀ ω ≤ weightedDenominator β s ω :=
    Finset.single_le_sum hnonneg (Finset.mem_univ i₀)
  rw [hi₀_one, mul_one] at hsingle
  exact hinf.trans hsingle

end WeightedDenominatorPointwise

section CanonicalBernoulliModel

/-- Real-valued coordinate indicator $\mathbf{1}\{\omega_i = \mathrm{true}\}$ on
$\iota \to \mathrm{Bool}$. -/
def boolIndicator {ι : Type*} (i : ι) (ω : ι → Bool) : ℝ :=
  if ω i then 1 else 0

/-- Definitional equation for `boolIndicator`. -/
theorem boolIndicator_def {ι : Type*} (i : ι) :
    boolIndicator i = fun ω : ι → Bool ↦ if ω i then 1 else 0 := by rfl

/-- Evaluation of `boolIndicator` at a configuration $\omega$. -/
@[simp, grind =]
theorem boolIndicator_apply {ι : Type*} (i : ι) (ω : ι → Bool) :
    boolIndicator i ω = if ω i then 1 else 0 := by rfl

/-- Each `boolIndicator i` is measurable with respect to the product $\sigma$-algebra on
$\iota \to \mathrm{Bool}$. -/
theorem measurable_boolIndicator {ι : Type*} (i : ι) :
    Measurable (boolIndicator i) := by
  change Measurable (fun ω : ι → Bool ↦ if ω i then (1 : ℝ) else 0)
  exact (measurable_of_countable fun b : Bool ↦ if b then (1 : ℝ) else 0).comp
    (measurable_pi_apply i)

/-- Every `boolIndicator i` takes values in $\{0, 1\}$. -/
theorem boolIndicator_eq_zero_or_one {ι : Type*} (i : ι) (ω : ι → Bool) :
    boolIndicator i ω = 0 ∨ boolIndicator i ω = 1 := by
  cases h : ω i <;> simp [boolIndicator_apply, h]

/-- Under `bernoulliHomMeasure ι p`, each `boolIndicator i` is an `IsBernoulliIndicator` with
mean $(p : \mathbb{R})$. -/
theorem isBernoulliIndicator_boolIndicator (ι : Type*) (p : unitInterval) (i : ι) :
    IsBernoulliIndicator (bernoulliHomMeasure ι p) (p : ℝ) (boolIndicator i) := by
  refine ⟨(measurable_boolIndicator i).aemeasurable,
    ae_of_all _ (boolIndicator_eq_zero_or_one i), ?_⟩
  have hpre : {ω : ι → Bool | ω i = true} = (fun ω ↦ ω i) ⁻¹' ({true} : Set Bool) := rfl
  have hmeas : MeasurableSet {ω : ι → Bool | ω i = true} :=
    hpre ▸ (measurable_pi_apply i) (measurableSet_singleton true)
  have heq : (fun ω : ι → Bool ↦ boolIndicator i ω) =
      {ω : ι → Bool | ω i = true}.indicator (1 : (ι → Bool) → ℝ) := by
    ext ω
    by_cases hω : ω i = true <;> simp [boolIndicator_apply, hω]
  rw [heq, integral_indicator_one hmeas, bernoulliHomMeasure_def,
    bernoulliProdMeasure_real_eval_true]

/-- Under `bernoulliHomMeasure ι p`, the family `(boolIndicator i)` is mutually independent. -/
theorem iIndepFun_boolIndicator (ι : Type*) (p : unitInterval) :
    iIndepFun (fun i ↦ boolIndicator i) (bernoulliHomMeasure ι p) := by
  rw [bernoulliHomMeasure_def]
  have hf : ∀ i : ι, boolIndicator i =
      (fun b : Bool ↦ if b then (1 : ℝ) else 0) ∘ (fun ω : ι → Bool ↦ ω i) := fun _ ↦ rfl
  simp_rw [hf]
  exact (iIndepFun_eval_bernoulliProdMeasure (fun _ ↦ p)).comp _
    (fun _ ↦ measurable_of_countable _)

end CanonicalBernoulliModel

/-! ### Bivariate Taylor series terms, variance functional, and spatial variance -/

section TaylorAndVariance

/-- First component $a_n = (-1)^n (1 / m_S)^{n+1} (R - m_R) (S - m_S)^n$ of the bivariate
Taylor expansion of $R / S$ around $(m_R, m_S)$. -/
noncomputable def taylorTermA (mR mS R S : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (1 / mS) ^ (n + 1) * (R - mR) * (S - mS) ^ n

/-- Definitional equation for `taylorTermA`. -/
theorem taylorTermA_def (mR mS R S : ℝ) (n : ℕ) :
    taylorTermA mR mS R S n =
      (-1 : ℝ) ^ n * (1 / mS) ^ (n + 1) * (R - mR) * (S - mS) ^ n := by rfl

/-- Evaluation of `taylorTermA`. -/
@[simp, grind =]
theorem taylorTermA_apply (mR mS R S : ℝ) (n : ℕ) :
    taylorTermA mR mS R S n =
      (-1 : ℝ) ^ n * (1 / mS) ^ (n + 1) * (R - mR) * (S - mS) ^ n := by rfl

/-- Degree-$0$ evaluation of `taylorTermA`. -/
theorem taylorTermA_zero (mR mS R S : ℝ) :
    taylorTermA mR mS R S 0 = (R - mR) / mS := by
  simp [taylorTermA_apply]; ring

/-- Second component $b_n = (-1)^n (m_R / m_S^{n+1}) (S - m_S)^n$ of the bivariate Taylor
expansion of $R / S$ around $(m_R, m_S)$. -/
noncomputable def taylorTermB (mR mS S : ℝ) (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ n * (mR / mS ^ (n + 1)) * (S - mS) ^ n

/-- Definitional equation for `taylorTermB`. -/
theorem taylorTermB_def (mR mS S : ℝ) (n : ℕ) :
    taylorTermB mR mS S n = (-1 : ℝ) ^ n * (mR / mS ^ (n + 1)) * (S - mS) ^ n := by rfl

/-- Evaluation of `taylorTermB`. -/
@[simp, grind =]
theorem taylorTermB_apply (mR mS S : ℝ) (n : ℕ) :
    taylorTermB mR mS S n = (-1 : ℝ) ^ n * (mR / mS ^ (n + 1)) * (S - mS) ^ n := by rfl

/-- Degree-$0$ evaluation of `taylorTermB`. -/
theorem taylorTermB_zero (mR mS S : ℝ) :
    taylorTermB mR mS S 0 = mR / mS := by
  simp [taylorTermB_apply]

/-- Combined Taylor series term $c_n = a_n + b_n$. -/
noncomputable def taylorTermC (mR mS R S : ℝ) (n : ℕ) : ℝ :=
  taylorTermA mR mS R S n + taylorTermB mR mS S n

/-- Definitional equation for `taylorTermC`. -/
theorem taylorTermC_def (mR mS R S : ℝ) (n : ℕ) :
    taylorTermC mR mS R S n = taylorTermA mR mS R S n + taylorTermB mR mS S n := by rfl

/-- Evaluation of `taylorTermC`. -/
@[simp, grind =]
theorem taylorTermC_apply (mR mS R S : ℝ) (n : ℕ) :
    taylorTermC mR mS R S n = taylorTermA mR mS R S n + taylorTermB mR mS S n := by rfl

/-- Simplified closed form $c_n = (-1)^n (R / m_S^{n+1}) (S - m_S)^n$ (independent of $m_R$). -/
theorem taylorTermC_eq (mR mS R S : ℝ) (n : ℕ) :
    taylorTermC mR mS R S n = (-1 : ℝ) ^ n * (R / mS ^ (n + 1)) * (S - mS) ^ n := by
  rw [taylorTermC_apply, taylorTermA_apply, taylorTermB_apply, one_div, inv_pow]
  ring

/-- When $R = 0$, the combined Taylor term $c_n$ vanishes identically. -/
theorem taylorTermC_zero_left (mR mS S : ℝ) (n : ℕ) :
    taylorTermC mR mS 0 S n = 0 := by
  rw [taylorTermC_eq]
  simp

/-- Second-order Taylor approximation of $R / S$ around $(m_R, m_S)$. -/
noncomputable def secondOrderTaylor (mR mS R S : ℝ) : ℝ :=
  mR / mS + (R - mR) / mS - (mR / mS ^ 2) * (S - mS) +
    (mR / mS ^ 3) * (S - mS) ^ 2 - (1 / mS ^ 2) * (R - mR) * (S - mS)

/-- Definitional equation for `secondOrderTaylor`. -/
theorem secondOrderTaylor_def (mR mS R S : ℝ) :
    secondOrderTaylor mR mS R S =
      mR / mS + (R - mR) / mS - (mR / mS ^ 2) * (S - mS) +
        (mR / mS ^ 3) * (S - mS) ^ 2 - (1 / mS ^ 2) * (R - mR) * (S - mS) := by rfl

/-- Evaluation of `secondOrderTaylor`. -/
@[simp, grind =]
theorem secondOrderTaylor_apply (mR mS R S : ℝ) :
    secondOrderTaylor mR mS R S =
      mR / mS + (R - mR) / mS - (mR / mS ^ 2) * (S - mS) +
        (mR / mS ^ 3) * (S - mS) ^ 2 - (1 / mS ^ 2) * (R - mR) * (S - mS) := by rfl

/-- Decomposition of `secondOrderTaylor` as $b_0 + a_0 + b_1 + a_1 + b_2$. -/
theorem secondOrderTaylor_eq_taylorTerms (mR mS R S : ℝ) :
    secondOrderTaylor mR mS R S =
      taylorTermB mR mS S 0 + taylorTermA mR mS R S 0 +
        taylorTermB mR mS S 1 + taylorTermA mR mS R S 1 + taylorTermB mR mS S 2 := by
  simp only [secondOrderTaylor_apply, taylorTermA_apply, taylorTermB_apply]
  ring

/-- When $R = c \cdot S$ and $m_R = c \cdot m_S$ with $m_S \neq 0$, `secondOrderTaylor` is
identically equal to $c$. -/
theorem secondOrderTaylor_const_ratio {mR mS R S c : ℝ} (hmS : mS ≠ 0)
    (hcR : R = c * S) (hcmR : mR = c * mS) :
    secondOrderTaylor mR mS R S = c := by
  rw [secondOrderTaylor_apply, hcR, hcmR]
  field_simp [hmS]
  ring

/-- When $R = S$ and $m_R = m_S \neq 0$, `secondOrderTaylor` equals $1$. -/
theorem secondOrderTaylor_self_eq_one {mS S : ℝ} (hmS : mS ≠ 0) :
    secondOrderTaylor mS mS S S = 1 :=
  secondOrderTaylor_const_ratio hmS (one_mul S).symm (one_mul mS).symm

/-- Exact joint-moment formula for the variance of `secondOrderTaylor (E R) (E S) R S`, expressed
in terms of raw moments `mR`, `mS`, `mR2`, `mS2`, `mRS`, `mR2S`, `mRS2`, `mS3`, `mR2S2`, `mRS3`,
and `mS4`. -/
noncomputable def secondOrderVarMomentFormula
    (mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mRS3 mS4 : ℝ) : ℝ :=
  (1 / mS ^ 4) * mR2S2 - (1 / mS ^ 4) * mRS ^ 2 - (4 / mS ^ 3) * mR2S + (4 / mS ^ 2) * mR2
    - 2 * (mR / mS ^ 5) * mRS3 + 2 * (mR / mS ^ 5) * mS2 * mRS + 8 * (mR / mS ^ 4) * mRS2
    - 8 * (mR / mS ^ 3) * mRS + (mR ^ 2 / mS ^ 6) * mS4 - (mR ^ 2 / mS ^ 6) * mS2 ^ 2
    - 4 * (mR ^ 2 / mS ^ 5) * mS3 + 4 * (mR ^ 2 / mS ^ 4) * mS2

/-- Definitional equation for `secondOrderVarMomentFormula`. -/
theorem secondOrderVarMomentFormula_def
    (mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mRS3 mS4 : ℝ) :
    secondOrderVarMomentFormula mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mRS3 mS4 =
      (1 / mS ^ 4) * mR2S2 - (1 / mS ^ 4) * mRS ^ 2 - (4 / mS ^ 3) * mR2S + (4 / mS ^ 2) * mR2
        - 2 * (mR / mS ^ 5) * mRS3 + 2 * (mR / mS ^ 5) * mS2 * mRS + 8 * (mR / mS ^ 4) * mRS2
        - 8 * (mR / mS ^ 3) * mRS + (mR ^ 2 / mS ^ 6) * mS4 - (mR ^ 2 / mS ^ 6) * mS2 ^ 2
        - 4 * (mR ^ 2 / mS ^ 5) * mS3 + 4 * (mR ^ 2 / mS ^ 4) * mS2 := by rfl

/-- Literal second-order variance formula stated in Section 2.2 of the source manuscript (omitting
the cross-moment term $-2 (\mathbf{E}R / (\mathbf{E}S)^5) \mathbf{E}[(R - \mathbf{E}R)(S -
\mathbf{E}S)^3]$). -/
noncomputable def paperEq15Formula (mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mS4 : ℝ) : ℝ :=
  -6 * (mR ^ 2 / mS ^ 2) + (4 / mS ^ 2) * mR2 + 10 * (mR ^ 2 / mS ^ 4) * mS2
    - (1 / mS ^ 4) * mRS ^ 2 - (mR ^ 2 / mS ^ 6) * mS2 ^ 2 + 2 * (mR / mS ^ 4) * mRS2
    - (4 / mS ^ 3) * mR2S - 6 * (mR ^ 2 / mS ^ 5) * mS3 + (mR ^ 2 / mS ^ 6) * mS4
    + (1 / mS ^ 4) * mR2S2 + 2 * (mR * mRS / mS ^ 3) * (mS2 / mS ^ 2 - 1)

/-- Definitional equation for `paperEq15Formula`. -/
theorem paperEq15Formula_def (mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mS4 : ℝ) :
    paperEq15Formula mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mS4 =
      -6 * (mR ^ 2 / mS ^ 2) + (4 / mS ^ 2) * mR2 + 10 * (mR ^ 2 / mS ^ 4) * mS2
        - (1 / mS ^ 4) * mRS ^ 2 - (mR ^ 2 / mS ^ 6) * mS2 ^ 2 + 2 * (mR / mS ^ 4) * mRS2
        - (4 / mS ^ 3) * mR2S - 6 * (mR ^ 2 / mS ^ 5) * mS3 + (mR ^ 2 / mS ^ 6) * mS4
        + (1 / mS ^ 4) * mR2S2 + 2 * (mR * mRS / mS ^ 3) * (mS2 / mS ^ 2 - 1) := by rfl

/-- Exact algebraic discrepancy between `secondOrderVarMomentFormula` and `paperEq15Formula` when
$m_S \neq 0$, matching $-2 (m_R / m_S^5) \mathbf{E}[(R - m_R)(S - m_S)^3]$. -/
theorem secondOrderVarMomentFormula_sub_paperEq15Formula
    {mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mRS3 mS4 : ℝ} (hmS : mS ≠ 0) :
    secondOrderVarMomentFormula mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mRS3 mS4 -
        paperEq15Formula mR mS mR2 mS2 mRS mR2S mRS2 mS3 mR2S2 mS4 =
      -2 * (mR / mS ^ 5) *
        (mRS3 - 3 * mS * mRS2 + 3 * mS ^ 2 * mRS - mR * mS3 +
          3 * mR * mS * mS2 - 3 * mR * mS ^ 3) := by
  rw [secondOrderVarMomentFormula_def, paperEq15Formula_def]
  field_simp [hmS]
  ring

/-- Single-epoch spatial variance $\sigma_s^2 = |\iota|^{-1} \sum_i r_i^2 - (|\iota|^{-1} \sum_i
r_i)^2$. -/
noncomputable def spatialVariance {ι : Type*} [Fintype ι] (r : ι → ℝ) : ℝ :=
  (Fintype.card ι : ℝ)⁻¹ * (∑ i, r i ^ 2) - ((Fintype.card ι : ℝ)⁻¹ * ∑ i, r i) ^ 2

/-- Definitional equation for `spatialVariance`. -/
theorem spatialVariance_def {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    spatialVariance r =
      (Fintype.card ι : ℝ)⁻¹ * (∑ i, r i ^ 2) - ((Fintype.card ι : ℝ)⁻¹ * ∑ i, r i) ^ 2 := by rfl

/-- On any nonempty finite index set, `spatialVariance r` equals the average squared deviation
from the spatial mean. -/
theorem spatialVariance_eq_sum_sq_sub {ι : Type*} [Fintype ι] [Nonempty ι] (r : ι → ℝ) :
    spatialVariance r =
      (Fintype.card ι : ℝ)⁻¹ * ∑ i, (r i - (Fintype.card ι : ℝ)⁻¹ * ∑ j, r j) ^ 2 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  set μr : ℝ := (Fintype.card ι : ℝ)⁻¹ * ∑ j, r j
  have hsum : ∑ i : ι, (r i - μr) ^ 2 =
      (∑ i : ι, r i ^ 2) - 2 * μr * (∑ i : ι, r i) + (Fintype.card ι : ℝ) * μr ^ 2 := by
    calc
      ∑ i : ι, (r i - μr) ^ 2
          = ∑ i : ι, (r i ^ 2 - 2 * μr * r i + μr ^ 2) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            ring
      _ = (∑ i : ι, r i ^ 2) - 2 * μr * (∑ i : ι, r i) + (Fintype.card ι : ℝ) * μr ^ 2 := by
            simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
              Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [spatialVariance_def, hsum]
  have hμr : (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i = μr := rfl
  rw [hμr]
  have hmul : (Fintype.card ι : ℝ)⁻¹ * (2 * μr * ∑ i : ι, r i) = 2 * μr ^ 2 := by
    calc
      (Fintype.card ι : ℝ)⁻¹ * (2 * μr * ∑ i : ι, r i)
          = 2 * μr * ((Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i) := by ring
      _ = 2 * μr ^ 2 := by rw [hμr]; ring
  calc
    (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i ^ 2 - μr ^ 2
        = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i ^ 2 - 2 * μr ^ 2 + μr ^ 2 := by ring
    _ = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, r i ^ 2 -
          (Fintype.card ι : ℝ)⁻¹ * (2 * μr * ∑ i : ι, r i) +
          (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * μr ^ 2) := by
        rw [hmul, ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
    _ = (Fintype.card ι : ℝ)⁻¹ *
          ((∑ i : ι, r i ^ 2) - 2 * μr * ∑ i : ι, r i + (Fintype.card ι : ℝ) * μr ^ 2) := by
        ring

/-- Single-epoch spatial variance is always non-negative. -/
theorem spatialVariance_nonneg {ι : Type*} [Fintype ι] (r : ι → ℝ) :
    0 ≤ spatialVariance r := by
  by_cases hι : Nonempty ι
  · rw [spatialVariance_eq_sum_sq_sub]
    exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  · have h_empty : IsEmpty ι := not_nonempty_iff.mp hι
    rw [spatialVariance_def, Fintype.card_eq_zero_iff.mpr h_empty]
    simp

/-- Single-epoch spatial variance vanishes on spatially constant fields. -/
theorem spatialVariance_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ℝ) :
    spatialVariance (fun _ : ι ↦ c) = 0 := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [spatialVariance_def, hcard]

end TaylorAndVariance

end Papers.arxiv_2304_04249
