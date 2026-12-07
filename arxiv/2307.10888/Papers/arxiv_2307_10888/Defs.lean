module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Melnykova, Patricia Reynaud-Bouret,
   Adeline Samson, "Non-asymptotic statistical test of the diffusion coefficient of stochastic
   differential equations", arXiv:2307.10888 (v2), https://arxiv.org/abs/2307.10888. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.BrownianMotion.NormalizedIncrements
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import TauCeti.Probability.Distributions.NoncentralChiSquared.Basic
public import TauCeti.Probability.Quantile
public import PaperLib.Probability.StochasticDifferentialEquation.AdditiveNoise.GaussianMoments

/-!
# Core Definitions for `arXiv:2307.10888v2`

Canonical SDE specifications, uniform observation grids, 1-dimensional and 2-dimensional test
statistics, drift OLS estimators, and rejection criteria on `Mathlib`, `TauCeti`, and
`PaperLib` carriers, proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2307.10888».uniformGrid`: uniform time grid $i \mapsto i\Delta$ on `ℝ≥0`.
* `Papers.«arxiv-2307.10888».IsTimeDriftSDE1D`, `IsStateDriftSDE1D`, `ApproxDriftErrorBound`:
  1-dimensional additive-noise SDE models and approximation hypothesis `(A1)`.
* `Papers.«arxiv-2307.10888».statNoncentered1D`, `statCentered1D`, `mseDriftEst1D`, `statEst1D`,
  `statApprox1D` and corresponding thresholds and rejection tests.
* `Papers.«arxiv-2307.10888».IsTimeDriftSDE2D`, `pairDetSq2D`, `literalPairDiffSq2D`,
  `statCentered2D`, `mseDriftEst2D`, `estCenteredIncr2D`, `estPairDetSq2D`, `statEst2D` and
  corresponding rejection tests.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2307.10888v2`): Sections 1–3
  (`eq:1d_SDE`, `eq:xi`, `eq:S_stat1d`, `eq:modified_statistics`, `eq:Sdot_stat1d`, `eq:thetahat`,
  `eq:xibX`, `eq:xiapproxbX`, `eq:S_dot_A`, `eq:2d_model`, `eq:vector_columns`, `eq:S_dot_2d`,
  `eq:xicenteredestimated2D`, `eq:Stilde2D`).

## Formalization notes

* For 2D pair determinants (`L591`, `L794`), both the intended squared determinant `pairDetSq2D`
  (`estPairDetSq2D`) and the literal difference-of-squared-entries formula `literalPairDiffSq2D`
  are defined so downstream modules prove the positive results on `pairDetSq2D` and the
  counterexample on `literalPairDiffSq2D`.
* In `approxCenteredIncr1D` (`eq:xiapproxbX`, `L492`) and `estCenteredIncr2D`
  (`eq:xicenteredestimated2D`, `L785–787`), argument order and integration bounds follow `(A1)`
  (`L484`, `L488`) and forward intervals `[(k-1)Δ, kΔ]` with coordinate index `l`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set
open scoped NNReal ENNReal Matrix

namespace Papers.arxiv_2307_10888

/-! ### Uniform time grid and 1D SDE predicates -/

/-- Equidistant time grid $t_i = i \Delta$ for $i = 0, \dots, n$. -/
def uniformGrid (Δ : ℝ≥0) (n : ℕ) (i : Fin (n + 1)) : ℝ≥0 :=
  (i : ℝ≥0) * Δ

theorem uniformGrid_def (Δ : ℝ≥0) (n : ℕ) :
    uniformGrid Δ n = fun i : Fin (n + 1) ↦ (i : ℝ≥0) * Δ := by rfl

@[simp]
theorem uniformGrid_apply (Δ : ℝ≥0) (n : ℕ) (i : Fin (n + 1)) :
    uniformGrid Δ n i = (i : ℝ≥0) * Δ := by rfl

theorem uniformGrid_strictMono {Δ : ℝ≥0} (hΔ : 0 < Δ) (n : ℕ) :
    StrictMono (uniformGrid Δ n) := by
  intro i j hij
  exact mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hΔ

section OneDimModels

variable {Ω : Type*}

/-- One-dimensional additive-noise SDE $dX_t = b_t\,dt + \sigma\,dW_t$ on $t \ge 0$. -/
def IsTimeDriftSDE1D (X : ℝ → Ω → ℝ) (x₀ : Ω → ℝ) (b : ℝ → ℝ) (σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable b volume a c) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
      X t ω = x₀ ω + (∫ s in (0 : ℝ)..t, b s) + σ * W t.toNNReal ω

theorem isTimeDriftSDE1D_def (X : ℝ → Ω → ℝ) (x₀ : Ω → ℝ) (b : ℝ → ℝ) (σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) :
    IsTimeDriftSDE1D X x₀ b σ W =
      ((∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable b volume a c) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
          X t ω = x₀ ω + (∫ s in (0 : ℝ)..t, b s) + σ * W t.toNNReal ω) := by rfl

@[simp, grind =]
theorem isTimeDriftSDE1D_iff {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ}
    {W : ℝ≥0 → Ω → ℝ} :
    IsTimeDriftSDE1D X x₀ b σ W ↔
      (∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable b volume a c) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
          X t ω = x₀ ω + (∫ s in (0 : ℝ)..t, b s) + σ * W t.toNNReal ω := by rfl

theorem IsTimeDriftSDE1D.increment_eq {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ}
    {W : ℝ≥0 → Ω → ℝ} (hX : IsTimeDriftSDE1D X x₀ b σ W) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    X t ω - X s ω =
      (∫ u in s..t, b u) + σ * (W t.toNNReal ω - W s.toNNReal ω) := by
  have ht : 0 ≤ t := hs.trans hst
  have h1 := hX.2 t ht ω
  have h2 := hX.2 s hs ω
  have hint := intervalIntegral.integral_add_adjacent_intervals
    (hX.1 0 s le_rfl hs) (hX.1 s t hs hst)
  rw [h1, h2, ← hint]
  ring

/-- One-dimensional autonomous-drift SDE $dX_t = b(X_t)\,dt + \sigma\,dW_t$ on $t \ge 0$. -/
def IsStateDriftSDE1D (X : ℝ → Ω → ℝ) (x₀ : Ω → ℝ) (b : ℝ → ℝ) (σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t : ℝ, ∀ ω : Ω, 0 ≤ t → IntervalIntegrable (fun s ↦ b (X s ω)) volume 0 t) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
      X t ω = x₀ ω + (∫ s in (0 : ℝ)..t, b (X s ω)) + σ * W t.toNNReal ω

theorem isStateDriftSDE1D_def (X : ℝ → Ω → ℝ) (x₀ : Ω → ℝ) (b : ℝ → ℝ) (σ : ℝ)
    (W : ℝ≥0 → Ω → ℝ) :
    IsStateDriftSDE1D X x₀ b σ W =
      ((∀ t : ℝ, ∀ ω : Ω, 0 ≤ t → IntervalIntegrable (fun s ↦ b (X s ω)) volume 0 t) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
          X t ω = x₀ ω + (∫ s in (0 : ℝ)..t, b (X s ω)) + σ * W t.toNNReal ω) := by rfl

@[simp, grind =]
theorem isStateDriftSDE1D_iff {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ}
    {W : ℝ≥0 → Ω → ℝ} :
    IsStateDriftSDE1D X x₀ b σ W ↔
      (∀ t : ℝ, ∀ ω : Ω, 0 ≤ t → IntervalIntegrable (fun s ↦ b (X s ω)) volume 0 t) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
          X t ω = x₀ ω + (∫ s in (0 : ℝ)..t, b (X s ω)) + σ * W t.toNNReal ω := by rfl

theorem IsStateDriftSDE1D.increment_eq {X : ℝ → Ω → ℝ} {x₀ : Ω → ℝ} {b : ℝ → ℝ} {σ : ℝ}
    {W : ℝ≥0 → Ω → ℝ} (hX : IsStateDriftSDE1D X x₀ b σ W) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (ω : Ω) :
    X t ω - X s ω =
      (∫ u in s..t, b (X u ω)) + σ * (W t.toNNReal ω - W s.toNNReal ω) := by
  have ht : 0 ≤ t := hs.trans hst
  have h1 := hX.2 t ht ω
  have h2 := hX.2 s hs ω
  have hsub : Set.uIcc s t ⊆ Set.uIcc 0 t := by
    rw [Set.uIcc_of_le hst, Set.uIcc_of_le ht]
    exact Set.Icc_subset_Icc_left hs
  have hint := intervalIntegral.integral_add_adjacent_intervals
    (hX.1 s ω hs) ((hX.1 t ω ht).mono_set hsub)
  rw [h1, h2, ← hint]
  ring

/-- Uniform drift-approximation bound `(A1)` over `[0, nΔ]` with bound `≤ Δ K`. -/
def ApproxDriftErrorBound [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ)
    (b : ℝ → ℝ) (A : ℝ → ℝ → ℝ) (n : ℕ) (Δ K : ℝ) : Prop :=
  ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * Δ),
    |(∫ s in t..(t + Δ), b (X s ω)) - A (X t ω) (X (t + Δ) ω)| ≤ Δ * K

theorem approxDriftErrorBound_def [MeasurableSpace Ω] (P : Measure Ω) (X : ℝ → Ω → ℝ)
    (b : ℝ → ℝ) (A : ℝ → ℝ → ℝ) (n : ℕ) (Δ K : ℝ) :
    ApproxDriftErrorBound P X b A n Δ K =
      (∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * Δ),
        |(∫ s in t..(t + Δ), b (X s ω)) - A (X t ω) (X (t + Δ) ω)| ≤ Δ * K) := by rfl

@[simp, grind =]
theorem approxDriftErrorBound_iff [MeasurableSpace Ω] {P : Measure Ω} {X : ℝ → Ω → ℝ}
    {b : ℝ → ℝ} {A : ℝ → ℝ → ℝ} {n : ℕ} {Δ K : ℝ} :
    ApproxDriftErrorBound P X b A n Δ K ↔
      ∀ᵐ ω ∂P, ∀ t ∈ Set.Icc (0 : ℝ) ((n : ℝ) * Δ),
        |(∫ s in t..(t + Δ), b (X s ω)) - A (X t ω) (X (t + Δ) ω)| ≤ Δ * K := by rfl

end OneDimModels

/-! ### 1D test statistics, parameters, and decision rules -/

section OneDimStats

variable {Ω : Type*}

/-- Normalized increment $\xi_i = (X_{i\Delta} - X_{(i-1)\Delta}) / \sqrt{\Delta}$ (0-indexed). -/
def normIncr1D (X : ℝ → Ω → ℝ) (Δ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) / √Δ

theorem normIncr1D_def (X : ℝ → Ω → ℝ) (Δ : ℝ) (i : ℕ) :
    normIncr1D X Δ i = fun ω ↦ (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) / √Δ := by rfl

@[simp]
theorem normIncr1D_apply (X : ℝ → Ω → ℝ) (Δ : ℝ) (i : ℕ) (ω : Ω) :
    normIncr1D X Δ i ω = (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) / √Δ := by rfl

/-- Non-centered 1D quadratic statistic $S = \frac{1}{n} \sum_{i=1}^n \xi_i^2$. -/
def statNoncentered1D (X : ℝ → Ω → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, normIncr1D X Δ i ω ^ 2

theorem statNoncentered1D_def (X : ℝ → Ω → ℝ) (n : ℕ) (Δ : ℝ) :
    statNoncentered1D X n Δ =
      fun ω ↦ (1 / (n : ℝ)) * ∑ i : Fin n, normIncr1D X Δ i ω ^ 2 := by rfl

@[simp]
theorem statNoncentered1D_apply (X : ℝ → Ω → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) :
    statNoncentered1D X n Δ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, normIncr1D X Δ i ω ^ 2 := by rfl

/-- Non-centrality parameter `λ(σ) = (∑ i, (∫ b)^2) / (σ^2 * Δ)`. -/
def noncentrality1D (b : ℝ → ℝ) (n : ℕ) (Δ σ : ℝ) : ℝ :=
  (∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i : ℕ) + 1 : ℝ) * Δ), b s) ^ 2) / (σ ^ 2 * Δ)

theorem noncentrality1D_def (b : ℝ → ℝ) (n : ℕ) (Δ σ : ℝ) :
    noncentrality1D b n Δ σ =
      (∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i : ℕ) + 1 : ℝ) * Δ), b s) ^ 2) /
        (σ ^ 2 * Δ) := by rfl

theorem noncentrality1D_nonneg (b : ℝ → ℝ) (n : ℕ) {Δ : ℝ} (hΔ : 0 ≤ Δ) (σ : ℝ) :
    0 ≤ noncentrality1D b n Δ σ :=
  div_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg (sq_nonneg σ) hΔ)

/-- Critical threshold `z_{1-α} = (σ₀^2 / n) * q_{χ²_n(λ(σ₀)), 1-α}`. -/
def thresholdNoncentered1D (b : ℝ → ℝ) (n : ℕ) (Δ σ₀ α : ℝ) : ℝ :=
  (σ₀ ^ 2 / (n : ℝ)) *
    (TauCeti.Probability.noncentralChiSquaredMeasure n
      (Real.toNNReal (noncentrality1D b n Δ σ₀))).quantile (1 - α)

theorem thresholdNoncentered1D_def (b : ℝ → ℝ) (n : ℕ) (Δ σ₀ α : ℝ) :
    thresholdNoncentered1D b n Δ σ₀ α =
      (σ₀ ^ 2 / (n : ℝ)) *
        (TauCeti.Probability.noncentralChiSquaredMeasure n
          (Real.toNNReal (noncentrality1D b n Δ σ₀))).quantile (1 - α) := by rfl

/-- Rejection event for the non-centered 1D test $\Upsilon$: $S \ge z_{1-\alpha}$. -/
def testNoncentered1DReject (b : ℝ → ℝ) (n : ℕ) (Δ σ₀ α : ℝ)
    (X : ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  thresholdNoncentered1D b n Δ σ₀ α ≤ statNoncentered1D X n Δ ω

@[simp, grind =]
theorem testNoncentered1DReject_iff {b : ℝ → ℝ} {n : ℕ} {Δ σ₀ α : ℝ}
    {X : ℝ → Ω → ℝ} {ω : Ω} :
    testNoncentered1DReject b n Δ σ₀ α X ω ↔
      thresholdNoncentered1D b n Δ σ₀ α ≤ statNoncentered1D X n Δ ω := by rfl

/-- Centered 1D increment `(X_{(i+1)Δ} - X_{iΔ} - ∫ b) / √Δ`. -/
def centeredIncr1D (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (Δ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
    ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ

theorem centeredIncr1D_def (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (Δ : ℝ) (i : ℕ) :
    centeredIncr1D X b Δ i = fun ω ↦
      (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
        ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ := by rfl

@[simp]
theorem centeredIncr1D_apply (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (Δ : ℝ) (i : ℕ) (ω : Ω) :
    centeredIncr1D X b Δ i ω =
      (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
        ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), b s) / √Δ := by rfl

/-- Centered 1D statistic $\dot{S} = \frac{1}{n}\sum_{i=1}^n \dot{\xi}_i^2$. -/
def statCentered1D (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, centeredIncr1D X b Δ i ω ^ 2

theorem statCentered1D_def (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (n : ℕ) (Δ : ℝ) :
    statCentered1D X b n Δ = fun ω ↦
      (1 / (n : ℝ)) * ∑ i : Fin n, centeredIncr1D X b Δ i ω ^ 2 := by rfl

@[simp]
theorem statCentered1D_apply (X : ℝ → Ω → ℝ) (b : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) :
    statCentered1D X b n Δ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, centeredIncr1D X b Δ i ω ^ 2 := by rfl

/-- Critical threshold $\dot{z}_{1-\alpha} = \frac{\sigma_0^2}{n} q_{\chi^2_n, 1-\alpha}$. -/
def thresholdCentered1D (n : ℕ) (σ₀ α : ℝ) : ℝ :=
  (σ₀ ^ 2 / (n : ℝ)) * (TauCeti.Probability.chiSquaredMeasure n).quantile (1 - α)

theorem thresholdCentered1D_def (n : ℕ) (σ₀ α : ℝ) :
    thresholdCentered1D n σ₀ α =
      (σ₀ ^ 2 / (n : ℝ)) * (TauCeti.Probability.chiSquaredMeasure n).quantile (1 - α) := by rfl

/-- Rejection event for the centered known-drift 1D test $\dot{\Upsilon}$. -/
def testCentered1DReject (b : ℝ → ℝ) (n : ℕ) (Δ σ₀ α : ℝ)
    (X : ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  thresholdCentered1D n σ₀ α ≤ statCentered1D X b n Δ ω

@[simp, grind =]
theorem testCentered1DReject_iff {b : ℝ → ℝ} {n : ℕ} {Δ σ₀ α : ℝ}
    {X : ℝ → Ω → ℝ} {ω : Ω} :
    testCentered1DReject b n Δ σ₀ α X ω ↔
      thresholdCentered1D n σ₀ α ≤ statCentered1D X b n Δ ω := by rfl

/-- Normalized drift basis vector `Z ∈ ℝ^n` with `Z_i = (∫ f) / √Δ`. -/
def driftBasisVec (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) / √Δ

theorem driftBasisVec_def (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) :
    driftBasisVec f n Δ = WithLp.toLp 2 fun i : Fin n ↦
      (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) / √Δ := by rfl

@[simp]
theorem driftBasisVec_apply (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (i : Fin n) :
    driftBasisVec f n Δ i =
      (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) / √Δ := by rfl

/-- Mean-square objective $\sum_{i=1}^n (X_{i\Delta} - X_{(i-1)\Delta} - \theta \int f_s\,ds)^2$. -/
def mseObjective1D (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) (θ : ℝ) : ℝ :=
  ∑ i : Fin n, (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
    θ * ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2

@[simp]
theorem mseObjective1D_apply (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) (θ : ℝ) :
    mseObjective1D X f n Δ ω θ =
      ∑ i : Fin n, (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
        θ * ∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2 := by rfl

/-- Mean-square drift parameter estimator $\hat{\theta}$ in 1D. -/
def mseDriftEst1D (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (∑ i : Fin n, (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) *
    (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s)) /
    (∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2)

theorem mseDriftEst1D_def (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) :
    mseDriftEst1D X f n Δ = fun ω ↦
      (∑ i : Fin n, (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) *
        (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s)) /
        (∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2) := by rfl

@[simp]
theorem mseDriftEst1D_apply (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) :
    mseDriftEst1D X f n Δ ω =
      (∑ i : Fin n, (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω) *
        (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s)) /
        (∑ i : Fin n, (∫ s in ((i : ℝ) * Δ)..(((i + 1 : ℕ) : ℝ) * Δ), f s) ^ 2) := by rfl

/-- Estimated centered 1D increment vector $\hat{\xi} \in \mathbb{R}^n$. -/
def estCenteredIncr1D (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) :
    EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    normIncr1D X Δ i ω - mseDriftEst1D X f n Δ ω * driftBasisVec f n Δ i

@[simp]
theorem estCenteredIncr1D_apply (X : ℝ → Ω → ℝ) (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) (i : Fin n) :
    estCenteredIncr1D X f n Δ ω i =
      normIncr1D X Δ i ω - mseDriftEst1D X f n Δ ω * driftBasisVec f n Δ i := by rfl

/-- Rank-1 orthogonal projection matrix $H = Z (Z^T Z)^{-1} Z^T$. -/
def estProjMatrix1D (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    (driftBasisVec f n Δ i * driftBasisVec f n Δ j) / ‖driftBasisVec f n Δ‖ ^ 2

@[simp]
theorem estProjMatrix1D_apply (f : ℝ → ℝ) (n : ℕ) (Δ : ℝ) (i j : Fin n) :
    estProjMatrix1D f n Δ i j =
      (driftBasisVec f n Δ i * driftBasisVec f n Δ j) / ‖driftBasisVec f n Δ‖ ^ 2 := by rfl

/-- Estimated-drift 1D statistic $\tilde{S} = \frac{1}{n-1}\|C^T \hat{\xi}\|^2$. -/
def statEst1D {n : ℕ} (C : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : ℝ → Ω → ℝ)
    (f : ℝ → ℝ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (1 / ((n : ℝ) - 1)) *
    ∑ j : Fin (n - 1), (Cᵀ *ᵥ (estCenteredIncr1D X f n Δ ω : Fin n → ℝ)) j ^ 2

@[simp]
theorem statEst1D_apply {n : ℕ} (C : Matrix (Fin n) (Fin (n - 1)) ℝ) (X : ℝ → Ω → ℝ)
    (f : ℝ → ℝ) (Δ : ℝ) (ω : Ω) :
    statEst1D C X f Δ ω =
      (1 / ((n : ℝ) - 1)) *
        ∑ j : Fin (n - 1), (Cᵀ *ᵥ (estCenteredIncr1D X f n Δ ω : Fin n → ℝ)) j ^ 2 := by rfl

/-- Critical threshold $\hat{z}_\alpha = \frac{\sigma_0^2}{n - 1} q_{\chi^2_{n-1}, 1-\alpha}$. -/
def thresholdEst1D (n : ℕ) (σ₀ α : ℝ) : ℝ :=
  (σ₀ ^ 2 / ((n : ℝ) - 1)) *
    (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).quantile (1 - α)

theorem thresholdEst1D_def (n : ℕ) (σ₀ α : ℝ) :
    thresholdEst1D n σ₀ α =
      (σ₀ ^ 2 / ((n : ℝ) - 1)) *
        (TauCeti.Probability.chiSquaredMeasure ((n : ℝ) - 1)).quantile (1 - α) := by rfl

/-- Rejection event for the estimated-drift 1D test $\tilde{\Upsilon}$. -/
def testEst1DReject {n : ℕ} (C : Matrix (Fin n) (Fin (n - 1)) ℝ) (f : ℝ → ℝ)
    (Δ σ₀ α : ℝ) (X : ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  thresholdEst1D n σ₀ α ≤ statEst1D C X f Δ ω

@[simp, grind =]
theorem testEst1DReject_iff {n : ℕ} {C : Matrix (Fin n) (Fin (n - 1)) ℝ} {f : ℝ → ℝ}
    {Δ σ₀ α : ℝ} {X : ℝ → Ω → ℝ} {ω : Ω} :
    testEst1DReject C f Δ σ₀ α X ω ↔
      thresholdEst1D n σ₀ α ≤ statEst1D C X f Δ ω := by rfl

/-- Approximated centered 1D increment `(X_{(i+1)Δ} - X_{iΔ} - A(X_{iΔ}, X_{(i+1)Δ})) / √Δ`. -/
def approxCenteredIncr1D (X : ℝ → Ω → ℝ) (A : ℝ → ℝ → ℝ) (Δ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
    A (X ((i : ℝ) * Δ) ω) (X (((i + 1 : ℕ) : ℝ) * Δ) ω)) / √Δ

@[simp]
theorem approxCenteredIncr1D_apply (X : ℝ → Ω → ℝ) (A : ℝ → ℝ → ℝ) (Δ : ℝ) (i : ℕ) (ω : Ω) :
    approxCenteredIncr1D X A Δ i ω =
      (X (((i + 1 : ℕ) : ℝ) * Δ) ω - X ((i : ℝ) * Δ) ω -
        A (X ((i : ℝ) * Δ) ω) (X (((i + 1 : ℕ) : ℝ) * Δ) ω)) / √Δ := by rfl

/-- Approximated centered 1D statistic $\dot{S}_A = \frac{1}{n}\sum_{i=1}^n \dot{\xi}_{i,A}^2$. -/
def statApprox1D (X : ℝ → Ω → ℝ) (A : ℝ → ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (1 / (n : ℝ)) * ∑ i : Fin n, approxCenteredIncr1D X A Δ i ω ^ 2

@[simp]
theorem statApprox1D_apply (X : ℝ → Ω → ℝ) (A : ℝ → ℝ → ℝ) (n : ℕ) (Δ : ℝ) (ω : Ω) :
    statApprox1D X A n Δ ω =
      (1 / (n : ℝ)) * ∑ i : Fin n, approxCenteredIncr1D X A Δ i ω ^ 2 := by rfl

/-- Critical threshold $(1+\eta)\dot{z}_{1-\alpha} + \frac{\eta+1}{\eta}\Delta K^2$. -/
def thresholdApprox1D (n : ℕ) (Δ σ₀ α η K : ℝ) : ℝ :=
  (1 + η) * thresholdCentered1D n σ₀ α + ((η + 1) / η) * Δ * K ^ 2

theorem thresholdApprox1D_def (n : ℕ) (Δ σ₀ α η K : ℝ) :
    thresholdApprox1D n Δ σ₀ α η K =
      (1 + η) * thresholdCentered1D n σ₀ α + ((η + 1) / η) * Δ * K ^ 2 := by rfl

/-- Rejection event for the process-dependent drift 1D test $\dot{\Upsilon}_A$. -/
def testApprox1DReject (A : ℝ → ℝ → ℝ) (n : ℕ) (Δ σ₀ α η K : ℝ)
    (X : ℝ → Ω → ℝ) (ω : Ω) : Prop :=
  thresholdApprox1D n Δ σ₀ α η K ≤ statApprox1D X A n Δ ω

@[simp, grind =]
theorem testApprox1DReject_iff {A : ℝ → ℝ → ℝ} {n : ℕ} {Δ σ₀ α η K : ℝ}
    {X : ℝ → Ω → ℝ} {ω : Ω} :
    testApprox1DReject A n Δ σ₀ α η K X ω ↔
      thresholdApprox1D n Δ σ₀ α η K ≤ statApprox1D X A n Δ ω := by rfl

end OneDimStats

/-! ### 2D SDE models, statistics, estimators, and decision rules -/

section TwoDimModels

variable {Ω : Type*}

/-- Two-dimensional diagonal-diffusion SDE `dX_t = b_t dt + diag(σ₁, σ₂) dW_t`. -/
def IsTimeDriftSDE2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (b : ℝ → EuclideanSpace ℝ (Fin 2))
    (σ₁ σ₂ : ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) : Prop :=
  (∀ l : Fin 2, ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable (fun s ↦ b s l) volume a c) ∧
    ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
      X t ω 0 = x₀ ω 0 + (∫ s in (0 : ℝ)..t, b s 0) + σ₁ * W t ω 0 ∧
      X t ω 1 = x₀ ω 1 + (∫ s in (0 : ℝ)..t, b s 1) + σ₂ * W t ω 1

theorem isTimeDriftSDE2D_def (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (x₀ : Ω → EuclideanSpace ℝ (Fin 2)) (b : ℝ → EuclideanSpace ℝ (Fin 2))
    (σ₁ σ₂ : ℝ) (W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) :
    IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W =
      ((∀ l : Fin 2, ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable (fun s ↦ b s l) volume a c) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
          X t ω 0 = x₀ ω 0 + (∫ s in (0 : ℝ)..t, b s 0) + σ₁ * W t ω 0 ∧
          X t ω 1 = x₀ ω 1 + (∫ s in (0 : ℝ)..t, b s 1) + σ₂ * W t ω 1) := by rfl

@[simp, grind =]
theorem isTimeDriftSDE2D_iff {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 2)} {b : ℝ → EuclideanSpace ℝ (Fin 2)}
    {σ₁ σ₂ : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} :
    IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W ↔
      (∀ l : Fin 2, ∀ a c, 0 ≤ a → a ≤ c → IntervalIntegrable (fun s ↦ b s l) volume a c) ∧
        ∀ t : ℝ, 0 ≤ t → ∀ ω : Ω,
          X t ω 0 = x₀ ω 0 + (∫ s in (0 : ℝ)..t, b s 0) + σ₁ * W t ω 0 ∧
          X t ω 1 = x₀ ω 1 + (∫ s in (0 : ℝ)..t, b s 1) + σ₂ * W t ω 1 := by rfl

theorem IsTimeDriftSDE2D.coord_zero {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 2)} {b : ℝ → EuclideanSpace ℝ (Fin 2)}
    {σ₁ σ₂ : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W) :
    IsTimeDriftSDE1D (fun t ω ↦ X t ω 0) (fun ω ↦ x₀ ω 0) (fun s ↦ b s 0) σ₁
      (fun t ω ↦ W t ω 0) :=
  ⟨hX.1 0, fun t ht ω ↦ by simpa [Real.coe_toNNReal t ht] using (hX.2 t ht ω).1⟩

theorem IsTimeDriftSDE2D.coord_one {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    {x₀ : Ω → EuclideanSpace ℝ (Fin 2)} {b : ℝ → EuclideanSpace ℝ (Fin 2)}
    {σ₁ σ₂ : ℝ} {W : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : IsTimeDriftSDE2D X x₀ b σ₁ σ₂ W) :
    IsTimeDriftSDE1D (fun t ω ↦ X t ω 1) (fun ω ↦ x₀ ω 1) (fun s ↦ b s 1) σ₂
      (fun t ω ↦ W t ω 1) :=
  ⟨hX.1 1, fun t ht ω ↦ by simpa [Real.coe_toNNReal t ht] using (hX.2 t ht ω).2⟩

/-- Centered 2D increment $\dot{\xi}_{ij}$ indexed by `i : ℕ` (pair), `j : Fin 2` (column). -/
def centeredIncr2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (i : ℕ) (j : Fin 2) (ω : Ω) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun l : Fin 2 ↦
    centeredIncr1D (fun t ω ↦ X t ω l) (fun s ↦ b s l) Δ (2 * i + j) ω

@[simp]
theorem centeredIncr2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (i : ℕ) (j : Fin 2) (ω : Ω) (l : Fin 2) :
    centeredIncr2D X b Δ i j ω l =
      centeredIncr1D (fun t ω ↦ X t ω l) (fun s ↦ b s l) Δ (2 * i + j) ω := by rfl

/-- Intended squared determinant `(det [ξ_{i0}, ξ_{i1}])^2` for pair `i`. -/
def pairDetSq2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  (centeredIncr2D X b Δ i 0 ω 0 * centeredIncr2D X b Δ i 1 ω 1 -
    centeredIncr2D X b Δ i 0 ω 1 * centeredIncr2D X b Δ i 1 ω 0) ^ 2

@[simp]
theorem pairDetSq2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (i : ℕ) (ω : Ω) :
    pairDetSq2D X b Δ i ω =
      (centeredIncr2D X b Δ i 0 ω 0 * centeredIncr2D X b Δ i 1 ω 1 -
        centeredIncr2D X b Δ i 0 ω 1 * centeredIncr2D X b Δ i 1 ω 0) ^ 2 := by rfl

/-- Literal squared-entry determinant printed in source `(L591)`, included for errata analysis. -/
def literalPairDiffSq2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  centeredIncr2D X b Δ i 0 ω 0 ^ 2 * centeredIncr2D X b Δ i 1 ω 1 ^ 2 -
    centeredIncr2D X b Δ i 0 ω 1 ^ 2 * centeredIncr2D X b Δ i 1 ω 0 ^ 2

@[simp]
theorem literalPairDiffSq2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (Δ : ℝ) (i : ℕ) (ω : Ω) :
    literalPairDiffSq2D X b Δ i ω =
      centeredIncr2D X b Δ i 0 ω 0 ^ 2 * centeredIncr2D X b Δ i 1 ω 1 ^ 2 -
        centeredIncr2D X b Δ i 0 ω 1 ^ 2 * centeredIncr2D X b Δ i 1 ω 0 ^ 2 := by rfl

/-- Centered 2D statistic $\dot{S} = \frac{1}{n/2} \sum_{i=1}^{n/2} \dot{s}_i$. -/
def statCentered2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (1 / ((n : ℝ) / 2)) * ∑ i : Fin (n / 2), pairDetSq2D X b Δ i ω

@[simp]
theorem statCentered2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (b : ℝ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (Δ : ℝ) (ω : Ω) :
    statCentered2D X b n Δ ω =
      (1 / ((n : ℝ) / 2)) * ∑ i : Fin (n / 2), pairDetSq2D X b Δ i ω := by rfl

/-- Critical threshold `z_α = 2 σ_{1,0}^2 σ_{2,0}^2 (√(10 / (n α)) + 1)`. -/
def thresholdCentered2D (n : ℕ) (σ₁₀ σ₂₀ α : ℝ) : ℝ :=
  2 * (σ₁₀ ^ 2 * σ₂₀ ^ 2) * (√(10 / ((n : ℝ) * α)) + 1)

theorem thresholdCentered2D_def (n : ℕ) (σ₁₀ σ₂₀ α : ℝ) :
    thresholdCentered2D n σ₁₀ σ₂₀ α =
      2 * (σ₁₀ ^ 2 * σ₂₀ ^ 2) * (√(10 / ((n : ℝ) * α)) + 1) := by rfl

/-- Rejection event for the centered known-drift 2D test $\dot{\Upsilon}$. -/
def testCentered2DReject (b : ℝ → EuclideanSpace ℝ (Fin 2)) (n : ℕ) (Δ σ₁₀ σ₂₀ α : ℝ)
    (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) : Prop :=
  thresholdCentered2D n σ₁₀ σ₂₀ α ≤ statCentered2D X b n Δ ω

@[simp, grind =]
theorem testCentered2DReject_iff {b : ℝ → EuclideanSpace ℝ (Fin 2)} {n : ℕ}
    {Δ σ₁₀ σ₂₀ α : ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω} :
    testCentered2DReject b n Δ σ₁₀ σ₂₀ α X ω ↔
      thresholdCentered2D n σ₁₀ σ₂₀ α ≤ statCentered2D X b n Δ ω := by rfl

/-- Mean-square drift estimator $\hat{\theta}_l$ computed on the first $n_e$ increments. -/
def mseDriftEst2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ) (l : Fin 2) (ω : Ω) : ℝ :=
  mseDriftEst1D (fun t ω ↦ X t ω l) (fun s ↦ f s l) nₑ Δ ω

@[simp]
theorem mseDriftEst2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ) (l : Fin 2) (ω : Ω) :
    mseDriftEst2D X f nₑ Δ l ω =
      mseDriftEst1D (fun t ω ↦ X t ω l) (fun s ↦ f s l) nₑ Δ ω := by rfl

/-- Sample-split estimated centered increment `ξ_{rj, l}` after `nₑ + 1`. -/
def estCenteredIncr2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ)
    (r : ℕ) (j l : Fin 2) (ω : Ω) : ℝ :=
  normIncr1D (fun t ω ↦ X t ω l) Δ (nₑ + 1 + 2 * r + j) ω -
    (mseDriftEst2D X f nₑ Δ l ω / √Δ) *
      ∫ s in (((nₑ + 1 + 2 * r + j : ℕ) : ℝ) * Δ)..
        ((((nₑ + 1 + 2 * r + j : ℕ) + 1 : ℕ) : ℝ) * Δ), f s l

@[simp]
theorem estCenteredIncr2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ)
    (r : ℕ) (j l : Fin 2) (ω : Ω) :
    estCenteredIncr2D X f nₑ Δ r j l ω =
      normIncr1D (fun t ω ↦ X t ω l) Δ (nₑ + 1 + 2 * r + j) ω -
        (mseDriftEst2D X f nₑ Δ l ω / √Δ) *
          ∫ s in (((nₑ + 1 + 2 * r + j : ℕ) : ℝ) * Δ)..
            ((((nₑ + 1 + 2 * r + j : ℕ) + 1 : ℕ) : ℝ) * Δ), f s l := by rfl

/-- Variance-inflation ratio $h_{ij,l}$ in the second subsample. -/
def estLeverage2D (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ)
    (r : ℕ) (j l : Fin 2) : ℝ :=
  (∫ s in (((nₑ + 1 + 2 * r + j : ℕ) : ℝ) * Δ)..
    ((((nₑ + 1 + 2 * r + j : ℕ) + 1 : ℕ) : ℝ) * Δ), f s l) ^ 2 /
    ∑ k : Fin nₑ, (∫ s in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ), f s l) ^ 2

@[simp]
theorem estLeverage2D_apply (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ)
    (r : ℕ) (j l : Fin 2) :
    estLeverage2D f nₑ Δ r j l =
      (∫ s in (((nₑ + 1 + 2 * r + j : ℕ) : ℝ) * Δ)..
        ((((nₑ + 1 + 2 * r + j : ℕ) + 1 : ℕ) : ℝ) * Δ), f s l) ^ 2 /
        ∑ k : Fin nₑ, (∫ s in ((k : ℝ) * Δ)..(((k + 1 : ℕ) : ℝ) * Δ), f s l) ^ 2 := by rfl

/-- Squared-determinant statistic $\tilde{s}_i$ on the second subsample. -/
def estPairDetSq2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ) (r : ℕ) (ω : Ω) : ℝ :=
  (estCenteredIncr2D X f nₑ Δ r 0 0 ω * estCenteredIncr2D X f nₑ Δ r 1 1 ω -
    estCenteredIncr2D X f nₑ Δ r 0 1 ω * estCenteredIncr2D X f nₑ Δ r 1 0 ω) ^ 2

@[simp]
theorem estPairDetSq2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (nₑ : ℕ) (Δ : ℝ) (r : ℕ) (ω : Ω) :
    estPairDetSq2D X f nₑ Δ r ω =
      (estCenteredIncr2D X f nₑ Δ r 0 0 ω * estCenteredIncr2D X f nₑ Δ r 1 1 ω -
        estCenteredIncr2D X f nₑ Δ r 0 1 ω * estCenteredIncr2D X f nₑ Δ r 1 0 ω) ^ 2 := by rfl

/-- Sample-split 2D statistic $\tilde{S} = \frac{2}{n - n_e - 1} \sum_r \tilde{s}_r$. -/
def statEst2D (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (n nₑ : ℕ) (Δ : ℝ) (ω : Ω) : ℝ :=
  (2 / ((n : ℝ) - (nₑ : ℝ) - 1)) *
    ∑ r : Fin ((n - nₑ - 1) / 2), estPairDetSq2D X f nₑ Δ r ω

@[simp]
theorem statEst2D_apply (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2))
    (f : ℝ → EuclideanSpace ℝ (Fin 2)) (n nₑ : ℕ) (Δ : ℝ) (ω : Ω) :
    statEst2D X f n nₑ Δ ω =
      (2 / ((n : ℝ) - (nₑ : ℝ) - 1)) *
        ∑ r : Fin ((n - nₑ - 1) / 2), estPairDetSq2D X f nₑ Δ r ω := by rfl

/-- Paper's threshold `z_tilde = 2 σ_{1,0}^2 σ_{2,0}^2 (√(10 / (n_t α)) + 1)`. -/
def thresholdEst2D (n nₑ : ℕ) (σ₁₀ σ₂₀ α : ℝ) : ℝ :=
  2 * (σ₁₀ ^ 2 * σ₂₀ ^ 2) * (√(10 / (((n : ℝ) - (nₑ : ℝ)) * α)) + 1)

theorem thresholdEst2D_def (n nₑ : ℕ) (σ₁₀ σ₂₀ α : ℝ) :
    thresholdEst2D n nₑ σ₁₀ σ₂₀ α =
      2 * (σ₁₀ ^ 2 * σ₂₀ ^ 2) * (√(10 / (((n : ℝ) - (nₑ : ℝ)) * α)) + 1) := by rfl

/-- Rejection event for the paper's 2D unknown-drift test $\tilde{\Upsilon}$. -/
def testEst2DReject (f : ℝ → EuclideanSpace ℝ (Fin 2)) (n nₑ : ℕ)
    (Δ σ₁₀ σ₂₀ α : ℝ) (X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) : Prop :=
  thresholdEst2D n nₑ σ₁₀ σ₂₀ α ≤ statEst2D X f n nₑ Δ ω

@[simp, grind =]
theorem testEst2DReject_iff {f : ℝ → EuclideanSpace ℝ (Fin 2)} {n nₑ : ℕ}
    {Δ σ₁₀ σ₂₀ α : ℝ} {X : ℝ → Ω → EuclideanSpace ℝ (Fin 2)} {ω : Ω} :
    testEst2DReject f n nₑ Δ σ₁₀ σ₂₀ α X ω ↔
      thresholdEst2D n nₑ σ₁₀ σ₂₀ α ≤ statEst2D X f n nₑ Δ ω := by rfl

end TwoDimModels

end Papers.arxiv_2307_10888
