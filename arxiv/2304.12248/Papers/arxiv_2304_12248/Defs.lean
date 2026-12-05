module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Attila László Nagy, Goitom Simret Kidane, Tamás Turányi, and János Tóth, "MAC, a novel stochastic
optimization method", arXiv:2304.12248 (v1), https://arxiv.org/abs/2304.12248v1. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_12248/README.md. -/

public import PaperLib.Optimization.ConsensusBased.WeightedCovariance
public import TauCeti.MeasureTheory.Measure.Support
public import TauCeti.Probability.Moments.Covariance
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Mean And Covariance (MAC) Stochastic Optimization: Core Definitions and Algorithm

This module formalizes the mathematical setup, ambient probability distributions, parameter
schedules, and cumulative iterative state of the Mean And Covariance (MAC) stochastic global
optimization method on `EuclideanSpace ℝ (Fin d)` (`arXiv:2304.12248v1`).

## Main declarations

- `macPenalty`, `macPenalty_def`, `macPenalty_pos`, `macPenalty_le_one_iff`: exponential penalty
  function `g(ρ, x) = exp (-ρ * Q x)`.
- `macGlobalMins`, `macGlobalMins_def`, `mem_macGlobalMins_iff`, `macGlobalMins_nonempty`,
  `isCompact_macGlobalMins`: global minimizer set of `Q` over a domain `D`.
- `macBall`, `macBall_def`, `mem_macBall_iff`, `macBall_eq_closedBall`, `convex_macBall`,
  `isCompact_macBall`: closed Euclidean ball `{x | ‖x‖ ^ 2 ≤ T}`.
- `macRestrictedSet`, `macRestrictedSet_def`, `mem_macRestrictedSet_iff`: preimage domain
  `{x ∈ macBall d T | u₀ + U₀ x ∈ D}`.
- `IsMACDoubleSeq`, `IsMACSchedule`, `macAlphaSeq`, `macGammaSeq`, `macAlpha`, `macGamma`,
  `tendsto_macGammaSeq`: monotone unbounded double sequences and effective sample-size and
  inverse-temperature schedules.
- `IsMACAmbientMeasure`, `uniformOnBallMeasure`, `isProbabilityMeasure_uniformOnBallMeasure`,
  `support_uniformOnBallMeasure`, `isMACAmbientMeasure_uniformOnBallMeasure`: centered
  scalar-covariance ambient probability distributions supported on `macBall d T` and their
  canonical uniform-ball instantiation.
- `macStep`, `macState`, `macMean`, `macCovSqrt`, `macCovMatrix`, `macSamplePoints`:
  cumulative MAC empirical mean, covariance matrix and square root, and sample point sequence,
  together with evaluation, prefix-persistence, positive-semidefiniteness, and convex-hull APIs.

## Source correspondence

- Section 2.1 (`\label{subsec:algo}`, Eq. `\ref{eq:globmins}`, Eq. `\ref{eq:massfunc}`,
  Eq. `\ref{eq:expiter}`, Eq. `\ref{eq:variter}`) and Section 2.2 (Eq. `\ref{eq:finsupprt}`) of
  `arXiv:2304.12248v1`.

## Formalization Notes

- `IsMACAmbientMeasure` relaxes the unit-covariance condition `Cov(ν) = I` of Section 2.1 to
  scalar covariance `Cov(ν) = σ^2 I` (`σ > 0`), since `Cov(ν) = I` is incompatible with
  `ν (macBall d T) = 1` for `0 < T < 1 / 4` when `d ≥ 1`. See `README.md#formalization-notes`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix MatrixOrder RealInnerProductSpace Topology

namespace Papers.arxiv_2304_12248

section ObjectiveAndDomain

variable {d : ℕ}

/-- Exponential mass (penalty) function `g(ρ, x) = exp (-ρ * Q x)` associated with objective
`Q : EuclideanSpace ℝ (Fin d) → ℝ` and inverse-temperature parameter `ρ : ℝ`. -/
noncomputable def macPenalty (Q : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-(ρ * Q x))

/-- Definitional expansion of `macPenalty`. -/
lemma macPenalty_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    macPenalty Q ρ x = Real.exp (-(ρ * Q x)) :=
  rfl

/-- `macPenalty Q ρ x` is everywhere strictly positive. -/
theorem macPenalty_pos (Q : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    0 < macPenalty Q ρ x :=
  Real.exp_pos _

/-- `macPenalty Q ρ x ≤ 1` holds if and only if `0 ≤ ρ * Q x`. -/
@[simp, grind =]
lemma macPenalty_le_one_iff (Q : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    macPenalty Q ρ x ≤ 1 ↔ 0 ≤ ρ * Q x := by
  rw [macPenalty_def, Real.exp_le_one_iff, neg_nonpos]

/-- Set of global minimum points of `Q` over `D : Set (EuclideanSpace ℝ (Fin d))`. -/
def macGlobalMins (D : Set (EuclideanSpace ℝ (Fin d)))
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ D | ∀ y ∈ D, Q x ≤ Q y}

/-- Definitional expansion of `macGlobalMins`. -/
lemma macGlobalMins_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (Q : EuclideanSpace ℝ (Fin d) → ℝ) :
    macGlobalMins D Q = {x ∈ D | ∀ y ∈ D, Q x ≤ Q y} :=
  rfl

/-- Membership characterization of `macGlobalMins`. -/
@[simp, grind =]
lemma mem_macGlobalMins_iff {D : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ macGlobalMins D Q ↔ x ∈ D ∧ ∀ y ∈ D, Q x ≤ Q y :=
  Iff.rfl

/-- If `D` is nonempty and compact and `Q` is continuous on `D`, then `macGlobalMins D Q` is
nonempty. -/
theorem macGlobalMins_nonempty {D : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hD_ne : D.Nonempty) (hD_comp : IsCompact D)
    (hQ : ContinuousOn Q D) :
    (macGlobalMins D Q).Nonempty := by
  obtain ⟨x, hxD, hmin⟩ := hD_comp.exists_isMinOn hD_ne hQ
  exact ⟨x, mem_macGlobalMins_iff.mpr ⟨hxD, fun y hy ↦ hmin hy⟩⟩

/-- If `D` is compact and `Q` is continuous on `D`, then `macGlobalMins D Q` is compact. -/
theorem isCompact_macGlobalMins {D : Set (EuclideanSpace ℝ (Fin d))}
    {Q : EuclideanSpace ℝ (Fin d) → ℝ} (hD_comp : IsCompact D) (hQ : ContinuousOn Q D) :
    IsCompact (macGlobalMins D Q) := by
  have hclosed : IsClosed {x ∈ D | ∀ y ∈ D, Q x ≤ Q y} := by
    have heq : {x ∈ D | ∀ y ∈ D, Q x ≤ Q y} = D ∩ ⋂ y ∈ D, {x ∈ D | Q x ≤ Q y} := by
      ext x
      simp only [mem_sep_iff, mem_inter_iff, mem_iInter]
      exact ⟨fun ⟨hx, hy⟩ ↦ ⟨hx, fun y hyD ↦ ⟨hx, hy y hyD⟩⟩,
        fun ⟨hx, hy⟩ ↦ ⟨hx, fun y hyD ↦ (hy y hyD).2⟩⟩
    rw [heq]
    refine hD_comp.isClosed.inter (isClosed_biInter fun y _ ↦ ?_)
    exact hQ.preimage_isClosed_of_isClosed hD_comp.isClosed isClosed_Iic
  exact hD_comp.of_isClosed_subset hclosed fun _ hx ↦ hx.1

/-- Closed squared-norm ball `{x : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ 2 ≤ T}`. -/
def macBall (d : ℕ) (T : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ 2 ≤ T}

/-- Definitional expansion of `macBall`. -/
lemma macBall_def (d : ℕ) (T : ℝ) :
    macBall d T = {x : EuclideanSpace ℝ (Fin d) | ‖x‖ ^ 2 ≤ T} :=
  rfl

/-- Membership characterization of `macBall`. -/
@[simp, grind =]
lemma mem_macBall_iff {T : ℝ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ macBall d T ↔ ‖x‖ ^ 2 ≤ T :=
  Iff.rfl

/-- For `0 ≤ T`, `macBall d T` coincides with `Metric.closedBall 0 (Real.sqrt T)`. -/
theorem macBall_eq_closedBall (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    macBall d T = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) (Real.sqrt T) := by
  ext x
  simp only [mem_macBall_iff, Metric.mem_closedBall, dist_zero_right]
  exact ⟨fun h ↦ Real.le_sqrt_of_sq_le h, fun h ↦ (Real.le_sqrt (norm_nonneg x) hT).mp h⟩

/-- `macBall d T` is convex for every `T : ℝ`. -/
theorem convex_macBall (d : ℕ) (T : ℝ) : Convex ℝ (macBall d T) := by
  by_cases hT : 0 ≤ T
  · rw [macBall_eq_closedBall d hT]
    exact convex_closedBall 0 (Real.sqrt T)
  · have hempty : macBall d T = ∅ := by
      ext x
      simp only [mem_macBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hT) (sq_nonneg _)
    rw [hempty]
    exact convex_empty

/-- `macBall d T` is compact for every `T : ℝ`. -/
theorem isCompact_macBall (d : ℕ) (T : ℝ) : IsCompact (macBall d T) := by
  by_cases hT : 0 ≤ T
  · rw [macBall_eq_closedBall d hT]
    exact isCompact_closedBall 0 (Real.sqrt T)
  · have hempty : macBall d T = ∅ := by
      ext x
      simp only [mem_macBall_iff, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le (not_le.mp hT) (sq_nonneg _)
    rw [hempty]
    exact isCompact_empty

/-- Preimage domain `{x ∈ macBall d T | u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x ∈ D}`
appearing in the local-to-global optimality condition. -/
def macRestrictedSet (D : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    Set (EuclideanSpace ℝ (Fin d)) :=
  {x ∈ macBall d T | u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x ∈ D}

/-- Definitional expansion of `macRestrictedSet`. -/
lemma macRestrictedSet_def (D : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ) (T : ℝ) :
    macRestrictedSet D u₀ U₀ T =
      {x ∈ macBall d T | u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x ∈ D} :=
  rfl

/-- Membership characterization of `macRestrictedSet`. -/
@[simp, grind =]
lemma mem_macRestrictedSet_iff {D : Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : EuclideanSpace ℝ (Fin d)} {U₀ : Matrix (Fin d) (Fin d) ℝ} {T : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ macRestrictedSet D u₀ U₀ T ↔
      ‖x‖ ^ 2 ≤ T ∧ u₀ + Matrix.toEuclideanCLM (𝕜 := ℝ) U₀ x ∈ D :=
  Iff.rfl

end ObjectiveAndDomain

/-! ### Double sequences and MAC tuning schedules -/

section Schedules

/-- A double sequence `s : ℕ → ℕ → ℕ` is a valid MAC schedule generator when it is coordinatewise
non-decreasing and unbounded in both arguments. -/
structure IsMACDoubleSeq (s : ℕ → ℕ → ℕ) : Prop where
  /-- Coordinatewise monotonicity in both indices. -/
  mono : ∀ ⦃m₁ m₂ M₁ M₂ : ℕ⦄, m₁ ≤ m₂ → M₁ ≤ M₂ → s m₁ M₁ ≤ s m₂ M₂
  /-- Unboundedness in the first coordinate for every fixed second coordinate. -/
  unbounded_left : ∀ M K : ℕ, ∃ m : ℕ, K ≤ s m M
  /-- Unboundedness in the second coordinate for every fixed first coordinate. -/
  unbounded_right : ∀ m K : ℕ, ∃ M : ℕ, K ≤ s m M

/-- Unfolding characterization of `IsMACDoubleSeq`. -/
lemma isMACDoubleSeq_iff (s : ℕ → ℕ → ℕ) :
    IsMACDoubleSeq s ↔
      (∀ ⦃m₁ m₂ M₁ M₂ : ℕ⦄, m₁ ≤ m₂ → M₁ ≤ M₂ → s m₁ M₁ ≤ s m₂ M₂) ∧
      (∀ M K : ℕ, ∃ m : ℕ, K ≤ s m M) ∧
      (∀ m K : ℕ, ∃ M : ℕ, K ≤ s m M) :=
  ⟨fun h ↦ ⟨h.mono, h.unbounded_left, h.unbounded_right⟩,
   fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

/-- Addition `(m, M) ↦ m + M` is a canonical `IsMACDoubleSeq`. -/
theorem isMACDoubleSeq_add : IsMACDoubleSeq (fun m M : ℕ ↦ m + M) :=
  ⟨fun _ _ _ _ hm hM ↦ Nat.add_le_add hm hM,
   fun _ K ↦ ⟨K, Nat.le_add_right K _⟩,
   fun _ K ↦ ⟨K, Nat.le_add_left K _⟩⟩

/-- Combined schedule conditions for MAC double sequences `α, γ : ℕ → ℕ → ℕ` and auxiliary
index map `β : ℕ → ℕ`. -/
structure IsMACSchedule (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ) : Prop where
  /-- `α` is coordinatewise monotone and unbounded. -/
  alpha_spec : IsMACDoubleSeq α
  /-- `γ` is coordinatewise monotone and unbounded. -/
  gamma_spec : IsMACDoubleSeq γ
  /-- Initial sample count vanishes at `(0, 0)`. -/
  alpha_zero : α 0 0 = 0
  /-- `β` is non-decreasing. -/
  beta_mono : Monotone β
  /-- Initial auxiliary index vanishes at `0`. -/
  beta_zero : β 0 = 0

/-- Unfolding characterization of `IsMACSchedule`. -/
lemma isMACSchedule_iff (α γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ) :
    IsMACSchedule α γ β ↔
      IsMACDoubleSeq α ∧ IsMACDoubleSeq γ ∧ α 0 0 = 0 ∧ Monotone β ∧ β 0 = 0 :=
  ⟨fun h ↦ ⟨h.alpha_spec, h.gamma_spec, h.alpha_zero, h.beta_mono, h.beta_zero⟩,
   fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦ ⟨h₁, h₂, h₃, h₄, h₅⟩⟩

/-- Base sample-size sequence `α̃ₙ = α n (β n)`. -/
def macAlphaSeq (α : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (n : ℕ) : ℕ :=
  α n (β n)

/-- Base inverse-temperature sequence `γ̃ₙ = γ n (β n)`. -/
def macGammaSeq (γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (n : ℕ) : ℕ :=
  γ n (β n)

/-- Scaled sample-size sequence `αₙ = N * α n (β n)`. -/
def macAlpha (α : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (N n : ℕ) : ℕ :=
  N * α n (β n)

/-- Scaled inverse-temperature sequence `γₙ = g * (γ n (β n) : ℝ)`. -/
noncomputable def macGamma (γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (g : ℝ) (n : ℕ) : ℝ :=
  g * (γ n (β n) : ℝ)

/-- Definitional evaluation of `macAlphaSeq`. -/
@[simp, grind =]
lemma macAlphaSeq_apply (α : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (n : ℕ) :
    macAlphaSeq α β n = α n (β n) :=
  rfl

/-- Definitional evaluation of `macGammaSeq`. -/
@[simp, grind =]
lemma macGammaSeq_apply (γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (n : ℕ) :
    macGammaSeq γ β n = γ n (β n) :=
  rfl

/-- Definitional evaluation of `macAlpha`. -/
@[simp, grind =]
lemma macAlpha_apply (α : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (N n : ℕ) :
    macAlpha α β N n = N * α n (β n) :=
  rfl

/-- Definitional evaluation of `macGamma`. -/
@[simp, grind =]
lemma macGamma_apply (γ : ℕ → ℕ → ℕ) (β : ℕ → ℕ) (g : ℝ) (n : ℕ) :
    macGamma γ β g n = g * (γ n (β n) : ℝ) :=
  rfl

/-- Under `IsMACSchedule α γ β`, `macAlpha α β N 0 = 0`. -/
theorem macAlpha_zero_step {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ}
    (h : IsMACSchedule α γ β) (N : ℕ) :
    macAlpha α β N 0 = 0 := by
  simp [h.beta_zero, h.alpha_zero]

/-- Under `IsMACSchedule α γ β`, `macAlpha α β N` is monotone in the step index. -/
theorem macAlpha_mono {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ}
    (h : IsMACSchedule α γ β) (N : ℕ) :
    Monotone (macAlpha α β N) := fun _ _ hmn ↦
  Nat.mul_le_mul_left N (h.alpha_spec.mono hmn (h.beta_mono hmn))

/-- Under `IsMACSchedule α γ β` and `0 ≤ g`, `macGamma γ β g` is monotone in the step index. -/
theorem macGamma_mono {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ}
    (h : IsMACSchedule α γ β) {g : ℝ} (hg : 0 ≤ g) :
    Monotone (macGamma γ β g) := fun _ _ hmn ↦
  mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (h.gamma_spec.mono hmn (h.beta_mono hmn))) hg

/-- Under `IsMACSchedule α γ β`, if `0 < N`, `0 < α 1 (β 1)`, and `1 ≤ n`, then
`0 < macAlpha α β N n`. -/
theorem macAlpha_pos {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ}
    (h : IsMACSchedule α γ β) {N n : ℕ} (hN : 0 < N) (hα1 : 0 < α 1 (β 1)) (hn : 1 ≤ n) :
    0 < macAlpha α β N n :=
  Nat.mul_pos hN (hα1.trans_le (h.alpha_spec.mono hn (h.beta_mono hn)))

/-- Under `IsMACSchedule α γ β`, if `0 < g`, `0 < γ 1 (β 1)`, and `1 ≤ n`, then
`0 < macGamma γ β g n`. -/
theorem macGamma_pos {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ}
    (h : IsMACSchedule α γ β) {g : ℝ} {n : ℕ} (hg : 0 < g) (hγ1 : 0 < γ 1 (β 1))
    (hn : 1 ≤ n) :
    0 < macGamma γ β g n := by
  have hle : (1 : ℝ) ≤ (γ n (β n) : ℝ) := by
    exact_mod_cast (hγ1.trans_le (h.gamma_spec.mono hn (h.beta_mono hn)))
  rw [macGamma_apply]
  exact mul_pos hg (zero_lt_one.trans_le hle)

/-- Under `IsMACSchedule α γ β`, `macGammaSeq γ β` diverges to `+∞`. -/
theorem tendsto_macGammaSeq {α γ : ℕ → ℕ → ℕ} {β : ℕ → ℕ}
    (h : IsMACSchedule α γ β) :
    Tendsto (macGammaSeq γ β) atTop atTop := by
  refine tendsto_atTop_atTop.mpr fun K ↦ ?_
  obtain ⟨m, hm⟩ := h.gamma_spec.unbounded_left (β 0) K
  exact ⟨m, fun n hn ↦ hm.trans (h.gamma_spec.mono hn (h.beta_mono (Nat.zero_le n)))⟩

end Schedules

/-! ### Ambient distributions and canonical uniform-ball instantiation -/

section AmbientDistribution

/-- Centered, scalar-covariance ambient probability distribution supported on `macBall d T`:
`ν` is a probability measure on `EuclideanSpace ℝ (Fin d)` assigning full mass to `macBall d T`,
with zero Bochner mean and scalar covariance matrix `σ ^ 2 • 1` (`σ > 0`). -/
structure IsMACAmbientMeasure {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    Prop where
  /-- `ν` is a probability measure. -/
  isProbabilityMeasure : IsProbabilityMeasure ν
  /-- `ν` assigns probability `1` to `{x | ‖x‖ ^ 2 ≤ T}`. -/
  measure_macBall : ν (macBall d T) = 1
  /-- `ν` has zero mean. -/
  integral_id : ∫ x, x ∂ν = 0
  /-- `ν` has positive scalar covariance `σ ^ 2 • 1`. -/
  exists_scalar_cov : ∃ σ : ℝ, 0 < σ ∧
    TauCeti.covMatrix ν = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Unfolding characterization of `IsMACAmbientMeasure`. -/
lemma isMACAmbientMeasure_iff {d : ℕ} (ν : Measure (EuclideanSpace ℝ (Fin d))) (T : ℝ) :
    IsMACAmbientMeasure ν T ↔
      IsProbabilityMeasure ν ∧
      ν (macBall d T) = 1 ∧
      ∫ x, x ∂ν = 0 ∧
      ∃ σ : ℝ, 0 < σ ∧ TauCeti.covMatrix ν = (σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  ⟨fun h ↦ ⟨h.isProbabilityMeasure, h.measure_macBall, h.integral_id, h.exists_scalar_cov⟩,
   fun ⟨h₁, h₂, h₃, h₄⟩ ↦ ⟨h₁, h₂, h₃, h₄⟩⟩

/-- Uniform probability measure on the open Euclidean ball `Metric.ball 0 r` of radius `r > 0`
in `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def uniformOnBallMeasure (d : ℕ) (r : ℝ) : Measure (EuclideanSpace ℝ (Fin d)) :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ •
    volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)

/-- Definitional expansion of `uniformOnBallMeasure`. -/
lemma uniformOnBallMeasure_def (d : ℕ) (r : ℝ) :
    uniformOnBallMeasure d r =
      (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ •
        volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
  rfl

/-- For `0 < r`, `uniformOnBallMeasure d r` is a probability measure on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isProbabilityMeasure_uniformOnBallMeasure (d : ℕ) {r : ℝ} (hr : 0 < r) :
    IsProbabilityMeasure (uniformOnBallMeasure d r) := by
  refine ⟨?_⟩
  have hpos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) :=
    Metric.measure_ball_pos volume 0 hr
  have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).measure_lt_top
  rw [uniformOnBallMeasure_def, smul_apply, smul_eq_mul,
    Measure.restrict_apply MeasurableSet.univ, Set.univ_inter]
  exact ENNReal.inv_mul_cancel hpos.ne' htop.ne

/-- For `0 < r`, the topological support of `uniformOnBallMeasure d r` is the closed Euclidean ball
`Metric.closedBall 0 r`. -/
theorem support_uniformOnBallMeasure (d : ℕ) {r : ℝ} (hr : 0 < r) :
    (uniformOnBallMeasure d r).support = Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) r := by
  have htop : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤ :=
    (measure_mono Metric.ball_subset_closedBall).trans_lt
      (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).measure_lt_top
  have hinv_ne : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r))⁻¹ ≠ 0 :=
    ENNReal.inv_ne_zero.mpr htop.ne
  rw [uniformOnBallMeasure_def, Measure.support_smul_measure _ _ hinv_ne,
    Measure.support_restrict_of_isOpen _ Metric.isOpen_ball, closure_ball 0 hr.ne']

/-- In positive dimension `d ≥ 1`, `uniformOnBallMeasure d r` (`0 < r`) satisfies
`IsMACAmbientMeasure (uniformOnBallMeasure d r) (r ^ 2)`. -/
theorem isMACAmbientMeasure_uniformOnBallMeasure (d : ℕ) [NeZero d] {r : ℝ} (hr : 0 < r) :
    IsMACAmbientMeasure (uniformOnBallMeasure d r) (r ^ 2) := by
  classical
  let μ := uniformOnBallMeasure d r
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformOnBallMeasure d hr
  have : IsProbabilityMeasure μ := hprob
  have hmeas : MeasurableSet (macBall d (r ^ 2)) := by
    rw [macBall_eq_closedBall d (sq_nonneg r)]
    exact measurableSet_closedBall
  have hnull : μ (macBall d (r ^ 2))ᶜ = 0 := by
    refine measure_mono_null (μ := μ)
      (t := (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)ᶜ) ?_ ?_
    · intro x hx
      simp only [Set.mem_compl_iff, mem_macBall_iff, not_le, Metric.mem_ball,
        dist_zero_right] at hx ⊢
      by_contra hlt
      exact absurd (pow_le_pow_left₀ (norm_nonneg x) hlt.le 2) (not_le.mpr hx)
    · dsimp only [μ]
      rw [uniformOnBallMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet.compl,
        Set.compl_inter_self, measure_empty, mul_zero]
  have hball_meas : μ (macBall d (r ^ 2)) = 1 := by
    rw [← compl_compl (macBall d (r ^ 2)), measure_compl hmeas.compl (measure_ne_top μ _),
      hnull, tsub_zero]
    exact hprob.measure_univ
  have hIso : ∀ f : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d),
      μ.map f = μ := by
    intro f
    have hf_mp : MeasurePreserving f volume volume := f.measurePreserving
    have hpre : f ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r =
        Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      ext x
      simp [Metric.mem_ball, dist_zero_right]
    dsimp only [μ]
    rw [uniformOnBallMeasure_def, Measure.map_smul]
    · conv_lhs =>
        arg 2
        arg 2
        rw [← hpre]
      rw [(hf_mp.restrict_preimage_emb f.toHomeomorph.measurableEmbedding
        (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r)).map_eq]
    · exact f.continuous.measurable.aemeasurable
  have hint_zero : ∫ x, x ∂μ = 0 := by
    have hneg_map : μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ -x) = μ :=
      hIso (LinearIsometryEquiv.neg ℝ)
    have hneg_int : ∫ x, x ∂μ = - ∫ x, x ∂μ := by
      calc
        ∫ x, x ∂μ = ∫ x, x ∂(μ.map (fun x : EuclideanSpace ℝ (Fin d) ↦ -x)) := by
            rw [hneg_map]
        _ = ∫ x, -x ∂μ :=
            integral_map measurable_neg.aemeasurable aestronglyMeasurable_id
        _ = - ∫ x, x ∂μ := integral_neg _
    have htwo : (2 : ℝ) • ∫ x, x ∂μ = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg_int
    exact (smul_eq_zero.mp htwo).resolve_left two_ne_zero
  have hmem2 : MemLp id 2 μ := by
    refine MemLp.of_bound aestronglyMeasurable_id r ?_
    have hae : ∀ᵐ x ∂μ, x ∈ macBall d (r ^ 2) := ae_iff.mpr hnull
    filter_upwards [hae] with x hx
    rw [mem_macBall_iff] at hx
    change ‖x‖ ≤ r
    simpa only [Real.sqrt_sq (norm_nonneg x), Real.sqrt_sq hr.le] using Real.sqrt_le_sqrt hx
  have hcov_bilin := TauCeti.covarianceBilin_eq_smul_innerSL hIso
  have hnorm2_pos : 0 < ∫ x, ‖x‖ ^ 2 ∂μ := by
    set e : EuclideanSpace ℝ (Fin d) := (3 * r / 4) • PiLp.single 2 ⟨0, NeZero.pos d⟩ (1 : ℝ)
    have he_norm : ‖e‖ = 3 * r / 4 := by
      simp only [e, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      exact abs_of_pos (by positivity)
    have hsub : Metric.ball e (r / 4) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r := by
      intro x hx
      rw [Metric.mem_ball, dist_zero_right]
      have htri : ‖x‖ ≤ ‖x - e‖ + ‖e‖ := by
        simpa only [sub_add_cancel] using norm_add_le (x - e) e
      rw [Metric.mem_ball, dist_eq_norm] at hx
      linarith
    have hlower_on : ∀ x ∈ Metric.ball e (r / 4), (r / 2) ^ 2 ≤ ‖x‖ ^ 2 := by
      intro x hx
      rw [Metric.mem_ball, dist_eq_norm] at hx
      have hrev : ‖e‖ - ‖x - e‖ ≤ ‖x‖ := by
        have h := norm_add_le x (e - x)
        rw [add_sub_cancel, norm_sub_rev e x] at h
        linarith
      have hrx : r / 2 ≤ ‖x‖ := by linarith
      exact sq_le_sq' (by linarith) hrx
    have hpos_vol : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) (Metric.ball e (r / 4)) :=
      Metric.measure_ball_pos volume e (by positivity)
    have htop_vol :
        (volume : Measure (EuclideanSpace ℝ (Fin d)))
          (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) r) < ⊤ :=
      (measure_mono Metric.ball_subset_closedBall).trans_lt
        (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) r).measure_lt_top
    have hμ_sub_pos : 0 < μ.real (Metric.ball e (r / 4)) := by
      dsimp only [μ]
      rw [Measure.real, uniformOnBallMeasure_def, smul_apply, smul_eq_mul,
        Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        Set.inter_eq_self_of_subset_left hsub]
      exact ENNReal.toReal_pos
        (mul_ne_zero (ENNReal.inv_ne_zero.mpr htop_vol.ne) hpos_vol.ne')
        (ENNReal.mul_lt_top
          (ENNReal.inv_lt_top.mpr
            (Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin d))) 0 hr))
          (lt_of_le_of_lt (measure_mono hsub) htop_vol)).ne
    have hint_sq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ :=
      (memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id).1 hmem2
    have hset_le : (r / 2) ^ 2 * μ.real (Metric.ball e (r / 4)) ≤
        ∫ x in Metric.ball e (r / 4), ‖x‖ ^ 2 ∂μ := by
      calc
        (r / 2) ^ 2 * μ.real (Metric.ball e (r / 4))
          = ∫ _ in Metric.ball e (r / 4), (r / 2) ^ 2 ∂μ := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ x in Metric.ball e (r / 4), ‖x‖ ^ 2 ∂μ :=
              setIntegral_mono_on (integrableOn_const (measure_ne_top μ _))
                hint_sq.integrableOn Metric.isOpen_ball.measurableSet hlower_on
    have htot_le : ∫ x in Metric.ball e (r / 4), ‖x‖ ^ 2 ∂μ ≤ ∫ x, ‖x‖ ^ 2 ∂μ :=
      setIntegral_le_integral hint_sq (ae_of_all μ fun _ ↦ sq_nonneg _)
    exact lt_of_lt_of_le (mul_pos (by positivity) hμ_sub_pos) (hset_le.trans htot_le)
  have hd_pos : (0 : ℝ) < Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [finrank_euclideanSpace_fin]
    exact Nat.cast_pos.mpr (NeZero.pos d)
  set σ : ℝ := Real.sqrt ((∫ x, ‖x‖ ^ 2 ∂μ) /
    (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ))
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (div_pos hnorm2_pos hd_pos)
  refine ⟨hprob, hball_meas, hint_zero, σ, hσ_pos, ?_⟩
  ext i j
  have h1 : covarianceBilin μ (PiLp.single 2 i (1 : ℝ)) (PiLp.single 2 j (1 : ℝ)) =
      (TauCeti.covMatrix μ) i j := by
    rw [TauCeti.covarianceBilin_eq_covMatrix μ hmem2]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toEuclideanLin,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, PiLp.single_apply]
    simp
  have h2 : covarianceBilin μ (PiLp.single 2 i (1 : ℝ)) (PiLp.single 2 j (1 : ℝ)) =
      ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j := by
    have hσ_sq : σ ^ 2 = (∫ x, ‖x‖ ^ 2 ∂μ) /
        (Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) :=
      Real.sq_sqrt (div_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) hd_pos.le)
    have hrhs : ((σ ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) i j =
        if i = j then σ ^ 2 else 0 := by
      simp [Matrix.smul_apply, Matrix.one_apply]
    rw [hrhs, hσ_sq, hcov_bilin, smul_apply, smul_apply, innerSL_apply_apply,
      smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp
    · have horth :
          ⟪(PiLp.single 2 i (1 : ℝ) : EuclideanSpace ℝ (Fin d)),
            (PiLp.single 2 j (1 : ℝ) : EuclideanSpace ℝ (Fin d))⟫ = 0 := by
        simp [PiLp.inner_apply, PiLp.single_apply, hij]
      rw [horth, mul_zero]
      simp [hij]
  exact h1.symm.trans h2

end AmbientDistribution

/-! ### Iterative MAC algorithm state and properties -/

section AlgorithmIterates

variable {d : ℕ}

/-- Single transition step of the MAC algorithm from step `n` to step `n + 1`: updates the
cumulative sample sequence on indices `α n ≤ i < α (n + 1)` using `uₙ + Uₙ ξᵢ`, then computes
the Gibbs–Boltzmann empirical mean `u_{n+1}` and covariance square root `U_{n+1}`. -/
noncomputable def macStep (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
      (ℕ → EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d)) :=
  let pNext : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
    if i < α n then st.2.2 i
    else st.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) st.2.1 (ξ i)
  let pFin : Fin (α (n + 1)) → EuclideanSpace ℝ (Fin d) := fun i ↦ pNext i
  (ConsensusBased.softminPoint Q (γ (n + 1)) pFin,
    WeightedCovariance.softmaxCovarianceSqrt Q (γ (n + 1)) pFin,
    pNext)

/-- Definitional expansion of `macStep`. -/
lemma macStep_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ)
    (st : EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ ×
      (ℕ → EuclideanSpace ℝ (Fin d))) :
    macStep Q α γ ξ n st =
      let pNext : ℕ → EuclideanSpace ℝ (Fin d) := fun i ↦
        if i < α n then st.2.2 i
        else st.1 + Matrix.toEuclideanCLM (𝕜 := ℝ) st.2.1 (ξ i)
      let pFin : Fin (α (n + 1)) → EuclideanSpace ℝ (Fin d) := fun i ↦ pNext i
      (ConsensusBased.softminPoint Q (γ (n + 1)) pFin,
        WeightedCovariance.softmaxCovarianceSqrt Q (γ (n + 1)) pFin,
        pNext) :=
  rfl

/-- Full trajectory `n ↦ (uₙ, Uₙ, pₙ)` of the MAC algorithm starting from `(u₀, U₀)`. -/
noncomputable def macState (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    ℕ → EuclideanSpace ℝ (Fin d) × Matrix (Fin d) (Fin d) ℝ × (ℕ → EuclideanSpace ℝ (Fin d))
  | 0 => (u₀, U₀, fun _ ↦ u₀)
  | n + 1 => macStep Q α γ ξ n (macState Q α γ u₀ U₀ ξ n)

/-- Initial state equals `(u₀, U₀, fun _ ↦ u₀)`. -/
@[simp]
lemma macState_zero (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    macState Q α γ u₀ U₀ ξ 0 = (u₀, U₀, fun _ ↦ u₀) :=
  rfl

/-- Recursive evaluation of `macState` at step `n + 1`. -/
lemma macState_succ (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macState Q α γ u₀ U₀ ξ (n + 1) = macStep Q α γ ξ n (macState Q α γ u₀ U₀ ξ n) :=
  rfl

/-- Empirical mean iterate `uₙ` of the MAC algorithm. -/
noncomputable def macMean (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : EuclideanSpace ℝ (Fin d) :=
  (macState Q α γ u₀ U₀ ξ n).1

/-- Empirical covariance square-root iterate `Uₙ` of the MAC algorithm. -/
noncomputable def macCovSqrt (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  (macState Q α γ u₀ U₀ ξ n).2.1

/-- Empirical covariance matrix `Uₙ^2` at positive step `n + 1`. -/
noncomputable def macCovMatrix (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  WeightedCovariance.softmaxCovariance Q (γ (n + 1))
    (fun i : Fin (α (n + 1)) ↦ (macState Q α γ u₀ U₀ ξ (n + 1)).2.2 i)

/-- Cumulative sample point sequence `pₙ : ℕ → EuclideanSpace ℝ (Fin d)` at step `n`. -/
noncomputable def macSamplePoints (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) : ℕ → EuclideanSpace ℝ (Fin d) :=
  (macState Q α γ u₀ U₀ ξ n).2.2

/-- Initial empirical mean equals `u₀`. -/
@[simp]
lemma macMean_zero (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    macMean Q α γ u₀ U₀ ξ 0 = u₀ :=
  rfl

/-- Initial covariance square root equals `U₀`. -/
@[simp]
lemma macCovSqrt_zero (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    macCovSqrt Q α γ u₀ U₀ ξ 0 = U₀ :=
  rfl

/-- Initial sample point sequence equals `fun _ ↦ u₀`. -/
@[simp]
lemma macSamplePoints_zero (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) :
    macSamplePoints Q α γ u₀ U₀ ξ 0 = fun _ ↦ u₀ :=
  rfl

/-- Recursive evaluation of `macSamplePoints` at step `n + 1`. -/
lemma macSamplePoints_succ (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n i : ℕ) :
    macSamplePoints Q α γ u₀ U₀ ξ (n + 1) i =
      if i < α n then macSamplePoints Q α γ u₀ U₀ ξ n i
      else macMean Q α γ u₀ U₀ ξ n +
        Matrix.toEuclideanCLM (𝕜 := ℝ) (macCovSqrt Q α γ u₀ U₀ ξ n) (ξ i) :=
  rfl

/-- Recursive evaluation of `macMean` at step `n + 1`. -/
lemma macMean_succ (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macMean Q α γ u₀ U₀ ξ (n + 1) =
      ConsensusBased.softminPoint Q (γ (n + 1))
        (fun i : Fin (α (n + 1)) ↦ macSamplePoints Q α γ u₀ U₀ ξ (n + 1) i) :=
  rfl

/-- Recursive evaluation of `macCovSqrt` at step `n + 1`. -/
lemma macCovSqrt_succ (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovSqrt Q α γ u₀ U₀ ξ (n + 1) =
      WeightedCovariance.softmaxCovarianceSqrt Q (γ (n + 1))
        (fun i : Fin (α (n + 1)) ↦ macSamplePoints Q α γ u₀ U₀ ξ (n + 1) i) :=
  rfl

/-- Definitional expansion of `macCovMatrix` in terms of `macSamplePoints`. -/
lemma macCovMatrix_def (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovMatrix Q α γ u₀ U₀ ξ n =
      WeightedCovariance.softmaxCovariance Q (γ (n + 1))
        (fun i : Fin (α (n + 1)) ↦ macSamplePoints Q α γ u₀ U₀ ξ (n + 1) i) :=
  rfl

/-- Sample points generated up to step `m` persist unchanged at all later steps `n ≥ m`
whenever `α` is monotone. -/
theorem macSamplePoints_eq_of_le (Q : EuclideanSpace ℝ (Fin d) → ℝ) {α : ℕ → ℕ}
    (hα : Monotone α) (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d))
    (U₀ : Matrix (Fin d) (Fin d) ℝ) (ξ : ℕ → EuclideanSpace ℝ (Fin d))
    {m n i : ℕ} (hmn : m ≤ n) (hi : i < α m) :
    macSamplePoints Q α γ u₀ U₀ ξ n i = macSamplePoints Q α γ u₀ U₀ ξ m i := by
  induction hmn with
  | refl => rfl
  | @step k hk ih =>
      rw [macSamplePoints_succ]
      split_ifs with hlt
      · exact ih
      · exact absurd (lt_of_lt_of_le hi (hα hk)) hlt

/-- Every positive-step covariance square root `macCovSqrt ... (n + 1)` is positive semidefinite. -/
theorem macCovSqrt_posSemidef (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    (macCovSqrt Q α γ u₀ U₀ ξ (n + 1)).PosSemidef := by
  rw [macCovSqrt_succ]
  exact WeightedCovariance.softmaxCovarianceSqrt_posSemidef _ _ _

/-- `macCovSqrt ... (n + 1)` factors `macCovMatrix ... n` as `U * Uᵀ`. -/
theorem macCovSqrt_mul_transpose_self (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ) (γ : ℕ → ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) :
    macCovSqrt Q α γ u₀ U₀ ξ (n + 1) * (macCovSqrt Q α γ u₀ U₀ ξ (n + 1))ᵀ =
      macCovMatrix Q α γ u₀ U₀ ξ n := by
  rw [macCovSqrt_succ, macCovMatrix_def]
  exact WeightedCovariance.softmaxCovarianceSqrt_mul_transpose_self _ _ _

/-- If `0 < α (n + 1)` and all sample points `macSamplePoints ... (n + 1) i` (`i < α (n + 1)`)
belong to a convex set `D`, then `macMean ... (n + 1) ∈ D`. -/
theorem macMean_mem_convex_of_samplePoints (Q : EuclideanSpace ℝ (Fin d) → ℝ) (α : ℕ → ℕ)
    (γ : ℕ → ℝ) (u₀ : EuclideanSpace ℝ (Fin d)) (U₀ : Matrix (Fin d) (Fin d) ℝ)
    (ξ : ℕ → EuclideanSpace ℝ (Fin d)) (n : ℕ) [NeZero (α (n + 1))]
    {D : Set (EuclideanSpace ℝ (Fin d))} (hD : Convex ℝ D)
    (hp : ∀ i : Fin (α (n + 1)), macSamplePoints Q α γ u₀ U₀ ξ (n + 1) i ∈ D) :
    macMean Q α γ u₀ U₀ ξ (n + 1) ∈ D := by
  rw [macMean_succ]
  exact convexHull_min (Set.range_subset_iff.mpr hp) hD
    (ConsensusBased.softminPoint_mem_convexHull _ _ _)

end AlgorithmIterates

end Papers.arxiv_2304_12248
