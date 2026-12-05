module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Petr A. Borodin, Eva Kopecká, "Convergence
   of remote projections onto convex sets", arXiv:2312.17574, https://arxiv.org/abs/2312.17574.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.FixedPoint.BaillonBruckReich
public import PaperLib.Analysis.InnerProductSpace.WeakGreedy
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import TauCeti.Topology.Algebra.Module.WeakSpace

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import TauCeti.Analysis.InnerProductSpace.Projection.Completeness
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Core Definitions and Shared Infrastructure for Remote Projections

This module defines the fundamental notions from Borodin and Kopecká (*Convergence of remote
projections onto convex sets*, `arXiv:2312.17574`): sequences of remote projections onto families
of closed convex sets in a real Hilbert space, Temlyakov's condition `(T)`, quasi-symmetry and
uniform quasi-symmetry (Definition 1), weak internal points (Definition 2), quasi-periodic index
sequences, and weak convergence / partial weak limits. It also establishes core shared properties
of metric projections, weak sequential compactness in real Hilbert spaces, implications surrounding
condition `(T)`, the quasi-periodic weakness-parameter extraction lemma, and Remark 1
(`\label{WGA}`) relating remote projections onto closed linear subspaces to the Weak Greedy
Algorithm.

## Main declarations

* `Papers.«arxiv-2312.17574».IsRemoteProjectionSeq`, `HasAttainedMaxDist`
* `Papers.«arxiv-2312.17574».SatisfiesConditionT`
* `Papers.«arxiv-2312.17574».IsQuasiSymmetric`, `IsQuasiSymmetricAt`,
  `IsUniformlyQuasiSymmetric`, `IsUniformlyQuasiSymmetricAt`
* `Papers.«arxiv-2312.17574».IsWeakInternalPoint`
* `Papers.«arxiv-2312.17574».IsQuasiPeriodic`
* `Papers.«arxiv-2312.17574».TendstoWeakly`, `HasPartialWeakLimit`
* `Papers.«arxiv-2312.17574».remark_WGA_isHilbertDictionary`,
  `Papers.«arxiv-2312.17574».remark_WGA_remoteProjection_to_weakGreedy`
* `Papers.«arxiv-2312.17574».exists_remoteProjection_params_of_quasiPeriodic`
-/

public section
noncomputable section

namespace Papers.arxiv_2312_17574

open Filter Set
open scoped InnerProductSpace Topology

/-! ### 1. Core Definitions -/

/-- A sequence `(x, α)` is a sequence of remote projections onto the family `C : Ω → Set H`
with weakness parameters `t : ℕ → ℝ` and starting element `x₀ : H` (equation `(rem)`). -/
def IsRemoteProjectionSeq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} (C : Ω → Set H) (t : ℕ → ℝ) (x₀ : H)
    (x : ℕ → H) (α : ℕ → Ω) : Prop :=
  x 0 = x₀ ∧ ∀ n : ℕ,
    x (n + 1) = convexProjection (C (α n)) (x n) ∧
    t n * (⨆ β : Ω, Metric.infDist (x n) (C β)) ≤ Metric.infDist (x n) (C (α n))

theorem isRemoteProjectionSeq_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} (C : Ω → Set H) (t : ℕ → ℝ) (x₀ : H)
    (x : ℕ → H) (α : ℕ → Ω) :
    IsRemoteProjectionSeq C t x₀ x α =
      (x 0 = x₀ ∧ ∀ n : ℕ,
        x (n + 1) = convexProjection (C (α n)) (x n) ∧
        t n * (⨆ β : Ω, Metric.infDist (x n) (C β)) ≤ Metric.infDist (x n) (C (α n))) := by
  rfl

@[simp, grind =]
theorem isRemoteProjectionSeq_iff {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Ω : Type*} {C : Ω → Set H} {t : ℕ → ℝ} {x₀ : H}
    {x : ℕ → H} {α : ℕ → Ω} :
    IsRemoteProjectionSeq C t x₀ x α ↔
      x 0 = x₀ ∧ ∀ n : ℕ,
        x (n + 1) = convexProjection (C (α n)) (x n) ∧
        t n * (⨆ β : Ω, Metric.infDist (x n) (C β)) ≤ Metric.infDist (x n) (C (α n)) :=
  Iff.rfl

/-- The maximum distance `max_β dist(x, C_β)` is attained for every `x ∈ H`
(standing condition when `t_n = 1`, `main.tex:120`). -/
def HasAttainedMaxDist {H : Type*} [PseudoMetricSpace H] {Ω : Type*} (C : Ω → Set H) : Prop :=
  ∀ x : H, ∃ β : Ω, Metric.infDist x (C β) = ⨆ γ : Ω, Metric.infDist x (C γ)

theorem hasAttainedMaxDist_def {H : Type*} [PseudoMetricSpace H] {Ω : Type*} (C : Ω → Set H) :
    HasAttainedMaxDist C =
      (∀ x : H, ∃ β : Ω, Metric.infDist x (C β) = ⨆ γ : Ω, Metric.infDist x (C γ)) := by
  rfl

@[simp, grind =]
theorem hasAttainedMaxDist_iff {H : Type*} [PseudoMetricSpace H] {Ω : Type*} {C : Ω → Set H} :
    HasAttainedMaxDist C ↔
      ∀ x : H, ∃ β : Ω, Metric.infDist x (C β) = ⨆ γ : Ω, Metric.infDist x (C γ) :=
  Iff.rfl

/-- Temlyakov's condition `(T)` (`\label{teml_cond}`, `main.tex:148-150`): for every nonnegative
sequence `a ∈ ℓ₂`, `liminf_{m → ∞} (a_m / t_m) ∑_{ν=0}^m a_ν = 0`, where indices with `t_m = 0`
contribute `+∞` (i.e., `0 < t m` is required on the witnessing indices). -/
def SatisfiesConditionT (t : ℕ → ℝ) : Prop :=
  ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Summable (fun n ↦ a n ^ 2) →
    ∀ ε > 0, ∀ N : ℕ, ∃ m ≥ N,
      0 < t m ∧ (a m / t m) * (∑ ν ∈ Finset.range (m + 1), a ν) < ε

theorem satisfiesConditionT_def (t : ℕ → ℝ) :
    SatisfiesConditionT t =
      (∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Summable (fun n ↦ a n ^ 2) →
        ∀ ε > 0, ∀ N : ℕ, ∃ m ≥ N,
          0 < t m ∧ (a m / t m) * (∑ ν ∈ Finset.range (m + 1), a ν) < ε) := by
  rfl

@[simp, grind =]
theorem satisfiesConditionT_iff {t : ℕ → ℝ} :
    SatisfiesConditionT t ↔
      ∀ a : ℕ → ℝ, (∀ n, 0 ≤ a n) → Summable (fun n ↦ a n ^ 2) →
        ∀ ε > 0, ∀ N : ℕ, ∃ m ≥ N,
          0 < t m ∧ (a m / t m) * (∑ ν ∈ Finset.range (m + 1), a ν) < ε :=
  Iff.rfl

/-- A set `C` in a real normed space `X` is quasi-symmetric (with respect to the origin)
if `0 ∈ C` and for every `r > 0` there is `θ ∈ (0, 1]` such that `x ∈ C ∩ B(0, r)` implies
`-θ • x ∈ C` (Definition 1(i), `\label{quasym}`). -/
def IsQuasiSymmetric {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X) : Prop :=
  (0 : X) ∈ C ∧ ∀ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ x ∈ C ∩ Metric.closedBall 0 r, -θ • x ∈ C

theorem isQuasiSymmetric_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (C : Set X) :
    IsQuasiSymmetric C =
      ((0 : X) ∈ C ∧ ∀ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ x ∈ C ∩ Metric.closedBall 0 r, -θ • x ∈ C) := by
  rfl

@[simp, grind =]
theorem isQuasiSymmetric_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {C : Set X} :
    IsQuasiSymmetric C ↔
      (0 : X) ∈ C ∧ ∀ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ x ∈ C ∩ Metric.closedBall 0 r, -θ • x ∈ C :=
  Iff.rfl

/-- A set `C` is quasi-symmetric with respect to `a` if `C - a` is quasi-symmetric
(Definition 1, `main.tex:191`). -/
def IsQuasiSymmetricAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (a : X) : Prop :=
  IsQuasiSymmetric ((fun x ↦ x - a) '' C)

theorem isQuasiSymmetricAt_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (a : X) :
    IsQuasiSymmetricAt C a = IsQuasiSymmetric ((fun x ↦ x - a) '' C) := by
  rfl

@[simp, grind =]
theorem isQuasiSymmetricAt_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {a : X} :
    IsQuasiSymmetricAt C a ↔ IsQuasiSymmetric ((fun x ↦ x - a) '' C) :=
  Iff.rfl

/-- A family `{C_α}_{α ∈ Ω}` is uniformly quasi-symmetric (with respect to `0`) if `0 ∈ C_α` for
all `α` and `θ = θ(r) ∈ (0, 1]` can be chosen independently of `α` (Definition 1(ii)). -/
def IsUniformlyQuasiSymmetric {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Type*}
    (C : Ω → Set X) : Prop :=
  (∀ α, (0 : X) ∈ C α) ∧ ∀ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
    ∀ α, ∀ x ∈ C α ∩ Metric.closedBall 0 r, -θ • x ∈ C α

theorem isUniformlyQuasiSymmetric_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Type*} (C : Ω → Set X) :
    IsUniformlyQuasiSymmetric C =
      ((∀ α, (0 : X) ∈ C α) ∧ ∀ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ α, ∀ x ∈ C α ∩ Metric.closedBall 0 r, -θ • x ∈ C α) := by
  rfl

@[simp, grind =]
theorem isUniformlyQuasiSymmetric_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Type*} {C : Ω → Set X} :
    IsUniformlyQuasiSymmetric C ↔
      (∀ α, (0 : X) ∈ C α) ∧ ∀ r > 0, ∃ θ ∈ Set.Ioc (0 : ℝ) 1,
        ∀ α, ∀ x ∈ C α ∩ Metric.closedBall 0 r, -θ • x ∈ C α :=
  Iff.rfl

/-- A family `{C_α}` is uniformly quasi-symmetric with respect to `a` if `{C_α - a}` is uniformly
quasi-symmetric (Definition 1, `main.tex:192`). -/
def IsUniformlyQuasiSymmetricAt {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {Ω : Type*}
    (C : Ω → Set X) (a : X) : Prop :=
  IsUniformlyQuasiSymmetric (fun α ↦ (fun x ↦ x - a) '' C α)

theorem isUniformlyQuasiSymmetricAt_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Type*} (C : Ω → Set X) (a : X) :
    IsUniformlyQuasiSymmetricAt C a =
      IsUniformlyQuasiSymmetric (fun α ↦ (fun x ↦ x - a) '' C α) := by
  rfl

@[simp, grind =]
theorem isUniformlyQuasiSymmetricAt_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Ω : Type*} {C : Ω → Set X} {a : X} :
    IsUniformlyQuasiSymmetricAt C a ↔
      IsUniformlyQuasiSymmetric (fun α ↦ (fun x ↦ x - a) '' C α) :=
  Iff.rfl

/-- `a` is a weak internal point (WIP) of `C` if `a ∈ C` and for every `x ∈ C` there exists
`δ > 0` such that `a - δ • (x - a) ∈ C` (Definition 2, `\label{wip}`, `main.tex:382-388`). -/
def IsWeakInternalPoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (a : X) : Prop :=
  a ∈ C ∧ ∀ x ∈ C, ∃ δ : ℝ, 0 < δ ∧ a - δ • (x - a) ∈ C

theorem isWeakInternalPoint_def {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (C : Set X) (a : X) :
    IsWeakInternalPoint C a =
      (a ∈ C ∧ ∀ x ∈ C, ∃ δ : ℝ, 0 < δ ∧ a - δ • (x - a) ∈ C) := by
  rfl

@[simp, grind =]
theorem isWeakInternalPoint_iff {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {C : Set X} {a : X} :
    IsWeakInternalPoint C a ↔ a ∈ C ∧ ∀ x ∈ C, ∃ δ : ℝ, 0 < δ ∧ a - δ • (x - a) ∈ C :=
  Iff.rfl

/-- A sequence `α : ℕ → Fin K` is quasi-periodic if there exists `M > 0` such that every block
`[n, n + M)` contains every index `j : Fin K` (`main.tex:305-308`). -/
def IsQuasiPeriodic {K : ℕ} (α : ℕ → Fin K) : Prop :=
  ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ j : Fin K, ∃ k ∈ Finset.Ico n (n + M), α k = j

theorem isQuasiPeriodic_def {K : ℕ} (α : ℕ → Fin K) :
    IsQuasiPeriodic α =
      (∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ j : Fin K, ∃ k ∈ Finset.Ico n (n + M), α k = j) := by
  rfl

@[simp, grind =]
theorem isQuasiPeriodic_iff {K : ℕ} {α : ℕ → Fin K} :
    IsQuasiPeriodic α ↔
      ∃ M : ℕ, 0 < M ∧ ∀ n : ℕ, ∀ j : Fin K, ∃ k ∈ Finset.Ico n (n + M), α k = j :=
  Iff.rfl

/-- Weak convergence `x n ⇀ w` in a real normed space `H`. -/
def TendstoWeakly {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℕ → H) (w : H) : Prop :=
  Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H w))

theorem tendstoWeakly_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℕ → H) (w : H) :
    TendstoWeakly x w =
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H w)) := by
  rfl

@[simp, grind =]
theorem tendstoWeakly_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {w : H} :
    TendstoWeakly x w ↔
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H w)) :=
  Iff.rfl

/-- `w` is a partial weak limit (weak subsequential limit) of `x : ℕ → H`. -/
def HasPartialWeakLimit {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℕ → H) (w : H) : Prop :=
  ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoWeakly (x ∘ φ) w

theorem hasPartialWeakLimit_def {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (x : ℕ → H) (w : H) :
    HasPartialWeakLimit x w =
      (∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoWeakly (x ∘ φ) w) := by
  rfl

@[simp, grind =]
theorem hasPartialWeakLimit_iff {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {x : ℕ → H} {w : H} :
    HasPartialWeakLimit x w ↔ ∃ φ : ℕ → ℕ, StrictMono φ ∧ TendstoWeakly (x ∘ φ) w :=
  Iff.rfl

/-! ### 2. Metric Projection, Distance, and Translation Lemmas -/

section ProjectionLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- `Metric.infDist x K` equals `‖x - convexProjection K x‖` for nonempty closed convex `K`. -/
theorem infDist_eq_norm_sub_convexProjection {K : Set H}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (x : H) :
    Metric.infDist x K = ‖x - convexProjection K x‖ := by
  rw [convexProjection_norm_sub_eq_iInf hKne hKcl hKconv x, Metric.infDist_eq_iInf]
  congr 1; ext w; exact dist_eq_norm x (w : H)

/-- Metric projection onto a closed convex set is 1-Lipschitz (nonexpansive). -/
theorem convexProjection_norm_sub_le {K : Set H}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (x y : H) :
    ‖convexProjection K x - convexProjection K y‖ ≤ ‖x - y‖ := by
  set px := convexProjection K x
  set py := convexProjection K y
  have h1 : ⟪x - px, py - px⟫_ℝ ≤ 0 :=
    convexProjection_inner_le_zero hKne hKcl hKconv x (convexProjection_mem hKne hKcl hKconv y)
  have h2 : ⟪y - py, px - py⟫_ℝ ≤ 0 :=
    convexProjection_inner_le_zero hKne hKcl hKconv y (convexProjection_mem hKne hKcl hKconv x)
  have hsq : ‖px - py‖ ^ 2 ≤ ⟪x - y, px - py⟫_ℝ := by
    have hid : ⟪x - y, px - py⟫_ℝ - ‖px - py‖ ^ 2 =
        -(⟪x - px, py - px⟫_ℝ + ⟪y - py, px - py⟫_ℝ) := by
      have ha : x - y = (x - px) - (y - py) + (px - py) := by abel
      rw [ha, inner_add_left, inner_sub_left, real_inner_self_eq_norm_sq,
        show py - px = -(px - py) by abel, inner_neg_right]
      ring
    linarith
  have hcs : ⟪x - y, px - py⟫_ℝ ≤ ‖x - y‖ * ‖px - py‖ := real_inner_le_norm (x - y) (px - py)
  by_cases h0 : ‖px - py‖ = 0
  · rw [h0]; exact norm_nonneg _
  · have hpos : 0 < ‖px - py‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    nlinarith

/-- For any `w ∈ K`,
`‖convexProjection K x - w‖ ^ 2 + ‖x - convexProjection K x‖ ^ 2 ≤ ‖x - w‖ ^ 2`. -/
theorem norm_convexProjection_sub_sq_add_sq_le {K : Set H}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (x : H) {w : H} (hw : w ∈ K) :
    ‖convexProjection K x - w‖ ^ 2 + ‖x - convexProjection K x‖ ^ 2 ≤ ‖x - w‖ ^ 2 := by
  set p := convexProjection K x
  have hinner : ⟪x - p, w - p⟫_ℝ ≤ 0 := convexProjection_inner_le_zero hKne hKcl hKconv x hw
  have hdecomp : x - w = (x - p) + (p - w) := by abel
  rw [hdecomp, norm_add_sq_real]
  have hneg : ⟪x - p, p - w⟫_ℝ = -⟪x - p, w - p⟫_ℝ := by
    rw [show p - w = -(w - p) by abel, inner_neg_right]
  linarith

/-- For any `w ∈ K`, `‖convexProjection K x - w‖ ≤ ‖x - w‖`. -/
theorem norm_convexProjection_sub_le {K : Set H}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) (x : H) {w : H} (hw : w ∈ K) :
    ‖convexProjection K x - w‖ ≤ ‖x - w‖ := by
  have h := norm_convexProjection_sub_sq_add_sq_le hKne hKcl hKconv x hw
  nlinarith [norm_nonneg (convexProjection K x - w), norm_nonneg (x - w),
    sq_nonneg ‖x - convexProjection K x‖]

/-- If `x ∈ K`, then `convexProjection K x = x`. -/
theorem convexProjection_eq_self_of_mem {K : Set H}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K) {x : H} (hx : x ∈ K) :
    convexProjection K x = x := by
  rw [convexProjection_eq_iff_inner_le_zero hKne hKcl hKconv]
  exact ⟨hx, fun w _ ↦ by simp⟩

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- If `a ∈ ⋂ α, C α`, then `β ↦ Metric.infDist x (C β)` is bounded above by `‖x - a‖`. -/
theorem bddAbove_range_infDist_of_mem_iInter {Ω : Type*} {C : Ω → Set H} {a : H}
    (ha : a ∈ ⋂ β, C β) (x : H) :
    BddAbove (Set.range (fun β : Ω ↦ Metric.infDist x (C β))) := by
  refine ⟨‖x - a‖, ?_⟩
  rintro _ ⟨β, rfl⟩
  rw [← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (Set.mem_iInter.mp ha β)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- Shifting `K` by `-a` preserves `Metric.infDist`. -/
theorem infDist_image_sub (K : Set H) (a x : H) :
    Metric.infDist (x - a) ((fun w ↦ w - a) '' K) = Metric.infDist x K := by
  have h1 : (fun w ↦ w - a) '' K = (fun w ↦ (-a) + w) '' K := by
    ext z; simp [sub_eq_add_neg, add_comm]
  rw [h1, Metric.infDist_eq_iInf, Metric.infDist_eq_iInf]
  refine le_antisymm ?_ ?_
  · by_cases hK : K.Nonempty
    · have hne : ((fun w ↦ -a + w) '' K).Nonempty := hK.image _
      have : Nonempty K := hK.to_subtype
      have : Nonempty ((fun w ↦ -a + w) '' K) := hne.to_subtype
      refine le_ciInf fun y ↦ ?_
      refine ciInf_le_of_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩
        ⟨-a + y.1, ⟨y.1, y.2, rfl⟩⟩ ?_
      exact le_of_eq (by simp only [dist_eq_norm]; congr 1; abel)
    · rw [Set.not_nonempty_iff_eq_empty] at hK; subst hK; simp
  · by_cases hK : K.Nonempty
    · have hne : ((fun w ↦ -a + w) '' K).Nonempty := hK.image _
      have : Nonempty K := hK.to_subtype
      have : Nonempty ((fun w ↦ -a + w) '' K) := hne.to_subtype
      refine le_ciInf fun y ↦ ?_
      rcases y.2 with ⟨w, hw, hy⟩
      refine ciInf_le_of_le ⟨0, by rintro _ ⟨_, rfl⟩; exact dist_nonneg⟩ ⟨w, hw⟩ ?_
      exact le_of_eq (by rw [← hy]; simp only [dist_eq_norm]; congr 1; abel)
    · rw [Set.not_nonempty_iff_eq_empty] at hK; subst hK; simp

/-- Shifting a remote projection sequence by `-a` produces a remote projection sequence onto
the shifted family `{C_α - a}`. -/
theorem IsRemoteProjectionSeq.translate {Ω : Type*} {C : Ω → Set H} {t : ℕ → ℝ} {x₀ : H}
    {x : ℕ → H} {α : ℕ → Ω} (hrem : IsRemoteProjectionSeq C t x₀ x α)
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    (hne : ∀ β, (C β).Nonempty) (a : H) :
    IsRemoteProjectionSeq (fun β ↦ (fun w ↦ w - a) '' C β) t (x₀ - a)
      (fun n ↦ x n - a) α := by
  refine ⟨by simp [hrem.1], fun n ↦ ⟨?_, ?_⟩⟩
  · dsimp only
    have hsh : (fun w ↦ w - a) '' C (α n) = (fun w ↦ (-a) + w) '' C (α n) := by
      ext z; simp [sub_eq_add_neg, add_comm]
    rw [hsh, convexProjection_vadd (hne (α n)) (hclosed (α n)) (hconv (α n)) (-a) (x n - a)]
    have hsub : x n - a - -a = x n := by abel
    rw [hsub, (hrem.2 n).1]; abel
  · have hdist : ∀ β, Metric.infDist (x n - a) ((fun w ↦ w - a) '' C β) =
        Metric.infDist (x n) (C β) := fun β ↦ infDist_image_sub (C β) a (x n)
    simp only [hdist]
    exact (hrem.2 n).2

/-- Step energy inequality for a remote projection sequence relative to any common point `a`. -/
theorem IsRemoteProjectionSeq.norm_sub_sq_add_step_sq_le {Ω : Type*} {C : Ω → Set H}
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α)
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    {a : H} (ha : a ∈ ⋂ β, C β) (n : ℕ) :
    ‖x (n + 1) - a‖ ^ 2 + ‖x n - x (n + 1)‖ ^ 2 ≤ ‖x n - a‖ ^ 2 := by
  have haβ : a ∈ C (α n) := Set.mem_iInter.mp ha (α n)
  rw [(hrem.2 n).1]
  exact norm_convexProjection_sub_sq_add_sq_le ⟨a, haβ⟩ (hclosed (α n)) (hconv (α n)) (x n) haβ

/-- For any `a ∈ ⋂ β, C β`, `n ↦ ‖x n - a‖` is antitone. -/
theorem IsRemoteProjectionSeq.antitone_norm_sub {Ω : Type*} {C : Ω → Set H}
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α)
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    {a : H} (ha : a ∈ ⋂ β, C β) :
    Antitone (fun n ↦ ‖x n - a‖) :=
  antitone_nat_of_succ_le fun n ↦ by
    have h := hrem.norm_sub_sq_add_step_sq_le hclosed hconv ha n
    nlinarith [norm_nonneg (x (n + 1) - a), norm_nonneg (x n - a),
      sq_nonneg ‖x n - x (n + 1)‖]

/-- For any remote projection sequence onto sets with nonempty intersection, the squared step
lengths `‖x n - x (n + 1)‖ ^ 2` are summable (equation `(\ref{y_n})`). -/
theorem IsRemoteProjectionSeq.summable_step_norm_sq {Ω : Type*} {C : Ω → Set H}
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α)
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    {a : H} (ha : a ∈ ⋂ β, C β) :
    Summable (fun n ↦ ‖x n - x (n + 1)‖ ^ 2) := by
  refine summable_of_sum_range_le (c := ‖x₀ - a‖ ^ 2) (fun n ↦ sq_nonneg _) fun N ↦ ?_
  have htel : ∀ M : ℕ, ∑ n ∈ Finset.range M, ‖x n - x (n + 1)‖ ^ 2 ≤
      ‖x 0 - a‖ ^ 2 - ‖x M - a‖ ^ 2 := fun M ↦ by
    induction M with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ]
      have hstep := hrem.norm_sub_sq_add_step_sq_le hclosed hconv ha M
      linarith
  have hN := htel N
  rw [hrem.1] at hN
  linarith [sq_nonneg ‖x N - a‖]

/-- Step norm `‖x n - x (n + 1)‖` equals `Metric.infDist (x n) (C (α n))`. -/
theorem IsRemoteProjectionSeq.norm_step_eq_infDist {Ω : Type*} {C : Ω → Set H}
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq C t x₀ x α)
    (hclosed : ∀ β, IsClosed (C β)) (hconv : ∀ β, Convex ℝ (C β))
    (hne : ∀ β, (C β).Nonempty) (n : ℕ) :
    ‖x n - x (n + 1)‖ = Metric.infDist (x n) (C (α n)) := by
  rw [(hrem.2 n).1, infDist_eq_norm_sub_convexProjection (hne (α n)) (hclosed (α n)) (hconv (α n))]

end ProjectionLemmas

/-! ### 3. Weak Convergence & Weak Sequential Compactness in Real Hilbert Spaces -/

section WeakHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Weak convergence in a real Hilbert space is equivalent to convergence of all inner products. -/
theorem tendstoWeakly_iff_forall_inner {x : ℕ → H} {w : H} :
    TendstoWeakly x w ↔ ∀ y : H, Tendsto (fun n ↦ ⟪y, x n⟫_ℝ) atTop (𝓝 ⟪y, w⟫_ℝ) := by
  rw [tendstoWeakly_iff, TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto]
  constructor
  · intro h y
    simpa [InnerProductSpace.toDual_apply_apply] using h (InnerProductSpace.toDual ℝ H y)
  · intro h f
    have hf : ∀ z : H, f z = ⟪(InnerProductSpace.toDual ℝ H).symm f, z⟫_ℝ := fun z ↦
      (InnerProductSpace.toDual_symm_apply).symm
    simpa only [hf] using h ((InnerProductSpace.toDual ℝ H).symm f)

/-- Every real Hilbert space is reflexive: `inclusionInDoubleDual ℝ H` is surjective. -/
private theorem surjective_inclusionInDoubleDual_hilbert :
    Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
  intro Φ
  let e := InnerProductSpace.toDual ℝ H
  let ψ : StrongDual ℝ H := Φ.comp e.toContinuousLinearEquiv.toContinuousLinearMap
  refine ⟨e.symm ψ, ?_⟩
  ext f
  change f (e.symm ψ) = Φ f
  calc f (e.symm ψ) = ⟪e.symm f, e.symm ψ⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
    _ = ⟪e.symm ψ, e.symm f⟫_ℝ := real_inner_comm _ _
    _ = ψ (e.symm f) := InnerProductSpace.toDual_symm_apply
    _ = Φ (e (e.symm f)) := rfl
    _ = Φ f := by simp

/-- Every bounded sequence in a real Hilbert space has a weakly convergent subsequence. -/
theorem exists_subseq_tendstoWeakly_of_bdd {x : ℕ → H} {R : ℝ} (hbdd : ∀ n, ‖x n‖ ≤ R) :
    ∃ w : H, HasPartialWeakLimit x w := by
  have hcomp : IsCompact (closure (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R)) :=
    TauCeti.isCompact_closure_toWeakSpace_of_isBounded surjective_inclusionInDoubleDual_hilbert
      Metric.isBounded_closedBall
  obtain ⟨w, φ, hφ, hlim⟩ :=
    TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure hcomp (u := x) fun n ↦ by
      simpa [Metric.mem_closedBall, dist_zero_right] using hbdd n
  exact ⟨w, φ, hφ, hlim⟩

/-- If `x n ⇀ w` weakly and `Metric.infDist (x n) K → 0` for a closed convex set `K`,
then `w ∈ K`. -/
theorem mem_of_tendstoWeakly_of_tendsto_infDist_zero {K : Set H}
    (hKne : K.Nonempty) (hKcl : IsClosed K) (hKconv : Convex ℝ K)
    {x : ℕ → H} {w : H} (hw : TendstoWeakly x w)
    (hd : Tendsto (fun n ↦ Metric.infDist (x n) K) atTop (𝓝 0)) :
    w ∈ K := by
  set p := convexProjection K w
  have hp : p ∈ K := convexProjection_mem hKne hKcl hKconv w
  have hle : ∀ n : ℕ, ⟪w - p, convexProjection K (x n) - p⟫_ℝ ≤ 0 := fun n ↦
    convexProjection_inner_le_zero hKne hKcl hKconv w (convexProjection_mem hKne hKcl hKconv (x n))
  have hdiff_zero : Tendsto (fun n ↦ ‖x n - convexProjection K (x n)‖) atTop (𝓝 0) := by
    simpa only [← infDist_eq_norm_sub_convexProjection hKne hKcl hKconv] using hd
  have hinner_diff : Tendsto (fun n ↦ ⟪w - p, x n - convexProjection K (x n)⟫_ℝ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun n ↦ ?_)
      (by simpa using hdiff_zero.const_mul ‖w - p‖)
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm (w - p) (x n - convexProjection K (x n))
  have hinner_x : Tendsto (fun n ↦ ⟪w - p, x n - p⟫_ℝ) atTop (𝓝 ⟪w - p, w - p⟫_ℝ) := by
    have hx := tendstoWeakly_iff_forall_inner.mp hw (w - p)
    have hsub := hx.sub_const ⟪w - p, p⟫_ℝ
    simpa only [inner_sub_right] using hsub
  have hinner_proj :
      Tendsto (fun n ↦ ⟪w - p, convexProjection K (x n) - p⟫_ℝ) atTop (𝓝 ⟪w - p, w - p⟫_ℝ) := by
    have hsub := hinner_x.sub hinner_diff
    rw [sub_zero] at hsub
    refine hsub.congr fun n ↦ ?_
    rw [← inner_sub_right]
    congr 1; abel
  have hnonpos : ⟪w - p, w - p⟫_ℝ ≤ 0 := le_of_tendsto' hinner_proj hle
  have hnorm_sq : ‖w - p‖ ^ 2 ≤ 0 := by rwa [real_inner_self_eq_norm_sq] at hnonpos
  have hwp : w - p = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg (w - p)])
  have heq : w = p := sub_eq_zero.mp hwp
  rwa [heq]

/-- If a bounded sequence in a real Hilbert space has a unique partial weak limit `w`,
then the whole sequence converges weakly to `w`. -/
theorem tendstoWeakly_of_unique_partialWeakLimit {x : ℕ → H} {R : ℝ} (hbdd : ∀ n, ‖x n‖ ≤ R)
    {w : H} (huniq : ∀ v : H, HasPartialWeakLimit x v → v = w) :
    TendstoWeakly x w := by
  rw [tendstoWeakly_iff_forall_inner]
  intro y
  by_contra hnot
  rw [Metric.tendsto_atTop] at hnot
  push Not at hnot
  obtain ⟨ε, hε, hfreq⟩ := hnot
  have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ |⟪y, x n⟫_ℝ - ⟪y, w⟫_ℝ| := fun N ↦ by
    obtain ⟨n, hn, hdist⟩ := hfreq N
    exact ⟨n, hn, by simpa [Real.dist_eq] using hdist⟩
  choose f hf_ge hf_eps using hex
  let φ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hf_ge (φ k + 1))
  have hφ_eps : ∀ k, ε ≤ |⟪y, x (φ k)⟫_ℝ - ⟪y, w⟫_ℝ| := fun k ↦ by
    cases k with
    | zero => exact hf_eps 0
    | succ k => exact hf_eps (φ k + 1)
  obtain ⟨v, ψ, hψ_strict, hv_lim⟩ := exists_subseq_tendstoWeakly_of_bdd (x := x ∘ φ)
    (fun k ↦ hbdd (φ k))
  have hv_eq : v = w := huniq v ⟨φ ∘ ψ, hφ_strict.comp hψ_strict, hv_lim⟩
  subst hv_eq
  have hy_lim : Tendsto (fun k ↦ ⟪y, x (φ (ψ k))⟫_ℝ) atTop (𝓝 ⟪y, v⟫_ℝ) :=
    tendstoWeakly_iff_forall_inner.mp hv_lim y
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hy_lim) ε hε
  have hlt := hK K le_rfl
  rw [Real.dist_eq] at hlt
  linarith [hφ_eps (ψ K)]

end WeakHilbert

/-! ### 4. Properties of Condition (T) -/

/-- Condition `(T)` produces a strictly increasing witness subsequence along which `t (φ k) > 0`
and `(a (φ k) / t (φ k)) * ∑_{ν ≤ φ k} a ν → 0`. -/
theorem SatisfiesConditionT.exists_subseq {t : ℕ → ℝ} (ht : SatisfiesConditionT t)
    {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (ha2 : Summable (fun n ↦ a n ^ 2)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ k, 0 < t (φ k)) ∧
      Tendsto (fun k ↦ (a (φ k) / t (φ k)) * ∑ ν ∈ Finset.range (φ k + 1), a ν)
        atTop (𝓝 0) := by
  have hstep : ∀ k N : ℕ, ∃ m ≥ N,
      0 < t m ∧ (a m / t m) * ∑ ν ∈ Finset.range (m + 1), a ν < 1 / (k + 1 : ℝ) :=
    fun k N ↦ ht a ha0 ha2 (1 / (k + 1 : ℝ)) (by positivity) N
  choose f hf_ge hf_pos hf_lt using hstep
  let φ : ℕ → ℕ := Nat.rec (f 0 0) (fun k prev ↦ f (k + 1) (prev + 1))
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_lt_of_le (Nat.lt_succ_self (φ k)) (hf_ge (k + 1) (φ k + 1))
  have hφ_pos : ∀ k, 0 < t (φ k) := fun k ↦ by
    cases k with
    | zero => exact hf_pos 0 0
    | succ k => exact hf_pos (k + 1) (φ k + 1)
  have hφ_lt : ∀ k, (a (φ k) / t (φ k)) * ∑ ν ∈ Finset.range (φ k + 1), a ν <
      1 / (k + 1 : ℝ) := fun k ↦ by
    cases k with
    | zero => exact hf_lt 0 0
    | succ k => exact hf_lt (k + 1) (φ k + 1)
  refine ⟨φ, hφ_strict, hφ_pos, ?_⟩
  refine squeeze_zero (fun k ↦ ?_) (fun k ↦ (hφ_lt k).le)
    (tendsto_one_div_add_atTop_nhds_zero_nat)
  exact mul_nonneg (div_nonneg (ha0 _) (hφ_pos k).le) (Finset.sum_nonneg fun _ _ ↦ ha0 _)

/-- Condition `(T)` implies `∑ t_n^2 = ∞` (`main.tex:156,302`). -/
theorem SatisfiesConditionT.not_summable_sq {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n)
    (ht : SatisfiesConditionT t) : ¬ Summable (fun n ↦ t n ^ 2) := by
  intro hsum
  obtain ⟨m₀, _, hm₀_pos, _⟩ := ht t ht0 hsum 1 one_pos 0
  obtain ⟨m, hm_ge, hm_pos, hm_lt⟩ := ht t ht0 hsum (t m₀) hm₀_pos m₀
  have hdiv : t m / t m = 1 := div_self hm_pos.ne'
  rw [hdiv, one_mul] at hm_lt
  have hmem : m₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hm_ge)
  have hge : t m₀ ≤ ∑ ν ∈ Finset.range (m + 1), t ν :=
    Finset.single_le_sum (fun ν _ ↦ ht0 ν) hmem
  linarith

/-- Discrete Hardy inequality helper: for `a ≥ 0`, `∑_{m < M} a_m (∑_{ν ≤ m} a_ν) / (m + 1) ≤
2 ∑_{m < M} a_m^2`. -/
private lemma discrete_hardy_sum_le {a : ℕ → ℝ} (ha0 : ∀ n, 0 ≤ a n) (M : ℕ) :
    ∑ m ∈ Finset.range M, a m * ((∑ ν ∈ Finset.range (m + 1), a ν) / (m + 1 : ℝ)) ≤
      2 * ∑ m ∈ Finset.range M, a m ^ 2 := by
  let S : ℕ → ℝ := fun m ↦ (∑ ν ∈ Finset.range (m + 1), a ν) / (m + 1 : ℝ)
  have hS0 : ∀ m, 0 ≤ S m := fun m ↦
    div_nonneg (Finset.sum_nonneg fun _ _ ↦ ha0 _) (by positivity)
  have htel : ∀ N : ℕ, (N : ℝ) * (if h : 0 < N then S (N - 1) ^ 2 else 0) +
      ∑ m ∈ Finset.range N, S m ^ 2 ≤ 2 * ∑ m ∈ Finset.range N, a m * S m := fun N ↦ by
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel]
      cases k with
      | zero =>
        simp [S]; ring_nf; linarith [sq_nonneg (a 0)]
      | succ j =>
        simp only [Nat.succ_pos, ↓reduceDIte, Nat.add_sub_cancel] at ih
        have hrec : ((j + 2 : ℕ) : ℝ) * S (j + 1) - ((j + 1 : ℕ) : ℝ) * S j = a (j + 1) := by
          dsimp only [S]
          have h1 : ((j + 1 : ℕ) + 1 : ℝ) = ((j + 2 : ℕ) : ℝ) := by push_cast; ring
          have h2 : ((j : ℕ) + 1 : ℝ) = ((j + 1 : ℕ) : ℝ) := by push_cast; ring
          rw [h1, h2, mul_div_cancel₀ _ (by positivity), mul_div_cancel₀ _ (by positivity),
            Finset.sum_range_succ]; ring
        have hstep : ((j + 2 : ℕ) : ℝ) * S (j + 1) ^ 2 - ((j + 1 : ℕ) : ℝ) * S j ^ 2 +
            S (j + 1) ^ 2 ≤ 2 * (a (j + 1) * S (j + 1)) := by
          rw [← hrec]
          have hj1 : (0 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by positivity
          have hcast : ((j + 2 : ℕ) : ℝ) = ((j + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          nlinarith [sq_nonneg (S (j + 1) - S j), mul_nonneg hj1 (sq_nonneg (S (j + 1) - S j))]
        linarith
  have h1 : ∑ m ∈ Finset.range M, S m ^ 2 ≤ 2 * ∑ m ∈ Finset.range M, a m * S m := by
    have hM := htel M
    have hnn : 0 ≤ (M : ℝ) * (if h : 0 < M then S (M - 1) ^ 2 else 0) := by
      split_ifs <;> positivity
    linarith
  have hcs : (∑ m ∈ Finset.range M, a m * S m) ^ 2 ≤
      (∑ m ∈ Finset.range M, a m ^ 2) * (∑ m ∈ Finset.range M, S m ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.range M) a S
  have hsum_nn : 0 ≤ ∑ m ∈ Finset.range M, a m * S m :=
    Finset.sum_nonneg fun m _ ↦ mul_nonneg (ha0 m) (hS0 m)
  have ha_nn : 0 ≤ ∑ m ∈ Finset.range M, a m ^ 2 := Finset.sum_nonneg fun m _ ↦ sq_nonneg (a m)
  have hmul : (∑ m ∈ Finset.range M, a m * S m) ^ 2 ≤
      (2 * ∑ m ∈ Finset.range M, a m ^ 2) * (∑ m ∈ Finset.range M, a m * S m) := by
    nlinarith
  by_cases hzero : ∑ m ∈ Finset.range M, a m * S m = 0
  · rw [hzero]; linarith
  · have hpos : 0 < ∑ m ∈ Finset.range M, a m * S m :=
      lt_of_le_of_ne hsum_nn (Ne.symm hzero)
    nlinarith

/-- Divergence of `∑ t_m / (m + 1)` implies condition `(T)` (`main.tex:156,319`). -/
theorem SatisfiesConditionT.of_not_summable_div {t : ℕ → ℝ} (ht0 : ∀ n, 0 ≤ t n)
    (hdiv : ¬ Summable (fun m : ℕ ↦ t m / (m + 1 : ℝ))) :
    SatisfiesConditionT t := by
  intro a ha0 ha2
  by_contra hnot
  push Not at hnot
  obtain ⟨ε, hε, N, hN⟩ := hnot
  have hbound : ∀ m ≥ N, ε * (t m / (m + 1 : ℝ)) ≤
      a m * ((∑ ν ∈ Finset.range (m + 1), a ν) / (m + 1 : ℝ)) := fun m hm ↦ by
    by_cases htm : 0 < t m
    · have hge := hN m hm htm
      have hmul : ε * t m ≤ a m * ∑ ν ∈ Finset.range (m + 1), a ν := by
        rw [div_mul_eq_mul_div, le_div_iff₀ htm] at hge
        linarith
      have hdiv_le := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ (m + 1 : ℝ))
      simpa only [mul_div_assoc] using hdiv_le
    · have htzero : t m = 0 := le_antisymm (not_lt.mp htm) (ht0 m)
      rw [htzero, zero_div, mul_zero]
      exact mul_nonneg (ha0 m) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ ha0 _) (by positivity))
  have hsum_rhs : Summable (fun m ↦ a m * ((∑ ν ∈ Finset.range (m + 1), a ν) / (m + 1 : ℝ))) := by
    refine summable_of_sum_range_le (c := 2 * ∑' m, a m ^ 2)
      (fun m ↦ mul_nonneg (ha0 m) (div_nonneg (Finset.sum_nonneg fun _ _ ↦ ha0 _) (by positivity)))
      fun M ↦ ?_
    exact (discrete_hardy_sum_le ha0 M).trans
      (mul_le_mul_of_nonneg_left (ha2.sum_le_tsum _ fun _ _ ↦ sq_nonneg _) zero_le_two)
  have hsum_tail : Summable (fun k ↦ t (k + N) / ((k + N : ℕ) + 1 : ℝ)) := by
    have h1 : Summable (fun k ↦ ε * (t (k + N) / ((k + N : ℕ) + 1 : ℝ))) :=
      Summable.of_nonneg_of_le (fun k ↦ by positivity [ht0 (k + N)])
        (fun k ↦ hbound (k + N) (Nat.le_add_left N k))
        ((summable_nat_add_iff N).mpr hsum_rhs)
    exact (h1.mul_left ε⁻¹).congr fun k ↦ by field_simp [hε.ne']
  exact hdiv ((summable_nat_add_iff N).mp hsum_tail)

/-! ### 5. Quasi-Periodic Weakness Parameter Extraction (Shared by Corollaries 1.1 and 2.1) -/

/-- Given finitely many closed convex sets `C_0, ..., C_{K-1}` with nonempty intersection and a
quasi-periodic index sequence `α` of period `M`, the consecutive projection sequence
`x_{n+1} = P_{α(n)} x_n` is a remote projection sequence with weakness parameters `t_n ∈ [0, 1]`
such that every window `[n, n + M)` contains an index `k` with `t_k ≥ 1 / (6 * M)`
(`main.tex:321-348,613-620`). -/
theorem exists_remoteProjection_params_of_quasiPeriodic
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : ℕ} (hK : 0 < K) {C : Fin K → Set H}
    (hclosed : ∀ j, IsClosed (C j)) (hconv : ∀ j, Convex ℝ (C j))
    (hinter : (⋂ j, C j).Nonempty)
    {α : ℕ → Fin K} (hqp : IsQuasiPeriodic α)
    (x₀ : H) (x : ℕ → H) (hx0 : x 0 = x₀)
    (hxrec : ∀ n, x (n + 1) = convexProjection (C (α n)) (x n)) :
    ∃ (t : ℕ → ℝ) (M : ℕ), 0 < M ∧
      (∀ n, t n ∈ Set.Icc (0 : ℝ) 1) ∧
      IsRemoteProjectionSeq C t x₀ x α ∧
      ∀ n : ℕ, ∃ k ∈ Finset.Ico n (n + M), (1 : ℝ) / (6 * M) ≤ t k := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  obtain ⟨M, hM, hMcov⟩ := hqp
  obtain ⟨a, ha⟩ := hinter
  have hne : ∀ j, (C j).Nonempty := fun j ↦ ⟨a, Set.mem_iInter.mp ha j⟩
  let b : ℕ → ℝ := fun n ↦ ⨆ j : Fin K, Metric.infDist (x n) (C j)
  have hle_b : ∀ n (j : Fin K), Metric.infDist (x n) (C j) ≤ b n := fun n j ↦
    le_ciSup (f := fun i : Fin K ↦ Metric.infDist (x n) (C i))
      (Set.Finite.bddAbove (Set.finite_range _)) j
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n ↦ Metric.infDist_nonneg.trans (hle_b n ⟨0, hK⟩)
  have hb_att : ∀ n, ∃ β : Fin K, Metric.infDist (x n) (C β) = b n := fun n ↦ by
    obtain ⟨β, _, hβ⟩ := Finset.exists_max_image Finset.univ
      (fun j : Fin K ↦ Metric.infDist (x n) (C j)) Finset.univ_nonempty
    refine ⟨β, le_antisymm (hle_b n β) ?_⟩
    exact ciSup_le fun j ↦ hβ j (Finset.mem_univ j)
  let t : ℕ → ℝ := fun n ↦ if b n = 0 then 1 else Metric.infDist (x n) (C (α n)) / b n
  have ht_Icc : ∀ n, t n ∈ Set.Icc (0 : ℝ) 1 := fun n ↦ by
    dsimp only [t]; split_ifs with h0
    · exact ⟨zero_le_one, le_rfl⟩
    · have hbpos : 0 < b n := lt_of_le_of_ne (hb_nonneg n) (Ne.symm h0)
      exact ⟨div_nonneg Metric.infDist_nonneg hbpos.le,
        (div_le_one hbpos).mpr (hle_b n (α n))⟩
  have hrem : IsRemoteProjectionSeq C t x₀ x α := by
    refine ⟨hx0, fun n ↦ ⟨hxrec n, ?_⟩⟩
    dsimp only [t, b]; split_ifs with h0
    · rw [h0, mul_zero]; exact Metric.infDist_nonneg
    · rw [div_mul_cancel₀ _ h0]
  refine ⟨t, M, hM, ht_Icc, hrem, fun m ↦ ?_⟩
  by_contra hnone
  push Not at hnone
  have hbm_pos : 0 < b m := by
    by_contra hle
    have hb0 : b m = 0 := le_antisymm (not_lt.mp hle) (hb_nonneg m)
    have hlt := hnone m (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩)
    have ht1 : t m = 1 := by simp [t, hb0]
    rw [ht1] at hlt
    have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
    have h16 : (1 : ℝ) / (6 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    linarith
  have hstep_le : ∀ j < M, ‖x (m + j) - x (m + j + 1)‖ ≤ b (m + j) / (6 * M) := fun j hj ↦ by
    have hlt := hnone (m + j) (Finset.mem_Ico.mpr ⟨Nat.le_add_right m j, by omega⟩)
    have hbn_ne : b (m + j) ≠ 0 := by
      intro h0
      have ht1 : t (m + j) = 1 := by simp [t, h0]
      rw [ht1] at hlt
      have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
      have h16 : (1 : ℝ) / (6 * M) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
      linarith
    have hbn_pos : 0 < b (m + j) := lt_of_le_of_ne (hb_nonneg _) (Ne.symm hbn_ne)
    have ht_eq : t (m + j) = Metric.infDist (x (m + j)) (C (α (m + j))) / b (m + j) := by
      simp [t, hbn_ne]
    rw [ht_eq, div_lt_iff₀ hbn_pos] at hlt
    have hdist_eq : ‖x (m + j) - x (m + j + 1)‖ = Metric.infDist (x (m + j)) (C (α (m + j))) :=
      hrem.norm_step_eq_infDist hclosed hconv hne (m + j)
    have hrew : (1 : ℝ) / (6 * (M : ℝ)) * b (m + j) = b (m + j) / (6 * (M : ℝ)) := by ring
    rw [hdist_eq]; linarith
  have hb_succ : ∀ j < M, b (m + j + 1) ≤ (1 + 1 / (6 * (M : ℝ))) * b (m + j) := fun j hj ↦ by
    obtain ⟨β, hβ⟩ := hb_att (m + j + 1)
    rw [← hβ, infDist_eq_norm_sub_convexProjection (hne β) (hclosed β) (hconv β)]
    have hmin : ‖x (m + j + 1) - convexProjection (C β) (x (m + j + 1))‖ ≤
        ‖x (m + j + 1) - convexProjection (C β) (x (m + j))‖ := by
      rw [← infDist_eq_norm_sub_convexProjection (hne β) (hclosed β) (hconv β), ← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem (convexProjection_mem (hne β) (hclosed β) (hconv β) _)
    have htri : ‖x (m + j + 1) - convexProjection (C β) (x (m + j))‖ ≤
        ‖x (m + j + 1) - x (m + j)‖ + ‖x (m + j) - convexProjection (C β) (x (m + j))‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    have hdist_β : ‖x (m + j) - convexProjection (C β) (x (m + j))‖ ≤ b (m + j) := by
      rw [← infDist_eq_norm_sub_convexProjection (hne β) (hclosed β) (hconv β)]
      exact hle_b (m + j) β
    have hsym : ‖x (m + j + 1) - x (m + j)‖ = ‖x (m + j) - x (m + j + 1)‖ := norm_sub_rev _ _
    have hrew : (1 + 1 / (6 * (M : ℝ))) * b (m + j) = b (m + j) + b (m + j) / (6 * (M : ℝ)) := by
      ring
    linarith [hstep_le j hj]
  have hb_pow : ∀ k ≤ M, b (m + k) ≤ (1 + 1 / (6 * (M : ℝ))) ^ k * b m := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < M := Nat.lt_of_succ_le hk
      have h1 := hb_succ k hk_lt
      have h2 := ih hk_lt.le
      have hfac_nn : 0 ≤ 1 + 1 / (6 * (M : ℝ)) := by positivity
      calc b (m + (k + 1)) = b (m + k + 1) := by rw [Nat.add_assoc]
        _ ≤ (1 + 1 / (6 * (M : ℝ))) * b (m + k) := h1
        _ ≤ (1 + 1 / (6 * (M : ℝ))) * ((1 + 1 / (6 * (M : ℝ))) ^ k * b m) :=
            mul_le_mul_of_nonneg_left h2 hfac_nn
        _ = (1 + 1 / (6 * (M : ℝ))) ^ (k + 1) * b m := by rw [pow_succ']; ring
  have hpow_le_two : ∀ k ≤ M, (1 + 1 / (6 * (M : ℝ))) ^ k ≤ 2 := fun k hk ↦ by
    have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
    have hlin : ∀ j ≤ M, (1 + 1 / (6 * (M : ℝ))) ^ j ≤ 1 + (j : ℝ) / (3 * (M : ℝ)) := fun j hj ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hj_lt : j < M := Nat.lt_of_succ_le hj
        have hj_le : (j : ℝ) ≤ M := by exact_mod_cast hj_lt.le
        have hih := ih hj_lt.le
        rw [pow_succ]
        have hprod : (1 + (j : ℝ) / (3 * (M : ℝ))) * (1 + 1 / (6 * (M : ℝ))) ≤
            1 + ((j + 1 : ℕ) : ℝ) / (3 * (M : ℝ)) := by
          have hcross : (j : ℝ) / (3 * (M : ℝ)) * (1 / (6 * (M : ℝ))) ≤ 1 / (18 * (M : ℝ)) := by
            have h1 : (j : ℝ) / (3 * (M : ℝ)) * (1 / (6 * (M : ℝ))) =
                (j : ℝ) / (M : ℝ) * (1 / (18 * (M : ℝ))) := by ring
            rw [h1]
            have hjm : (j : ℝ) / (M : ℝ) ≤ 1 := (div_le_one hMpos).mpr hj_le
            nlinarith [show (0 : ℝ) ≤ 1 / (18 * (M : ℝ)) by positivity]
          have hadd : (1 : ℝ) / (6 * (M : ℝ)) + 1 / (18 * (M : ℝ)) ≤ 1 / (3 * (M : ℝ)) := by
            have : (1 : ℝ) / (3 * (M : ℝ)) - (1 / (6 * (M : ℝ)) + 1 / (18 * (M : ℝ))) =
                1 / (9 * (M : ℝ)) := by field_simp [hMpos.ne']; ring
            linarith [show (0 : ℝ) ≤ 1 / (9 * (M : ℝ)) by positivity]
          push_cast
          have hsplit : ((j : ℝ) + 1) / (3 * (M : ℝ)) =
              (j : ℝ) / (3 * (M : ℝ)) + 1 / (3 * (M : ℝ)) := by ring
          linarith
        exact (mul_le_mul_of_nonneg_right hih (by positivity)).trans hprod
    have hk_le : (k : ℝ) ≤ M := by exact_mod_cast hk
    have hfrac : (k : ℝ) / (3 * (M : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    linarith [hlin k hk]
  have hmove : ∀ k ≤ M, ‖x m - x (m + k)‖ ≤ (k : ℝ) * (2 * b m / (6 * (M : ℝ))) := fun k hk ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < M := Nat.lt_of_succ_le hk
      have htri : ‖x m - x (m + (k + 1))‖ ≤
          ‖x m - x (m + k)‖ + ‖x (m + k) - x (m + k + 1)‖ := by
        rw [← Nat.add_assoc]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      have hb2 : b (m + k) ≤ 2 * b m := by
        calc b (m + k) ≤ (1 + 1 / (6 * (M : ℝ))) ^ k * b m := hb_pow k hk_lt.le
          _ ≤ 2 * b m := mul_le_mul_of_nonneg_right (hpow_le_two k hk_lt.le) hbm_pos.le
      have hst : ‖x (m + k) - x (m + k + 1)‖ ≤ 2 * b m / (6 * (M : ℝ)) :=
        (hstep_le k hk_lt).trans (div_le_div_of_nonneg_right hb2 (by positivity))
      have hih := ih hk_lt.le
      push_cast; linarith
  obtain ⟨βm, hβm⟩ := hb_att m
  obtain ⟨k, hk_mem, hk_eq⟩ := hMcov m βm
  have hk_ge : m ≤ k := (Finset.mem_Ico.mp hk_mem).1
  have hk_lt : k < m + M := (Finset.mem_Ico.mp hk_mem).2
  set j := k - m with hj_def
  have hj_lt : j < M := by omega
  have hkj : m + j = k := by omega
  have hmem_C : x (m + (j + 1)) ∈ C βm := by
    rw [← Nat.add_assoc, hkj, hxrec k, hk_eq]
    exact convexProjection_mem (hne βm) (hclosed βm) (hconv βm) (x k)
  have hdist_le : b m ≤ ‖x m - x (m + (j + 1))‖ := by
    rw [← hβm, ← dist_eq_norm]
    exact Metric.infDist_le_dist_of_mem hmem_C
  have hmv := hmove (j + 1) (Nat.succ_le_of_lt hj_lt)
  have hj1_le : ((j + 1 : ℕ) : ℝ) ≤ M := by exact_mod_cast Nat.succ_le_of_lt hj_lt
  have hMpos : (0 : ℝ) < M := by exact_mod_cast hM
  have hstrict : ((j + 1 : ℕ) : ℝ) * (2 * b m / (6 * (M : ℝ))) ≤ b m / 3 := by
    calc ((j + 1 : ℕ) : ℝ) * (2 * b m / (6 * (M : ℝ)))
        ≤ (M : ℝ) * (2 * b m / (6 * (M : ℝ))) :=
          mul_le_mul_of_nonneg_right hj1_le (by positivity)
      _ = b m / 3 := by field_simp [hMpos.ne']; ring
  linarith

/-! ### 6. Remark 1 (`\label{WGA}`): Subspace Remote Projections and the Weak Greedy Algorithm -/

section RemarkWGA

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For a closed subspace `K` of a real Hilbert space `H`, `dist(x, K) = ‖Kᗮ.starProjection x‖`. -/
theorem infDist_submodule_eq_norm_orthogonal_starProjection (K : Submodule ℝ H)
    [K.HasOrthogonalProjection] (x : H) :
    Metric.infDist x (K : Set H) = ‖Kᗮ.starProjection x‖ := by
  have hcl : IsClosed (K : Set H) := Submodule.isClosed_of_hasOrthogonalProjection K
  rw [infDist_eq_norm_sub_convexProjection ⟨0, K.zero_mem⟩ hcl K.convex,
    convexProjection_submodule_eq_starProjection K x]
  have hdecomp : x - K.starProjection x = Kᗮ.starProjection x := by
    have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := K) x
    exact sub_eq_iff_eq_add'.mpr hsum.symm
  rw [hdecomp]

/-- For a closed subspace `K` of a real Hilbert space `H`, `Kᗮ.starProjection x` achieves the
supremum of `|⟪g, x⟫|` over unit vectors `g ∈ Kᗮ`. -/
theorem norm_inner_le_infDist_of_mem_orthogonal (K : Submodule ℝ H) [K.HasOrthogonalProjection]
    {g : H} (hgK : g ∈ Kᗮ) (hgn : ‖g‖ = 1) (x : H) :
    ‖⟪g, x⟫_ℝ‖ ≤ Metric.infDist x (K : Set H) := by
  rw [infDist_submodule_eq_norm_orthogonal_starProjection K x]
  have hdecomp : x = K.starProjection x + Kᗮ.starProjection x :=
    (Submodule.starProjection_add_starProjection_orthogonal x).symm
  have horth : ⟪g, K.starProjection x⟫_ℝ = 0 := by
    rw [real_inner_comm]
    exact (Submodule.mem_orthogonal K g).mp hgK _ (Submodule.starProjection_apply_mem K x)
  have heq : ⟪g, x⟫_ℝ = ⟪g, Kᗮ.starProjection x⟫_ℝ := by
    conv_lhs => rw [hdecomp]
    rw [inner_add_right, horth, zero_add]
  rw [heq]
  have hcs := norm_inner_le_norm (𝕜 := ℝ) g (Kᗮ.starProjection x)
  rw [hgn, one_mul] at hcs
  exact hcs

/-- **Remark 1 (Part 1, `\label{WGA}`, `main.tex:142-145`)**: If `{C_α}` is a family of closed
linear subspaces of a real Hilbert space `H` with `⋂_α C_α = {0}`, then
`D = (⋃_α C_αᗮ) ∩ S(H)` is a Hilbert dictionary in `H`. -/
theorem remark_WGA_isHilbertDictionary {Ω : Type*} (C : Ω → Submodule ℝ H)
    (hclosed : ∀ β, IsClosed (C β : Set H))
    (hinter : (⋂ β, (C β : Set H)) = {0}) :
    InnerProductSpace.IsHilbertDictionary ℝ
      ((⋃ β, ((C β)ᗮ : Set H)) ∩ {s : H | ‖s‖ = 1}) := by
  rw [InnerProductSpace.isHilbertDictionary_iff_forall_inner_eq_zero]
  refine ⟨fun g hg ↦ hg.2, fun f hf ↦ ?_⟩
  have hmem : f ∈ ⋂ β, (C β : Set H) := by
    rw [Set.mem_iInter]
    intro β
    have : (C β).HasOrthogonalProjection :=
      (Submodule.hasOrthogonalProjection_iff_isClosed).mpr (hclosed β)
    have hp : (C β)ᗮ.starProjection f = 0 := by
      by_contra hne
      set v := (C β)ᗮ.starProjection f
      have hv_mem : v ∈ (C β)ᗮ := Submodule.starProjection_apply_mem (C β)ᗮ f
      have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hne
      let g := ‖v‖⁻¹ • v
      have hg_mem : g ∈ (⋃ γ, ((C γ)ᗮ : Set H)) ∩ {s : H | ‖s‖ = 1} := by
        refine ⟨Set.mem_iUnion.mpr ⟨β, (C β)ᗮ.smul_mem _ hv_mem⟩, ?_⟩
        simp [g, norm_smul, hvn]
      have h0 := hf g hg_mem
      have hinner_vf : ⟪v, f⟫_ℝ = ‖v‖ ^ 2 := by
        have hdecomp : f = (C β).starProjection f + v :=
          (Submodule.starProjection_add_starProjection_orthogonal f).symm
        have ho : ⟪v, (C β).starProjection f⟫_ℝ = 0 := by
          rw [real_inner_comm]
          exact (Submodule.mem_orthogonal (C β) v).mp hv_mem _
            (Submodule.starProjection_apply_mem (C β) f)
        conv_lhs => rw [hdecomp]
        rw [inner_add_right, ho, zero_add, real_inner_self_eq_norm_sq]
      rw [show ⟪g, f⟫_ℝ = ‖v‖⁻¹ * ⟪v, f⟫_ℝ by simp [g, inner_smul_left], hinner_vf] at h0
      have : ‖v‖ = 0 := by
        have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hvn)
        have hsq : ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ := by field_simp [hpos.ne']
        linarith
      exact hvn this
    have hdecomp : f = (C β).starProjection f + (C β)ᗮ.starProjection f :=
      (Submodule.starProjection_add_starProjection_orthogonal f).symm
    rw [hdecomp, hp, add_zero]
    exact Submodule.starProjection_apply_mem (C β) f
  rw [hinter] at hmem
  exact Set.mem_singleton_iff.mp hmem

/-- **Remark 1 (Part 2, `\label{WGA}`, `main.tex:142-145`)**: Every sequence of remote projections
onto proper closed linear subspaces `{C_α}` with `⋂_α C_α = {0}` is a realization of the Weak
Greedy Algorithm with respect to `D = (⋃_α C_αᗮ) ∩ S(H)` with the same weakness parameters `t`. -/
theorem remark_WGA_remoteProjection_to_weakGreedy {Ω : Type*} (C : Ω → Submodule ℝ H)
    (hclosed : ∀ β, IsClosed (C β : Set H))
    (hproper : ∀ β, C β ≠ ⊤)
    (hinter : (⋂ β, (C β : Set H)) = {0})
    {t : ℕ → ℝ} {x₀ : H} {x : ℕ → H} {α : ℕ → Ω}
    (hrem : IsRemoteProjectionSeq (fun β ↦ (C β : Set H)) t x₀ x α) :
    ∃ g : ℕ → H,
      InnerProductSpace.IsWeakGreedyRealization ℝ
        ((⋃ β, ((C β)ᗮ : Set H)) ∩ {s : H | ‖s‖ = 1}) t x₀ x g := by
  let D : Set H := (⋃ β, ((C β)ᗮ : Set H)) ∩ {s : H | ‖s‖ = 1}
  have hD : InnerProductSpace.IsHilbertDictionary ℝ D :=
    remark_WGA_isHilbertDictionary C hclosed hinter
  have hproj : ∀ β, (C β).HasOrthogonalProjection := fun β ↦
    (Submodule.hasOrthogonalProjection_iff_isClosed).mpr (hclosed β)
  have horth_ne : ∀ β, ∃ u : H, u ∈ (C β)ᗮ ∧ ‖u‖ = 1 := fun β ↦ by
    have := hproj β
    have hbot : (C β)ᗮ ≠ ⊥ := by
      intro hbot
      have htop : C β = ⊤ := by
        have := Submodule.sup_orthogonal_of_hasOrthogonalProjection (K := C β)
        rwa [hbot, sup_bot_eq] at this
      exact hproper β htop
    obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    refine ⟨‖w‖⁻¹ • w, (C β)ᗮ.smul_mem _ hw, ?_⟩
    simp [norm_smul, norm_ne_zero_iff.mpr hw0]
  have hsup_eq : ∀ z : H,
      sSup ((fun g ↦ ‖⟪g, z⟫_ℝ‖) '' D) = ⨆ β : Ω, Metric.infDist z (C β : Set H) := fun z ↦ by
    by_cases hΩ : Nonempty Ω
    · have hbddD : BddAbove ((fun g ↦ ‖⟪g, z⟫_ℝ‖) '' D) := hD.bddAbove_norm_inner z
      have hbddΩ : BddAbove (Set.range (fun β : Ω ↦ Metric.infDist z (C β : Set H))) :=
        bddAbove_range_infDist_of_mem_iInter (a := 0)
          (Set.mem_iInter.mpr fun β ↦ (C β).zero_mem) z
      have hDne : D.Nonempty := by
        obtain ⟨β⟩ := hΩ
        obtain ⟨u, hu, hun⟩ := horth_ne β
        exact ⟨u, Set.mem_iUnion.mpr ⟨β, hu⟩, hun⟩
      refine le_antisymm ?_ ?_
      · refine csSup_le (hDne.image _) ?_
        rintro _ ⟨g, ⟨hgU, hgn⟩, rfl⟩
        obtain ⟨β, hgβ⟩ := Set.mem_iUnion.mp hgU
        have := hproj β
        exact (norm_inner_le_infDist_of_mem_orthogonal (C β) hgβ hgn z).trans
          (le_ciSup hbddΩ β)
      · refine ciSup_le fun β ↦ ?_
        have := hproj β
        rw [infDist_submodule_eq_norm_orthogonal_starProjection (C β) z]
        set v := (C β)ᗮ.starProjection z
        by_cases hv : v = 0
        · rw [hv, norm_zero]
          obtain ⟨u, hu⟩ := hDne
          exact (norm_nonneg _).trans (le_csSup hbddD ⟨u, hu, rfl⟩)
        · have hv_mem : v ∈ (C β)ᗮ := Submodule.starProjection_apply_mem (C β)ᗮ z
          have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
          let g := ‖v‖⁻¹ • v
          have hgD : g ∈ D := ⟨Set.mem_iUnion.mpr ⟨β, (C β)ᗮ.smul_mem _ hv_mem⟩,
            by simp [g, norm_smul, hvn]⟩
          have hinner : ‖⟪g, z⟫_ℝ‖ = ‖v‖ := by
            have hdecomp : z = (C β).starProjection z + v :=
              (Submodule.starProjection_add_starProjection_orthogonal z).symm
            have ho : ⟪v, (C β).starProjection z⟫_ℝ = 0 := by
              rw [real_inner_comm]
              exact (Submodule.mem_orthogonal (C β) v).mp hv_mem _
                (Submodule.starProjection_apply_mem (C β) z)
            have hvf : ⟪v, z⟫_ℝ = ‖v‖ ^ 2 := by
              conv_lhs => rw [hdecomp]
              rw [inner_add_right, ho, zero_add, real_inner_self_eq_norm_sq]
            rw [show ⟪g, z⟫_ℝ = ‖v‖⁻¹ * ⟪v, z⟫_ℝ by simp [g, inner_smul_left], hvf]
            have hpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hvn)
            rw [show ‖v‖⁻¹ * ‖v‖ ^ 2 = ‖v‖ by field_simp [hpos.ne'], Real.norm_of_nonneg hpos.le]
          rw [← hinner]
          exact le_csSup hbddD ⟨g, hgD, rfl⟩
    · exfalso
      have hα : Nonempty Ω := ⟨α 0⟩
      exact hΩ hα
  have hstep_exists : ∀ n : ℕ, ∃ gn : H,
      InnerProductSpace.IsWeakGreedyStep ℝ D (t n) (x n) gn ∧
      x (n + 1) = InnerProductSpace.weakGreedyResidual ℝ (x n) gn := fun n ↦ by
    have := hproj (α n)
    set v := (C (α n))ᗮ.starProjection (x n)
    have hv_mem : v ∈ (C (α n))ᗮ := Submodule.starProjection_apply_mem (C (α n))ᗮ (x n)
    have hxn1 : x (n + 1) = x n - v := by
      rw [(hrem.2 n).1, convexProjection_submodule_eq_starProjection (C (α n)) (x n)]
      have hsum := Submodule.starProjection_add_starProjection_orthogonal (K := C (α n)) (x n)
      exact eq_sub_of_add_eq hsum
    have hdist : Metric.infDist (x n) (C (α n) : Set H) = ‖v‖ :=
      infDist_submodule_eq_norm_orthogonal_starProjection (C (α n)) (x n)
    by_cases hv : v = 0
    · obtain ⟨u, hu, hun⟩ := horth_ne (α n)
      refine ⟨u, ?_, ?_⟩
      · rw [InnerProductSpace.isWeakGreedyStep_iff]
        refine ⟨⟨Set.mem_iUnion.mpr ⟨α n, hu⟩, hun⟩, ?_⟩
        have hdecomp : x n = (C (α n)).starProjection (x n) + v :=
          (Submodule.starProjection_add_starProjection_orthogonal (x n)).symm
        have hux : ⟪u, x n⟫_ℝ = 0 := by
          rw [hdecomp, hv, add_zero, real_inner_comm]
          exact (Submodule.mem_orthogonal (C (α n)) u).mp hu _
            (Submodule.starProjection_apply_mem (C (α n)) (x n))
        rw [hsup_eq (x n), hux, norm_zero]
        have hle := (hrem.2 n).2
        rwa [hdist, hv, norm_zero] at hle
      · have hdecomp : x n = (C (α n)).starProjection (x n) + v :=
          (Submodule.starProjection_add_starProjection_orthogonal (x n)).symm
        have hux : ⟪u, x n⟫_ℝ = 0 := by
          rw [hdecomp, hv, add_zero, real_inner_comm]
          exact (Submodule.mem_orthogonal (C (α n)) u).mp hu _
            (Submodule.starProjection_apply_mem (C (α n)) (x n))
        rw [InnerProductSpace.weakGreedyResidual_apply, hux, zero_smul, sub_zero, hxn1, hv,
          sub_zero]
    · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hvn)
      let gn := ‖v‖⁻¹ • v
      have hgnD : gn ∈ D := ⟨Set.mem_iUnion.mpr ⟨α n, (C (α n))ᗮ.smul_mem _ hv_mem⟩,
        by simp [gn, norm_smul, hvn]⟩
      have hdecomp : x n = (C (α n)).starProjection (x n) + v :=
        (Submodule.starProjection_add_starProjection_orthogonal (x n)).symm
      have ho : ⟪v, (C (α n)).starProjection (x n)⟫_ℝ = 0 := by
        rw [real_inner_comm]
        exact (Submodule.mem_orthogonal (C (α n)) v).mp hv_mem _
          (Submodule.starProjection_apply_mem (C (α n)) (x n))
      have hinner_vx : ⟪v, x n⟫_ℝ = ‖v‖ ^ 2 := by
        conv_lhs => rw [hdecomp]
        rw [inner_add_right, ho, zero_add, real_inner_self_eq_norm_sq]
      have hinner_gx : ⟪gn, x n⟫_ℝ = ‖v‖ := by
        rw [show ⟪gn, x n⟫_ℝ = ‖v‖⁻¹ * ⟪v, x n⟫_ℝ by simp [gn, inner_smul_left], hinner_vx]
        field_simp [hvpos.ne']
      refine ⟨gn, ?_, ?_⟩
      · rw [InnerProductSpace.isWeakGreedyStep_iff]
        refine ⟨hgnD, ?_⟩
        rw [hsup_eq (x n), hinner_gx, Real.norm_of_nonneg hvpos.le, ← hdist]
        exact (hrem.2 n).2
      · rw [InnerProductSpace.weakGreedyResidual_apply, hinner_gx, hxn1]
        have hsmul : ‖v‖ • gn = v := by
          dsimp only [gn]; rw [smul_smul, mul_inv_cancel₀ hvn, one_smul]
        rw [hsmul]
  choose g hg using hstep_exists
  exact ⟨g, (InnerProductSpace.isWeakGreedyRealization_iff (𝕜 := ℝ)).mpr ⟨hrem.1, hg⟩⟩

end RemarkWGA

end Papers.arxiv_2312_17574
end
end
