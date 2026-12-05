module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, Peter Ochs,
   "Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
   arXiv:2311.10053, https://arxiv.org/abs/2311.10053v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Severin Maier, Camille Castera, and Peter Ochs,
"Near-optimal Closed-loop Method via Lyapunov Damping for Convex Optimization",
arXiv:2311.10053 (v1), https://arxiv.org/abs/2311.10053v1.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See Papers/arxiv_2311_10053/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lyapunov Damping for Convex Optimization: Core Definitions and Lyapunov Identities

Core problem setting, trajectory predicates, asymptotic comparison bridge, and Lyapunov energy
identities for Severin Maier, Camille Castera, and Peter Ochs, *Near-optimal Closed-loop Method
via Lyapunov Damping for Convex Optimization* (`arXiv:2311.10053v1`).

Given a smooth convex lower-bounded objective `f : H → ℝ` on a real Hilbert space `H` with infimum
`fStar f = sInf (Set.range f)`, the Inertial Damped Gradient (`IsIDGSolution`) system on `[t₀, +∞)`
evolves via `x''(t) + γ(t) • x'(t) + gradient f (x(t)) = 0` for `t > t₀`. Specializing `γ(t)` to
`a / t` gives the open-loop Asymptotically Vanishing Damping (`IsAVDSolution`) model, while
specializing `γ(t)` to `√(ldEnergy f t₀ x t)` — where
`ldEnergy f t₀ x t = f (x t) - fStar f + (1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2` — gives the
autonomous closed-loop Lyapunov Damping (`IsLDSolution`) system.

## Main declarations

* `Papers.arxiv_2311_10053.fStar`, `Papers.arxiv_2311_10053.argminSet`: global infimum
  `sInf (Set.range f)` and global
  minimizer set `{x : H | IsMinOn f Set.univ x}`, with lower-bound, attainment, closedness, and
  Fermat gradient characterizations (`Papers.arxiv_2311_10053.gradient_eq_zero_of_mem_argminSet`,
  `Papers.arxiv_2311_10053.mem_argminSet_iff_gradient_eq_zero`).
* `Papers.arxiv_2311_10053.IsSmoothConvexLowerBounded`,
  `Papers.arxiv_2311_10053.IsBoundedMinSolution`: standing objective
  regularity and trajectory boundedness assumptions with full dot-projection APIs.
* `Papers.arxiv_2311_10053.IsIDGSolution`, `Papers.arxiv_2311_10053.IsAVDSolution`,
  `Papers.arxiv_2311_10053.ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution`: global `[t₀, +∞)` trajectory predicates and Lyapunov
  energy, with
  boundary right-differentiability
  (`Papers.arxiv_2311_10053.IsIDGSolution.hasDerivWithinAt_derivWithin`),
  congruence (`Papers.arxiv_2311_10053.IsLDSolution.congr_Ici`), interval restriction
  (`Papers.arxiv_2311_10053.IsLDSolution.restrict_Ici`), autonomous time-shift invariance
  (`Papers.arxiv_2311_10053.IsLDSolution.time_shift`), and stationary minimizer solutions
  (`Papers.arxiv_2311_10053.isLDSolution_const_of_mem_argminSet`).
* `Papers.arxiv_2311_10053.isLittleO_one_div_rpow_iff`: equivalence between
  `g =o[atTop] (fun t ↦ 1 / t ^ α)`
  and `Tendsto (fun t ↦ t ^ α * g t) atTop (𝓝 0)`.
* `Papers.arxiv_2311_10053.IsLDSolution.hasDerivWithinAt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.antitoneOn_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_ge_exp_mul`,
  `Papers.arxiv_2311_10053.IsLDSolution.eq_init_of_ldEnergy_init_eq_zero`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_pos_of_init_pos`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_pos_of_nonconstant`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivWithinAt_sqrt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.integral_norm_derivWithin_sq_eq`,
  `Papers.arxiv_2311_10053.IsLDSolution.integral_norm_deriv_sq_eq`,
  `Papers.arxiv_2311_10053.IsLDSolution.lyapunov_ldEnergy`: energy dissipation
  `E'(t) = -√E(t) ‖x'(t)‖²`,
  exponential lower bound, positivity vs. stationarity dichotomy, square-root dissipation, and
  integrated squared-velocity identity.

## Source correspondence

Read against `arxiv.tex` (`arXiv:2311.10053v1`):

* Section 1 (`lines 109–196`): `\label{eq::AVD}` (`Papers.arxiv_2311_10053.IsAVDSolution`),
  `\label{eq::IDG}`
  (`Papers.arxiv_2311_10053.IsIDGSolution`), `\label{LD}` (`Papers.arxiv_2311_10053.ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution`).
* Section 3 (`\label{sec::prelandexistence}`, `lines 251–285`): `\label{ass::f}`
  (`Papers.arxiv_2311_10053.fStar`, `Papers.arxiv_2311_10053.IsSmoothConvexLowerBounded`),
  trajectory definition
  (`Papers.arxiv_2311_10053.IsIDGSolution`, `Papers.arxiv_2311_10053.IsLDSolution`,
  `Papers.arxiv_2311_10053.IsIDGSolution.hasDerivWithinAt_derivWithin`,
  `Papers.arxiv_2311_10053.IsLDSolution.time_shift`,
  `Papers.arxiv_2311_10053.isLDSolution_const_of_mem_argminSet`), `\label{def::biglittleo}`
  (`Papers.arxiv_2311_10053.isLittleO_one_div_rpow_iff`, generalized to arbitrary `g : ℝ → ℝ` and
  `α : ℝ`).
* Section 4.1–4.2 (`\label{sec::main}`, `lines 290–332`): `\label{lem::derEanddamping}`,
  `\label{eq::dersqrtE}`
  (`Papers.arxiv_2311_10053.IsLDSolution.hasDerivWithinAt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivAt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.contDiffOn_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.antitoneOn_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_le_init`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivWithinAt_sqrt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.hasDerivAt_sqrt_ldEnergy`,
  `Papers.arxiv_2311_10053.IsLDSolution.integral_norm_derivWithin_sq_eq`,
  `Papers.arxiv_2311_10053.IsLDSolution.integral_norm_deriv_sq_eq`,
  `Papers.arxiv_2311_10053.IsLDSolution.lyapunov_ldEnergy`), Lyapunov zero-set (`line 320`,
  `Papers.arxiv_2311_10053.ldEnergy_eq_zero_iff`), `\label{ass::minsol}`
  (`Papers.arxiv_2311_10053.argminSet`,
  `Papers.arxiv_2311_10053.IsBoundedMinSolution`).
* Section 4.4 (`lines 578–597`): `\label{eq::notfasterCalc}`, `\label{eq::notfasterCalc2}`
  (`Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_ge_exp_mul`,
  `Papers.arxiv_2311_10053.IsLDSolution.eq_init_of_ldEnergy_init_eq_zero`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_pos_of_init_pos`,
  `Papers.arxiv_2311_10053.IsLDSolution.ldEnergy_pos_of_nonconstant`).

## Formalization Notes
None.
-/

@[expose] public section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped ContDiff InnerProductSpace

namespace Papers.arxiv_2311_10053

/-! ### Optimal value `fStar` and global minimizer set `argminSet` -/

section InfimumAndArgmin

variable {H : Type*}

/-- Global infimum `sInf (Set.range f)` of a real-valued objective `f : H → ℝ`. -/
noncomputable def fStar (f : H → ℝ) : ℝ := sInf (Set.range f)

/-- Defining formula for `Papers.arxiv_2311_10053.fStar`. -/
theorem fStar_def (f : H → ℝ) : fStar f = sInf (Set.range f) := rfl

/-- When `f` is bounded from below, `fStar f ≤ f x` for every `x : H`. -/
theorem fStar_le {f : H → ℝ} (hbdd : BddBelow (Set.range f)) (x : H) : fStar f ≤ f x :=
  csInf_le hbdd (Set.mem_range_self x)

/-- When `f` is bounded from below, the optimality gap `f x - fStar f` is nonnegative. -/
theorem sub_fStar_nonneg {f : H → ℝ} (hbdd : BddBelow (Set.range f)) (x : H) :
    0 ≤ f x - fStar f := sub_nonneg.mpr (fStar_le hbdd x)

/-- Greatest-lower-bound property of `fStar f` on a nonempty domain when `f` is bounded below. -/
theorem le_fStar_iff [Nonempty H] {f : H → ℝ} (hbdd : BddBelow (Set.range f)) {c : ℝ} :
    c ≤ fStar f ↔ ∀ x : H, c ≤ f x :=
  (le_csInf_iff hbdd (Set.range_nonempty f)).trans Set.forall_mem_range

/-- On a nonempty domain, the global infimum of a constant function equals that constant. -/
@[simp] theorem fStar_const [Nonempty H] (c : ℝ) : fStar (fun _ : H ↦ c) = c := by
  rw [fStar_def, Set.range_const, csInf_singleton]

/-- Set of global minimizers `{x : H | IsMinOn f Set.univ x}` of `f : H → ℝ`. -/
def argminSet (f : H → ℝ) : Set H := {x : H | IsMinOn f Set.univ x}

/-- Defining formula for `Papers.arxiv_2311_10053.argminSet`. -/
theorem argminSet_def (f : H → ℝ) : argminSet f = {x : H | IsMinOn f Set.univ x} := rfl

/-- Membership in `argminSet f` is equivalent to `IsMinOn f Set.univ x`. -/
theorem mem_argminSet_iff_isMinOn {f : H → ℝ} {x : H} :
    x ∈ argminSet f ↔ IsMinOn f Set.univ x := Iff.rfl

/-- Pointwise characterization of global minimizers: `x ∈ argminSet f ↔ ∀ y, f x ≤ f y`. -/
@[simp, grind =] theorem mem_argminSet_iff {f : H → ℝ} {x : H} :
    x ∈ argminSet f ↔ ∀ y : H, f x ≤ f y := by simp [argminSet_def, isMinOn_iff]

/-- Any function with a nonempty set of global minimizers is bounded from below. -/
theorem bddBelow_range_of_argminSet_nonempty {f : H → ℝ} (hne : (argminSet f).Nonempty) :
    BddBelow (Set.range f) := by
  obtain ⟨x, hx⟩ := hne
  exact ⟨f x, by rintro _ ⟨y, rfl⟩; exact mem_argminSet_iff.mp hx y⟩

/-- At any global minimizer `x ∈ argminSet f`, the global infimum `fStar f` equals `f x`. -/
theorem fStar_eq_of_mem_argminSet {f : H → ℝ} {x : H} (hx : x ∈ argminSet f) : fStar f = f x := by
  have : Nonempty H := ⟨x⟩
  have hbdd : BddBelow (Set.range f) := bddBelow_range_of_argminSet_nonempty ⟨x, hx⟩
  exact le_antisymm (fStar_le hbdd x) ((le_fStar_iff hbdd).mpr (mem_argminSet_iff.mp hx))

/-- Any global minimizer `x ∈ argminSet f` attains the optimal value `fStar f`. -/
theorem apply_eq_fStar_of_mem_argminSet {f : H → ℝ} {x : H} (hx : x ∈ argminSet f) :
    f x = fStar f := (fStar_eq_of_mem_argminSet hx).symm

/-- When `f` is bounded from below, `x` is a global minimizer if and only if `f x = fStar f`. -/
theorem mem_argminSet_iff_apply_eq_fStar {f : H → ℝ} (hbdd : BddBelow (Set.range f)) {x : H} :
    x ∈ argminSet f ↔ f x = fStar f :=
  ⟨apply_eq_fStar_of_mem_argminSet, fun hx ↦ mem_argminSet_iff.mpr fun y ↦ hx ▸ fStar_le hbdd y⟩

end InfimumAndArgmin

section TopologicalArgmin

/-- The global minimizer set `argminSet f` of a continuous objective `f` is closed. -/
theorem isClosed_argminSet {H : Type*} [TopologicalSpace H] {f : H → ℝ} (hf : Continuous f) :
    IsClosed (argminSet f) := by
  have heq : argminSet f = ⋂ y : H, {x : H | f x ≤ f y} := by ext x; simp
  exact heq ▸ isClosed_iInter fun y ↦ isClosed_le hf continuous_const

end TopologicalArgmin

section HilbertArgmin

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- First-order stationarity: if `f` is differentiable at `x ∈ argminSet f`, `gradient f x = 0`. -/
theorem gradient_eq_zero_of_mem_argminSet {f : H → ℝ} {x : H}
    (hdf : DifferentiableAt ℝ f x) (hx : x ∈ argminSet f) : gradient f x = 0 := by
  have hloc : IsLocalMin f x := Eventually.of_forall fun y ↦ hx (Set.mem_univ y)
  have hf0 := hloc.hasFDerivAt_eq_zero hdf.hasGradientAt.hasFDerivAt
  exact (InnerProductSpace.toDual ℝ H).injective (hf0.trans (map_zero _).symm)

/-- For a differentiable convex function `f` on a real Hilbert space, global minimizers coincide
with critical points `gradient f x = 0`. -/
theorem mem_argminSet_iff_gradient_eq_zero {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hdf : Differentiable ℝ f) {x : H} :
    x ∈ argminSet f ↔ gradient f x = 0 :=
  isMinOn_iff_gradient_eq_zero_of_convexOn hconv (fun z ↦ (hdf z).hasGradientAt) x

end HilbertArgmin

/-! ### Standing objective and bounded-solution assumptions -/

section StandingAssumptions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma continuous_gradient_of_contDiff_one {f : H → ℝ} (hf : ContDiff ℝ 1 f) :
    Continuous (gradient f) :=
  (InnerProductSpace.toDual ℝ H).symm.continuous.comp (hf.continuous_fderiv one_ne_zero)

/-- Standing regularity and lower-boundedness assumption on `f : H → ℝ`: `f` is convex on
`Set.univ`, `C¹`-smooth, has locally Lipschitz-continuous gradient, and is bounded from below. -/
def IsSmoothConvexLowerBounded (f : H → ℝ) : Prop :=
  ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧ LocallyLipschitz (gradient f) ∧ BddBelow (Set.range f)

/-- Defining formula for `Papers.arxiv_2311_10053.IsSmoothConvexLowerBounded`. -/
theorem isSmoothConvexLowerBounded_def (f : H → ℝ) :
    IsSmoothConvexLowerBounded f =
      (ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
        LocallyLipschitz (gradient f) ∧ BddBelow (Set.range f)) := rfl

/-- Equivalence unfolding `Papers.arxiv_2311_10053.IsSmoothConvexLowerBounded`. -/
@[simp, grind =] theorem isSmoothConvexLowerBounded_iff {f : H → ℝ} :
    IsSmoothConvexLowerBounded f ↔
      ConvexOn ℝ Set.univ f ∧ ContDiff ℝ 1 f ∧
        LocallyLipschitz (gradient f) ∧ BddBelow (Set.range f) := Iff.rfl

namespace IsSmoothConvexLowerBounded

variable {f : H → ℝ}

/-- Convexity of `f` on `Set.univ`. -/
theorem convexOn (hf : IsSmoothConvexLowerBounded f) : ConvexOn ℝ Set.univ f := hf.1

/-- Continuous differentiability (`C¹`) of `f`. -/
theorem contDiff (hf : IsSmoothConvexLowerBounded f) : ContDiff ℝ 1 f := hf.2.1

/-- Local Lipschitz continuity of `gradient f`. -/
theorem locallyLipschitz_gradient (hf : IsSmoothConvexLowerBounded f) :
    LocallyLipschitz (gradient f) := hf.2.2.1

/-- Lower boundedness of `Set.range f`. -/
theorem bddBelow (hf : IsSmoothConvexLowerBounded f) : BddBelow (Set.range f) := hf.2.2.2

/-- Global Fréchet differentiability of `f`. -/
theorem differentiable (hf : IsSmoothConvexLowerBounded f) : Differentiable ℝ f :=
  hf.contDiff.differentiable one_ne_zero

/-- Pointwise differentiability of `f` at `x`. -/
theorem differentiableAt (hf : IsSmoothConvexLowerBounded f) (x : H) : DifferentiableAt ℝ f x :=
  hf.differentiable x

/-- Pointwise `HasGradientAt` witness for `gradient f x` at `x`. -/
theorem hasGradientAt (hf : IsSmoothConvexLowerBounded f) (x : H) :
    HasGradientAt f (gradient f x) x := (hf.differentiableAt x).hasGradientAt

/-- Global continuity of `f`. -/
theorem continuous (hf : IsSmoothConvexLowerBounded f) : Continuous f := hf.contDiff.continuous

/-- Global continuity of `gradient f`. -/
theorem continuous_gradient (hf : IsSmoothConvexLowerBounded f) : Continuous (gradient f) :=
  hf.locallyLipschitz_gradient.continuous

/-- Closedness of the global minimizer set `argminSet f`. -/
theorem isClosed_argminSet (hf : IsSmoothConvexLowerBounded f) : IsClosed (argminSet f) :=
  Papers.arxiv_2311_10053.isClosed_argminSet hf.continuous

/-- First-order supporting-hyperplane inequality `f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y`. -/
theorem add_inner_gradient_le (hf : IsSmoothConvexLowerBounded f) (x y : H) :
    f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y :=
  (convexOn_iff_tangent_le_of_hasGradientAt convex_univ fun z _ ↦ hf.hasGradientAt z).mp
    hf.convexOn x (Set.mem_univ x) y (Set.mem_univ y)

/-- Optimality-gap upper bound `f x - fStar f ≤ ⟪x - z, gradient f x⟫_ℝ` for `z ∈ argminSet f`. -/
theorem sub_fStar_le_inner_gradient (hf : IsSmoothConvexLowerBounded f)
    {z : H} (hz : z ∈ argminSet f) (x : H) : f x - fStar f ≤ ⟪x - z, gradient f x⟫_ℝ := by
  have htan := hf.add_inner_gradient_le x z
  rw [apply_eq_fStar_of_mem_argminSet hz, show z - x = -(x - z) by abel, inner_neg_right,
    real_inner_comm] at htan
  linarith

end IsSmoothConvexLowerBounded

end StandingAssumptions

section BoundedMinSolution

variable {H : Type*} [NormedAddCommGroup H]

/-- Minimizer-existence and trajectory-boundedness assumption on `(f, t₀, x)`: `argminSet f` is
nonempty and the trajectory image `x '' Set.Ici t₀` is metrically bounded. -/
def IsBoundedMinSolution (f : H → ℝ) (t₀ : ℝ) (x : ℝ → H) : Prop :=
  (argminSet f).Nonempty ∧ Bornology.IsBounded (x '' Set.Ici t₀)

/-- Defining formula for `Papers.arxiv_2311_10053.IsBoundedMinSolution`. -/
theorem isBoundedMinSolution_def (f : H → ℝ) (t₀ : ℝ) (x : ℝ → H) :
    IsBoundedMinSolution f t₀ x =
      ((argminSet f).Nonempty ∧ Bornology.IsBounded (x '' Set.Ici t₀)) := rfl

/-- Equivalence unfolding `Papers.arxiv_2311_10053.IsBoundedMinSolution`. -/
@[simp, grind =] theorem isBoundedMinSolution_iff {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H} :
    IsBoundedMinSolution f t₀ x ↔
      (argminSet f).Nonempty ∧ Bornology.IsBounded (x '' Set.Ici t₀) := Iff.rfl

namespace IsBoundedMinSolution

variable {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H}

/-- Nonemptiness of the global minimizer set `argminSet f`. -/
theorem argminSet_nonempty (h : IsBoundedMinSolution f t₀ x) : (argminSet f).Nonempty := h.1

/-- Boundedness of the forward trajectory image `x '' Set.Ici t₀`. -/
theorem isBounded (h : IsBoundedMinSolution f t₀ x) : Bornology.IsBounded (x '' Set.Ici t₀) := h.2

/-- Lower boundedness of `Set.range f` deduced from `(argminSet f).Nonempty`. -/
theorem bddBelow (h : IsBoundedMinSolution f t₀ x) : BddBelow (Set.range f) :=
  bddBelow_range_of_argminSet_nonempty h.argminSet_nonempty

end IsBoundedMinSolution

end BoundedMinSolution

/-! ### Inertial Damped Gradient (`IDG`), `AVD`, Lyapunov energy, and `LD` trajectories -/

section IDGAndAVD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Global trajectory of the Inertial Damped Gradient (`IDG_γ`) ODE on `[t₀, +∞)` with initial
position `x₀` and initial right-hand velocity `v₀`: `x` is `C¹` on `[t₀, +∞)`, `C²` on `(t₀, +∞)`,
satisfies `x t₀ = x₀` and `derivWithin x (Set.Ici t₀) t₀ = v₀`, and solves
`deriv (deriv x) t + γ t • deriv x t + gradient f (x t) = 0` for all `t > t₀`. -/
def IsIDGSolution (f : H → ℝ) (γ : ℝ → ℝ) (t₀ : ℝ) (x₀ v₀ : H) (x : ℝ → H) : Prop :=
  ContDiffOn ℝ 1 x (Set.Ici t₀) ∧ ContDiffOn ℝ 2 x (Set.Ioi t₀) ∧
    x t₀ = x₀ ∧ derivWithin x (Set.Ici t₀) t₀ = v₀ ∧
    ∀ t > t₀, deriv (deriv x) t + γ t • deriv x t + gradient f (x t) = 0

/-- Defining formula for `Papers.arxiv_2311_10053.IsIDGSolution`. -/
theorem isIDGSolution_def (f : H → ℝ) (γ : ℝ → ℝ) (t₀ : ℝ) (x₀ v₀ : H) (x : ℝ → H) :
    IsIDGSolution f γ t₀ x₀ v₀ x =
      (ContDiffOn ℝ 1 x (Set.Ici t₀) ∧ ContDiffOn ℝ 2 x (Set.Ioi t₀) ∧
        x t₀ = x₀ ∧ derivWithin x (Set.Ici t₀) t₀ = v₀ ∧
        ∀ t > t₀, deriv (deriv x) t + γ t • deriv x t + gradient f (x t) = 0) := rfl

/-- Equivalence unfolding `Papers.arxiv_2311_10053.IsIDGSolution`. -/
@[simp, grind =] theorem isIDGSolution_iff {f : H → ℝ} {γ : ℝ → ℝ} {t₀ : ℝ} {x₀ v₀ : H}
    {x : ℝ → H} :
    IsIDGSolution f γ t₀ x₀ v₀ x ↔
      ContDiffOn ℝ 1 x (Set.Ici t₀) ∧ ContDiffOn ℝ 2 x (Set.Ioi t₀) ∧
        x t₀ = x₀ ∧ derivWithin x (Set.Ici t₀) t₀ = v₀ ∧
        ∀ t > t₀, deriv (deriv x) t + γ t • deriv x t + gradient f (x t) = 0 := Iff.rfl

namespace IsIDGSolution

variable {f : H → ℝ} {γ : ℝ → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}

/-- Continuous differentiability (`C¹`) of `x` on `Set.Ici t₀`. -/
theorem contDiffOn_one (hx : IsIDGSolution f γ t₀ x₀ v₀ x) : ContDiffOn ℝ 1 x (Set.Ici t₀) := hx.1

/-- Twice continuous differentiability (`C²`) of `x` on `Set.Ioi t₀`. -/
theorem contDiffOn_two (hx : IsIDGSolution f γ t₀ x₀ v₀ x) : ContDiffOn ℝ 2 x (Set.Ioi t₀) := hx.2.1

/-- Initial position `x t₀ = x₀`. -/
theorem apply_init (hx : IsIDGSolution f γ t₀ x₀ v₀ x) : x t₀ = x₀ := hx.2.2.1

/-- Initial right-hand velocity `derivWithin x (Set.Ici t₀) t₀ = v₀`. -/
theorem derivWithin_init (hx : IsIDGSolution f γ t₀ x₀ v₀ x) :
    derivWithin x (Set.Ici t₀) t₀ = v₀ := hx.2.2.2.1

/-- The damped inertial gradient ODE holds at every strict interior time `t > t₀`. -/
theorem ode_eq (hx : IsIDGSolution f γ t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv (deriv x) t + γ t • deriv x t + gradient f (x t) = 0 := hx.2.2.2.2 t ht

/-- Explicit acceleration `deriv (deriv x) t = -γ t • deriv x t - gradient f (x t)` for `t > t₀`. -/
theorem deriv_deriv_eq (hx : IsIDGSolution f γ t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv (deriv x) t = -γ t • deriv x t - gradient f (x t) := by
  have hode := hx.ode_eq ht
  rw [neg_smul]
  exact eq_of_sub_eq_zero (by rw [← hode]; abel)

/-- Continuity of the trajectory `x` on `Set.Ici t₀`. -/
theorem continuousOn (hx : IsIDGSolution f γ t₀ x₀ v₀ x) : ContinuousOn x (Set.Ici t₀) :=
  hx.contDiffOn_one.continuousOn

/-- Continuity of the right-hand velocity `derivWithin x (Set.Ici t₀)` on `Set.Ici t₀`. -/
theorem continuousOn_derivWithin (hx : IsIDGSolution f γ t₀ x₀ v₀ x) :
    ContinuousOn (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) :=
  hx.contDiffOn_one.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl

/-- Right-hand differentiability of `x` on `Set.Ici t₀` at every `t ∈ Set.Ici t₀`. -/
theorem hasDerivWithinAt (hx : IsIDGSolution f γ t₀ x₀ v₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt x (derivWithin x (Set.Ici t₀) t) (Set.Ici t₀) t :=
  (hx.contDiffOn_one.differentiableOn one_ne_zero t ht).hasDerivWithinAt

/-- Two-sided differentiability `HasDerivAt x (deriv x t) t` at every `t > t₀`. -/
theorem hasDerivAt (hx : IsIDGSolution f γ t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (deriv x t) t :=
  ((hx.contDiffOn_one.differentiableOn one_ne_zero).differentiableAt (Ici_mem_nhds ht)).hasDerivAt

/-- Agreement of `derivWithin x (Set.Ici t₀) t` with `deriv x t` for `t > t₀`. -/
theorem derivWithin_eq_deriv (hx : IsIDGSolution f γ t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    derivWithin x (Set.Ici t₀) t = deriv x t :=
  (hx.hasDerivAt ht).hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici t₀ t ht.le)

/-- Differentiability of `deriv x` at `t > t₀` with derivative given by the damped force. -/
theorem hasDerivAt_deriv (hx : IsIDGSolution f γ t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (deriv x) (-γ t • deriv x t - gradient f (x t)) t := by
  have hc1 : ContDiffOn ℝ 1 (deriv x) (Set.Ioi t₀) :=
    hx.contDiffOn_two.deriv_of_isOpen isOpen_Ioi (by decide : (1 : ℕ∞ω) + 1 ≤ 2)
  have hd := (hc1.differentiableOn one_ne_zero).differentiableAt (Ioi_mem_nhds ht)
  simpa only [hx.deriv_deriv_eq ht] using hd.hasDerivAt

/-- Differentiability of `derivWithin x (Set.Ici t₀)` at `t > t₀`. -/
theorem hasDerivAt_derivWithin (hx : IsIDGSolution f γ t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (derivWithin x (Set.Ici t₀))
      (-γ t • derivWithin x (Set.Ici t₀) t - gradient f (x t)) t := by
  have hev : derivWithin x (Set.Ici t₀) =ᶠ[𝓝 t] deriv x :=
    Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht) fun s hs ↦
      derivWithin_of_mem_nhds (Ici_mem_nhds hs)
  rw [derivWithin_of_mem_nhds (Ici_mem_nhds ht)]
  exact (hx.hasDerivAt_deriv ht).congr_of_eventuallyEq hev

/-- When `γ` is continuous on `Set.Ici t₀` and `gradient f` is continuous, the velocity
`derivWithin x (Set.Ici t₀)` has right-hand derivative
`-γ t • derivWithin x (Set.Ici t₀) t - gradient f (x t)` within `Set.Ici t₀` for all `t ≥ t₀`. -/
theorem hasDerivWithinAt_derivWithin (hx : IsIDGSolution f γ t₀ x₀ v₀ x)
    (hγ : ContinuousOn γ (Set.Ici t₀)) (hg : Continuous (gradient f)) {t : ℝ}
    (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (derivWithin x (Set.Ici t₀))
      (-γ t • derivWithin x (Set.Ici t₀) t - gradient f (x t)) (Set.Ici t₀) t := by
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
  · let v : ℝ → H := derivWithin x (Set.Ici t₀)
    let w : ℝ → H := fun s ↦ -γ s • v s - gradient f (x s)
    have hv_diff : DifferentiableOn ℝ v (Set.Ioi t₀) := fun s hs ↦
      (hx.hasDerivAt_derivWithin hs).differentiableAt.differentiableWithinAt
    have hv_lim : ContinuousWithinAt v (Set.Ioi t₀) t₀ :=
      (hx.continuousOn_derivWithin t₀ self_mem_Ici).mono Set.Ioi_subset_Ici_self
    have hw_cont : ContinuousOn w (Set.Ici t₀) :=
      (hγ.neg.smul hx.continuousOn_derivWithin).sub (hg.comp_continuousOn hx.continuousOn)
    have hw_lim : Tendsto w (𝓝[>] t₀) (𝓝 (w t₀)) :=
      (hw_cont t₀ self_mem_Ici).mono Set.Ioi_subset_Ici_self
    have hderiv_lim : Tendsto (fun s ↦ deriv v s) (𝓝[>] t₀) (𝓝 (w t₀)) :=
      hw_lim.congr' (Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
        (hx.hasDerivAt_derivWithin hs).deriv.symm)
    exact hasDerivWithinAt_Ici_of_tendsto_deriv hv_diff hv_lim self_mem_nhdsWithin hderiv_lim
  · exact (hx.hasDerivAt_derivWithin hgt).hasDerivWithinAt

end IsIDGSolution

/-- Global trajectory of the Asymptotically Vanishing Damping (`AVD_a`) system
`x''(t) + (a / t) • x'(t) + gradient f (x(t)) = 0` on `[t₀, +∞)`. -/
def IsAVDSolution (f : H → ℝ) (a t₀ : ℝ) (x₀ v₀ : H) (x : ℝ → H) : Prop :=
  IsIDGSolution f (fun t ↦ a / t) t₀ x₀ v₀ x

/-- Defining formula for `Papers.arxiv_2311_10053.IsAVDSolution`. -/
theorem isAVDSolution_def (f : H → ℝ) (a t₀ : ℝ) (x₀ v₀ : H) (x : ℝ → H) :
    IsAVDSolution f a t₀ x₀ v₀ x = IsIDGSolution f (fun t ↦ a / t) t₀ x₀ v₀ x := rfl

/-- Equivalence unfolding `Papers.arxiv_2311_10053.IsAVDSolution`. -/
@[simp, grind =] theorem isAVDSolution_iff {f : H → ℝ} {a t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H} :
    IsAVDSolution f a t₀ x₀ v₀ x ↔ IsIDGSolution f (fun t ↦ a / t) t₀ x₀ v₀ x := Iff.rfl

/-- View an `IsAVDSolution` directly as an `IsIDGSolution` with damping `t ↦ a / t`. -/
theorem IsAVDSolution.to_isIDGSolution {f : H → ℝ} {a t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hx : IsAVDSolution f a t₀ x₀ v₀ x) : IsIDGSolution f (fun t ↦ a / t) t₀ x₀ v₀ x := hx

end IDGAndAVD

section LDEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Lyapunov energy `f (x t) - fStar f + (1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2` along `x`. -/
noncomputable def ldEnergy (f : H → ℝ) (t₀ : ℝ) (x : ℝ → H) (t : ℝ) : ℝ :=
  f (x t) - fStar f + (1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2

/-- Defining formula for `Papers.arxiv_2311_10053.ldEnergy`. -/
theorem ldEnergy_def (f : H → ℝ) (t₀ : ℝ) (x : ℝ → H) (t : ℝ) :
    ldEnergy f t₀ x t = f (x t) - fStar f + (1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := rfl

/-- Pointwise evaluation formula for `Papers.arxiv_2311_10053.ldEnergy`. -/
theorem ldEnergy_apply (f : H → ℝ) (t₀ : ℝ) (x : ℝ → H) (t : ℝ) :
    ldEnergy f t₀ x t = f (x t) - fStar f + (1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := rfl

/-- For `t > t₀`, `ldEnergy f t₀ x t` uses the two-sided velocity `deriv x t`. -/
theorem ldEnergy_of_gt {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H} {t : ℝ} (ht : t₀ < t) :
    ldEnergy f t₀ x t = f (x t) - fStar f + (1 / 2) * ‖deriv x t‖ ^ 2 := by
  rw [ldEnergy_def, derivWithin_of_mem_nhds (Ici_mem_nhds ht)]

/-- Nonnegativity of `ldEnergy f t₀ x t` when `f` is bounded from below. -/
theorem ldEnergy_nonneg {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H} (hbdd : BddBelow (Set.range f))
    (t : ℝ) : 0 ≤ ldEnergy f t₀ x t := by
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := by positivity
  linarith [sub_fStar_nonneg hbdd (x t), ldEnergy_def f t₀ x t]

/-- The optimality gap `f (x t) - fStar f` never exceeds `ldEnergy f t₀ x t`. -/
theorem sub_fStar_le_ldEnergy {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H} {t : ℝ} :
    f (x t) - fStar f ≤ ldEnergy f t₀ x t := by
  have h2 : 0 ≤ (1 / 2 : ℝ) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := by positivity
  linarith [ldEnergy_def f t₀ x t]

/-- Kinetic-term bound `(1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 ≤ ldEnergy f t₀ x t`. -/
theorem half_norm_derivWithin_sq_le_ldEnergy {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H}
    (hbdd : BddBelow (Set.range f)) {t : ℝ} :
    (1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 ≤ ldEnergy f t₀ x t := by
  linarith [sub_fStar_nonneg hbdd (x t), ldEnergy_def f t₀ x t]

/-- Kinetic-term bound `(1 / 2) * ‖deriv x t‖ ^ 2 ≤ ldEnergy f t₀ x t` for `t > t₀`. -/
theorem half_norm_deriv_sq_le_ldEnergy_of_gt {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H}
    (hbdd : BddBelow (Set.range f)) {t : ℝ} (ht : t₀ < t) :
    (1 / 2) * ‖deriv x t‖ ^ 2 ≤ ldEnergy f t₀ x t := by
  rw [← derivWithin_of_mem_nhds (Ici_mem_nhds ht)]; exact half_norm_derivWithin_sq_le_ldEnergy hbdd

/-- Lyapunov zero-set characterization when `f` is bounded from below. -/
theorem ldEnergy_eq_zero_iff {f : H → ℝ} {t₀ : ℝ} {x : ℝ → H} (hbdd : BddBelow (Set.range f))
    {t : ℝ} : ldEnergy f t₀ x t = 0 ↔ x t ∈ argminSet f ∧ derivWithin x (Set.Ici t₀) t = 0 := by
  rw [ldEnergy_def, mem_argminSet_iff_apply_eq_fStar hbdd]
  have hgap : 0 ≤ f (x t) - fStar f := sub_fStar_nonneg hbdd (x t)
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := by positivity
  refine ⟨fun h0 ↦ ?_, fun ⟨hfx, hv⟩ ↦ by simp [hfx, hv]⟩
  exact ⟨sub_eq_zero.mp (by linarith), norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))⟩

/-- Congruence of `ldEnergy f t₀` for trajectories agreeing on `Set.Ici t₀`. -/
theorem ldEnergy_congr_Ici {f : H → ℝ} {t₀ : ℝ} {x y : ℝ → H}
    (hxy : Set.EqOn x y (Set.Ici t₀)) :
    Set.EqOn (ldEnergy f t₀ x) (ldEnergy f t₀ y) (Set.Ici t₀) := fun t ht ↦ by
  rw [ldEnergy_def, ldEnergy_def, hxy ht, derivWithin_congr hxy (hxy ht)]

/-- Restriction invariance of `ldEnergy` to `Set.Ici t₁` (`t₀ ≤ t₁`) when `x` is differentiable
within `Set.Ici t₀` at `t₁`. -/
theorem ldEnergy_restrict_Ici {f : H → ℝ} {t₀ t₁ : ℝ} {x : ℝ → H} (ht₀₁ : t₀ ≤ t₁)
    (hdiff : DifferentiableWithinAt ℝ x (Set.Ici t₀) t₁) {t : ℝ} (ht : t ∈ Set.Ici t₁) :
    ldEnergy f t₁ x t = ldEnergy f t₀ x t := by
  rw [ldEnergy_def, ldEnergy_def]
  rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
  · have hmono := hdiff.hasDerivWithinAt.mono (Set.Ici_subset_Ici.mpr ht₀₁)
    rw [hmono.derivWithin (uniqueDiffOn_Ici t₁ t₁ self_mem_Ici)]
  · rw [derivWithin_of_mem_nhds (Ici_mem_nhds hgt),
      derivWithin_of_mem_nhds (Ici_mem_nhds (lt_of_le_of_lt ht₀₁ hgt))]

end LDEnergy

section LDSolution

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Global trajectory of the closed-loop Lyapunov Damping (`LD`) ODE
`x''(t) + √(ldEnergy f t₀ x t) • x'(t) + gradient f (x(t)) = 0` on `[t₀, +∞)`. -/
def IsLDSolution (f : H → ℝ) (t₀ : ℝ) (x₀ v₀ : H) (x : ℝ → H) : Prop :=
  IsIDGSolution f (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) t₀ x₀ v₀ x

/-- Defining formula for `Papers.arxiv_2311_10053.IsLDSolution`. -/
theorem isLDSolution_def (f : H → ℝ) (t₀ : ℝ) (x₀ v₀ : H) (x : ℝ → H) :
    IsLDSolution f t₀ x₀ v₀ x =
      IsIDGSolution f (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) t₀ x₀ v₀ x := rfl

/-- Equivalence unfolding `Papers.arxiv_2311_10053.IsLDSolution`. -/
@[simp, grind =] theorem isLDSolution_iff {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H} :
    IsLDSolution f t₀ x₀ v₀ x ↔
      IsIDGSolution f (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) t₀ x₀ v₀ x := Iff.rfl

/-- At a differentiable global minimizer `x₀ ∈ argminSet f`, the constant trajectory `fun _ ↦ x₀`
is a global solution of the Lyapunov Damping system with zero initial velocity. -/
theorem isLDSolution_const_of_mem_argminSet {f : H → ℝ} {t₀ : ℝ} {x₀ : H}
    (hdf : DifferentiableAt ℝ f x₀) (hx₀ : x₀ ∈ argminSet f) :
    IsLDSolution f t₀ x₀ 0 (fun _ ↦ x₀) := by
  refine ⟨contDiffOn_const, contDiffOn_const, rfl, ?_, fun t _ ↦ ?_⟩
  · exact (hasDerivWithinAt_const t₀ (Set.Ici t₀) x₀).derivWithin
      (uniqueDiffOn_Ici t₀ t₀ self_mem_Ici)
  · simp [gradient_eq_zero_of_mem_argminSet hdf hx₀]

namespace IsLDSolution

section Projections

variable {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}

/-- View an `IsLDSolution` as an `IsIDGSolution` with damping `t ↦ √(ldEnergy f t₀ x t)`. -/
theorem to_isIDGSolution (hx : IsLDSolution f t₀ x₀ v₀ x) :
    IsIDGSolution f (fun t ↦ Real.sqrt (ldEnergy f t₀ x t)) t₀ x₀ v₀ x := hx

/-- Continuous differentiability (`C¹`) of `x` on `Set.Ici t₀`. -/
theorem contDiffOn_one (hx : IsLDSolution f t₀ x₀ v₀ x) : ContDiffOn ℝ 1 x (Set.Ici t₀) := hx.1

/-- Twice continuous differentiability (`C²`) of `x` on `Set.Ioi t₀`. -/
theorem contDiffOn_two (hx : IsLDSolution f t₀ x₀ v₀ x) : ContDiffOn ℝ 2 x (Set.Ioi t₀) := hx.2.1

/-- Initial position `x t₀ = x₀`. -/
theorem apply_init (hx : IsLDSolution f t₀ x₀ v₀ x) : x t₀ = x₀ := hx.2.2.1

/-- Initial right-hand velocity `derivWithin x (Set.Ici t₀) t₀ = v₀`. -/
theorem derivWithin_init (hx : IsLDSolution f t₀ x₀ v₀ x) :
    derivWithin x (Set.Ici t₀) t₀ = v₀ := hx.2.2.2.1

/-- Initial Lyapunov energy `ldEnergy f t₀ x t₀ = f x₀ - fStar f + (1 / 2) * ‖v₀‖ ^ 2`. -/
theorem ldEnergy_init (hx : IsLDSolution f t₀ x₀ v₀ x) :
    ldEnergy f t₀ x t₀ = f x₀ - fStar f + (1 / 2) * ‖v₀‖ ^ 2 := by
  rw [ldEnergy_def, hx.apply_init, hx.derivWithin_init]

/-- The Lyapunov Damping ODE holds at every strict interior time `t > t₀`. -/
theorem ode_eq (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv (deriv x) t + Real.sqrt (ldEnergy f t₀ x t) • deriv x t + gradient f (x t) = 0 :=
  hx.to_isIDGSolution.ode_eq ht

/-- Explicit acceleration formula for `t > t₀`. -/
theorem deriv_deriv_eq (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    deriv (deriv x) t = -Real.sqrt (ldEnergy f t₀ x t) • deriv x t - gradient f (x t) :=
  hx.to_isIDGSolution.deriv_deriv_eq ht

/-- Continuity of `x` on `Set.Ici t₀`. -/
theorem continuousOn (hx : IsLDSolution f t₀ x₀ v₀ x) : ContinuousOn x (Set.Ici t₀) :=
  hx.to_isIDGSolution.continuousOn

/-- Continuity of `derivWithin x (Set.Ici t₀)` on `Set.Ici t₀`. -/
theorem continuousOn_derivWithin (hx : IsLDSolution f t₀ x₀ v₀ x) :
    ContinuousOn (derivWithin x (Set.Ici t₀)) (Set.Ici t₀) :=
  hx.to_isIDGSolution.continuousOn_derivWithin

/-- Right-hand differentiability of `x` within `Set.Ici t₀` at `t ∈ Set.Ici t₀`. -/
theorem hasDerivWithinAt (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt x (derivWithin x (Set.Ici t₀) t) (Set.Ici t₀) t :=
  hx.to_isIDGSolution.hasDerivWithinAt ht

/-- Agreement of `derivWithin x (Set.Ici t₀) t` with `deriv x t` for `t > t₀`. -/
theorem derivWithin_eq_deriv (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    derivWithin x (Set.Ici t₀) t = deriv x t := hx.to_isIDGSolution.derivWithin_eq_deriv ht

/-- Two-sided differentiability `HasDerivAt x (deriv x t) t` for `t > t₀`. -/
theorem hasDerivAt (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt x (deriv x t) t := hx.to_isIDGSolution.hasDerivAt ht

/-- Two-sided differentiability of `deriv x` for `t > t₀`. -/
theorem hasDerivAt_deriv (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (deriv x) (-Real.sqrt (ldEnergy f t₀ x t) • deriv x t - gradient f (x t)) t :=
  hx.to_isIDGSolution.hasDerivAt_deriv ht

/-- Two-sided differentiability of `derivWithin x (Set.Ici t₀)` for `t > t₀`. -/
theorem hasDerivAt_derivWithin (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (derivWithin x (Set.Ici t₀))
      (-Real.sqrt (ldEnergy f t₀ x t) • derivWithin x (Set.Ici t₀) t - gradient f (x t)) t :=
  hx.to_isIDGSolution.hasDerivAt_derivWithin ht

/-- Continuity of `ldEnergy f t₀ x` on `Set.Ici t₀` whenever `f` is continuous. -/
theorem continuousOn_ldEnergy (hf : Continuous f) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    ContinuousOn (ldEnergy f t₀ x) (Set.Ici t₀) :=
  ((hf.comp_continuousOn hx.continuousOn).sub continuousOn_const).add
    (continuousOn_const.mul (hx.continuousOn_derivWithin.norm.pow 2))

/-- Right-hand differentiability of velocity on `Set.Ici t₀` when `f` is `C¹`. -/
theorem hasDerivWithinAt_derivWithin (hf_c1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (derivWithin x (Set.Ici t₀))
      (-Real.sqrt (ldEnergy f t₀ x t) • derivWithin x (Set.Ici t₀) t - gradient f (x t))
      (Set.Ici t₀) t :=
  hx.to_isIDGSolution.hasDerivWithinAt_derivWithin
    (Real.continuous_sqrt.comp_continuousOn (hx.continuousOn_ldEnergy hf_c1.continuous))
    (continuous_gradient_of_contDiff_one hf_c1) ht
end Projections

/-- Congruence of `IsLDSolution` under equality on `Set.Ici t₀`. -/
theorem congr_Ici {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x y : ℝ → H}
    (hxy : Set.EqOn x y (Set.Ici t₀)) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    IsLDSolution f t₀ x₀ v₀ y := by
  refine ⟨hx.contDiffOn_one.congr hxy.symm,
    hx.contDiffOn_two.congr (hxy.symm.mono Set.Ioi_subset_Ici_self),
    (hxy self_mem_Ici).symm.trans hx.apply_init,
    (derivWithin_congr hxy.symm (hxy self_mem_Ici).symm).trans hx.derivWithin_init, fun t ht ↦ ?_⟩
  have hev : x =ᶠ[𝓝 t] y := Filter.eventuallyEq_of_mem (Ici_mem_nhds ht) hxy
  have hdx : deriv x =ᶠ[𝓝 t] deriv y := hev.deriv
  dsimp only
  rw [← hxy ht.le, ← hev.deriv_eq, ← hdx.deriv_eq, ← ldEnergy_congr_Ici hxy ht.le]
  exact hx.ode_eq ht

/-- Restriction of `IsLDSolution` on `Set.Ici t₀` to any later ray `Set.Ici t₁` (`t₀ ≤ t₁`). -/
theorem restrict_Ici {f : H → ℝ} {t₀ t₁ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (ht₀₁ : t₀ ≤ t₁) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    IsLDSolution f t₁ (x t₁) (derivWithin x (Set.Ici t₀) t₁) x := by
  have hd₁ := (hx.hasDerivWithinAt ht₀₁).mono (Set.Ici_subset_Ici.mpr ht₀₁)
  refine ⟨hx.contDiffOn_one.mono (Set.Ici_subset_Ici.mpr ht₀₁),
    hx.contDiffOn_two.mono (Set.Ioi_subset_Ioi ht₀₁), rfl,
    hd₁.derivWithin (uniqueDiffOn_Ici t₁ t₁ self_mem_Ici), fun t ht ↦ ?_⟩
  dsimp only
  rw [ldEnergy_restrict_Ici ht₀₁ (hx.hasDerivWithinAt ht₀₁).differentiableWithinAt ht.le]
  exact hx.ode_eq (lt_of_le_of_lt ht₀₁ ht)

/-- Autonomous time-shift invariance of `IsLDSolution`: `t ↦ x (t - t₀ + s₀)` transports a
solution starting at `s₀` to a solution starting at `t₀` with identical initial state `(x₀, v₀)`. -/
theorem time_shift {f : H → ℝ} {s₀ t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}
    (hx : IsLDSolution f s₀ x₀ v₀ x) :
    IsLDSolution f t₀ x₀ v₀ (fun t ↦ x (t - t₀ + s₀)) := by
  let φ : ℝ → ℝ := fun t ↦ t - t₀ + s₀
  have hφ_cd : ContDiff ℝ 2 φ := (contDiff_id.sub contDiff_const).add contDiff_const
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ 1 t := fun t ↦ ((hasDerivAt_id t).sub_const t₀).add_const s₀
  have hmaps_Ici : Set.MapsTo φ (Set.Ici t₀) (Set.Ici s₀) := fun t ht ↦ by
    simp only [Set.mem_Ici, φ] at ht ⊢; linarith
  have hmaps_Ioi : Set.MapsTo φ (Set.Ioi t₀) (Set.Ioi s₀) := fun t ht ↦ by
    simp only [Set.mem_Ioi, φ] at ht ⊢; linarith
  have hdw : ∀ t ∈ Set.Ici t₀,
      derivWithin (fun s ↦ x (φ s)) (Set.Ici t₀) t = derivWithin x (Set.Ici s₀) (φ t) := by
    intro t ht
    have hcomp := (hx.hasDerivWithinAt (hmaps_Ici ht)).scomp t
      (hφ_deriv t).hasDerivWithinAt hmaps_Ici
    rw [one_smul] at hcomp
    exact hcomp.derivWithin (uniqueDiffOn_Ici t₀ t ht)
  have hE : ∀ t ∈ Set.Ici t₀,
      ldEnergy f t₀ (fun s ↦ x (φ s)) t = ldEnergy f s₀ x (φ t) := fun t ht ↦ by
    rw [ldEnergy_def, ldEnergy_def, hdw t ht]
  refine ⟨hx.contDiffOn_one.comp (hφ_cd.of_le one_le_two).contDiffOn hmaps_Ici,
    hx.contDiffOn_two.comp hφ_cd.contDiffOn hmaps_Ioi, by simpa [φ] using hx.apply_init,
    by simpa [φ, hx.derivWithin_init] using hdw t₀ self_mem_Ici, fun t ht ↦ ?_⟩
  have hφt : s₀ < φ t := hmaps_Ioi ht
  have hd1_ev : ∀ᶠ s in 𝓝 t, deriv (fun u ↦ x (φ u)) s = deriv x (φ s) := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    have hc := (hx.hasDerivAt (hmaps_Ioi hs)).scomp s (hφ_deriv s)
    rw [one_smul] at hc; exact hc.deriv
  have hd2_comp : HasDerivAt (fun s ↦ deriv x (φ s))
      (-Real.sqrt (ldEnergy f s₀ x (φ t)) • deriv x (φ t) - gradient f (x (φ t))) t := by
    have hc := (hx.hasDerivAt_deriv hφt).scomp t (hφ_deriv t); rwa [one_smul] at hc
  have hd2 : deriv (deriv (fun u ↦ x (φ u))) t = deriv (deriv x) (φ t) := by
    rw [(hd2_comp.congr_of_eventuallyEq hd1_ev).deriv, hx.deriv_deriv_eq hφt]
  change deriv (deriv (fun u ↦ x (φ u))) t +
      Real.sqrt (ldEnergy f t₀ (fun u ↦ x (φ u)) t) • deriv (fun u ↦ x (φ u)) t +
      gradient f (x (φ t)) = 0
  rw [hd2, hd1_ev.self_of_nhds, hE t ht.le]; exact hx.ode_eq hφt
end IsLDSolution
end LDSolution

/-! ### Asymptotic little-`o` characterization -/

section LittleO

/-- Asymptotic equivalence `(g =o[Filter.atTop] fun t ↦ 1 / t ^ α) ↔ Tendsto (fun t ↦ t ^ α * g t)
Filter.atTop (𝓝 0)` for real functions `g : ℝ → ℝ` and exponents `α : ℝ`. -/
theorem isLittleO_one_div_rpow_iff {g : ℝ → ℝ} {α : ℝ} :
    (g =o[Filter.atTop] fun t : ℝ ↦ 1 / t ^ α) ↔
      Filter.Tendsto (fun t : ℝ ↦ t ^ α * g t) Filter.atTop (𝓝 0) := by
  have hpos : ∀ᶠ t : ℝ in Filter.atTop, 1 / t ^ α = 0 → g t = 0 := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht h0
    exact absurd h0 (div_pos one_pos (Real.rpow_pos_of_pos (by linarith) α)).ne'
  rw [Asymptotics.isLittleO_iff_tendsto' hpos]
  have heq : (fun t : ℝ ↦ g t / (1 / t ^ α)) = fun t : ℝ ↦ t ^ α * g t := by
    ext t; simp [div_eq_mul_inv, mul_comm]
  rw [heq]
end LittleO

/-! ### Lyapunov energy dissipation and positivity dichotomy -/

section LyapunovIdentities

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

namespace IsLDSolution

variable {f : H → ℝ} {t₀ : ℝ} {x₀ v₀ : H} {x : ℝ → H}

/-- Exact right-hand derivative of the Lyapunov energy on `[t₀, +∞)` for `t ∈ Set.Ici t₀`. -/
theorem hasDerivWithinAt_ldEnergy (hf_c1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (ldEnergy f t₀ x)
      (-Real.sqrt (ldEnergy f t₀ x t) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) t := by
  let v : ℝ → H := derivWithin x (Set.Ici t₀)
  let γ : ℝ → ℝ := fun s ↦ Real.sqrt (ldEnergy f t₀ x s)
  have hf_diff : DifferentiableAt ℝ f (x t) := hf_c1.differentiable one_ne_zero (x t)
  have hgap : HasDerivWithinAt (fun s ↦ f (x s) - fStar f) ⟪gradient f (x t), v t⟫_ℝ
      (Set.Ici t₀) t := by
    have hcomp := hf_diff.hasGradientAt.hasFDerivAt.comp_hasDerivWithinAt t (hx.hasDerivWithinAt ht)
    simpa [Function.comp_def] using hcomp.sub_const (fStar f)
  have hv' := hx.hasDerivWithinAt_derivWithin hf_c1 ht
  have hkin : HasDerivWithinAt (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2)
      ⟪-γ t • v t - gradient f (x t), v t⟫_ℝ (Set.Ici t₀) t := by
    have hsq_eq : (fun s ↦ (1 / 2 : ℝ) * ‖v s‖ ^ 2) = fun s ↦ (1 / 2 : ℝ) * ⟪v s, v s⟫_ℝ := by
      ext s; rw [real_inner_self_eq_norm_sq]
    rw [hsq_eq]
    have hinn := (hv'.inner ℝ hv').const_mul (1 / 2 : ℝ)
    have hval : (1 / 2 : ℝ) *
        (⟪v t, -γ t • v t - gradient f (x t)⟫_ℝ + ⟪-γ t • v t - gradient f (x t), v t⟫_ℝ) =
        ⟪-γ t • v t - gradient f (x t), v t⟫_ℝ := by rw [real_inner_comm (v t)]; ring
    rwa [hval] at hinn
  have hsum := hgap.add hkin
  have hcancel : ⟪gradient f (x t), v t⟫_ℝ + ⟪-γ t • v t - gradient f (x t), v t⟫_ℝ =
      -γ t * ‖v t‖ ^ 2 := by
    rw [← inner_add_left, show gradient f (x t) + (-γ t • v t - gradient f (x t)) = -γ t • v t by
      abel, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
  rwa [hcancel] at hsum

/-- Two-sided derivative of `ldEnergy f t₀ x` for `t > t₀`. -/
theorem hasDerivAt_ldEnergy (hf_c1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (ldEnergy f t₀ x) (-Real.sqrt (ldEnergy f t₀ x t) * ‖deriv x t‖ ^ 2) t :=
  hx.derivWithin_eq_deriv ht ▸
    (hx.hasDerivWithinAt_ldEnergy hf_c1 ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Continuous differentiability (`C¹`) of `ldEnergy f t₀ x` on `Set.Ici t₀`. -/
theorem contDiffOn_ldEnergy (hf_c1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    ContDiffOn ℝ 1 (ldEnergy f t₀ x) (Set.Ici t₀) := by
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici t₀)]
  refine ⟨fun t ht ↦ (hx.hasDerivWithinAt_ldEnergy hf_c1 ht).differentiableWithinAt, ?_⟩
  have hcont : ContinuousOn
      (fun t ↦ -Real.sqrt (ldEnergy f t₀ x t) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) :=
    (Real.continuous_sqrt.comp_continuousOn (hx.continuousOn_ldEnergy hf_c1.continuous)).neg.mul
      (hx.continuousOn_derivWithin.norm.pow 2)
  exact hcont.congr fun t ht ↦
    (hx.hasDerivWithinAt_ldEnergy hf_c1 ht).derivWithin (uniqueDiffOn_Ici t₀ t ht)

/-- The Lyapunov energy `ldEnergy f t₀ x` is non-increasing (`AntitoneOn`) on `Set.Ici t₀`. -/
theorem antitoneOn_ldEnergy (hf_c1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    AntitoneOn (ldEnergy f t₀ x) (Set.Ici t₀) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (hx.continuousOn_ldEnergy hf_c1.continuous)
    (f' := fun t ↦ -Real.sqrt (ldEnergy f t₀ x t) * ‖deriv x t‖ ^ 2)
    (fun t ht ↦ ?_) (fun t _ ↦ ?_)
  · rw [interior_Ici] at ht ⊢; exact (hx.hasDerivAt_ldEnergy hf_c1 ht).hasDerivWithinAt
  · have hpos : 0 ≤ Real.sqrt (ldEnergy f t₀ x t) * ‖deriv x t‖ ^ 2 := by positivity
    linarith

/-- Energy bound `ldEnergy f t₀ x t ≤ ldEnergy f t₀ x t₀` for all `t ≥ t₀`. -/
theorem ldEnergy_le_init (hf_c1 : ContDiff ℝ 1 f) (hx : IsLDSolution f t₀ x₀ v₀ x)
    {t : ℝ} (ht : t₀ ≤ t) : ldEnergy f t₀ x t ≤ ldEnergy f t₀ x t₀ :=
  hx.antitoneOn_ldEnergy hf_c1 self_mem_Ici ht ht

/-- Exponential Grönwall-type lower bound on the Lyapunov energy on `[t₀, +∞)`. -/
theorem ldEnergy_ge_exp_mul (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    Real.exp (-2 * ∫ s in t₀..t, Real.sqrt (ldEnergy f t₀ x s)) * ldEnergy f t₀ x t₀ ≤
      ldEnergy f t₀ x t := by
  let gExt : ℝ → ℝ := fun u ↦ Real.sqrt (ldEnergy f t₀ x (max u t₀))
  have hgExt_cont : Continuous gExt :=
    Real.continuous_sqrt.comp <| (hx.continuousOn_ldEnergy hf_c1.continuous).comp_continuous
      (continuous_id.max continuous_const) fun u ↦ le_max_right u t₀
  let I : ℝ → ℝ := fun s ↦ ∫ u in t₀..s, gExt u
  have hI_deriv : ∀ s : ℝ, HasDerivAt I (gExt s) s := fun s ↦
    (hgExt_cont.integral_hasStrictDerivAt t₀ s).hasDerivAt
  have hI_cont : Continuous I := continuous_iff_continuousAt.mpr fun s ↦ (hI_deriv s).continuousAt
  let G : ℝ → ℝ := fun s ↦ Real.exp (2 * I s) * ldEnergy f t₀ x s
  have hG_cont : ContinuousOn G (Set.Ici t₀) :=
    (Real.continuous_exp.comp (continuous_const.mul hI_cont)).continuousOn.mul
      (hx.continuousOn_ldEnergy hf_c1.continuous)
  have hG_mono : MonotoneOn G (Set.Ici t₀) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici t₀) hG_cont
      (f' := fun s ↦ 2 * Real.exp (2 * I s) * Real.sqrt (ldEnergy f t₀ x s) *
        (f (x s) - fStar f)) (fun s hs ↦ ?_) (fun s _ ↦ ?_)
    · rw [interior_Ici] at hs ⊢
      have hexp : HasDerivAt (fun u ↦ Real.exp (2 * I u)) (Real.exp (2 * I s) * (2 * gExt s)) s :=
        ((hI_deriv s).const_mul 2).exp
      have hprod := hexp.mul (hx.hasDerivAt_ldEnergy hf_c1 hs)
      have hg_eq : gExt s = Real.sqrt (ldEnergy f t₀ x s) := by simp [gExt, max_eq_left hs.le]
      have hval : Real.exp (2 * I s) * (2 * gExt s) * ldEnergy f t₀ x s +
          Real.exp (2 * I s) * (-Real.sqrt (ldEnergy f t₀ x s) * ‖deriv x s‖ ^ 2) =
          2 * Real.exp (2 * I s) * Real.sqrt (ldEnergy f t₀ x s) * (f (x s) - fStar f) := by
        rw [hg_eq, ldEnergy_of_gt hs]; ring
      exact (hval ▸ hprod).hasDerivWithinAt
    · have hgap := sub_fStar_nonneg hbdd (x s); positivity
  have hGt₀ : G t₀ = ldEnergy f t₀ x t₀ := by simp [G, I]
  have hI_eq : I t = ∫ s in t₀..t, Real.sqrt (ldEnergy f t₀ x s) := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [Set.uIcc_of_le (Set.mem_Ici.mp ht)] at hs
    simp [gExt, max_eq_left hs.1]
  have hle : ldEnergy f t₀ x t₀ ≤
      Real.exp (2 * ∫ s in t₀..t, Real.sqrt (ldEnergy f t₀ x s)) * ldEnergy f t₀ x t := by
    simpa [G, hGt₀, hI_eq] using hG_mono self_mem_Ici ht (Set.mem_Ici.mp ht)
  have hmul := mul_le_mul_of_nonneg_left hle
    (Real.exp_pos (-2 * ∫ s in t₀..t, Real.sqrt (ldEnergy f t₀ x s))).le
  have hexp_one : Real.exp (-2 * ∫ s in t₀..t, Real.sqrt (ldEnergy f t₀ x s)) *
      Real.exp (2 * ∫ s in t₀..t, Real.sqrt (ldEnergy f t₀ x s)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  rwa [← mul_assoc, hexp_one, one_mul] at hmul

/-- Stationarity from zero initial energy on `[t₀, +∞)`. -/
theorem eq_init_of_ldEnergy_init_eq_zero (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) (h0 : ldEnergy f t₀ x t₀ = 0) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    ldEnergy f t₀ x t = 0 ∧ derivWithin x (Set.Ici t₀) t = 0 ∧ x t = x₀ := by
  have hEt : ∀ s ∈ Set.Ici t₀, ldEnergy f t₀ x s = 0 := fun s hs ↦
    le_antisymm ((hx.ldEnergy_le_init hf_c1 hs).trans_eq h0) (ldEnergy_nonneg hbdd s)
  have hv0 : ∀ s ∈ Set.Ici t₀, derivWithin x (Set.Ici t₀) s = 0 := fun s hs ↦
    ((ldEnergy_eq_zero_iff hbdd).mp (hEt s hs)).2
  have hconst : x t = x t₀ :=
    (convex_Ici t₀).is_const_of_fderivWithin_eq_zero
      (hx.contDiffOn_one.differentiableOn one_ne_zero)
      (fun s hs ↦ by
        have hd0 : HasDerivWithinAt x 0 (Set.Ici t₀) s := by
          simpa only [hv0 s hs] using hx.hasDerivWithinAt hs
        simpa using hd0.hasFDerivWithinAt.fderivWithin (uniqueDiffOn_Ici t₀ s hs))
      ht self_mem_Ici
  exact ⟨hEt t ht, hv0 t ht, hconst.trans hx.apply_init⟩

/-- Strict positivity propagation: `0 < ldEnergy f t₀ x t₀ → 0 < ldEnergy f t₀ x t` for `t ≥ t₀`. -/
theorem ldEnergy_pos_of_init_pos (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) (hpos : 0 < ldEnergy f t₀ x t₀)
    {t : ℝ} (ht : t ∈ Set.Ici t₀) : 0 < ldEnergy f t₀ x t :=
  lt_of_lt_of_le (mul_pos (Real.exp_pos _) hpos) (hx.ldEnergy_ge_exp_mul hf_c1 hbdd ht)

/-- Any non-constant `LD` trajectory on `[t₀, +∞)` has strictly positive energy for all `t ≥ t₀`. -/
theorem ldEnergy_pos_of_nonconstant (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) (hnc : ∃ t ∈ Set.Ici t₀, x t ≠ x₀) :
    0 < ldEnergy f t₀ x t₀ ∧ ∀ t ∈ Set.Ici t₀, 0 < ldEnergy f t₀ x t := by
  have h0_pos : 0 < ldEnergy f t₀ x t₀ := by
    rcases eq_or_lt_of_le (ldEnergy_nonneg (t₀ := t₀) (x := x) hbdd t₀) with h0 | hpos
    · obtain ⟨s, hs, hxs⟩ := hnc
      exact absurd (hx.eq_init_of_ldEnergy_init_eq_zero hf_c1 hbdd h0.symm hs).2.2 hxs
    · exact hpos
  exact ⟨h0_pos, fun t ht ↦ hx.ldEnergy_pos_of_init_pos hf_c1 hbdd h0_pos ht⟩

/-- Right-hand derivative of the Lyapunov damping `s ↦ √(ldEnergy f t₀ x s)` on `[t₀, +∞)`. -/
theorem hasDerivWithinAt_sqrt_ldEnergy (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t ∈ Set.Ici t₀) :
    HasDerivWithinAt (fun s ↦ Real.sqrt (ldEnergy f t₀ x s))
      (-(1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) t := by
  rcases eq_or_lt_of_le (ldEnergy_nonneg (t₀ := t₀) (x := x) hbdd t₀) with h0 | hpos
  · have hstat : ∀ s ∈ Set.Ici t₀,
        ldEnergy f t₀ x s = 0 ∧ derivWithin x (Set.Ici t₀) s = 0 ∧ x s = x₀ :=
      fun s hs ↦ hx.eq_init_of_ldEnergy_init_eq_zero hf_c1 hbdd h0.symm hs
    have hd : HasDerivWithinAt (fun s ↦ Real.sqrt (ldEnergy f t₀ x s)) 0 (Set.Ici t₀) t :=
      (hasDerivWithinAt_const t (Set.Ici t₀) (0 : ℝ)).congr
        (fun s hs ↦ by rw [(hstat s hs).1, Real.sqrt_zero])
        (by rw [(hstat t ht).1, Real.sqrt_zero])
    simpa only [(hstat t ht).2.1, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, mul_zero] using hd
  · have ht_pos : 0 < ldEnergy f t₀ x t := hx.ldEnergy_pos_of_init_pos hf_c1 hbdd hpos ht
    have hsqrt := (hx.hasDerivWithinAt_ldEnergy hf_c1 ht).sqrt ht_pos.ne'
    have hsimp : (-Real.sqrt (ldEnergy f t₀ x t) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) /
        (2 * Real.sqrt (ldEnergy f t₀ x t)) = -(1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2 := by
      have hne : Real.sqrt (ldEnergy f t₀ x t) ≠ 0 := (Real.sqrt_pos.mpr ht_pos).ne'
      field_simp
    rwa [hsimp] at hsqrt

/-- Two-sided derivative of `s ↦ √(ldEnergy f t₀ x s)` at `t > t₀`. -/
theorem hasDerivAt_sqrt_ldEnergy (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ < t) :
    HasDerivAt (fun s ↦ Real.sqrt (ldEnergy f t₀ x s)) (-(1 / 2) * ‖deriv x t‖ ^ 2) t :=
  hx.derivWithin_eq_deriv ht ▸
    (hx.hasDerivWithinAt_sqrt_ldEnergy hf_c1 hbdd ht.le).hasDerivAt (Ici_mem_nhds ht)

/-- Integrated squared right-velocity identity on `[t₀, t]` (`t₀ ≤ t`). -/
theorem integral_norm_derivWithin_sq_eq (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ∫ s in t₀..t, ‖derivWithin x (Set.Ici t₀) s‖ ^ 2 =
      2 * Real.sqrt (ldEnergy f t₀ x t₀) - 2 * Real.sqrt (ldEnergy f t₀ x t) := by
  let F : ℝ → ℝ := fun s ↦ -2 * Real.sqrt (ldEnergy f t₀ x s)
  have hF_cont : ContinuousOn F (Set.Icc t₀ t) :=
    (continuousOn_const.mul <| Real.continuous_sqrt.comp_continuousOn
      (hx.continuousOn_ldEnergy hf_c1.continuous)).mono Set.Icc_subset_Ici_self
  have hF_deriv : ∀ s ∈ Set.Ioo t₀ t,
      HasDerivWithinAt F (‖derivWithin x (Set.Ici t₀) s‖ ^ 2) (Set.Ioi s) s := by
    intro s hs
    have hd := (hx.hasDerivAt_sqrt_ldEnergy hf_c1 hbdd hs.1).const_mul (-2 : ℝ)
    rw [← hx.derivWithin_eq_deriv hs.1] at hd
    have hval : (-2 : ℝ) * (-(1 / 2) * ‖derivWithin x (Set.Ici t₀) s‖ ^ 2) =
        ‖derivWithin x (Set.Ici t₀) s‖ ^ 2 := by ring
    exact (hval ▸ hd).hasDerivWithinAt
  have hint : IntervalIntegrable (fun s ↦ ‖derivWithin x (Set.Ici t₀) s‖ ^ 2)
      MeasureTheory.volume t₀ t := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le ht]
    exact (hx.continuousOn_derivWithin.norm.pow 2).mono Set.Icc_subset_Ici_self
  have hftc := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht hF_cont hF_deriv hint
  dsimp [F] at hftc; linarith

/-- Integrated squared velocity identity on `[t₀, t]` (`t₀ ≤ t`) in terms of `deriv x`. -/
theorem integral_norm_deriv_sq_eq (hf_c1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    (hx : IsLDSolution f t₀ x₀ v₀ x) {t : ℝ} (ht : t₀ ≤ t) :
    ∫ s in t₀..t, ‖deriv x s‖ ^ 2 =
      2 * Real.sqrt (ldEnergy f t₀ x t₀) - 2 * Real.sqrt (ldEnergy f t₀ x t) := by
  have hcongr : ∫ s in t₀..t, ‖deriv x s‖ ^ 2 =
      ∫ s in t₀..t, ‖derivWithin x (Set.Ici t₀) s‖ ^ 2 := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
      rw [hx.derivWithin_eq_deriv hs.1]
  rw [hcongr, hx.integral_norm_derivWithin_sq_eq hf_c1 hbdd ht]

/-- Bundled Lyapunov regularity, dissipation, monotonicity, and integral identities under
`IsSmoothConvexLowerBounded f`. -/
theorem lyapunov_ldEnergy (hf : IsSmoothConvexLowerBounded f) (hx : IsLDSolution f t₀ x₀ v₀ x) :
    ContDiffOn ℝ 1 (ldEnergy f t₀ x) (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt (ldEnergy f t₀ x)
        (-Real.sqrt (ldEnergy f t₀ x t) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) t) ∧
      AntitoneOn (ldEnergy f t₀ x) (Set.Ici t₀) ∧
      (∀ t ∈ Set.Ici t₀, HasDerivWithinAt (fun s ↦ Real.sqrt (ldEnergy f t₀ x s))
        (-(1 / 2) * ‖derivWithin x (Set.Ici t₀) t‖ ^ 2) (Set.Ici t₀) t) ∧
      ∀ t ≥ t₀, ∫ s in t₀..t, ‖derivWithin x (Set.Ici t₀) s‖ ^ 2 =
        2 * Real.sqrt (ldEnergy f t₀ x t₀) - 2 * Real.sqrt (ldEnergy f t₀ x t) :=
  ⟨hx.contDiffOn_ldEnergy hf.contDiff, fun _ ht ↦ hx.hasDerivWithinAt_ldEnergy hf.contDiff ht,
    hx.antitoneOn_ldEnergy hf.contDiff,
    fun _ ht ↦ hx.hasDerivWithinAt_sqrt_ldEnergy hf.contDiff hf.bddBelow ht,
    fun _ ht ↦ hx.integral_norm_derivWithin_sq_eq hf.contDiff hf.bddBelow ht⟩
end IsLDSolution
end LyapunovIdentities
end Papers.arxiv_2311_10053
