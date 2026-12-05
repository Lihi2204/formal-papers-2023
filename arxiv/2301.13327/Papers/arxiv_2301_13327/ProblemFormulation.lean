module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Yalçın Kaya, Helmut Maurer,
   "Optimization Over the Pareto Front of Nonconvex Multi-objective Optimal Control Problems",
   arXiv:2301.13327, https://arxiv.org/abs/2301.13327. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.W1InfInterval
public import PaperLib.Optimization.Multiobjective.LocalCriticality
public import PaperLib.Optimization.Multiobjective.WeightedConstraint
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Multi-Objective Optimal Control Problem, Chebyshev Scalarization, and Bi-Level Formulation

This module formalizes Section 2 of Kaya and Maurer, *Optimization Over the Pareto Front of
Nonconvex
Multi-objective Optimal Control Problems* (`arXiv:2301.13327`):

- **Constrained and time-delayed multi-objective optimal control `(OCP)`**: trajectory carrier
  `Trajectory n m` on `EuclideanSpace ℝ (Fin n)` and `EuclideanSpace ℝ (Fin m)` with free or
  bounded terminal time `t_f ∈ [0, t_f^{max}]`, feasible trajectory set `feasibleSet` requiring
  $x \in W^{1,\infty}(0, t_f; \mathbb{R}^n)$ (`AbsolutelyContinuousOnInterval x 0 t_f` and
  `MemLp (deriv x) ⊤ (volume.restrict (Icc 0 t_f))`), `ContinuousOn x (Icc (-d_x) t_f)`, and
  $u \in L^\infty(0, t_f; \mathbb{R}^m)$ (`MemLp u ⊤ (volume.restrict (Icc 0 t_f))`), together with
  state and control delays `(d_x, d_u)`, initial history functions `(x₀, u₀)`, endpoint equality
  and inequality constraints `(θ, θ̃)`, mixed control-state constraints `C`, and pure state
  constraints `S`, plus the undelayed specialization `undelayedFeasibleSet` and canonical
  `Sobolev.W1InfVec` / `MeasureTheory.Lp` bridges (`existsUnique_w1InfVec_of_mem_feasibleSet`,
  `existsUnique_lpControl_of_mem_feasibleSet`).
- **Pareto optimality and Chebyshev scalarization `(P_w)`**: connection of the Mayer objective
  vector `mayerObj` to `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
  `Multiobjective.paretoSet`, `Multiobjective.paretoFront`, `Multiobjective.weakParetoSet`, and
  `Multiobjective.weakParetoFront`, plus Theorem 1 characterizing
  weak Pareto minima via positive-simplex weighted Chebyshev scalarization
  (`weakPareto_iff_exists_posWeights_chebyshev` and utopian-shifted
  `weakPareto_iff_exists_posWeights_utopiaChebyshev`), and unique-minimizer strong Pareto
  sufficiency (`isEfficient_of_unique_chebyshevMin`).
- **Goal-attainment / Pascoletti–Serafini reformulation `(OCP_w)` and bi-level `(OPF)`**:
  exact epigraph equivalences (`chebyshevMin_iff_goalAttainmentMin`,
  `chebyshevMin_mem_iff_goalAttainmentOptimal`, `goalAttainmentOptimal_iff`) between `(P_w)` and
  `(OCP_w)`, reduction of the bi-level optimization-over-the-Pareto-front problem `(OPF)`
  (`IsOPFOptimal`) to scalar weight optimization (`isOPFOptimal_iff_isMinOn_reduced`), and
  unconditional non-degenerate feasibility and optimality witnesses
  (`exists_delayed_feasible_trajectories_witness`, `exists_isOPFOptimal_witness`).

## Main declarations

- `Trajectory`, `feasibleSet`, `mem_feasibleSet_iff`, `undelayedFeasibleSet`,
  `mem_undelayedFeasibleSet_iff`, `existsUnique_w1InfVec_of_mem_feasibleSet`,
  `existsUnique_lpControl_of_mem_feasibleSet`.
- `mayerObj`, `chebyshevScalarObj`, `utopiaChebyshevScalarObj`.
- `weakPareto_iff_exists_posWeights_chebyshev`,
  `weakPareto_iff_exists_posWeights_utopiaChebyshev`,
  `isEfficient_of_unique_chebyshevMin`.
- `IsGoalAttainmentFeasible`, `chebyshevMin_iff_goalAttainmentMin`,
  `chebyshevMin_mem_iff_goalAttainmentOptimal`, `goalAttainmentOptimal_iff`.
- `IsOPFOptimal`, `isOPFOptimal_def`, `isOPFOptimal_iff_isMinOn_reduced`.
- `exists_delayed_feasible_trajectories_witness`, `exists_isOPFOptimal_witness`.

## Source correspondence

- `optim_over_PF.tex` (`arXiv:2301.13327`, Section 2):
  - Problem `(OCP)` and delayed dynamics `\label{delayed_ODE}` (`\label{delayed_ODEa}`–`c`) and
    feasible set `X` in $W^{1,\infty} \times L^\infty \times \mathbb{R}_+$: `Trajectory`,
    `feasibleSet`, `undelayedFeasibleSet`, `existsUnique_w1InfVec_of_mem_feasibleSet`,
    `existsUnique_lpControl_of_mem_feasibleSet`.
  - Pareto minimum, weak Pareto minimum, Pareto set, and Pareto front: `mayerObj` composed with
    `Multiobjective.IsEfficient`, `Multiobjective.IsWeaklyEfficient`,
    `Multiobjective.paretoSet`, `Multiobjective.paretoFront`,
    `Multiobjective.weakParetoSet`, `Multiobjective.weakParetoFront`.
  - Scalarized problem `(P_w)` and Theorem 1:
    `chebyshevScalarObj`, `utopiaChebyshevScalarObj`,
    `weakPareto_iff_exists_posWeights_chebyshev`,
    `weakPareto_iff_exists_posWeights_utopiaChebyshev`,
    `isEfficient_of_unique_chebyshevMin`.
  - Goal-attainment / Pascoletti–Serafini reformulation `(OCP_w)`:
    `IsGoalAttainmentFeasible`, `chebyshevMin_iff_goalAttainmentMin`,
    `chebyshevMin_mem_iff_goalAttainmentOptimal`, `goalAttainmentOptimal_iff`.
  - Bi-level problem `(OPF)`: `IsOPFOptimal`,
    `isOPFOptimal_iff_isMinOn_reduced`, `exists_isOPFOptimal_witness`.

## Formalization Notes

- Theorem 1 (`\label{scalar_theorem}`, lines 177 and 227–229): Section 2.1 assumes only
  nonnegativity `φ_i(x(t_f), t_f) ≥ 0`, under which weak Pareto minima with a zero coordinate
  need not minimize `(P_w)` for any strictly positive weight vector `w ∈ posSimplexSet (Fin r)`.
  Requiring strict positivity `0 < φ_i(x(t_f), t_f)` (or subtracting utopian values
  `β*_i = φ*_i - η_i` with `η_i > 0` as in Section 2.2) restores the equivalence; see
  `Papers.arxiv-2301.13327.SourceErrataCounterexamples` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory Set Multiobjective

namespace Papers.arxiv_2301_13327

/-! ### Trajectory spaces and feasible sets for `(OCP)` and delayed `(OCP)` -/

section FeasibleSets

/-- A control-state-horizon triplet `(x, u, t_f)` with state trajectory
`x : ℝ → EuclideanSpace ℝ (Fin n)`, control trajectory `u : ℝ → EuclideanSpace ℝ (Fin m)`,
and terminal time `t_f : ℝ`. -/
abbrev Trajectory (n m : ℕ) : Type :=
  (ℝ → EuclideanSpace ℝ (Fin n)) × (ℝ → EuclideanSpace ℝ (Fin m)) × ℝ

/-- Feasible set `X` of the constrained time-delayed multi-objective optimal control problem
`(OCP)` with state delay `d_x ≥ 0`, control delay `d_u ≥ 0`, terminal time bound `t_f ≤ t_f_max`,
state regularity $x \in W^{1,\infty}(0, t_f; \mathbb{R}^n)$
(`AbsolutelyContinuousOnInterval x 0 t_f` and `MemLp (deriv x) ⊤ (volume.restrict (Icc 0 t_f))`)
with `ContinuousOn x (Icc (-d_x) t_f)`, control regularity
$u \in L^\infty(0, t_f; \mathbb{R}^m)$ (`MemLp u ⊤ (volume.restrict (Icc 0 t_f))`),
initial history functions `(x₀, u₀)`, delayed dynamics `f`, endpoint equality constraints `θ = 0`,
endpoint inequality constraints `θ̃ ≤ 0`, mixed control-state constraints `C ≤ 0` a.e. on
`[0, t_f]`, and pure state constraints `S ≤ 0` everywhere on `[0, t_f]`. -/
def feasibleSet {n m p₁ p₂ p₃ p₄ : ℕ}
    (t_f_max d_x d_u : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (x₀ : ℝ → EuclideanSpace ℝ (Fin n))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin m))
    (θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₁ → ℝ)
    (θtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₂ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → Fin p₃ → ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ → Fin p₄ → ℝ) : Set (Trajectory n m) :=
  {z |
    let x := z.1
    let u := z.2.1
    let t_f := z.2.2
    0 ≤ t_f ∧ t_f ≤ t_f_max ∧
    AbsolutelyContinuousOnInterval x 0 t_f ∧
    MemLp (deriv x) ⊤ (volume.restrict (Icc 0 t_f)) ∧
    ContinuousOn x (Icc (-d_x) t_f) ∧
    MemLp u ⊤ (volume.restrict (Icc 0 t_f)) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 t_f),
      HasDerivAt x (f (x t) (x (t - d_x)) (u t) (u (t - d_u)) t) t) ∧
    (∀ t ∈ Icc (-d_x) 0, x t = x₀ t) ∧
    (∀ t ∈ Ico (-d_u) 0, u t = u₀ t) ∧
    (∀ k, θ (x 0) (x t_f) t_f k = 0) ∧
    (∀ k, θtilde (x 0) (x t_f) t_f k ≤ 0) ∧
    (∀ᵐ t ∂volume.restrict (Icc 0 t_f), ∀ k, C (x t) (u t) t k ≤ 0) ∧
    (∀ t ∈ Icc 0 t_f, ∀ k, S (x t) t k ≤ 0)}

/-- Membership characterization for `feasibleSet`. -/
theorem mem_feasibleSet_iff {n m p₁ p₂ p₃ p₄ : ℕ}
    {t_f_max d_x d_u : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₁ → ℝ}
    {θtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₂ → ℝ}
    {C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → Fin p₃ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ → Fin p₄ → ℝ}
    {z : Trajectory n m} :
    z ∈ feasibleSet t_f_max d_x d_u f x₀ u₀ θ θtilde C S ↔
      0 ≤ z.2.2 ∧ z.2.2 ≤ t_f_max ∧
      AbsolutelyContinuousOnInterval z.1 0 z.2.2 ∧
      MemLp (deriv z.1) ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      ContinuousOn z.1 (Icc (-d_x) z.2.2) ∧
      MemLp z.2.1 ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2),
        HasDerivAt z.1 (f (z.1 t) (z.1 (t - d_x)) (z.2.1 t) (z.2.1 (t - d_u)) t) t) ∧
      (∀ t ∈ Icc (-d_x) 0, z.1 t = x₀ t) ∧
      (∀ t ∈ Ico (-d_u) 0, z.2.1 t = u₀ t) ∧
      (∀ k, θ (z.1 0) (z.1 z.2.2) z.2.2 k = 0) ∧
      (∀ k, θtilde (z.1 0) (z.1 z.2.2) z.2.2 k ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2), ∀ k, C (z.1 t) (z.2.1 t) t k ≤ 0) ∧
      (∀ t ∈ Icc 0 z.2.2, ∀ k, S (z.1 t) t k ≤ 0) :=
  Iff.rfl

/-- Undelayed specialization of the feasible set `X` for `(OCP)` without time delays (`d_x = 0`,
`d_u = 0`), with dynamics `ẋ(t) = f₀(x(t), u(t), t)` and initial condition `x(0) = x_init`. -/
def undelayedFeasibleSet {n m p₁ p₂ p₃ p₄ : ℕ}
    (t_f_max : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (x_init : EuclideanSpace ℝ (Fin n))
    (θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₁ → ℝ)
    (θtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₂ → ℝ)
    (C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → Fin p₃ → ℝ)
    (S : EuclideanSpace ℝ (Fin n) → ℝ → Fin p₄ → ℝ) : Set (Trajectory n m) :=
  feasibleSet t_f_max 0 0 (fun x _ u _ t ↦ f₀ x u t) (fun _ ↦ x_init) (fun _ ↦ 0)
    θ θtilde C S

/-- Membership in `undelayedFeasibleSet` simplifies the initial history conditions to
`z.1 0 = x_init` and empty control history `Ico 0 0 = ∅`. -/
theorem mem_undelayedFeasibleSet_iff {n m p₁ p₂ p₃ p₄ : ℕ}
    {t_f_max : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x_init : EuclideanSpace ℝ (Fin n)}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₁ → ℝ}
    {θtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₂ → ℝ}
    {C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → Fin p₃ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ → Fin p₄ → ℝ}
    {z : Trajectory n m} :
    z ∈ undelayedFeasibleSet t_f_max f₀ x_init θ θtilde C S ↔
      0 ≤ z.2.2 ∧ z.2.2 ≤ t_f_max ∧
      AbsolutelyContinuousOnInterval z.1 0 z.2.2 ∧
      MemLp (deriv z.1) ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      ContinuousOn z.1 (Icc 0 z.2.2) ∧
      MemLp z.2.1 ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2), HasDerivAt z.1 (f₀ (z.1 t) (z.2.1 t) t) t) ∧
      z.1 0 = x_init ∧
      (∀ k, θ (z.1 0) (z.1 z.2.2) z.2.2 k = 0) ∧
      (∀ k, θtilde (z.1 0) (z.1 z.2.2) z.2.2 k ≤ 0) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2), ∀ k, C (z.1 t) (z.2.1 t) t k ≤ 0) ∧
      (∀ t ∈ Icc 0 z.2.2, ∀ k, S (z.1 t) t k ≤ 0) := by
  simp only [undelayedFeasibleSet, mem_feasibleSet_iff, neg_zero, Icc_self,
    mem_singleton_iff, forall_eq, Ico_self, mem_empty_iff_false, IsEmpty.forall_iff, forall_const,
    true_and]

/-- Canonical Sobolev $W^{1,\infty}((0, t_f); \mathbb{R}^n)$ state-trajectory bridge:
for any feasible trajectory `z = (x, u, t_f)` with `0 < t_f`, there exists a unique element
`w : Sobolev.W1InfVec 0 t_f (Fin n)` whose continuous representative agrees with `x` on
`[0, t_f]`, whose $L^\infty$ value agrees a.e. on `(0, t_f)` with `x`, and whose $L^\infty$ weak
derivative agrees a.e. on `(0, t_f)` with `deriv x`. -/
theorem existsUnique_w1InfVec_of_mem_feasibleSet {n m p₁ p₂ p₃ p₄ : ℕ}
    {t_f_max d_x d_u : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₁ → ℝ}
    {θtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₂ → ℝ}
    {C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → Fin p₃ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ → Fin p₄ → ℝ}
    {z : Trajectory n m}
    (hz : z ∈ feasibleSet t_f_max d_x d_u f x₀ u₀ θ θtilde C S)
    (htf : 0 < z.2.2) :
    ∃! w : Sobolev.W1InfVec 0 z.2.2 (Fin n),
      (∀ t : Icc 0 z.2.2, Sobolev.vecIntervalRepL htf (Fin n) w t = z.1 t) ∧
      Sobolev.vecValueLpL 0 z.2.2 (Fin n) w =ᵐ[volume.restrict (Ioo 0 z.2.2)] z.1 ∧
      Sobolev.vecDerivLpL 0 z.2.2 (Fin n) w =ᵐ[volume.restrict (Ioo 0 z.2.2)] deriv z.1 := by
  rw [mem_feasibleSet_iff] at hz
  rcases hz with ⟨_, _, hx_ac, hdx, -⟩
  rw [← restrict_Ioo_eq_restrict_Icc] at hdx
  exact Sobolev.existsUnique_w1InfVec_of_ac htf hx_ac hdx

/-- Canonical Bochner $L^\infty((0, t_f); \mathbb{R}^m)$ control-trajectory bridge:
for any feasible trajectory `z = (x, u, t_f)`, the control component `u` determines via
`MemLp.toLp` a unique equivalence class
`uLp : MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) ⊤ (volume.restrict (Icc 0 t_f))` agreeing with
`u` a.e. on `[0, t_f]`. -/
theorem existsUnique_lpControl_of_mem_feasibleSet {n m p₁ p₂ p₃ p₄ : ℕ}
    {t_f_max d_x d_u : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    {x₀ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin m)}
    {θ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₁ → ℝ}
    {θtilde : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ → Fin p₂ → ℝ}
    {C : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → Fin p₃ → ℝ}
    {S : EuclideanSpace ℝ (Fin n) → ℝ → Fin p₄ → ℝ}
    {z : Trajectory n m}
    (hz : z ∈ feasibleSet t_f_max d_x d_u f x₀ u₀ θ θtilde C S) :
    ∃! uLp : MeasureTheory.Lp (EuclideanSpace ℝ (Fin m)) ⊤
        (volume.restrict (Icc 0 z.2.2)),
      (uLp : ℝ → EuclideanSpace ℝ (Fin m)) =ᵐ[volume.restrict (Icc 0 z.2.2)] z.2.1 := by
  have hu : MemLp z.2.1 ⊤ (volume.restrict (Icc 0 z.2.2)) :=
    (mem_feasibleSet_iff.mp hz).2.2.2.2.2.1
  exact ⟨hu.toLp z.2.1, hu.coeFn_toLp, fun v hv ↦ Lp.ext (hv.trans hu.coeFn_toLp.symm)⟩

end FeasibleSets

/-! ### Mayer objective vector, Chebyshev scalarization `(P_w)`, and Theorem 1 -/

section ChebyshevScalarization

/-- Multi-objective Mayer functional vector `φ(x(t_f), t_f) = (φ_1(x(t_f), t_f), ...,
φ_r(x(t_f), t_f))` evaluated along a trajectory `z = (x, u, t_f)`. -/
def mayerObj {n m r : ℕ} (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : Trajectory n m) (i : Fin r) : ℝ :=
  φ i (z.1 z.2.2) z.2.2

/-- Definitional equality for `mayerObj`. -/
theorem mayerObj_def {n m r : ℕ} (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : Trajectory n m) (i : Fin r) :
    mayerObj φ z i = φ i (z.1 z.2.2) z.2.2 := rfl

/-- Evaluation lemma for `mayerObj`. -/
@[simp, grind =]
theorem mayerObj_apply {n m r : ℕ} (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (z : Trajectory n m) (i : Fin r) :
    mayerObj φ z i = φ i (z.1 z.2.2) z.2.2 := rfl

/-- Weighted Chebyshev scalarization objective `chebyshevObj w 0 (mayerObj φ)` for Problem
`(P_w)` with unshifted nonnegative Mayer objectives. -/
noncomputable def chebyshevScalarObj {n m r : ℕ} [NeZero r]
    (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (w : Fin r → ℝ) (z : Trajectory n m) : ℝ :=
  chebyshevObj w 0 (mayerObj φ) z

/-- Definitional equality for `chebyshevScalarObj`. -/
theorem chebyshevScalarObj_def {n m r : ℕ} [NeZero r]
    (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (w : Fin r → ℝ) (z : Trajectory n m) :
    chebyshevScalarObj φ w z = chebyshevObj w 0 (mayerObj φ) z := rfl

/-- Utopia-shifted weighted Chebyshev scalarization objective `chebyshevObj w βStar (mayerObj φ)`
for Problem `(P_w)` with utopian reference vector `βStar : Fin r → ℝ`. -/
noncomputable def utopiaChebyshevScalarObj {n m r : ℕ} [NeZero r]
    (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (βStar w : Fin r → ℝ)
    (z : Trajectory n m) : ℝ :=
  chebyshevObj w βStar (mayerObj φ) z

/-- Definitional equality for `utopiaChebyshevScalarObj`. -/
theorem utopiaChebyshevScalarObj_def {n m r : ℕ} [NeZero r]
    (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ) (βStar w : Fin r → ℝ)
    (z : Trajectory n m) :
    utopiaChebyshevScalarObj φ βStar w z = chebyshevObj w βStar (mayerObj φ) z := rfl

/-- **Theorem 1 (Scalarization characterization of weak Pareto minima)**:
for a multi-objective optimal control problem `(OCP)` with `r ≥ 1` (`[NeZero r]`) and strictly
positive objective values `0 < φ_i(x(t_f), t_f)` on the feasible set `X`, a feasible trajectory
`zStar = (x*, u*, t_f*)` is a weak Pareto minimum of `(OCP)` if and only if there exists a strictly
positive simplex weight vector `w ∈ posSimplexSet (Fin r)` (`∀ i, 0 < w i` and `∑ i, w i = 1`)
such that `zStar` minimizes the weighted Chebyshev scalarization `(P_w)` over `X`. -/
theorem weakPareto_iff_exists_posWeights_chebyshev {n m r : ℕ} [NeZero r]
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {zStar : Trajectory n m}
    (hpos : ∀ z ∈ X, ∀ i, 0 < mayerObj φ z i) :
    IsWeaklyEfficient X (mayerObj φ) zStar ↔
      zStar ∈ X ∧ ∃ w ∈ posSimplexSet (Fin r), IsMinOn (chebyshevScalarObj φ w) X zStar := by
  have hzero : ∀ z ∈ X, ∀ i, (0 : Fin r → ℝ) i < mayerObj φ z i := fun z hz i ↦ hpos z hz i
  refine (isWeaklyEfficient_iff_exists_pos_weights_isMinOn_chebyshevObj hzero).trans ?_
  refine and_congr_right fun hzStar ↦ ⟨?_, ?_⟩
  · rintro ⟨w, hw, hmin⟩
    have hsum_pos : 0 < ∑ j, w j := Finset.sum_pos (fun j _ ↦ hw j) Finset.univ_nonempty
    let w' : Fin r → ℝ := fun i ↦ w i / ∑ j, w j
    have hw'_pos : ∀ i, 0 < w' i := fun i ↦ div_pos (hw i) hsum_pos
    have hw'_sum : ∑ i, w' i = 1 := by
      simp only [w', ← Finset.sum_div]
      exact div_self hsum_pos.ne'
    refine ⟨w', ⟨hw'_pos, hw'_sum⟩, isMinOn_iff.mpr fun z hz ↦ ?_⟩
    rw [chebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (fun i ↦ (hzero zStar hzStar i).le),
      chebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (fun i ↦ (hzero z hz i).le)]
    simp only [Pi.zero_apply, sub_zero, w', div_mul_eq_mul_div]
    refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
    obtain ⟨k₀, -, hk₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun k ↦ w k * mayerObj φ z k)
    calc w i * mayerObj φ zStar i / ∑ j, w j
        ≤ (Finset.univ.sup' Finset.univ_nonempty fun k ↦ w k * mayerObj φ zStar k) / ∑ j, w j :=
          div_le_div_of_nonneg_right
            (Finset.le_sup' (fun k ↦ w k * mayerObj φ zStar k) (Finset.mem_univ i)) hsum_pos.le
      _ ≤ (Finset.univ.sup' Finset.univ_nonempty fun k ↦ w k * mayerObj φ z k) / ∑ j, w j := by
          refine div_le_div_of_nonneg_right ?_ hsum_pos.le
          have hmin_z : chebyshevObj w 0 (mayerObj φ) zStar ≤ chebyshevObj w 0 (mayerObj φ) z :=
            hmin hz
          rw [chebyshevObj_eq_sup'_sub (fun k ↦ (hzero zStar hzStar k).le),
            chebyshevObj_eq_sup'_sub (fun k ↦ (hzero z hz k).le)] at hmin_z
          simp only [Pi.zero_apply, sub_zero] at hmin_z
          exact hmin_z
      _ = w k₀ * mayerObj φ z k₀ / ∑ j, w j := by rw [hk₀]
      _ ≤ Finset.univ.sup' Finset.univ_nonempty fun k ↦ w k * mayerObj φ z k / ∑ j, w j :=
          Finset.le_sup' (fun k ↦ w k * mayerObj φ z k / ∑ j, w j) (Finset.mem_univ k₀)
  · rintro ⟨w, hw, hmin⟩
    exact ⟨w, hw.1, hmin⟩

/-- **Utopian-shifted Theorem 1 (`\label{scalar_theorem}`, Section 2.2)**:
for any utopian reference vector `βStar` strictly below all feasible objective values
(`∀ z ∈ X, ∀ i, βStar i < mayerObj φ z i`, such as `β*_i = φ*_i - η_i` with `η_i > 0`),
`zStar ∈ X` is a weak Pareto minimum of `(OCP)` if and only if `zStar` minimizes the utopian
weighted Chebyshev problem `utopiaChebyshevScalarObj φ βStar w` on `X` for some
`w ∈ posSimplexSet (Fin r)`. -/
theorem weakPareto_iff_exists_posWeights_utopiaChebyshev {n m r : ℕ} [NeZero r]
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {βStar : Fin r → ℝ} {zStar : Trajectory n m}
    (hβ : ∀ z ∈ X, ∀ i, βStar i < mayerObj φ z i) :
    IsWeaklyEfficient X (mayerObj φ) zStar ↔
      zStar ∈ X ∧ ∃ w ∈ posSimplexSet (Fin r),
        IsMinOn (utopiaChebyshevScalarObj φ βStar w) X zStar := by
  have hshift_pos : ∀ z ∈ X, ∀ i, 0 < mayerObj (fun i x t ↦ φ i x t - βStar i) z i :=
    fun z hz i ↦ sub_pos.mpr (hβ z hz i)
  have hweff :
      IsWeaklyEfficient X (mayerObj φ) zStar ↔
        IsWeaklyEfficient X (mayerObj (fun i x t ↦ φ i x t - βStar i)) zStar := by
    simp only [isWeaklyEfficient_iff, stronglyDominates_iff, mayerObj_apply, sub_lt_sub_iff_right]
  have hobj :
      ∀ (w : Fin r → ℝ) (z : Trajectory n m),
        @chebyshevScalarObj n m r _ (fun i x t ↦ φ i x t - βStar i) w z =
          @utopiaChebyshevScalarObj n m r _ φ βStar w z := by
    intro w z
    simp only [chebyshevScalarObj_def, utopiaChebyshevScalarObj_def, chebyshevObj_apply,
      mayerObj_apply, Pi.zero_apply, sub_zero]
  rw [hweff, weakPareto_iff_exists_posWeights_chebyshev hshift_pos]
  simp only [isMinOn_iff, hobj]

/-- Any unique feasible minimizer of the utopian weighted Chebyshev scalarization `(P_w)` with
nonnegative weights `0 ≤ w i` is a strong Pareto minimum (`IsEfficient`) of `(OCP)`. -/
theorem isEfficient_of_unique_chebyshevMin {n m r : ℕ} [NeZero r]
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {βStar w : Fin r → ℝ} {zStar : Trajectory n m}
    (hzStar : zStar ∈ X) (hw : ∀ i, 0 ≤ w i)
    (hβ : ∀ z ∈ X, ∀ i, βStar i ≤ mayerObj φ z i)
    (hmin : IsMinOn (utopiaChebyshevScalarObj φ βStar w) X zStar)
    (huniq : ∀ z ∈ X, IsMinOn (utopiaChebyshevScalarObj φ βStar w) X z → z = zStar) :
    IsEfficient X (mayerObj φ) zStar :=
  isEfficient_of_unique_isMinOn_chebyshevObj hzStar hw hβ hmin huniq

end ChebyshevScalarization

/-! ### Goal-attainment / Pascoletti–Serafini reformulation `(OCP_w)` and bi-level `(OPF)` -/

section GoalAttainmentAndOPF

/-- Feasibility predicate for the goal-attainment / Pascoletti–Serafini reformulation `(OCP_w)`
(lines 253–258): `z ∈ X`, `0 ≤ α`, and `w_i * (φ_i(x(t_f), t_f) - β*_i) ≤ α` for all `i`. -/
def IsGoalAttainmentFeasible {n m r : ℕ}
    (X : Set (Trajectory n m)) (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (βStar w : Fin r → ℝ) (p : Trajectory n m × ℝ) : Prop :=
  p.1 ∈ X ∧ 0 ≤ p.2 ∧ ∀ i, w i * (mayerObj φ p.1 i - βStar i) ≤ p.2

/-- Definitional equality for `IsGoalAttainmentFeasible`. -/
theorem isGoalAttainmentFeasible_def {n m r : ℕ}
    (X : Set (Trajectory n m)) (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (βStar w : Fin r → ℝ) (p : Trajectory n m × ℝ) :
    IsGoalAttainmentFeasible X φ βStar w p =
      (p.1 ∈ X ∧ 0 ≤ p.2 ∧ ∀ i, w i * (mayerObj φ p.1 i - βStar i) ≤ p.2) := rfl

/-- Logical characterization of `IsGoalAttainmentFeasible`. -/
@[simp, grind =]
theorem isGoalAttainmentFeasible_iff {n m r : ℕ}
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {βStar w : Fin r → ℝ} {p : Trajectory n m × ℝ} :
    IsGoalAttainmentFeasible X φ βStar w p ↔
      p.1 ∈ X ∧ 0 ≤ p.2 ∧ ∀ i, w i * (mayerObj φ p.1 i - βStar i) ≤ p.2 := Iff.rfl

/-- **Equivalence between weighted Chebyshev scalarization `(P_w)` and goal-attainment /
Pascoletti–Serafini problem `(OCP_w)` (lines 247–258)**:
when `0 ≤ w i` and `βStar i ≤ mayerObj φ z i` on `X`, a trajectory `zStar ∈ X` minimizes
`utopiaChebyshevScalarObj φ βStar w` over `X` if and only if `(zStar, αStar)` with
`αStar = utopiaChebyshevScalarObj φ βStar w zStar` minimizes `α` subject to
`IsGoalAttainmentFeasible X φ βStar w (z, α)`. -/
theorem chebyshevMin_iff_goalAttainmentMin {n m r : ℕ} [NeZero r]
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {βStar w : Fin r → ℝ} {zStar : Trajectory n m}
    (hw : ∀ i, 0 ≤ w i)
    (hβ : ∀ z ∈ X, ∀ i, βStar i ≤ mayerObj φ z i) :
    IsMinOn (utopiaChebyshevScalarObj φ βStar w) X zStar ↔
      IsMinOn Prod.snd {p | IsGoalAttainmentFeasible X φ βStar w p}
        (zStar, utopiaChebyshevScalarObj φ βStar w zStar) := by
  have heval : ∀ z ∈ X, utopiaChebyshevScalarObj φ βStar w z =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (mayerObj φ z i - βStar i) :=
    fun z hz ↦ chebyshevObj_eq_sup'_sub (hβ z hz)
  have hnonneg : ∀ z ∈ X, 0 ≤ utopiaChebyshevScalarObj φ βStar w z := by
    intro z hz
    rw [heval z hz]
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin r))
    exact (mul_nonneg (hw i₀) (sub_nonneg.mpr (hβ z hz i₀))).trans
      (Finset.le_sup' (fun i ↦ w i * (mayerObj φ z i - βStar i)) (Finset.mem_univ i₀))
  constructor
  · intro hmin p hp
    rcases hp with ⟨hz, _, hle⟩
    have hcheb_le : utopiaChebyshevScalarObj φ βStar w p.1 ≤ p.2 := by
      rw [heval p.1 hz]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hle i
    exact (hmin hz).trans hcheb_le
  · intro hmin z hz
    have hp : IsGoalAttainmentFeasible X φ βStar w (z, utopiaChebyshevScalarObj φ βStar w z) := by
      refine ⟨hz, hnonneg z hz, fun i ↦ ?_⟩
      rw [heval z hz]
      exact Finset.le_sup' (fun j ↦ w j * (mayerObj φ z j - βStar j)) (Finset.mem_univ i)
    exact hmin hp

/-- **Feasible optimality equivalence between `(P_w)` and goal-attainment `(OCP_w)`**:
when `0 ≤ w i` and `βStar i ≤ mayerObj φ z i` on `X`, `zStar` is a feasible minimizer of
`utopiaChebyshevScalarObj φ βStar w` on `X` if and only if
`(zStar, utopiaChebyshevScalarObj φ βStar w zStar)` is both feasible and optimal for `(OCP_w)`.
-/
theorem chebyshevMin_mem_iff_goalAttainmentOptimal {n m r : ℕ} [NeZero r]
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {βStar w : Fin r → ℝ} {zStar : Trajectory n m}
    (hw : ∀ i, 0 ≤ w i)
    (hβ : ∀ z ∈ X, ∀ i, βStar i ≤ mayerObj φ z i) :
    (zStar ∈ X ∧ IsMinOn (utopiaChebyshevScalarObj φ βStar w) X zStar) ↔
      (IsGoalAttainmentFeasible X φ βStar w
          (zStar, utopiaChebyshevScalarObj φ βStar w zStar) ∧
        IsMinOn Prod.snd {p | IsGoalAttainmentFeasible X φ βStar w p}
          (zStar, utopiaChebyshevScalarObj φ βStar w zStar)) := by
  refine ⟨fun ⟨hzStar, hmin⟩ ↦ ⟨?_, (chebyshevMin_iff_goalAttainmentMin hw hβ).mp hmin⟩,
    fun ⟨hfeas, hmin⟩ ↦ ⟨hfeas.1, (chebyshevMin_iff_goalAttainmentMin hw hβ).mpr hmin⟩⟩
  have heval : utopiaChebyshevScalarObj φ βStar w zStar =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (mayerObj φ zStar i - βStar i) :=
    chebyshevObj_eq_sup'_sub (hβ zStar hzStar)
  obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin r))
  have hnonneg : 0 ≤ utopiaChebyshevScalarObj φ βStar w zStar := by
    rw [heval]
    exact (mul_nonneg (hw i₀) (sub_nonneg.mpr (hβ zStar hzStar i₀))).trans
      (Finset.le_sup' (fun i ↦ w i * (mayerObj φ zStar i - βStar i)) (Finset.mem_univ i₀))
  refine ⟨hzStar, hnonneg, fun i ↦ ?_⟩
  rw [heval]
  exact Finset.le_sup' (fun j ↦ w j * (mayerObj φ zStar j - βStar j)) (Finset.mem_univ i)

/-- **Full pair characterization of `(OCP_w)` optimality**:
when `0 ≤ w i` and `βStar i ≤ mayerObj φ z i` on `X`, an arbitrary pair `(zStar, αStar)` is
both feasible and optimal for `(OCP_w)` if and only if `zStar ∈ X` minimizes
`utopiaChebyshevScalarObj φ βStar w` on `X` and `αStar = utopiaChebyshevScalarObj φ βStar w zStar`.
-/
theorem goalAttainmentOptimal_iff {n m r : ℕ} [NeZero r]
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {βStar w : Fin r → ℝ} {zStar : Trajectory n m} {αStar : ℝ}
    (hw : ∀ i, 0 ≤ w i)
    (hβ : ∀ z ∈ X, ∀ i, βStar i ≤ mayerObj φ z i) :
    (IsGoalAttainmentFeasible X φ βStar w (zStar, αStar) ∧
        IsMinOn Prod.snd {p | IsGoalAttainmentFeasible X φ βStar w p} (zStar, αStar)) ↔
      (zStar ∈ X ∧ IsMinOn (utopiaChebyshevScalarObj φ βStar w) X zStar ∧
        αStar = utopiaChebyshevScalarObj φ βStar w zStar) := by
  constructor
  · rintro ⟨hfeas, hmin⟩
    have hzStar : zStar ∈ X := hfeas.1
    have heval : utopiaChebyshevScalarObj φ βStar w zStar =
        Finset.univ.sup' Finset.univ_nonempty fun i ↦ w i * (mayerObj φ zStar i - βStar i) :=
      chebyshevObj_eq_sup'_sub (hβ zStar hzStar)
    have hcheb_le : utopiaChebyshevScalarObj φ βStar w zStar ≤ αStar := by
      rw [heval]
      exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ hfeas.2.2 i
    obtain ⟨i₀⟩ := (inferInstance : Nonempty (Fin r))
    have hcheb_nonneg : 0 ≤ utopiaChebyshevScalarObj φ βStar w zStar := by
      rw [heval]
      exact (mul_nonneg (hw i₀) (sub_nonneg.mpr (hβ zStar hzStar i₀))).trans
        (Finset.le_sup' (fun i ↦ w i * (mayerObj φ zStar i - βStar i)) (Finset.mem_univ i₀))
    have hfeas_cheb : IsGoalAttainmentFeasible X φ βStar w
        (zStar, utopiaChebyshevScalarObj φ βStar w zStar) := by
      refine ⟨hzStar, hcheb_nonneg, fun i ↦ ?_⟩
      rw [heval]
      exact Finset.le_sup' (fun j ↦ w j * (mayerObj φ zStar j - βStar j)) (Finset.mem_univ i)
    have hα_eq : αStar = utopiaChebyshevScalarObj φ βStar w zStar :=
      le_antisymm (hmin hfeas_cheb) hcheb_le
    subst hα_eq
    have hmin_cheb := (chebyshevMin_mem_iff_goalAttainmentOptimal hw hβ).mpr ⟨hfeas, hmin⟩
    exact ⟨hzStar, hmin_cheb.2, rfl⟩
  · rintro ⟨hzStar, hmin, rfl⟩
    exact (chebyshevMin_mem_iff_goalAttainmentOptimal hw hβ).mp ⟨hzStar, hmin⟩

/-- Bi-level optimality predicate for **Optimization over the Pareto Front `(OPF)`**
(Section 2.3, lines 282–300): `wStar ∈ W`, `zStar ∈ X`, and `(wStar, zStar)`
minimizes the master objective `φ₀` over all pairs `(w, z)` with `w ∈ W` and `z ∈ X` solving the
lower-level Chebyshev scalarized problem `(OCP_w)` on `X`. -/
def IsOPFOptimal {n m r : ℕ} [NeZero r]
    (X : Set (Trajectory n m)) (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (βStar : Fin r → ℝ) (φ₀ : Trajectory n m → ℝ)
    (W : Set (Fin r → ℝ)) (wStar : Fin r → ℝ) (zStar : Trajectory n m) : Prop :=
  wStar ∈ W ∧ zStar ∈ X ∧ IsMinOn (utopiaChebyshevScalarObj φ βStar wStar) X zStar ∧
    ∀ w ∈ W, ∀ z ∈ X, IsMinOn (utopiaChebyshevScalarObj φ βStar w) X z → φ₀ zStar ≤ φ₀ z

/-- Definitional equality for `IsOPFOptimal`. -/
theorem isOPFOptimal_def {n m r : ℕ} [NeZero r]
    (X : Set (Trajectory n m)) (φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ)
    (βStar : Fin r → ℝ) (φ₀ : Trajectory n m → ℝ)
    (W : Set (Fin r → ℝ)) (wStar : Fin r → ℝ) (zStar : Trajectory n m) :
    IsOPFOptimal X φ βStar φ₀ W wStar zStar =
      (wStar ∈ W ∧ zStar ∈ X ∧ IsMinOn (utopiaChebyshevScalarObj φ βStar wStar) X zStar ∧
        ∀ w ∈ W, ∀ z ∈ X,
          IsMinOn (utopiaChebyshevScalarObj φ βStar w) X z → φ₀ zStar ≤ φ₀ z) :=
  rfl

/-- **Single-level reduction of `(OPF)` (Section 3.2, equations
`\eqref{def:F}`–`\eqref{OPF_concise}`)**:
when `sol : (Fin r → ℝ) → Trajectory n m` selects a unique lower-level minimizer `sol w ∈ X` of
`(OCP_w)` for every `w ∈ W`, `(wStar, sol wStar)` solves the bi-level problem `(OPF)` if and only
if `wStar` minimizes the reduced objective `F(w) := φ₀(sol w)` over `W`. -/
theorem isOPFOptimal_iff_isMinOn_reduced {n m r : ℕ} [NeZero r]
    {X : Set (Trajectory n m)} {φ : Fin r → EuclideanSpace ℝ (Fin n) → ℝ → ℝ}
    {βStar : Fin r → ℝ} {φ₀ : Trajectory n m → ℝ}
    {W : Set (Fin r → ℝ)} {sol : (Fin r → ℝ) → Trajectory n m}
    (hsol_mem : ∀ w ∈ W, sol w ∈ X)
    (hsol_min : ∀ w ∈ W, IsMinOn (utopiaChebyshevScalarObj φ βStar w) X (sol w))
    (hsol_uniq : ∀ w ∈ W, ∀ z ∈ X,
      IsMinOn (utopiaChebyshevScalarObj φ βStar w) X z → z = sol w)
    {wStar : Fin r → ℝ} (hwStar : wStar ∈ W) :
    IsOPFOptimal X φ βStar φ₀ W wStar (sol wStar) ↔
      IsMinOn (fun w ↦ φ₀ (sol w)) W wStar := by
  refine ⟨fun h w hw ↦ h.2.2.2 w hw (sol w) (hsol_mem w hw) (hsol_min w hw), fun hmin ↦ ?_⟩
  refine ⟨hwStar, hsol_mem wStar hwStar, hsol_min wStar hwStar, fun w hw z hz hzmin ↦ ?_⟩
  rw [hsol_uniq w hw z hz hzmin]
  exact hmin hw

end GoalAttainmentAndOPF

/-! ### Unconditional non-degenerate feasibility and `(OPF)` optimality witnesses -/

section Witnesses

private noncomputable def witnessRampState (c t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 ![c * max 0 t]

private noncomputable def witnessStepControl (c t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  if t < 0 then 0 else WithLp.toLp 2 ![c]

private noncomputable def witnessLinearState (c t : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  t • WithLp.toLp 2 ![c]

private lemma witnessLinearState_apply_zero (c t : ℝ) :
    witnessLinearState c t 0 = c * t := by
  simp [witnessLinearState, mul_comm]

private lemma witnessLinearState_ac (c : ℝ) :
    AbsolutelyContinuousOnInterval (witnessLinearState c) 0 1 :=
  (contDiff_id.smul contDiff_const).contDiffOn.absolutelyContinuousOnInterval

private lemma witnessLinearState_hasDerivAt (c t : ℝ) :
    HasDerivAt (witnessLinearState c) (WithLp.toLp 2 ![c]) t :=
  ((hasDerivAt_id t).smul_const (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))).congr_deriv
    (one_smul ℝ _)

private lemma witnessRampState_eqOn_Icc (c : ℝ) :
    Set.EqOn (witnessLinearState c) (witnessRampState c) (Icc 0 1) := by
  intro t ht
  refine PiLp.ext fun i ↦ ?_
  fin_cases i
  simp [witnessLinearState, witnessRampState, max_eq_right ht.1, mul_comm]

private lemma witnessRampState_ac (c : ℝ) :
    AbsolutelyContinuousOnInterval (witnessRampState c) 0 1 :=
  (witnessLinearState_ac c).congr
    (by rw [uIcc_of_le zero_le_one]; exact witnessRampState_eqOn_Icc c)

private lemma witnessRampState_continuous (c : ℝ) :
    Continuous (witnessRampState c) := by
  have heq : witnessRampState c =
      (EuclideanSpace.equiv (Fin 1) ℝ).symm ∘ fun t (_ : Fin 1) ↦ c * max 0 t := by
    ext t i
    fin_cases i
    rfl
  rw [heq]
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous.comp
    (continuous_pi fun _ ↦ continuous_const.mul (continuous_const.max continuous_id))

private lemma witnessRampState_hasDerivAt_of_mem_Ioo (c : ℝ) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (witnessRampState c) (WithLp.toLp 2 ![c]) t := by
  refine (witnessLinearState_hasDerivAt c t).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs
  exact (witnessRampState_eqOn_Icc c (Ioo_subset_Icc_self hs)).symm

private lemma witnessRampState_mem_delayed {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    (witnessRampState c, witnessStepControl c, (1 : ℝ)) ∈
      feasibleSet 2 1 1
        (fun _ y_d u v _ ↦ y_d + u + v)
        (fun _ ↦ 0)
        (fun _ ↦ 0)
        (fun _ _ t_f (_ : Fin 1) ↦ t_f - 1)
        (fun _ x_f _ (_ : Fin 1) ↦ x_f 0 - 3)
        (fun _ u _ ↦ ![1 - u 0, u 0 - 2])
        (fun x _ (_ : Fin 1) ↦ x 0 - 3) := by
  rw [mem_feasibleSet_iff]
  refine ⟨zero_le_one, by norm_num, witnessRampState_ac c, ?_,
    (witnessRampState_continuous c).continuousOn, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← restrict_Ioo_eq_restrict_Icc]
    refine (memLp_const (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact (witnessRampState_hasDerivAt_of_mem_Ioo c ht).deriv.symm
  · rw [← restrict_Ioo_eq_restrict_Icc]
    refine (memLp_const (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))).ae_eq ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have hnot : ¬ t < 0 := not_lt.mpr ht.1.le
    simp [witnessStepControl, hnot]
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    have ht1_le : t - 1 ≤ 0 := by linarith [ht.2]
    have ht1_lt : t - 1 < 0 := by linarith [ht.2]
    have hnot : ¬ t < 0 := not_lt.mpr ht.1.le
    have hyd : witnessRampState c (t - 1) = 0 := by
      refine PiLp.ext fun i ↦ ?_
      fin_cases i
      simp [witnessRampState, max_eq_left ht1_le]
    have huv : witnessStepControl c (t - 1) = 0 := by
      rw [witnessStepControl]
      exact ite_eq_left_iff.mpr fun h ↦ absurd ht1_lt h
    have hu : witnessStepControl c t = WithLp.toLp 2 ![c] := by
      rw [witnessStepControl]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h hnot
    rw [hyd, huv, hu, zero_add, add_zero]
    exact witnessRampState_hasDerivAt_of_mem_Ioo c ht
  · intro t ht
    refine PiLp.ext fun i ↦ ?_
    fin_cases i
    simp [witnessRampState, max_eq_left ht.2]
  · intro t ht
    change witnessStepControl c t = 0
    rw [witnessStepControl]
    exact ite_eq_left_iff.mpr fun h ↦ absurd ht.2 h
  · intro k
    fin_cases k
    norm_num
  · intro k
    fin_cases k
    simp [witnessRampState]
    linarith
  · rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht k
    have hnot : ¬ t < 0 := not_lt.mpr ht.1.le
    fin_cases k
    · simp [witnessStepControl, hnot]
      linarith
    · simp [witnessStepControl, hnot]
      linarith
  · intro t ht k
    fin_cases k
    simp [witnessRampState, max_eq_right ht.1]
    nlinarith [ht.1, ht.2]

/-- **Unconditional non-degenerate delayed-control feasibility witness**:
the time-delayed feasible set `feasibleSet` with positive state and control delays `d_x = 1`,
`d_u = 1` and horizon bound `t_f_max = 2` contains at least two distinct trajectories `z₁ ≠ z₂`.
-/
theorem exists_delayed_feasible_trajectories_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) →
        EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (x₀ : ℝ → EuclideanSpace ℝ (Fin 1))
      (u₀ : ℝ → EuclideanSpace ℝ (Fin 1))
      (θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (θtilde : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 2 → ℝ)
      (S : EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (z₁ z₂ : Trajectory 1 1),
      let X := feasibleSet 2 1 1 f x₀ u₀ θ θtilde C S
      z₁ ∈ X ∧ z₂ ∈ X ∧ z₁ ≠ z₂ := by
  refine ⟨fun _ y_d u v _ ↦ y_d + u + v, fun _ ↦ 0, fun _ ↦ 0,
    fun _ _ t_f (_ : Fin 1) ↦ t_f - 1, fun _ x_f _ (_ : Fin 1) ↦ x_f 0 - 3,
    fun _ u _ ↦ ![1 - u 0, u 0 - 2], fun x _ (_ : Fin 1) ↦ x 0 - 3,
    (witnessRampState 1, witnessStepControl 1, 1),
    (witnessRampState 2, witnessStepControl 2, 1),
    witnessRampState_mem_delayed le_rfl (by norm_num),
    witnessRampState_mem_delayed (by norm_num) le_rfl, ?_⟩
  intro hEq
  have hval := congrArg (fun z : Trajectory 1 1 ↦ z.1 1 0) hEq
  simp [witnessRampState] at hval

private lemma witnessLinear_mem_undelayed {c : ℝ} (hc1 : 1 ≤ c) (hc2 : c ≤ 2) :
    (witnessLinearState c,
        (fun _ : ℝ ↦ (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1))), (1 : ℝ)) ∈
      undelayedFeasibleSet 2
        (fun _ u _ ↦ u)
        0
        (fun _ _ t_f (_ : Fin 1) ↦ t_f - 1)
        (fun _ x_f _ (_ : Fin 1) ↦ x_f 0 - 3)
        (fun _ u _ ↦ ![1 - u 0, u 0 - 2])
        (fun x _ (_ : Fin 1) ↦ x 0 - 3) := by
  rw [mem_undelayedFeasibleSet_iff]
  refine ⟨zero_le_one, by norm_num, witnessLinearState_ac c, ?_,
    (continuous_id.smul continuous_const).continuousOn,
    memLp_const (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1)), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hderiv : deriv (witnessLinearState c) =
        fun _ : ℝ ↦ (WithLp.toLp 2 ![c] : EuclideanSpace ℝ (Fin 1)) :=
      funext fun t ↦ (witnessLinearState_hasDerivAt c t).deriv
    rw [hderiv]
    exact memLp_const _
  · exact Filter.Eventually.of_forall fun t ↦ witnessLinearState_hasDerivAt c t
  · simp [witnessLinearState]
  · intro k
    fin_cases k
    norm_num
  · intro k
    fin_cases k
    simp [witnessLinearState_apply_zero]
    linarith
  · refine Filter.Eventually.of_forall fun t k ↦ ?_
    fin_cases k
    · simp
      linarith
    · simp
      linarith
  · intro t ht k
    fin_cases k
    simp [witnessLinearState_apply_zero]
    nlinarith [ht.1, ht.2]

private lemma witnessUndelayed_state_bounds {z : Trajectory 1 1}
    (hz : z ∈ undelayedFeasibleSet 2
      (fun _ u _ ↦ u)
      0
      (fun _ _ t_f (_ : Fin 1) ↦ t_f - 1)
      (fun _ x_f _ (_ : Fin 1) ↦ x_f 0 - 3)
      (fun _ u _ ↦ ![1 - u 0, u 0 - 2])
      (fun x _ (_ : Fin 1) ↦ x 0 - 3)) :
    z.2.2 = 1 ∧ 1 ≤ z.1 z.2.2 0 ∧ z.1 z.2.2 0 ≤ 2 := by
  rw [mem_undelayedFeasibleSet_iff] at hz
  rcases hz with ⟨_, _, hx_ac, hdx, _, _, hode, hx_init, hθ, _, hC, _⟩
  have htf1 : z.2.2 = 1 := sub_eq_zero.mp (hθ 0)
  rw [htf1] at hx_ac hdx hode hC ⊢
  refine ⟨rfl, ?_⟩
  have hfin : IsFiniteMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hdx_int : Integrable (deriv z.1) (volume.restrict (Icc 0 1)) := hdx.integrable le_top
  have hint : IntervalIntegrable (deriv z.1) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      (IntegrableOn.mono_set hdx_int Ioc_subset_Icc_self)
  have hdx0_int : IntegrableOn (fun t ↦ deriv z.1 t 0) (Ioc 0 1) volume :=
    IntegrableOn.mono_set ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).integrable_comp hdx_int)
      Ioc_subset_Icc_self
  have hftc : ∫ t in (0 : ℝ)..1, deriv z.1 t = z.1 1 - z.1 0 :=
    hx_ac.integral_deriv_eq_sub_of_finiteDimensional
  have hx1_eq : z.1 1 0 = ∫ t in (0 : ℝ)..1, deriv z.1 t 0 := by
    have hproj := congrArg (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) hftc
    have hcomm := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).intervalIntegral_comp_comm hint
    simp only [EuclideanSpace.coe_proj] at hcomm hproj
    rw [← hcomm, hx_init] at hproj
    simpa only [PiLp.sub_apply, PiLp.zero_apply, sub_zero] using hproj.symm
  have hae_ioc : ∀ᵐ t ∂volume.restrict (Ioc (0 : ℝ) 1),
      1 ≤ deriv z.1 t 0 ∧ deriv z.1 t 0 ≤ 2 := by
    refine ae_restrict_of_ae_restrict_of_subset Ioc_subset_Icc_self ?_
    filter_upwards [hode, hC] with t ht_deriv ht_C
    have hd0 : deriv z.1 t 0 = z.2.1 t 0 := by rw [ht_deriv.deriv]
    have h0 := ht_C 0
    have h1 := ht_C 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at h0 h1
    rw [hd0]
    exact ⟨by linarith, by linarith⟩
  rw [hx1_eq, intervalIntegral.integral_of_le zero_le_one]
  refine ⟨?_, ?_⟩
  · have hmono := integral_mono_ae (integrableOn_const (hs := by simp)) hdx0_int
      (hae_ioc.mono fun _ h ↦ h.1)
    simpa [Measure.real_def] using hmono
  · have hmono := integral_mono_ae hdx0_int (integrableOn_const (hs := by simp))
      (hae_ioc.mono fun _ h ↦ h.2)
    simpa [Measure.real_def] using hmono

/-- **Unconditional non-degenerate `(OPF)` bi-level optimality, Pareto efficiency, and
goal-attainment witness**:
on the undelayed bi-objective optimal control feasible set `X` with `n = 1`, `m = 1`, `r = 2`,
dynamics `ẋ(t) = u(t)`, `x(0) = 0`, `t_f = 1`, control bounds `u(t) ∈ [1, 2]`, competing strictly
positive Mayer objectives `φ₁(x(t_f), t_f) = 1 + x(t_f)` and `φ₂(x(t_f), t_f) = 3 - x(t_f)`,
utopian vector `β* = (0, 0)`, and master objective `φ₀(z) = (x(t_f) - 3 / 2)²`, there exist two
distinct feasible trajectories `z₁ ≠ z₂` in `X` and an interior weight vector
`w* = (3 / 8, 5 / 8) ∈ posSimplexSet (Fin 2)` such that `(w*, z₁)` solves `(OPF)`, `z₁` is both
Pareto efficient (`IsEfficient`) and weakly Pareto efficient (`IsWeaklyEfficient`), and
`(z₁, utopiaChebyshevScalarObj φ β* w* z₁)` is feasible and optimal for `(OCP_{w*})`. -/
theorem exists_isOPFOptimal_witness :
    ∃ (t_f_max : ℝ)
      (f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1))
      (x_init : EuclideanSpace ℝ (Fin 1))
      (θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (θtilde : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 2 → ℝ)
      (S : EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ)
      (φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ)
      (βStar : Fin 2 → ℝ)
      (φ₀ : Trajectory 1 1 → ℝ)
      (wStar : Fin 2 → ℝ)
      (z₁ z₂ : Trajectory 1 1),
      let X := undelayedFeasibleSet t_f_max f₀ x_init θ θtilde C S
      let W := posSimplexSet (Fin 2)
      0 < t_f_max ∧
      z₁ ∈ X ∧ z₂ ∈ X ∧ z₁ ≠ z₂ ∧
      (∀ z ∈ X, ∀ i, βStar i < mayerObj φ z i) ∧
      wStar ∈ W ∧
      IsOPFOptimal X φ βStar φ₀ W wStar z₁ ∧
      IsEfficient X (mayerObj φ) z₁ ∧
      IsWeaklyEfficient X (mayerObj φ) z₁ ∧
      IsGoalAttainmentFeasible X φ βStar wStar
        (z₁, utopiaChebyshevScalarObj φ βStar wStar z₁) ∧
      IsMinOn Prod.snd {p | IsGoalAttainmentFeasible X φ βStar wStar p}
        (z₁, utopiaChebyshevScalarObj φ βStar wStar z₁) := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun _ u _ ↦ u
  let x_init : EuclideanSpace ℝ (Fin 1) := 0
  let θ : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ :=
    fun _ _ t_f _ ↦ t_f - 1
  let θtilde : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ :=
    fun _ x_f _ _ ↦ x_f 0 - 3
  let C : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ → Fin 2 → ℝ :=
    fun _ u _ ↦ ![1 - u 0, u 0 - 2]
  let S : EuclideanSpace ℝ (Fin 1) → ℝ → Fin 1 → ℝ :=
    fun x _ _ ↦ x 0 - 3
  let φ : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ → ℝ :=
    ![fun x _ ↦ 1 + x 0, fun x _ ↦ 3 - x 0]
  let βStar : Fin 2 → ℝ := ![0, 0]
  let φ₀ : Trajectory 1 1 → ℝ := fun z ↦ (z.1 z.2.2 0 - 3 / 2) ^ 2
  let wStar : Fin 2 → ℝ := ![3 / 8, 5 / 8]
  let z₁ : Trajectory 1 1 := (witnessLinearState (3 / 2), fun _ ↦ WithLp.toLp 2 ![3 / 2], 1)
  let z₂ : Trajectory 1 1 := (witnessLinearState 1, fun _ ↦ WithLp.toLp 2 ![1], 1)
  let X := undelayedFeasibleSet 2 f₀ x_init θ θtilde C S
  let W := posSimplexSet (Fin 2)
  have hz₁ : z₁ ∈ X := witnessLinear_mem_undelayed (by norm_num) (by norm_num)
  have hz₂ : z₂ ∈ X := witnessLinear_mem_undelayed le_rfl (by norm_num)
  have hne : z₁ ≠ z₂ := by
    intro hEq
    have hval := congrArg (fun z : Trajectory 1 1 ↦ z.1 1 0) hEq
    simp [z₁, z₂, witnessLinearState_apply_zero] at hval
    norm_num at hval
  have hβ_lt : ∀ z ∈ X, ∀ i, βStar i < mayerObj φ z i := by
    intro z hz i
    obtain ⟨_, hs1, hs2⟩ := witnessUndelayed_state_bounds hz
    fin_cases i
    · simp [βStar, φ]
      linarith
    · simp [βStar, φ]
      linarith
  have hwStar : wStar ∈ W := by
    rw [mem_posSimplexSet_iff]
    refine ⟨fun i ↦ ?_, ?_⟩
    · fin_cases i <;> norm_num [wStar]
    · simp [wStar, Fin.sum_univ_two]
      norm_num
  have hwStar_nonneg : ∀ i, 0 ≤ wStar i := fun i ↦ (hwStar.1 i).le
  have hβ_le : ∀ z ∈ X, ∀ i, βStar i ≤ mayerObj φ z i := fun z hz i ↦ (hβ_lt z hz i).le
  have hcheb_min : IsMinOn (utopiaChebyshevScalarObj φ βStar wStar) X z₁ := by
    refine isMinOn_iff.mpr fun z hz ↦ ?_
    rw [utopiaChebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (hβ_le z₁ hz₁),
      utopiaChebyshevScalarObj_def, chebyshevObj_eq_sup'_sub (hβ_le z hz)]
    have hz₁_val : z₁.1 z₁.2.2 0 = 3 / 2 := by
      simp [z₁, witnessLinearState_apply_zero]
    have hsup_z₁ : (Finset.univ.sup' Finset.univ_nonempty
        fun i : Fin 2 ↦ wStar i * (mayerObj φ z₁ i - βStar i)) = 15 / 16 := by
      refine le_antisymm (Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_) ?_
      · fin_cases i
        · simp [wStar, φ, βStar, hz₁_val]
          norm_num
        · simp [wStar, φ, βStar, hz₁_val]
          norm_num
      · have h0 : (15 / 16 : ℝ) = wStar 0 * (mayerObj φ z₁ 0 - βStar 0) := by
          simp only [wStar, mayerObj_apply, φ, βStar, hz₁_val, Matrix.cons_val_zero]
          norm_num
        exact h0.trans_le
          (Finset.le_sup' (fun i : Fin 2 ↦ wStar i * (mayerObj φ z₁ i - βStar i))
            (Finset.mem_univ 0))
    rw [hsup_z₁]
    rcases le_total (z.1 z.2.2 0) (3 / 2 : ℝ) with hs_le | hs_ge
    · have h1 : (15 / 16 : ℝ) ≤ wStar 1 * (mayerObj φ z 1 - βStar 1) := by
        simp only [wStar, mayerObj_apply, φ, βStar, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        linarith
      exact h1.trans
        (Finset.le_sup' (fun i : Fin 2 ↦ wStar i * (mayerObj φ z i - βStar i))
          (Finset.mem_univ 1))
    · have h0 : (15 / 16 : ℝ) ≤ wStar 0 * (mayerObj φ z 0 - βStar 0) := by
        simp only [wStar, mayerObj_apply, φ, βStar, Matrix.cons_val_zero]
        linarith
      exact h0.trans
        (Finset.le_sup' (fun i : Fin 2 ↦ wStar i * (mayerObj φ z i - βStar i))
          (Finset.mem_univ 0))
  have hopf : IsOPFOptimal X φ βStar φ₀ W wStar z₁ := by
    refine ⟨hwStar, hz₁, hcheb_min, fun w _ z _ _ ↦ ?_⟩
    have h0 : φ₀ z₁ = 0 := by
      simp [φ₀, z₁, witnessLinearState_apply_zero]
    rw [h0]
    exact sq_nonneg _
  have heff : IsEfficient X (mayerObj φ) z₁ := by
    refine ⟨hz₁, fun z _ hlt ↦ ?_⟩
    rw [Pi.lt_def] at hlt
    rcases hlt with ⟨hle, i, hi⟩
    have hle0 := hle 0
    have hle1 := hle 1
    simp only [mayerObj_apply, φ, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hle0 hle1 hi
    fin_cases i
    · simp at hi
      linarith
    · simp at hi
      linarith
  have hweff : IsWeaklyEfficient X (mayerObj φ) z₁ := heff.isWeaklyEfficient
  obtain ⟨hga_feas, hga_min⟩ :=
    (chebyshevMin_mem_iff_goalAttainmentOptimal hwStar_nonneg hβ_le).mp ⟨hz₁, hcheb_min⟩
  exact ⟨2, f₀, x_init, θ, θtilde, C, S, φ, βStar, φ₀, wStar, z₁, z₂,
    by norm_num, hz₁, hz₂, hne, hβ_lt, hwStar, hopf, heff, hweff, hga_feas, hga_min⟩

end Witnesses

end Papers.arxiv_2301_13327
