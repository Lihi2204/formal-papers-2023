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

public import PaperLib.Optimization.Control.MaximumPrinciple.Basic
public import Papers.arxiv_2301_13327.EssentialIntervalAndBisection
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tunnel-Diode Oscillator (Rayleigh Problem) Bi-Objective Optimal Control

This module formalizes Section 4.1 (`\label{sec:Rayleigh}`, lines 531–696) of Kaya and Maurer,
*Optimization Over the Pareto Front of Nonconvex Multi-objective Optimal Control Problems*
(`arXiv:2301.13327`):

- **Augmented Rayleigh optimal control formulation (lines 535–580)**:
  3-dimensional state trajectory `x(t) = (x₁(t), x₂(t), x₃(t)) ∈ EuclideanSpace ℝ (Fin 3)` and
  scalar control `u(t) ∈ [-1, 1]` on `[0, t_f]` (`0 ≤ t_f ≤ 5`) governed by `rayleighDynamics`,
  initial state `(-5, -5, 0)`, terminal boundary conditions `x₁(t_f) = x₂(t_f) = 0`, Mayer
  objectives `φ₁ = t_f` and `φ₂ = x₃(t_f)`, and master objective `φ₀ = 100 φ₁² + φ₂²`, realized
  directly as an instance `rayleighFeasibleSet` of `undelayedFeasibleSet`.
- **Pontryagin Hamiltonian and adjoint ODE system (`\eqref{adj1}`–`\eqref{adj3}`, lines 584–596)**:
  `rayleighHamiltonian` (identified directly with canonical `Dynamics.pontryaginHamiltonian` via
  `rayleighHamiltonian_eq_pontryaginHamiltonian`), exact partial derivatives with respect to
  `(x₁, x₂, x₃)` matching the adjoint right-hand side `rayleighAdjointRHS`
  (`rayleighHamiltonian_deriv_x₀`, `rayleighHamiltonian_deriv_x₁`, `rayleighHamiltonian_deriv_x₂`),
  and constancy of the third costate `λ₃(t) = λ̄₃` (`rayleighAdjoint_three_const`).
- **Pointwise Hamiltonian minimization and switching function
  (`\eqref{gen_opt_cont}`–`\eqref{opt_cont}`, lines 598–644)**:
  exact characterization of time-optimal bang–bang minimizers on `[-1, 1]`
  (`rayleigh_timeOptimal_minimizer_iff`, `rayleigh_timeOptimal_hamiltonian_minimizer_iff`,
  `\eqref{toc_opt_cont1}`), interior linear-quadratic clamped minimizers for `λ̄₃ > 0`
  (`rayleigh_interior_minimizer_iff`, `\eqref{gen_opt_cont1}`), and unified switching-function
  representation via `rayleighSwitchingFun` (`\eqref{switch_fun}`, `rayleigh_combined_control_law`,
  `rayleigh_combined_hamiltonian_minimizer_iff`, `\eqref{opt_cont}`), together with unconditional
  non-degenerate control-law witnesses (`exists_rayleigh_interior_minimizer_witness`,
  `exists_rayleigh_combined_control_witness`).

## Main declarations

- `rayleighDynamics`, `rayleighInitState`, `rayleighTermConstraint`,
  `rayleighControlConstraint`, `rayleighFeasibleSet`, `mem_rayleighFeasibleSet_iff`.
- `rayleighObjectives`, `rayleighMasterObj`.
- `rayleighHamiltonian`, `rayleighHamiltonian_eq_pontryaginHamiltonian`, `rayleighAdjointRHS`,
  `rayleighHamiltonian_deriv_x₀`, `rayleighHamiltonian_deriv_x₁`, `rayleighHamiltonian_deriv_x₂`,
  `rayleighAdjoint_three_const`.
- `rayleighTimeOptimalControl`, `rayleighInteriorControl`, `rayleighSwitchingFun`,
  `rayleighCombinedControl`, `rayleigh_timeOptimal_minimizer_iff`,
  `rayleigh_timeOptimal_hamiltonian_minimizer_iff`, `rayleigh_interior_minimizer_iff`,
  `rayleigh_combined_control_law`, `rayleigh_combined_hamiltonian_minimizer_iff`.
- `exists_rayleigh_interior_minimizer_witness`, `exists_rayleigh_combined_control_witness`.
- `rayleigh_essential_interval_bounds`, `rayleigh_master_objective_eval`.

## Source correspondence

- `optim_over_PF.tex` (`arXiv:2301.13327`, Section 4.1):
  - Augmented Rayleigh ODEs, boundary conditions, box constraint `u(t) ∈ [-1, 1]`, horizon bound
    `t_f ≤ 5`, and objectives `φ₁, φ₂, φ₀`: `rayleighDynamics`, `rayleighInitState`,
    `rayleighTermConstraint`, `rayleighControlConstraint`, `rayleighFeasibleSet`,
    `rayleighObjectives`, `rayleighMasterObj`.
  - Pontryagin Hamiltonian and adjoint equations `\eqref{adj1}`–`\eqref{adj3}`:
    `rayleighHamiltonian`, `rayleighHamiltonian_eq_pontryaginHamiltonian`, `rayleighAdjointRHS`,
    `rayleighHamiltonian_deriv_x₀`, `rayleighHamiltonian_deriv_x₁`, `rayleighHamiltonian_deriv_x₂`,
    `rayleighAdjoint_three_const`.
  - Optimality conditions `\eqref{gen_opt_cont}`, `\eqref{toc_opt_cont1}`, `\eqref{gen_opt_cont1}`,
    switching function `\eqref{switch_fun}`, and control law `\eqref{opt_cont}`:
    `rayleighTimeOptimalControl`, `rayleighInteriorControl`, `rayleighSwitchingFun`,
    `rayleighCombinedControl`, `rayleigh_timeOptimal_minimizer_iff`,
    `rayleigh_timeOptimal_hamiltonian_minimizer_iff`, `rayleigh_interior_minimizer_iff`,
    `rayleigh_combined_control_law`, `rayleigh_combined_hamiltonian_minimizer_iff`.

## Formalization Notes

- Equation `\eqref{gen_opt_cont1}` (lines 615–622): the paper writes "provided `λ̄^w_3 ≠ 0`",
  whereas strict convexity of `v ↦ 4 λ₂ v + λ̄₃ v²` on `[-1, 1]` requires `λ̄^w_3 > 0` (when
  `λ̄^w_3 < 0`, `-2 λ₂ / λ̄₃` maximizes rather than minimizes the Hamiltonian on `[-1, 1]`); see
  `Papers.arxiv-2301.13327.SourceErrataCounterexamples` and `README.md` (`## Formalization Notes`).
-/

@[expose] public section

open MeasureTheory Set

namespace Papers.arxiv_2301_13327

/-! ### Augmented Rayleigh dynamics, constraints, and objectives -/

section RayleighProblem

/-- Augmented Rayleigh tunnel-diode oscillator vector field
`(x₂, -x₁ + x₂ (1.4 - 0.14 x₂²) + 4 u, x₁² + u²)` (lines 536–554). -/
noncomputable def rayleighDynamics
    (x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 1, -x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u 0,
    x 0 ^ 2 + u 0 ^ 2]

/-- Initial state `(-5, -5, 0)` for the augmented Rayleigh problem (lines 541, 553). -/
noncomputable def rayleighInitState : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(-5 : ℝ), -5, 0]

/-- Terminal equality constraint `(x₁(t_f), x₂(t_f)) = (0, 0)` (lines 541, 573–574). -/
def rayleighTermConstraint
    (_x₀ x_f : EuclideanSpace ℝ (Fin 3)) (_t_f : ℝ) : Fin 2 → ℝ :=
  ![x_f 0, x_f 1]

/-- Control box constraint `-1 ≤ u(t) ≤ 1` written as `(-1 - u(t), u(t) - 1) ≤ (0, 0)`
(lines 545, 576). -/
def rayleighControlConstraint
    (_x : EuclideanSpace ℝ (Fin 3)) (u : EuclideanSpace ℝ (Fin 1)) (_t : ℝ) : Fin 2 → ℝ :=
  ![-1 - u 0, u 0 - 1]

/-- Feasible trajectory set of the bi-objective Rayleigh optimal control problem (`t_f ≤ 5`),
realized directly via `undelayedFeasibleSet` (lines 568–580). -/
noncomputable def rayleighFeasibleSet : Set (Trajectory 3 1) :=
  undelayedFeasibleSet 5 (fun x u _ ↦ rayleighDynamics x u) rayleighInitState
    rayleighTermConstraint (fun _ _ _ ↦ Fin.elim0)
    rayleighControlConstraint (fun _ _ ↦ Fin.elim0)

/-- Coordinate characterization of feasibility in `rayleighFeasibleSet`. -/
theorem mem_rayleighFeasibleSet_iff {z : Trajectory 3 1} :
    z ∈ rayleighFeasibleSet ↔
      0 ≤ z.2.2 ∧ z.2.2 ≤ 5 ∧
      AbsolutelyContinuousOnInterval z.1 0 z.2.2 ∧
      MemLp (deriv z.1) ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      ContinuousOn z.1 (Icc 0 z.2.2) ∧
      MemLp z.2.1 ⊤ (volume.restrict (Icc 0 z.2.2)) ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2),
        HasDerivAt z.1 (rayleighDynamics (z.1 t) (z.2.1 t)) t) ∧
      z.1 0 = rayleighInitState ∧
      z.1 z.2.2 0 = 0 ∧
      z.1 z.2.2 1 = 0 ∧
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2), -1 ≤ z.2.1 t 0 ∧ z.2.1 t 0 ≤ 1) := by
  rw [rayleighFeasibleSet, mem_undelayedFeasibleSet_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  have hterm : (∀ k : Fin 2, rayleighTermConstraint (z.1 0) (z.1 z.2.2) z.2.2 k = 0) ↔
      z.1 z.2.2 0 = 0 ∧ z.1 z.2.2 1 = 0 := by
    simp only [Fin.forall_fin_two, rayleighTermConstraint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hctrl :
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2),
        ∀ k : Fin 2, rayleighControlConstraint (z.1 t) (z.2.1 t) t k ≤ 0) ↔
      (∀ᵐ t ∂volume.restrict (Icc 0 z.2.2), -1 ≤ z.2.1 t 0 ∧ z.2.1 t 0 ≤ 1) := by
    refine Filter.eventually_congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Fin.forall_fin_two, rayleighControlConstraint, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩; exact ⟨by linarith, by linarith⟩
  simp only [hterm, hctrl, IsEmpty.forall_iff]
  exact ⟨fun ⟨⟨h0, h1⟩, _, h2, _⟩ ↦ ⟨h0, h1, h2⟩,
    fun ⟨h0, h1, h2⟩ ↦ ⟨⟨h0, h1⟩, trivial, h2, fun _ _ ↦ trivial⟩⟩

/-- Competing Mayer objective functionals `φ₁(x(t_f), t_f) = t_f` and
`φ₂(x(t_f), t_f) = x₃(t_f)` for the Rayleigh problem (lines 557–558). -/
def rayleighObjectives : Fin 2 → EuclideanSpace ℝ (Fin 3) → ℝ → ℝ :=
  ![fun _ t_f ↦ t_f, fun x _ ↦ x 2]

/-- Decision maker's master objective `φ₀ = 100 φ₁² + φ₂²` on the Rayleigh Pareto front
(line 562). -/
def rayleighMasterObj (z : Trajectory 3 1) : ℝ :=
  100 * (mayerObj rayleighObjectives z 0) ^ 2 + (mayerObj rayleighObjectives z 1) ^ 2

end RayleighProblem

/-! ### Pontryagin Hamiltonian and adjoint equations (`\eqref{adj1}`–`\eqref{adj3}`) -/

section RayleighHamiltonianAndAdjoint

/-- Pontryagin Hamiltonian `H(x, u, λ)` for the augmented Rayleigh problem (lines 584–586):
`H(x, u, λ) = λ₁ x₂ + λ₂ (-x₁ + x₂ (1.4 - 0.14 x₂²) + 4 u) + λ₃ (x₁² + u²)`. -/
noncomputable def rayleighHamiltonian
    (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) (lam : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  lam 0 * x 1 +
    lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u) +
    lam 2 * (x 0 ^ 2 + u ^ 2)

/-- Definitional expansion of `rayleighHamiltonian`. -/
theorem rayleighHamiltonian_def
    (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) (lam : EuclideanSpace ℝ (Fin 3)) :
    rayleighHamiltonian x u lam =
      lam 0 * x 1 +
        lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u) +
        lam 2 * (x 0 ^ 2 + u ^ 2) := rfl

/-- Exact agreement of `rayleighHamiltonian` with the canonical Pontryagin Hamiltonian
`Dynamics.pontryaginHamiltonian` for `rayleighDynamics` and zero running cost `L = 0`. -/
theorem rayleighHamiltonian_eq_pontryaginHamiltonian
    (x : EuclideanSpace ℝ (Fin 3)) (u : ℝ) (lam : EuclideanSpace ℝ (Fin 3)) :
    rayleighHamiltonian x u lam =
      Dynamics.pontryaginHamiltonian (fun _ x' u' ↦ rayleighDynamics x' u')
        (fun _ _ _ ↦ 0) 0 x lam (WithLp.toLp 2 ![u]) := by
  have h0 : rayleighDynamics x (WithLp.toLp 2 ![u]) 0 = x 1 := rfl
  have h1 : rayleighDynamics x (WithLp.toLp 2 ![u]) 1 =
      -x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u := rfl
  have h2 : rayleighDynamics x (WithLp.toLp 2 ![u]) 2 = x 0 ^ 2 + u ^ 2 := rfl
  rw [Dynamics.pontryaginHamiltonian_apply, zero_add, rayleighHamiltonian_def,
    EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fin.sum_univ_three, h0, h1, h2]
  ring

/-- Adjoint ODE right-hand side `(-H_{x₁}, -H_{x₂}, -H_{x₃})` (equations
`\eqref{adj1}`–`\eqref{adj3}`, lines 591–593). -/
noncomputable def rayleighAdjointRHS
    (x lam : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![lam 1 - 2 * lam 2 * x 0,
    -lam 0 - lam 1 * ((14 / 10 : ℝ) - (42 / 100 : ℝ) * x 1 ^ 2), 0]

/-- Partial derivative `-∂H/∂x₁ = λ₂ - 2 λ₃ x₁` matching equation `\eqref{adj1}` (line 591). -/
theorem rayleighHamiltonian_deriv_x₀
    (x lam : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ rayleighHamiltonian (WithLp.toLp 2 ![s, x 1, x 2]) u lam)
      (-rayleighAdjointRHS x lam 0) (x 0) := by
  have heq :
      (fun s : ℝ ↦ rayleighHamiltonian (WithLp.toLp 2 ![s, x 1, x 2]) u lam) =
        fun s : ℝ ↦
          lam 0 * x 1 +
            lam 1 * (-s + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u) +
            lam 2 * (s ^ 2 + u ^ 2) := by
    ext s
    simp only [rayleighHamiltonian, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have h1 : HasDerivAt (fun _ : ℝ ↦ lam 0 * x 1) 0 (x 0) := hasDerivAt_const (x 0) _
  have h2 : HasDerivAt
      (fun s : ℝ ↦ lam 1 * (-s + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u))
      (lam 1 * (-1)) (x 0) :=
    (((hasDerivAt_id (x 0)).neg.add_const _).add_const (4 * u)).const_mul (lam 1)
  have h3 : HasDerivAt (fun s : ℝ ↦ lam 2 * (s ^ 2 + u ^ 2))
      (lam 2 * (2 * x 0 ^ (2 - 1))) (x 0) :=
    (((hasDerivAt_pow 2 (x 0)).add_const (u ^ 2)).const_mul (lam 2))
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [rayleighAdjointRHS, WithLp.ofLp_toLp, Matrix.cons_val_zero]
  ring

/-- Partial derivative `-∂H/∂x₂ = -λ₁ - λ₂ (1.4 - 0.42 x₂²)` matching equation `\eqref{adj2}`
(line 592). -/
theorem rayleighHamiltonian_deriv_x₁
    (x lam : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ rayleighHamiltonian (WithLp.toLp 2 ![x 0, s, x 2]) u lam)
      (-rayleighAdjointRHS x lam 1) (x 1) := by
  have heq :
      (fun s : ℝ ↦ rayleighHamiltonian (WithLp.toLp 2 ![x 0, s, x 2]) u lam) =
        fun s : ℝ ↦
          lam 0 * s +
            lam 1 * (-x 0 + s * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * s ^ 2) + 4 * u) +
            lam 2 * (x 0 ^ 2 + u ^ 2) := by
    ext s
    simp only [rayleighHamiltonian, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have h1 : HasDerivAt (fun s : ℝ ↦ lam 0 * s) (lam 0 * 1) (x 1) :=
    (hasDerivAt_id (x 1)).const_mul (lam 0)
  have hinner : HasDerivAt (fun s : ℝ ↦ (14 / 10 : ℝ) - (14 / 100 : ℝ) * s ^ 2)
      (0 - (14 / 100 : ℝ) * (2 * x 1 ^ (2 - 1))) (x 1) :=
    (hasDerivAt_const (x 1) _).sub ((hasDerivAt_pow 2 (x 1)).const_mul _)
  have hpoly : HasDerivAt
      (fun s : ℝ ↦ -x 0 + s * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * s ^ 2) + 4 * u)
      (1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) +
        x 1 * (0 - (14 / 100 : ℝ) * (2 * x 1 ^ (2 - 1)))) (x 1) :=
    (((hasDerivAt_id (x 1)).mul hinner).const_add (-x 0)).add_const (4 * u)
  have h2 := hpoly.const_mul (lam 1)
  have h3 : HasDerivAt (fun _ : ℝ ↦ lam 2 * (x 0 ^ 2 + u ^ 2)) 0 (x 1) :=
    hasDerivAt_const (x 1) _
  refine ((h1.add h2).add h3).congr_deriv ?_
  simp only [rayleighAdjointRHS, WithLp.ofLp_toLp, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- Partial derivative `-∂H/∂x₃ = 0` matching equation `\eqref{adj3}` (line 593). -/
theorem rayleighHamiltonian_deriv_x₂
    (x lam : EuclideanSpace ℝ (Fin 3)) (u : ℝ) :
    HasDerivAt
      (fun s : ℝ ↦ rayleighHamiltonian (WithLp.toLp 2 ![x 0, x 1, s]) u lam)
      (-rayleighAdjointRHS x lam 2) (x 2) := by
  have heq :
      (fun s : ℝ ↦ rayleighHamiltonian (WithLp.toLp 2 ![x 0, x 1, s]) u lam) =
        fun _ : ℝ ↦ rayleighHamiltonian x u lam := by
    ext s
    simp only [rayleighHamiltonian, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [heq]
  have hzero : rayleighAdjointRHS x lam 2 = 0 := rfl
  rw [hzero, neg_zero]
  exact hasDerivAt_const (x 2) _

/-- Constancy of the third costate `λ₃(t) = λ₃(0)` on `[0, t_f]` from `λ̇₃(t) = 0`
(equation `\eqref{adj3}`, lines 593–596). -/
theorem rayleighAdjoint_three_const
    {lam : ℝ → EuclideanSpace ℝ (Fin 3)} {t_f : ℝ}
    (hdiff : ∀ t ∈ Icc 0 t_f, HasDerivAt (fun s ↦ lam s 2) 0 t) :
    ∀ t ∈ Icc 0 t_f, lam t 2 = lam 0 2 := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hpos
  · rfl
  · obtain ⟨_, _, hslope⟩ := exists_hasDerivAt_eq_slope (fun s ↦ lam s 2) (fun _ ↦ 0) hpos
      (fun s hs ↦ (hdiff s ⟨hs.1, hs.2.trans ht.2⟩).continuousAt.continuousWithinAt)
      (fun s hs ↦ hdiff s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
    have hnum : lam t 2 - lam 0 2 = 0 := by
      have hmul := congrArg (· * (t - 0)) hslope
      rw [zero_mul, div_mul_cancel₀ _ (sub_pos.mpr hpos).ne'] at hmul
      exact hmul.symm
    exact sub_eq_zero.mp hnum

end RayleighHamiltonianAndAdjoint

/-! ### Pointwise Hamiltonian minimization and switching function
(`\eqref{toc_opt_cont1}`–`\eqref{opt_cont}`) -/

section RayleighControlLaw

/-- Bang–bang time-optimal control law for `w ∈ [w_f, 1]` when `λ₂(t) ≠ 0`
(equation `\eqref{toc_opt_cont1}`, lines 607–612). -/
noncomputable def rayleighTimeOptimalControl (lam₂ : ℝ) : ℝ :=
  if lam₂ < 0 then 1 else -1

/-- Interior linear-quadratic clamped control law for `0 ≤ w < w_f` and `λ̄₃ > 0`
(equation `\eqref{gen_opt_cont1}`, lines 617–622). -/
noncomputable def rayleighInteriorControl (lam₂ lam₃Bar : ℝ) : ℝ :=
  if 2 * lam₂ < -lam₃Bar then 1
  else if 2 * lam₂ ≤ lam₃Bar then -2 * lam₂ / lam₃Bar
  else -1

/-- Definitional expansion of `rayleighInteriorControl`. -/
theorem rayleighInteriorControl_def (lam₂ lam₃Bar : ℝ) :
    rayleighInteriorControl lam₂ lam₃Bar =
      if 2 * lam₂ < -lam₃Bar then 1
      else if 2 * lam₂ ≤ lam₃Bar then -2 * lam₂ / lam₃Bar
      else -1 := rfl

/-- Scaled Rayleigh switching function `σ^w(t)` (equation `\eqref{switch_fun}`, lines 625–628). -/
noncomputable def rayleighSwitchingFun (w_f w lam₂ lam₃Bar : ℝ) : ℝ :=
  if w < w_f then 2 * lam₂ / lam₃Bar else 16 * lam₂

/-- Combined Rayleigh optimal control law in terms of the switching function `σ^w(t)`
(equation `\eqref{opt_cont}`, lines 632–642). -/
noncomputable def rayleighCombinedControl (w_f w lam₂ lam₃Bar : ℝ) : ℝ :=
  let sigma := rayleighSwitchingFun w_f w lam₂ lam₃Bar
  if w < w_f then
    if sigma < -1 then 1
    else if sigma ≤ 1 then -2 * lam₂ / lam₃Bar
    else -1
  else
    if sigma < 0 then 1 else -1

/-- **Time-optimal bang–bang Hamiltonian minimization (`\eqref{toc_opt_cont1}`, lines 603–612)**:
when `λ₂ ≠ 0`, `v ∈ [-1, 1]` minimizes `v ↦ λ₂ v` on `[-1, 1]` if and only if
`v = rayleighTimeOptimalControl λ₂`. -/
theorem rayleigh_timeOptimal_minimizer_iff {lam₂ v : ℝ} (hlam₂ : lam₂ ≠ 0) (hv : v ∈ Icc (-1) 1) :
    IsMinOn (fun u : ℝ ↦ lam₂ * u) (Icc (-1) 1) v ↔ v = rayleighTimeOptimalControl lam₂ := by
  rw [rayleighTimeOptimalControl]
  rcases lt_or_gt_of_ne hlam₂ with hneg | hpos
  · simp only [hneg, ↓reduceIte]
    refine ⟨fun hmin ↦ ?_, fun hEq ↦ ?_⟩
    · have hle : lam₂ * v ≤ lam₂ * 1 := hmin ⟨by norm_num, le_rfl⟩
      have hge : 1 ≤ v := by nlinarith
      exact le_antisymm hv.2 hge
    · subst hEq
      exact isMinOn_iff.mpr fun u hu ↦ by nlinarith [hu.2]
  · have hnot : ¬ lam₂ < 0 := not_lt.mpr hpos.le
    simp only [hnot, ↓reduceIte]
    refine ⟨fun hmin ↦ ?_, fun hEq ↦ ?_⟩
    · have hle : lam₂ * v ≤ lam₂ * (-1) := hmin ⟨le_rfl, by norm_num⟩
      have hle' : v ≤ -1 := by nlinarith
      exact le_antisymm hle' hv.1
    · subst hEq
      exact isMinOn_iff.mpr fun u hu ↦ by nlinarith [hu.1]

/-- **Time-optimal Rayleigh Hamiltonian minimization (`\eqref{toc_opt_cont1}`, lines 603–612)**:
when `lam 2 = 0` and `lam 1 ≠ 0`, a control `v ∈ [-1, 1]` minimizes
`u ↦ rayleighHamiltonian x u lam` over `[-1, 1]` if and only if
`v = rayleighTimeOptimalControl (lam 1)`. -/
theorem rayleigh_timeOptimal_hamiltonian_minimizer_iff
    (x lam : EuclideanSpace ℝ (Fin 3)) {v : ℝ}
    (hlam₂ : lam 2 = 0) (hlam₁ : lam 1 ≠ 0) (hv : v ∈ Icc (-1) 1) :
    IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) v ↔
      v = rayleighTimeOptimalControl (lam 1) := by
  have heq :
      IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) v ↔
        IsMinOn (fun u : ℝ ↦ lam 1 * u) (Icc (-1) 1) v := by
    simp only [isMinOn_iff, rayleighHamiltonian_def, hlam₂, zero_mul, add_zero]
    refine ⟨fun h u hu ↦ ?_, fun h u hu ↦ ?_⟩
    · have hle := h u hu
      have heq_v :
          lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * v) =
            lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2)) +
              4 * (lam 1 * v) := by
        ring
      have heq_u :
          lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u) =
            lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2)) +
              4 * (lam 1 * u) := by
        ring
      linarith
    · have hle := h u hu
      have heq_v :
          lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * v) =
            lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2)) +
              4 * (lam 1 * v) := by
        ring
      have heq_u :
          lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2) + 4 * u) =
            lam 1 * (-x 0 + x 1 * ((14 / 10 : ℝ) - (14 / 100 : ℝ) * x 1 ^ 2)) +
              4 * (lam 1 * u) := by
        ring
      linarith
  exact heq.trans (rayleigh_timeOptimal_minimizer_iff hlam₁ hv)

/-- **Interior Rayleigh Hamiltonian minimization (`\eqref{gen_opt_cont}`, `\eqref{gen_opt_cont1}`,
lines 598–622)**:
when `0 < λ̄₃` and `lam 2 = λ̄₃`, a control `v ∈ [-1, 1]` minimizes
`u ↦ rayleighHamiltonian x u lam` over `[-1, 1]` if and only if
`v = rayleighInteriorControl (lam 1) λ̄₃`. -/
theorem rayleigh_interior_minimizer_iff
    (x lam : EuclideanSpace ℝ (Fin 3)) {lam₃Bar v : ℝ}
    (hlam₃_eq : lam 2 = lam₃Bar) (hlam₃_pos : 0 < lam₃Bar) (hv : v ∈ Icc (-1) 1) :
    IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) v ↔
      v = rayleighInteriorControl (lam 1) lam₃Bar := by
  have hdiff : ∀ u : ℝ,
      rayleighHamiltonian x u lam -
          rayleighHamiltonian x (rayleighInteriorControl (lam 1) lam₃Bar) lam =
        lam₃Bar * (u - rayleighInteriorControl (lam 1) lam₃Bar) ^ 2 +
          2 * (2 * lam 1 + lam₃Bar * rayleighInteriorControl (lam 1) lam₃Bar) *
            (u - rayleighInteriorControl (lam 1) lam₃Bar) := by
    intro u
    simp only [rayleighHamiltonian, hlam₃_eq]
    ring
  have hopt_mem : rayleighInteriorControl (lam 1) lam₃Bar ∈ Icc (-1) 1 := by
    rw [rayleighInteriorControl]
    split_ifs with h1 h2
    · exact ⟨by norm_num, le_rfl⟩
    · push Not at h1
      rw [mem_Icc, le_div_iff₀ hlam₃_pos, div_le_iff₀ hlam₃_pos]
      exact ⟨by linarith, by linarith⟩
    · exact ⟨le_rfl, by norm_num⟩
  have hgrad_nonneg : ∀ u ∈ Icc (-1) 1,
      0 ≤ (2 * lam 1 + lam₃Bar * rayleighInteriorControl (lam 1) lam₃Bar) *
        (u - rayleighInteriorControl (lam 1) lam₃Bar) := by
    intro u hu
    rw [rayleighInteriorControl]
    split_ifs with h1 h2
    · have h1' : 2 * lam 1 + lam₃Bar * 1 < 0 := by linarith
      exact mul_nonneg_of_nonpos_of_nonpos h1'.le (sub_nonpos.mpr hu.2)
    · have hzero : 2 * lam 1 + lam₃Bar * (-2 * lam 1 / lam₃Bar) = 0 := by
        field_simp [hlam₃_pos.ne']
        ring
      rw [hzero, zero_mul]
    · push Not at h2
      have h2' : 0 < 2 * lam 1 + lam₃Bar * (-1) := by linarith
      exact mul_nonneg h2'.le (sub_nonneg.mpr hu.1)
  refine ⟨fun hmin ↦ ?_, fun hEq ↦ ?_⟩
  · have hle :
        rayleighHamiltonian x v lam ≤
          rayleighHamiltonian x (rayleighInteriorControl (lam 1) lam₃Bar) lam := hmin hopt_mem
    have hdiff_v := hdiff v
    have hg := hgrad_nonneg v hv
    have hsq_nonpos : lam₃Bar * (v - rayleighInteriorControl (lam 1) lam₃Bar) ^ 2 ≤ 0 := by
      linarith
    have hsq_eq : (v - rayleighInteriorControl (lam 1) lam₃Bar) ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right hsq_nonpos hlam₃_pos) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq_eq)
  · subst hEq
    refine isMinOn_iff.mpr fun u hu ↦ ?_
    have hdiff_u := hdiff u
    have hg := hgrad_nonneg u hu
    have hsq := mul_nonneg hlam₃_pos.le (sq_nonneg (u - rayleighInteriorControl (lam 1) lam₃Bar))
    linarith

/-- **Equivalence of the combined switching-function control law `\eqref{opt_cont}` with
`\eqref{toc_opt_cont1}` and `\eqref{gen_opt_cont1}` (lines 624–643)** whenever `0 < λ̄₃`. -/
theorem rayleigh_combined_control_law {w_f w lam₂ lam₃Bar : ℝ} (hlam₃ : 0 < lam₃Bar) :
    rayleighCombinedControl w_f w lam₂ lam₃Bar =
      if w < w_f then rayleighInteriorControl lam₂ lam₃Bar
      else rayleighTimeOptimalControl lam₂ := by
  have hlt_iff : 2 * lam₂ / lam₃Bar < -1 ↔ 2 * lam₂ < -lam₃Bar := by
    rw [div_lt_iff₀ hlam₃]
    constructor <;> intro h <;> linarith
  have hle_iff : 2 * lam₂ / lam₃Bar ≤ 1 ↔ 2 * lam₂ ≤ lam₃Bar := by
    rw [div_le_iff₀ hlam₃]
    constructor <;> intro h <;> linarith
  have h16 : 16 * lam₂ < 0 ↔ lam₂ < 0 := by
    constructor <;> intro h <;> linarith
  by_cases hw : w < w_f
  · simp only [rayleighCombinedControl, rayleighSwitchingFun, rayleighInteriorControl,
      hw, ↓reduceIte, hlt_iff, hle_iff]
  · simp only [rayleighCombinedControl, rayleighSwitchingFun, rayleighTimeOptimalControl,
      hw, ↓reduceIte, h16]

/-- **Combined switching-function Hamiltonian minimization (`\eqref{opt_cont}`, lines 624–643)**:
whether in the interior regime `w < w_f` (with `lam 2 = λ̄₃ > 0`) or the time-optimal regime
`w_f ≤ w` (with `lam 2 = 0` and `lam 1 ≠ 0`), a control `v ∈ [-1, 1]` minimizes
`u ↦ rayleighHamiltonian x u lam` over `[-1, 1]` if and only if
`v = rayleighCombinedControl w_f w (lam 1) λ̄₃`. -/
theorem rayleigh_combined_hamiltonian_minimizer_iff
    (w_f w lam₃Bar v : ℝ) (x lam : EuclideanSpace ℝ (Fin 3)) (hv : v ∈ Icc (-1) 1)
    (h_int : w < w_f → lam 2 = lam₃Bar ∧ 0 < lam₃Bar)
    (h_bang : ¬ w < w_f → lam 2 = 0 ∧ lam 1 ≠ 0) :
    IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) v ↔
      v = rayleighCombinedControl w_f w (lam 1) lam₃Bar := by
  by_cases hw : w < w_f
  · obtain ⟨hlam2, hlam3_pos⟩ := h_int hw
    have hlaw :
        rayleighCombinedControl w_f w (lam 1) lam₃Bar =
          rayleighInteriorControl (lam 1) lam₃Bar := by
      simp only [rayleigh_combined_control_law hlam3_pos, hw, ↓reduceIte]
    rw [hlaw]
    exact rayleigh_interior_minimizer_iff x lam hlam2 hlam3_pos hv
  · obtain ⟨hlam2, hlam1⟩ := h_bang hw
    have h16 : 16 * lam 1 < 0 ↔ lam 1 < 0 := ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
    have hlaw :
        rayleighCombinedControl w_f w (lam 1) lam₃Bar =
          rayleighTimeOptimalControl (lam 1) := by
      simp only [rayleighCombinedControl, rayleighSwitchingFun, rayleighTimeOptimalControl,
        hw, ↓reduceIte, h16]
    rw [hlaw]
    exact rayleigh_timeOptimal_hamiltonian_minimizer_iff x lam hlam2 hlam1 hv

/-- **Unconditional non-degenerate witness for `rayleigh_interior_minimizer_iff`**:
at `x = (1, -1, 0)`, `lam = (1, -1, 4)` (`λ̄₃ = 4 > 0`), the strictly interior control
`u* = 1 / 2 ∈ (-1, 1)` is the unique minimizer of `u ↦ rayleighHamiltonian x u lam` over
`[-1, 1]`, matching `rayleighInteriorControl (lam 1) 4 = 1 / 2`. -/
theorem exists_rayleigh_interior_minimizer_witness :
    ∃ (x lam : EuclideanSpace ℝ (Fin 3)) (lam₃Bar uStar : ℝ),
      0 < lam₃Bar ∧ lam 2 = lam₃Bar ∧
      uStar ∈ Ioo (-1 : ℝ) 1 ∧
      uStar = rayleighInteriorControl (lam 1) lam₃Bar ∧
      IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) uStar ∧
      (∀ v ∈ Icc (-1) 1,
        IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) v → v = uStar) := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  let lam : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 4]
  have hlam1 : lam 1 = -1 := by simp [lam]
  have hlam2 : lam 2 = 4 := by simp [lam]
  have hctrl : (1 / 2 : ℝ) = rayleighInteriorControl (lam 1) 4 := by
    rw [rayleighInteriorControl_def, hlam1]
    split_ifs <;> linarith
  have hmem : (1 / 2 : ℝ) ∈ Icc (-1) 1 := ⟨by norm_num, by norm_num⟩
  have hmin :
      IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) (1 / 2) :=
    (rayleigh_interior_minimizer_iff x lam hlam2 (by norm_num) hmem).mpr hctrl
  have huniq :
      ∀ v ∈ Icc (-1) 1,
        IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam) (Icc (-1) 1) v → v = 1 / 2 := by
    intro v hv hvm
    exact ((rayleigh_interior_minimizer_iff x lam hlam2 (by norm_num) hv).mp hvm).trans hctrl.symm
  exact ⟨x, lam, 4, 1 / 2, by norm_num, hlam2, ⟨by norm_num, by norm_num⟩, hctrl, hmin, huniq⟩

/-- **Unconditional non-degenerate witness for `rayleigh_combined_control_law` and
`rayleigh_combined_hamiltonian_minimizer_iff`**:
with `w_f = 9 / 10`, `λ̄₃ = 4 > 0`, and `x = (1, -1, 0)`:
- in the interior regime `w₁ = 1 / 2 < w_f` with `lam₁ = (1, -1, 4)`, the combined switching law
  selects the strictly interior control `u₁ = 1 / 2 ∈ (-1, 1)` minimizing `rayleighHamiltonian`;
- in the bang–bang regime `w₂ = 1 ≥ w_f` with `lam₂ = (1, -2, 0)`, the combined switching law
  selects the boundary control `u₂ = 1` minimizing `rayleighHamiltonian`, with `u₁ ≠ u₂`. -/
theorem exists_rayleigh_combined_control_witness :
    ∃ (w_f w₁ w₂ lam₃Bar u₁ u₂ : ℝ) (x lam₁ lam₂ : EuclideanSpace ℝ (Fin 3)),
      0 < w_f ∧ w₁ < w_f ∧ w_f ≤ w₂ ∧ 0 < lam₃Bar ∧
      lam₁ 2 = lam₃Bar ∧ lam₂ 2 = 0 ∧ lam₂ 1 ≠ 0 ∧
      u₁ ∈ Ioo (-1 : ℝ) 1 ∧
      u₁ = rayleighCombinedControl w_f w₁ (lam₁ 1) lam₃Bar ∧
      u₁ = rayleighInteriorControl (lam₁ 1) lam₃Bar ∧
      IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam₁) (Icc (-1) 1) u₁ ∧
      u₂ ∈ Icc (-1 : ℝ) 1 ∧
      u₂ = rayleighCombinedControl w_f w₂ (lam₂ 1) lam₃Bar ∧
      u₂ = rayleighTimeOptimalControl (lam₂ 1) ∧
      IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam₂) (Icc (-1) 1) u₂ ∧
      u₁ ≠ u₂ := by
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 0]
  let lam₁ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -1, 4]
  let lam₂ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, -2, 0]
  have hlam₁_1 : lam₁ 1 = -1 := by simp [lam₁]
  have hlam₁_2 : lam₁ 2 = 4 := by simp [lam₁]
  have hlam₂_1 : lam₂ 1 = -2 := by simp [lam₂]
  have hlam₂_2 : lam₂ 2 = 0 := by simp [lam₂]
  have hw₁ : (1 / 2 : ℝ) < 9 / 10 := by norm_num
  have hw₂ : ¬ (1 : ℝ) < 9 / 10 := by norm_num
  have hu₁_int : (1 / 2 : ℝ) = rayleighInteriorControl (lam₁ 1) 4 := by
    rw [rayleighInteriorControl_def, hlam₁_1]
    split_ifs <;> linarith
  have hu₁_comb : (1 / 2 : ℝ) = rayleighCombinedControl (9 / 10) (1 / 2) (lam₁ 1) 4 := by
    rw [rayleigh_combined_control_law (by norm_num)]
    simp only [hw₁, ↓reduceIte]
    exact hu₁_int
  have hu₂_bang : (1 : ℝ) = rayleighTimeOptimalControl (lam₂ 1) := by
    rw [rayleighTimeOptimalControl, hlam₂_1]
    norm_num
  have hu₂_comb : (1 : ℝ) = rayleighCombinedControl (9 / 10) 1 (lam₂ 1) 4 := by
    rw [rayleigh_combined_control_law (by norm_num)]
    simp only [hw₂, ↓reduceIte]
    exact hu₂_bang
  have hmin₁ : IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam₁) (Icc (-1) 1) (1 / 2) :=
    (rayleigh_combined_hamiltonian_minimizer_iff (9 / 10) (1 / 2) 4 (1 / 2) x lam₁
      ⟨by norm_num, by norm_num⟩ (fun _ ↦ ⟨hlam₁_2, by norm_num⟩)
      (fun h ↦ absurd hw₁ h)).mpr hu₁_comb
  have hmin₂ : IsMinOn (fun u : ℝ ↦ rayleighHamiltonian x u lam₂) (Icc (-1) 1) 1 :=
    (rayleigh_combined_hamiltonian_minimizer_iff (9 / 10) 1 4 1 x lam₂
      ⟨by norm_num, le_rfl⟩ (fun h ↦ absurd h hw₂)
      (fun _ ↦ ⟨hlam₂_2, by rw [hlam₂_1]; norm_num⟩)).mpr hu₂_comb
  refine ⟨9 / 10, 1 / 2, 1, 4, 1 / 2, 1, x, lam₁, lam₂,
    by norm_num, hw₁, by norm_num, by norm_num, hlam₁_2, hlam₂_2, ?_,
    ⟨by norm_num, by norm_num⟩, hu₁_comb, hu₁_int, hmin₁,
    ⟨by norm_num, le_rfl⟩, hu₂_comb, hu₂_bang, hmin₂, by norm_num⟩
  rw [hlam₂_1]
  norm_num

end RayleighControlLaw

/-! ### Numerical verification of Rayleigh essential interval and master objective -/

section RayleighNumericalBounds

/-- Exact bounds on the essential interval endpoints `(w₀, w_f)` from `\eqref{w0wf}` at the
reported Rayleigh boundary values `(φ₁^{w₀}, φ₂^{w₀}) = (5.000, 44.71)` and
`(φ₁^{w_f}, φ₂^{w_f}) = (3.668, 46.50)` with utopia point `(0, 0)`, confirming
`[w₀, w_f] ≈ [0.8994, 0.9269]` (lines 648–652). -/
theorem rayleigh_essential_interval_bounds :
    (8994 / 10000 : ℝ) < essentialWeightStart (4471 / 100) 5 0 0 ∧
      essentialWeightStart (4471 / 100) 5 0 0 < (8995 / 10000 : ℝ) ∧
      (9268 / 10000 : ℝ) < essentialWeightEnd (3668 / 1000) (4650 / 100) 0 0 ∧
      essentialWeightEnd (3668 / 1000) (4650 / 100) 0 0 < (9269 / 10000 : ℝ) := by
  rw [essentialWeightStart_def, essentialWeightEnd_def]
  norm_num

/-- Exact evaluation of `100 φ₁² + φ₂²` and its square root at `(φ₁^{w*}, φ₂^{w*}) = (3.709, 45.51)`
(lines 656–657: `√(100 · 3.709² + 45.51²) ≈ 58.71`). -/
theorem rayleigh_master_objective_eval :
    (100 : ℝ) * (3709 / 1000) ^ 2 + (4551 / 100) ^ 2 = 34468282 / 10000 ∧
      (5870 / 100 : ℝ) < Real.sqrt ((100 : ℝ) * (3709 / 1000) ^ 2 + (4551 / 100) ^ 2) ∧
      Real.sqrt ((100 : ℝ) * (3709 / 1000) ^ 2 + (4551 / 100) ^ 2) < (5872 / 100 : ℝ) := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [Real.lt_sqrt (by norm_num)]
    norm_num
  · rw [Real.sqrt_lt' (by norm_num)]
    norm_num

end RayleighNumericalBounds

end Papers.arxiv_2301_13327
