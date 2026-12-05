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

public import Papers.arxiv_2311_10053.Defs

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.Smoothness

/-!
# Lyapunov Damped Inertial Algorithm (LYDIA): Discretization and Convergence

Explicit inertial discretization of the autonomous Lyapunov Damping (`LD`) dynamical system and
convergence theory for the **LY**apunov **D**amped **I**nertial **A**lgorithm (`LYDIA`) from
Severin Maier, Camille Castera, and Peter Ochs, *Near-optimal Closed-loop Method via Lyapunov
Damping for Convex Optimization* (`arXiv:2311.10053v1`, Section 5.1).

Given a real Hilbert space `H`, an objective `f : H → ℝ` with global infimum `fStar f`, a positive
step-size `s > 0` (corresponding to time-discretization step `√s`), and consecutive iterates
`(x_k, x_{k-1})`, the discrete Lyapunov energy is
`discreteLDEnergy f s x_k x_{k-1} = f x_k - fStar f + (1 / 2) * ‖(1 / √s) • (x_k - x_{k-1})‖ ^ 2`.
Scaling the discrete damping by `√E_0` gives the inertial coefficient `β_k = √E_k / √E_0`, the
Nesterov-style extrapolated point `y_k = x_k + (1 - β_k) • (x_k - x_{k-1})`, and the gradient update
`x_{k+1} = y_k - s • gradient f y_k`.

## Main declarations

* `Papers.arxiv_2311_10053.discreteLDEnergy`, `Papers.arxiv_2311_10053.discreteLDDamping`:
  discrete Lyapunov energy and
  square-root damping, with positive-step simplification
  (`Papers.arxiv_2311_10053.discreteLDEnergy_eq_of_pos`), nonnegativity, optimality-gap and
  kinetic bounds,
  zero-set characterization (`Papers.arxiv_2311_10053.discreteLDEnergy_eq_zero_iff`), and the
  unscaled
  finite-difference equivalence (`Papers.arxiv_2311_10053.discreteLD_step_eq_zero_iff`).
* `Papers.arxiv_2311_10053.lydiaState`, `Papers.arxiv_2311_10053.lydiaIter`,
  `Papers.arxiv_2311_10053.lydiaPrev`,
  `Papers.arxiv_2311_10053.lydiaEnergy`, `Papers.arxiv_2311_10053.lydiaBeta`,
  `Papers.arxiv_2311_10053.lydiaExtrap`: recursive state
  evolution and iterate/energy/extrapolation projections for `LYDIA`, together with zero-energy
  stationarity (`Papers.arxiv_2311_10053.lydia_eq_init_of_energy_zero`).
* `Papers.arxiv_2311_10053.refined_descent_le`, `Papers.arxiv_2311_10053.lydiaEnergy_succ_le`,
  `Papers.arxiv_2311_10053.antitone_lydiaEnergy`,
  `Papers.arxiv_2311_10053.sum_lydia_dissipation_le`: the refined convex
  `L`-smooth descent inequality, one-step discrete Lyapunov decrease, energy monotonicity, and
  telescoping dissipation bound.
* `Papers.arxiv_2311_10053.lydia_convergence`,
  `Papers.arxiv_2311_10053.lydia_convergence_of_lipschitzWith`,
  `Papers.arxiv_2311_10053.exists_tendsto_apply_lydiaIter`,
  `Papers.arxiv_2311_10053.tendsto_norm_lydiaIter_sub_lydiaPrev_zero`,
  `Papers.arxiv_2311_10053.tendsto_norm_gradient_lydiaIter_zero`: general Hilbert-space
  convergence of energy,
  objective values, step norms `‖x_k - x_{k-1}‖`, and gradient norms `‖gradient f x_k‖` for
  `0 < s ≤ 1 / L`.
* `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero`,
  `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero_of_lipschitzWith`,
  `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero_of_isBounded`: convergence
  `f x_k → fStar f`
  and `E_k → 0` in finite dimension when `(x_k)` admits a bounded subsequence.

## Source correspondence

Read against `arxiv.tex` (`arXiv:2311.10053v1`), Section 5.1
(`\label{sec::exp}`, `lines 615–716`):

* `\label{eq::discretelyapunov}` (`lines 620–623`): `Papers.arxiv_2311_10053.discreteLDEnergy`,
  `Papers.arxiv_2311_10053.discreteLDEnergy_eq_of_pos`,
  `Papers.arxiv_2311_10053.discreteLDEnergy_eq_zero_iff`,
  `Papers.arxiv_2311_10053.discreteLDDamping`.
* `\label{eq::general discretization}` (`lines 625–631`):
  `Papers.arxiv_2311_10053.discreteLD_step_eq_zero_iff`.
* `\label{algo::LD}` (`lines 634–642`): `Papers.arxiv_2311_10053.lydiaState`,
  `Papers.arxiv_2311_10053.lydiaIter`,
  `Papers.arxiv_2311_10053.lydiaPrev`, `Papers.arxiv_2311_10053.lydiaEnergy`,
  `Papers.arxiv_2311_10053.lydiaBeta`,
  `Papers.arxiv_2311_10053.lydiaExtrap`, `Papers.arxiv_2311_10053.lydiaIter_succ`,
  `Papers.arxiv_2311_10053.lydia_eq_init_of_energy_zero`.
* `\label{thm::LYDIAconv}` (`lines 645–708`):
  - `\label{eq::refineddescentlemma}`: `Papers.arxiv_2311_10053.refined_descent_le`.
  - `\label{eq::Ekdecrease}`: `Papers.arxiv_2311_10053.lydiaEnergy_succ_le`.
  - `\label{item::Ek}`: `Papers.arxiv_2311_10053.antitone_lydiaEnergy`,
    `Papers.arxiv_2311_10053.lydiaEnergy_le_init`,
    `Papers.arxiv_2311_10053.lydiaBeta_le_one`,
    `Papers.arxiv_2311_10053.exists_tendsto_lydiaEnergy`.
  - `\label{eq::SumEk}`: `Papers.arxiv_2311_10053.sum_lydia_dissipation_le`.
  - `\label{item::f}`: `Papers.arxiv_2311_10053.tendsto_norm_lydiaIter_sub_lydiaPrev_zero`,
    `Papers.arxiv_2311_10053.tendsto_norm_lydiaIter_succ_sub_zero`,
    `Papers.arxiv_2311_10053.exists_tendsto_apply_lydiaIter`.
  - `\label{item::grad}`: `Papers.arxiv_2311_10053.tendsto_norm_gradient_lydiaIter_zero`.
  - Bundled Hilbert-space claims `(i)–(iii)`: `Papers.arxiv_2311_10053.lydia_convergence`,
    `Papers.arxiv_2311_10053.lydia_convergence_of_lipschitzWith`.
  - Finite-dimensional optimality claim (`line 654`, `line 707`):
    `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero`,
    `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero_of_lipschitzWith`,
    `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero_of_isBounded`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter PaperLib.Optimization.FirstOrder Set Topology
open scoped ContDiff InnerProductSpace NNReal

namespace Papers.arxiv_2311_10053

/-! ### Discrete Lyapunov energy and unscaled discretization -/

section DiscreteLDEnergy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Discrete Lyapunov energy
`f xCurr - fStar f + (1 / 2) * ‖(1 / Real.sqrt s) • (xCurr - xPrev)‖ ^ 2` associated with objective
`f : H → ℝ`, step-size `s : ℝ`, current iterate `xCurr`, and previous iterate `xPrev`. -/
noncomputable def discreteLDEnergy (f : H → ℝ) (s : ℝ) (xCurr xPrev : H) : ℝ :=
  f xCurr - fStar f + (1 / 2) * ‖(1 / Real.sqrt s) • (xCurr - xPrev)‖ ^ 2

/-- Defining formula for `Papers.arxiv_2311_10053.discreteLDEnergy`. -/
theorem discreteLDEnergy_def (f : H → ℝ) (s : ℝ) (xCurr xPrev : H) :
    discreteLDEnergy f s xCurr xPrev =
      f xCurr - fStar f + (1 / 2) * ‖(1 / Real.sqrt s) • (xCurr - xPrev)‖ ^ 2 := rfl

/-- When `xCurr = xPrev`, the discrete kinetic term vanishes and `discreteLDEnergy` reduces to the
optimality gap `f x - fStar f`. -/
@[simp, grind =] theorem discreteLDEnergy_self (f : H → ℝ) (s : ℝ) (x : H) :
    discreteLDEnergy f s x x = f x - fStar f := by
  simp [discreteLDEnergy_def]

/-- For positive step-size `0 < s`, `discreteLDEnergy f s xCurr xPrev` simplifies to
`f xCurr - fStar f + (1 / (2 * s)) * ‖xCurr - xPrev‖ ^ 2`. -/
theorem discreteLDEnergy_eq_of_pos {f : H → ℝ} {s : ℝ} (hs : 0 < s) (xCurr xPrev : H) :
    discreteLDEnergy f s xCurr xPrev =
      f xCurr - fStar f + (1 / (2 * s)) * ‖xCurr - xPrev‖ ^ 2 := by
  rw [discreteLDEnergy_def, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow, div_pow,
    one_pow, Real.sq_sqrt hs.le]
  ring

/-- Nonnegativity of `discreteLDEnergy` whenever `f` is bounded from below. -/
theorem discreteLDEnergy_nonneg {f : H → ℝ} {s : ℝ} (hbdd : BddBelow (Set.range f))
    (xCurr xPrev : H) : 0 ≤ discreteLDEnergy f s xCurr xPrev := by
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖(1 / Real.sqrt s) • (xCurr - xPrev)‖ ^ 2 := by positivity
  linarith [sub_fStar_nonneg hbdd xCurr, discreteLDEnergy_def f s xCurr xPrev]

/-- The optimality gap `f xCurr - fStar f` never exceeds `discreteLDEnergy f s xCurr xPrev`. -/
theorem sub_fStar_le_discreteLDEnergy {f : H → ℝ} {s : ℝ} {xCurr xPrev : H} :
    f xCurr - fStar f ≤ discreteLDEnergy f s xCurr xPrev := by
  have hkin : 0 ≤ (1 / 2 : ℝ) * ‖(1 / Real.sqrt s) • (xCurr - xPrev)‖ ^ 2 := by positivity
  linarith [discreteLDEnergy_def f s xCurr xPrev]

/-- Kinetic-term bound `(1 / (2 * s)) * ‖xCurr - xPrev‖ ^ 2 ≤ discreteLDEnergy f s xCurr xPrev`
for `0 < s` when `f` is bounded from below. -/
theorem kinetic_le_discreteLDEnergy {f : H → ℝ} {s : ℝ} {xCurr xPrev : H} (hs : 0 < s)
    (hbdd : BddBelow (Set.range f)) :
    (1 / (2 * s)) * ‖xCurr - xPrev‖ ^ 2 ≤ discreteLDEnergy f s xCurr xPrev := by
  rw [discreteLDEnergy_eq_of_pos hs]
  linarith [sub_fStar_nonneg hbdd xCurr]

/-- Zero-set characterization of `discreteLDEnergy` for `0 < s` when `f` is bounded from below:
`discreteLDEnergy f s xCurr xPrev = 0` if and only if `xCurr ∈ argminSet f` and `xCurr = xPrev`. -/
theorem discreteLDEnergy_eq_zero_iff {f : H → ℝ} {s : ℝ} {xCurr xPrev : H} (hs : 0 < s)
    (hbdd : BddBelow (Set.range f)) :
    discreteLDEnergy f s xCurr xPrev = 0 ↔ xCurr ∈ argminSet f ∧ xCurr = xPrev := by
  rw [discreteLDEnergy_eq_of_pos hs, mem_argminSet_iff_apply_eq_fStar hbdd]
  have hgap : 0 ≤ f xCurr - fStar f := sub_fStar_nonneg hbdd xCurr
  have hcoef : 0 < (1 / (2 * s) : ℝ) := by positivity
  have hkin : 0 ≤ (1 / (2 * s)) * ‖xCurr - xPrev‖ ^ 2 := by positivity
  refine ⟨fun h0 ↦ ?_, fun ⟨hfx, hxx⟩ ↦ by subst hxx; simp [hfx]⟩
  have hgap0 : f xCurr = fStar f := sub_eq_zero.mp (by linarith)
  have hkin0 : (1 / (2 * s)) * ‖xCurr - xPrev‖ ^ 2 = 0 := by linarith
  have hsq0 : ‖xCurr - xPrev‖ ^ 2 = 0 :=
    (mul_eq_zero.mp hkin0).resolve_left hcoef.ne'
  exact ⟨hgap0, sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0))⟩

/-- Discrete Lyapunov damping coefficient `√(discreteLDEnergy f s xCurr xPrev)`. -/
noncomputable def discreteLDDamping (f : H → ℝ) (s : ℝ) (xCurr xPrev : H) : ℝ :=
  Real.sqrt (discreteLDEnergy f s xCurr xPrev)

/-- Defining formula for `Papers.arxiv_2311_10053.discreteLDDamping`. -/
theorem discreteLDDamping_def (f : H → ℝ) (s : ℝ) (xCurr xPrev : H) :
    discreteLDDamping f s xCurr xPrev = Real.sqrt (discreteLDEnergy f s xCurr xPrev) := rfl

/-- Nonnegativity of the discrete Lyapunov damping coefficient. -/
@[simp] theorem discreteLDDamping_nonneg (f : H → ℝ) (s : ℝ) (xCurr xPrev : H) :
    0 ≤ discreteLDDamping f s xCurr xPrev :=
  Real.sqrt_nonneg _

/-- Zero-set characterization of `discreteLDDamping` for `0 < s` when `f` is bounded from below. -/
theorem discreteLDDamping_eq_zero_iff {f : H → ℝ} {s : ℝ} {xCurr xPrev : H} (hs : 0 < s)
    (hbdd : BddBelow (Set.range f)) :
    discreteLDDamping f s xCurr xPrev = 0 ↔ xCurr ∈ argminSet f ∧ xCurr = xPrev := by
  rw [discreteLDDamping_def, Real.sqrt_eq_zero (discreteLDEnergy_nonneg hbdd xCurr xPrev),
    discreteLDEnergy_eq_zero_iff hs hbdd]

end DiscreteLDEnergy

section UnscaledDiscretization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Algebraic equivalence between the second-order finite-difference discretization of the Lyapunov
Damping ODE with step `√s` (`0 < s`) and the explicit inertial gradient update. -/
theorem discreteLD_step_eq_zero_iff {f : H → ℝ} {s : ℝ} (hs : 0 < s)
    (xNext xCurr xPrev y : H) :
    (1 / s) • (xNext - (2 : ℝ) • xCurr + xPrev) +
        discreteLDDamping f s xCurr xPrev • ((1 / Real.sqrt s) • (xCurr - xPrev)) +
        gradient f y = 0 ↔
      xNext = xCurr +
        (1 - Real.sqrt s * discreteLDDamping f s xCurr xPrev) • (xCurr - xPrev) -
        s • gradient f y := by
  have hs_ne : s ≠ 0 := hs.ne'
  have hsqrt_ne : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  set γ := discreteLDDamping f s xCurr xPrev
  set lhs := (1 / s) • (xNext - (2 : ℝ) • xCurr + xPrev) +
      γ • ((1 / Real.sqrt s) • (xCurr - xPrev)) + gradient f y
  set rhs := xCurr + (1 - Real.sqrt s * γ) • (xCurr - xPrev) - s • gradient f y
  have hscale : lhs = 0 ↔ s • lhs = 0 :=
    ⟨fun h ↦ by simp [h], fun h ↦ by
      simpa [smul_smul, inv_mul_cancel₀ hs_ne] using congr_arg (s⁻¹ • ·) h⟩
  have hmul_sqrt : s * γ * (1 / Real.sqrt s) = Real.sqrt s * γ := by
    calc
      s * γ * (1 / Real.sqrt s)
          = (Real.sqrt s * Real.sqrt s) * γ * (Real.sqrt s)⁻¹ := by
            rw [Real.mul_self_sqrt hs.le, one_div]
      _ = Real.sqrt s * γ * (Real.sqrt s * (Real.sqrt s)⁻¹) := by ring
      _ = Real.sqrt s * γ := by rw [mul_inv_cancel₀ hsqrt_ne, mul_one]
  have hslhs : s • lhs = xNext - rhs := by
    dsimp only [lhs, rhs]
    rw [smul_add, smul_add, smul_smul, mul_one_div_cancel hs_ne, one_smul, smul_smul,
      smul_smul, hmul_sqrt]
    module
  rw [hscale, hslhs, sub_eq_zero]

end UnscaledDiscretization

/-! ### The LYDIA algorithm (`lydiaState`, `lydiaIter`, `lydiaEnergy`, `lydiaBeta`) -/

section LydiaAlgorithm

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Coupled state pair `(x_k, x_{k-1})` generated by the `LYDIA` algorithm with objective `f`,
step-size `s`, initial point `x₀`, and prior anchor `xPrev` (representing `x_{-1}`). -/
noncomputable def lydiaState (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) : ℕ → H × H
  | 0 => (x₀, xPrev)
  | k + 1 =>
    let p := lydiaState f s x₀ xPrev k
    let Ek := discreteLDEnergy f s p.1 p.2
    let E0 := discreteLDEnergy f s x₀ xPrev
    let yk := p.1 + (1 - Real.sqrt Ek / Real.sqrt E0) • (p.1 - p.2)
    (yk - s • gradient f yk, p.1)

@[simp, grind =] theorem lydiaState_zero (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) :
    lydiaState f s x₀ xPrev 0 = (x₀, xPrev) := rfl

/-- Defining one-step recurrence for `Papers.arxiv_2311_10053.lydiaState`. -/
theorem lydiaState_succ (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaState f s x₀ xPrev (k + 1) =
      let p := lydiaState f s x₀ xPrev k
      let Ek := discreteLDEnergy f s p.1 p.2
      let E0 := discreteLDEnergy f s x₀ xPrev
      let yk := p.1 + (1 - Real.sqrt Ek / Real.sqrt E0) • (p.1 - p.2)
      (yk - s • gradient f yk, p.1) := rfl

/-- Primary iterate sequence `x_k = (lydiaState f s x₀ xPrev k).1` of `LYDIA`. -/
noncomputable def lydiaIter (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) : H :=
  (lydiaState f s x₀ xPrev k).1

/-- Defining formula for `Papers.arxiv_2311_10053.lydiaIter`. -/
theorem lydiaIter_def (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaIter f s x₀ xPrev k = (lydiaState f s x₀ xPrev k).1 := rfl

@[simp, grind =] theorem lydiaIter_zero (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) :
    lydiaIter f s x₀ xPrev 0 = x₀ := rfl

/-- Lagged iterate sequence `x_{k-1} = (lydiaState f s x₀ xPrev k).2` of `LYDIA`. -/
noncomputable def lydiaPrev (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) : H :=
  (lydiaState f s x₀ xPrev k).2

/-- Defining formula for `Papers.arxiv_2311_10053.lydiaPrev`. -/
theorem lydiaPrev_def (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaPrev f s x₀ xPrev k = (lydiaState f s x₀ xPrev k).2 := rfl

@[simp, grind =] theorem lydiaPrev_zero (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) :
    lydiaPrev f s x₀ xPrev 0 = xPrev := rfl

@[simp, grind =] theorem lydiaPrev_succ (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaPrev f s x₀ xPrev (k + 1) = lydiaIter f s x₀ xPrev k := rfl

/-- Discrete Lyapunov energy sequence `E_k` along the `LYDIA` iterates `(x_k, x_{k-1})`. -/
noncomputable def lydiaEnergy (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) : ℝ :=
  discreteLDEnergy f s (lydiaIter f s x₀ xPrev k) (lydiaPrev f s x₀ xPrev k)

/-- Defining formula for `Papers.arxiv_2311_10053.lydiaEnergy`. -/
theorem lydiaEnergy_def (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaEnergy f s x₀ xPrev k =
      discreteLDEnergy f s (lydiaIter f s x₀ xPrev k) (lydiaPrev f s x₀ xPrev k) := rfl

@[simp, grind =] theorem lydiaEnergy_zero (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) :
    lydiaEnergy f s x₀ xPrev 0 = discreteLDEnergy f s x₀ xPrev := rfl

/-- At step `k + 1`, `lydiaEnergy` evaluates `discreteLDEnergy` at `(x_{k+1}, x_k)`. -/
theorem lydiaEnergy_succ (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaEnergy f s x₀ xPrev (k + 1) =
      discreteLDEnergy f s (lydiaIter f s x₀ xPrev (k + 1)) (lydiaIter f s x₀ xPrev k) := rfl

/-- Nonnegativity of `lydiaEnergy` at every step `k` when `f` is bounded from below. -/
theorem lydiaEnergy_nonneg {f : H → ℝ} {s : ℝ} (hbdd : BddBelow (Set.range f))
    (x₀ xPrev : H) (k : ℕ) : 0 ≤ lydiaEnergy f s x₀ xPrev k :=
  discreteLDEnergy_nonneg hbdd _ _

/-- Normalized damping ratio `β_k = √E_k / √E_0` along the `LYDIA` iterates. -/
noncomputable def lydiaBeta (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) : ℝ :=
  Real.sqrt (lydiaEnergy f s x₀ xPrev k) / Real.sqrt (lydiaEnergy f s x₀ xPrev 0)

/-- Defining formula for `Papers.arxiv_2311_10053.lydiaBeta`. -/
theorem lydiaBeta_def (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaBeta f s x₀ xPrev k =
      Real.sqrt (lydiaEnergy f s x₀ xPrev k) / Real.sqrt (lydiaEnergy f s x₀ xPrev 0) := rfl

/-- Nonnegativity of `lydiaBeta` for every iterate index `k`. -/
theorem lydiaBeta_nonneg (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    0 ≤ lydiaBeta f s x₀ xPrev k :=
  div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

/-- When `f` is bounded from below, `lydiaBeta` equals `√(E_k / E_0)`. -/
theorem lydiaBeta_eq_sqrt_div {f : H → ℝ} {s : ℝ} (hbdd : BddBelow (Set.range f))
    (x₀ xPrev : H) (k : ℕ) :
    lydiaBeta f s x₀ xPrev k =
      Real.sqrt (lydiaEnergy f s x₀ xPrev k / lydiaEnergy f s x₀ xPrev 0) :=
  (Real.sqrt_div (lydiaEnergy_nonneg hbdd x₀ xPrev k) _).symm

/-- Extrapolated evaluation point `y_k = x_k + (1 - β_k) • (x_k - x_{k-1})` of `LYDIA`. -/
noncomputable def lydiaExtrap (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) : H :=
  lydiaIter f s x₀ xPrev k +
    (1 - lydiaBeta f s x₀ xPrev k) • (lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k)

/-- Defining formula for `Papers.arxiv_2311_10053.lydiaExtrap`. -/
theorem lydiaExtrap_def (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaExtrap f s x₀ xPrev k =
      lydiaIter f s x₀ xPrev k +
        (1 - lydiaBeta f s x₀ xPrev k) • (lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k) :=
  rfl

/-- Unfolded square-root ratio expression for `lydiaExtrap`. -/
theorem lydiaExtrap_eq_sqrt_div (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaExtrap f s x₀ xPrev k =
      lydiaIter f s x₀ xPrev k +
        (1 - Real.sqrt (lydiaEnergy f s x₀ xPrev k) / Real.sqrt (lydiaEnergy f s x₀ xPrev 0)) •
          (lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k) := rfl

/-- Gradient-step update `x_{k+1} = y_k - s • gradient f y_k` of `LYDIA`. -/
@[simp, grind =] theorem lydiaIter_succ (f : H → ℝ) (s : ℝ) (x₀ xPrev : H) (k : ℕ) :
    lydiaIter f s x₀ xPrev (k + 1) =
      lydiaExtrap f s x₀ xPrev k - s • gradient f (lydiaExtrap f s x₀ xPrev k) := rfl

/-- At `k = 0`, when `0 < s` and `f` is bounded from below, the initial extrapolated point `y_0`
coincides with `x₀` (both when `E_0 > 0` via `β_0 = 1` and when `E_0 = 0` via `x₀ = xPrev`). -/
theorem lydiaExtrap_zero_of_pos {f : H → ℝ} {s : ℝ} (hs : 0 < s)
    (hbdd : BddBelow (Set.range f)) (x₀ xPrev : H) :
    lydiaExtrap f s x₀ xPrev 0 = x₀ := by
  rw [lydiaExtrap_def, lydiaIter_zero, lydiaPrev_zero, lydiaBeta_def, lydiaEnergy_zero]
  rcases eq_or_lt_of_le (discreteLDEnergy_nonneg (s := s) hbdd x₀ xPrev) with h0 | hpos
  · have hx : x₀ = xPrev := ((discreteLDEnergy_eq_zero_iff hs hbdd).mp h0.symm).2
    simp [hx]
  · have hne : Real.sqrt (discreteLDEnergy f s x₀ xPrev) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    rw [div_self hne, sub_self, zero_smul, add_zero]

/-- Zero-energy stationarity of `LYDIA`: if `f` is differentiable and bounded below, `0 < s`, and
`E_0 = 0`, then `x₀ = xPrev` minimizes `f` and all iterates, lagged iterates, and extrapolated
points remain fixed at `x₀` with zero discrete Lyapunov energy. -/
theorem lydia_eq_init_of_energy_zero {f : H → ℝ} {s : ℝ} {x₀ xPrev : H}
    (hdf : Differentiable ℝ f) (hbdd : BddBelow (Set.range f)) (hs : 0 < s)
    (hE0 : lydiaEnergy f s x₀ xPrev 0 = 0) (k : ℕ) :
    lydiaIter f s x₀ xPrev k = x₀ ∧
      lydiaPrev f s x₀ xPrev k = x₀ ∧
      lydiaExtrap f s x₀ xPrev k = x₀ ∧
      lydiaEnergy f s x₀ xPrev k = 0 := by
  rw [lydiaEnergy_zero] at hE0
  obtain ⟨hx₀_min, hx₀_prev⟩ := (discreteLDEnergy_eq_zero_iff hs hbdd).mp hE0
  have hg₀ : gradient f x₀ = 0 := gradient_eq_zero_of_mem_argminSet (hdf x₀) hx₀_min
  have hf₀ : f x₀ = fStar f := apply_eq_fStar_of_mem_argminSet hx₀_min
  have hpair : ∀ n : ℕ, lydiaIter f s x₀ xPrev n = x₀ ∧ lydiaPrev f s x₀ xPrev n = x₀ := by
    intro n
    induction n with
    | zero => exact ⟨rfl, hx₀_prev.symm⟩
    | succ n ih =>
      have hy : lydiaExtrap f s x₀ xPrev n = x₀ := by
        rw [lydiaExtrap_def, ih.1, ih.2, sub_self, smul_zero, add_zero]
      refine ⟨?_, ih.1⟩
      rw [lydiaIter_succ, hy, hg₀, smul_zero, sub_zero]
  obtain ⟨hxk, hxpk⟩ := hpair k
  have hyk : lydiaExtrap f s x₀ xPrev k = x₀ := by
    rw [lydiaExtrap_def, hxk, hxpk, sub_self, smul_zero, add_zero]
  have hEk : lydiaEnergy f s x₀ xPrev k = 0 := by
    rw [lydiaEnergy_def, hxk, hxpk, discreteLDEnergy_self, hf₀, sub_self]
  exact ⟨hxk, hxpk, hyk, hEk⟩

end LydiaAlgorithm

/-! ### Refined descent lemma, energy decrease, and telescoping dissipation -/

section DescentAndEnergyDecrease

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma hasLipschitzGrad_gradient {f : H → ℝ} (hc1 : ContDiff ℝ 1 f) {L : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzGrad L f (gradient f) :=
  ⟨hL, fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp
    (hc1.differentiable one_ne_zero z).hasGradientAt, hlip⟩

/-- **Refined Descent Lemma**: for a `C¹` convex objective `f : H → ℝ` with `L`-Lipschitz gradient
(`0 < L`) and step-size `0 < s ≤ 1 / L`, any points `x, y : H` satisfy
`f (y - s • gradient f y) ≤ f x + ⟪gradient f y, y - x⟫_ℝ - (s / 2) * ‖gradient f y‖ ^ 2 -
(s / 2) * ‖gradient f x - gradient f y‖ ^ 2`. -/
theorem refined_descent_le {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    {L s : ℝ} (hL : 0 < L) (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x y : H) :
    f (y - s • gradient f y) ≤
      f x + ⟪gradient f y, y - x⟫_ℝ - (s / 2) * ‖gradient f y‖ ^ 2 -
        (s / 2) * ‖gradient f x - gradient f y‖ ^ 2 := by
  have hsmooth := hasLipschitzGrad_gradient hc1 hL.le hlip
  have hLs : L * s ≤ 1 :=
    (mul_le_mul_of_nonneg_left hs_le hL.le).trans_eq (mul_one_div_cancel hL.ne')
  -- Step 1: L-smooth quadratic upper bound from y to y - s • gradient f y
  have hstep1 : f (y - s • gradient f y) ≤ f y - (s / 2) * ‖gradient f y‖ ^ 2 := by
    have hd := hsmooth.apply_le_add_inner_add_div_norm_sq y (y - s • gradient f y)
    have hdiff : y - s • gradient f y - y = -(s • gradient f y) := by abel
    rw [hdiff, inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
      norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow] at hd
    have hquad : 0 ≤ s * ((1 - L * s) / 2) * ‖gradient f y‖ ^ 2 := by
      have h1 : 0 ≤ (1 - L * s) / 2 := by linarith
      positivity
    linarith
  -- Step 2: Bregman co-coercivity bound on h(z) = f z - ⟪gradient f y, z - y⟫_ℝ
  let h : H → ℝ := fun z ↦ f z - ⟪gradient f y, z - y⟫_ℝ
  let gh : H → H := fun z ↦ gradient f z - gradient f y
  have hsmooth_h : TauCeti.HasLipschitzGrad L h gh := by
    refine ⟨hL.le, fun z ↦ ?_, fun u v ↦ ?_⟩
    · have hlin : HasFDerivAt (fun w : H ↦ ⟪gradient f y, w - y⟫_ℝ)
          (innerSL ℝ (gradient f y)) z := by
        have heq : (fun w : H ↦ ⟪gradient f y, w - y⟫_ℝ) =
            fun w : H ↦ (innerSL ℝ (gradient f y)) w - ⟪gradient f y, y⟫_ℝ := by
          ext w; simp [inner_sub_right]
        rw [heq]
        exact (innerSL ℝ (gradient f y)).hasFDerivAt.sub_const _
      have hsub := (hsmooth.hasFDerivAt z).sub hlin
      refine hsub.congr_fderiv ?_
      ext w; simp [gh]
    · simpa only [gh, sub_sub_sub_cancel_right] using hlip u v
  have hmin_y : IsMinOn h Set.univ y := fun z _ ↦ by
    have htan := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) z
    change f y - ⟪gradient f y, y - y⟫_ℝ ≤ f z - ⟪gradient f y, z - y⟫_ℝ
    rw [sub_self, inner_zero_right, sub_zero]
    linarith
  have hco := hsmooth_h.norm_grad_sq_le_two_mul_sub_of_isMin hmin_y x
  have hhy : h y = f y := by simp [h]
  have hhx : h x - h y = f x - f y + ⟪gradient f y, y - x⟫_ℝ := by
    rw [hhy]
    dsimp only [h]
    rw [show x - y = -(y - x) by abel, inner_neg_right]
    ring
  rw [hhx] at hco
  have hgap_nn : 0 ≤ f x - f y + ⟪gradient f y, y - x⟫_ℝ := by
    have htan := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt y) x
    rw [show x - y = -(y - x) by abel, inner_neg_right] at htan
    linarith
  have hmul := mul_le_mul_of_nonneg_left hco (by positivity : (0 : ℝ) ≤ s / 2)
  have hstep2 : (s / 2) * ‖gradient f x - gradient f y‖ ^ 2 ≤
      f x - f y + ⟪gradient f y, y - x⟫_ℝ := by
    calc
      (s / 2) * ‖gradient f x - gradient f y‖ ^ 2
          = (s / 2) * ‖gh x‖ ^ 2 := rfl
      _ ≤ (s / 2) * (2 * L * (f x - f y + ⟪gradient f y, y - x⟫_ℝ)) := hmul
      _ = (L * s) * (f x - f y + ⟪gradient f y, y - x⟫_ℝ) := by ring
      _ ≤ 1 * (f x - f y + ⟪gradient f y, y - x⟫_ℝ) :=
        mul_le_mul_of_nonneg_right hLs hgap_nn
      _ = f x - f y + ⟪gradient f y, y - x⟫_ℝ := one_mul _
  linarith

/-- **One-step discrete Lyapunov energy decrease** for `LYDIA` under `0 < s ≤ 1 / L`:
`E_{k+1} ≤ E_k - (1 / s) * β_k * (1 - β_k / 2) * ‖x_k - x_{k-1}‖ ^ 2 -
(s / 2) * ‖gradient f x_k - gradient f y_k‖ ^ 2`. -/
theorem lydiaEnergy_succ_le {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    {L s : ℝ} (hL : 0 < L) (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) (k : ℕ) :
    lydiaEnergy f s x₀ xPrev (k + 1) ≤
      lydiaEnergy f s x₀ xPrev k -
        (1 / s) * lydiaBeta f s x₀ xPrev k * (1 - lydiaBeta f s x₀ xPrev k / 2) *
          ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖ ^ 2 -
        (s / 2) *
          ‖gradient f (lydiaIter f s x₀ xPrev k) -
            gradient f (lydiaExtrap f s x₀ xPrev k)‖ ^ 2 := by
  set xk := lydiaIter f s x₀ xPrev k
  set xpk := lydiaPrev f s x₀ xPrev k
  set βk := lydiaBeta f s x₀ xPrev k
  set yk := lydiaExtrap f s x₀ xPrev k
  set xnext := lydiaIter f s x₀ xPrev (k + 1)
  have hdesc := refined_descent_le hconv hc1 hL hlip hs_pos hs_le xk yk
  have hxnext : xnext = yk - s • gradient f yk := rfl
  rw [← hxnext] at hdesc
  have hdiff_next : xnext - xk = (yk - xk) - s • gradient f yk := by
    rw [hxnext]; abel
  have hnorm_next : ‖xnext - xk‖ ^ 2 =
      ‖yk - xk‖ ^ 2 - 2 * s * ⟪gradient f yk, yk - xk⟫_ℝ + s ^ 2 * ‖gradient f yk‖ ^ 2 := by
    rw [hdiff_next, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (yk - xk),
      norm_smul, Real.norm_of_nonneg hs_pos.le, mul_pow]
    ring
  have hyk_diff : yk - xk = (1 - βk) • (xk - xpk) := by
    dsimp only [yk]
    rw [lydiaExtrap_def, add_sub_cancel_left]
  have hnorm_yk : ‖yk - xk‖ ^ 2 = (1 - βk) ^ 2 * ‖xk - xpk‖ ^ 2 := by
    rw [hyk_diff, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  have hkin_id : (1 / (2 * s)) * ‖xnext - xk‖ ^ 2 =
      (1 / (2 * s)) * ‖xk - xpk‖ ^ 2 -
        (1 / s) * βk * (1 - βk / 2) * ‖xk - xpk‖ ^ 2 -
        ⟪gradient f yk, yk - xk⟫_ℝ + (s / 2) * ‖gradient f yk‖ ^ 2 := by
    rw [hnorm_next, hnorm_yk]
    field_simp
    ring
  rw [lydiaEnergy_succ, discreteLDEnergy_eq_of_pos hs_pos,
    lydiaEnergy_def, discreteLDEnergy_eq_of_pos hs_pos]
  change f xnext - fStar f + (1 / (2 * s)) * ‖xnext - xk‖ ^ 2 ≤
    f xk - fStar f + (1 / (2 * s)) * ‖xk - xpk‖ ^ 2 -
      (1 / s) * βk * (1 - βk / 2) * ‖xk - xpk‖ ^ 2 -
      (s / 2) * ‖gradient f xk - gradient f yk‖ ^ 2
  linarith

/-- Under `0 < s ≤ 1 / L`, the discrete Lyapunov energy `(E_k)_{k ∈ ℕ}` of `LYDIA` is
non-increasing (`Antitone`). -/
theorem antitone_lydiaEnergy {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    {L s : ℝ} (hL : 0 < L) (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) :
    Antitone (lydiaEnergy f s x₀ xPrev) := by
  have hdec : ∀ m : ℕ, lydiaEnergy f s x₀ xPrev m ≤ lydiaEnergy f s x₀ xPrev 0 →
      lydiaEnergy f s x₀ xPrev (m + 1) ≤ lydiaEnergy f s x₀ xPrev m := fun m hm ↦ by
    have hβ_nn : 0 ≤ lydiaBeta f s x₀ xPrev m := lydiaBeta_nonneg f s x₀ xPrev m
    have hβ_le : lydiaBeta f s x₀ xPrev m ≤ 1 :=
      div_le_one_of_le₀ (Real.sqrt_le_sqrt hm) (Real.sqrt_nonneg _)
    have ht1 : 0 ≤ (1 / s) * lydiaBeta f s x₀ xPrev m * (1 - lydiaBeta f s x₀ xPrev m / 2) *
        ‖lydiaIter f s x₀ xPrev m - lydiaPrev f s x₀ xPrev m‖ ^ 2 := by
      have h1 : 0 ≤ 1 - lydiaBeta f s x₀ xPrev m / 2 := by linarith
      positivity
    have ht2 : 0 ≤ (s / 2) *
        ‖gradient f (lydiaIter f s x₀ xPrev m) - gradient f (lydiaExtrap f s x₀ xPrev m)‖ ^ 2 :=
      by positivity
    linarith [lydiaEnergy_succ_le hconv hc1 hL hlip hs_pos hs_le x₀ xPrev m]
  have hle0 : ∀ k : ℕ, lydiaEnergy f s x₀ xPrev k ≤ lydiaEnergy f s x₀ xPrev 0 := by
    intro k
    induction k with
    | zero => exact le_rfl
    | succ k ih => exact (hdec k ih).trans ih
  exact antitone_nat_of_succ_le fun k ↦ hdec k (hle0 k)

/-- Upper bound `E_k ≤ E_0` along the `LYDIA` trajectory under `0 < s ≤ 1 / L`. -/
theorem lydiaEnergy_le_init {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    {L s : ℝ} (hL : 0 < L) (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) (k : ℕ) :
    lydiaEnergy f s x₀ xPrev k ≤ lydiaEnergy f s x₀ xPrev 0 :=
  antitone_lydiaEnergy hconv hc1 hL hlip hs_pos hs_le x₀ xPrev (Nat.zero_le k)

/-- Under `0 < s ≤ 1 / L`, the normalized damping ratio satisfies `β_k ≤ 1` for all `k : ℕ`, so the
inertial weight `1 - β_k` in `LYDIA` remains nonnegative. -/
theorem lydiaBeta_le_one {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    {L s : ℝ} (hL : 0 < L) (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) (k : ℕ) :
    lydiaBeta f s x₀ xPrev k ≤ 1 :=
  div_le_one_of_le₀
    (Real.sqrt_le_sqrt (lydiaEnergy_le_init hconv hc1 hL hlip hs_pos hs_le x₀ xPrev k))
    (Real.sqrt_nonneg _)

/-- Telescoping dissipation bound summing one-step `LYDIA` energy decreases over `0 ≤ i < k`. -/
theorem sum_lydia_dissipation_le {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) (k : ℕ) :
    ∑ i ∈ Finset.range k,
        ((lydiaBeta f s x₀ xPrev i / s) * (1 - lydiaBeta f s x₀ xPrev i / 2) *
            ‖lydiaIter f s x₀ xPrev i - lydiaPrev f s x₀ xPrev i‖ ^ 2 +
          (s / 2) *
            ‖gradient f (lydiaIter f s x₀ xPrev i) -
              gradient f (lydiaExtrap f s x₀ xPrev i)‖ ^ 2) ≤
      lydiaEnergy f s x₀ xPrev 0 - lydiaEnergy f s x₀ xPrev k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hstep := lydiaEnergy_succ_le hconv hc1 hL hlip hs_pos hs_le x₀ xPrev k
    have hdiv : lydiaBeta f s x₀ xPrev k / s = (1 / s) * lydiaBeta f s x₀ xPrev k := by ring
    rw [hdiv]
    linarith

end DescentAndEnergyDecrease

/-! ### General Hilbert-space convergence of LYDIA -/

section HilbertConvergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- When `f` is convex, `C¹`, bounded below, and has `L`-Lipschitz gradient (`0 < L`) with
`0 < s ≤ 1 / L`, the discrete Lyapunov energy `(E_k)_{k ∈ ℕ}` converges to a nonnegative limit. -/
theorem exists_tendsto_lydiaEnergy {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) :
    ∃ eLim : ℝ, 0 ≤ eLim ∧ Tendsto (lydiaEnergy f s x₀ xPrev) atTop (𝓝 eLim) := by
  have hant := antitone_lydiaEnergy hconv hc1 hL hlip hs_pos hs_le x₀ xPrev
  have hbddE : BddBelow (Set.range (lydiaEnergy f s x₀ xPrev)) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact lydiaEnergy_nonneg hbdd x₀ xPrev k⟩
  exact ⟨⨅ k, lydiaEnergy f s x₀ xPrev k,
    le_ciInf fun k ↦ lydiaEnergy_nonneg hbdd x₀ xPrev k,
    tendsto_atTop_ciInf hant hbddE⟩

/-- Asymptotic vanishing of step norms `‖x_k - x_{k-1}‖ → 0` along `LYDIA` on any real Hilbert
space under `0 < s ≤ 1 / L`. -/
theorem tendsto_norm_lydiaIter_sub_lydiaPrev_zero {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) :
    Tendsto (fun k ↦ ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖) atTop (𝓝 0) := by
  set E := lydiaEnergy f s x₀ xPrev
  set d := fun k ↦ ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖
  have hant := antitone_lydiaEnergy hconv hc1 hL hlip hs_pos hs_le x₀ xPrev
  have hbddE : BddBelow (Set.range E) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact lydiaEnergy_nonneg hbdd x₀ xPrev k⟩
  set eLim := ⨅ k, E k
  have heLim_nn : 0 ≤ eLim := le_ciInf fun k ↦ lydiaEnergy_nonneg hbdd x₀ xPrev k
  have hE_lim : Tendsto E atTop (𝓝 eLim) := tendsto_atTop_ciInf hant hbddE
  have hsq_zero : Tendsto (fun k ↦ d k ^ 2) atTop (𝓝 0) := by
    rcases eq_or_lt_of_le heLim_nn with he0 | he_pos
    · have hE0 : Tendsto E atTop (𝓝 0) := he0 ▸ hE_lim
      have hub : Tendsto (fun k ↦ (2 * s) * E k) atTop (𝓝 0) := by
        simpa using hE0.const_mul (2 * s)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub
        (fun k ↦ sq_nonneg (d k)) (fun k ↦ ?_)
      have hkin := kinetic_le_discreteLDEnergy (xCurr := lydiaIter f s x₀ xPrev k)
        (xPrev := lydiaPrev f s x₀ xPrev k) hs_pos hbdd
      have hmul := mul_le_mul_of_nonneg_left hkin (by positivity : (0 : ℝ) ≤ 2 * s)
      have hs_ne : s ≠ 0 := hs_pos.ne'
      have hlhs : (2 * s) * ((1 / (2 * s)) * d k ^ 2) = d k ^ 2 := by
        field_simp
      rwa [hlhs] at hmul
    · have hE_ge : ∀ k : ℕ, eLim ≤ E k := ciInf_le hbddE
      have hE0_pos : 0 < E 0 := he_pos.trans_le (hE_ge 0)
      have hsqrtE0_pos : 0 < Real.sqrt (E 0) := Real.sqrt_pos.mpr hE0_pos
      let c : ℝ := Real.sqrt eLim / (2 * s * Real.sqrt (E 0))
      have hc_pos : 0 < c := by
        have hsqrt_pos : 0 < Real.sqrt eLim := Real.sqrt_pos.mpr he_pos
        positivity
      have hsum_le : ∀ k : ℕ, ∑ i ∈ Finset.range k, c * d i ^ 2 ≤ E 0 := by
        intro k
        have htel := sum_lydia_dissipation_le hconv hc1 hL hlip hs_pos hs_le x₀ xPrev k
        have hEk_nn : 0 ≤ E k := lydiaEnergy_nonneg hbdd x₀ xPrev k
        refine (Finset.sum_le_sum fun i _ ↦ ?_).trans (htel.trans (by linarith))
        have hβ_ge : Real.sqrt eLim / Real.sqrt (E 0) ≤ lydiaBeta f s x₀ xPrev i :=
          div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (hE_ge i)) hsqrtE0_pos.le
        have hβ_le : lydiaBeta f s x₀ xPrev i ≤ 1 :=
          lydiaBeta_le_one hconv hc1 hL hlip hs_pos hs_le x₀ xPrev i
        have hhalf : (1 / 2 : ℝ) ≤ 1 - lydiaBeta f s x₀ xPrev i / 2 := by linarith
        have hcoef_le : c ≤ (lydiaBeta f s x₀ xPrev i / s) *
            (1 - lydiaBeta f s x₀ xPrev i / 2) := by
          have h1 : (Real.sqrt eLim / Real.sqrt (E 0)) / s ≤ lydiaBeta f s x₀ xPrev i / s :=
            div_le_div_of_nonneg_right hβ_ge hs_pos.le
          have h2 : ((Real.sqrt eLim / Real.sqrt (E 0)) / s) * (1 / 2) ≤
              (lydiaBeta f s x₀ xPrev i / s) * (1 - lydiaBeta f s x₀ xPrev i / 2) :=
            mul_le_mul h1 hhalf (by positivity)
              (div_nonneg (lydiaBeta_nonneg f s x₀ xPrev i) hs_pos.le)
          have heq : c = ((Real.sqrt eLim / Real.sqrt (E 0)) / s) * (1 / 2) := by
            dsimp only [c]; ring
          rwa [← heq] at h2
        have hgrad_nn : 0 ≤ (s / 2) *
            ‖gradient f (lydiaIter f s x₀ xPrev i) -
              gradient f (lydiaExtrap f s x₀ xPrev i)‖ ^ 2 := by positivity
        exact (mul_le_mul_of_nonneg_right hcoef_le (sq_nonneg (d i))).trans
          (le_add_of_nonneg_right hgrad_nn)
      have hsumm : Summable (fun i ↦ c * d i ^ 2) :=
        summable_of_sum_range_le (fun i ↦ mul_nonneg hc_pos.le (sq_nonneg (d i))) hsum_le
      have ht := (hsumm.tendsto_atTop_zero.const_mul c⁻¹)
      simpa [inv_mul_cancel_left₀ hc_pos.ne'] using ht
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsq_zero
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

/-- Shifted step-norm convergence `‖x_{k+1} - x_k‖ → 0` along `LYDIA` under `0 < s ≤ 1 / L`. -/
theorem tendsto_norm_lydiaIter_succ_sub_zero {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) :
    Tendsto (fun k ↦ ‖lydiaIter f s x₀ xPrev (k + 1) - lydiaIter f s x₀ xPrev k‖) atTop (𝓝 0) := by
  have h := (tendsto_add_atTop_iff_nat 1).mpr
    (tendsto_norm_lydiaIter_sub_lydiaPrev_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev)
  simpa only [lydiaPrev_succ] using h

/-- Convergence of the objective value sequence `(f x_k)_{k ∈ ℕ}` along `LYDIA` on any real Hilbert
space under `0 < s ≤ 1 / L`. -/
theorem exists_tendsto_apply_lydiaIter {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) :
    ∃ fLim : ℝ, Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 fLim) := by
  obtain ⟨eLim, _, hE⟩ := exists_tendsto_lydiaEnergy hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev
  have hd := tendsto_norm_lydiaIter_sub_lydiaPrev_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev
  have hkin : Tendsto (fun k ↦ (1 / (2 * s)) *
      ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖ ^ 2) atTop (𝓝 0) := by
    simpa using (hd.pow 2).const_mul (1 / (2 * s))
  refine ⟨eLim - 0 + fStar f, ?_⟩
  have hcomb := (hE.sub hkin).add_const (fStar f)
  refine hcomb.congr fun k ↦ ?_
  rw [lydiaEnergy_def, discreteLDEnergy_eq_of_pos hs_pos]
  ring

/-- Asymptotic vanishing of gradient norms `‖gradient f x_k‖ → 0` along `LYDIA` on any real Hilbert
space under `0 < s ≤ 1 / L`. -/
theorem tendsto_norm_gradient_lydiaIter_zero {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) :
    Tendsto (fun k ↦ ‖gradient f (lydiaIter f s x₀ xPrev k)‖) atTop (𝓝 0) := by
  set d := fun k ↦ ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖
  set d1 := fun k ↦ ‖lydiaIter f s x₀ xPrev (k + 1) - lydiaIter f s x₀ xPrev k‖
  have hd := tendsto_norm_lydiaIter_sub_lydiaPrev_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev
  have hd1 := tendsto_norm_lydiaIter_succ_sub_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev
  have hub_lim : Tendsto (fun k ↦ (L + 1 / s) * d k + (1 / s) * d1 k) atTop (𝓝 0) := by
    have h0 : (0 : ℝ) = (L + 1 / s) * 0 + (1 / s) * 0 := by ring
    rw [h0]
    exact (hd.const_mul (L + 1 / s)).add (hd1.const_mul (1 / s))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hub_lim
    (fun k ↦ norm_nonneg _) (fun k ↦ ?_)
  set xk := lydiaIter f s x₀ xPrev k
  set xpk := lydiaPrev f s x₀ xPrev k
  set βk := lydiaBeta f s x₀ xPrev k
  set yk := lydiaExtrap f s x₀ xPrev k
  set xnext := lydiaIter f s x₀ xPrev (k + 1)
  have hβ_nn : 0 ≤ βk := lydiaBeta_nonneg f s x₀ xPrev k
  have hβ_le : βk ≤ 1 := lydiaBeta_le_one hconv hc1 hL hlip hs_pos hs_le x₀ xPrev k
  have habs_le : |1 - βk| ≤ 1 := by
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hxy_norm : ‖xk - yk‖ ≤ d k := by
    have hxy : xk - yk = -((1 - βk) • (xk - xpk)) := by
      dsimp only [yk]
      rw [lydiaExtrap_def]
      abel
    rw [hxy, norm_neg, norm_smul, Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right habs_le (norm_nonneg _)).trans_eq (one_mul _)
  have hgrad_diff : ‖gradient f xk - gradient f yk‖ ≤ L * d k :=
    (hlip xk yk).trans (mul_le_mul_of_nonneg_left hxy_norm hL.le)
  have hsgy : s • gradient f yk = (1 - βk) • (xk - xpk) - (xnext - xk) := by
    have hstep : xnext = yk - s • gradient f yk := rfl
    have hyk_eq : yk = xk + (1 - βk) • (xk - xpk) := rfl
    rw [hstep, hyk_eq]
    abel
  have hsgy_norm : s * ‖gradient f yk‖ ≤ d k + d1 k := by
    calc
      s * ‖gradient f yk‖ = ‖s • gradient f yk‖ := by
        rw [norm_smul, Real.norm_of_nonneg hs_pos.le]
      _ = ‖(1 - βk) • (xk - xpk) - (xnext - xk)‖ := by rw [hsgy]
      _ ≤ ‖(1 - βk) • (xk - xpk)‖ + ‖xnext - xk‖ := norm_sub_le _ _
      _ = |1 - βk| * d k + d1 k := by rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * d k + d1 k := by gcongr
      _ = d k + d1 k := by rw [one_mul]
  have hgy_norm : ‖gradient f yk‖ ≤ (1 / s) * d k + (1 / s) * d1 k := by
    have hmul := mul_le_mul_of_nonneg_left hsgy_norm (by positivity : (0 : ℝ) ≤ 1 / s)
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hlhs : (1 / s) * (s * ‖gradient f yk‖) = ‖gradient f yk‖ := by field_simp
    rwa [hlhs, mul_add] at hmul
  have htri : ‖gradient f xk‖ ≤ ‖gradient f xk - gradient f yk‖ + ‖gradient f yk‖ := by
    simpa only [sub_add_cancel] using norm_add_le (gradient f xk - gradient f yk) (gradient f yk)
  linarith

/-- **Convergence of `LYDIA` on a real Hilbert space**: for a `C¹` convex lower-bounded objective
`f : H → ℝ` with `L`-Lipschitz gradient (`0 < L`) and step-size `0 < s ≤ 1 / L`, the discrete
Lyapunov energy `(E_k)_{k ∈ ℕ}` is non-increasing, `(f x_k)_{k ∈ ℕ}` converges, `‖x_k - x_{k-1}‖`
tends to `0`, and `‖gradient f x_k‖` tends to `0`. -/
theorem lydia_convergence {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f)
    (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) (x₀ xPrev : H) :
    Antitone (lydiaEnergy f s x₀ xPrev) ∧
      ((∃ fLim : ℝ, Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 fLim)) ∧
        Tendsto (fun k ↦ ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ ‖gradient f (lydiaIter f s x₀ xPrev k)‖) atTop (𝓝 0) :=
  ⟨antitone_lydiaEnergy hconv hc1 hL hlip hs_pos hs_le x₀ xPrev,
    ⟨exists_tendsto_apply_lydiaIter hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev,
      tendsto_norm_lydiaIter_sub_lydiaPrev_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev⟩,
    tendsto_norm_gradient_lydiaIter_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev⟩

/-- `LipschitzWith` formulation of `Papers.arxiv_2311_10053.lydia_convergence` for `L : ℝ≥0` with
`0 < L`. -/
theorem lydia_convergence_of_lipschitzWith {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L : ℝ≥0} (hL : 0 < L)
    (hlip : LipschitzWith L (gradient f)) {s : ℝ} (hs_pos : 0 < s) (hs_le : s ≤ 1 / (L : ℝ))
    (x₀ xPrev : H) :
    Antitone (lydiaEnergy f s x₀ xPrev) ∧
      ((∃ fLim : ℝ, Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 fLim)) ∧
        Tendsto (fun k ↦ ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖) atTop (𝓝 0)) ∧
      Tendsto (fun k ↦ ‖gradient f (lydiaIter f s x₀ xPrev k)‖) atTop (𝓝 0) :=
  lydia_convergence hconv hc1 hbdd (NNReal.coe_pos.mpr hL)
    (fun x y ↦ by simpa [dist_eq_norm] using hlip.dist_le_mul x y) hs_pos hs_le x₀ xPrev

end HilbertConvergence

/-! ### Finite-dimensional optimality under a bounded subsequence -/

section FiniteDimensionalOptimality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Optimality of `LYDIA` in finite dimension**: if `H` is finite-dimensional, `f : H → ℝ` is
convex, `C¹`, bounded below, and has `L`-Lipschitz gradient (`0 < L`), `0 < s ≤ 1 / L`, and the
iterate sequence `(x_k)_{k ∈ ℕ}` admits a bounded subsequence, then `f x_k → fStar f` and
`E_k → 0` as `k → +∞`. -/
theorem lydia_tendsto_fStar_and_energy_zero {f : H → ℝ} (hconv : ConvexOn ℝ Set.univ f)
    (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f)) {L s : ℝ} (hL : 0 < L)
    (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) {x₀ xPrev : H}
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Bornology.IsBounded (Set.range fun n ↦ lydiaIter f s x₀ xPrev (φ n))) :
    Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 (fStar f)) ∧
      Tendsto (lydiaEnergy f s x₀ xPrev) atTop (𝓝 0) := by
  obtain ⟨φ, hφ_mono, hφ_bdd⟩ := hsub
  obtain ⟨R, hR⟩ := hφ_bdd.subset_closedBall (0 : H)
  obtain ⟨xBar, _, ψ, hψ_mono, hxBar_lim⟩ :=
    (isCompact_closedBall (0 : H) R).tendsto_subseq fun n ↦ hR (Set.mem_range_self n)
  have hsub_atTop : Tendsto (φ ∘ ψ) atTop atTop := (hφ_mono.comp hψ_mono).tendsto_atTop
  have hgrad_cont : Continuous (gradient f) :=
    (hasLipschitzGrad_gradient hc1 hL.le hlip).continuous_grad
  have hgrad_lim1 : Tendsto (fun m ↦ ‖gradient f (lydiaIter f s x₀ xPrev (φ (ψ m)))‖)
      atTop (𝓝 ‖gradient f xBar‖) :=
    (continuous_norm.comp hgrad_cont).tendsto xBar |>.comp hxBar_lim
  have hgrad_lim2 : Tendsto (fun m ↦ ‖gradient f (lydiaIter f s x₀ xPrev (φ (ψ m)))‖)
      atTop (𝓝 0) :=
    (tendsto_norm_gradient_lydiaIter_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev).comp
      hsub_atTop
  have hxBar_grad : gradient f xBar = 0 :=
    norm_eq_zero.mp (tendsto_nhds_unique hgrad_lim1 hgrad_lim2)
  have hxBar_min : xBar ∈ argminSet f :=
    (mem_argminSet_iff_gradient_eq_zero hconv (hc1.differentiable one_ne_zero)).mpr hxBar_grad
  have hfxBar : f xBar = fStar f := apply_eq_fStar_of_mem_argminSet hxBar_min
  obtain ⟨fLim, hf_lim⟩ :=
    exists_tendsto_apply_lydiaIter hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev
  have hf_sub1 : Tendsto (fun m ↦ f (lydiaIter f s x₀ xPrev (φ (ψ m)))) atTop (𝓝 fLim) :=
    hf_lim.comp hsub_atTop
  have hf_sub2 : Tendsto (fun m ↦ f (lydiaIter f s x₀ xPrev (φ (ψ m)))) atTop (𝓝 (f xBar)) :=
    (hc1.continuous.tendsto xBar).comp hxBar_lim
  have hfLim_eq : fLim = fStar f := (tendsto_nhds_unique hf_sub1 hf_sub2).trans hfxBar
  have hf_fStar : Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 (fStar f)) :=
    hfLim_eq ▸ hf_lim
  have hd := tendsto_norm_lydiaIter_sub_lydiaPrev_zero hconv hc1 hbdd hL hlip hs_pos hs_le x₀ xPrev
  have hE_zero : Tendsto (lydiaEnergy f s x₀ xPrev) atTop (𝓝 0) := by
    have hgap0 : Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k) - fStar f) atTop (𝓝 0) := by
      simpa using hf_fStar.sub_const (fStar f)
    have hkin0 : Tendsto (fun k ↦ (1 / (2 * s)) *
        ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hd.pow 2).const_mul (1 / (2 * s))
    have hsum0 : Tendsto (fun k ↦ (f (lydiaIter f s x₀ xPrev k) - fStar f) +
        (1 / (2 * s)) * ‖lydiaIter f s x₀ xPrev k - lydiaPrev f s x₀ xPrev k‖ ^ 2)
        atTop (𝓝 0) := by
      simpa using hgap0.add hkin0
    refine hsum0.congr fun k ↦ ?_
    rw [lydiaEnergy_def, discreteLDEnergy_eq_of_pos hs_pos]
  exact ⟨hf_fStar, hE_zero⟩

/-- `LipschitzWith` formulation of `Papers.arxiv_2311_10053.lydia_tendsto_fStar_and_energy_zero`
for `L : ℝ≥0`
with `0 < L`. -/
theorem lydia_tendsto_fStar_and_energy_zero_of_lipschitzWith {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    {L : ℝ≥0} (hL : 0 < L) (hlip : LipschitzWith L (gradient f)) {s : ℝ} (hs_pos : 0 < s)
    (hs_le : s ≤ 1 / (L : ℝ)) {x₀ xPrev : H}
    (hsub : ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Bornology.IsBounded (Set.range fun n ↦ lydiaIter f s x₀ xPrev (φ n))) :
    Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 (fStar f)) ∧
      Tendsto (lydiaEnergy f s x₀ xPrev) atTop (𝓝 0) :=
  lydia_tendsto_fStar_and_energy_zero hconv hc1 hbdd (NNReal.coe_pos.mpr hL)
    (fun x y ↦ by simpa [dist_eq_norm] using hlip.dist_le_mul x y) hs_pos hs_le hsub

/-- When the full `LYDIA` iterate sequence `(x_k)_{k ∈ ℕ}` is bounded in finite dimension,
`f x_k → fStar f` and `E_k → 0`. -/
theorem lydia_tendsto_fStar_and_energy_zero_of_isBounded {f : H → ℝ}
    (hconv : ConvexOn ℝ Set.univ f) (hc1 : ContDiff ℝ 1 f) (hbdd : BddBelow (Set.range f))
    {L s : ℝ} (hL : 0 < L) (hlip : ∀ x y : H, ‖gradient f x - gradient f y‖ ≤ L * ‖x - y‖)
    (hs_pos : 0 < s) (hs_le : s ≤ 1 / L) {x₀ xPrev : H}
    (hbdd_iter : Bornology.IsBounded (Set.range (lydiaIter f s x₀ xPrev))) :
    Tendsto (fun k ↦ f (lydiaIter f s x₀ xPrev k)) atTop (𝓝 (fStar f)) ∧
      Tendsto (lydiaEnergy f s x₀ xPrev) atTop (𝓝 0) :=
  lydia_tendsto_fStar_and_energy_zero hconv hc1 hbdd hL hlip hs_pos hs_le ⟨id, strictMono_id,
    hbdd_iter⟩

end FiniteDimensionalOptimality

end Papers.arxiv_2311_10053
