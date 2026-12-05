module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xianyi Zeng, "An Explicit Fourth-Order
   Hybrid-Variable Method for Euler Equations with A Residual-Consistent Viscosity",
   arXiv:2308.10357, https://arxiv.org/abs/2308.10357v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10357.SimpleWave
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Calculus.PeriodicDeriv
import TauCeti.Analysis.Fourier.Decay
import TauCeti.Analysis.Fourier.FourierCoeffOn

/-!
# Superconvergence, Essential Fourth-Order Accuracy, and Convergence (`arXiv:2308.10357v1`, §3)

Formalization of the linear advection Cauchy problem, exact traveling-wave solution, simple-wave
fourth-order superconvergence (Theorem 3.1, `thm:anal_sc_sw`), Fourier-series extension and
essential fourth-order accuracy for periodic `C^p` initial data with `p ≥ 3` (Theorem 3.4,
`thm:anal_esc`), uniform convergence as `N → ∞` (Theorem 3.5, `thm:anal_conv`), and universal
arbitrary-ODE-solution formulations via `eq_of_isSemiDiscreteAdvectionSol_periodic` from Section 3
of Xianyi Zeng, *An Explicit Fourth-Order Hybrid-Variable Method for Euler Equations with A
Residual-Consistent Viscosity* (`arXiv:2308.10357v1`), proved under standard Lean axioms.

## Main declarations

* `advectionExactSol`, `advectionExactSol_periodic`, `hasDerivAt_advectionExactSol_t`,
  `hasDerivAt_advectionExactSol_x`, `advectionExactSol_pde`: exact traveling-wave solution
  `w⋆(x, t) = w₀(x - λ t)` solving `w_t + λ w_x = 0` (`eq:anal_adv`) on periodic `C^1` data.
* `IsPeriodicSemiDiscreteAdvectionSolOn`, `isPeriodicSemiDiscreteAdvectionSolOn_iff`: predicate
  characterizing `N`-periodic, `[0, T]`-continuous solutions on `(0, T)` to the semi-discrete HV
  ODE (`eq:anal_adv_ode`) with exact initial data (`eq:anal_adv_ode_ic`).
* `simple_wave_superconvergence`, `simple_wave_superconvergence_forall`: Theorem 3.1
  (`thm:anal_sc_sw`), proving fourth-order `O(h⁴)` nodal and cell-average superconvergence on
  simple-wave data `w₀(x) = e^{i κ x}` (`κ = 2 m π / L`), both for the explicit modal solution
  and universally for every `N`-periodic `[0, T]`-continuous semi-discrete HV ODE solution.
* `hvFourierCoeff`, `hvAdvectionExactSol`, `hvAdvectionNodeSol`, `hvAdvectionCellSol`,
  `hvAdvectionNodeSol_periodic`, `hvAdvectionCellSol_periodic`, `continuousOn_hvAdvection`,
  `isSemiDiscreteAdvectionSol_hvAdvection`: Fourier-series exact and semi-discrete HV solutions
  for arbitrary `L`-periodic `C^p` initial data (`p ≥ 3`), proved to satisfy `N`-periodicity,
  continuity on `[0, ∞)`, exact initial data, the transport PDE, and the semi-discrete HV ODE
  system (`eq:anal_adv`, `eq:anal_adv_ode`, `eq:anal_adv_ode_ic`).
* `essential_fourth_order_accuracy`, `essential_fourth_order_accuracy_forall`: Theorem 3.4
  (`thm:anal_esc`), proving for any `ε > 0` the existence of `C > 0` depending only on
  `L, T, λ, w₀, ε` such that both nodal and cell-average errors are bounded by `C h⁴ + ε`
  uniformly in `j : ℤ` for all `0 < h ≤ L` and universally over all `N`-periodic semi-discrete
  HV ODE solutions with exact initial data.
* `hv_advection_uniform_convergence`, `hv_advection_uniform_convergence_forall`: Theorem 3.5
  (`thm:anal_conv`), proving for any `ε₀ > 0` the existence of `N₀ > 0` such that for all `N > N₀`
  and `h = L / N`, both nodal and cell-average errors are bounded by `ε₀` uniformly in `j : ℤ`
  for every `N`-periodic semi-discrete HV ODE solution with exact initial data.
* `nonvacuity_cos_advection_hypotheses`: non-vacuity witness showing `w₀(x) = cos x` on `[0, 2π]`
  and `hvAdvectionNodeSol` / `hvAdvectionCellSol` inhabit all hypotheses of the universal
  accuracy and convergence theorems for every `N ≥ 1`.

## Source correspondence

* `section_anal.tex`:
  - `eq:anal_adv`–`eq:anal_adv_ode` (L3–16): `advectionExactSol`, `advectionExactSol_pde`,
    `eq_of_isSemiDiscreteAdvectionSol_periodic` (imported from `SimpleWave`).
  - `thm:anal_sc_sw`, `eq:anal_adv_sw_ic`–`eq:anal_adv_est` (L18–141):
    `simple_wave_superconvergence`, `simple_wave_superconvergence_forall`.
  - `thm:anal_esc`, `eq:anal_esc_est` (L178–251): `hvFourierCoeff`, `hvAdvectionExactSol`,
    `hvAdvectionNodeSol`, `hvAdvectionCellSol`, `hvAdvectionNodeSol_periodic`,
    `hvAdvectionCellSol_periodic`, `continuousOn_hvAdvection`,
    `isSemiDiscreteAdvectionSol_hvAdvection`, `essential_fourth_order_accuracy`,
    `essential_fourth_order_accuracy_forall`.
  - `thm:anal_conv`, `eq:anal_conv_est` (L254–266): `hv_advection_uniform_convergence`,
    `hv_advection_uniform_convergence_forall`, `nonvacuity_cos_advection_hypotheses`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_10357

open Complex
open scoped Real

private lemma norm_cexp_I_mul_real (a b : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ) * (b : ℂ))‖ = 1 := by
  rw [show Complex.I * (a : ℂ) * (b : ℂ) = ((a * b : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

private lemma norm_cexp_neg_I_mul_real (a b c : ℝ) :
    ‖Complex.exp (-Complex.I * (a : ℂ) * (b : ℂ) * (c : ℂ))‖ = 1 := by
  rw [show -Complex.I * (a : ℂ) * (b : ℂ) * (c : ℂ) =
      ((-(a * b * c) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-! ### Exact Traveling-Wave Advection Solution (`eq:anal_adv`) -/

section ExactAdvection

/-- Exact traveling-wave solution `w⋆(x, t) = w₀(x - λ t)` to the 1D constant-coefficient
advection Cauchy problem `w_t + λ w_x = 0` (`eq:anal_adv`). -/
def advectionExactSol (lam : ℝ) (w₀ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  w₀ (x - lam * t)

theorem advectionExactSol_def (lam : ℝ) (w₀ : ℝ → ℂ) (x t : ℝ) :
    advectionExactSol lam w₀ x t = w₀ (x - lam * t) := by rfl

@[simp]
theorem advectionExactSol_apply (lam : ℝ) (w₀ : ℝ → ℂ) (x t : ℝ) :
    advectionExactSol lam w₀ x t = w₀ (x - lam * t) := by rfl

theorem advectionExactSol_zero (lam : ℝ) (w₀ : ℝ → ℂ) (x : ℝ) :
    advectionExactSol lam w₀ x 0 = w₀ x := by
  simp

/-- If `w₀` is `L`-periodic, then `x ↦ advectionExactSol lam w₀ x t` is `L`-periodic for all `t`,
hence `w⋆(0, t) = w⋆(L, t)`. -/
theorem advectionExactSol_periodic {L lam : ℝ} {w₀ : ℝ → ℂ} (hper : Function.Periodic w₀ L)
    (t : ℝ) : Function.Periodic (fun x ↦ advectionExactSol lam w₀ x t) L := by
  intro x
  simp only [advectionExactSol_apply]
  have heq : x + L - lam * t = (x - lam * t) + L := by ring
  rw [heq, hper (x - lam * t)]

theorem advectionExactSol_boundary_eq {L lam : ℝ} {w₀ : ℝ → ℂ} (hper : Function.Periodic w₀ L)
    (t : ℝ) : advectionExactSol lam w₀ 0 t = advectionExactSol lam w₀ L t := by
  simpa using (advectionExactSol_periodic hper t 0).symm

/-- Spatial derivative `∂_x w⋆(x, t) = w₀'(x - λ t)` when `w₀` is differentiable. -/
theorem hasDerivAt_advectionExactSol_x {lam : ℝ} {w₀ : ℝ → ℂ} {x t : ℝ} {d : ℂ}
    (hd : HasDerivAt w₀ d (x - lam * t)) :
    HasDerivAt (fun y ↦ advectionExactSol lam w₀ y t) d x := by
  have hsub : HasDerivAt (fun y : ℝ ↦ y - lam * t) 1 x := (hasDerivAt_id x).sub_const (lam * t)
  have heq : (fun y ↦ advectionExactSol lam w₀ y t) = w₀ ∘ (fun y ↦ y - lam * t) := by
    ext y; rw [advectionExactSol_apply]; rfl
  rw [heq]
  simpa using hd.scomp_of_eq x hsub rfl

/-- Temporal derivative `∂_t w⋆(x, t) = -λ w₀'(x - λ t)` when `w₀` is differentiable. -/
theorem hasDerivAt_advectionExactSol_t {lam : ℝ} {w₀ : ℝ → ℂ} {x t : ℝ} {d : ℂ}
    (hd : HasDerivAt w₀ d (x - lam * t)) :
    HasDerivAt (advectionExactSol lam w₀ x) (-(lam : ℂ) * d) t := by
  have hsub : HasDerivAt (fun s : ℝ ↦ x - lam * s) (-lam) t := by
    simpa using ((hasDerivAt_id t).const_mul lam).const_sub x
  have heq : advectionExactSol lam w₀ x = w₀ ∘ (fun s ↦ x - lam * s) := by
    ext s; rw [advectionExactSol_apply]; rfl
  rw [heq]
  convert hd.scomp_of_eq t hsub rfl using 1
  rw [Complex.real_smul]
  push_cast
  ring

/-- The exact traveling-wave solution `w⋆(x, t) = w₀(x - λ t)` satisfies `w_t + λ w_x = 0`
(`eq:anal_adv`) whenever `w₀` is differentiable. -/
theorem advectionExactSol_pde (lam : ℝ) {w₀ : ℝ → ℂ} (hw₀ : Differentiable ℝ w₀) (x t : ℝ) :
    deriv (advectionExactSol lam w₀ x) t +
      (lam : ℂ) * deriv (fun y ↦ advectionExactSol lam w₀ y t) x = 0 := by
  have hx := (hasDerivAt_advectionExactSol_x (lam := lam) (hw₀ (x - lam * t)).hasDerivAt).deriv
  have ht := (hasDerivAt_advectionExactSol_t (lam := lam) (hw₀ (x - lam * t)).hasDerivAt).deriv
  rw [hx, ht]
  ring

/-- Predicate asserting that `(wNode, wCell)` is an `N`-periodic, `[0, T]`-continuous solution
on `(0, T)` to the semi-discrete 1D linear advection HV ODE (`eq:anal_adv_ode`) with mesh size
`h` and exact initial data from `wExact` (`eq:anal_adv_ode_ic`). -/
def IsPeriodicSemiDiscreteAdvectionSolOn (lam h T : ℝ) (N : ℕ) (wExact : ℝ → ℝ → ℂ)
    (wNode wCell : ℤ → ℝ → ℂ) : Prop :=
  (∀ t ∈ Set.Icc 0 T,
    Function.Periodic (fun j ↦ wNode j t) (N : ℤ) ∧
      Function.Periodic (fun j ↦ wCell j t) (N : ℤ)) ∧
  (∀ j : ℤ, ContinuousOn (wNode j) (Set.Icc 0 T) ∧ ContinuousOn (wCell j) (Set.Icc 0 T)) ∧
  (∀ j : ℤ, ∀ t ∈ Set.Ioo 0 T,
    HasDerivAt (wCell j) (-(lam / h) * (wNode (j + 1) t - wNode j t)) t ∧
      HasDerivAt (wNode j)
        (-lam * ddoLeftComplex h (fun k ↦ wNode k t) (fun k ↦ wCell k t) j) t) ∧
  (∀ j : ℤ, wNode j 0 = wExact (gridNode h j) 0 ∧
    wCell j 0 = exactCellAverage h (fun x ↦ wExact x 0) j)

@[simp]
theorem isPeriodicSemiDiscreteAdvectionSolOn_iff (lam h T : ℝ) (N : ℕ) (wExact : ℝ → ℝ → ℂ)
    (wNode wCell : ℤ → ℝ → ℂ) :
    IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact wNode wCell ↔
      (∀ t ∈ Set.Icc 0 T,
        Function.Periodic (fun j ↦ wNode j t) (N : ℤ) ∧
          Function.Periodic (fun j ↦ wCell j t) (N : ℤ)) ∧
      (∀ j : ℤ, ContinuousOn (wNode j) (Set.Icc 0 T) ∧ ContinuousOn (wCell j) (Set.Icc 0 T)) ∧
      (∀ j : ℤ, ∀ t ∈ Set.Ioo 0 T,
        HasDerivAt (wCell j) (-(lam / h) * (wNode (j + 1) t - wNode j t)) t ∧
          HasDerivAt (wNode j)
            (-lam * ddoLeftComplex h (fun k ↦ wNode k t) (fun k ↦ wCell k t) j) t) ∧
      (∀ j : ℤ, wNode j 0 = wExact (gridNode h j) 0 ∧
        wCell j 0 = exactCellAverage h (fun x ↦ wExact x 0) j) := by rfl

private lemma eq_of_isPeriodicSemiDiscreteAdvectionSolOn {lam h T : ℝ} {N : ℕ} (hN : 0 < N)
    {wExact : ℝ → ℝ → ℂ} {wNode₁ wCell₁ wNode₂ wCell₂ : ℤ → ℝ → ℂ}
    (h1 : IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact wNode₁ wCell₁)
    (h2 : IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact wNode₂ wCell₂) :
    ∀ t ∈ Set.Icc 0 T, ∀ j : ℤ, wNode₁ j t = wNode₂ j t ∧ wCell₁ j t = wCell₂ j t := by
  rw [isPeriodicSemiDiscreteAdvectionSolOn_iff] at h1 h2
  exact eq_of_isSemiDiscreteAdvectionSol_periodic hN h1.1 h2.1 h1.2.1 h2.2.1 h1.2.2.1 h2.2.2.1
    fun j ↦ ⟨(h1.2.2.2 j).1.trans (h2.2.2.2 j).1.symm,
      (h1.2.2.2 j).2.trans (h2.2.2.2 j).2.symm⟩

end ExactAdvection

/-! ### Theorem 3.1: Simple-Wave Superconvergence (`thm:anal_sc_sw`) -/

section SimpleWaveSuperconvergence

private lemma simpleWave_w0_periodic {L : ℝ} (hL : L ≠ 0) (m : ℤ) :
    Function.Periodic
      (fun x : ℝ ↦ Complex.exp (Complex.I * (2 * (m : ℝ) * Real.pi / L) * x)) L := by
  intro x
  have harg :
      Complex.I * (2 * (m : ℂ) * (Real.pi : ℂ) / (L : ℂ)) * ((x : ℂ) + (L : ℂ)) =
        Complex.I * (2 * (m : ℂ) * (Real.pi : ℂ) / (L : ℂ)) * (x : ℂ) +
          (m : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    field_simp [hLc]
  dsimp only
  push_cast
  rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma simpleWave_exact_eq (lam κ x t : ℝ) :
    advectionExactSol lam (fun y ↦ Complex.exp (Complex.I * κ * y)) x t =
      Complex.exp (-Complex.I * lam * κ * t) * Complex.exp (Complex.I * κ * x) := by
  rw [advectionExactSol_apply, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private lemma simpleWave_exactCellAverage_eq (lam h κ : ℝ) (j : ℤ) (t : ℝ) :
    exactCellAverage h
        (fun x ↦ advectionExactSol lam (fun y ↦ Complex.exp (Complex.I * κ * y)) x t) j =
      Complex.exp (-Complex.I * lam * κ * t) *
        exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j := by
  rw [exactCellAverage_apply, exactCellAverage_apply]
  have hfun :
      (fun x : ℝ ↦ advectionExactSol lam (fun y ↦ Complex.exp (Complex.I * κ * y)) x t) =
        fun x : ℝ ↦ Complex.exp (-Complex.I * lam * κ * t) * Complex.exp (Complex.I * κ * x) := by
    ext x
    exact simpleWave_exact_eq lam κ x t
  rw [hfun, intervalIntegral.integral_const_mul, Complex.real_smul, Complex.real_smul]
  ring

/-- **Theorem 3.1 (`thm:anal_sc_sw`)**: Simple-wave fourth-order superconvergence of the
semi-discrete 1D HV scheme for the linear advection problem `w_t + λ w_x = 0` (`eq:anal_adv`)
with `L`-periodic simple-wave initial datum `w₀(x) = e^{i κ x}` (`κ = 2 m π / L`), for uniform
cell size `h ∈ (0, L]`. Both the nodal error `‖w_j(T) - w⋆(x_j, T)‖` and the cell-average error
`‖w̄_{j+1/2}(T) - (1/h) ∫_{x_j}^{x_{j+1}} w⋆(x, T) dx‖` are bounded by `C h⁴` uniformly in
`j : ℤ`, where `C > 0` depends only on `L, T, λ, κ`. -/
theorem simple_wave_superconvergence {L lam T : ℝ} (hL : 0 < L) (hlam : 0 < lam) (hT : 0 ≤ T)
    (m : ℤ) :
    let κ : ℝ := 2 * (m : ℝ) * Real.pi / L
    let w₀ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * κ * x)
    let wExact : ℝ → ℝ → ℂ := advectionExactSol lam w₀
    Function.Periodic w₀ L ∧
      (∀ x t : ℝ, deriv (wExact x) t + (lam : ℂ) * deriv (fun y ↦ wExact y t) x = 0) ∧
      ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ L →
        IsSemiDiscreteAdvectionSol lam h (simpleWaveNodeSol lam h κ) (simpleWaveCellSol lam h κ) ∧
        (∀ j : ℤ, simpleWaveNodeSol lam h κ j 0 = wExact (gridNode h j) 0 ∧
          simpleWaveCellSol lam h κ j 0 = exactCellAverage h (fun x ↦ wExact x 0) j) ∧
        (∀ j : ℤ,
          ‖simpleWaveNodeSol lam h κ j T - wExact (gridNode h j) T‖ ≤ C * h ^ 4 ∧
          ‖simpleWaveCellSol lam h κ j T -
            exactCellAverage h (fun x ↦ wExact x T) j‖ ≤ C * h ^ 4) := by
  intro κ w₀ wExact
  have hper : Function.Periodic w₀ L := by
    simpa [w₀, κ] using simpleWave_w0_periodic hL.ne' m
  have hw₀_diff : Differentiable ℝ w₀ := by
    intro x
    have hlin : HasDerivAt (fun y : ℝ ↦ Complex.I * (κ : ℂ) * (y : ℂ)) (Complex.I * κ) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * κ)
    exact ((Complex.hasDerivAt_exp _).comp x hlin).differentiableAt
  have hpde : ∀ x t : ℝ, deriv (wExact x) t + (lam : ℂ) * deriv (fun y ↦ wExact y t) x = 0 :=
    fun x t ↦ advectionExactSol_pde lam hw₀_diff x t
  obtain ⟨C, hCpos, hC⟩ := exists_fourth_order_simpleWaveAmp_bound hlam hT hL (κ := κ)
  refine ⟨hper, hpde, C, hCpos, fun {h} hh hhL ↦ ?_⟩
  have hsol := isSemiDiscreteAdvectionSol_simpleWave (lam := lam) hh.ne' κ
  have hic : ∀ j : ℤ, simpleWaveNodeSol lam h κ j 0 = wExact (gridNode h j) 0 ∧
      simpleWaveCellSol lam h κ j 0 = exactCellAverage h (fun x ↦ wExact x 0) j := by
    intro j
    simp [simpleWaveNodeSol_apply, simpleWaveCellSol_apply, wExact, w₀]
  refine ⟨hsol, hic, fun j ↦ ?_⟩
  rcases hC hh hhL with ⟨hcell_amp, hnode_amp⟩
  refine ⟨?_, ?_⟩
  · have heq :
        simpleWaveNodeSol lam h κ j T - wExact (gridNode h j) T =
          (simpleWaveNodeAmp lam h κ T - Complex.exp (-Complex.I * lam * κ * T)) *
            Complex.exp (Complex.I * κ * gridNode h j) := by
      rw [simpleWaveNodeSol_apply]
      dsimp only [wExact, w₀]
      rw [simpleWave_exact_eq]
      ring
    rw [heq, norm_mul, norm_cexp_I_mul_real κ (gridNode h j), mul_one]
    exact hnode_amp
  · have heq :
        simpleWaveCellSol lam h κ j T - exactCellAverage h (fun x ↦ wExact x T) j =
          (simpleWaveCellAmp lam h κ T - Complex.exp (-Complex.I * lam * κ * T)) *
            exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j := by
      rw [simpleWaveCellSol_apply]
      dsimp only [wExact, w₀]
      rw [simpleWave_exactCellAverage_eq]
      ring
    rw [heq, norm_mul]
    calc
      ‖simpleWaveCellAmp lam h κ T - Complex.exp (-Complex.I * lam * κ * T)‖ *
          ‖exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I * κ * x)) j‖
          ≤ (C * h ^ 4) * 1 :=
            mul_le_mul hcell_amp (norm_exactCellAverage_exp_le_one hh κ j) (norm_nonneg _)
              (by positivity)
      _ = C * h ^ 4 := mul_one _

/-- Universal form of **Theorem 3.1 (`thm:anal_sc_sw`)**: for every `N : ℕ` (`0 < N`), `h = L / N`,
and every `N`-periodic, `[0, T]`-continuous solution `(wNode, wCell)` of the semi-discrete HV ODE
(`eq:anal_adv_ode`) with simple-wave exact initial data (`eq:anal_adv_ode_ic`), both nodal and
cell-average errors at `t = T` are bounded by `C h⁴` uniformly in `j : ℤ`. -/
theorem simple_wave_superconvergence_forall {L lam T : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hT : 0 ≤ T) (m : ℤ) :
    let κ : ℝ := 2 * (m : ℝ) * Real.pi / L
    let w₀ : ℝ → ℂ := fun x ↦ Complex.exp (Complex.I * κ * x)
    let wExact : ℝ → ℝ → ℂ := advectionExactSol lam w₀
    ∃ C > 0, ∀ (N : ℕ), 0 < N →
      let h : ℝ := L / (N : ℝ)
      ∀ (wNode wCell : ℤ → ℝ → ℂ),
        IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact wNode wCell →
        ∀ j : ℤ,
          ‖wNode j T - wExact (gridNode h j) T‖ ≤ C * h ^ 4 ∧
          ‖wCell j T - exactCellAverage h (fun x ↦ wExact x T) j‖ ≤ C * h ^ 4 := by
  intro κ w₀ wExact
  obtain ⟨_, _, C, hCpos, hC⟩ := simple_wave_superconvergence hL hlam hT m
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  intro h wNode wCell hsol_on j
  have hhpos : 0 < h := div_pos hL (Nat.cast_pos.mpr hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hhL : h ≤ L := div_le_self hL.le hNge1
  obtain ⟨hsol, hic_ref, hbd⟩ := hC hhpos hhL
  have hsol_ref : IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact
      (simpleWaveNodeSol lam h κ) (simpleWaveCellSol lam h κ) := by
    rw [isPeriodicSemiDiscreteAdvectionSolOn_iff]
    refine ⟨fun t _ ↦ ⟨simpleWaveNodeSol_periodic hL hN m t, simpleWaveCellSol_periodic hL hN m t⟩,
      fun k ↦ ⟨(continuous_iff_continuousAt.mpr fun t ↦
          ((isSemiDiscreteAdvectionSol_def _ _ _ _).mp hsol k t).2.continuousAt).continuousOn,
        (continuous_iff_continuousAt.mpr fun t ↦
          ((isSemiDiscreteAdvectionSol_def _ _ _ _).mp hsol k t).1.continuousAt).continuousOn⟩,
      fun k t _ ↦ (isSemiDiscreteAdvectionSol_def _ _ _ _).mp hsol k t, hic_ref⟩
  have heq := eq_of_isPeriodicSemiDiscreteAdvectionSolOn hN hsol_on hsol_ref T
    (Set.right_mem_Icc.mpr hT) j
  rw [heq.1, heq.2]
  exact hbd j

end SimpleWaveSuperconvergence

/-! ### Periodic `C^p` Fourier Representation and Theorems 3.4 & 3.5
(`thm:anal_esc`, `thm:anal_conv`) -/

section EssentialOrderAndConvergence

/-- `m`-th Fourier coefficient `a_m` of an `L`-periodic function `w₀ : ℝ → ℂ` on `[0, L]`
(`section_anal.tex` L194): `a_m = (1 / L) ∫_{0}^{L} w₀(x) e^{-i κ_m x} dx`. -/
noncomputable def hvFourierCoeff (L : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (m : ℤ) : ℂ :=
  have : Fact (0 < L) := ⟨hL⟩
  fourierCoeff (AddCircle.liftIoc L 0 w₀) m

theorem hvFourierCoeff_def (L : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) :
    hvFourierCoeff L hL w₀ = fun m : ℤ ↦
      have : Fact (0 < L) := ⟨hL⟩
      fourierCoeff (AddCircle.liftIoc L 0 w₀) m := by rfl

theorem hvFourierCoeff_apply (L : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (m : ℤ) :
    hvFourierCoeff L hL w₀ m =
      have : Fact (0 < L) := ⟨hL⟩
      fourierCoeff (AddCircle.liftIoc L 0 w₀) m := by rfl

/-- Fourier-series representation of the exact solution
`w⋆(x, t) = ∑'_m a_m e^{-i λ κ_m t} e^{i κ_m x}` (`section_anal.tex` L199). -/
noncomputable def hvAdvectionExactSol (L lam : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (x t : ℝ) : ℂ :=
  ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
    Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * t) *
    Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)

theorem hvAdvectionExactSol_def (L lam : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) :
    hvAdvectionExactSol L lam hL w₀ = fun x t : ℝ ↦
      ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
        Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * t) *
        Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x) := by rfl

@[simp]
theorem hvAdvectionExactSol_apply (L lam : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (x t : ℝ) :
    hvAdvectionExactSol L lam hL w₀ x t =
      ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
        Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * t) *
        Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x) := by rfl

/-- Fourier-superposition nodal HV semi-discrete solution
`w_j(t) = ∑'_m a_m w_{m, j}(t)` (`section_anal.tex` L201). -/
noncomputable def hvAdvectionNodeSol (L lam h : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (j : ℤ) (t : ℝ) :
    ℂ :=
  ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
    simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t

theorem hvAdvectionNodeSol_def (L lam h : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) :
    hvAdvectionNodeSol L lam h hL w₀ = fun (j : ℤ) (t : ℝ) ↦
      ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
        simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t := by rfl

theorem hvAdvectionNodeSol_apply (L lam h : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (j : ℤ) (t : ℝ) :
    hvAdvectionNodeSol L lam h hL w₀ j t =
      ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
        simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t := by rfl

/-- Fourier-superposition cell-average HV semi-discrete solution
`w̄_{j+1/2}(t) = ∑'_m a_m w̄_{m, j+1/2}(t)` (`section_anal.tex` L202). -/
noncomputable def hvAdvectionCellSol (L lam h : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (j : ℤ) (t : ℝ) :
    ℂ :=
  ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
    simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t

theorem hvAdvectionCellSol_def (L lam h : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) :
    hvAdvectionCellSol L lam h hL w₀ = fun (j : ℤ) (t : ℝ) ↦
      ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
        simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t := by rfl

theorem hvAdvectionCellSol_apply (L lam h : ℝ) (hL : 0 < L) (w₀ : ℝ → ℂ) (j : ℤ) (t : ℝ) :
    hvAdvectionCellSol L lam h hL w₀ j t =
      ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
        simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t := by rfl

/-- The Fourier-superposition nodal HV solution `j ↦ hvAdvectionNodeSol L lam (L / N) hL w₀ j t`
is `N`-periodic in `j : ℤ`. -/
theorem hvAdvectionNodeSol_periodic {L lam : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (w₀ : ℝ → ℂ) (t : ℝ) :
    Function.Periodic (fun j ↦ hvAdvectionNodeSol L lam (L / (N : ℝ)) hL w₀ j t) (N : ℤ) := by
  intro j
  simp only [hvAdvectionNodeSol_apply]
  refine tsum_congr fun m ↦ ?_
  congr 1
  exact simpleWaveNodeSol_periodic hL hN m t j

/-- The Fourier-superposition cell-average HV solution
`j ↦ hvAdvectionCellSol L lam (L / N) hL w₀ j t` is `N`-periodic in `j : ℤ`. -/
theorem hvAdvectionCellSol_periodic {L lam : ℝ} (hL : 0 < L) {N : ℕ} (hN : 0 < N)
    (w₀ : ℝ → ℂ) (t : ℝ) :
    Function.Periodic (fun j ↦ hvAdvectionCellSol L lam (L / (N : ℝ)) hL w₀ j t) (N : ℤ) := by
  intro j
  simp only [hvAdvectionCellSol_apply]
  refine tsum_congr fun m ↦ ?_
  congr 1
  exact simpleWaveCellSol_periodic hL hN m t j

private lemma hvFourierCoeff_eq_lift {L : ℝ} (hL : 0 < L) [Fact (0 < L)] {w₀ : ℝ → ℂ}
    (hper : Function.Periodic w₀ L) (m : ℤ) :
    hvFourierCoeff L hL w₀ m = fourierCoeff hper.lift m := by
  rw [hvFourierCoeff_apply]
  dsimp only
  rw [fourierCoeff_liftIoc_eq, TauCeti.fourierCoeff_eq_fourierCoeffOn 0 hper.lift m]
  congr 1

private lemma summable_int_pow_inv_ge_two {k : ℕ} (hk : 2 ≤ k) :
    Summable (fun m : ℤ ↦ if m = 0 then (0 : ℝ) else (|(m : ℝ)| ^ k)⁻¹) := by
  have hk' : (1 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1 < k)
  refine (Real.summable_abs_int_rpow hk').congr fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm
    simp only [Int.cast_zero, abs_zero, ↓reduceIte]
    exact Real.zero_rpow (by linarith)
  · simp only [hm, ↓reduceIte, Real.rpow_neg (abs_nonneg (m : ℝ)), Real.rpow_natCast]

private lemma exists_fourierCoeff_decay_cubic {L : ℝ} (hL : 0 < L) {w₀ : ℝ → ℂ} {p : ℕ}
    (hp : 3 ≤ p) (hper : Function.Periodic w₀ L) (hcontDiff : ContDiff ℝ p w₀) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℤ, |(m : ℝ)| ^ 3 * ‖hvFourierCoeff L hL w₀ m‖ ≤ K := by
  have : Fact (0 < L) := ⟨hL⟩
  have h3 : ContDiff ℝ 3 (fun x : ℝ ↦ hper.lift (x : AddCircle L)) := by
    have heq : (fun x : ℝ ↦ hper.lift (x : AddCircle L)) = w₀ := by
      ext x; simp
    rw [heq]
    exact hcontDiff.of_le (by exact_mod_cast hp)
  obtain ⟨K, hK⟩ := TauCeti.exists_abs_pow_mul_norm_fourierCoeff_le (T := L) h3
  refine ⟨max K 0, le_max_right K 0, fun m ↦ ?_⟩
  rw [hvFourierCoeff_eq_lift hL hper m]
  exact (hK m).trans (le_max_left K 0)

private lemma summable_norm_fourierCoeff {L : ℝ} (hL : 0 < L) {w₀ : ℝ → ℂ} {p : ℕ}
    (hp : 3 ≤ p) (hper : Function.Periodic w₀ L) (hcontDiff : ContDiff ℝ p w₀) :
    Summable (fun m : ℤ ↦ ‖hvFourierCoeff L hL w₀ m‖) := by
  obtain ⟨K, hK0, hK⟩ := exists_fourierCoeff_decay_cubic hL hp hper hcontDiff
  have hbase : Summable (fun m : ℤ ↦ K * (if m = 0 then (0 : ℝ) else (|(m : ℝ)| ^ 2)⁻¹) +
      if m = 0 then ‖hvFourierCoeff L hL w₀ 0‖ else 0) := by
    refine ((summable_int_pow_inv_ge_two (k := 2) le_rfl).mul_left K).add ?_
    exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp_all
  refine hbase.of_nonneg_of_le (fun m ↦ norm_nonneg _) fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    have hm_ge1 : (1 : ℝ) ≤ |(m : ℝ)| := by
      have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm
      exact_mod_cast this
    have hpow : |(m : ℝ)| ^ 2 ≤ |(m : ℝ)| ^ 3 := by nlinarith [sq_nonneg |(m : ℝ)|]
    have hbd : ‖hvFourierCoeff L hL w₀ m‖ ≤ K / |(m : ℝ)| ^ 3 := by
      rw [le_div_iff₀ (pow_pos hm_pos 3), mul_comm]
      exact hK m
    simp only [hm, ↓reduceIte, add_zero]
    calc ‖hvFourierCoeff L hL w₀ m‖ ≤ K / |(m : ℝ)| ^ 3 := hbd
      _ ≤ K / |(m : ℝ)| ^ 2 := div_le_div_of_nonneg_left hK0 (pow_pos hm_pos 2) hpow
      _ = K * (|(m : ℝ)| ^ 2)⁻¹ := by rw [div_eq_mul_inv]

private lemma summable_norm_int_mul_fourierCoeff {L : ℝ} (hL : 0 < L) {w₀ : ℝ → ℂ} {p : ℕ}
    (hp : 3 ≤ p) (hper : Function.Periodic w₀ L) (hcontDiff : ContDiff ℝ p w₀) :
    Summable (fun m : ℤ ↦ |(m : ℝ)| * ‖hvFourierCoeff L hL w₀ m‖) := by
  obtain ⟨K, _, hK⟩ := exists_fourierCoeff_decay_cubic hL hp hper hcontDiff
  have hbase : Summable (fun m : ℤ ↦ K * (if m = 0 then (0 : ℝ) else (|(m : ℝ)| ^ 2)⁻¹)) :=
    (summable_int_pow_inv_ge_two (k := 2) le_rfl).mul_left K
  refine hbase.of_nonneg_of_le (fun m ↦ by positivity) fun m ↦ ?_
  by_cases hm : m = 0
  · subst hm; simp
  · have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm)
    have hbd : |(m : ℝ)| * ‖hvFourierCoeff L hL w₀ m‖ ≤ K * (|(m : ℝ)| ^ 2)⁻¹ := by
      have hm2 : (0 : ℝ) < |(m : ℝ)| ^ 2 := pow_pos hm_pos 2
      rw [← div_eq_mul_inv, le_div_iff₀ hm2]
      calc (|(m : ℝ)| * ‖hvFourierCoeff L hL w₀ m‖) * |(m : ℝ)| ^ 2
          = |(m : ℝ)| ^ 3 * ‖hvFourierCoeff L hL w₀ m‖ := by ring
        _ ≤ K := hK m
    simpa [hm] using hbd

private lemma hvAdvectionExactSol_eq_advectionExactSol {L lam : ℝ} (hL : 0 < L) {w₀ : ℝ → ℂ}
    {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L) (hcontDiff : ContDiff ℝ p w₀)
    (x t : ℝ) :
    hvAdvectionExactSol L lam hL w₀ x t = advectionExactSol lam w₀ x t := by
  have : Fact (0 < L) := ⟨hL⟩
  let f : C(AddCircle L, ℂ) := ⟨hper.lift, continuous_coinduced_dom.mpr hcontDiff.continuous⟩
  have hsumm : Summable (fourierCoeff f) := by
    have h0 := summable_norm_fourierCoeff hL hp hper hcontDiff
    refine Summable.of_norm (h0.congr fun m ↦ ?_)
    have heq : fourierCoeff f m = hvFourierCoeff L hL w₀ m :=
      (hvFourierCoeff_eq_lift hL hper m).symm
    rw [heq]
  have hsum := has_pointwise_sum_fourier_series_of_summable hsumm ((x - lam * t : ℝ) : AddCircle L)
  have hflift : f ((x - lam * t : ℝ) : AddCircle L) = w₀ (x - lam * t) := rfl
  rw [hflift] at hsum
  rw [advectionExactSol_apply, ← hsum.tsum_eq, hvAdvectionExactSol_apply]
  refine tsum_congr fun m ↦ ?_
  have hcoeff : fourierCoeff f m = hvFourierCoeff L hL w₀ m :=
    (hvFourierCoeff_eq_lift hL hper m).symm
  rw [hcoeff, smul_eq_mul, fourier_coe_apply, mul_assoc]
  congr 1
  rw [← Complex.exp_add]
  congr 1
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  push_cast
  field_simp [hLc]
  ring

private lemma linear_mode_amp_bounds_unpacked {L lam h : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hh : 0 < h) :
    ∃ C₃ > 0, ∃ C₄ > 0, ∀ (m j : ℤ) {t : ℝ}, 0 ≤ t →
      ‖simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t‖ ≤ C₃ + C₄ * |(m : ℝ)| * h ∧
      ‖simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t‖ ≤ C₃ + C₄ * |(m : ℝ)| * h := by
  obtain ⟨C₃, hC₃, C₄, hC₄, hamp⟩ := exists_linear_mode_simpleWaveAmp_bound hlam hL
  refine ⟨C₃, hC₃, C₄, hC₄, fun m j {t} ht ↦ ?_⟩
  rcases hamp m ht hh with ⟨hcell, hnode⟩
  refine ⟨?_, ?_⟩
  · rw [simpleWaveNodeSol_apply, norm_mul,
      norm_cexp_I_mul_real (2 * (m : ℝ) * Real.pi / L) (gridNode h j), mul_one]
    exact hnode
  · rw [simpleWaveCellSol_apply, norm_mul]
    have havg := norm_exactCellAverage_exp_le_one hh (2 * (m : ℝ) * Real.pi / L) j
    calc
      ‖simpleWaveCellAmp lam h (2 * (m : ℝ) * Real.pi / L) t‖ *
          ‖exactCellAverage h (fun x ↦ Complex.exp (Complex.I *
            ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j‖
          ≤ (C₃ + C₄ * |(m : ℝ)| * h) * 1 :=
            mul_le_mul hcell havg (norm_nonneg _) (by positivity)
      _ = C₃ + C₄ * |(m : ℝ)| * h := mul_one _

private lemma summable_linear_mode_fourierCoeff {L h : ℝ} (hL : 0 < L) {w₀ : ℝ → ℂ} {p : ℕ}
    (hp : 3 ≤ p) (hper : Function.Periodic w₀ L) (hcontDiff : ContDiff ℝ p w₀) (C₃ C₄ : ℝ) :
    Summable (fun m : ℤ ↦ (C₃ + C₄ * |(m : ℝ)| * h) * ‖hvFourierCoeff L hL w₀ m‖) := by
  have h1 := (summable_norm_fourierCoeff hL hp hper hcontDiff).mul_left C₃
  have h2 := (summable_norm_int_mul_fourierCoeff hL hp hper hcontDiff).mul_left (C₄ * h)
  refine (h1.add h2).congr fun m ↦ ?_
  ring

private lemma exactCellAverage_hvAdvectionExactSol {L lam h : ℝ} (hL : 0 < L) {w₀ : ℝ → ℂ}
    {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L) (hcontDiff : ContDiff ℝ p w₀)
    (j : ℤ) (t : ℝ) :
    exactCellAverage h (fun x ↦ advectionExactSol lam w₀ x t) j =
      ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
        Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * t) *
        exactCellAverage h
          (fun x : ℝ ↦ Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x))
          j := by
  let g : ℤ → C(ℝ, ℂ) := fun m ↦
    ⟨fun x : ℝ ↦
      hvFourierCoeff L hL w₀ m *
        Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * t) *
        Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x),
      by fun_prop⟩
  have hg_sum :
      Summable (fun m : ℤ ↦
        ‖(g m).restrict (⟨Set.uIcc (gridNode h j) (gridNode h (j + 1)), isCompact_uIcc⟩ :
          TopologicalSpace.Compacts ℝ)‖) := by
    refine (summable_norm_fourierCoeff hL hp hper hcontDiff).of_nonneg_of_le
      (fun m ↦ norm_nonneg _) fun m ↦ ?_
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun ⟨x, _⟩ ↦ ?_
    simp only [ContinuousMap.restrict_apply, ContinuousMap.coe_mk, g, norm_mul]
    rw [norm_cexp_neg_I_mul_real lam (2 * (m : ℝ) * Real.pi / L) t, mul_one,
      norm_cexp_I_mul_real (2 * (m : ℝ) * Real.pi / L) x, mul_one]
  have hint_comm := intervalIntegral.tsum_intervalIntegral_eq_of_summable_norm hg_sum
  have hint_eq :
      (∫ x in gridNode h j..gridNode h (j + 1), advectionExactSol lam w₀ x t) =
        ∑' m : ℤ, ∫ x in gridNode h j..gridNode h (j + 1), g m x := by
    have hfun_eq :
        (fun x : ℝ ↦ advectionExactSol lam w₀ x t) = fun x : ℝ ↦ ∑' m : ℤ, g m x := by
      ext x
      rw [← hvAdvectionExactSol_eq_advectionExactSol hL hp hper hcontDiff x t,
        hvAdvectionExactSol_apply]
      rfl
    rw [hfun_eq]
    exact hint_comm.symm
  rw [exactCellAverage_apply, Complex.real_smul, Complex.ofReal_inv, hint_eq, ← tsum_mul_left]
  refine tsum_congr fun m ↦ ?_
  rw [exactCellAverage_apply, Complex.real_smul, Complex.ofReal_inv]
  have hg_mul :
      (fun x : ℝ ↦ g m x) =
        fun x : ℝ ↦
          (hvFourierCoeff L hL w₀ m *
            Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * t)) *
            Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x) := by
    ext x
    simp only [g, ContinuousMap.coe_mk]
  rw [hg_mul, intervalIntegral.integral_const_mul, mul_left_comm]

/-- Continuity on `[0, ∞)` of the Fourier-superposition nodal and cell-average semi-discrete
HV solutions `hvAdvectionNodeSol`, `hvAdvectionCellSol`. -/
theorem continuousOn_hvAdvection {L lam h : ℝ} (hL : 0 < L) (hlam : 0 < lam) (hh : 0 < h)
    {w₀ : ℝ → ℂ} {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L)
    (hcontDiff : ContDiff ℝ p w₀) (j : ℤ) :
    ContinuousOn (hvAdvectionNodeSol L lam h hL w₀ j) (Set.Ici 0) ∧
      ContinuousOn (hvAdvectionCellSol L lam h hL w₀ j) (Set.Ici 0) := by
  obtain ⟨C₃, _, C₄, _, hamp⟩ := linear_mode_amp_bounds_unpacked hL hlam hh
  have hu := summable_linear_mode_fourierCoeff (h := h) hL hp hper hcontDiff C₃ C₄
  have hsw : ∀ m : ℤ,
      IsSemiDiscreteAdvectionSol lam h
        (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L))
        (simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L)) :=
    fun m ↦ isSemiDiscreteAdvectionSol_simpleWave hh.ne' (2 * (m : ℝ) * Real.pi / L)
  refine ⟨?_, ?_⟩
  · have hfun : hvAdvectionNodeSol L lam h hL w₀ j = fun t ↦
        ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
          simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t := by
      ext t; exact hvAdvectionNodeSol_apply L lam h hL w₀ j t
    rw [hfun]
    refine continuousOn_tsum (u := fun m : ℤ ↦
        (C₃ + C₄ * |(m : ℝ)| * h) * ‖hvFourierCoeff L hL w₀ m‖) ?_ hu fun m t ht ↦ ?_
    · intro m
      have hc : Continuous (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j) :=
        continuous_iff_continuousAt.mpr fun t ↦
          ((isSemiDiscreteAdvectionSol_def _ _ _ _).mp (hsw m) j t).2.continuousAt
      exact (continuous_const.mul hc).continuousOn
    · rw [norm_mul, mul_comm ‖hvFourierCoeff L hL w₀ m‖ _]
      exact mul_le_mul_of_nonneg_right (hamp m j ht).1 (norm_nonneg _)
  · have hfun : hvAdvectionCellSol L lam h hL w₀ j = fun t ↦
        ∑' m : ℤ, hvFourierCoeff L hL w₀ m *
          simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t := by
      ext t; exact hvAdvectionCellSol_apply L lam h hL w₀ j t
    rw [hfun]
    refine continuousOn_tsum (u := fun m : ℤ ↦
        (C₃ + C₄ * |(m : ℝ)| * h) * ‖hvFourierCoeff L hL w₀ m‖) ?_ hu fun m t ht ↦ ?_
    · intro m
      have hc : Continuous (simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j) :=
        continuous_iff_continuousAt.mpr fun t ↦
          ((isSemiDiscreteAdvectionSol_def _ _ _ _).mp (hsw m) j t).1.continuousAt
      exact (continuous_const.mul hc).continuousOn
    · rw [norm_mul, mul_comm ‖hvFourierCoeff L hL w₀ m‖ _]
      exact mul_le_mul_of_nonneg_right (hamp m j ht).2 (norm_nonneg _)

/-- Exact initial data and semi-discrete HV ODE satisfaction for the Fourier-series solutions
`hvAdvectionNodeSol`, `hvAdvectionCellSol` for `t > 0` (`eq:anal_adv_ode`, `eq:anal_adv_ode_ic`). -/
theorem isSemiDiscreteAdvectionSol_hvAdvection {L lam h : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hh : 0 < h) {w₀ : ℝ → ℂ} {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L)
    (hcontDiff : ContDiff ℝ p w₀) :
    (∀ j : ℤ,
      hvAdvectionNodeSol L lam h hL w₀ j 0 = w₀ (gridNode h j) ∧
      hvAdvectionCellSol L lam h hL w₀ j 0 = exactCellAverage h w₀ j) ∧
    (∀ (j : ℤ) (t : ℝ), 0 < t →
      HasDerivAt (hvAdvectionCellSol L lam h hL w₀ j)
        (-(lam / h) * (hvAdvectionNodeSol L lam h hL w₀ (j + 1) t -
          hvAdvectionNodeSol L lam h hL w₀ j t)) t ∧
      HasDerivAt (hvAdvectionNodeSol L lam h hL w₀ j)
        (-lam * ddoLeftComplex h (fun k ↦ hvAdvectionNodeSol L lam h hL w₀ k t)
          (fun k ↦ hvAdvectionCellSol L lam h hL w₀ k t) j) t) := by
  obtain ⟨C₃, hC₃, C₄, hC₄, hamp⟩ := linear_mode_amp_bounds_unpacked hL hlam hh
  have hsum_u := summable_linear_mode_fourierCoeff (h := h) hL hp hper hcontDiff C₃ C₄
  have hsum_node : ∀ (j : ℤ) (t : ℝ), 0 ≤ t →
      Summable (fun m : ℤ ↦
        hvFourierCoeff L hL w₀ m * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t) := by
    intro j t ht
    refine Summable.of_norm_bounded hsum_u fun m ↦ ?_
    rw [norm_mul, mul_comm ‖hvFourierCoeff L hL w₀ m‖ _]
    exact mul_le_mul_of_nonneg_right (hamp m j ht).1 (norm_nonneg _)
  have hsum_cell : ∀ (j : ℤ) (t : ℝ), 0 ≤ t →
      Summable (fun m : ℤ ↦
        hvFourierCoeff L hL w₀ m * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t) := by
    intro j t ht
    refine Summable.of_norm_bounded hsum_u fun m ↦ ?_
    rw [norm_mul, mul_comm ‖hvFourierCoeff L hL w₀ m‖ _]
    exact mul_le_mul_of_nonneg_right (hamp m j ht).2 (norm_nonneg _)
  constructor
  · intro j
    refine ⟨?_, ?_⟩
    · rw [hvAdvectionNodeSol_apply]
      have h0 :
          (fun m : ℤ ↦
            hvFourierCoeff L hL w₀ m *
              simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j 0) =
          fun m : ℤ ↦
            hvFourierCoeff L hL w₀ m *
              Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * (0 : ℝ)) *
              Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * gridNode h j) := by
        ext m
        simp [simpleWaveNodeSol_apply]
      rw [h0, ← hvAdvectionExactSol_apply,
        hvAdvectionExactSol_eq_advectionExactSol hL hp hper hcontDiff (gridNode h j) 0,
        advectionExactSol_zero]
    · rw [hvAdvectionCellSol_apply]
      have h0 :
          (fun m : ℤ ↦
            hvFourierCoeff L hL w₀ m *
              simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j 0) =
          fun m : ℤ ↦
            hvFourierCoeff L hL w₀ m *
              Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * (0 : ℝ)) *
              exactCellAverage h
                (fun x : ℝ ↦
                  Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j := by
        ext m
        simp [simpleWaveCellSol_apply]
      rw [h0, ← exactCellAverage_hvAdvectionExactSol hL hp hper hcontDiff j 0]
      simp only [advectionExactSol_zero]
  · intro j t ht
    have hsw : ∀ m : ℤ,
        IsSemiDiscreteAdvectionSol lam h
          (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L))
          (simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L)) :=
      fun m ↦ isSemiDiscreteAdvectionSol_simpleWave hh.ne' (2 * (m : ℝ) * Real.pi / L)
    have hsum_cell_bound :
        Summable (fun m : ℤ ↦
          (2 * lam / h) * (C₃ + C₄ * |(m : ℝ)| * h) * ‖hvFourierCoeff L hL w₀ m‖) :=
      (hsum_u.mul_left (2 * lam / h)).congr fun m ↦ by ring
    have hsum_node_bound :
        Summable (fun m : ℤ ↦
          (7 * lam / h) * (C₃ + C₄ * |(m : ℝ)| * h) * ‖hvFourierCoeff L hL w₀ m‖) :=
      (hsum_u.mul_left (7 * lam / h)).congr fun m ↦ by ring
    let gCell : ℤ → ℝ → ℂ := fun m y ↦
      hvFourierCoeff L hL w₀ m * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j y
    let gCell' : ℤ → ℝ → ℂ := fun m y ↦
      hvFourierCoeff L hL w₀ m *
        (-(lam / h : ℝ) * (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j + 1) y -
          simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y))
    have hhasDeriv_cell :
        HasDerivAt (hvAdvectionCellSol L lam h hL w₀ j) (∑' m : ℤ, gCell' m t) t := by
      have hg_fun : hvAdvectionCellSol L lam h hL w₀ j = fun y ↦ ∑' m : ℤ, gCell m y := by
        ext y; exact hvAdvectionCellSol_apply L lam h hL w₀ j y
      rw [hg_fun]
      refine hasDerivAt_tsum_of_isPreconnected (g := gCell) (g' := gCell')
        hsum_cell_bound isOpen_Ioi isPreconnected_Ioi ?_ ?_ (y₀ := 1) (by norm_num)
        (hsum_cell j 1 zero_le_one) ht
      · intro m y _
        refine (((isSemiDiscreteAdvectionSol_def _ _ _ _).mp (hsw m) j y).1.const_mul
          (hvFourierCoeff L hL w₀ m)).congr_deriv ?_
        dsimp only [gCell']
        push_cast
        rfl
      · intro m y (hy : (0 : ℝ) < y)
        dsimp only [gCell']
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hlam hh)]
        have hdiff :
            ‖simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j + 1) y -
                simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y‖ ≤
              2 * (C₃ + C₄ * |(m : ℝ)| * h) := by
          have hb1 := (hamp m (j + 1) hy.le).1
          have hb2 := (hamp m j hy.le).1
          linarith [norm_sub_le (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j + 1) y)
            (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y)]
        calc
          ‖hvFourierCoeff L hL w₀ m‖ *
              (lam / h *
                ‖simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j + 1) y -
                  simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y‖)
              ≤ ‖hvFourierCoeff L hL w₀ m‖ * (lam / h * (2 * (C₃ + C₄ * |(m : ℝ)| * h))) := by
                gcongr
          _ = (2 * lam / h) * (C₃ + C₄ * |(m : ℝ)| * h) * ‖hvFourierCoeff L hL w₀ m‖ := by ring
    let gNode : ℤ → ℝ → ℂ := fun m y ↦
      hvFourierCoeff L hL w₀ m * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y
    let gNode' : ℤ → ℝ → ℂ := fun m y ↦
      hvFourierCoeff L hL w₀ m *
        (-(lam : ℂ) * ddoLeftComplex h
          (fun k ↦ simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) k y)
          (fun k ↦ simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) k y) j)
    have hhasDeriv_node :
        HasDerivAt (hvAdvectionNodeSol L lam h hL w₀ j) (∑' m : ℤ, gNode' m t) t := by
      have hg_fun : hvAdvectionNodeSol L lam h hL w₀ j = fun y ↦ ∑' m : ℤ, gNode m y := by
        ext y; exact hvAdvectionNodeSol_apply L lam h hL w₀ j y
      rw [hg_fun]
      refine hasDerivAt_tsum_of_isPreconnected (g := gNode) (g' := gNode')
        hsum_node_bound isOpen_Ioi isPreconnected_Ioi ?_ ?_ (y₀ := 1) (by norm_num)
        (hsum_node j 1 zero_le_one) ht
      · intro m y _
        exact ((isSemiDiscreteAdvectionSol_def _ _ _ _).mp (hsw m) j y).2.const_mul
          (hvFourierCoeff L hL w₀ m)
      · intro m y (hy : (0 : ℝ) < y)
        dsimp only [gNode']
        rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hlam, ddoLeftComplex_apply, norm_div, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos hh]
        have hn1 := (hamp m (j - 1) hy.le).1
        have hn2 := (hamp m j hy.le).1
        have hc1 := (hamp m (j - 1) hy.le).2
        have hc2 := (hamp m j hy.le).2
        set B := C₃ + C₄ * |(m : ℝ)| * h
        have hddo_bd :
            ‖simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y -
                (7 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y +
                2 * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y +
                (1 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j y‖ ≤
              7 * B := by
          have htri1 := norm_add_le
            (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y -
              (7 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y +
              2 * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y)
            ((1 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j y)
          have htri2 := norm_add_le
            (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y -
              (7 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y)
            (2 * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y)
          have htri3 := norm_sub_le
            (simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y)
            ((7 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y)
          rw [norm_mul, show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num] at htri1
          rw [norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num] at htri2
          rw [norm_mul, show ‖(7 / 2 : ℂ)‖ = 7 / 2 by norm_num] at htri3
          linarith
        have hddo_div :
            ‖simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y -
                (7 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y +
                2 * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y +
                (1 / 2 : ℂ) * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j y‖ / h ≤
              7 * B / h :=
          div_le_div_of_nonneg_right hddo_bd hh.le
        calc
          ‖hvFourierCoeff L hL w₀ m‖ *
              (lam *
                (‖simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y -
                    (7 / 2 : ℂ) *
                      simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) y +
                    2 * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j y +
                    (1 / 2 : ℂ) *
                      simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j y‖ / h))
              ≤ ‖hvFourierCoeff L hL w₀ m‖ * (lam * (7 * B / h)) := by gcongr
          _ = (7 * lam / h) * B * ‖hvFourierCoeff L hL w₀ m‖ := by ring
    refine ⟨?_, ?_⟩
    · refine hhasDeriv_cell.congr_deriv ?_
      have hsub := (hsum_node (j + 1) t ht.le).tsum_sub (hsum_node j t ht.le)
      have hrw :
          (∑' m : ℤ, gCell' m t) =
            -(lam / h : ℝ) *
              ∑' m : ℤ,
                (hvFourierCoeff L hL w₀ m *
                    simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j + 1) t -
                  hvFourierCoeff L hL w₀ m *
                    simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        dsimp only [gCell']
        ring
      rw [hrw, hvAdvectionNodeSol_apply, hvAdvectionNodeSol_apply, ← hsub, Complex.ofReal_div]
    · refine hhasDeriv_node.congr_deriv ?_
      have hterm1 := hsum_node (j - 1) t ht.le
      have hterm2 := (hsum_cell (j - 1) t ht.le).mul_left (7 / 2 : ℂ)
      have hterm3 := (hsum_node j t ht.le).mul_left (2 : ℂ)
      have hterm4 := (hsum_cell j t ht.le).mul_left (1 / 2 : ℂ)
      have hrhs :
          (∑' m : ℤ, gNode' m t) =
            (-(lam : ℂ) / (h : ℂ)) *
              ∑' m : ℤ,
                (hvFourierCoeff L hL w₀ m *
                    simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) t -
                  (7 / 2 : ℂ) *
                    (hvFourierCoeff L hL w₀ m *
                      simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) t) +
                  2 * (hvFourierCoeff L hL w₀ m *
                    simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t) +
                  (1 / 2 : ℂ) *
                    (hvFourierCoeff L hL w₀ m *
                      simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t)) := by
        rw [← tsum_mul_left]
        refine tsum_congr fun m ↦ ?_
        dsimp only [gNode']
        rw [ddoLeftComplex_apply]
        ring
      rw [hrhs]
      have htsum_lin :
          (∑' m : ℤ,
            (hvFourierCoeff L hL w₀ m *
                simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) t -
              (7 / 2 : ℂ) *
                (hvFourierCoeff L hL w₀ m *
                  simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) (j - 1) t) +
              2 * (hvFourierCoeff L hL w₀ m *
                simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j t) +
              (1 / 2 : ℂ) *
                (hvFourierCoeff L hL w₀ m *
                  simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j t))) =
          hvAdvectionNodeSol L lam h hL w₀ (j - 1) t -
            (7 / 2 : ℂ) * hvAdvectionCellSol L lam h hL w₀ (j - 1) t +
            2 * hvAdvectionNodeSol L lam h hL w₀ j t +
            (1 / 2 : ℂ) * hvAdvectionCellSol L lam h hL w₀ j t := by
        rw [(((hterm1.sub hterm2).add hterm3).tsum_add hterm4),
          ((hterm1.sub hterm2).tsum_add hterm3),
          (hterm1.tsum_sub hterm2),
          tsum_mul_left, tsum_mul_left, tsum_mul_left,
          hvAdvectionNodeSol_apply, hvAdvectionNodeSol_apply,
          hvAdvectionCellSol_apply, hvAdvectionCellSol_apply]
      rw [htsum_lin, ddoLeftComplex_apply]
      ring

private lemma exists_finset_tail_sum_lt {f : ℤ → ℝ} (hf : Summable f) (hf_nonneg : ∀ m, 0 ≤ f m)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ℤ, (∑' m : ↥(s : Set ℤ)ᶜ, f m) ≤ ε := by
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp hf ε hε
  refine ⟨s, ?_⟩
  have hsub_sum : Summable (fun m : ↥(s : Set ℤ)ᶜ ↦ f m) :=
    (Finset.summable_compl_iff s).mpr hf
  refine hsub_sum.tsum_le_of_sum_le fun t ↦ ?_
  have ht_le : ∑ m ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩, f m < ε := by
    have hdisj : Disjoint (t.map ⟨Subtype.val, Subtype.val_injective⟩) s := by
      rw [Finset.disjoint_left]
      intro m hm
      rw [Finset.mem_map] at hm
      rcases hm with ⟨⟨x, hx⟩, _, rfl⟩
      simpa using hx
    have hnorm := hs (t.map ⟨Subtype.val, Subtype.val_injective⟩) hdisj
    have hsum_nonneg : 0 ≤ ∑ m ∈ t.map ⟨Subtype.val, Subtype.val_injective⟩, f m :=
      Finset.sum_nonneg fun m _ ↦ hf_nonneg m
    rw [Real.norm_of_nonneg hsum_nonneg] at hnorm
    exact hnorm
  rw [Finset.sum_map] at ht_le
  exact ht_le.le

/-- **Theorem 3.4 (`thm:anal_esc`)**: Essential fourth-order accuracy of the semi-discrete 1D HV
scheme on uniform grids `h ∈ (0, L]` for any `L`-periodic `C^p` initial condition `w₀` with `p ≥ 3`.
For every `ε > 0`, there exists a constant `C > 0` depending only on `L, T, λ, w₀, ε` such that
the Fourier-series exact solution `w⋆` and semi-discrete HV solutions `w_j, w̄_{j+1/2}` satisfy
both `‖w_j(T) - w⋆(x_j, T)‖ ≤ C h⁴ + ε` and
`‖w̄_{j+1/2}(T) - (1/h) ∫_{x_j}^{x_{j+1}} w⋆(x, T) dx‖ ≤ C h⁴ + ε` uniformly in `j : ℤ`. -/
theorem essential_fourth_order_accuracy {L lam T : ℝ} (hL : 0 < L) (hlam : 0 < lam) (hT : 0 ≤ T)
    {w₀ : ℝ → ℂ} {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L)
    (hcontDiff : ContDiff ℝ p w₀) {ε : ℝ} (hε : 0 < ε) :
    let wExact : ℝ → ℝ → ℂ := advectionExactSol lam w₀
    Function.Periodic (fun x ↦ wExact x T) L ∧
    (∀ x t : ℝ, deriv (wExact x) t + (lam : ℂ) * deriv (fun y ↦ wExact y t) x = 0) ∧
    ∃ C > 0, ∀ {h : ℝ}, 0 < h → h ≤ L →
      (∀ j : ℤ, hvAdvectionNodeSol L lam h hL w₀ j 0 = wExact (gridNode h j) 0 ∧
        hvAdvectionCellSol L lam h hL w₀ j 0 = exactCellAverage h (fun x ↦ wExact x 0) j) ∧
      (∀ j : ℤ,
        ‖hvAdvectionNodeSol L lam h hL w₀ j T - wExact (gridNode h j) T‖ ≤ C * h ^ 4 + ε ∧
        ‖hvAdvectionCellSol L lam h hL w₀ j T -
          exactCellAverage h (fun x ↦ wExact x T) j‖ ≤ C * h ^ 4 + ε) := by
  intro wExact
  have hperT : Function.Periodic (fun x ↦ wExact x T) L := advectionExactSol_periodic hper T
  have hw₀_diff : Differentiable ℝ w₀ :=
    hcontDiff.differentiable (by exact_mod_cast (by omega : p ≠ 0))
  have hpde : ∀ x t : ℝ, deriv (wExact x) t + (lam : ℂ) * deriv (fun y ↦ wExact y t) x = 0 :=
    fun x t ↦ advectionExactSol_pde lam hw₀_diff x t
  obtain ⟨C₃, hC₃, C₄, hC₄, hampL⟩ := exists_linear_mode_simpleWaveAmp_bound hlam hL
  have htail_sum := summable_linear_mode_fourierCoeff (h := L) hL hp hper hcontDiff (1 + C₃) C₄
  obtain ⟨s, hs⟩ := exists_finset_tail_sum_lt htail_sum
    (fun m ↦ mul_nonneg (by positivity) (norm_nonneg _)) hε
  have hmode_bd : ∀ m : ℤ, ∃ Cm : ℝ, 0 < Cm ∧ ∀ {h : ℝ}, 0 < h → h ≤ L →
      ‖simpleWaveCellAmp lam h (2 * (m : ℝ) * Real.pi / L) T -
          Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T)‖ ≤
        Cm * h ^ 4 ∧
      ‖simpleWaveNodeAmp lam h (2 * (m : ℝ) * Real.pi / L) T -
          Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T)‖ ≤
        Cm * h ^ 4 := by
    intro m
    simpa using exists_fourth_order_simpleWaveAmp_bound hlam hT hL
      (κ := 2 * (m : ℝ) * Real.pi / L)
  choose C5 hC5pos hC5 using hmode_bd
  set C : ℝ := max 1 (∑ m ∈ s, ‖hvFourierCoeff L hL w₀ m‖ * C5 m)
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨hperT, hpde, C, hCpos, fun {h} hh hhL ↦ ?_⟩
  have hsol_hv := isSemiDiscreteAdvectionSol_hvAdvection hL hlam hh hp hper hcontDiff
  have hic : ∀ j : ℤ,
      hvAdvectionNodeSol L lam h hL w₀ j 0 = wExact (gridNode h j) 0 ∧
        hvAdvectionCellSol L lam h hL w₀ j 0 = exactCellAverage h (fun x ↦ wExact x 0) j := by
    intro j
    simpa [wExact, advectionExactSol_zero] using hsol_hv.1 j
  refine ⟨hic, fun j ↦ ?_⟩
  have hnode_amp_bd : ∀ m : ℤ,
      ‖simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j T‖ ≤ C₃ + C₄ * |(m : ℝ)| * L := by
    intro m
    rw [simpleWaveNodeSol_apply, norm_mul,
      norm_cexp_I_mul_real (2 * (m : ℝ) * Real.pi / L) (gridNode h j), mul_one]
    have hle := (hampL m hT hh).2
    have hmul : C₃ + C₄ * |(m : ℝ)| * h ≤ C₃ + C₄ * |(m : ℝ)| * L := by gcongr
    exact hle.trans hmul
  have hcell_amp_bd : ∀ m : ℤ,
      ‖simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j T‖ ≤ C₃ + C₄ * |(m : ℝ)| * L := by
    intro m
    rw [simpleWaveCellSol_apply, norm_mul]
    have havg := norm_exactCellAverage_exp_le_one hh (2 * (m : ℝ) * Real.pi / L) j
    have hle := (hampL m hT hh).1
    have hmul : C₃ + C₄ * |(m : ℝ)| * h ≤ C₃ + C₄ * |(m : ℝ)| * L := by gcongr
    calc
      ‖simpleWaveCellAmp lam h (2 * (m : ℝ) * Real.pi / L) T‖ *
          ‖exactCellAverage h (fun x ↦ Complex.exp (Complex.I *
            ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j‖
          ≤ (C₃ + C₄ * |(m : ℝ)| * h) * 1 :=
            mul_le_mul hle havg (norm_nonneg _) (by positivity)
      _ ≤ C₃ + C₄ * |(m : ℝ)| * L := by linarith
  have hsum_node_sol :
      Summable (fun m : ℤ ↦
        hvFourierCoeff L hL w₀ m * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j T) := by
    refine Summable.of_norm_bounded htail_sum fun m ↦ ?_
    rw [norm_mul, mul_comm ‖hvFourierCoeff L hL w₀ m‖ _]
    have hle : C₃ + C₄ * |(m : ℝ)| * L ≤ 1 + C₃ + C₄ * |(m : ℝ)| * L := by linarith
    exact mul_le_mul_of_nonneg_right ((hnode_amp_bd m).trans hle) (norm_nonneg _)
  have hsum_node_exact :
      Summable (fun m : ℤ ↦
        hvFourierCoeff L hL w₀ m *
          Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
          Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * gridNode h j)) := by
    refine Summable.of_norm_bounded (summable_norm_fourierCoeff hL hp hper hcontDiff) fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_real lam (2 * (m : ℝ) * Real.pi / L) T, mul_one,
      norm_cexp_I_mul_real (2 * (m : ℝ) * Real.pi / L) (gridNode h j), mul_one]
  have hsum_cell_sol :
      Summable (fun m : ℤ ↦
        hvFourierCoeff L hL w₀ m * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j T) := by
    refine Summable.of_norm_bounded htail_sum fun m ↦ ?_
    rw [norm_mul, mul_comm ‖hvFourierCoeff L hL w₀ m‖ _]
    have hle : C₃ + C₄ * |(m : ℝ)| * L ≤ 1 + C₃ + C₄ * |(m : ℝ)| * L := by linarith
    exact mul_le_mul_of_nonneg_right ((hcell_amp_bd m).trans hle) (norm_nonneg _)
  have hsum_cell_exact :
      Summable (fun m : ℤ ↦
        hvFourierCoeff L hL w₀ m *
          Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
          exactCellAverage h
            (fun x : ℝ ↦ Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x))
            j) := by
    refine Summable.of_norm_bounded (summable_norm_fourierCoeff hL hp hper hcontDiff) fun m ↦ ?_
    rw [norm_mul, norm_mul, norm_cexp_neg_I_mul_real lam (2 * (m : ℝ) * Real.pi / L) T, mul_one]
    exact mul_le_of_le_one_right (norm_nonneg _)
      (norm_exactCellAverage_exp_le_one hh (2 * (m : ℝ) * Real.pi / L) j)
  refine ⟨?_, ?_⟩
  · have hdiff_eq :
        hvAdvectionNodeSol L lam h hL w₀ j T - wExact (gridNode h j) T =
          ∑' m : ℤ,
            (hvFourierCoeff L hL w₀ m *
                simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j T -
              hvFourierCoeff L hL w₀ m *
                Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
                Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) *
                  gridNode h j)) := by
      dsimp only [wExact]
      rw [hvAdvectionNodeSol_apply, ← hvAdvectionExactSol_eq_advectionExactSol hL hp hper hcontDiff
        (gridNode h j) T, hvAdvectionExactSol_apply, hsum_node_sol.tsum_sub hsum_node_exact]
    let gDiff : ℤ → ℂ := fun m ↦
      hvFourierCoeff L hL w₀ m * simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j T -
        hvFourierCoeff L hL w₀ m *
          Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
          Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * gridNode h j)
    have hgDiff_sum : Summable gDiff := hsum_node_sol.sub hsum_node_exact
    have hsplit : (∑ m ∈ s, gDiff m) + ∑' m : ↥(s : Set ℤ)ᶜ, gDiff m = ∑' m : ℤ, gDiff m :=
      hgDiff_sum.sum_add_tsum_compl
    have hgDiff_norm_sum : Summable (fun m : ℤ ↦ ‖gDiff m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (htail_sum.congr fun m ↦ rfl)
      dsimp only [gDiff]
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, norm_mul,
        norm_cexp_neg_I_mul_real lam (2 * (m : ℝ) * Real.pi / L) T, mul_one,
        norm_cexp_I_mul_real (2 * (m : ℝ) * Real.pi / L) (gridNode h j), mul_one]
      have hb1 := hnode_amp_bd m
      nlinarith [norm_nonneg (hvFourierCoeff L hL w₀ m)]
    rw [hdiff_eq]
    change ‖∑' m : ℤ, gDiff m‖ ≤ C * h ^ 4 + ε
    rw [← hsplit]
    have hhead : ‖∑ m ∈ s, gDiff m‖ ≤ C * h ^ 4 := by
      calc ‖∑ m ∈ s, gDiff m‖ ≤ ∑ m ∈ s, ‖gDiff m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ s, ‖hvFourierCoeff L hL w₀ m‖ * (C5 m * h ^ 4) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          dsimp only [gDiff]
          have heq :
              hvFourierCoeff L hL w₀ m *
                  simpleWaveNodeSol lam h (2 * (m : ℝ) * Real.pi / L) j T -
                hvFourierCoeff L hL w₀ m *
                  Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
                  Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) *
                    gridNode h j) =
                hvFourierCoeff L hL w₀ m *
                  (simpleWaveNodeAmp lam h (2 * (m : ℝ) * Real.pi / L) T -
                    Complex.exp (-Complex.I * lam *
                      ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T)) *
                  Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) *
                    gridNode h j) := by
            rw [simpleWaveNodeSol_apply]
            ring
          rw [heq, norm_mul, norm_mul,
            norm_cexp_I_mul_real (2 * (m : ℝ) * Real.pi / L) (gridNode h j), mul_one]
          exact mul_le_mul_of_nonneg_left (hC5 m hh hhL).2 (norm_nonneg _)
        _ = (∑ m ∈ s, ‖hvFourierCoeff L hL w₀ m‖ * C5 m) * h ^ 4 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ C * h ^ 4 := by gcongr; exact le_max_right _ _
    have htail : ‖∑' m : ↥(s : Set ℤ)ᶜ, gDiff m‖ ≤ ε := by
      have hsub_norm : Summable (fun m : ↥(s : Set ℤ)ᶜ ↦ ‖gDiff m‖) :=
        (Finset.summable_compl_iff s).mpr hgDiff_norm_sum
      have hsub_bd : Summable (fun m : ↥(s : Set ℤ)ᶜ ↦
          (1 + C₃ + C₄ * |(m.1 : ℝ)| * L) * ‖hvFourierCoeff L hL w₀ m.1‖) :=
        (Finset.summable_compl_iff s).mpr htail_sum
      refine le_trans (norm_tsum_le_tsum_norm hsub_norm) ?_
      refine le_trans (hsub_norm.tsum_le_tsum (fun m ↦ ?_) hsub_bd) hs
      dsimp only [gDiff]
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, norm_mul,
        norm_cexp_neg_I_mul_real lam (2 * (m.1 : ℝ) * Real.pi / L) T, mul_one,
        norm_cexp_I_mul_real (2 * (m.1 : ℝ) * Real.pi / L) (gridNode h j), mul_one]
      have hb1 := hnode_amp_bd m.1
      nlinarith [norm_nonneg (hvFourierCoeff L hL w₀ m.1)]
    exact (norm_add_le _ _).trans (add_le_add hhead htail)
  · have hdiff_eq :
        hvAdvectionCellSol L lam h hL w₀ j T - exactCellAverage h (fun x ↦ wExact x T) j =
          ∑' m : ℤ,
            (hvFourierCoeff L hL w₀ m *
                simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j T -
              hvFourierCoeff L hL w₀ m *
                Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
                exactCellAverage h
                  (fun x : ℝ ↦
                    Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j) := by
      dsimp only [wExact]
      rw [hvAdvectionCellSol_apply, exactCellAverage_hvAdvectionExactSol hL hp hper hcontDiff j T,
        hsum_cell_sol.tsum_sub hsum_cell_exact]
    let gCellDiff : ℤ → ℂ := fun m ↦
      hvFourierCoeff L hL w₀ m * simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j T -
        hvFourierCoeff L hL w₀ m *
          Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
          exactCellAverage h
            (fun x : ℝ ↦
              Complex.exp (Complex.I * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j
    have hgDiff_sum : Summable gCellDiff := hsum_cell_sol.sub hsum_cell_exact
    have hsplit : (∑ m ∈ s, gCellDiff m) + ∑' m : ↥(s : Set ℤ)ᶜ, gCellDiff m =
        ∑' m : ℤ, gCellDiff m :=
      hgDiff_sum.sum_add_tsum_compl
    have hgDiff_norm_sum : Summable (fun m : ℤ ↦ ‖gCellDiff m‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
        (htail_sum.congr fun m ↦ rfl)
      dsimp only [gCellDiff]
      have havg := norm_exactCellAverage_exp_le_one hh (2 * (m : ℝ) * Real.pi / L) j
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, norm_mul,
        norm_cexp_neg_I_mul_real lam (2 * (m : ℝ) * Real.pi / L) T, mul_one]
      have hb1 := hcell_amp_bd m
      have hb2 : ‖hvFourierCoeff L hL w₀ m‖ *
          ‖exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I *
            ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j‖ ≤
          ‖hvFourierCoeff L hL w₀ m‖ :=
        mul_le_of_le_one_right (norm_nonneg _) havg
      nlinarith [norm_nonneg (hvFourierCoeff L hL w₀ m)]
    rw [hdiff_eq]
    change ‖∑' m : ℤ, gCellDiff m‖ ≤ C * h ^ 4 + ε
    rw [← hsplit]
    have hhead : ‖∑ m ∈ s, gCellDiff m‖ ≤ C * h ^ 4 := by
      calc ‖∑ m ∈ s, gCellDiff m‖ ≤ ∑ m ∈ s, ‖gCellDiff m‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ s, ‖hvFourierCoeff L hL w₀ m‖ * (C5 m * h ^ 4) := by
          refine Finset.sum_le_sum fun m _ ↦ ?_
          dsimp only [gCellDiff]
          have heq :
              hvFourierCoeff L hL w₀ m *
                  simpleWaveCellSol lam h (2 * (m : ℝ) * Real.pi / L) j T -
                hvFourierCoeff L hL w₀ m *
                  Complex.exp (-Complex.I * lam * ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T) *
                  exactCellAverage h
                    (fun x : ℝ ↦ Complex.exp (Complex.I *
                      ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j =
                hvFourierCoeff L hL w₀ m *
                  (simpleWaveCellAmp lam h (2 * (m : ℝ) * Real.pi / L) T -
                    Complex.exp (-Complex.I * lam *
                      ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T)) *
                  exactCellAverage h
                    (fun x : ℝ ↦ Complex.exp (Complex.I *
                      ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j := by
            rw [simpleWaveCellSol_apply]
            ring
          have havg := norm_exactCellAverage_exp_le_one hh (2 * (m : ℝ) * Real.pi / L) j
          rw [heq, norm_mul, norm_mul]
          calc
            ‖hvFourierCoeff L hL w₀ m‖ *
                ‖simpleWaveCellAmp lam h (2 * (m : ℝ) * Real.pi / L) T -
                  Complex.exp (-Complex.I * lam *
                    ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * T)‖ *
                ‖exactCellAverage h
                  (fun x : ℝ ↦ Complex.exp (Complex.I *
                    ((2 * (m : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j‖
                ≤ ‖hvFourierCoeff L hL w₀ m‖ * (C5 m * h ^ 4) * 1 := by
                  refine mul_le_mul
                    (mul_le_mul_of_nonneg_left (hC5 m hh hhL).1 (norm_nonneg _)) havg
                    (norm_nonneg _) (mul_nonneg (norm_nonneg _) (mul_nonneg (hC5pos m).le
                      (by positivity)))
            _ = ‖hvFourierCoeff L hL w₀ m‖ * (C5 m * h ^ 4) := mul_one _
        _ = (∑ m ∈ s, ‖hvFourierCoeff L hL w₀ m‖ * C5 m) * h ^ 4 := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun m _ ↦ by ring
        _ ≤ C * h ^ 4 := by gcongr; exact le_max_right _ _
    have htail : ‖∑' m : ↥(s : Set ℤ)ᶜ, gCellDiff m‖ ≤ ε := by
      have hsub_norm : Summable (fun m : ↥(s : Set ℤ)ᶜ ↦ ‖gCellDiff m‖) :=
        (Finset.summable_compl_iff s).mpr hgDiff_norm_sum
      have hsub_bd : Summable (fun m : ↥(s : Set ℤ)ᶜ ↦
          (1 + C₃ + C₄ * |(m.1 : ℝ)| * L) * ‖hvFourierCoeff L hL w₀ m.1‖) :=
        (Finset.summable_compl_iff s).mpr htail_sum
      refine le_trans (norm_tsum_le_tsum_norm hsub_norm) ?_
      refine le_trans (hsub_norm.tsum_le_tsum (fun m ↦ ?_) hsub_bd) hs
      dsimp only [gCellDiff]
      have havg := norm_exactCellAverage_exp_le_one hh (2 * (m.1 : ℝ) * Real.pi / L) j
      refine le_trans (norm_sub_le _ _) ?_
      rw [norm_mul, norm_mul, norm_mul,
        norm_cexp_neg_I_mul_real lam (2 * (m.1 : ℝ) * Real.pi / L) T, mul_one]
      have hb1 := hcell_amp_bd m.1
      have hb2 : ‖hvFourierCoeff L hL w₀ m.1‖ *
          ‖exactCellAverage h (fun x : ℝ ↦ Complex.exp (Complex.I *
            ((2 * (m.1 : ℝ) * Real.pi / L : ℝ) : ℂ) * x)) j‖ ≤
          ‖hvFourierCoeff L hL w₀ m.1‖ :=
        mul_le_of_le_one_right (norm_nonneg _) havg
      nlinarith [norm_nonneg (hvFourierCoeff L hL w₀ m.1)]
    exact (norm_add_le _ _).trans (add_le_add hhead htail)

/-- Universal form of **Theorem 3.4 (`thm:anal_esc`)**: for every `N : ℕ` (`0 < N`), `h = L / N`,
and every `N`-periodic, `[0, T]`-continuous solution `(wNode, wCell)` of the semi-discrete HV ODE
(`eq:anal_adv_ode`) with exact initial data (`eq:anal_adv_ode_ic`) from an `L`-periodic `C^p`
(`p ≥ 3`) initial datum `w₀`, both nodal and cell-average errors at `t = T` are bounded by
`C h⁴ + ε` uniformly in `j : ℤ`. -/
theorem essential_fourth_order_accuracy_forall {L lam T : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hT : 0 ≤ T) {w₀ : ℝ → ℂ} {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L)
    (hcontDiff : ContDiff ℝ p w₀) {ε : ℝ} (hε : 0 < ε) :
    let wExact : ℝ → ℝ → ℂ := advectionExactSol lam w₀
    ∃ C > 0, ∀ (N : ℕ), 0 < N →
      let h : ℝ := L / (N : ℝ)
      ∀ (wNode wCell : ℤ → ℝ → ℂ),
        IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact wNode wCell →
        ∀ j : ℤ,
          ‖wNode j T - wExact (gridNode h j) T‖ ≤ C * h ^ 4 + ε ∧
          ‖wCell j T - exactCellAverage h (fun x ↦ wExact x T) j‖ ≤ C * h ^ 4 + ε := by
  intro wExact
  obtain ⟨_, _, C, hCpos, hC⟩ :=
    essential_fourth_order_accuracy hL hlam hT hp hper hcontDiff hε
  refine ⟨C, hCpos, fun N hN ↦ ?_⟩
  intro h wNode wCell hsol_on j
  have hhpos : 0 < h := div_pos hL (Nat.cast_pos.mpr hN)
  have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hhL : h ≤ L := div_le_self hL.le hNge1
  have hsol_hv := isSemiDiscreteAdvectionSol_hvAdvection hL hlam hhpos hp hper hcontDiff
  have hcont_hv := continuousOn_hvAdvection hL hlam hhpos hp hper hcontDiff
  obtain ⟨hic_ref, hbd_ref⟩ := hC hhpos hhL
  have hsol_ref : IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact
      (hvAdvectionNodeSol L lam h hL w₀) (hvAdvectionCellSol L lam h hL w₀) := by
    rw [isPeriodicSemiDiscreteAdvectionSolOn_iff]
    refine ⟨fun t _ ↦ ⟨hvAdvectionNodeSol_periodic hL hN w₀ t,
        hvAdvectionCellSol_periodic hL hN w₀ t⟩,
      fun k ↦ ⟨(hcont_hv k).1.mono Set.Icc_subset_Ici_self,
        (hcont_hv k).2.mono Set.Icc_subset_Ici_self⟩,
      fun k t ht ↦ hsol_hv.2 k t ht.1, hic_ref⟩
  have heq := eq_of_isPeriodicSemiDiscreteAdvectionSolOn hN hsol_on hsol_ref T
    (Set.right_mem_Icc.mpr hT) j
  rw [heq.1, heq.2]
  exact hbd_ref j

private lemma mesh_fourth_power_bound {L C ε₀ : ℝ} (hL : 0 < L) (hC : 0 < C) (hε₀ : 0 < ε₀)
    {N : ℕ} (hN : max 1 ((2 * C / ε₀) ^ ((1 : ℝ) / 4) * L) < (N : ℝ)) :
    let h : ℝ := L / (N : ℝ)
    0 < h ∧ h ≤ L ∧ C * h ^ 4 ≤ ε₀ / 2 := by
  intro h
  have hN1 : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have hhpos : 0 < h := div_pos hL hNpos
  have hhL : h ≤ L := div_le_self hL.le hN1.le
  refine ⟨hhpos, hhL, ?_⟩
  have hNpow : (2 * C / ε₀) ^ ((1 : ℝ) / 4) * L < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hN
  have hdiv : L / (N : ℝ) < ((2 * C / ε₀) ^ ((1 : ℝ) / 4))⁻¹ := by
    have hrpos : 0 < (2 * C / ε₀) ^ ((1 : ℝ) / 4) := Real.rpow_pos_of_pos (by positivity) _
    rw [div_lt_iff₀ hNpos, inv_mul_eq_div, lt_div_iff₀ hrpos]
    linarith
  have h4 : h ^ 4 ≤ (((2 * C / ε₀) ^ ((1 : ℝ) / 4))⁻¹) ^ 4 :=
    pow_le_pow_left₀ hhpos.le hdiv.le 4
  have hpow4 : (((2 * C / ε₀) ^ ((1 : ℝ) / 4))⁻¹) ^ 4 = ε₀ / (2 * C) := by
    rw [inv_pow, ← Real.rpow_natCast ((2 * C / ε₀) ^ ((1 : ℝ) / 4)) 4,
      ← Real.rpow_mul (by positivity)]
    norm_num
  rw [hpow4] at h4
  calc
    C * h ^ 4 ≤ C * (ε₀ / (2 * C)) := mul_le_mul_of_nonneg_left h4 hC.le
    _ = ε₀ / 2 := by field_simp [hC.ne']

/-- **Theorem 3.5 (`thm:anal_conv`)**: Uniform convergence of the semi-discrete 1D HV scheme for
`L`-periodic `C^p` initial data (`p ≥ 3`). For every `ε₀ > 0`, there exists `N₀ : ℝ` (`N₀ > 0`)
such that for every cell count `N : ℕ` with `N₀ < (N : ℝ)` and uniform cell size `h = L / N`,
both `‖w_j(T) - w⋆(x_j, T)‖ ≤ ε₀` and
`‖w̄_{j+1/2}(T) - (1/h) ∫_{x_j}^{x_{j+1}} w⋆(x, T) dx‖ ≤ ε₀` hold uniformly for all `j : ℤ`. -/
theorem hv_advection_uniform_convergence {L lam T : ℝ} (hL : 0 < L) (hlam : 0 < lam) (hT : 0 ≤ T)
    {w₀ : ℝ → ℂ} {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L)
    (hcontDiff : ContDiff ℝ p w₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let wExact : ℝ → ℝ → ℂ := advectionExactSol lam w₀
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ (N : ℕ), N₀ < (N : ℝ) →
      let h : ℝ := L / (N : ℝ)
      ∀ j : ℤ,
        ‖hvAdvectionNodeSol L lam h hL w₀ j T - wExact (gridNode h j) T‖ ≤ ε₀ ∧
        ‖hvAdvectionCellSol L lam h hL w₀ j T -
          exactCellAverage h (fun x ↦ wExact x T) j‖ ≤ ε₀ := by
  intro wExact
  obtain ⟨_, _, C, hCpos, hC⟩ :=
    essential_fourth_order_accuracy hL hlam hT hp hper hcontDiff (half_pos hε₀)
  refine ⟨max 1 ((2 * C / ε₀) ^ ((1 : ℝ) / 4) * L), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun N hN ↦ ?_⟩
  intro h j
  obtain ⟨hhpos, hhL, hbound⟩ := mesh_fourth_power_bound hL hCpos hε₀ hN
  rcases (hC hhpos hhL).2 j with ⟨hn, hc⟩
  exact ⟨hn.trans (by linarith), hc.trans (by linarith)⟩

/-- Universal form of **Theorem 3.5 (`thm:anal_conv`)**: for every `ε₀ > 0`, there exists `N₀ > 0`
such that for every `N : ℕ` with `N₀ < (N : ℝ)`, `h = L / N`, and every `N`-periodic,
`[0, T]`-continuous solution `(wNode, wCell)` of the semi-discrete HV ODE (`eq:anal_adv_ode`) with
exact initial data (`eq:anal_adv_ode_ic`) from `L`-periodic `C^p` (`p ≥ 3`) initial datum `w₀`,
both nodal and cell-average errors at `t = T` are bounded by `ε₀` uniformly in `j : ℤ`. -/
theorem hv_advection_uniform_convergence_forall {L lam T : ℝ} (hL : 0 < L) (hlam : 0 < lam)
    (hT : 0 ≤ T) {w₀ : ℝ → ℂ} {p : ℕ} (hp : 3 ≤ p) (hper : Function.Periodic w₀ L)
    (hcontDiff : ContDiff ℝ p w₀) {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    let wExact : ℝ → ℝ → ℂ := advectionExactSol lam w₀
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ (N : ℕ), N₀ < (N : ℝ) →
      let h : ℝ := L / (N : ℝ)
      ∀ (wNode wCell : ℤ → ℝ → ℂ),
        IsPeriodicSemiDiscreteAdvectionSolOn lam h T N wExact wNode wCell →
        ∀ j : ℤ,
          ‖wNode j T - wExact (gridNode h j) T‖ ≤ ε₀ ∧
          ‖wCell j T - exactCellAverage h (fun x ↦ wExact x T) j‖ ≤ ε₀ := by
  intro wExact
  obtain ⟨C, hCpos, hC⟩ :=
    essential_fourth_order_accuracy_forall hL hlam hT hp hper hcontDiff (half_pos hε₀)
  refine ⟨max 1 ((2 * C / ε₀) ^ ((1 : ℝ) / 4) * L), lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    fun N hN ↦ ?_⟩
  intro h wNode wCell hsol_on j
  have hNpos : 0 < N := Nat.cast_pos.mp ((lt_of_lt_of_le zero_lt_one (le_max_left _ _)).trans hN)
  obtain ⟨_, _, hbound⟩ := mesh_fourth_power_bound hL hCpos hε₀ hN
  rcases hC N hNpos wNode wCell hsol_on j with ⟨hn, hc⟩
  exact ⟨hn.trans (by linarith), hc.trans (by linarith)⟩

/-- Non-vacuity witness: the smooth `2π`-periodic initial datum `w₀(x) = cos x` on `[0, 2π]` with
`λ = 1` and `T = 1` satisfies all regularity and periodicity assumptions, and the Fourier-series
semi-discrete solutions `hvAdvectionNodeSol`, `hvAdvectionCellSol` satisfy all hypotheses of
`essential_fourth_order_accuracy_forall` and `hv_advection_uniform_convergence_forall` for every
`N ≥ 1`. -/
theorem nonvacuity_cos_advection_hypotheses :
    let L : ℝ := 2 * Real.pi
    let lam : ℝ := 1
    let T : ℝ := 1
    let w₀ : ℝ → ℂ := fun x ↦ Complex.cos x
    ∃ hL : 0 < L, 0 < lam ∧ 0 ≤ T ∧ Function.Periodic w₀ L ∧ ContDiff ℝ 3 w₀ ∧
      ∀ (N : ℕ), 0 < N →
        let h : ℝ := L / (N : ℝ)
        IsPeriodicSemiDiscreteAdvectionSolOn lam h T N (advectionExactSol lam w₀)
          (hvAdvectionNodeSol L lam h hL w₀) (hvAdvectionCellSol L lam h hL w₀) := by
  intro L lam T w₀
  have hL : 0 < L := by positivity
  have hlam : 0 < lam := by norm_num
  have hT : 0 ≤ T := by norm_num
  have hper : Function.Periodic w₀ L := fun x ↦ by
    simp only [w₀, L, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact Complex.cos_add_two_pi (x : ℂ)
  have hcontDiff : ContDiff ℝ 3 w₀ :=
    (Complex.contDiff_cos.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff
  refine ⟨hL, hlam, hT, hper, hcontDiff, fun N hN ↦ ?_⟩
  intro h
  have hhpos : 0 < h := div_pos hL (Nat.cast_pos.mpr hN)
  have hsol := isSemiDiscreteAdvectionSol_hvAdvection hL hlam hhpos (le_refl 3) hper hcontDiff
  have hcont := continuousOn_hvAdvection hL hlam hhpos (le_refl 3) hper hcontDiff
  rw [isPeriodicSemiDiscreteAdvectionSolOn_iff]
  refine ⟨fun t _ ↦ ⟨hvAdvectionNodeSol_periodic hL hN w₀ t,
      hvAdvectionCellSol_periodic hL hN w₀ t⟩,
    fun j ↦ ⟨(hcont j).1.mono Set.Icc_subset_Ici_self,
      (hcont j).2.mono Set.Icc_subset_Ici_self⟩,
    fun j t ht ↦ hsol.2 j t ht.1,
    fun j ↦ ?_⟩
  simpa [advectionExactSol_zero] using hsol.1 j

end EssentialOrderAndConvergence

end Papers.arxiv_2308_10357
