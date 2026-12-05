module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. S. C. Prentice, "Stability analysis of
   an implicit and explicit numerical method for Volterra integro-differential equations with
   kernel K(x,y(t),t)", arXiv:2306.12600, https://arxiv.org/abs/2306.12600, DOI:
   https://doi.org/10.15388/LMR.2025.44494. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.RootFinding.JetAsymptotics
public import PaperLib.NumericalAnalysis.RootFinding.TwoPoint
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Order.Filter.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval
public import Mathlib.Topology.Defs.Filter
public import Papers.arxiv_2306_12600.AlgorithmCore
public import Papers.arxiv_2306_12600.CompanionSystems
public import Papers.arxiv_2306_12600.SystemSolvers

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Volterra IDE Iterative Step Solvers (Appendix B) and Unified Algorithm Re-Exports

Formalization of Appendix B of J. S. C. Prentice, *"Stability analysis of an implicit and explicit
numerical method for Volterra integro-differential equations with kernel $K(x, y(t), t)$"*
(`arXiv:2306.12600`), together with public re-exports of
`Papers.arxiv_2306_12600.AlgorithmCore`, `Papers.arxiv_2306_12600.CompanionSystems`, and
`Papers.arxiv_2306_12600.SystemSolvers`, under standard Lean axioms:

- **Newton and Chebyshev–Halley implicit step solvers (Appendix B)**: `implicitStepResidual`,
  exact first- and second-derivative formulas (`deriv_implicitStepResidual_eq`,
  `iteratedDeriv_two_implicitStepResidual_eq`) for all $i \ge 0$, `newtonImplicitStep` via
  `NumericalAnalysis.newtonStep`, `chebyshevStep1D`, `chebyshevImplicitStep`, quadratic and cubic
  error bounds, full iterative convergence (`newtonImplicitIter_quadratic_convergence`,
  `chebyshevImplicitIter_cubic_convergence`), `NumericalAnalysis.HasConvergenceOrderAt` theorems,
  and non-vacuity witnesses `appendixB_nonlinear_witness` and `appendixB_nontrivial_init_witness`.
-/

public section

open Filter PaperLib Set
open scoped Topology

namespace Papers.arxiv_2306_12600

/-! ### Appendix B: Newton and Third-Order Chebyshev–Halley Solvers -/

section Section4AppendixB

/-- Scalar implicit-step residual `F(u)` for solving the `(i + 1)`-st implicit Volterra step. -/
noncomputable def implicitStepResidual (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  u - y i - h * f (gridNode x₀ h (i + 1)) u - (h ^ 2 / 2) *
    trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1)) (Function.update y (i + 1) u)

theorem implicitStepResidual_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    implicitStepResidual f K x₀ h y i u = u - y i - h * f (gridNode x₀ h (i + 1)) u -
      (h ^ 2 / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1))
        (Function.update y (i + 1) u) := by rfl

@[simp, grind =]
theorem implicitStepResidual_apply (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    implicitStepResidual f K x₀ h y i u = u - y i - h * f (gridNode x₀ h (i + 1)) u -
      (h ^ 2 / 2) * trapeziumKernelSum K x₀ h (i + 1) (gridNode x₀ h (i + 1))
        (Function.update y (i + 1) u) := by rfl

/-- Isolation of the `u`-dependent kernel term in `implicitStepResidual` for all `i : ℕ`. -/
theorem implicitStepResidual_eq_sub_kernel (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    implicitStepResidual f K x₀ h y i u = u - y i - h * f (gridNode x₀ h (i + 1)) u -
      (h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i (gridNode x₀ h (i + 1)) y +
        K (gridNode x₀ h (i + 1)) (y i) (gridNode x₀ h i)) -
      (h ^ 2 / 2) * K (gridNode x₀ h (i + 1)) u (gridNode x₀ h (i + 1)) := by
  rw [implicitStepResidual_def, trapeziumKernelSum_update_succ]; ring

/-- `u` is a root of `implicitStepResidual` iff `Function.update y (i + 1) u` satisfies step `i`. -/
theorem implicitStepResidual_eq_zero_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    implicitStepResidual f K x₀ h y i u = 0 ↔
      IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) u) i := by
  rw [implicitStepResidual_def, isImplicitVolterraStep_iff, Function.update_self,
    Function.update_of_ne (by omega : i ≠ i + 1) u y]
  constructor <;> intro heq <;> linarith

/-- Evaluating `implicitStepResidual` at `y (i + 1)` gives `0` iff `y` satisfies step `i`. -/
theorem implicitStepResidual_self_eq_zero_iff (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) :
    implicitStepResidual f K x₀ h y i (y (i + 1)) = 0 ↔ IsImplicitVolterraStep f K x₀ h y i := by
  simpa [Function.update_eq_self] using implicitStepResidual_eq_zero_iff f K x₀ h y i (y (i + 1))

private lemma implicitStepResidual_eq_sub_kernel_fun (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ)
    (x₀ h : ℝ) (y : ℕ → ℝ) (i : ℕ) :
    implicitStepResidual f K x₀ h y i = fun v ↦ v - y i -
      h * f (gridNode x₀ h (i + 1)) v - (h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i
      (gridNode x₀ h (i + 1)) y + K (gridNode x₀ h (i + 1)) (y i) (gridNode x₀ h i)) -
      (h ^ 2 / 2) * K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1)) :=
  funext (implicitStepResidual_eq_sub_kernel f K x₀ h y i)

/-- Exact first-derivative identity for `implicitStepResidual` (`i ≥ 0`):
`F'(u) = 1 - h * f_y - (h ^ 2 / 2) * K_y`. -/
theorem hasDerivAt_implicitStepResidual {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h f_y K_y u : ℝ} (y : ℕ → ℝ) (i : ℕ)
    (hf : HasDerivAt (f (gridNode x₀ h (i + 1))) f_y u)
    (hK : HasDerivAt (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) K_y u) :
    HasDerivAt (implicitStepResidual f K x₀ h y i) (1 - h * f_y - (h ^ 2 / 2) * K_y) u := by
  rw [implicitStepResidual_eq_sub_kernel_fun]
  have h1 := (hasDerivAt_id u).sub_const (y i)
  have h3 := hasDerivAt_const u ((h ^ 2 / 2) * (trapeziumKernelSum K x₀ h i
    (gridNode x₀ h (i + 1)) y + K (gridNode x₀ h (i + 1)) (y i) (gridNode x₀ h i)))
  convert (((h1.sub (hf.const_mul h)).sub h3).sub (hK.const_mul (h ^ 2 / 2))) using 1
  · ext v; simp [sub_eq_add_neg]
  · ring

/-- Derivative formula for `deriv (implicitStepResidual ...)`. -/
theorem deriv_implicitStepResidual_eq {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h u : ℝ} (y : ℕ → ℝ) (i : ℕ)
    (hf : DifferentiableAt ℝ (f (gridNode x₀ h (i + 1))) u)
    (hK : DifferentiableAt ℝ (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) u) :
    deriv (implicitStepResidual f K x₀ h y i) u = 1 - h * deriv (f (gridNode x₀ h (i + 1))) u -
      (h ^ 2 / 2) * deriv (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) u :=
  (hasDerivAt_implicitStepResidual y i hf.hasDerivAt hK.hasDerivAt).deriv

/-- Exact second-derivative identity for `implicitStepResidual` (`i ≥ 0`):
`F''(u) = -h * f_yy - (h ^ 2 / 2) * K_yy`. -/
theorem iteratedDeriv_two_implicitStepResidual_eq {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h u : ℝ} (y : ℕ → ℝ) (i : ℕ)
    (hf : ContDiffAt ℝ 2 (f (gridNode x₀ h (i + 1))) u)
    (hK : ContDiffAt ℝ 2 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) u) :
    iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) u =
      -h * deriv (deriv (f (gridNode x₀ h (i + 1)))) u -
        (h ^ 2 / 2) *
          deriv (deriv (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1)))) u := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  obtain ⟨U, hU, hfU⟩ := hf.contDiffOn le_rfl (by simp)
  obtain ⟨V, hV, hKV⟩ := hK.contDiffOn le_rfl (by simp)
  obtain ⟨r₁, hr₁, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hU
  obtain ⟨r₂, hr₂, hr₂_sub⟩ := Metric.mem_nhds_iff.mp hV
  have hev : deriv (implicitStepResidual f K x₀ h y i) =ᶠ[𝓝 u] fun v ↦
      1 - h * deriv (f (gridNode x₀ h (i + 1))) v -
        (h ^ 2 / 2) * deriv (fun w ↦ K (gridNode x₀ h (i + 1)) w (gridNode x₀ h (i + 1))) v := by
    filter_upwards [Metric.ball_mem_nhds u (lt_min hr₁ hr₂)] with v hv
    have hfv : DifferentiableAt ℝ (f (gridNode x₀ h (i + 1))) v :=
      ((hfU.mono hr₁_sub).contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (min_le_left _ _) hv))).differentiableAt (by norm_num)
    have hKv : DifferentiableAt ℝ
        (fun w ↦ K (gridNode x₀ h (i + 1)) w (gridNode x₀ h (i + 1))) v :=
      ((hKV.mono hr₂_sub).contDiffAt (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (min_le_right _ _) hv))).differentiableAt (by norm_num)
    exact deriv_implicitStepResidual_eq y i hfv hKv
  rw [hev.deriv_eq]
  have hdf : DifferentiableAt ℝ (deriv (f (gridNode x₀ h (i + 1)))) u :=
    (hf.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hdK : DifferentiableAt ℝ
      (deriv (fun w ↦ K (gridNode x₀ h (i + 1)) w (gridNode x₀ h (i + 1)))) u :=
    (hK.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hcomb : HasDerivAt (fun v ↦ 1 - h * deriv (f (gridNode x₀ h (i + 1))) v -
      (h ^ 2 / 2) * deriv (fun w ↦ K (gridNode x₀ h (i + 1)) w (gridNode x₀ h (i + 1))) v)
      (-h * deriv (deriv (f (gridNode x₀ h (i + 1)))) u - (h ^ 2 / 2) *
        deriv (deriv (fun w ↦ K (gridNode x₀ h (i + 1)) w (gridNode x₀ h (i + 1)))) u) u := by
    convert (((hasDerivAt_const u (1 : ℝ)).sub (hdf.hasDerivAt.const_mul h)).sub
      (hdK.hasDerivAt.const_mul (h ^ 2 / 2))) using 1
    ring
  exact hcomb.deriv

/-- `ContDiffOn` inheritance for `implicitStepResidual`. -/
theorem contDiffOn_implicitStepResidual {n : ℕ} {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} (y : ℕ → ℝ) (i : ℕ) {s : Set ℝ}
    (hf : ContDiffOn ℝ n (f (gridNode x₀ h (i + 1))) s)
    (hK : ContDiffOn ℝ n (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) s) :
    ContDiffOn ℝ n (implicitStepResidual f K x₀ h y i) s := by
  rw [implicitStepResidual_eq_sub_kernel_fun]
  exact (((contDiffOn_id.sub contDiffOn_const).sub (hf.const_smul h)).sub
    contDiffOn_const).sub (hK.const_smul (h ^ 2 / 2))

private lemma contDiffAt_implicitStepResidual {n : ℕ} {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h u : ℝ} (y : ℕ → ℝ) (i : ℕ)
    (hf : ContDiffAt ℝ n (f (gridNode x₀ h (i + 1))) u)
    (hK : ContDiffAt ℝ n (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) u) :
    ContDiffAt ℝ n (implicitStepResidual f K x₀ h y i) u := by
  rw [implicitStepResidual_eq_sub_kernel_fun]
  exact (((contDiffAt_id.sub contDiffAt_const).sub (hf.const_smul h)).sub
    contDiffAt_const).sub (hK.const_smul (h ^ 2 / 2))

/-- Single scalar third-order Chebyshev–Halley step. -/
noncomputable def chebyshevStep1D (F : ℝ → ℝ) (u : ℝ) : ℝ :=
  u - F u / deriv F u - (F u) ^ 2 * iteratedDeriv 2 F u / (2 * (deriv F u) ^ 3)

theorem chebyshevStep1D_def (F : ℝ → ℝ) (u : ℝ) : chebyshevStep1D F u =
    u - F u / deriv F u - (F u) ^ 2 * iteratedDeriv 2 F u / (2 * (deriv F u) ^ 3) := by rfl

/-- Newton step for solving the `(i + 1)`-st implicit Volterra step equation via
`NumericalAnalysis.newtonStep`. -/
noncomputable def newtonImplicitStep (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  NumericalAnalysis.newtonStep (implicitStepResidual f K x₀ h y i) u

theorem newtonImplicitStep_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    newtonImplicitStep f K x₀ h y i u =
      NumericalAnalysis.newtonStep (implicitStepResidual f K x₀ h y i) u := by rfl

theorem newtonImplicitStep_eq_sub (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    newtonImplicitStep f K x₀ h y i u =
      u - implicitStepResidual f K x₀ h y i u /
        deriv (implicitStepResidual f K x₀ h y i) u := by
  rw [newtonImplicitStep_def, NumericalAnalysis.newtonStep_def]

/-- Third-order Chebyshev–Halley step for solving the `(i + 1)`-st implicit step equation. -/
noncomputable def chebyshevImplicitStep (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  chebyshevStep1D (implicitStepResidual f K x₀ h y i) u

theorem chebyshevImplicitStep_def (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    chebyshevImplicitStep f K x₀ h y i u =
      chebyshevStep1D (implicitStepResidual f K x₀ h y i) u := by rfl

theorem chebyshevImplicitStep_eq_sub (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) (u : ℝ) :
    chebyshevImplicitStep f K x₀ h y i u = newtonImplicitStep f K x₀ h y i u -
      (implicitStepResidual f K x₀ h y i u) ^ 2 *
        iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) u /
        (2 * (deriv (implicitStepResidual f K x₀ h y i) u) ^ 3) := by
  rw [chebyshevImplicitStep_def, chebyshevStep1D_def, newtonImplicitStep_eq_sub]

/-- Newton iteration starting from `yᵢ` for solving the `(i + 1)`-st implicit step. -/
noncomputable def newtonImplicitIter (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => y i
  | k + 1 => newtonImplicitStep f K x₀ h y i (newtonImplicitIter f K x₀ h y i k)

@[simp] theorem newtonImplicitIter_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) : newtonImplicitIter f K x₀ h y i 0 = y i := by rfl

theorem newtonImplicitIter_succ (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i k : ℕ) : newtonImplicitIter f K x₀ h y i (k + 1) =
      newtonImplicitStep f K x₀ h y i (newtonImplicitIter f K x₀ h y i k) := by rfl

/-- Third-order Chebyshev–Halley iteration starting from `yᵢ` for solving step `i`. -/
noncomputable def chebyshevImplicitIter (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) : ℕ → ℝ
  | 0 => y i
  | k + 1 => chebyshevImplicitStep f K x₀ h y i (chebyshevImplicitIter f K x₀ h y i k)

@[simp] theorem chebyshevImplicitIter_zero (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i : ℕ) : chebyshevImplicitIter f K x₀ h y i 0 = y i := by rfl

theorem chebyshevImplicitIter_succ (f : ℝ → ℝ → ℝ) (K : ℝ → ℝ → ℝ → ℝ) (x₀ h : ℝ)
    (y : ℕ → ℝ) (i k : ℕ) : chebyshevImplicitIter f K x₀ h y i (k + 1) =
      chebyshevImplicitStep f K x₀ h y i (chebyshevImplicitIter f K x₀ h y i k) := by rfl

private lemma taylorWithinEval_one_uIcc {F : ℝ → ℝ} {u x : ℝ} (hne : u ≠ x)
    (hF : ContDiffAt ℝ 1 F u) :
    taylorWithinEval F 1 (Set.uIcc u x) u x = F u + (x - u) * deriv F u := by
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : iteratedDerivWithin 1 F (Set.uIcc u x) u = deriv F u := by
    rw [← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hne) hF left_mem_uIcc
  simp [h1, Nat.factorial]

private lemma taylorWithinEval_two_uIcc {F : ℝ → ℝ} {u x : ℝ} (hne : u ≠ x)
    (hF : ContDiffAt ℝ 2 F u) :
    taylorWithinEval F 2 (Set.uIcc u x) u x =
      F u + (x - u) * deriv F u + ((x - u) ^ 2 / 2) * iteratedDeriv 2 F u := by
  have hu := uniqueDiffOn_uIcc hne
  rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h1 : iteratedDerivWithin 1 F (Set.uIcc u x) u = deriv F u := by
    rw [← iteratedDeriv_one]
    exact iteratedDerivWithin_eq_iteratedDeriv hu (hF.of_le (by norm_num)) left_mem_uIcc
  have h2 : iteratedDerivWithin 2 F (Set.uIcc u x) u = iteratedDeriv 2 F u :=
    iteratedDerivWithin_eq_iteratedDeriv hu hF left_mem_uIcc
  simp only [h1, h2, Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two, Nat.cast_one,
    Nat.cast_ofNat, inv_one, pow_zero, pow_one, one_mul, mul_one, smul_eq_mul,
    iteratedDerivWithin_zero]; ring

/-- **Quadratic error bound for 1D Newton's method** (`NumericalAnalysis.newtonStep`) on an open
convex set `s`. -/
theorem abs_newtonStep_sub_le {F : ℝ → ℝ} {s : Set ℝ} {u uStar M₂ : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hF : ContDiffOn ℝ 2 F s)
    (hu : u ∈ s) (huStar : uStar ∈ s) (hroot : F uStar = 0)
    (hderiv : deriv F u ≠ 0)
    (hM₂ : ∀ t ∈ Set.uIcc u uStar, |iteratedDeriv 2 F t| ≤ M₂) :
    |NumericalAnalysis.newtonStep F u - uStar| ≤ (M₂ / (2 * |deriv F u|)) * |u - uStar| ^ 2 := by
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ u left_mem_uIcc)
  rcases eq_or_ne u uStar with rfl | hne
  · simp [hroot]
  · obtain ⟨ξ, hξ, hrem⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
      (hF.mono (hs_conv.ordConnected.uIcc_subset hu huStar) : ContDiffOn ℝ (1 + 1 : ℕ) F _)
    rw [taylorWithinEval_one_uIcc hne ((hF.contDiffAt (hs_open.mem_nhds hu)).of_le (by norm_num)),
      hroot] at hrem
    have hrem' : deriv F u * (u - uStar) - F u = iteratedDeriv 2 F ξ * (u - uStar) ^ 2 / 2 := by
      rw [show ((Nat.factorial (1 + 1)) : ℝ) = 2 by norm_num [Nat.factorial]] at hrem
      linarith [show (uStar - u) ^ 2 = (u - uStar) ^ 2 by ring]
    have hstep : NumericalAnalysis.newtonStep F u - uStar =
        (deriv F u * (u - uStar) - F u) / deriv F u := by
      rw [NumericalAnalysis.newtonStep_def]; field_simp; ring
    rw [hstep, hrem', abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_mul, abs_pow]
    calc |iteratedDeriv 2 F ξ| * |u - uStar| ^ 2 / 2 / |deriv F u|
        = (|iteratedDeriv 2 F ξ| / (2 * |deriv F u|)) * |u - uStar| ^ 2 := by ring
      _ ≤ (M₂ / (2 * |deriv F u|)) * |u - uStar| ^ 2 := by
          gcongr; exact hM₂ ξ (Ioo_subset_Icc_self hξ)

/-- **Quadratic error bound for `newtonImplicitStep`** when `f(x_{i+1}, ·)` and
`K(x_{i+1}, ·, x_{i+1})` are `C^2` on `s`. -/
theorem abs_newtonImplicitStep_sub_le {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {s : Set ℝ} {u uStar M₂ : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hf : ContDiffOn ℝ 2 (f (gridNode x₀ h (i + 1))) s)
    (hK : ContDiffOn ℝ 2 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) s)
    (hu : u ∈ s) (huStar : uStar ∈ s)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hderiv : deriv (implicitStepResidual f K x₀ h y i) u ≠ 0)
    (hM₂ : ∀ t ∈ Set.uIcc u uStar,
      |iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t| ≤ M₂) :
    |newtonImplicitStep f K x₀ h y i u - uStar| ≤
      (M₂ / (2 * |deriv (implicitStepResidual f K x₀ h y i) u|)) * |u - uStar| ^ 2 :=
  abs_newtonStep_sub_le hs_open hs_conv (contDiffOn_implicitStepResidual y i hf hK)
    hu huStar ((implicitStepResidual_eq_zero_iff f K x₀ h y i uStar).mpr hroot) hderiv hM₂

/-- Compact-interval existential-constant form of the quadratic Newton error bound. -/
theorem exists_quadratic_bound_newtonImplicitStep {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {a b uStar : ℝ} (m : ℝ) {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hab_sub : Set.Icc a b ⊆ s)
    (hf : ContDiffOn ℝ 2 (f (gridNode x₀ h (i + 1))) s)
    (hK : ContDiffOn ℝ 2 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) s)
    (huStar : uStar ∈ Set.Icc a b)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hm_pos : 0 < m)
    (hm : ∀ u ∈ Set.Icc a b, m ≤ |deriv (implicitStepResidual f K x₀ h y i) u|) :
    ∃ C₂ : ℝ, 0 ≤ C₂ ∧ ∀ u ∈ Set.Icc a b,
      |newtonImplicitStep f K x₀ h y i u - uStar| ≤ C₂ * |u - uStar| ^ 2 := by
  have hF := contDiffOn_implicitStepResidual y i hf hK
  have hcont2 : ContinuousOn (iteratedDeriv 2 (implicitStepResidual f K x₀ h y i)) s :=
    (hF.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hs_open.uniqueDiffOn).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen hs_open hx).symm
  obtain ⟨t₀, _, ht₀⟩ := isCompact_Icc.exists_isMaxOn ⟨uStar, huStar⟩ (hcont2.mono hab_sub).abs
  refine ⟨|iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t₀| / (2 * m),
    by positivity, fun u hu ↦ ?_⟩
  have hdu : deriv (implicitStepResidual f K x₀ h y i) u ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hm_pos (hm u hu))
  refine (abs_newtonImplicitStep_sub_le hs_open hs_conv hf hK (hab_sub hu) (hab_sub huStar) hroot
    hdu fun t ht ↦ ht₀ (uIcc_subset_Icc hu huStar ht)).trans ?_
  gcongr; exact hm u hu

/-- **Cubic error bound for 1D third-order Chebyshev–Halley iteration** on an open convex set
`s`. -/
theorem abs_chebyshevStep1D_sub_le {F : ℝ → ℝ} {s : Set ℝ} {u uStar M₁ M₂ M₃ : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hF : ContDiffOn ℝ 3 F s)
    (hu : u ∈ s) (huStar : uStar ∈ s) (hroot : F uStar = 0)
    (hderiv : deriv F u ≠ 0)
    (hM₁ : ∀ t ∈ Set.uIcc u uStar, |deriv F t| ≤ M₁)
    (hM₂ : ∀ t ∈ Set.uIcc u uStar, |iteratedDeriv 2 F t| ≤ M₂)
    (hM₃ : ∀ t ∈ Set.uIcc u uStar, |iteratedDeriv 3 F t| ≤ M₃) :
    |chebyshevStep1D F u - uStar| ≤
      (M₃ / (6 * |deriv F u|) + M₁ * M₂ ^ 2 / (2 * |deriv F u| ^ 3)) * |u - uStar| ^ 3 := by
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁ u left_mem_uIcc)
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂ u left_mem_uIcc)
  have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃ u left_mem_uIcc)
  have hd_pos : 0 < |deriv F u| := abs_pos.mpr hderiv
  rcases eq_or_ne u uStar with rfl | hne
  · simp [chebyshevStep1D_def, hroot]
  · have hF3_seg : ContDiffOn ℝ (2 + 1 : ℕ) F (Set.uIcc u uStar) :=
      hF.mono (hs_conv.ordConnected.uIcc_subset hu huStar)
    obtain ⟨η, hη, hrem0⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 0) hne
      (hF3_seg.of_le (by norm_num))
    obtain ⟨ζ, hζ, hrem1⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hne
      (hF3_seg.of_le (by norm_num))
    obtain ⟨ξ, hξ, hrem2⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 2) hne hF3_seg
    have hcd2 : ContDiffAt ℝ 2 F u := (hF.contDiffAt (hs_open.mem_nhds hu)).of_le (by norm_num)
    rw [taylor_within_zero_eval, hroot] at hrem0
    rw [taylorWithinEval_one_uIcc hne (hcd2.of_le (by norm_num)), hroot] at hrem1
    rw [taylorWithinEval_two_uIcc hne hcd2, hroot] at hrem2
    have hFu : F u = deriv F η * (u - uStar) := by
      simp only [zero_add, iteratedDeriv_one, pow_one, Nat.factorial_one, Nat.cast_one,
        div_one] at hrem0; linarith
    have hlin : deriv F u * (u - uStar) - F u = iteratedDeriv 2 F ζ * (u - uStar) ^ 2 / 2 := by
      rw [show ((Nat.factorial (1 + 1)) : ℝ) = 2 by norm_num [Nat.factorial]] at hrem1
      linarith [show (uStar - u) ^ 2 = (u - uStar) ^ 2 by ring]
    have h3 : iteratedDeriv 3 F ξ * (u - uStar) ^ 3 =
        -6 * (deriv F u * (u - uStar) - F u) + 3 * iteratedDeriv 2 F u * (u - uStar) ^ 2 := by
      rw [show ((Nat.factorial (2 + 1)) : ℝ) = 6 by norm_num [Nat.factorial]] at hrem2
      linarith [show (uStar - u) ^ 2 = (u - uStar) ^ 2 by ring,
        show (uStar - u) ^ 3 = -(u - uStar) ^ 3 by ring]
    have hsplit : chebyshevStep1D F u - uStar =
        -(iteratedDeriv 3 F ξ * (u - uStar) ^ 3) / (6 * deriv F u) +
          iteratedDeriv 2 F u * ((deriv F u * (u - uStar) - F u) *
            (deriv F u * (u - uStar) + F u)) / (2 * (deriv F u) ^ 3) := by
      rw [chebyshevStep1D_def]; field_simp
      rw [show -(deriv F u ^ 2 * 2 * iteratedDeriv 3 F ξ * (u - uStar) ^ 3) =
        -(2 * deriv F u ^ 2 * (iteratedDeriv 3 F ξ * (u - uStar) ^ 3)) by ring, h3]; ring
    have hF_sum : |deriv F u * (u - uStar) + F u| ≤ 2 * M₁ * |u - uStar| := by
      rw [hFu, show deriv F u * (u - uStar) + deriv F η * (u - uStar) =
        (deriv F u + deriv F η) * (u - uStar) by ring, abs_mul]
      calc |deriv F u + deriv F η| * |u - uStar|
          ≤ (|deriv F u| + |deriv F η|) * |u - uStar| := by gcongr; exact abs_add_le _ _
        _ ≤ (M₁ + M₁) * |u - uStar| := by
            gcongr <;> [exact hM₁ u left_mem_uIcc; exact hM₁ η (Ioo_subset_Icc_self hη)]
        _ = 2 * M₁ * |u - uStar| := by ring
    have hF_diff : |deriv F u * (u - uStar) - F u| ≤ (M₂ / 2) * |u - uStar| ^ 2 := by
      rw [hlin, abs_div, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |iteratedDeriv 2 F ζ| * |u - uStar| ^ 2 / 2 ≤ M₂ * |u - uStar| ^ 2 / 2 := by
              gcongr; exact hM₂ ζ (Ioo_subset_Icc_self hζ)
        _ = (M₂ / 2) * |u - uStar| ^ 2 := by ring
    have hterm1 : |-(iteratedDeriv 3 F ξ * (u - uStar) ^ 3) / (6 * deriv F u)| ≤
        (M₃ / (6 * |deriv F u|)) * |u - uStar| ^ 3 := by
      rw [abs_div, abs_neg, abs_mul, abs_pow, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
      calc |iteratedDeriv 3 F ξ| * |u - uStar| ^ 3 / (6 * |deriv F u|)
          ≤ M₃ * |u - uStar| ^ 3 / (6 * |deriv F u|) := by
              gcongr; exact hM₃ ξ (Ioo_subset_Icc_self hξ)
        _ = (M₃ / (6 * |deriv F u|)) * |u - uStar| ^ 3 := by ring
    have hterm2 : |iteratedDeriv 2 F u * ((deriv F u * (u - uStar) - F u) *
        (deriv F u * (u - uStar) + F u)) / (2 * (deriv F u) ^ 3)| ≤
        (M₁ * M₂ ^ 2 / (2 * |deriv F u| ^ 3)) * |u - uStar| ^ 3 := by
      rw [abs_div, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc |iteratedDeriv 2 F u| * (|deriv F u * (u - uStar) - F u| *
            |deriv F u * (u - uStar) + F u|) / (2 * |deriv F u| ^ 3)
          ≤ M₂ * (((M₂ / 2) * |u - uStar| ^ 2) * (2 * M₁ * |u - uStar|)) /
              (2 * |deriv F u| ^ 3) := by
            gcongr; exact hM₂ u left_mem_uIcc
        _ = (M₁ * M₂ ^ 2 / (2 * |deriv F u| ^ 3)) * |u - uStar| ^ 3 := by ring
    rw [hsplit]
    calc |_ + _| ≤ |_| + |_| := abs_add_le _ _
      _ ≤ (M₃ / (6 * |deriv F u|)) * |u - uStar| ^ 3 +
            (M₁ * M₂ ^ 2 / (2 * |deriv F u| ^ 3)) * |u - uStar| ^ 3 :=
          add_le_add hterm1 hterm2
      _ = (M₃ / (6 * |deriv F u|) + M₁ * M₂ ^ 2 / (2 * |deriv F u| ^ 3)) * |u - uStar| ^ 3 := by
          ring

/-- **Cubic error bound for `chebyshevImplicitStep`** on `C^3` inputs. -/
theorem abs_chebyshevImplicitStep_sub_le {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {s : Set ℝ} {u uStar M₁ M₂ M₃ : ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hf : ContDiffOn ℝ 3 (f (gridNode x₀ h (i + 1))) s)
    (hK : ContDiffOn ℝ 3 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) s)
    (hu : u ∈ s) (huStar : uStar ∈ s)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hderiv : deriv (implicitStepResidual f K x₀ h y i) u ≠ 0)
    (hM₁ : ∀ t ∈ Set.uIcc u uStar, |deriv (implicitStepResidual f K x₀ h y i) t| ≤ M₁)
    (hM₂ : ∀ t ∈ Set.uIcc u uStar,
      |iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t| ≤ M₂)
    (hM₃ : ∀ t ∈ Set.uIcc u uStar,
      |iteratedDeriv 3 (implicitStepResidual f K x₀ h y i) t| ≤ M₃) :
    |chebyshevImplicitStep f K x₀ h y i u - uStar| ≤
      (M₃ / (6 * |deriv (implicitStepResidual f K x₀ h y i) u|) +
        M₁ * M₂ ^ 2 / (2 * |deriv (implicitStepResidual f K x₀ h y i) u| ^ 3)) *
        |u - uStar| ^ 3 :=
  abs_chebyshevStep1D_sub_le hs_open hs_conv (contDiffOn_implicitStepResidual y i hf hK)
    hu huStar ((implicitStepResidual_eq_zero_iff f K x₀ h y i uStar).mpr hroot)
    hderiv hM₁ hM₂ hM₃

/-- Compact-interval existential-constant form of the cubic error bound for
`chebyshevImplicitStep`. -/
theorem exists_cubic_bound_chebyshevImplicitStep {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {a b uStar : ℝ} (m : ℝ) {s : Set ℝ}
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s) (hab_sub : Set.Icc a b ⊆ s)
    (hf : ContDiffOn ℝ 3 (f (gridNode x₀ h (i + 1))) s)
    (hK : ContDiffOn ℝ 3 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) s)
    (huStar : uStar ∈ Set.Icc a b)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hm_pos : 0 < m)
    (hm : ∀ u ∈ Set.Icc a b, m ≤ |deriv (implicitStepResidual f K x₀ h y i) u|) :
    ∃ C₃ : ℝ, 0 ≤ C₃ ∧ ∀ u ∈ Set.Icc a b,
      |chebyshevImplicitStep f K x₀ h y i u - uStar| ≤ C₃ * |u - uStar| ^ 3 := by
  have hF := contDiffOn_implicitStepResidual y i hf hK
  have hcont1 : ContinuousOn (deriv (implicitStepResidual f K x₀ h y i)) s :=
    (hF.continuousOn_iteratedDerivWithin (m := 1) (by norm_num) hs_open.uniqueDiffOn).congr
      fun x hx ↦ by rw [iteratedDerivWithin_of_isOpen hs_open hx, iteratedDeriv_one]
  have hcont2 : ContinuousOn (iteratedDeriv 2 (implicitStepResidual f K x₀ h y i)) s :=
    (hF.continuousOn_iteratedDerivWithin (m := 2) (by norm_num) hs_open.uniqueDiffOn).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen hs_open hx).symm
  have hcont3 : ContinuousOn (iteratedDeriv 3 (implicitStepResidual f K x₀ h y i)) s :=
    (hF.continuousOn_iteratedDerivWithin (m := 3) (by norm_num) hs_open.uniqueDiffOn).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen hs_open hx).symm
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn ⟨uStar, huStar⟩ (hcont1.mono hab_sub).abs
  obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn ⟨uStar, huStar⟩ (hcont2.mono hab_sub).abs
  obtain ⟨t₃, _, ht₃⟩ := isCompact_Icc.exists_isMaxOn ⟨uStar, huStar⟩ (hcont3.mono hab_sub).abs
  refine ⟨|iteratedDeriv 3 (implicitStepResidual f K x₀ h y i) t₃| / (6 * m) +
    |deriv (implicitStepResidual f K x₀ h y i) t₁| *
      |iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t₂| ^ 2 / (2 * m ^ 3),
    by positivity, fun u hu ↦ ?_⟩
  have hdu : deriv (implicitStepResidual f K x₀ h y i) u ≠ 0 :=
    abs_pos.mp (lt_of_lt_of_le hm_pos (hm u hu))
  refine (abs_chebyshevImplicitStep_sub_le hs_open hs_conv hf hK (hab_sub hu) (hab_sub huStar)
    hroot hdu (fun t ht ↦ ht₁ (uIcc_subset_Icc hu huStar ht))
    (fun t ht ↦ ht₂ (uIcc_subset_Icc hu huStar ht))
    (fun t ht ↦ ht₃ (uIcc_subset_Icc hu huStar ht))).trans ?_
  gcongr <;> exact hm u hu

/-- Pointwise lower bound on `|deriv (implicitStepResidual ...)|` in terms of `f_y` and `K_y`. -/
theorem lower_bound_deriv_implicitStepResidual {f : ℝ → ℝ → ℝ}
    {K : ℝ → ℝ → ℝ → ℝ} (x₀ h : ℝ) (y : ℕ → ℝ) (i : ℕ) (u : ℝ)
    (hf : DifferentiableAt ℝ (f (gridNode x₀ h (i + 1))) u)
    (hK : DifferentiableAt ℝ (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) u) :
    1 - (|h| * |deriv (f (gridNode x₀ h (i + 1))) u| +
      (h ^ 2 / 2) * |deriv (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) u|) ≤
      |deriv (implicitStepResidual f K x₀ h y i) u| := by
  rw [deriv_implicitStepResidual_eq y i hf hK]
  set df := deriv (f (gridNode x₀ h (i + 1))) u
  set dK := deriv (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) u
  have hbound : |h * df + (h ^ 2 / 2) * dK| ≤ |h| * |df| + (h ^ 2 / 2) * |dK| := by
    calc |h * df + (h ^ 2 / 2) * dK| ≤ |h * df| + |(h ^ 2 / 2) * dK| := abs_add_le _ _
      _ = |h| * |df| + (h ^ 2 / 2) * |dK| := by
          rw [abs_mul, abs_mul, abs_of_nonneg (div_nonneg (sq_nonneg h) zero_le_two)]
  have hrev := abs_sub_abs_le_abs_sub (1 : ℝ) (h * df + (h ^ 2 / 2) * dK)
  rw [abs_one, show 1 - (h * df + (h ^ 2 / 2) * dK) = 1 - h * df - (h ^ 2 / 2) * dK by ring]
    at hrev
  linarith [hbound, hrev]

private lemma tendsto_of_iter_contraction (u : ℕ → ℝ) (uStar δ q : ℝ)
    (hq_nn : 0 ≤ q) (hq_lt : q < 1)
    (h0 : u 0 ∈ Set.Icc (uStar - δ) (uStar + δ))
    (hstep : ∀ k, u k ∈ Set.Icc (uStar - δ) (uStar + δ) →
      |u (k + 1) - uStar| ≤ q * |u k - uStar|) :
    (∀ k, u k ∈ Set.Icc (uStar - δ) (uStar + δ)) ∧ Tendsto u atTop (𝓝 uStar) := by
  have hmem : ∀ k, u k ∈ Set.Icc (uStar - δ) (uStar + δ) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      have huk : |u k - uStar| ≤ δ := abs_sub_le_iff.mpr ⟨by linarith [ih.2], by linarith [ih.1]⟩
      have hnext : |u (k + 1) - uStar| ≤ δ := by
        calc |u (k + 1) - uStar| ≤ q * |u k - uStar| := hstep k ih
          _ ≤ 1 * δ := mul_le_mul hq_lt.le huk (abs_nonneg _) zero_le_one
          _ = δ := one_mul δ
      exact ⟨by linarith [(abs_sub_le_iff.mp hnext).2], by linarith [(abs_sub_le_iff.mp hnext).1]⟩
  have hgeom : ∀ k, |u k - uStar| ≤ q ^ k * |u 0 - uStar| := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      calc |u (k + 1) - uStar| ≤ q * |u k - uStar| := hstep k (hmem k)
        _ ≤ q * (q ^ k * |u 0 - uStar|) := mul_le_mul_of_nonneg_left ih hq_nn
        _ = q ^ (k + 1) * |u 0 - uStar| := by rw [pow_succ']; ring
  refine ⟨hmem, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ ↦ norm_nonneg _) hgeom ?_
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nn hq_lt).mul_const |u 0 - uStar|

/-- Full quadratic convergence theorem for `newtonImplicitIter` starting from `yᵢ` on
`[uStar - δ, uStar + δ]`. -/
theorem newtonImplicitIter_quadratic_convergence {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {s : Set ℝ} (uStar δ m M₂ : ℝ)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hδ : 0 < δ) (hsub : Set.Icc (uStar - δ) (uStar + δ) ⊆ s)
    (hf : ContDiffOn ℝ 2 (f (gridNode x₀ h (i + 1))) s)
    (hK : ContDiffOn ℝ 2 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) s)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hm_pos : 0 < m)
    (hm : ∀ u ∈ Set.Icc (uStar - δ) (uStar + δ),
      m ≤ |deriv (implicitStepResidual f K x₀ h y i) u|)
    (hM₂ : ∀ t ∈ Set.uIcc (uStar - δ) (uStar + δ),
      |iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t| ≤ M₂)
    (hcontr : (M₂ / (2 * m)) * δ < 1)
    (hyi : y i ∈ Set.Icc (uStar - δ) (uStar + δ)) :
    (∀ k, newtonImplicitIter f K x₀ h y i k ∈ Set.Icc (uStar - δ) (uStar + δ)) ∧
    (∀ k, |newtonImplicitIter f K x₀ h y i (k + 1) - uStar| ≤
      (M₂ / (2 * m)) * |newtonImplicitIter f K x₀ h y i k - uStar| ^ 2) ∧
    Tendsto (newtonImplicitIter f K x₀ h y i) atTop (𝓝 uStar) := by
  have huStar : uStar ∈ Set.Icc (uStar - δ) (uStar + δ) := ⟨by linarith, by linarith⟩
  have hM₂_Icc : ∀ t ∈ Set.Icc (uStar - δ) (uStar + δ),
      |iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t| ≤ M₂ := fun t ht ↦
    hM₂ t (by rwa [Set.uIcc_of_le (by linarith)])
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂_Icc uStar huStar)
  have hstep : ∀ u ∈ Set.Icc (uStar - δ) (uStar + δ),
      |newtonImplicitStep f K x₀ h y i u - uStar| ≤ (M₂ / (2 * m)) * |u - uStar| ^ 2 := by
    intro u hu
    have hdu : deriv (implicitStepResidual f K x₀ h y i) u ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le hm_pos (hm u hu))
    refine (abs_newtonImplicitStep_sub_le hs_open hs_conv hf hK (hsub hu) (hsub huStar) hroot
      hdu fun t ht ↦ hM₂_Icc t (uIcc_subset_Icc hu huStar ht)).trans ?_
    gcongr; exact hm u hu
  obtain ⟨hmem, htend⟩ := tendsto_of_iter_contraction (newtonImplicitIter f K x₀ h y i) uStar δ
    ((M₂ / (2 * m)) * δ) (by positivity) hcontr hyi fun k hk ↦ by
      have huk : |newtonImplicitIter f K x₀ h y i k - uStar| ≤ δ :=
        abs_sub_le_iff.mpr ⟨by linarith [hk.2], by linarith [hk.1]⟩
      rw [newtonImplicitIter_succ]
      calc |newtonImplicitStep f K x₀ h y i (newtonImplicitIter f K x₀ h y i k) - uStar|
          ≤ (M₂ / (2 * m)) * |newtonImplicitIter f K x₀ h y i k - uStar| ^ 2 := hstep _ hk
        _ = (M₂ / (2 * m)) * |newtonImplicitIter f K x₀ h y i k - uStar| *
              |newtonImplicitIter f K x₀ h y i k - uStar| := by ring
        _ ≤ ((M₂ / (2 * m)) * δ) * |newtonImplicitIter f K x₀ h y i k - uStar| := by gcongr
  exact ⟨hmem, fun k ↦ hstep _ (hmem k), htend⟩

/-- Full cubic convergence theorem for `chebyshevImplicitIter` starting from `yᵢ` on
`[uStar - δ, uStar + δ]`. -/
theorem chebyshevImplicitIter_cubic_convergence {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {s : Set ℝ} (uStar δ m M₁ M₂ M₃ : ℝ)
    (hs_open : IsOpen s) (hs_conv : Convex ℝ s)
    (hδ : 0 < δ) (hsub : Set.Icc (uStar - δ) (uStar + δ) ⊆ s)
    (hf : ContDiffOn ℝ 3 (f (gridNode x₀ h (i + 1))) s)
    (hK : ContDiffOn ℝ 3 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) s)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hm_pos : 0 < m)
    (hm : ∀ u ∈ Set.Icc (uStar - δ) (uStar + δ),
      m ≤ |deriv (implicitStepResidual f K x₀ h y i) u|)
    (hM₁ : ∀ t ∈ Set.uIcc (uStar - δ) (uStar + δ),
      |deriv (implicitStepResidual f K x₀ h y i) t| ≤ M₁)
    (hM₂ : ∀ t ∈ Set.uIcc (uStar - δ) (uStar + δ),
      |iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t| ≤ M₂)
    (hM₃ : ∀ t ∈ Set.uIcc (uStar - δ) (uStar + δ),
      |iteratedDeriv 3 (implicitStepResidual f K x₀ h y i) t| ≤ M₃)
    (hcontr : (M₃ / (6 * m) + M₁ * M₂ ^ 2 / (2 * m ^ 3)) * δ ^ 2 < 1)
    (hyi : y i ∈ Set.Icc (uStar - δ) (uStar + δ)) :
    let C₃ : ℝ := M₃ / (6 * m) + M₁ * M₂ ^ 2 / (2 * m ^ 3)
    (∀ k, chebyshevImplicitIter f K x₀ h y i k ∈ Set.Icc (uStar - δ) (uStar + δ)) ∧
    (∀ k, |chebyshevImplicitIter f K x₀ h y i (k + 1) - uStar| ≤
      C₃ * |chebyshevImplicitIter f K x₀ h y i k - uStar| ^ 3) ∧
    Tendsto (chebyshevImplicitIter f K x₀ h y i) atTop (𝓝 uStar) := by
  intro C₃
  have hle_ab : uStar - δ ≤ uStar + δ := by linarith
  have huStar : uStar ∈ Set.Icc (uStar - δ) (uStar + δ) := ⟨by linarith, by linarith⟩
  have hM₁_Icc : ∀ t ∈ Set.Icc (uStar - δ) (uStar + δ),
      |deriv (implicitStepResidual f K x₀ h y i) t| ≤ M₁ := fun t ht ↦
    hM₁ t (by rwa [Set.uIcc_of_le hle_ab])
  have hM₂_Icc : ∀ t ∈ Set.Icc (uStar - δ) (uStar + δ),
      |iteratedDeriv 2 (implicitStepResidual f K x₀ h y i) t| ≤ M₂ := fun t ht ↦
    hM₂ t (by rwa [Set.uIcc_of_le hle_ab])
  have hM₃_Icc : ∀ t ∈ Set.Icc (uStar - δ) (uStar + δ),
      |iteratedDeriv 3 (implicitStepResidual f K x₀ h y i) t| ≤ M₃ := fun t ht ↦
    hM₃ t (by rwa [Set.uIcc_of_le hle_ab])
  have hM₁_nn : 0 ≤ M₁ := le_trans (abs_nonneg _) (hM₁_Icc uStar huStar)
  have hM₂_nn : 0 ≤ M₂ := le_trans (abs_nonneg _) (hM₂_Icc uStar huStar)
  have hM₃_nn : 0 ≤ M₃ := le_trans (abs_nonneg _) (hM₃_Icc uStar huStar)
  have hC₃_nn : 0 ≤ C₃ := by positivity
  have hstep : ∀ u ∈ Set.Icc (uStar - δ) (uStar + δ),
      |chebyshevImplicitStep f K x₀ h y i u - uStar| ≤ C₃ * |u - uStar| ^ 3 := by
    intro u hu
    have hdu : deriv (implicitStepResidual f K x₀ h y i) u ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le hm_pos (hm u hu))
    refine (abs_chebyshevImplicitStep_sub_le hs_open hs_conv hf hK (hsub hu) (hsub huStar)
      hroot hdu (fun t ht ↦ hM₁_Icc t (uIcc_subset_Icc hu huStar ht))
      (fun t ht ↦ hM₂_Icc t (uIcc_subset_Icc hu huStar ht))
      (fun t ht ↦ hM₃_Icc t (uIcc_subset_Icc hu huStar ht))).trans ?_
    dsimp only [C₃]; gcongr <;> exact hm u hu
  obtain ⟨hmem, htend⟩ := tendsto_of_iter_contraction (chebyshevImplicitIter f K x₀ h y i) uStar δ
    (C₃ * δ ^ 2) (by positivity) hcontr hyi fun k hk ↦ by
      have huk : |chebyshevImplicitIter f K x₀ h y i k - uStar| ≤ δ :=
        abs_sub_le_iff.mpr ⟨by linarith [hk.2], by linarith [hk.1]⟩
      rw [chebyshevImplicitIter_succ]
      calc |chebyshevImplicitStep f K x₀ h y i (chebyshevImplicitIter f K x₀ h y i k) - uStar|
          ≤ C₃ * |chebyshevImplicitIter f K x₀ h y i k - uStar| ^ 3 := hstep _ hk
        _ = (C₃ * |chebyshevImplicitIter f K x₀ h y i k - uStar| ^ 2) *
              |chebyshevImplicitIter f K x₀ h y i k - uStar| := by ring
        _ ≤ (C₃ * δ ^ 2) * |chebyshevImplicitIter f K x₀ h y i k - uStar| := by gcongr
  exact ⟨hmem, fun k ↦ hstep _ (hmem k), htend⟩

private lemma exists_ball_iteratedDeriv_le {n k : ℕ} {F : ℝ → ℝ} {uStar : ℝ}
    (hF : ContDiffAt ℝ n F uStar) (hk : k ≤ n) :
    ∃ r > 0, ∀ t ∈ Metric.ball uStar r, |iteratedDeriv k F t| ≤ |iteratedDeriv k F uStar| + 1 := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hOn : ContinuousOn (iteratedDeriv k F) (Metric.ball uStar r₀) :=
    ((hU_cd.mono hr₀_sub).continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hk)
      Metric.isOpen_ball.uniqueDiffOn).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx).symm
  have hAt : ContinuousAt (iteratedDeriv k F) uStar :=
    hOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  obtain ⟨r, hr, hr_b⟩ := Metric.mem_nhds_iff.mp (Metric.tendsto_nhds.mp hAt 1 zero_lt_one)
  refine ⟨r, hr, fun t ht ↦ ?_⟩
  have hlt : |iteratedDeriv k F t - iteratedDeriv k F uStar| < 1 := by
    simpa [Real.dist_eq] using hr_b ht
  linarith [abs_sub_abs_le_abs_sub (iteratedDeriv k F t) (iteratedDeriv k F uStar)]

private lemma exists_ball_deriv_lower_bound {n : ℕ} {F : ℝ → ℝ} {uStar : ℝ}
    (hF : ContDiffAt ℝ n F uStar) (hn : 1 ≤ n) (hderiv : deriv F uStar ≠ 0) :
    ∃ r > 0, ∀ u ∈ Metric.ball uStar r, deriv F u ≠ 0 ∧ |deriv F uStar| / 2 ≤ |deriv F u| := by
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  have hOn : ContinuousOn (deriv F) (Metric.ball uStar r₀) := by
    have hOn1 := ((hU_cd.mono hr₀_sub).continuousOn_iteratedDerivWithin (Nat.cast_le.mpr hn)
      Metric.isOpen_ball.uniqueDiffOn).congr
      fun x hx ↦ (iteratedDerivWithin_of_isOpen Metric.isOpen_ball hx).symm
    simpa only [iteratedDeriv_one] using hOn1
  have hAt : ContinuousAt (deriv F) uStar :=
    hOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
  have hd_pos : 0 < |deriv F uStar| / 2 := div_pos (abs_pos.mpr hderiv) zero_lt_two
  obtain ⟨r, hr, hr_b⟩ := Metric.mem_nhds_iff.mp
    (Metric.tendsto_nhds.mp hAt (|deriv F uStar| / 2) hd_pos)
  refine ⟨r, hr, fun u hu ↦ ?_⟩
  have hlt : |deriv F u - deriv F uStar| < |deriv F uStar| / 2 := by
    simpa [Real.dist_eq] using hr_b hu
  have hle : |deriv F uStar| / 2 ≤ |deriv F u| := by
    linarith [abs_sub_abs_le_abs_sub (deriv F uStar) (deriv F u),
      abs_sub_comm (deriv F uStar) (deriv F u)]
  exact ⟨abs_pos.mp (lt_of_lt_of_le hd_pos hle), hle⟩

/-- Local quadratic convergence order `NumericalAnalysis.HasConvergenceOrderAt ... 2` for
`newtonImplicitStep` at a simple root `uStar` when `f(x_{i+1}, ·)` and `K(x_{i+1}, ·, x_{i+1})`
are `C^2` at `uStar`. -/
theorem hasConvergenceOrderAt_newtonImplicitStep {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {uStar : ℝ}
    (hf : ContDiffAt ℝ 2 (f (gridNode x₀ h (i + 1))) uStar)
    (hK : ContDiffAt ℝ 2 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) uStar)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hderiv : deriv (implicitStepResidual f K x₀ h y i) uStar ≠ 0) :
    NumericalAnalysis.HasConvergenceOrderAt (newtonImplicitStep f K x₀ h y i) uStar 2 := by
  set F := implicitStepResidual f K x₀ h y i
  have hF : ContDiffAt ℝ 2 F uStar := contDiffAt_implicitStepResidual y i hf hK
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨r₁, hr₁, hr₁_b⟩ := exists_ball_deriv_lower_bound hF (by decide) hderiv
  obtain ⟨r₂, hr₂, hr₂_b⟩ := exists_ball_iteratedDeriv_le hF (by decide : 2 ≤ 2)
  set δ : ℝ := min r₀ (min r₁ r₂)
  have hδ : 0 < δ := lt_min hr₀ (lt_min hr₁ hr₂)
  have hBall_cd : ContDiffOn ℝ 2 F (Metric.ball uStar δ) :=
    hU_cd.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub)
  have hFroot : F uStar = 0 := (implicitStepResidual_eq_zero_iff f K x₀ h y i uStar).mpr hroot
  set M₂ : ℝ := |iteratedDeriv 2 F uStar| + 1
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hd_pos : 0 < |deriv F uStar| / 2 := div_pos (abs_pos.mpr hderiv) zero_lt_two
  rw [NumericalAnalysis.hasConvergenceOrderAt_iff, Asymptotics.isBigO_iff]
  refine ⟨M₂ / (2 * (|deriv F uStar| / 2)), ?_⟩
  filter_upwards [Metric.ball_mem_nhds uStar hδ] with u hu
  have hu1 : u ∈ Metric.ball uStar r₁ :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu
  obtain ⟨hdu, hdu_lb⟩ := hr₁_b u hu1
  have hM₂ : ∀ t ∈ Set.uIcc u uStar, |iteratedDeriv 2 F t| ≤ M₂ := fun t ht ↦ by
    have htδ : t ∈ Metric.ball uStar δ :=
      (convex_ball uStar δ).ordConnected.uIcc_subset hu (Metric.mem_ball_self hδ) ht
    exact hr₂_b t (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_right _ _)) htδ)
  have hstep := abs_newtonStep_sub_le Metric.isOpen_ball (convex_ball uStar δ) hBall_cd
    hu (Metric.mem_ball_self hδ) hFroot hdu hM₂
  change |newtonImplicitStep f K x₀ h y i u - uStar| ≤
    (M₂ / (2 * (|deriv F uStar| / 2))) * |(u - uStar) ^ 2|
  rw [newtonImplicitStep_def, abs_pow]
  refine hstep.trans ?_
  gcongr

/-- Local cubic convergence order `NumericalAnalysis.HasConvergenceOrderAt ... 3` for
`chebyshevImplicitStep` at a simple root `uStar` when `f(x_{i+1}, ·)` and
`K(x_{i+1}, ·, x_{i+1})` are `C^3` at `uStar`. -/
theorem hasConvergenceOrderAt_chebyshevImplicitStep {f : ℝ → ℝ → ℝ} {K : ℝ → ℝ → ℝ → ℝ}
    {x₀ h : ℝ} {y : ℕ → ℝ} {i : ℕ} {uStar : ℝ}
    (hf : ContDiffAt ℝ 3 (f (gridNode x₀ h (i + 1))) uStar)
    (hK : ContDiffAt ℝ 3 (fun v ↦ K (gridNode x₀ h (i + 1)) v (gridNode x₀ h (i + 1))) uStar)
    (hroot : IsImplicitVolterraStep f K x₀ h (Function.update y (i + 1) uStar) i)
    (hderiv : deriv (implicitStepResidual f K x₀ h y i) uStar ≠ 0) :
    NumericalAnalysis.HasConvergenceOrderAt (chebyshevImplicitStep f K x₀ h y i) uStar 3 := by
  set F := implicitStepResidual f K x₀ h y i
  have hF : ContDiffAt ℝ 3 F uStar := contDiffAt_implicitStepResidual y i hf hK
  obtain ⟨U, hU_nhds, hU_cd⟩ := hF.contDiffOn le_rfl (by simp)
  obtain ⟨r₀, hr₀, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hU_nhds
  obtain ⟨rd, hrd, hrd_b⟩ := exists_ball_deriv_lower_bound hF (by decide) hderiv
  obtain ⟨r₁, hr₁, hr₁_b⟩ := exists_ball_iteratedDeriv_le hF (by decide : 1 ≤ 3)
  obtain ⟨r₂, hr₂, hr₂_b⟩ := exists_ball_iteratedDeriv_le hF (by decide : 2 ≤ 3)
  obtain ⟨r₃, hr₃, hr₃_b⟩ := exists_ball_iteratedDeriv_le hF (by decide : 3 ≤ 3)
  set δ : ℝ := min r₀ (min rd (min r₁ (min r₂ r₃)))
  have hδ : 0 < δ := lt_min hr₀ (lt_min hrd (lt_min hr₁ (lt_min hr₂ hr₃)))
  have hBall_cd : ContDiffOn ℝ 3 F (Metric.ball uStar δ) :=
    hU_cd.mono ((Metric.ball_subset_ball (min_le_left _ _)).trans hr₀_sub)
  have hFroot : F uStar = 0 := (implicitStepResidual_eq_zero_iff f K x₀ h y i uStar).mpr hroot
  set m : ℝ := |deriv F uStar| / 2
  set M₁ : ℝ := |deriv F uStar| + 1
  set M₂ : ℝ := |iteratedDeriv 2 F uStar| + 1
  set M₃ : ℝ := |iteratedDeriv 3 F uStar| + 1
  have hm_pos : 0 < m := div_pos (abs_pos.mpr hderiv) zero_lt_two
  have hM₁_nn : 0 ≤ M₁ := by positivity
  have hM₂_nn : 0 ≤ M₂ := by positivity
  have hM₃_nn : 0 ≤ M₃ := by positivity
  rw [NumericalAnalysis.hasConvergenceOrderAt_iff, Asymptotics.isBigO_iff]
  refine ⟨M₃ / (6 * m) + M₁ * M₂ ^ 2 / (2 * m ^ 3), ?_⟩
  filter_upwards [Metric.ball_mem_nhds uStar hδ] with u hu
  have hud : u ∈ Metric.ball uStar rd :=
    Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hu
  obtain ⟨hdu, hdu_lb⟩ := hrd_b u hud
  have hsub_seg : ∀ t ∈ Set.uIcc u uStar, t ∈ Metric.ball uStar δ := fun t ht ↦
    (convex_ball uStar δ).ordConnected.uIcc_subset hu (Metric.mem_ball_self hδ) ht
  have hM₁ : ∀ t ∈ Set.uIcc u uStar, |deriv F t| ≤ M₁ := fun t ht ↦ by
    simpa only [iteratedDeriv_one] using hr₁_b t (Metric.ball_subset_ball
      ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (hsub_seg t ht))
  have hM₂ : ∀ t ∈ Set.uIcc u uStar, |iteratedDeriv 2 F t| ≤ M₂ := fun t ht ↦
    hr₂_b t (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _)))) (hsub_seg t ht))
  have hM₃ : ∀ t ∈ Set.uIcc u uStar, |iteratedDeriv 3 F t| ≤ M₃ := fun t ht ↦
    hr₃_b t (Metric.ball_subset_ball ((min_le_right _ _).trans ((min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_right _ _)))) (hsub_seg t ht))
  have hstep := abs_chebyshevStep1D_sub_le Metric.isOpen_ball (convex_ball uStar δ) hBall_cd
    hu (Metric.mem_ball_self hδ) hFroot hdu hM₁ hM₂ hM₃
  change |chebyshevImplicitStep f K x₀ h y i u - uStar| ≤
    (M₃ / (6 * m) + M₁ * M₂ ^ 2 / (2 * m ^ 3)) * |(u - uStar) ^ 3|
  rw [chebyshevImplicitStep_def, abs_pow]
  refine hstep.trans ?_
  gcongr

/-- Concrete non-vacuity witness for Appendix B on `[-(1 / 2), 1 / 2]`, witnessing step error
bounds, full iterative convergence of `newtonImplicitIter` and `chebyshevImplicitIter`, and
`NumericalAnalysis.HasConvergenceOrderAt` at orders `2` and `3`. -/
theorem appendixB_nonlinear_witness :
    let f : ℝ → ℝ → ℝ := fun _ u ↦ -(u ^ 2) / 4
    let K : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ -(u ^ 2) / 4; let y : ℕ → ℝ := fun _ ↦ 0
    (∀ u ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      |newtonImplicitStep f K 0 (1 / 2) y 0 u - 0| ≤ (1 : ℝ) * |u - 0| ^ 2) ∧
    (∀ u ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      |chebyshevImplicitStep f K 0 (1 / 2) y 0 u - 0| ≤ (4 : ℝ) * |u - 0| ^ 3) ∧
    ((∀ k, newtonImplicitIter f K 0 (1 / 2) y 0 k ∈
        Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2)) ∧
      (∀ k, |newtonImplicitIter f K 0 (1 / 2) y 0 (k + 1) - 0| ≤
        ((5 / 16 : ℝ) / (2 * (1 / 2))) *
          |newtonImplicitIter f K 0 (1 / 2) y 0 k - 0| ^ 2) ∧
      Tendsto (newtonImplicitIter f K 0 (1 / 2) y 0) atTop (𝓝 (0 : ℝ))) ∧
    ((∀ k, chebyshevImplicitIter f K 0 (1 / 2) y 0 k ∈
        Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2)) ∧
      (∀ k, |chebyshevImplicitIter f K 0 (1 / 2) y 0 (k + 1) - 0| ≤
        ((0 : ℝ) / (6 * (1 / 2)) + 2 * (5 / 16) ^ 2 / (2 * (1 / 2) ^ 3)) *
          |chebyshevImplicitIter f K 0 (1 / 2) y 0 k - 0| ^ 3) ∧
      Tendsto (chebyshevImplicitIter f K 0 (1 / 2) y 0) atTop (𝓝 (0 : ℝ))) ∧
    NumericalAnalysis.HasConvergenceOrderAt (newtonImplicitStep f K 0 (1 / 2) y 0) 0 2 ∧
    NumericalAnalysis.HasConvergenceOrderAt (chebyshevImplicitStep f K 0 (1 / 2) y 0) 0 3 := by
  intro f K y
  have hs_open : IsOpen (Set.Ioo (-(1 : ℝ)) 1) := isOpen_Ioo
  have hs_conv : Convex ℝ (Set.Ioo (-(1 : ℝ)) 1) := convex_Ioo _ _
  have hsub : Set.Icc (-(1 / 2) : ℝ) (1 / 2) ⊆ Set.Ioo (-(1 : ℝ)) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hsub0 : Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2) ⊆ Set.Ioo (-(1 : ℝ)) 1 := by
    simpa using hsub
  have hf3 : ContDiffOn ℝ 3 (f (gridNode 0 (1 / 2) 1)) (Set.Ioo (-(1 : ℝ)) 1) :=
    (((contDiff_id.pow 2).neg).div_const 4).contDiffOn
  have hroot : IsImplicitVolterraStep f K 0 (1 / 2) (Function.update y 1 0) 0 := by
    rw [isImplicitVolterraStep_zero_iff]; simp [f, K, y]
  have hF_eq : implicitStepResidual f K 0 (1 / 2) y 0 = fun v : ℝ ↦ v + (5 / 32) * v ^ 2 := by
    ext v; rw [implicitStepResidual_eq_sub_kernel]
    simp only [trapeziumKernelSum_zero, zero_add]; dsimp [f, K, y]; ring
  have hderiv : ∀ v : ℝ, deriv (implicitStepResidual f K 0 (1 / 2) y 0) v = 1 + (5 / 16) * v := by
    intro v; rw [hF_eq]
    have h2 : HasDerivAt (fun x : ℝ ↦ (5 / 32 : ℝ) * x ^ 2) ((5 / 16) * v) v := by
      convert (hasDerivAt_pow 2 v).const_mul (5 / 32 : ℝ) using 1; ring
    exact ((hasDerivAt_id v).add h2).deriv
  have hderiv2 : ∀ v : ℝ, iteratedDeriv 2 (implicitStepResidual f K 0 (1 / 2) y 0) v = 5 / 16 :=
    fun v ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, funext hderiv]; simp
  have hderiv3 : ∀ v : ℝ, iteratedDeriv 3 (implicitStepResidual f K 0 (1 / 2) y 0) v = 0 :=
    fun v ↦ by rw [iteratedDeriv_succ, funext hderiv2, deriv_const]
  have hm : ∀ u ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      (1 / 2 : ℝ) ≤ |deriv (implicitStepResidual f K 0 (1 / 2) y 0) u| := fun u hu ↦ by
    rw [hderiv u]; exact (by linarith [hu.1, hu.2] : (1 / 2 : ℝ) ≤ _).trans (le_abs_self _)
  have hm0 : ∀ u ∈ Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2),
      (1 / 2 : ℝ) ≤ |deriv (implicitStepResidual f K 0 (1 / 2) y 0) u| := by
    simpa using hm
  have hM1 : ∀ t ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2),
      |deriv (implicitStepResidual f K 0 (1 / 2) y 0) t| ≤ (2 : ℝ) := fun t ht ↦ by
    rw [hderiv t, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hu0 : (0 : ℝ) ∈ Set.Icc (-(1 / 2) : ℝ) (1 / 2) := by norm_num
  have hf3_at : ContDiffAt ℝ 3 (f (gridNode 0 (1 / 2) 1)) 0 :=
    hf3.contDiffAt (hs_open.mem_nhds (by norm_num))
  have hderiv0 : deriv (implicitStepResidual f K 0 (1 / 2) y 0) 0 ≠ 0 := by
    rw [hderiv 0]; norm_num
  refine ⟨fun u hu ↦ ?_, fun u hu ↦ ?_, ?_, ?_, ?_, ?_⟩
  · have hdu : deriv (implicitStepResidual f K 0 (1 / 2) y 0) u ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (by norm_num) (hm u hu))
    refine (abs_newtonImplicitStep_sub_le (M₂ := (5 / 16 : ℝ)) hs_open hs_conv
      (hf3.of_le (by norm_num)) (hf3.of_le (by norm_num)) (hsub hu) (hsub hu0) hroot
      hdu fun t _ ↦ by rw [hderiv2 t]; norm_num).trans ?_
    have hcoeff : (5 / 16 : ℝ) / (2 * |deriv (implicitStepResidual f K 0 (1 / 2) y 0) u|) ≤ 1 := by
      have h1 := hm u hu; rw [div_le_one (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
  · have hdu : deriv (implicitStepResidual f K 0 (1 / 2) y 0) u ≠ 0 :=
      abs_pos.mp (lt_of_lt_of_le (by norm_num) (hm u hu))
    refine (abs_chebyshevImplicitStep_sub_le (M₂ := (5 / 16 : ℝ)) (M₃ := (0 : ℝ)) hs_open hs_conv
      hf3 hf3 (hsub hu) (hsub hu0) hroot hdu
      (fun t ht ↦ hM1 t (uIcc_subset_Icc hu hu0 ht)) (fun t _ ↦ by rw [hderiv2 t]; norm_num)
      (fun t _ ↦ by rw [hderiv3 t]; norm_num)).trans ?_
    have h1 := hm u hu
    have hcube : (1 / 2 : ℝ) ^ 3 ≤ |deriv (implicitStepResidual f K 0 (1 / 2) y 0) u| ^ 3 :=
      pow_le_pow_left₀ (by norm_num) h1 3
    have hcoeff : (0 : ℝ) / (6 * |deriv (implicitStepResidual f K 0 (1 / 2) y 0) u|) +
        2 * (5 / 16 : ℝ) ^ 2 / (2 * |deriv (implicitStepResidual f K 0 (1 / 2) y 0) u| ^ 3) ≤
          4 := by
      rw [zero_div, zero_add, div_le_iff₀ (by positivity)]; linarith
    exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (abs_nonneg _) 3)
  · exact newtonImplicitIter_quadratic_convergence (0 : ℝ) (1 / 2) (1 / 2) (5 / 16)
      hs_open hs_conv (by norm_num) hsub0 (hf3.of_le (by norm_num)) (hf3.of_le (by norm_num))
      hroot (by norm_num) hm0 (fun t _ ↦ by rw [hderiv2 t]; norm_num) (by norm_num)
      (by simp [y])
  · exact chebyshevImplicitIter_cubic_convergence (0 : ℝ) (1 / 2) (1 / 2) 2 (5 / 16) 0
      hs_open hs_conv (by norm_num) hsub0 hf3 hf3 hroot (by norm_num) hm0
      (fun t ht ↦ by rw [Set.uIcc_of_le (by norm_num)] at ht; exact hM1 t (by simpa using ht))
      (fun t _ ↦ by rw [hderiv2 t]; norm_num) (fun t _ ↦ by rw [hderiv3 t]; norm_num)
      (by norm_num) (by simp [y])
  · exact hasConvergenceOrderAt_newtonImplicitStep (hf3_at.of_le (by norm_num))
      (hf3_at.of_le (by norm_num)) hroot hderiv0
  · exact hasConvergenceOrderAt_chebyshevImplicitStep hf3_at hf3_at hroot hderiv0

private lemma witness_quad_derivs {F : ℝ → ℝ} (hF : F = fun v : ℝ ↦ v + (5 / 32) * v ^ 2) :
    (∀ v : ℝ, deriv F v = 1 + (5 / 16) * v) ∧
    (∀ v : ℝ, iteratedDeriv 2 F v = 5 / 16) ∧
    (∀ v : ℝ, iteratedDeriv 3 F v = 0) := by
  subst hF
  have hd1 : ∀ v : ℝ, deriv (fun v : ℝ ↦ v + (5 / 32) * v ^ 2) v = 1 + (5 / 16) * v := fun v ↦ by
    have h2 : HasDerivAt (fun x : ℝ ↦ (5 / 32 : ℝ) * x ^ 2) ((5 / 16) * v) v := by
      convert (hasDerivAt_pow 2 v).const_mul (5 / 32 : ℝ) using 1; ring
    exact ((hasDerivAt_id v).add h2).deriv
  have hd2 : ∀ v : ℝ, iteratedDeriv 2 (fun v : ℝ ↦ v + (5 / 32) * v ^ 2) v = 5 / 16 :=
    fun v ↦ by rw [iteratedDeriv_succ, iteratedDeriv_one, funext hd1]; simp
  exact ⟨hd1, hd2, fun v ↦ by rw [iteratedDeriv_succ, funext hd2, deriv_const]⟩

/-- Non-vacuity witness for Appendix B with a nontrivial initial guess `y 0 = 1 / 2 ≠ 0`
strictly converging to the root `uStar = 0` under both `newtonImplicitIter` and
`chebyshevImplicitIter`. -/
theorem appendixB_nontrivial_init_witness :
    let f : ℝ → ℝ → ℝ := fun _ u ↦ -(u ^ 2) / 4 - 63 / 64
    let K : ℝ → ℝ → ℝ → ℝ := fun _ u _ ↦ -(u ^ 2) / 4
    let y : ℕ → ℝ := fun _ ↦ (1 / 2 : ℝ)
    y 0 ≠ 0 ∧ IsImplicitVolterraStep f K 0 (1 / 2) (Function.update y 1 0) 0 ∧
      newtonImplicitIter f K 0 (1 / 2) y 0 0 = 1 / 2 ∧
      |newtonImplicitIter f K 0 (1 / 2) y 0 1 - 0| <
        |newtonImplicitIter f K 0 (1 / 2) y 0 0 - 0| ∧
      Tendsto (newtonImplicitIter f K 0 (1 / 2) y 0) atTop (𝓝 (0 : ℝ)) ∧
      Tendsto (chebyshevImplicitIter f K 0 (1 / 2) y 0) atTop (𝓝 (0 : ℝ)) := by
  intro f K y
  have hs_open : IsOpen (Set.Ioo (-(1 : ℝ)) 1) := isOpen_Ioo
  have hs_conv : Convex ℝ (Set.Ioo (-(1 : ℝ)) 1) := convex_Ioo _ _
  have hsub0 : Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2) ⊆ Set.Ioo (-(1 : ℝ)) 1 :=
    fun x hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hf3 : ContDiffOn ℝ 3 (f (gridNode 0 (1 / 2) 1)) (Set.Ioo (-(1 : ℝ)) 1) :=
    ((((contDiff_id.pow 2).neg).div_const 4).sub contDiff_const).contDiffOn
  have hK3 : ContDiffOn ℝ 3 (fun v ↦ K (gridNode 0 (1 / 2) 1) v (gridNode 0 (1 / 2) 1))
      (Set.Ioo (-(1 : ℝ)) 1) :=
    (((contDiff_id.pow 2).neg).div_const 4).contDiffOn
  have hroot : IsImplicitVolterraStep f K 0 (1 / 2) (Function.update y 1 0) 0 := by
    rw [isImplicitVolterraStep_zero_iff]
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), f, K, y]
    norm_num
  have hF_eq : implicitStepResidual f K 0 (1 / 2) y 0 = fun v : ℝ ↦ v + (5 / 32) * v ^ 2 := by
    ext v; rw [implicitStepResidual_eq_sub_kernel]
    simp only [trapeziumKernelSum_zero, zero_add]; dsimp [f, K, y]; ring
  obtain ⟨hderiv, hderiv2, hderiv3⟩ := witness_quad_derivs hF_eq
  have hm0 : ∀ u ∈ Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2),
      (1 / 2 : ℝ) ≤ |deriv (implicitStepResidual f K 0 (1 / 2) y 0) u| := fun u hu ↦ by
    rw [hderiv u]; exact (by linarith [hu.1, hu.2] : (1 / 2 : ℝ) ≤ _).trans (le_abs_self _)
  have hM1 : ∀ t ∈ Set.uIcc ((0 : ℝ) - 1 / 2) (0 + 1 / 2),
      |deriv (implicitStepResidual f K 0 (1 / 2) y 0) t| ≤ (2 : ℝ) := fun t ht ↦ by
    rw [Set.uIcc_of_le (by norm_num)] at ht
    rw [hderiv t, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hy0_mem : y 0 ∈ Set.Icc ((0 : ℝ) - 1 / 2) (0 + 1 / 2) := by norm_num [y]
  have hstep1 : newtonImplicitIter f K 0 (1 / 2) y 0 1 = 5 / 148 := by
    rw [newtonImplicitIter_succ, newtonImplicitIter_zero, newtonImplicitStep_eq_sub,
      hderiv, hF_eq]
    norm_num [y]
  refine ⟨by norm_num [y], hroot, rfl, ?_, ?_, ?_⟩
  · rw [hstep1, newtonImplicitIter_zero]; norm_num [y]
  · exact (newtonImplicitIter_quadratic_convergence (0 : ℝ) (1 / 2) (1 / 2) (5 / 16)
      hs_open hs_conv (by norm_num) hsub0 (hf3.of_le (by norm_num)) (hK3.of_le (by norm_num))
      hroot (by norm_num) hm0 (fun t _ ↦ by rw [hderiv2 t]; norm_num) (by norm_num)
      hy0_mem).2.2
  · exact (chebyshevImplicitIter_cubic_convergence (0 : ℝ) (1 / 2) (1 / 2) 2 (5 / 16) 0
      hs_open hs_conv (by norm_num) hsub0 hf3 hK3 hroot (by norm_num) hm0 hM1
      (fun t _ ↦ by rw [hderiv2 t]; norm_num) (fun t _ ↦ by rw [hderiv3 t]; norm_num)
      (by norm_num) hy0_mem).2.2

end Section4AppendixB

end Papers.arxiv_2306_12600
