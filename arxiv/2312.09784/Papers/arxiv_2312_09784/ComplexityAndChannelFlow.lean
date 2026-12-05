module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Sylvain Laizet, "Quantum
   Algorithm for Solving the Advection Equation using Hamiltonian Simulation", arXiv:2312.09784,
   https://arxiv.org/abs/2312.09784, DOI: https://doi.org/10.1103/PhysRevA.110.012430. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2312_09784.AdvectionErrorAnalysis
public import Papers.arxiv_2312_09784.ClassicalAdvection
public import Papers.arxiv_2312_09784.HeatEquationComparison

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Complexity Scaling, Laminar Channel Flow, and Non-Degenerate Witnesses

This module formalizes Section IV (Complexity Analysis, Eqs. (20)-(21), `main.tex:327-360`) and
Section V.A (Laminar Channel Flow analytical solution, Eqs. (22)-(25), `main.tex:373-408`) of
Peter Brearley and Sylvain Laizet, *"Quantum Algorithm for Solving the Advection Equation using
Hamiltonian Simulation"* (`arXiv:2312.09784`, Phys. Rev. A 110, 012430 (2024)), together with
unconditional non-degenerate joint-hypothesis witnesses for the main results.

## Main definitions

* `berryGateCount`: the Berry et al. (2015) sparse Hamiltonian simulation gate-count expression
  `τ (n + log^{5/2}(τ / ε)) log(τ / ε) / log(log(τ / ε))` (Eq. (20), `main.tex:350`).

## Main results

* `qubitCount_logb` and `grid64x64_qubitCount`: logarithmic qubit scaling `n = log₂ N` and the
  `64 × 64` simulation register count (`12` solution qubits + `1` ancilla = `13`).
* `timeSteps_scaling_rpow`, `timeSteps_halve_cfl`, `classical_timeComplexity_rpow`, and
  `classical_quantum_speedup_ratio`: `D`-dimensional CFL time-step scaling `N_T ∝ T N^{1/D}`,
  doubling of `N_T` upon halving `r`, classical complexity `O(T N^{(1+D)/D})`, and polynomial
  speedup factor `N` (`main.tex:330-332, 359`).
* `berryGateCount_le_of_bounded_hmax`: quantitative reduction of Eq. (20) to Eq. (21) when
  `τ = s ‖H‖_max θ` with `‖H‖_max θ ≤ C = O(1)` (`main.tex:350-356`).
* `poiseuilleCFL_bounds`, `channelInitial_l2_norm_sq`, `channelAnalytical_pde`,
  `channelAnalytical_periodic`, `channelAnalytical_wall_dirichlet`, and
  `channelAnalytical_l2_norm_sq`: complete analytical verification of the 2D laminar channel-flow
  benchmark (Eqs. (22)-(25), `main.tex:377-407`).
* `witness_advection_evolve_and_error`, `witness_heat_local_min`, `witness_poiseuille_channel`:
  unconditional non-degenerate joint-hypothesis witnesses instantiating the main theorems.
-/

public section

namespace Papers.arxiv_2312_09784

section ComplexityAnalysis

/-- Berry et al. (2015) sparse Hamiltonian simulation gate-count expression from Eq. (20)
(`main.tex:350`): `τ (n + log^{5/2}(τ / ε)) (log(τ / ε) / log(log(τ / ε)))`. -/
noncomputable def berryGateCount (τ n ε : ℝ) : ℝ :=
  τ * (n + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
    (Real.log (τ / ε) / Real.log (Real.log (τ / ε)))

/-- Formula for `berryGateCount`. -/
theorem berryGateCount_eq (τ n ε : ℝ) :
    berryGateCount τ n ε =
      τ * (n + (Real.log (τ / ε)) ^ ((5 : ℝ) / 2)) *
        (Real.log (τ / ε) / Real.log (Real.log (τ / ε))) := by rfl

/-- Logarithmic qubit scaling: a computational grid of `N = 2^n` points is encoded in
`n = log₂ N` qubits (Section IV, `main.tex:330`). -/
theorem qubitCount_logb (n : ℕ) : Real.logb 2 ((2 ^ n : ℕ) : ℝ) = (n : ℝ) := by
  push_cast
  rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]

/-- The `64 × 64 = 4096` spatial grid used in Section V (`main.tex:371`) uses `12` solution
qubits plus `1` ancilla qubit, totalling `13` qubits. -/
theorem grid64x64_qubitCount : Real.logb 2 ((64 * 64 : ℕ) : ℝ) + 1 = 13 := by
  have h4096 : ((64 * 64 : ℕ) : ℝ) = ((2 ^ 12 : ℕ) : ℝ) := by norm_num
  rw [h4096, qubitCount_logb 12]
  norm_num

/-- In `D ≥ 1` dimensions with `N = N_x^D` equal-side grid points (`N_x > 0`), the CFL-constrained
number of time steps `N_T = T N_x / r_max` scales as `(T / r_max) N^{1/D}`
(Section IV, `main.tex:330`). -/
theorem timeSteps_scaling_rpow {D : ℕ} (hD : 0 < D) {Nx T rmax : ℝ} (hNx : 0 < Nx) :
    T * Nx / rmax = (T / rmax) * ((Nx ^ D : ℝ) ^ ((1 : ℝ) / (D : ℝ))) := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hrpow : (Nx ^ D : ℝ) ^ ((1 : ℝ) / (D : ℝ)) = Nx := by
    rw [← Real.rpow_natCast Nx D, ← Real.rpow_mul hNx.le, mul_one_div_cancel hD_ne, Real.rpow_one]
  rw [hrpow]
  ring

/-- Halving the CFL parameter `r` doubles the required number of time steps `N_T = T N_x / r`
(Section IV, `main.tex:332`). -/
theorem timeSteps_halve_cfl (T Nx r : ℝ) :
    T * Nx / (r / 2) = 2 * (T * Nx / r) := by
  ring

/-- Classical time complexity `N * N_T` with `N_T = (T / r_max) N^{1/D}` equals
`(T / r_max) N^{(1 + D) / D}` (Section IV, `main.tex:359`). -/
theorem classical_timeComplexity_rpow {D : ℕ} (hD : 0 < D) {N T rmax : ℝ} (hN : 0 < N) :
    N * ((T / rmax) * N ^ ((1 : ℝ) / (D : ℝ))) =
      (T / rmax) * N ^ ((1 + (D : ℝ)) / (D : ℝ)) := by
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hexp : (1 : ℝ) + (1 : ℝ) / (D : ℝ) = (1 + (D : ℝ)) / (D : ℝ) := by
    field_simp [hD_ne]; ring
  calc N * ((T / rmax) * N ^ ((1 : ℝ) / (D : ℝ)))
      = (T / rmax) * (N ^ (1 : ℝ) * N ^ ((1 : ℝ) / (D : ℝ))) := by
          rw [Real.rpow_one]; ring
    _ = (T / rmax) * N ^ ((1 : ℝ) + (1 : ℝ) / (D : ℝ)) := by
          rw [← Real.rpow_add hN]
    _ = (T / rmax) * N ^ ((1 + (D : ℝ)) / (D : ℝ)) := by rw [hexp]

/-- Ratio of classical time complexity `N * N_T` to the quantum time-step factor `N_T` is `N`
(Section IV, `main.tex:359`). -/
theorem classical_quantum_speedup_ratio {N NT : ℝ} (hNT : NT ≠ 0) :
    (N * NT) / NT = N :=
  mul_div_cancel_right₀ N hNT

/-- The 1D second-order central-difference advection Hamiltonian satisfies the sparsity formula
`s = 1 + D k` with `D = 1, k = 2` (Section IV, `main.tex:357`). -/
theorem advection_1d_sparsity_matches_formula {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {r : ℝ} (hr : r ≠ 0) :
    matrixSparsity (hamiltonianEmbedding (advectionMatrix N r)) = 1 + 1 * 2 := by
  rw [hamiltonianEmbedding_sparsity, advectionMatrix_sparsity hN hr]

/-- Monotonicity of `x ↦ x / log x` on `[e, ∞)`. -/
private lemma monotoneOn_id_div_log :
    MonotoneOn (fun x : ℝ ↦ x / Real.log x) (Set.Ici (Real.exp 1)) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ici _)
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos 1) hx
    have hlog_ge : 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at this
    exact (continuousAt_id.div (Real.continuousAt_log hx_pos.ne')
      (by linarith)).continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hlog_gt : 1 < Real.log x := by
      have := Real.log_lt_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at this
    exact ((hasDerivAt_id' x).fun_div (Real.hasDerivAt_log hx_pos.ne')
      (by linarith)).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    have hx_pos : 0 < x := lt_trans (Real.exp_pos 1) hx
    have hlog_gt : 1 < Real.log x := by
      have := Real.log_lt_log (Real.exp_pos 1) hx
      rwa [Real.log_exp] at this
    have hd : HasDerivAt (fun t : ℝ ↦ t / Real.log t)
        ((1 * Real.log x - x * x⁻¹) / Real.log x ^ 2) x :=
      (hasDerivAt_id' x).fun_div (Real.hasDerivAt_log hx_pos.ne') (by linarith)
    rw [hd.deriv, mul_inv_cancel₀ hx_pos.ne', one_mul]
    exact div_nonneg (by linarith) (sq_nonneg _)

/-- Quantitative reduction of the Berry et al. (2015) gate count from Eq. (20) to Eq. (21)
(`main.tex:350-356`): when `τ = s * c` with `0 < c ≤ C` (`1 ≤ C`, capturing `‖H‖_max θ = O(1)`),
`berryGateCount (s * c) n ε ≤ (C * (1 + log C)^(7/2)) * berryGateCount s n ε` in the asymptotic
regime `s / ε ≥ e^e`, `s * c / ε ≥ e^e`. -/
theorem berryGateCount_le_of_bounded_hmax {s c C n ε : ℝ} (hs : 0 < s) (hc : 0 < c)
    (hcC : c ≤ C) (hC : 1 ≤ C) (hn : 0 ≤ n) (hε : 0 < ε)
    (hse : Real.exp (Real.exp 1) ≤ s / ε) (hce : Real.exp (Real.exp 1) ≤ s * c / ε) :
    berryGateCount (s * c) n ε ≤
      (C * (1 + Real.log C) ^ ((7 : ℝ) / 2)) * berryGateCount s n ε := by
  set L := Real.log (s / ε)
  set L' := Real.log (s * c / ε)
  set K := 1 + Real.log C
  have hlogC_nn : 0 ≤ Real.log C := Real.log_nonneg hC
  have hK_ge1 : 1 ≤ K := by linarith
  have hK_pos : 0 < K := by linarith
  have he_gt1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
  have hL_ge_e : Real.exp 1 ≤ L := by
    have := Real.log_le_log (Real.exp_pos _) hse
    rwa [Real.log_exp] at this
  have hL'_ge_e : Real.exp 1 ≤ L' := by
    have := Real.log_le_log (Real.exp_pos _) hce
    rwa [Real.log_exp] at this
  have hL_pos : 0 < L := lt_of_lt_of_le (Real.exp_pos 1) hL_ge_e
  have hL'_pos : 0 < L' := lt_of_lt_of_le (Real.exp_pos 1) hL'_ge_e
  have hlogL_ge1 : 1 ≤ Real.log L := by
    have := Real.log_le_log (Real.exp_pos 1) hL_ge_e
    rwa [Real.log_exp] at this
  have hlogL'_ge1 : 1 ≤ Real.log L' := by
    have := Real.log_le_log (Real.exp_pos 1) hL'_ge_e
    rwa [Real.log_exp] at this
  have hL'_le_KL : L' ≤ K * L := by
    have hdiv_le : s * c / ε ≤ C * (s / ε) := by
      have : s * c / ε = c * (s / ε) := by ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hcC (by positivity)
    have hlog_le : L' ≤ Real.log (C * (s / ε)) :=
      Real.log_le_log (by positivity) hdiv_le
    rw [Real.log_mul (by positivity) (by positivity)] at hlog_le
    have hL_ge1 : 1 ≤ L := le_trans he_gt1.le hL_ge_e
    dsimp only [K]
    nlinarith
  have h1 : s * c ≤ C * s := by nlinarith
  have h2 : n + L' ^ ((5 : ℝ) / 2) ≤ K ^ ((5 : ℝ) / 2) * (n + L ^ ((5 : ℝ) / 2)) := by
    have hpow_le : L' ^ ((5 : ℝ) / 2) ≤ (K * L) ^ ((5 : ℝ) / 2) :=
      Real.rpow_le_rpow hL'_pos.le hL'_le_KL (by norm_num)
    rw [Real.mul_rpow hK_pos.le hL_pos.le] at hpow_le
    have hKpow_ge1 : 1 ≤ K ^ ((5 : ℝ) / 2) := Real.one_le_rpow hK_ge1 (by norm_num)
    have hn_le : n ≤ K ^ ((5 : ℝ) / 2) * n := le_mul_of_one_le_left hn hKpow_ge1
    nlinarith
  have h3 : L' / Real.log L' ≤ K * (L / Real.log L) := by
    have hKL_ge_e : Real.exp 1 ≤ K * L := le_trans hL'_ge_e hL'_le_KL
    have hmono : L' / Real.log L' ≤ (K * L) / Real.log (K * L) :=
      monotoneOn_id_div_log hL'_ge_e hKL_ge_e hL'_le_KL
    have hlog_le : Real.log L ≤ Real.log (K * L) :=
      Real.log_le_log hL_pos (le_mul_of_one_le_left hL_pos.le hK_ge1)
    have hdiv_le : (K * L) / Real.log (K * L) ≤ (K * L) / Real.log L :=
      div_le_div_of_nonneg_left (by positivity) (by linarith) hlog_le
    calc L' / Real.log L' ≤ (K * L) / Real.log (K * L) := hmono
      _ ≤ (K * L) / Real.log L := hdiv_le
      _ = K * (L / Real.log L) := by ring
  have h1_nn : 0 ≤ s * c := by positivity
  have h2_nn : 0 ≤ n + L' ^ ((5 : ℝ) / 2) := by positivity
  have h3_nn : 0 ≤ L' / Real.log L' := div_nonneg hL'_pos.le (by linarith)
  have h12 : (s * c) * (n + L' ^ ((5 : ℝ) / 2)) ≤
      (C * s) * (K ^ ((5 : ℝ) / 2) * (n + L ^ ((5 : ℝ) / 2))) :=
    mul_le_mul h1 h2 h2_nn (by positivity)
  have h123 : (s * c) * (n + L' ^ ((5 : ℝ) / 2)) * (L' / Real.log L') ≤
      ((C * s) * (K ^ ((5 : ℝ) / 2) * (n + L ^ ((5 : ℝ) / 2)))) * (K * (L / Real.log L)) :=
    mul_le_mul h12 h3 h3_nn (by positivity)
  have hK72 : K ^ ((5 : ℝ) / 2) * K = K ^ ((7 : ℝ) / 2) := by
    calc K ^ ((5 : ℝ) / 2) * K = K ^ ((5 : ℝ) / 2) * K ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = K ^ (((5 : ℝ) / 2) + 1) := (Real.rpow_add hK_pos _ _).symm
      _ = K ^ ((7 : ℝ) / 2) := by norm_num
  calc berryGateCount (s * c) n ε
      = (s * c) * (n + L' ^ ((5 : ℝ) / 2)) * (L' / Real.log L') := by rfl
    _ ≤ ((C * s) * (K ^ ((5 : ℝ) / 2) * (n + L ^ ((5 : ℝ) / 2)))) * (K * (L / Real.log L)) := h123
    _ = (C * (K ^ ((5 : ℝ) / 2) * K)) *
          (s * (n + L ^ ((5 : ℝ) / 2)) * (L / Real.log L)) := by ring
    _ = (C * K ^ ((7 : ℝ) / 2)) * berryGateCount s n ε := by rw [hK72]; rfl

end ComplexityAnalysis

section LaminarChannelFlow

/-- The Poiseuille CFL profile `r(y) = r_max (4 y (1 - y))` vanishes at the walls `y = 0, 1`,
attains `r_max` at the centerline `y = 1/2`, and satisfies `0 ≤ r(y) ≤ r_max` on `[0, 1]`
(Section V.A, Eqs. (22)-(23), `main.tex:377-380`). -/
theorem poiseuilleCFL_bounds {rmax : ℝ} (hrmax : 0 ≤ rmax) :
    poiseuilleCFL rmax 0 = 0 ∧
      poiseuilleCFL rmax 1 = 0 ∧
      poiseuilleCFL rmax (1 / 2) = rmax ∧
      ∀ y : ℝ, 0 ≤ y → y ≤ 1 → 0 ≤ poiseuilleCFL rmax y ∧ poiseuilleCFL rmax y ≤ rmax := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [poiseuilleCFL_eq]
  · simp [poiseuilleCFL_eq]
  · rw [poiseuilleCFL_eq]; ring
  · intro y hy0 hy1
    rw [poiseuilleCFL_eq]
    have hparab_nn : 0 ≤ 4 * y * (1 - y) := by nlinarith
    have hparab_le : 4 * y * (1 - y) ≤ 1 := by nlinarith [sq_nonneg (2 * y - 1)]
    exact ⟨mul_nonneg hrmax hparab_nn, by nlinarith⟩

/-- Helper integral over one period `[0, 1]` of the shifted sine-wave profile squared:
`∫₀¹ (sin(2 π (x - c)) + 1)² dx = 3 / 2`. -/
private lemma integral_sin_add_one_sq (c : ℝ) :
    ∫ x in (0 : ℝ)..1, (Real.sin (2 * Real.pi * (x - c)) + 1) ^ 2 = 3 / 2 := by
  let F : ℝ → ℝ := fun x ↦
    (3 / 2) * x - Real.sin (4 * Real.pi * (x - c)) / (8 * Real.pi) -
      Real.cos (2 * Real.pi * (x - c)) / Real.pi
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt F ((Real.sin (2 * Real.pi * (x - c)) + 1) ^ 2) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t) (3 / 2) x := by
      simpa using (hasDerivAt_id' x).const_mul (3 / 2 : ℝ)
    have hlin4 : HasDerivAt (fun t : ℝ ↦ 4 * Real.pi * (t - c)) (4 * Real.pi) x := by
      simpa using ((hasDerivAt_id' x).sub_const c).const_mul (4 * Real.pi)
    have hd2 : HasDerivAt (fun t : ℝ ↦ Real.sin (4 * Real.pi * (t - c)) / (8 * Real.pi))
        (Real.cos (4 * Real.pi * (x - c)) * (4 * Real.pi) / (8 * Real.pi)) x := by
      have hcomp := (Real.hasDerivAt_sin (4 * Real.pi * (x - c))).comp x hlin4
      simpa only [Function.comp_def] using hcomp.div_const (8 * Real.pi)
    have hlin2 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * (t - c)) (2 * Real.pi) x := by
      simpa using ((hasDerivAt_id' x).sub_const c).const_mul (2 * Real.pi)
    have hd3 : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * Real.pi * (t - c)) / Real.pi)
        ((-Real.sin (2 * Real.pi * (x - c))) * (2 * Real.pi) / Real.pi) x := by
      have hcomp := (Real.hasDerivAt_cos (2 * Real.pi * (x - c))).comp x hlin2
      simpa only [Function.comp_def] using hcomp.div_const Real.pi
    have hF := (hd1.fun_sub hd2).fun_sub hd3
    have hval : 3 / 2 - Real.cos (4 * Real.pi * (x - c)) * (4 * Real.pi) / (8 * Real.pi) -
        -Real.sin (2 * Real.pi * (x - c)) * (2 * Real.pi) / Real.pi =
        (Real.sin (2 * Real.pi * (x - c)) + 1) ^ 2 := by
      have hcos_dbl : Real.cos (4 * Real.pi * (x - c)) =
          1 - 2 * Real.sin (2 * Real.pi * (x - c)) ^ 2 := by
        have h := Real.cos_two_mul' (2 * Real.pi * (x - c))
        have hsq := Real.sin_sq_add_cos_sq (2 * Real.pi * (x - c))
        rw [show 2 * (2 * Real.pi * (x - c)) = 4 * Real.pi * (x - c) by ring] at h
        linarith
      rw [hcos_dbl]
      field_simp [hpi_ne]
      ring
    simpa only [hval] using hF
  have hint : IntervalIntegrable (fun x : ℝ ↦ (Real.sin (2 * Real.pi * (x - c)) + 1) ^ 2)
      MeasureTheory.volume 0 1 := by
    have hcont : Continuous (fun x : ℝ ↦ (Real.sin (2 * Real.pi * (x - c)) + 1) ^ 2) :=
      ((Real.continuous_sin.comp
        (continuous_const.mul (continuous_id.sub continuous_const))).add continuous_const).pow 2
    exact hcont.intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  dsimp only [F]
  have hsin_per : Real.sin (4 * Real.pi * (1 - c)) = Real.sin (4 * Real.pi * (0 - c)) := by
    rw [show 4 * Real.pi * (1 - c) = (4 * Real.pi * (0 - c) + 2 * Real.pi) + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.sin_add_two_pi]
  have hcos_per : Real.cos (2 * Real.pi * (1 - c)) = Real.cos (2 * Real.pi * (0 - c)) := by
    rw [show 2 * Real.pi * (1 - c) = 2 * Real.pi * (0 - c) + 2 * Real.pi by ring,
      Real.cos_add_two_pi]
  rw [hsin_per, hcos_per]
  ring

/-- The squared `L²[0, 1]` norm of the initial laminar channel-flow profile `φ₀(x) = sin(2π x) + 1`
equals `3 / 2` (Section V.A, Eqs. (24)-(25), `main.tex:382-406`). -/
theorem channelInitial_l2_norm_sq :
    ∫ x in (0 : ℝ)..1, channelInitial x ^ 2 = 3 / 2 := by
  have hfun : (fun x : ℝ ↦ channelInitial x ^ 2) =
      fun x : ℝ ↦ (Real.sin (2 * Real.pi * (x - 0)) + 1) ^ 2 := by
    ext x; simp [channelInitial_eq]
  rw [hfun]
  exact integral_sin_add_one_sq 0

/-- At `t = 0`, `channelAnalytical` reduces to the normalized initial profile
`φ₀(x) / ‖φ₀‖_{L²[0,1]}` (Eq. (25), `main.tex:404-406`). -/
theorem channelAnalytical_initial (u : ℝ → ℝ) (x y : ℝ) :
    channelAnalytical u x y 0 = channelInitial x / Real.sqrt (3 / 2) := by
  simp [channelAnalytical_eq, channelInitial_eq]

/-- The analytical channel-flow profile `φ(x, y, t)` satisfies the 1D advection PDE
`∂φ/∂t + u(y) ∂φ/∂x = 0` everywhere (Eqs. (1), (25), `main.tex:96, 404`). -/
theorem channelAnalytical_pde (u : ℝ → ℝ) (x y t : ℝ) :
    ∃ dt dx : ℝ,
      HasDerivAt (fun t' : ℝ ↦ channelAnalytical u x y t') dt t ∧
      HasDerivAt (fun x' : ℝ ↦ channelAnalytical u x' y t) dx x ∧
      dt + u y * dx = 0 := by
  set c := Real.sqrt (3 / 2)
  refine ⟨-(2 * Real.pi * u y) * Real.cos (2 * Real.pi * (x - u y * t)) / c,
    2 * Real.pi * Real.cos (2 * Real.pi * (x - u y * t)) / c, ?_, ?_, ?_⟩
  · have hlin : HasDerivAt (fun t' : ℝ ↦ 2 * Real.pi * (x - u y * t')) (-(2 * Real.pi * u y)) t
        := by
      have h := ((hasDerivAt_const t x).fun_sub ((hasDerivAt_id' t).const_mul (u y))).const_mul
        (2 * Real.pi)
      have hval : 2 * Real.pi * (0 - u y * 1) = -(2 * Real.pi * u y) := by ring
      simpa only [hval] using h
    have hsin : HasDerivAt (fun t' : ℝ ↦ Real.sin (2 * Real.pi * (x - u y * t')))
        (Real.cos (2 * Real.pi * (x - u y * t)) * -(2 * Real.pi * u y)) t := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (2 * Real.pi * (x - u y * t))).comp t hlin
    have hfull := (hsin.add_const 1).div_const c
    have hfun : (fun t' : ℝ ↦ channelAnalytical u x y t') =
        fun t' : ℝ ↦ (Real.sin (2 * Real.pi * (x - u y * t')) + 1) / c := by
      ext t'; exact channelAnalytical_eq u x y t'
    rw [hfun]
    have hval : Real.cos (2 * Real.pi * (x - u y * t)) * -(2 * Real.pi * u y) / c =
        -(2 * Real.pi * u y) * Real.cos (2 * Real.pi * (x - u y * t)) / c := by ring
    simpa only [hval] using hfull
  · have hlin : HasDerivAt (fun x' : ℝ ↦ 2 * Real.pi * (x' - u y * t)) (2 * Real.pi) x := by
      have h := ((hasDerivAt_id' x).sub_const (u y * t)).const_mul (2 * Real.pi)
      have hval : 2 * Real.pi * 1 = 2 * Real.pi := by ring
      simpa only [hval] using h
    have hsin : HasDerivAt (fun x' : ℝ ↦ Real.sin (2 * Real.pi * (x' - u y * t)))
        (Real.cos (2 * Real.pi * (x - u y * t)) * (2 * Real.pi)) x := by
      simpa only [Function.comp_def] using
        (Real.hasDerivAt_sin (2 * Real.pi * (x - u y * t))).comp x hlin
    have hfull := (hsin.add_const 1).div_const c
    have hfun : (fun x' : ℝ ↦ channelAnalytical u x' y t) =
        fun x' : ℝ ↦ (Real.sin (2 * Real.pi * (x' - u y * t)) + 1) / c := by
      ext x'; exact channelAnalytical_eq u x' y t
    rw [hfun]
    have hval : Real.cos (2 * Real.pi * (x - u y * t)) * (2 * Real.pi) / c =
        2 * Real.pi * Real.cos (2 * Real.pi * (x - u y * t)) / c := by ring
    simpa only [hval] using hfull
  · ring

/-- Horizontal periodicity of the laminar channel-flow analytical solution
(Section V.A, `main.tex:385`). -/
theorem channelAnalytical_periodic (u : ℝ → ℝ) (x y t : ℝ) :
    channelAnalytical u (x + 1) y t = channelAnalytical u x y t := by
  rw [channelAnalytical_eq, channelAnalytical_eq]
  have harg : 2 * Real.pi * (x + 1 - u y * t) = 2 * Real.pi * (x - u y * t) + 2 * Real.pi := by
    ring
  rw [harg, Real.sin_add_two_pi]

/-- No-slip wall Dirichlet invariance: whenever `u(y) = 0` (in particular at the channel walls
`y = 0` and `y = 1` for plane Poiseuille flow), the scalar value at `(x, y)` is invariant in time
(Section V.A, `main.tex:385`). -/
theorem channelAnalytical_wall_dirichlet {u : ℝ → ℝ} {y : ℝ} (hy : u y = 0) (x t : ℝ) :
    channelAnalytical u x y t = channelAnalytical u x y 0 := by
  simp [channelAnalytical_eq, hy]

/-- Unit `L²[0, 1]` norm preservation of the normalized analytical channel-flow solution at every
vertical position `y` and time `t` (Eq. (25), `main.tex:404-407`). -/
theorem channelAnalytical_l2_norm_sq (u : ℝ → ℝ) (y t : ℝ) :
    ∫ x in (0 : ℝ)..1, channelAnalytical u x y t ^ 2 = 1 := by
  have hsq : Real.sqrt (3 / 2) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
  have hfun : (fun x : ℝ ↦ channelAnalytical u x y t ^ 2) =
      fun x : ℝ ↦ (2 / 3 : ℝ) * (Real.sin (2 * Real.pi * (x - u y * t)) + 1) ^ 2 := by
    ext x
    rw [channelAnalytical_eq, div_pow, hsq]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_sin_add_one_sq (u y * t)]
  norm_num

end LaminarChannelFlow

section NonDegenerateWitnesses

/-- Unconditional non-degenerate joint-hypothesis witness for the 4x4 quantum advection algorithm
at `r = 1/4, θ = π/3` on the non-constant unit state `φ = (1/√2, i/√2, 0, 0)`. -/
theorem witness_advection_evolve_and_error :
    ∃ φ : EuclideanSpace ℂ (Fin 4),
      ‖φ‖ = 1 ∧
      φ 0 ≠ φ 1 ∧
      ‖evolveState (advectionMatrix 4 (1 / 4)) (Real.pi / 3) φ‖ = 1 ∧
      minSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3) ≤
        stepSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3) φ ∧
      advectionMatrix 4 (1 / 4) ∉ Matrix.unitaryGroup (Fin 4) ℂ ∧
      matrixSparsity (hamiltonianEmbedding (advectionMatrix 4 (1 / 4))) = 3 ∧
      0 < advectionOverallErrorPerTime (1 / 4) (Real.pi / 3) := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  let φ : EuclideanSpace ℂ (Fin 4) := WithLp.toLp 2 ![c, Complex.I * c, 0, 0]
  have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hnorm_c : ‖c‖ = (Real.sqrt 2)⁻¹ := by
    dsimp only [c]
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsqrt2_pos]
  have hφ_norm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      have h0 : φ 0 = c := rfl
      have h1 : φ 1 = Complex.I * c := rfl
      have h2 : φ 2 = 0 := rfl
      have h3 : φ 3 = 0 := rfl
      rw [h0, h1, h2, h3, norm_mul, Complex.norm_I, one_mul, hnorm_c, norm_zero,
        zero_pow two_ne_zero]
      have h2sq : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
        rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
      rw [h2sq]
      norm_num
    nlinarith [norm_nonneg φ]
  have hφ_ne : φ 0 ≠ φ 1 := by
    intro h
    have h01 : c = Complex.I * c := h
    have hc_ne : c ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.mpr hsqrt2_pos.ne')
    have hI1 : (1 : ℂ) = Complex.I := by
      apply mul_right_cancel₀ hc_ne
      simpa using h01
    have hre := congrArg Complex.re hI1
    norm_num at hre
  have hpi3_pos : (0 : ℝ) < Real.pi / 3 := by positivity
  have herr_pos : 0 < advectionOverallErrorPerTime (1 / 4) (Real.pi / 3) := by
    rw [advectionOverallErrorPerTime_eq_div]
    have hs_gt : (1 : ℝ) < Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1) := by
      have h1 : (1 : ℝ) < (1 / 4 : ℝ) ^ 2 + 1 := by norm_num
      simpa using Real.sqrt_lt_sqrt zero_le_one h1
    have hs_lt : Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1) < 2 := by
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [← h4]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hA_nn :
        0 ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixA (1 / 4) (Real.pi / 3))‖ :=
      norm_nonneg _
    have hI_pos :
        0 < ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixI (1 / 4) (Real.pi / 3))‖ := by
      rw [advection_norm_errorMatrixI_abs]
      have hcos_lt :
          Real.cos ((Real.pi / 3) * Real.sqrt ((1 / 4 : ℝ) ^ 2 + 1)) < Real.cos (Real.pi / 3) :=
        Real.strictAntiOn_cos ⟨hpi3_pos.le, by linarith [Real.pi_pos]⟩
          ⟨by nlinarith [Real.pi_pos, hs_gt], by nlinarith [Real.pi_pos, hs_lt]⟩
          (by nlinarith [Real.pi_pos, hs_gt])
      rw [abs_of_pos (sub_pos.mpr hcos_lt)]
      linarith
    have hP_pos : 0 < minSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3) := by
      rw [advection_minSuccessProb_eq_min]
      apply lt_min
      · exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi hpi3_pos (by linarith [Real.pi_pos]))
      · exact sq_pos_of_pos (Real.sin_pos_of_pos_of_lt_pi
          (by nlinarith [Real.pi_pos, hs_gt]) (by nlinarith [Real.pi_pos, hs_lt]))
    have hP_lt1 : minSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3) < 1 := by
      rw [advection_minSuccessProb_eq_min]
      refine lt_of_le_of_lt (min_le_left _ _) ?_
      rw [Real.sin_pi_div_three, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    have hterm_pos :
        0 < ((1 - minSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3)) /
          minSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3)) *
          ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (advectionErrorMatrixI (1 / 4) (Real.pi / 3))‖ := by
      have hsub : 0 < 1 - minSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3) := by linarith
      exact mul_pos (div_pos hsub hP_pos) hI_pos
    exact div_pos (by linarith) (by norm_num)
  refine ⟨φ, hφ_norm, hφ_ne, ?_, ?_, ?_, ?_, herr_pos⟩
  · rw [evolveState_norm, hφ_norm]
  · exact minSuccessProb_le_stepSuccessProb (advectionMatrix 4 (1 / 4)) (Real.pi / 3) hφ_norm
  · intro hmem
    exact (advectionMatrix_not_unitary (N := 4) (r := 1 / 4) (by decide) (by norm_num)).1
      (by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hmem)
  · simpa using advection_1d_sparsity_matches_formula (N := 4) (by decide) (by norm_num)

/-- Unconditional non-degenerate witness for the heat-equation local minimum at
`r_h = 1/3, θ = π/2`. -/
theorem witness_heat_local_min :
    (6 : ℝ) < heatOverallErrorPerTime (1 / 3) (Real.pi / 2) ∧
      IsLocalMin (fun rh : ℝ ↦ heatOverallErrorPerTime rh (Real.pi / 2)) (1 / 3) :=
  ⟨heat_overallErrorPerTime_one_third_pi_div_two.2.1,
    heat_overallErrorPerTime_isLocalMin_one_third⟩

/-- Unconditional non-degenerate witness for the 2D laminar Poiseuille channel-flow solution. -/
theorem witness_poiseuille_channel :
    let u : ℝ → ℝ := fun y ↦ poiseuilleCFL 1 y
    u (1 / 2) = 1 ∧
      channelAnalytical u (1 / 4) 0 1 = channelAnalytical u (1 / 4) 0 0 ∧
      ∫ x in (0 : ℝ)..1, channelAnalytical u x (1 / 2) 1 ^ 2 = 1 := by
  intro u
  refine ⟨?_, ?_, ?_⟩
  · exact (poiseuilleCFL_bounds zero_le_one).2.2.1
  · exact channelAnalytical_wall_dirichlet (poiseuilleCFL_bounds zero_le_one).1 (1 / 4) 1
  · exact channelAnalytical_l2_norm_sq u (1 / 2) 1

end NonDegenerateWitnesses

end Papers.arxiv_2312_09784
