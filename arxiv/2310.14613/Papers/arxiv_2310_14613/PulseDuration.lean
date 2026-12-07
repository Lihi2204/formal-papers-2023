module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Borisevich, "Optimal Modulation
   Current for Gain-Switching Lasers", arXiv:2310.14613 (v2), https://arxiv.org/abs/2310.14613.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Papers.arxiv_2310_14613.OptimalPrecharge

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Pulse Duration, Energy Efficiency Trade-Off, and Slew-Rate Constraints

This module formalizes Section 2.3 (*Pulse Duration*) of Alex Borisevich's
*Optimal Modulation Current for Gain-Switching Lasers* (`arXiv:2310.14613v2`),
under standard Lean axioms:

1. **Closed-Form Minimal Ohmic Loss $J(T)$**: closed-form evaluation
   $J(T) = \int_0^T I^*(t)^2\,dt = \frac{e^2 V^2 N_{th}^2 \exp(T/\tau_N)}{\tau_N \sinh(T/\tau_N)}$,
   strict antitonicity in pulse duration $T > 0$, the strict lower bound
   $J(T) > 2 e^2 V^2 N_{th}^2 / \tau_N$, and the asymptotic limit as $T \to \infty$.
2. **Peak Optimal Current Asymptotics**: strict lower bound $I^*(T) > 2 I_{th}$ and convergence
   $\lim_{T \to \infty} I^*(T) = 2 I_{th}$ to twice the steady-state threshold current.
3. **Slew-Rate Constraint Analysis**: monotonicity of $\dot I^*(t) = I^*(t)/\tau_N$ on $[0, T]$,
   equivalence of $\sup_{t \in [0, T]} |\dot I^*(t)| \le (dI/dt)_{\max}$ with the terminal condition
   $\dot I^*(T) \le (dI/dt)_{\max}$ and the exact logarithmic threshold
   $T \ge \frac{\tau_N}{2} \ln\left(\frac{B}{B - 2}\right)$ for
   $B = \frac{\tau_N^2}{e V N_{th}} (dI/dt)_{\max} > 2$, sufficiency of the paper's bound
   $T \ge \tau_N \sqrt{B / (B - 2)}$, and an explicit counterexample showing the square-root bound
   is not necessary.
-/

namespace Papers.arxiv_2310_14613

public section

/-! ### Helper Identities for $\exp(u) / \sinh(u)$ -/

private theorem exp_div_sinh_eq_two_div {u : ℝ} (hu : u ≠ 0) :
    Real.exp u / Real.sinh u = 2 / (1 - Real.exp (-2 * u)) := by
  have hsinh : Real.sinh u ≠ 0 := Real.sinh_ne_zero.mpr hu
  have hexp_ne : Real.exp (-u) ≠ 0 := Real.exp_ne_zero (-u)
  have hden : 1 - Real.exp (-2 * u) ≠ 0 := by
    intro hzero
    have h1 : Real.exp (-2 * u) = 1 := (sub_eq_zero.mp hzero).symm
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have hgt : 1 < Real.exp (-2 * u) := Real.one_lt_exp_iff.mpr (by linarith)
      linarith
    · have hlt : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
      linarith
  rw [div_eq_div_iff hsinh hden, Real.sinh_eq]
  calc
    Real.exp u * (1 - Real.exp (-2 * u))
      = Real.exp u - Real.exp u * Real.exp (-2 * u) := by ring
    _ = Real.exp u - Real.exp (u + -2 * u) := by rw [← Real.exp_add]
    _ = Real.exp u - Real.exp (-u) := by ring_nf
    _ = 2 * ((Real.exp u - Real.exp (-u)) / 2) := by ring

private theorem two_lt_exp_div_sinh {u : ℝ} (hu : 0 < u) :
    2 < Real.exp u / Real.sinh u := by
  rw [exp_div_sinh_eq_two_div hu.ne']
  have hexp_pos : 0 < Real.exp (-2 * u) := Real.exp_pos (-2 * u)
  have hexp_lt : Real.exp (-2 * u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rw [lt_div_iff₀ (by linarith)]
  linarith

private theorem exp_div_sinh_strictAnti {u₁ u₂ : ℝ} (hu₁ : 0 < u₁) (hlt : u₁ < u₂) :
    Real.exp u₂ / Real.sinh u₂ < Real.exp u₁ / Real.sinh u₁ := by
  have hu₂ : 0 < u₂ := hu₁.trans hlt
  rw [exp_div_sinh_eq_two_div hu₁.ne', exp_div_sinh_eq_two_div hu₂.ne']
  have he1_lt : Real.exp (-2 * u₁) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have he2_lt : Real.exp (-2 * u₂) < Real.exp (-2 * u₁) :=
    Real.exp_lt_exp.mpr (by linarith)
  exact div_lt_div_of_pos_left two_pos (by linarith) (by linarith)

/-! ### Closed-Form Ohmic Loss $J(T)$ and Asymptotic Efficiency -/

/-- Closed-form resistive ohmic loss
$J(T) = \frac{e^2 V^2 N_{th}^2 \exp(T / \tau_N)}{\tau_N \sinh(T / \tau_N)}$
achieved by the optimal precharge current $I^*$ on $[0, T]$. -/
noncomputable def optimalOhmicLoss (e V τN Nth T : ℝ) : ℝ :=
  (e ^ 2 * V ^ 2 * Nth ^ 2 * Real.exp (T / τN)) / (τN * Real.sinh (T / τN))

theorem optimalOhmicLoss_def :
    optimalOhmicLoss = fun e V τN Nth T ↦
      (e ^ 2 * V ^ 2 * Nth ^ 2 * Real.exp (T / τN)) / (τN * Real.sinh (T / τN)) := by
  rfl

@[simp]
theorem optimalOhmicLoss_apply (e V τN Nth T : ℝ) :
    optimalOhmicLoss e V τN Nth T =
      (e ^ 2 * V ^ 2 * Nth ^ 2 * Real.exp (T / τN)) / (τN * Real.sinh (T / τN)) := by
  rfl

/-- Evaluation of the ohmic loss functional $J(I^*) = \int_0^T I^*(t)^2\,dt$ along the optimal
precharge current profile $I^*$. -/
theorem ohmicLoss_optimalCurrent_eq {τN T : ℝ} (hτ : 0 < τN) (hT : 0 < T) (e V Nth : ℝ) :
    ohmicLoss T (optimalCurrent e V τN Nth T) = optimalOhmicLoss e V τN Nth T := by
  set c : ℝ := e * V * Nth / (τN * Real.sinh (T / τN))
  have hsq : (fun t ↦ (optimalCurrent e V τN Nth T t) ^ 2) =
      fun t ↦ c ^ 2 * Real.exp (2 * t / τN) := by
    ext t
    simp only [optimalCurrent_apply]
    have hexp2 : (Real.exp (t / τN)) ^ 2 = Real.exp (2 * t / τN) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    calc
      (c * Real.exp (t / τN)) ^ 2 = c ^ 2 * (Real.exp (t / τN)) ^ 2 := by ring
      _ = c ^ 2 * Real.exp (2 * t / τN) := by rw [hexp2]
  have hderiv : ∀ t ∈ Set.uIcc 0 T,
      HasDerivAt (fun s ↦ c ^ 2 * (τN / 2) * Real.exp (2 * s / τN))
        (c ^ 2 * Real.exp (2 * t / τN)) t := by
    intro t _
    have harg : HasDerivAt (fun s ↦ 2 * s / τN) (2 / τN) t := by
      simpa using ((hasDerivAt_id t).const_mul (2 : ℝ)).div_const τN
    have hexp := harg.exp
    convert hexp.const_mul (c ^ 2 * (τN / 2)) using 1
    field_simp
  have hint_cont : Continuous (fun t ↦ c ^ 2 * Real.exp (2 * t / τN)) := by
    fun_prop
  simp only [ohmicLoss_apply, optimalOhmicLoss_apply]
  rw [hsq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hint_cont.intervalIntegrable 0 T)]
  have hsinh_ne : Real.sinh (T / τN) ≠ 0 :=
    Real.sinh_ne_zero.mpr (div_ne_zero hT.ne' hτ.ne')
  have hτ_ne : τN ≠ 0 := hτ.ne'
  have hexp_diff : Real.exp (2 * T / τN) - 1 = 2 * Real.exp (T / τN) * Real.sinh (T / τN) := by
    rw [Real.sinh_eq]
    have h2 : Real.exp (2 * T / τN) = Real.exp (T / τN) * Real.exp (T / τN) := by
      rw [← Real.exp_add]
      ring_nf
    have h1 : (1 : ℝ) = Real.exp (T / τN) * Real.exp (-(T / τN)) := by
      rw [← Real.exp_add]
      simp
    rw [h2, h1]
    ring
  simp only [mul_zero, zero_div, Real.exp_zero, mul_one]
  dsimp only [c]
  calc
    (e * V * Nth / (τN * Real.sinh (T / τN))) ^ 2 * (τN / 2) * Real.exp (2 * T / τN) -
        (e * V * Nth / (τN * Real.sinh (T / τN))) ^ 2 * (τN / 2)
      = (e * V * Nth / (τN * Real.sinh (T / τN))) ^ 2 * (τN / 2) *
          (Real.exp (2 * T / τN) - 1) := by ring
    _ = (e * V * Nth / (τN * Real.sinh (T / τN))) ^ 2 * (τN / 2) *
          (2 * Real.exp (T / τN) * Real.sinh (T / τN)) := by rw [hexp_diff]
    _ = (e ^ 2 * V ^ 2 * Nth ^ 2 * Real.exp (T / τN)) / (τN * Real.sinh (T / τN)) := by
          field_simp

/-- Factoring $J(T) = \frac{e^2 V^2 N_{th}^2}{\tau_N} \frac{\exp(T/\tau_N)}{\sinh(T/\tau_N)}$. -/
theorem optimalOhmicLoss_eq_mul_exp_div_sinh (e V τN Nth T : ℝ) :
    optimalOhmicLoss e V τN Nth T =
      (e ^ 2 * V ^ 2 * Nth ^ 2 / τN) * (Real.exp (T / τN) / Real.sinh (T / τN)) := by
  simp only [optimalOhmicLoss_apply]
  ring

/-- Longer pulse durations $T$ strictly decrease the minimal ohmic loss $J(T)$ for positive
physical parameters $e, V, \tau_N, N_{th} > 0$. -/
theorem optimalOhmicLoss_strictAnti {τN e V Nth T₁ T₂ : ℝ}
    (hτ : 0 < τN) (he : 0 < e) (hV : 0 < V) (hNth : 0 < Nth)
    (hT₁ : 0 < T₁) (hlt : T₁ < T₂) :
    optimalOhmicLoss e V τN Nth T₂ < optimalOhmicLoss e V τN Nth T₁ := by
  rw [optimalOhmicLoss_eq_mul_exp_div_sinh, optimalOhmicLoss_eq_mul_exp_div_sinh]
  have hpref : 0 < e ^ 2 * V ^ 2 * Nth ^ 2 / τN := by positivity
  have hu₁ : 0 < T₁ / τN := div_pos hT₁ hτ
  have hult : T₁ / τN < T₂ / τN := div_lt_div_of_pos_right hlt hτ
  exact mul_lt_mul_of_pos_left (exp_div_sinh_strictAnti hu₁ hult) hpref

/-- For every finite pulse duration $T > 0$, the minimal ohmic loss $J(T)$ strictly exceeds the
asymptotic lower bound $J_{\min} = 2 \frac{e^2 V^2 N_{th}^2}{\tau_N}$. -/
theorem optimalOhmicLoss_gt_limit {τN e V Nth T : ℝ}
    (hτ : 0 < τN) (he : 0 < e) (hV : 0 < V) (hNth : 0 < Nth) (hT : 0 < T) :
    2 * (e ^ 2 * V ^ 2 * Nth ^ 2 / τN) < optimalOhmicLoss e V τN Nth T := by
  rw [optimalOhmicLoss_eq_mul_exp_div_sinh]
  have hpref : 0 < e ^ 2 * V ^ 2 * Nth ^ 2 / τN := by positivity
  have hu : 0 < T / τN := div_pos hT hτ
  calc
    2 * (e ^ 2 * V ^ 2 * Nth ^ 2 / τN)
      = (e ^ 2 * V ^ 2 * Nth ^ 2 / τN) * 2 := by ring
    _ < (e ^ 2 * V ^ 2 * Nth ^ 2 / τN) * (Real.exp (T / τN) / Real.sinh (T / τN)) :=
          mul_lt_mul_of_pos_left (two_lt_exp_div_sinh hu) hpref

private theorem tendsto_exp_div_sinh_atTop {τN : ℝ} (hτ : 0 < τN) :
    Filter.Tendsto (fun T ↦ Real.exp (T / τN) / Real.sinh (T / τN))
      Filter.atTop (nhds 2) := by
  have hdiv : Filter.Tendsto (fun T ↦ T / τN) Filter.atTop Filter.atTop :=
    Filter.Tendsto.atTop_div_const hτ Filter.tendsto_id
  have hneg : Filter.Tendsto (fun T ↦ -2 * (T / τN)) Filter.atTop Filter.atBot :=
    Filter.Tendsto.const_mul_atTop_of_neg (by norm_num) hdiv
  have hexp : Filter.Tendsto (fun T ↦ Real.exp (-2 * (T / τN))) Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp hneg
  have hden : Filter.Tendsto (fun T ↦ 1 - Real.exp (-2 * (T / τN))) Filter.atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub hexp
  have hquot : Filter.Tendsto (fun T ↦ 2 / (1 - Real.exp (-2 * (T / τN))))
      Filter.atTop (nhds (2 / 1)) :=
    tendsto_const_nhds.div hden one_ne_zero
  rw [div_one] at hquot
  refine hquot.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with T hT
  exact (exp_div_sinh_eq_two_div (div_ne_zero hT.ne' hτ.ne')).symm

/-- Asymptotic minimal energy loss $J_{\min} = \lim_{T \to \infty} J(T) = 2 \frac{e^2 V^2 N_{th}^2}
{\tau_N}$ in the long-pulse limit. -/
theorem tendsto_optimalOhmicLoss_atTop {τN : ℝ} (hτ : 0 < τN) (e V Nth : ℝ) :
    Filter.Tendsto (fun T ↦ optimalOhmicLoss e V τN Nth T)
      Filter.atTop (nhds (2 * (e ^ 2 * V ^ 2 * Nth ^ 2 / τN))) := by
  have hmul := (tendsto_exp_div_sinh_atTop hτ).const_mul (e ^ 2 * V ^ 2 * Nth ^ 2 / τN)
  have hlim : (e ^ 2 * V ^ 2 * Nth ^ 2 / τN) * 2 = 2 * (e ^ 2 * V ^ 2 * Nth ^ 2 / τN) := by ring
  rw [hlim] at hmul
  refine hmul.congr fun T ↦ ?_
  exact (optimalOhmicLoss_eq_mul_exp_div_sinh e V τN Nth T).symm

/-! ### Peak Optimal Current Asymptotics -/

/-- Factoring the terminal peak current $I^*(T) = I_{th} \frac{\exp(T/\tau_N)}{\sinh(T/\tau_N)}$. -/
theorem optimalPeakCurrent_eq_thresholdCurrent_mul (e V τN Nth T : ℝ) :
    optimalCurrent e V τN Nth T T =
      thresholdCurrent e V τN Nth * (Real.exp (T / τN) / Real.sinh (T / τN)) := by
  simp only [optimalCurrent_apply, thresholdCurrent_apply]
  ring

/-- For every finite pulse duration $T > 0$, the peak optimal current $I^*(T)$ strictly exceeds
twice the steady-state threshold current $2 I_{th}$. -/
theorem optimalPeakCurrent_gt_two_thresholdCurrent {τN e V Nth T : ℝ}
    (hτ : 0 < τN) (he : 0 < e) (hV : 0 < V) (hNth : 0 < Nth) (hT : 0 < T) :
    2 * thresholdCurrent e V τN Nth < optimalCurrent e V τN Nth T T := by
  rw [optimalPeakCurrent_eq_thresholdCurrent_mul]
  have hIth : 0 < thresholdCurrent e V τN Nth := by
    simp only [thresholdCurrent_apply]
    positivity
  have hu : 0 < T / τN := div_pos hT hτ
  calc
    2 * thresholdCurrent e V τN Nth
      = thresholdCurrent e V τN Nth * 2 := by ring
    _ < thresholdCurrent e V τN Nth * (Real.exp (T / τN) / Real.sinh (T / τN)) :=
          mul_lt_mul_of_pos_left (two_lt_exp_div_sinh hu) hIth

/-- As the pulse duration $T \to \infty$, the peak optimal current $I^*(T)$ converges to twice
the steady-state threshold current $2 I_{th} = 2 \frac{e V N_{th}}{\tau_N}$. -/
theorem tendsto_optimalPeakCurrent_atTop {τN : ℝ} (hτ : 0 < τN) (e V Nth : ℝ) :
    Filter.Tendsto (fun T ↦ optimalCurrent e V τN Nth T T)
      Filter.atTop (nhds (2 * thresholdCurrent e V τN Nth)) := by
  have hmul := (tendsto_exp_div_sinh_atTop hτ).const_mul (thresholdCurrent e V τN Nth)
  have hlim : thresholdCurrent e V τN Nth * 2 = 2 * thresholdCurrent e V τN Nth := by ring
  rw [hlim] at hmul
  refine hmul.congr fun T ↦ ?_
  exact (optimalPeakCurrent_eq_thresholdCurrent_mul e V τN Nth T).symm

/-! ### Slew-Rate Constraint and Minimum Pulse Duration -/

/-- Dimensionless slew-rate parameter
$B = \frac{\tau_N^2}{e V N_{th}} (dI/dt)_{\max}$ governing the minimum feasible pulse duration. -/
noncomputable def slewRateParameter (τN e V Nth dIdtMax : ℝ) : ℝ :=
  (τN ^ 2 / (e * V * Nth)) * dIdtMax

theorem slewRateParameter_def :
    slewRateParameter = fun τN e V Nth dIdtMax ↦ (τN ^ 2 / (e * V * Nth)) * dIdtMax := by
  rfl

@[simp]
theorem slewRateParameter_apply (τN e V Nth dIdtMax : ℝ) :
    slewRateParameter τN e V Nth dIdtMax = (τN ^ 2 / (e * V * Nth)) * dIdtMax := by
  rfl

/-- Time derivative $\dot I^*(t) = I^*(t) / \tau_N$ of the optimal precharge current. -/
noncomputable def optimalCurrentDeriv (e V τN Nth T t : ℝ) : ℝ :=
  optimalCurrent e V τN Nth T t / τN

theorem optimalCurrentDeriv_def :
    optimalCurrentDeriv = fun e V τN Nth T t ↦ optimalCurrent e V τN Nth T t / τN := by
  rfl

@[simp]
theorem optimalCurrentDeriv_apply (e V τN Nth T t : ℝ) :
    optimalCurrentDeriv e V τN Nth T t = optimalCurrent e V τN Nth T t / τN := by
  rfl

/-- `optimalCurrentDeriv` is the derivative of `optimalCurrent` for $\tau_N \ne 0$. -/
theorem optimalCurrent_hasDerivAt_deriv {τN : ℝ} (hτ : τN ≠ 0) (e V Nth T t : ℝ) :
    HasDerivAt (optimalCurrent e V τN Nth T) (optimalCurrentDeriv e V τN Nth T t) t := by
  rw [optimalCurrentDeriv_apply]
  exact optimalCurrent_hasDerivAt hτ e V Nth T t

/-- Closed-form terminal slew rate
$\dot I^*(T) = \frac{e V N_{th}}{\tau_N^2 \sinh(T/\tau_N)} \exp(T/\tau_N)$. -/
theorem optimalCurrentDeriv_terminal_eq (e V τN Nth T : ℝ) :
    optimalCurrentDeriv e V τN Nth T T =
      (e * V * Nth / (τN ^ 2 * Real.sinh (T / τN))) * Real.exp (T / τN) := by
  simp only [optimalCurrentDeriv_apply, optimalCurrent_apply]
  ring

/-- Non-negativity and monotonicity bound $0 \le \dot I^*(t) \le \dot I^*(T)$ for all
$t \in [0, T]$. -/
theorem optimalCurrentDeriv_bound_on_Icc {τN e V Nth T t : ℝ}
    (hτ : 0 < τN) (he : 0 ≤ e) (hV : 0 ≤ V) (hNth : 0 ≤ Nth) (hT : 0 < T)
    (ht : t ∈ Set.Icc 0 T) :
    0 ≤ optimalCurrentDeriv e V τN Nth T t ∧
      |optimalCurrentDeriv e V τN Nth T t| ≤ optimalCurrentDeriv e V τN Nth T T := by
  have hsinh : 0 < Real.sinh (T / τN) := Real.sinh_pos_iff.mpr (div_pos hT hτ)
  have hpref : 0 ≤ e * V * Nth / (τN ^ 2 * Real.sinh (T / τN)) := by positivity
  have hnonneg : 0 ≤ optimalCurrentDeriv e V τN Nth T t := by
    simp only [optimalCurrentDeriv_apply, optimalCurrent_apply]
    have hrew : (e * V * Nth / (τN * Real.sinh (T / τN))) * Real.exp (t / τN) / τN =
        (e * V * Nth / (τN ^ 2 * Real.sinh (T / τN))) * Real.exp (t / τN) := by ring
    rw [hrew]
    exact mul_nonneg hpref (Real.exp_nonneg _)
  refine ⟨hnonneg, ?_⟩
  rw [abs_of_nonneg hnonneg, optimalCurrentDeriv_terminal_eq]
  simp only [optimalCurrentDeriv_apply, optimalCurrent_apply]
  have hrew : (e * V * Nth / (τN * Real.sinh (T / τN))) * Real.exp (t / τN) / τN =
      (e * V * Nth / (τN ^ 2 * Real.sinh (T / τN))) * Real.exp (t / τN) := by ring
  rw [hrew]
  have hexp_le : Real.exp (t / τN) ≤ Real.exp (T / τN) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ht.2 hτ.le)
  exact mul_le_mul_of_nonneg_left hexp_le hpref

/-- Because $\dot I^*(t)$ is non-negative and non-decreasing on $[0, T]$, the slew-rate bound
$|\dot I^*(t)| \le (dI/dt)_{\max}$ holds across $[0, T]$ if and only if it holds at $t = T$. -/
theorem slewRate_iff_terminal_bound {τN e V Nth T dIdtMax : ℝ}
    (hτ : 0 < τN) (he : 0 ≤ e) (hV : 0 ≤ V) (hNth : 0 ≤ Nth) (hT : 0 < T) :
    (∀ t ∈ Set.Icc 0 T, |optimalCurrentDeriv e V τN Nth T t| ≤ dIdtMax) ↔
      optimalCurrentDeriv e V τN Nth T T ≤ dIdtMax := by
  constructor
  · intro hall
    have hT_mem : T ∈ Set.Icc 0 T := ⟨hT.le, le_rfl⟩
    have hnonneg := (optimalCurrentDeriv_bound_on_Icc hτ he hV hNth hT hT_mem).1
    have habs := hall T hT_mem
    rwa [abs_of_nonneg hnonneg] at habs
  · intro hterm t ht
    exact (optimalCurrentDeriv_bound_on_Icc hτ he hV hNth hT ht).2.trans hterm

/-- Sharp characterization of the slew-rate feasibility condition for $B > 2$:
$$\forall t \in [0, T],\; |\dot I^*(t)| \le (dI/dt)_{\max} \iff
T \ge \frac{\tau_N}{2} \ln\left(\frac{B}{B - 2}\right).$$ -/
theorem slewRate_iff_pulseDuration_ge_half_log {τN e V Nth T dIdtMax : ℝ}
    (hτ : 0 < τN) (he : 0 < e) (hV : 0 < V) (hNth : 0 < Nth) (hT : 0 < T)
    (hB : 2 < slewRateParameter τN e V Nth dIdtMax) :
    (∀ t ∈ Set.Icc 0 T, |optimalCurrentDeriv e V τN Nth T t| ≤ dIdtMax) ↔
      (τN / 2) * Real.log
        (slewRateParameter τN e V Nth dIdtMax /
          (slewRateParameter τN e V Nth dIdtMax - 2)) ≤ T := by
  set B : ℝ := slewRateParameter τN e V Nth dIdtMax
  have hB_pos : 0 < B := by linarith
  have hBm2_pos : 0 < B - 2 := by linarith
  have hscale_pos : 0 < τN ^ 2 / (e * V * Nth) := by positivity
  have hinv_pos : 0 < e * V * Nth / τN ^ 2 := by positivity
  have hu_pos : 0 < T / τN := div_pos hT hτ
  have hexp_neg_pos : 0 < Real.exp (-2 * (T / τN)) := Real.exp_pos _
  have hexp_neg_lt_one : Real.exp (-2 * (T / τN)) < 1 :=
    Real.exp_lt_one_iff.mpr (by linarith)
  have hden_pos : 0 < 1 - Real.exp (-2 * (T / τN)) := by linarith
  rw [slewRate_iff_terminal_bound hτ he.le hV.le hNth.le hT, optimalCurrentDeriv_terminal_eq]
  have hterm_eq : (e * V * Nth / (τN ^ 2 * Real.sinh (T / τN))) * Real.exp (T / τN) =
      (e * V * Nth / τN ^ 2) * (2 / (1 - Real.exp (-2 * (T / τN)))) := by
    have h1 : (e * V * Nth / (τN ^ 2 * Real.sinh (T / τN))) * Real.exp (T / τN) =
        (e * V * Nth / τN ^ 2) * (Real.exp (T / τN) / Real.sinh (T / τN)) := by ring
    rw [h1, exp_div_sinh_eq_two_div hu_pos.ne']
  rw [hterm_eq]
  have hstep1 : (e * V * Nth / τN ^ 2) * (2 / (1 - Real.exp (-2 * (T / τN)))) ≤ dIdtMax ↔
      2 / (1 - Real.exp (-2 * (T / τN))) ≤ B := by
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hscale_pos.le
      have hcancel : (τN ^ 2 / (e * V * Nth)) *
          ((e * V * Nth / τN ^ 2) * (2 / (1 - Real.exp (-2 * (T / τN))))) =
          2 / (1 - Real.exp (-2 * (T / τN))) := by
        field_simp
      rw [hcancel] at hmul
      exact hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h hinv_pos.le
      have hcancel : (e * V * Nth / τN ^ 2) * B = dIdtMax := by
        dsimp only [B]
        simp only [slewRateParameter_apply]
        field_simp
      rw [hcancel] at hmul
      exact hmul
  have hstep2 : 2 / (1 - Real.exp (-2 * (T / τN))) ≤ B ↔
      Real.exp (-2 * (T / τN)) ≤ (B - 2) / B := by
    rw [div_le_iff₀ hden_pos, le_div_iff₀ hB_pos]
    constructor <;> intro h <;> linarith
  have hstep3 : Real.exp (-2 * (T / τN)) ≤ (B - 2) / B ↔
      B / (B - 2) ≤ Real.exp (2 * (T / τN)) := by
    have hratio_pos : 0 < (B - 2) / B := div_pos hBm2_pos hB_pos
    have hinv_eq : ((B - 2) / B)⁻¹ = B / (B - 2) := inv_div (B - 2) B
    have hexp_inv : (Real.exp (-2 * (T / τN)))⁻¹ = Real.exp (2 * (T / τN)) := by
      rw [← Real.exp_neg]
      ring_nf
    rw [← inv_le_inv₀ hratio_pos hexp_neg_pos, hinv_eq, hexp_inv]
  have hstep4 : B / (B - 2) ≤ Real.exp (2 * (T / τN)) ↔
      (τN / 2) * Real.log (B / (B - 2)) ≤ T := by
    have hratio_pos : 0 < B / (B - 2) := div_pos hB_pos hBm2_pos
    rw [← Real.log_le_iff_le_exp hratio_pos]
    constructor
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (div_nonneg hτ.le zero_le_two)
      have hcancel : (τN / 2) * (2 * (T / τN)) = T := by
        field_simp
      rw [hcancel] at hmul
      exact hmul
    · intro h
      have hmul := mul_le_mul_of_nonneg_left h (div_nonneg zero_le_two hτ.le)
      have hcancel : (2 / τN) * ((τN / 2) * Real.log (B / (B - 2))) =
          Real.log (B / (B - 2)) := by
        field_simp
      have hright : (2 / τN) * T = 2 * (T / τN) := by ring
      rw [hcancel, hright] at hmul
      exact hmul
  exact hstep1.trans (hstep2.trans (hstep3.trans hstep4))

/-- Sufficiency of the paper's pulse-duration criterion
$T \ge \tau_N \sqrt{\frac{B}{B - 2}}$ for satisfying the slew-rate limit on $[0, T]$. -/
theorem slewRate_of_pulseDuration_ge_paper_sqrt {τN e V Nth T dIdtMax : ℝ}
    (hτ : 0 < τN) (he : 0 < e) (hV : 0 < V) (hNth : 0 < Nth) (hT : 0 < T)
    (hB : 2 < slewRateParameter τN e V Nth dIdtMax)
    (hsuff : τN * Real.sqrt
      (slewRateParameter τN e V Nth dIdtMax /
        (slewRateParameter τN e V Nth dIdtMax - 2)) ≤ T) :
    ∀ t ∈ Set.Icc 0 T, |optimalCurrentDeriv e V τN Nth T t| ≤ dIdtMax := by
  rw [slewRate_iff_pulseDuration_ge_half_log hτ he hV hNth hT hB]
  set r : ℝ := slewRateParameter τN e V Nth dIdtMax /
    (slewRateParameter τN e V Nth dIdtMax - 2)
  have hr_pos : 0 < r := by
    dsimp only [r]
    exact div_pos (by linarith) (by linarith)
  set y : ℝ := Real.sqrt r
  have hy_pos : 0 < y := Real.sqrt_pos.mpr hr_pos
  have hy_sq : y ^ 2 = r := Real.sq_sqrt hr_pos.le
  have hlog_le : (1 / 2 : ℝ) * Real.log r ≤ y := by
    rw [← hy_sq, Real.log_pow]
    have h1 : Real.log y ≤ y - 1 := Real.log_le_sub_one_of_pos hy_pos
    push_cast
    linarith
  have hhalf_le : (τN / 2) * Real.log r ≤ τN * y := by
    calc
      (τN / 2) * Real.log r = τN * ((1 / 2 : ℝ) * Real.log r) := by ring
      _ ≤ τN * y := mul_le_mul_of_nonneg_left hlog_le hτ.le
  exact hhalf_le.trans hsuff

/-- The paper's sufficient bound $T \ge \tau_N \sqrt{B / (B - 2)}$ is not necessary: for
$\tau_N = e = V = N_{th} = 1$, $(dI/dt)_{\max} = 100$, and $T = 1/2$, the slew-rate limit holds
everywhere on $[0, T]$ while $T < \tau_N \sqrt{B / (B - 2)}$. -/
theorem slewRate_paper_sqrt_not_necessary :
    let τN : ℝ := 1
    let e : ℝ := 1
    let V : ℝ := 1
    let Nth : ℝ := 1
    let dIdtMax : ℝ := 100
    let T : ℝ := 1 / 2
    (∀ t ∈ Set.Icc 0 T, |optimalCurrentDeriv e V τN Nth T t| ≤ dIdtMax) ∧
      ¬ (τN * Real.sqrt
        (slewRateParameter τN e V Nth dIdtMax /
          (slewRateParameter τN e V Nth dIdtMax - 2)) ≤ T) := by
  dsimp only
  constructor
  · rw [slewRate_iff_terminal_bound zero_lt_one zero_le_one zero_le_one zero_le_one (by norm_num)]
    rw [optimalCurrentDeriv_terminal_eq]
    have hexp_half_pos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
    have hsinh_half : Real.sinh ((1 / 2 : ℝ) / 1) =
        (Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2 := by
      rw [div_one, Real.sinh_eq, Real.exp_neg]
    have hsinh_pos : 0 < Real.sinh ((1 / 2 : ℝ) / 1) :=
      Real.sinh_pos_iff.mpr (by norm_num)
    have he1 : (2 : ℝ) ≤ Real.exp 1 := by
      have h := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hexp_sq : Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) = Real.exp 1 := by
      rw [← Real.exp_add]
      norm_num
    have hinv : Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹ = 1 :=
      mul_inv_cancel₀ hexp_half_pos.ne'
    have hsimpl :
        (1 * 1 * 1 / (1 ^ 2 * Real.sinh ((1 / 2 : ℝ) / 1))) * Real.exp ((1 / 2 : ℝ) / 1) =
          Real.exp (1 / 2 : ℝ) / Real.sinh ((1 / 2 : ℝ) / 1) := by
      simp only [one_pow, one_mul, mul_one, div_one]
      ring
    rw [hsimpl, div_le_iff₀ hsinh_pos, hsinh_half]
    have hmul_eq :
        Real.exp (1 / 2 : ℝ) * (100 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2)) =
          50 * Real.exp 1 - 50 := by
      calc
        Real.exp (1 / 2 : ℝ) * (100 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2))
          = 50 * (Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) -
              Real.exp (1 / 2 : ℝ) * (Real.exp (1 / 2 : ℝ))⁻¹) := by ring
        _ = 50 * (Real.exp 1 - 1) := by rw [hexp_sq, hinv]
        _ = 50 * Real.exp 1 - 50 := by ring
    have hprod_le :
        Real.exp (1 / 2 : ℝ) * Real.exp (1 / 2 : ℝ) ≤
          Real.exp (1 / 2 : ℝ) *
            (100 * ((Real.exp (1 / 2 : ℝ) - (Real.exp (1 / 2 : ℝ))⁻¹) / 2)) := by
      rw [hexp_sq, hmul_eq]
      linarith
    exact le_of_mul_le_mul_left hprod_le hexp_half_pos
  · intro hle
    simp only [slewRateParameter_apply, one_pow, mul_one, div_one, one_mul] at hle
    have hsq := mul_self_le_mul_self (Real.sqrt_nonneg _) hle
    rw [Real.mul_self_sqrt (by norm_num)] at hsq
    norm_num at hsq

end

end Papers.arxiv_2310_14613
