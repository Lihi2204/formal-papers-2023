module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Rybalko, D. M. Semenov, A. L. Fradkov,
   "Synchronization of Morris-Lecar mathematical models of neural activity", arXiv:2311.06955 (v1),
   https://arxiv.org/abs/2311.06955. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.SpeedGradient
public import Papers.arxiv_2311_06955.Defs

import PaperLib.Analysis.ODE.PiecewiseSmooth
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Adaptive Synchronization of Coupled Morris–Lecar Neurons

This module establishes the Lipschitz and damping sector bounds, asymptotic synchronization
theorem, backward uniqueness / impossibility of finite-time exact synchronization, and
counterexample witnesses for *Synchronization of Morris-Lecar mathematical models of neural
activity* by A. V. Rybalko, D. M. Semenov, and A. L. Fradkov (`arXiv:2311.06955v1`).

## Main declarations

* **Lipschitz and sector bounds for Morris–Lecar error nonlinearities**:
  * `ODE.MorrisLecarParams.abs_mInf_sub_le`, `ODE.MorrisLecarParams.abs_nInf_sub_le`
  * `ODE.MorrisLecarParams.voltageLipV`, `ODE.MorrisLecarParams.voltageLipN`,
    `ODE.MorrisLecarParams.gateLipV`, `ODE.MorrisLecarParams.gateLipN`
  * `ODE.MorrisLecarParams.abs_voltageDiff_le`, `ODE.MorrisLecarParams.abs_gateDiff_le`,
    `ODE.MorrisLecarParams.gateDiff_mul_sub_le`
* **Asymptotic synchronization via speed-gradient control**:
  * `ODE.MorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn_of_bounds`
  * `ODE.MorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn_bounded`
  * `ODE.MorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn_Ici_bounded`
* **Backward uniqueness and impossibility of finite-time exact synchronization**:
  * `ODE.MorrisLecarParams.eq_of_isCoupledSolOn_eq_at`,
    `ODE.MorrisLecarParams.ne_of_isCoupledSolOn_of_ne`
  * `ODE.MorrisLecarParams.eq_of_isAdaptiveSyncSolOn_eq_at`,
    `ODE.MorrisLecarParams.ne_of_isAdaptiveSyncSolOn_of_ne`,
    `ODE.MorrisLecarParams.not_eventually_eq_of_isAdaptiveSyncSolOn_of_ne`
  * `ODE.benchmark_init2_never_exact_sync`
* **Refutation witnesses for statement discrepancies**:
  * `ODE.spiralMorrisLecarParams`, `ODE.spiralMorrisLecarParams_def`,
    `ODE.spiralMorrisLecarParams_isPhysical`
  * `ODE.exists_physical_adaptiveSyncSol_lyapunov_deriv_pos_frequently`

## Source correspondence

* Error nonlinearities, boundedness assumptions, quadratic goal convergence, and adaptive
  speed-gradient closed-loop system (`main.tex`, lines 103–148,
  `\label{ML_diff}`, `\label{fin_syst}`) -> `ODE.MorrisLecarParams.abs_voltageDiff_le`,
  `ODE.MorrisLecarParams.abs_gateDiff_le`, `ODE.MorrisLecarParams.gateDiff_mul_sub_le`,
  `ODE.MorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn_bounded`.
* Exact coordinate synchronization and simulation interpretation (`main.tex`, lines 66, 200–202) ->
  `ODE.MorrisLecarParams.eq_of_isAdaptiveSyncSolOn_eq_at`,
  `ODE.MorrisLecarParams.ne_of_isAdaptiveSyncSolOn_of_ne`,
  `ODE.benchmark_init2_never_exact_sync`.

-/

@[expose] public section

open Filter Function Matrix Metric ODE Set Topology

namespace Papers.arxiv_2311_06955

/-! ## 1. Lipschitz and Damping Sector Bounds for Morris–Lecar Error Nonlinearities -/

namespace MorrisLecarParams

/-- Global Lipschitz bound for steady-state calcium activation `p.mInf` whenever `p.v2Tilde ≠ 0`:
$|m(V_1) - m(V_2)| \le \frac{1}{2 |\widetilde{V_2}|} |V_1 - V_2|$. -/
theorem abs_mInf_sub_le (p : MorrisLecarParams) (hv2 : p.v2Tilde ≠ 0) (V₁ V₂ : ℝ) :
    |p.mInf V₁ - p.mInf V₂| ≤ (1 / (2 * |p.v2Tilde|)) * |V₁ - V₂| := by
  have hbound : ∀ V ∈ (univ : Set ℝ),
      ‖1 / (2 * p.v2Tilde * Real.cosh ((V - p.v1Tilde) / p.v2Tilde) ^ 2)‖ ≤
        1 / (2 * |p.v2Tilde|) := fun V _ ↦ by
    have hcosh : 1 ≤ Real.cosh ((V - p.v1Tilde) / p.v2Tilde) ^ 2 := by
      nlinarith [Real.one_le_cosh ((V - p.v1Tilde) / p.v2Tilde)]
    have hpos : 0 < 2 * |p.v2Tilde| := by positivity
    rw [Real.norm_eq_abs, one_div, one_div, abs_inv, abs_mul, abs_mul, abs_of_nonneg two_pos.le,
      abs_of_nonneg (sq_nonneg (Real.cosh ((V - p.v1Tilde) / p.v2Tilde))),
      inv_le_inv₀ (by positivity) hpos]
    exact le_mul_of_one_le_right hpos.le hcosh
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun V _ ↦ (p.hasDerivAt_mInf V).hasDerivWithinAt) hbound (mem_univ V₂) (mem_univ V₁)

/-- Global Lipschitz bound for steady-state potassium activation `p.nInf` whenever `p.v4Tilde ≠ 0`:
$|n(V_1) - n(V_2)| \le \frac{1}{2 |\widetilde{V_4}|} |V_1 - V_2|$. -/
theorem abs_nInf_sub_le (p : MorrisLecarParams) (hv4 : p.v4Tilde ≠ 0) (V₁ V₂ : ℝ) :
    |p.nInf V₁ - p.nInf V₂| ≤ (1 / (2 * |p.v4Tilde|)) * |V₁ - V₂| := by
  have hbound : ∀ V ∈ (univ : Set ℝ),
      ‖1 / (2 * p.v4Tilde * Real.cosh ((V - p.v3Tilde) / p.v4Tilde) ^ 2)‖ ≤
        1 / (2 * |p.v4Tilde|) := fun V _ ↦ by
    have hcosh : 1 ≤ Real.cosh ((V - p.v3Tilde) / p.v4Tilde) ^ 2 := by
      nlinarith [Real.one_le_cosh ((V - p.v3Tilde) / p.v4Tilde)]
    have hpos : 0 < 2 * |p.v4Tilde| := by positivity
    rw [Real.norm_eq_abs, one_div, one_div, abs_inv, abs_mul, abs_mul, abs_of_nonneg two_pos.le,
      abs_of_nonneg (sq_nonneg (Real.cosh ((V - p.v3Tilde) / p.v4Tilde))),
      inv_le_inv₀ (by positivity) hpos]
    exact le_mul_of_one_le_right hpos.le hcosh
  simpa only [Real.norm_eq_abs] using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun V _ ↦ (p.hasDerivAt_nInf V).hasDerivWithinAt) hbound (mem_univ V₂) (mem_univ V₁)

/-- Voltage-error Lipschitz coefficient in `p.voltageDiff` on $|V_1|, |V_2| \le M_V$,
$|N_2| \le M_N$. -/
noncomputable def voltageLipV (p : MorrisLecarParams) (MV MN : ℝ) : ℝ :=
  (1 / p.cap) * (p.gL + p.gCa * (1 + (MV + |p.vCa|) / (2 * |p.v2Tilde|)) + p.gK * MN)

/-- Defining equality for `ODE.MorrisLecarParams.voltageLipV`. -/
theorem voltageLipV_def (p : MorrisLecarParams) (MV MN : ℝ) :
    p.voltageLipV MV MN =
      (1 / p.cap) * (p.gL + p.gCa * (1 + (MV + |p.vCa|) / (2 * |p.v2Tilde|)) + p.gK * MN) :=
  rfl

/-- Nonnegativity of `p.voltageLipV MV MN` under `p.IsPhysical` and `0 ≤ MV`, `0 ≤ MN`. -/
theorem voltageLipV_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical)
    {MV MN : ℝ} (hMV : 0 ≤ MV) (hMN : 0 ≤ MN) : 0 ≤ p.voltageLipV MV MN := by
  rw [voltageLipV_def]
  have := hp.cap_pos; have := hp.gL_pos; have := hp.gCa_nonneg; have := hp.gK_nonneg
  positivity

/-- Gate-error Lipschitz coefficient in `p.voltageDiff` on $|V_1| \le M_V$. -/
noncomputable def voltageLipN (p : MorrisLecarParams) (MV : ℝ) : ℝ :=
  (1 / p.cap) * (p.gK * (MV + |p.vK|))

/-- Defining equality for `ODE.MorrisLecarParams.voltageLipN`. -/
theorem voltageLipN_def (p : MorrisLecarParams) (MV : ℝ) :
    p.voltageLipN MV = (1 / p.cap) * (p.gK * (MV + |p.vK|)) := rfl

/-- Nonnegativity of `p.voltageLipN MV` under `p.IsPhysical` and `0 ≤ MV`. -/
theorem voltageLipN_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical)
    {MV : ℝ} (hMV : 0 ≤ MV) : 0 ≤ p.voltageLipN MV := by
  rw [voltageLipN_def]; have := hp.cap_pos; have := hp.gK_nonneg; positivity

/-- Voltage-error Lipschitz coefficient in `p.gateDiff` on $|V_1|, |V_2| \le M_V$,
$|N_2| \le M_N$. -/
noncomputable def gateLipV (p : MorrisLecarParams) (MV MN : ℝ) : ℝ :=
  p.lam * ((1 / (2 * |p.v4Tilde|)) * Real.cosh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) +
    (1 + MN) * (Real.sinh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) / (2 * |p.v4Tilde|)))

/-- Defining equality for `ODE.MorrisLecarParams.gateLipV`. -/
theorem gateLipV_def (p : MorrisLecarParams) (MV MN : ℝ) :
    p.gateLipV MV MN =
      p.lam * ((1 / (2 * |p.v4Tilde|)) * Real.cosh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) +
        (1 + MN) * (Real.sinh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) / (2 * |p.v4Tilde|))) :=
  rfl

/-- Nonnegativity of `p.gateLipV MV MN` under `p.IsPhysical` and `0 ≤ MV`, `0 ≤ MN`. -/
theorem gateLipV_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical)
    {MV MN : ℝ} (hMV : 0 ≤ MV) (hMN : 0 ≤ MN) : 0 ≤ p.gateLipV MV MN := by
  rw [gateLipV_def]
  have hlam := hp.lam_pos
  have hv4 : 0 < |p.v4Tilde| := abs_pos.mpr hp.v4Tilde_ne_zero
  have hsinh : 0 ≤ Real.sinh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) :=
    Real.sinh_nonneg_iff.mpr (by positivity)
  have hcosh : 0 ≤ Real.cosh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) := (Real.cosh_pos _).le
  positivity

/-- Gate-error Lipschitz coefficient in `p.gateDiff` on $|V_1| \le M_V$. -/
noncomputable def gateLipN (p : MorrisLecarParams) (MV : ℝ) : ℝ :=
  p.lam * Real.cosh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|))

/-- Defining equality for `ODE.MorrisLecarParams.gateLipN`. -/
theorem gateLipN_def (p : MorrisLecarParams) (MV : ℝ) :
    p.gateLipN MV = p.lam * Real.cosh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) := rfl

/-- Nonnegativity of `p.gateLipN MV` under `p.IsPhysical`. -/
theorem gateLipN_nonneg {p : MorrisLecarParams} (hp : p.IsPhysical) (MV : ℝ) :
    0 ≤ p.gateLipN MV := by
  rw [gateLipN_def]
  exact mul_nonneg hp.lam_pos.le (Real.cosh_pos _).le

/-- Linear sector bound on the uncoupled voltage nonlinearity difference `p.voltageDiff`: under
`p.IsPhysical`, whenever $|V_1|, |V_2| \le M_V$ and $|N_2| \le M_N$,
$|p.\mathrm{voltageDiff}\,V_1\,N_1\,V_2\,N_2| \le L_{11} |V_1 - V_2| + L_{12} |N_1 - N_2|$. -/
theorem abs_voltageDiff_le {p : MorrisLecarParams} (hp : p.IsPhysical)
    {MV MN V₁ N₁ V₂ N₂ : ℝ} (hV₁ : |V₁| ≤ MV) (hV₂ : |V₂| ≤ MV) (hN₂ : |N₂| ≤ MN) :
    |p.voltageDiff V₁ N₁ V₂ N₂| ≤
      p.voltageLipV MV MN * |V₁ - V₂| + p.voltageLipN MV * |N₁ - N₂| := by
  have hm_bd : |p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)| ≤
      (1 + (MV + |p.vCa|) / (2 * |p.v2Tilde|)) * |V₁ - V₂| := by
    have hm₁ : |p.mInf V₁| ≤ 1 := by
      rw [abs_of_nonneg (p.mInf_nonneg V₁)]; exact p.mInf_le_one V₁
    have hvCa : |V₂ - p.vCa| ≤ MV + |p.vCa| := (abs_sub _ _).trans (add_le_add hV₂ le_rfl)
    have hmd := p.abs_mInf_sub_le hp.v2Tilde_ne_zero V₁ V₂
    calc |p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)|
        = |p.mInf V₁ * (V₁ - V₂) + (p.mInf V₁ - p.mInf V₂) * (V₂ - p.vCa)| := by ring_nf
      _ ≤ |p.mInf V₁| * |V₁ - V₂| + |p.mInf V₁ - p.mInf V₂| * |V₂ - p.vCa| := by
          simpa only [abs_mul] using
            abs_add_le (p.mInf V₁ * (V₁ - V₂)) ((p.mInf V₁ - p.mInf V₂) * (V₂ - p.vCa))
      _ ≤ 1 * |V₁ - V₂| + ((1 / (2 * |p.v2Tilde|)) * |V₁ - V₂|) * (MV + |p.vCa|) := by gcongr
      _ = (1 + (MV + |p.vCa|) / (2 * |p.v2Tilde|)) * |V₁ - V₂| := by ring
  have hn_bd : |N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK)| ≤
      MN * |V₁ - V₂| + (MV + |p.vK|) * |N₁ - N₂| := by
    have hvK : |V₁ - p.vK| ≤ MV + |p.vK| := (abs_sub _ _).trans (add_le_add hV₁ le_rfl)
    calc |N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK)|
        = |(N₁ - N₂) * (V₁ - p.vK) + N₂ * (V₁ - V₂)| := by ring_nf
      _ ≤ |N₁ - N₂| * |V₁ - p.vK| + |N₂| * |V₁ - V₂| := by
          simpa only [abs_mul] using abs_add_le ((N₁ - N₂) * (V₁ - p.vK)) (N₂ * (V₁ - V₂))
      _ ≤ |N₁ - N₂| * (MV + |p.vK|) + MN * |V₁ - V₂| := by gcongr
      _ = MN * |V₁ - V₂| + (MV + |p.vK|) * |N₁ - N₂| := by ring
  have hdiff : p.voltageDiff V₁ N₁ V₂ N₂ =
      (1 / p.cap) * (-p.gL * (V₁ - V₂) -
        p.gCa * (p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)) -
        p.gK * (N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK))) := by
    rw [voltageDiff_def, voltageRate_def, voltageRate_def]; ring
  have hcap_nn : 0 ≤ 1 / p.cap := (one_div_pos.mpr hp.cap_pos).le
  have hgCa_nn : 0 ≤ p.gCa := hp.gCa_nonneg
  have hgK_nn : 0 ≤ p.gK := hp.gK_nonneg
  rw [hdiff, abs_mul, abs_of_nonneg hcap_nn]
  have hinner : |-p.gL * (V₁ - V₂) -
      p.gCa * (p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)) -
      p.gK * (N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK))| ≤
      p.gL * |V₁ - V₂| + p.gCa * |p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)| +
        p.gK * |N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK)| := by
    have h1 := abs_sub (-p.gL * (V₁ - V₂) -
      p.gCa * (p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)))
      (p.gK * (N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK)))
    have h2 := abs_sub (-p.gL * (V₁ - V₂))
      (p.gCa * (p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)))
    rw [abs_mul, abs_neg, abs_of_nonneg hp.gL_pos.le, abs_mul, abs_of_nonneg hgCa_nn] at h2
    rw [abs_mul, abs_of_nonneg hgK_nn] at h1
    linarith
  calc (1 / p.cap) * |-p.gL * (V₁ - V₂) -
        p.gCa * (p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)) -
        p.gK * (N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK))|
      ≤ (1 / p.cap) * (p.gL * |V₁ - V₂| +
          p.gCa * |p.mInf V₁ * (V₁ - p.vCa) - p.mInf V₂ * (V₂ - p.vCa)| +
          p.gK * |N₁ * (V₁ - p.vK) - N₂ * (V₂ - p.vK)|) :=
        mul_le_mul_of_nonneg_left hinner hcap_nn
    _ ≤ (1 / p.cap) * (p.gL * |V₁ - V₂| +
          p.gCa * ((1 + (MV + |p.vCa|) / (2 * |p.v2Tilde|)) * |V₁ - V₂|) +
          p.gK * (MN * |V₁ - V₂| + (MV + |p.vK|) * |N₁ - N₂|)) := by gcongr
    _ = p.voltageLipV MV MN * |V₁ - V₂| + p.voltageLipN MV * |N₁ - N₂| := by
        rw [voltageLipV_def, voltageLipN_def]; ring

private lemma abs_cosh_sub_le (p : MorrisLecarParams) (hv4 : p.v4Tilde ≠ 0)
    {MV V₁ V₂ : ℝ} (hV₁ : |V₁| ≤ MV) (hV₂ : |V₂| ≤ MV) :
    Real.cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde)) ≤
      Real.cosh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) ∧
    |Real.cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde)) -
        Real.cosh ((V₂ - p.v3Tilde) / (2 * p.v4Tilde))| ≤
      (Real.sinh ((MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)) / (2 * |p.v4Tilde|)) * |V₁ - V₂| := by
  let R : ℝ := (MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)
  let φ : ℝ → ℝ := fun V ↦ Real.cosh ((V - p.v3Tilde) / (2 * p.v4Tilde))
  have harg : ∀ V : ℝ, |V| ≤ MV → |(V - p.v3Tilde) / (2 * p.v4Tilde)| ≤ R := fun V hV ↦ by
    rw [abs_div, abs_mul, abs_of_nonneg (two_pos.le : (0 : ℝ) ≤ 2)]
    exact div_le_div_of_nonneg_right ((abs_sub _ _).trans (add_le_add hV le_rfl)) (by positivity)
  have hcosh₁ : φ V₁ ≤ Real.cosh R := by
    rw [Real.cosh_le_cosh]
    refine (harg V₁ hV₁).trans ?_
    exact le_abs_self R
  have hd : ∀ V : ℝ, HasDerivAt φ
      (Real.sinh ((V - p.v3Tilde) / (2 * p.v4Tilde)) / (2 * p.v4Tilde)) V := fun V ↦ by
    have hu : HasDerivAt (fun w : ℝ ↦ (w - p.v3Tilde) / (2 * p.v4Tilde))
        (1 / (2 * p.v4Tilde)) V :=
      ((hasDerivAt_id' V).sub_const p.v3Tilde).div_const (2 * p.v4Tilde)
    refine ((Real.hasDerivAt_cosh _).comp V hu).congr_deriv ?_
    ring
  have hMV0 : 0 ≤ MV := (abs_nonneg V₁).trans hV₁
  have hbound : ∀ V ∈ closedBall (0 : ℝ) MV,
      ‖Real.sinh ((V - p.v3Tilde) / (2 * p.v4Tilde)) / (2 * p.v4Tilde)‖ ≤
        Real.sinh R / (2 * |p.v4Tilde|) := fun V hV ↦ by
    rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hV
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_of_nonneg (two_pos.le : (0 : ℝ) ≤ 2),
      Real.abs_sinh]
    exact div_le_div_of_nonneg_right (Real.sinh_le_sinh.mpr (harg V hV)) (by positivity)
  have hm := (convex_closedBall (0 : ℝ) MV).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun V _ ↦ (hd V).hasDerivWithinAt) hbound
    (mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using hV₂))
    (mem_closedBall_zero_iff.mpr (by simpa only [Real.norm_eq_abs] using hV₁))
  simpa only [Real.norm_eq_abs] using ⟨hcosh₁, hm⟩

private lemma gate_rem_abs_le {p : MorrisLecarParams} (hp : p.IsPhysical)
    {MV MN V₁ V₂ N₂ : ℝ} (hV₁ : |V₁| ≤ MV) (hV₂ : |V₂| ≤ MV) (hN₂ : |N₂| ≤ MN) :
    p.lam * |(p.nInf V₁ - p.nInf V₂) * Real.cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde)) +
        (p.nInf V₂ - N₂) * (Real.cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde)) -
          Real.cosh ((V₂ - p.v3Tilde) / (2 * p.v4Tilde)))| ≤
      p.gateLipV MV MN * |V₁ - V₂| := by
  let φ₁ : ℝ := Real.cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde))
  let φ₂ : ℝ := Real.cosh ((V₂ - p.v3Tilde) / (2 * p.v4Tilde))
  let R : ℝ := (MV + |p.v3Tilde|) / (2 * |p.v4Tilde|)
  obtain ⟨hφ₁_le, hφ_sub⟩ := p.abs_cosh_sub_le hp.v4Tilde_ne_zero hV₁ hV₂
  have hn_bd : |p.nInf V₂ - N₂| ≤ 1 + MN := by
    have hn₂ : |p.nInf V₂| ≤ 1 := by
      rw [abs_of_nonneg (p.nInf_nonneg V₂)]; exact p.nInf_le_one V₂
    exact (abs_sub _ _).trans (add_le_add hn₂ hN₂)
  have hMN : 0 ≤ 1 + MN := by linarith [abs_nonneg N₂]
  have hn_lip := p.abs_nInf_sub_le hp.v4Tilde_ne_zero V₁ V₂
  have hlam_nn : 0 ≤ p.lam := hp.lam_pos.le
  calc p.lam * |(p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂)|
      ≤ p.lam * (|p.nInf V₁ - p.nInf V₂| * φ₁ + |p.nInf V₂ - N₂| * |φ₁ - φ₂|) := by
        gcongr
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_mul, abs_of_nonneg (Real.cosh_pos _).le]
    _ ≤ p.lam * (((1 / (2 * |p.v4Tilde|)) * |V₁ - V₂|) * Real.cosh R +
          (1 + MN) * ((Real.sinh R / (2 * |p.v4Tilde|)) * |V₁ - V₂|)) := by gcongr
    _ = p.gateLipV MV MN * |V₁ - V₂| := by rw [gateLipV_def]; dsimp [R]; ring

/-- Linear sector bound on the gating nonlinearity difference `p.gateDiff`: under `p.IsPhysical`,
whenever $|V_1|, |V_2| \le M_V$ and $|N_2| \le M_N$,
$|p.\mathrm{gateDiff}\,V_1\,N_1\,V_2\,N_2| \le L_{21} |V_1 - V_2| + L_{22} |N_1 - N_2|$. -/
theorem abs_gateDiff_le {p : MorrisLecarParams} (hp : p.IsPhysical)
    {MV MN V₁ N₁ V₂ N₂ : ℝ} (hV₁ : |V₁| ≤ MV) (hV₂ : |V₂| ≤ MV) (hN₂ : |N₂| ≤ MN) :
    |p.gateDiff V₁ N₁ V₂ N₂| ≤ p.gateLipV MV MN * |V₁ - V₂| + p.gateLipN MV * |N₁ - N₂| := by
  let φ₁ : ℝ := Real.cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde))
  let φ₂ : ℝ := Real.cosh ((V₂ - p.v3Tilde) / (2 * p.v4Tilde))
  have hφ₁_le := (p.abs_cosh_sub_le hp.v4Tilde_ne_zero hV₁ hV₂).1
  have hid : p.gateDiff V₁ N₁ V₂ N₂ = -p.lam * φ₁ * (N₁ - N₂) +
      p.lam * ((p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂)) := by
    rw [gateDiff_def, gateRate_eq_mul_cosh, gateRate_eq_mul_cosh]; dsimp [φ₁, φ₂]; ring
  have hlam_nn : 0 ≤ p.lam := hp.lam_pos.le
  have h1 : |-p.lam * φ₁ * (N₁ - N₂)| ≤ p.gateLipN MV * |N₁ - N₂| := by
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hlam_nn,
      abs_of_nonneg (Real.cosh_pos _).le, gateLipN_def]
    gcongr
  have h2 := p.gate_rem_abs_le hp hV₁ hV₂ hN₂
  calc |p.gateDiff V₁ N₁ V₂ N₂|
      ≤ |-p.lam * φ₁ * (N₁ - N₂)| +
          |p.lam * ((p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂))| := by
        rw [hid]; exact abs_add_le _ _
    _ = |-p.lam * φ₁ * (N₁ - N₂)| +
          p.lam * |(p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂)| := by
        rw [abs_mul p.lam, abs_of_nonneg hlam_nn]
    _ ≤ p.gateLipN MV * |N₁ - N₂| + p.gateLipV MV MN * |V₁ - V₂| := add_le_add h1 h2
    _ = p.gateLipV MV MN * |V₁ - V₂| + p.gateLipN MV * |N₁ - N₂| := add_comm _ _

/-- Strict damping sector bound for the gating difference `p.gateDiff`: under `p.IsPhysical`,
whenever $|V_1|, |V_2| \le M_V$ and $|N_2| \le M_N$,
$(N_1 - N_2) \, p.\mathrm{gateDiff}\,V_1\,N_1\,V_2\,N_2 \le
L_{21} |V_1 - V_2| |N_1 - N_2| - \lambda (N_1 - N_2)^2$. -/
theorem gateDiff_mul_sub_le {p : MorrisLecarParams} (hp : p.IsPhysical)
    {MV MN V₁ N₁ V₂ N₂ : ℝ} (hV₁ : |V₁| ≤ MV) (hV₂ : |V₂| ≤ MV) (hN₂ : |N₂| ≤ MN) :
    (N₁ - N₂) * p.gateDiff V₁ N₁ V₂ N₂ ≤
      p.gateLipV MV MN * |V₁ - V₂| * |N₁ - N₂| - p.lam * (N₁ - N₂) ^ 2 := by
  let φ₁ : ℝ := Real.cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde))
  let φ₂ : ℝ := Real.cosh ((V₂ - p.v3Tilde) / (2 * p.v4Tilde))
  have hid : (N₁ - N₂) * p.gateDiff V₁ N₁ V₂ N₂ = -p.lam * φ₁ * (N₁ - N₂) ^ 2 +
      (N₁ - N₂) * (p.lam * ((p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂))) := by
    rw [gateDiff_def, gateRate_eq_mul_cosh, gateRate_eq_mul_cosh]; dsimp [φ₁, φ₂]; ring
  have h1 : -p.lam * φ₁ * (N₁ - N₂) ^ 2 ≤ -p.lam * (N₁ - N₂) ^ 2 := by
    have := mul_nonneg (mul_nonneg hp.lam_pos.le (sq_nonneg (N₁ - N₂)))
      (sub_nonneg.mpr (Real.one_le_cosh ((V₁ - p.v3Tilde) / (2 * p.v4Tilde))))
    dsimp [φ₁]; linarith
  have h2 : (N₁ - N₂) * (p.lam * ((p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂))) ≤
      p.gateLipV MV MN * |V₁ - V₂| * |N₁ - N₂| := by
    calc (N₁ - N₂) * (p.lam * ((p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂)))
        ≤ |N₁ - N₂| * (p.lam * |(p.nInf V₁ - p.nInf V₂) * φ₁ + (p.nInf V₂ - N₂) * (φ₁ - φ₂)|) := by
          refine (le_abs_self _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hp.lam_pos.le]
      _ ≤ |N₁ - N₂| * (p.gateLipV MV MN * |V₁ - V₂|) :=
          mul_le_mul_of_nonneg_left (p.gate_rem_abs_le hp hV₁ hV₂ hN₂) (abs_nonneg _)
      _ = p.gateLipV MV MN * |V₁ - V₂| * |N₁ - N₂| := by ring
  linarith [hid]

end MorrisLecarParams

/-! ## 2. Asymptotic Synchronization via Speed-Gradient Control -/

namespace MorrisLecarParams

/-- **Asymptotic synchronization of coupled Morris–Lecar neurons under speed-gradient adaptation**:
for biophysical parameters `p.IsPhysical` and `0 < γ`, any closed-loop trajectory
`p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ` that satisfies eventual bounds
`|V₁ t| ≤ MV`, `|V₂ t| ≤ MV`, and `|N₂ t| ≤ MN` for all `t ≥ t₀ + T` achieves asymptotic
coordinate synchronization (`(V₁ t, N₁ t) - (V₂ t, N₂ t) → 0`), decay of `morrisLecarGoal` to `0`,
and monotone bounded convergence of `σ` on `[t₀, ∞)` to a finite asymptotic coupling `σInf`. -/
theorem tendsto_sync_of_isAdaptiveSyncSolOn_of_bounds {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ t₀ T MV MN : ℝ} {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hγ : 0 < γ)
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ)
    (hbdd : ∀ t ≥ t₀ + T, |V₁ t| ≤ MV ∧ |V₂ t| ≤ MV ∧ |N₂ t| ≤ MN) :
    IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ∧
      Tendsto (fun t ↦ V₁ t - V₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ N₁ t - N₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ∧
      MonotoneOn σ (Ici t₀) ∧ BddAbove (σ '' Ici t₀) ∧
      ∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf) := by
  let t₁ : ℝ := max t₀ (t₀ + T)
  have ht₀t₁ : t₀ ≤ t₁ := le_max_left _ _
  have hTt₁ : t₀ + T ≤ t₁ := le_max_right _ _
  have hsub : Ici t₁ ⊆ Ici t₀ := Ici_subset_Ici.mpr ht₀t₁
  have hbd_t₁ : |V₁ t₁| ≤ MV ∧ |V₂ t₁| ≤ MV ∧ |N₂ t₁| ≤ MN := hbdd t₁ hTt₁
  have hMV : 0 ≤ MV := (abs_nonneg _).trans hbd_t₁.1
  have hMN : 0 ≤ MN := (abs_nonneg _).trans hbd_t₁.2.2
  let eV : ℝ → ℝ := fun t ↦ V₁ t - V₂ t
  let eN : ℝ → ℝ := fun t ↦ N₁ t - N₂ t
  let F : ℝ → ℝ := fun t ↦ p.voltageDiff (V₁ t) (N₁ t) (V₂ t) (N₂ t)
  let G : ℝ → ℝ := fun t ↦ p.gateDiff (V₁ t) (N₁ t) (V₂ t) (N₂ t)
  have herr : ∀ t ∈ Ici t₁,
      HasDerivWithinAt eV (F t - 2 * σ t * eV t) (Ici t₁) t ∧
        HasDerivWithinAt eN (G t) (Ici t₁) t := fun t ht ↦ by
    have h := p.hasDerivWithinAt_error_of_isCoupledSolOn hsol.isCoupledSolOn (hsub ht)
    exact ⟨h.1.mono hsub, h.2.mono hsub⟩
  have hσ_t₁ : ∀ t ∈ Ici t₁, HasDerivWithinAt σ (2 * γ * eV t ^ 2) (Ici t₁) t := fun t ht ↦
    (hsol.hasDerivWithinAt_sigma (hsub ht)).mono hsub
  obtain ⟨heV_lim, heN_lim, _, hσ_bdd_t₁, hσ_lim⟩ :=
    tendsto_zero_of_adaptive_coupled_planar
      (e₁ := eV) (e₂ := eN) (σ := σ) (F := F) (G := G) (t₀ := t₁) (γ := γ)
      (L₁₁ := p.voltageLipV MV MN) (L₁₂ := p.voltageLipN MV)
      (L₂₁ := p.gateLipV MV MN) (L₂₂ := p.gateLipN MV) (α := p.lam)
      hγ (p.voltageLipV_nonneg hp hMV hMN) (p.voltageLipN_nonneg hp hMV)
      (p.gateLipV_nonneg hp hMV hMN) (p.gateLipN_nonneg hp MV) hp.lam_pos
      (fun t ht ↦ (herr t ht).1) (fun t ht ↦ (herr t ht).2) hσ_t₁
      (fun t ht ↦ by
        obtain ⟨hV₁, hV₂, hN₂⟩ := hbdd t (hTt₁.trans ht)
        exact p.abs_voltageDiff_le hp hV₁ hV₂ hN₂)
      (fun t ht ↦ by
        obtain ⟨hV₁, hV₂, hN₂⟩ := hbdd t (hTt₁.trans ht)
        exact p.abs_gateDiff_le hp hV₁ hV₂ hN₂)
      (fun t ht ↦ by
        obtain ⟨hV₁, hV₂, hN₂⟩ := hbdd t (hTt₁.trans ht)
        exact p.gateDiff_mul_sub_le hp hV₁ hV₂ hN₂)
  have hσ_mono : MonotoneOn σ (Ici t₀) := by
    have hσc : ContinuousOn (fun t ↦ -σ t) (Ici t₀) :=
      fun t ht ↦ (hsol.hasDerivWithinAt_sigma ht).neg.continuousWithinAt
    intro a ha b _ hab
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul
      (V := fun t ↦ -σ t) (V' := fun t ↦ -(2 * γ * (V₁ t - V₂ t) ^ 2)) (a := a) (lam := 0)
      (hσc.mono (Ici_subset_Ici.mpr ha))
      (fun s hs ↦ ((hsol.hasDerivWithinAt_sigma (ha.trans hs)).neg).mono
        (Ici_subset_Ici.mpr (ha.trans hs)))
      (fun s _ ↦ by simp only [neg_zero, zero_mul]; exact neg_nonpos.mpr (by positivity))
      hab
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one] at hle
    linarith
  have hσ_bdd : BddAbove (σ '' Ici t₀) := by
    obtain ⟨B, hB⟩ := hσ_bdd_t₁
    refine ⟨max B (σ t₁), ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    rcases le_total t t₁ with hle | hge
    · exact (hσ_mono ht ht₀t₁ hle).trans (le_max_right _ _)
    · exact (hB ⟨t, hge, rfl⟩).trans (le_max_left _ _)
  have hsync : IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) :=
    isAsymptoticallyCoordSynchronized_prod_iff.mpr ⟨heV_lim, heN_lim⟩
  have hgoal : Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) :=
    tendsto_morrisLecarGoal_zero_iff.mpr ⟨heV_lim, heN_lim⟩
  exact ⟨hsync, heV_lim, heN_lim, hgoal, hσ_mono, hσ_bdd, hσ_lim⟩

/-- **Asymptotic synchronization under four-coordinate eventual bounds**: under `p.IsPhysical` and
`0 < γ`, if a closed-loop trajectory `p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ` satisfies
$|V_1(t)| \le M_1$, $|V_2(t)| \le M_2$, $|N_1(t)| \le M_3$, and $|N_2(t)| \le M_4$ for all
$t \ge t_0 + T$, then $(V_1, N_1)$ and $(V_2, N_2)$ synchronize asymptotically,
`morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t) → 0`, and `σ` converges monotonically to a finite
limit on `[t₀, ∞)`. -/
theorem tendsto_sync_of_isAdaptiveSyncSolOn_bounded {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ t₀ T M₁ M₂ M₃ M₄ : ℝ} {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hγ : 0 < γ)
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ)
    (hbdd : ∀ t ≥ t₀ + T, |V₁ t| ≤ M₁ ∧ |V₂ t| ≤ M₂ ∧ |N₁ t| ≤ M₃ ∧ |N₂ t| ≤ M₄) :
    IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ∧
      Tendsto (fun t ↦ V₁ t - V₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ N₁ t - N₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ∧
      MonotoneOn σ (Ici t₀) ∧ BddAbove (σ '' Ici t₀) ∧
      ∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf) := by
  refine p.tendsto_sync_of_isAdaptiveSyncSolOn_of_bounds hp hγ hsol (T := T)
    (MV := max M₁ M₂) (MN := max M₃ M₄) fun t ht ↦
    ⟨(hbdd t ht).1.trans (le_max_left M₁ M₂), (hbdd t ht).2.1.trans (le_max_right M₁ M₂),
      (hbdd t ht).2.2.2.trans (le_max_right M₃ M₄)⟩

/-- Uniform-on-`[0, ∞)` specialization of
`ODE.MorrisLecarParams.tendsto_sync_of_isAdaptiveSyncSolOn_bounded`. -/
theorem tendsto_sync_of_isAdaptiveSyncSolOn_Ici_bounded {p : MorrisLecarParams} (hp : p.IsPhysical)
    {γ M₁ M₂ M₃ M₄ : ℝ} {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} (hγ : 0 < γ)
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ)
    (hbdd : ∀ t ≥ (0 : ℝ), |V₁ t| ≤ M₁ ∧ |V₂ t| ≤ M₂ ∧ |N₁ t| ≤ M₃ ∧ |N₂ t| ≤ M₄) :
    IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ∧
      Tendsto (fun t ↦ V₁ t - V₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ N₁ t - N₂ t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ∧
      MonotoneOn σ (Ici 0) ∧ BddAbove (σ '' Ici 0) ∧
      ∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf) :=
  p.tendsto_sync_of_isAdaptiveSyncSolOn_bounded hp hγ hsol (T := 0) fun t ht ↦
    hbdd t (by simpa only [add_zero] using ht)

end MorrisLecarParams

/-! ## 3. Backward Uniqueness and Exclusion of Finite-Time Exact Synchronization -/

namespace MorrisLecarParams

private noncomputable def voltageProjMap : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod 0

private lemma isCoupledSolOn_deriv_prod {p : MorrisLecarParams} {s : Set ℝ}
    {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} (hsol : p.IsCoupledSolOn s σ V₁ N₁ V₂ N₂) :
    (∀ t ∈ s, HasDerivWithinAt (fun u ↦ (V₁ u, N₁ u))
      (p.singleField (V₁ t, N₁ t) + σ t • voltageProjMap ((V₂ t, N₂ t) - (V₁ t, N₁ t))) s t) ∧
    (∀ t ∈ s, HasDerivWithinAt (fun u ↦ (V₂ u, N₂ u))
      (p.singleField (V₂ t, N₂ t) + σ t • voltageProjMap ((V₁ t, N₁ t) - (V₂ t, N₂ t))) s t) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · obtain ⟨hV₁, hN₁, _, _⟩ := (isCoupledSolOn_iff.mp hsol) t ht
    have h1 : HasDerivWithinAt (fun u ↦ (V₁ u, N₁ u))
        (p.voltageRate (V₁ t) (N₁ t) + σ t * (V₂ t - V₁ t), p.gateRate (V₁ t) (N₁ t)) s t :=
      hV₁.prodMk hN₁
    exact h1.congr_deriv (by ext <;> simp [singleField_fst, singleField_snd, voltageProjMap])
  · obtain ⟨_, _, hV₂, hN₂⟩ := (isCoupledSolOn_iff.mp hsol) t ht
    have h2 : HasDerivWithinAt (fun u ↦ (V₂ u, N₂ u))
        (p.voltageRate (V₂ t) (N₂ t) + σ t * (V₁ t - V₂ t), p.gateRate (V₂ t) (N₂ t)) s t :=
      hV₂.prodMk hN₂
    exact h2.congr_deriv (by ext <;> simp [singleField_fst, singleField_snd, voltageProjMap])

/-- **Backward uniqueness of exact synchronization for coupled Morris–Lecar neurons**: for any
parameter vector `p`, continuous coupling trajectory `σ` on `[t₀, ∞)`, and coupled solution
`p.IsCoupledSolOn (Ici t₀) σ V₁ N₁ V₂ N₂`, agreement `(V₁ T, N₁ T) = (V₂ T, N₂ T)` at any
`T ≥ t₀` forces identical trajectories on `[t₀, T]` and identical initial states at `t₀`. -/
theorem eq_of_isCoupledSolOn_eq_at {p : MorrisLecarParams} {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} {t₀ T : ℝ}
    (hσ : ContinuousOn σ (Ici t₀)) (hsol : p.IsCoupledSolOn (Ici t₀) σ V₁ N₁ V₂ N₂)
    (hT : t₀ ≤ T) (heqT : (V₁ T, N₁ T) = (V₂ T, N₂ T)) :
    EqOn (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) (Icc t₀ T) ∧
      (V₁ t₀, N₁ t₀) = (V₂ t₀, N₂ t₀) :=
  let ⟨hx₁, hx₂⟩ := p.isCoupledSolOn_deriv_prod hsol
  eq_of_coupled_locallyLipschitz_eq_at_Ici p.locallyLipschitz_singleField hσ hx₁ hx₂ hT heqT

/-- **Exclusion of finite-time exact synchronization for coupled Morris–Lecar neurons**: if
`(V₁ t₀, N₁ t₀) ≠ (V₂ t₀, N₂ t₀)`, then along any coupled trajectory with continuous coupling `σ`
on `[t₀, ∞)`, the neuron states stay strictly distinct and `0 < morrisLecarGoal (V₁ t - V₂ t)
(N₁ t - N₂ t)` for every `t ≥ t₀`. -/
theorem ne_of_isCoupledSolOn_of_ne {p : MorrisLecarParams} {σ V₁ N₁ V₂ N₂ : ℝ → ℝ} {t₀ : ℝ}
    (hσ : ContinuousOn σ (Ici t₀)) (hsol : p.IsCoupledSolOn (Ici t₀) σ V₁ N₁ V₂ N₂)
    (hne : (V₁ t₀, N₁ t₀) ≠ (V₂ t₀, N₂ t₀)) {t : ℝ} (ht : t ∈ Ici t₀) :
    (V₁ t, N₁ t) ≠ (V₂ t, N₂ t) ∧ 0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t) := by
  obtain ⟨hx₁, hx₂⟩ := p.isCoupledSolOn_deriv_prod hsol
  have hne_t := (ne_of_coupled_locallyLipschitz_of_ne_Ici p.locallyLipschitz_singleField hσ
    hx₁ hx₂ hne ht).1
  refine ⟨hne_t, lt_of_le_of_ne (morrisLecarGoal_nonneg _ _) fun h0 ↦ ?_⟩
  obtain ⟨hV, hN⟩ := morrisLecarGoal_eq_zero_iff.mp h0.symm
  exact hne_t (Prod.ext (sub_eq_zero.mp hV) (sub_eq_zero.mp hN))

/-- **Backward uniqueness for adaptive Morris–Lecar trajectories**: along any
`p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ`, agreement `(V₁ T, N₁ T) = (V₂ T, N₂ T)` at any
`T ≥ t₀` forces identical trajectories on `[t₀, T]` and identical initial states at `t₀`. -/
theorem eq_of_isAdaptiveSyncSolOn_eq_at {p : MorrisLecarParams} {γ : ℝ}
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} {t₀ T : ℝ}
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ)
    (hT : t₀ ≤ T) (heqT : (V₁ T, N₁ T) = (V₂ T, N₂ T)) :
    EqOn (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) (Icc t₀ T) ∧
      (V₁ t₀, N₁ t₀) = (V₂ t₀, N₂ t₀) :=
  p.eq_of_isCoupledSolOn_eq_at
    (fun _ ht ↦ (hsol.hasDerivWithinAt_sigma ht).continuousWithinAt) hsol.isCoupledSolOn hT heqT

/-- **Impossibility of finite-time exact synchronization under adaptive coupling**: for any
`p : MorrisLecarParams`, `γ : ℝ`, and `p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ`, distinct
initial states `(V₁ t₀, N₁ t₀) ≠ (V₂ t₀, N₂ t₀)` remain distinct with strictly positive quadratic
goal error `0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)` for every finite `t ≥ t₀`. -/
theorem ne_of_isAdaptiveSyncSolOn_of_ne {p : MorrisLecarParams} {γ : ℝ}
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ} {t₀ : ℝ}
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici t₀) V₁ N₁ V₂ N₂ σ)
    (hne : (V₁ t₀, N₁ t₀) ≠ (V₂ t₀, N₂ t₀)) {t : ℝ} (ht : t ∈ Ici t₀) :
    (V₁ t, N₁ t) ≠ (V₂ t, N₂ t) ∧ 0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t) :=
  p.ne_of_isCoupledSolOn_of_ne
    (fun _ ht ↦ (hsol.hasDerivWithinAt_sigma ht).continuousWithinAt) hsol.isCoupledSolOn hne ht

/-- Along any adaptive trajectory on `[0, ∞)` with distinct initial states, exact synchronization
never holds at any finite time `t ≥ 0` and never holds eventually on `[T, ∞)`. -/
theorem not_eventually_eq_of_isAdaptiveSyncSolOn_of_ne {p : MorrisLecarParams} {γ : ℝ}
    {V₁ N₁ V₂ N₂ σ : ℝ → ℝ}
    (hsol : p.IsAdaptiveSyncSolOn γ (Ici 0) V₁ N₁ V₂ N₂ σ)
    (hne : (V₁ 0, N₁ 0) ≠ (V₂ 0, N₂ 0)) :
    (∀ t ≥ (0 : ℝ), (V₁ t, N₁ t) ≠ (V₂ t, N₂ t)) ∧
      (∀ t ≥ (0 : ℝ), 0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) ∧
      ¬ ∃ T ≥ (0 : ℝ), ∀ t ≥ T, (V₁ t, N₁ t) = (V₂ t, N₂ t) :=
  ⟨fun _ ht ↦ (p.ne_of_isAdaptiveSyncSolOn_of_ne hsol hne ht).1,
   fun _ ht ↦ (p.ne_of_isAdaptiveSyncSolOn_of_ne hsol hne ht).2,
   fun ⟨T, hT, heq⟩ ↦ (p.ne_of_isAdaptiveSyncSolOn_of_ne hsol hne hT).1 (heq T le_rfl)⟩

end MorrisLecarParams

/-- For any closed-loop trajectory starting at the coupled benchmark configuration
`(benchmarkMorrisLecarParams, init2AdaptiveState, init2Gamma)`, the two neuron states remain
distinct with strictly positive goal error at every finite time `t ≥ 0`, and zero-shift
coordinate synchronization fails. -/
theorem benchmark_init2_never_exact_sync {V₁ N₁ V₂ N₂ σ : ℝ → ℝ}
    (hsol : benchmarkMorrisLecarParams.IsAdaptiveSyncSolOn init2Gamma (Ici 0) V₁ N₁ V₂ N₂ σ)
    (hinit : ((V₁ 0, N₁ 0), (V₂ 0, N₂ 0), σ 0) = init2AdaptiveState) :
    (∀ t ≥ (0 : ℝ), (V₁ t, N₁ t) ≠ (V₂ t, N₂ t)) ∧
      (∀ t ≥ (0 : ℝ), 0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) ∧
      ¬ ∀ t ≥ (0 : ℝ), (V₁ t, N₁ t) = (V₂ t, N₂ t) := by
  have hne : (V₁ 0, N₁ 0) ≠ (V₂ 0, N₂ 0) := fun h ↦
    init2_voltage_ne ((congrArg (fun z ↦ z.1.1) hinit).symm.trans
      ((congrArg Prod.fst h).trans (congrArg (fun z ↦ z.2.1.1) hinit)))
  obtain ⟨hne_all, hpos_all, _⟩ :=
    benchmarkMorrisLecarParams.not_eventually_eq_of_isAdaptiveSyncSolOn_of_ne hsol hne
  exact ⟨hne_all, hpos_all, fun heq ↦ hne (heq 0 le_rfl)⟩

/-! ## 4. Refutation Witnesses for Statement Discrepancies -/

/-- Biophysical Morris–Lecar parameter vector with an exponentially stable spiral equilibrium at
`(0, 1 / 2)` used to test asymptotic monotonicity of the Lyapunov goal derivative. -/
noncomputable def spiralMorrisLecarParams : MorrisLecarParams :=
  { cap := 1, gCa := 2, gK := 4, gL := 2, vCa := 1, vK := -4, vL := -1,
    extCurrent := 9, v1Tilde := 0, v2Tilde := 1, v3Tilde := 0, v4Tilde := 1 / 2, lam := 1 }

/-- Defining equality for `ODE.spiralMorrisLecarParams`. -/
theorem spiralMorrisLecarParams_def :
    spiralMorrisLecarParams =
      { cap := 1, gCa := 2, gK := 4, gL := 2, vCa := 1, vK := -4, vL := -1,
        extCurrent := 9, v1Tilde := 0, v2Tilde := 1, v3Tilde := 0, v4Tilde := 1 / 2,
        lam := 1 } := rfl

/-- `ODE.spiralMorrisLecarParams` satisfies all biophysical admissibility conditions
`IsPhysical`. -/
theorem spiralMorrisLecarParams_isPhysical : spiralMorrisLecarParams.IsPhysical := by
  rw [MorrisLecarParams.isPhysical_iff, spiralMorrisLecarParams_def]; norm_num

private def spiralMs : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => -4 | 0, 1 => -16 | 1, 0 => 1 | 1, 1 => -1

private def spiralMd : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with | 0, 0 => -6 | 0, 1 => -16 | 1, 0 => 1 | 1, 1 => -1

private noncomputable def spiralLin : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  ((-4 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ - (16 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.fst ℝ ℝ ℝ - ContinuousLinearMap.snd ℝ ℝ ℝ)

private lemma spiralLin_apply (x : ℝ × ℝ) :
    spiralLin x = (-4 * x.1 - 16 * x.2, x.1 - x.2) := by
  ext <;> simp [spiralLin]

private lemma spiral_equilibrium :
    spiralMorrisLecarParams.singleField (0, 1 / 2) = (0, 0) := by
  rw [MorrisLecarParams.singleField_def, MorrisLecarParams.voltageRate_def,
    MorrisLecarParams.gateRate_def, MorrisLecarParams.mInf_def, MorrisLecarParams.nInf_def,
    MorrisLecarParams.tauN_def, spiralMorrisLecarParams_def]
  norm_num

private lemma spiral_hasFDerivAt :
    HasFDerivAt spiralMorrisLecarParams.singleField spiralLin (0, 1 / 2) := by
  let xStar : ℝ × ℝ := (0, 1 / 2)
  let fst := ContinuousLinearMap.fst ℝ ℝ ℝ; let snd := ContinuousLinearMap.snd ℝ ℝ ℝ
  have hfst : HasFDerivAt (fun x : ℝ × ℝ ↦ x.1) fst xStar := hasFDerivAt_fst
  have hsnd : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2) snd xStar := hasFDerivAt_snd
  have hm0 : spiralMorrisLecarParams.mInf 0 = 1 / 2 := by
    rw [MorrisLecarParams.mInf_def, spiralMorrisLecarParams_def]; norm_num
  have hm'0 : HasDerivAt spiralMorrisLecarParams.mInf (1 / 2 : ℝ) xStar.1 :=
    (spiralMorrisLecarParams.hasDerivAt_mInf 0).congr_deriv
      (by rw [spiralMorrisLecarParams_def]; norm_num)
  have hm : HasFDerivAt (fun x : ℝ × ℝ ↦ spiralMorrisLecarParams.mInf x.1)
      ((1 / 2 : ℝ) • fst) xStar :=
    (hm'0.comp_hasFDerivAt xStar hfst).congr_fderiv (by ext <;> simp [fst])
  have hm_prod : HasFDerivAt (fun x : ℝ × ℝ ↦ spiralMorrisLecarParams.mInf x.1 * (x.1 - 1))
      0 xStar :=
    (hm.mul (hfst.sub_const 1)).congr_fderiv (by rw [hm0]; ext <;> simp [xStar, fst])
  have hN_prod : HasFDerivAt (fun x : ℝ × ℝ ↦ x.2 * (x.1 - (-4)))
      ((1 / 2 : ℝ) • fst + (4 : ℝ) • snd) xStar :=
    (hsnd.mul (hfst.sub_const (-4))).congr_fderiv (by ext <;> simp [xStar, fst, snd])
  have hv_rate : HasFDerivAt (fun x : ℝ × ℝ ↦ spiralMorrisLecarParams.voltageRate x.1 x.2)
      ((-4 : ℝ) • fst - (16 : ℝ) • snd) xStar := by
    rw [show (fun x : ℝ × ℝ ↦ spiralMorrisLecarParams.voltageRate x.1 x.2) =
        fun x ↦ 1 * (-2 * (x.1 - (-1)) - 2 * (spiralMorrisLecarParams.mInf x.1 * (x.1 - 1)) -
          4 * (x.2 * (x.1 - (-4))) + 9) by
      ext x; rw [MorrisLecarParams.voltageRate_def, spiralMorrisLecarParams_def]; ring]
    exact (((((hfst.sub_const (-1)).const_mul (-2)).sub (hm_prod.const_mul 2)).sub
      (hN_prod.const_mul 4)).add_const 9 |>.const_mul 1).congr_fderiv
      (by ext <;> simp [fst, snd] <;> ring)
  have hn'0 : HasDerivAt spiralMorrisLecarParams.nInf 1 xStar.1 :=
    (spiralMorrisLecarParams.hasDerivAt_nInf 0).congr_deriv
      (by rw [spiralMorrisLecarParams_def]; norm_num)
  have hn : HasFDerivAt (fun x : ℝ × ℝ ↦ spiralMorrisLecarParams.nInf x.1) fst xStar :=
    (hn'0.comp_hasFDerivAt xStar hfst).congr_fderiv (by ext <;> simp [fst])
  have hc0 : HasDerivAt Real.cosh 0 xStar.1 := by
    simpa [xStar, Real.sinh_zero] using Real.hasDerivAt_cosh 0
  have hcosh : HasFDerivAt (fun x : ℝ × ℝ ↦ Real.cosh x.1) 0 xStar :=
    (hc0.comp_hasFDerivAt xStar hfst).congr_fderiv (by ext <;> simp)
  have hg_rate : HasFDerivAt (fun x : ℝ × ℝ ↦ spiralMorrisLecarParams.gateRate x.1 x.2)
      (fst - snd) xStar := by
    rw [show (fun x : ℝ × ℝ ↦ spiralMorrisLecarParams.gateRate x.1 x.2) =
        fun x ↦ (spiralMorrisLecarParams.nInf x.1 - x.2) * Real.cosh x.1 by
      ext x; rw [MorrisLecarParams.gateRate_eq_mul_cosh, spiralMorrisLecarParams_def]; ring_nf]
    exact ((hn.sub hsnd).mul hcosh).congr_fderiv (by ext <;> simp [xStar, fst, snd])
  rw [show spiralMorrisLecarParams.singleField = fun x : ℝ × ℝ ↦
      (spiralMorrisLecarParams.voltageRate x.1 x.2, spiralMorrisLecarParams.gateRate x.1 x.2) by
    ext x <;> simp [MorrisLecarParams.singleField_fst, MorrisLecarParams.singleField_snd]]
  exact hv_rate.prodMk hg_rate

private lemma spiral_exists_lip_rem {η : ℝ} (hη : 0 < η) :
    ∃ r > (0 : ℝ),
      (∀ x₁ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r,
        ‖spiralMorrisLecarParams.singleField x₁ - spiralLin (x₁ - (0, 1 / 2))‖ ≤
          η * ‖x₁ - (0, 1 / 2)‖) ∧
      (∀ x₁ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r,
        ∀ x₂ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r,
          ‖(spiralMorrisLecarParams.singleField x₁ - spiralMorrisLecarParams.singleField x₂) -
            spiralLin (x₁ - x₂)‖ ≤ η * ‖x₁ - x₂‖) := by
  let xStar : ℝ × ℝ := (0, 1 / 2)
  have hcont : ContinuousAt (fderiv ℝ spiralMorrisLecarParams.singleField) xStar :=
    (spiralMorrisLecarParams.contDiff_singleField.contDiffAt).continuousAt_fderiv (by simp)
  rw [Metric.continuousAt_iff, spiral_hasFDerivAt.fderiv] at hcont
  obtain ⟨r₀, hr₀_pos, hr₀⟩ := hcont η hη
  let r : ℝ := r₀ / 2
  have hr_pos : 0 < r := half_pos hr₀_pos
  let φ : ℝ × ℝ → ℝ × ℝ := fun x ↦ spiralMorrisLecarParams.singleField x - spiralLin x
  have hφ_diff : ∀ x : ℝ × ℝ,
      HasFDerivAt φ (fderiv ℝ spiralMorrisLecarParams.singleField x - spiralLin) x := fun x ↦
    ((spiralMorrisLecarParams.contDiff_singleField.differentiable (by simp) x).hasFDerivAt).sub
      spiralLin.hasFDerivAt
  have hφ_bound : ∀ x ∈ closedBall xStar r,
      ‖fderiv ℝ spiralMorrisLecarParams.singleField x - spiralLin‖ ≤ η := fun x hx ↦ by
    rw [← dist_eq_norm]
    exact (hr₀ ((mem_closedBall.mp hx).trans_lt (half_lt_self hr₀_pos))).le
  have hlip : ∀ x₁ ∈ closedBall xStar r, ∀ x₂ ∈ closedBall xStar r,
      ‖φ x₁ - φ x₂‖ ≤ η * ‖x₁ - x₂‖ := fun x₁ hx₁ x₂ hx₂ ↦
    (convex_closedBall xStar r).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun x _ ↦ (hφ_diff x).hasFDerivWithinAt) hφ_bound hx₂ hx₁
  refine ⟨r, hr_pos, fun x₁ hx₁ ↦ ?_, fun x₁ hx₁ x₂ hx₂ ↦ ?_⟩
  · have hsub := hlip x₁ hx₁ xStar (mem_closedBall_self hr_pos.le)
    have heq : φ x₁ - φ xStar =
        spiralMorrisLecarParams.singleField x₁ - spiralLin (x₁ - xStar) := by
      dsimp [φ]; rw [spiral_equilibrium, map_sub]; ext <;> simp <;> ring
    rwa [heq] at hsub
  · have hsub := hlip x₁ hx₁ x₂ hx₂
    have heq : φ x₁ - φ x₂ =
        (spiralMorrisLecarParams.singleField x₁ - spiralMorrisLecarParams.singleField x₂) -
          spiralLin (x₁ - x₂) := by
      dsimp [φ]; rw [map_sub]; ext <;> simp <;> ring
    rwa [heq] at hsub

private def pairToVec (x : ℝ × ℝ) : Fin 2 → ℝ :=
  fun i ↦ match i with | 0 => x.1 | 1 => x.2

private noncomputable def matL1Norm (Q : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  |Q 0 0| + |Q 0 1| + |Q 1 0| + |Q 1 1|

private lemma abs_dotProduct_mulVec_le (Q : Matrix (Fin 2) (Fin 2) ℝ) (u w : ℝ × ℝ) :
    |pairToVec u ⬝ᵥ (Q *ᵥ pairToVec w)| ≤ matL1Norm Q * ‖u‖ * ‖w‖ := by
  have hu0 : |u.1| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hu1 : |u.2| ≤ ‖u‖ := by simp [Prod.norm_def]
  have hw0 : |w.1| ≤ ‖w‖ := by simp [Prod.norm_def]
  have hw1 : |w.2| ≤ ‖w‖ := by simp [Prod.norm_def]
  have hexp : pairToVec u ⬝ᵥ (Q *ᵥ pairToVec w) =
      u.1 * (Q 0 0 * w.1) + u.1 * (Q 0 1 * w.2) +
        u.2 * (Q 1 0 * w.1) + u.2 * (Q 1 1 * w.2) := by
    simp [pairToVec, dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hexp]
  have h1 := abs_add_le (u.1 * (Q 0 0 * w.1) + u.1 * (Q 0 1 * w.2) + u.2 * (Q 1 0 * w.1))
    (u.2 * (Q 1 1 * w.2))
  have h2 := abs_add_le (u.1 * (Q 0 0 * w.1) + u.1 * (Q 0 1 * w.2)) (u.2 * (Q 1 0 * w.1))
  have h3 := abs_add_le (u.1 * (Q 0 0 * w.1)) (u.1 * (Q 0 1 * w.2))
  simp only [abs_mul] at h1 h2 h3
  have htri : |u.1 * (Q 0 0 * w.1) + u.1 * (Q 0 1 * w.2) +
      u.2 * (Q 1 0 * w.1) + u.2 * (Q 1 1 * w.2)| ≤
      |u.1| * |Q 0 0| * |w.1| + |u.1| * |Q 0 1| * |w.2| +
        |u.2| * |Q 1 0| * |w.1| + |u.2| * |Q 1 1| * |w.2| := by linarith
  refine htri.trans ?_
  calc |u.1| * |Q 0 0| * |w.1| + |u.1| * |Q 0 1| * |w.2| +
        |u.2| * |Q 1 0| * |w.1| + |u.2| * |Q 1 1| * |w.2|
      ≤ ‖u‖ * |Q 0 0| * ‖w‖ + ‖u‖ * |Q 0 1| * ‖w‖ +
          ‖u‖ * |Q 1 0| * ‖w‖ + ‖u‖ * |Q 1 1| * ‖w‖ := by gcongr
    _ = matL1Norm Q * ‖u‖ * ‖w‖ := by dsimp [matL1Norm]; ring

private lemma norm_sq_le_sq_add_sq (u : ℝ × ℝ) : ‖u‖ ^ 2 ≤ u.1 ^ 2 + u.2 ^ 2 := by
  have h : ‖u‖ = max |u.1| |u.2| := by simp [Prod.norm_def, Real.norm_eq_abs]
  rw [h]
  rcases le_total |u.1| |u.2| with hle | hle
  · rw [max_eq_right hle, sq_abs]; linarith [sq_nonneg u.1]
  · rw [max_eq_left hle, sq_abs]; linarith [sq_nonneg u.2]

private lemma quadForm_deriv_shifted_eq (M : Matrix (Fin 2) (Fin 2) ℝ) (u rem : ℝ × ℝ) :
    let Q := planarHurwitzLyapunov M
    (M *ᵥ pairToVec u + pairToVec rem) ⬝ᵥ (Q *ᵥ pairToVec u) +
      pairToVec u ⬝ᵥ (Q *ᵥ (M *ᵥ pairToVec u + pairToVec rem)) =
      2 * M.trace * M.det * (pairToVec u 0 ^ 2 + pairToVec u 1 ^ 2) +
        2 * (pairToVec u ⬝ᵥ (Q *ᵥ pairToVec rem)) := by
  intro Q
  have hsym : Q 0 1 = Q 1 0 := by
    have := congrArg (fun N : Matrix (Fin 2) (Fin 2) ℝ ↦ N 1 0)
      (planarHurwitzLyapunov_transpose M)
    simpa [Q] using this
  have hlyap := planarHurwitzLyapunov_mul_add_transpose_mul M
  have hbilin : (M *ᵥ pairToVec u + pairToVec rem) ⬝ᵥ (Q *ᵥ pairToVec u) +
      pairToVec u ⬝ᵥ (Q *ᵥ (M *ᵥ pairToVec u + pairToVec rem)) =
      pairToVec u ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ pairToVec u) +
        2 * (pairToVec u ⬝ᵥ (Q *ᵥ pairToVec rem)) := by
    simp [dotProduct, mulVec, Matrix.mul_apply, Fin.sum_univ_two, hsym]; ring
  rw [hbilin]
  have hmain : pairToVec u ⬝ᵥ ((Q * M + Mᵀ * Q) *ᵥ pairToVec u) =
      2 * M.trace * M.det * (pairToVec u 0 ^ 2 + pairToVec u 1 ^ 2) := by
    change pairToVec u ⬝ᵥ ((planarHurwitzLyapunov M * M + Mᵀ * planarHurwitzLyapunov M) *ᵥ
      pairToVec u) = _
    rw [hlyap]; simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  rw [hmain]

private noncomputable def spiralMPart (z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  ((z.1.1 + z.2.1.1) / 2, (z.1.2 + z.2.1.2) / 2 - 1 / 2)

private def spiralEPart (z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : ℝ × ℝ :=
  (z.1.1 - z.2.1.1, z.1.2 - z.2.1.2)

private noncomputable def spiralLyapunov (z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ) : ℝ :=
  pairToVec (spiralMPart z) ⬝ᵥ (planarHurwitzLyapunov spiralMs *ᵥ pairToVec (spiralMPart z)) +
  pairToVec (spiralEPart z) ⬝ᵥ (planarHurwitzLyapunov spiralMd *ᵥ pairToVec (spiralEPart z)) +
  (z.2.2 - 1) ^ 2

private lemma spiralMs_trace_det : spiralMs.trace = -5 ∧ spiralMs.det = 20 :=
  ⟨by rw [Matrix.trace_fin_two]; simp [spiralMs]; norm_num,
   by rw [Matrix.det_fin_two]; simp [spiralMs]; norm_num⟩

private lemma spiralMd_trace_det_frob :
    spiralMd.trace = -7 ∧ spiralMd.det = 22 ∧ (spiralMdᵀ * spiralMd).trace = 294 :=
  ⟨by rw [Matrix.trace_fin_two]; simp [spiralMd]; norm_num,
   by rw [Matrix.det_fin_two]; simp [spiralMd]; norm_num,
   by rw [trace_transpose_mul_self_finTwo]; simp [spiralMd]; norm_num⟩

private lemma continuous_spiralLyapunov : Continuous spiralLyapunov := by
  have hm_cont : Continuous spiralMPart := by unfold spiralMPart; fun_prop
  have he_cont : Continuous spiralEPart := by unfold spiralEPart; fun_prop
  have hpv : Continuous pairToVec := continuous_pi fun i ↦ by
    fin_cases i; exacts [continuous_fst, continuous_snd]
  have hquad : ∀ Q : Matrix (Fin 2) (Fin 2) ℝ,
      Continuous fun y : Fin 2 → ℝ ↦ y ⬝ᵥ (Q *ᵥ y) := fun Q ↦ by
    simp_rw [dotProduct, mulVec, Fin.sum_univ_two]; fun_prop
  unfold spiralLyapunov
  exact (((hquad _).comp (hpv.comp hm_cont)).add ((hquad _).comp (hpv.comp he_cont))).add
    ((continuous_snd.comp continuous_snd).sub continuous_const |>.pow 2)

private lemma spiralLyapunov_init_le (ε : ℝ) :
    spiralLyapunov ((ε, 1 / 2), ((-ε, 1 / 2), 1)) ≤ 1264 * ε ^ 2 := by
  let z₀ : (ℝ × ℝ) × (ℝ × ℝ) × ℝ := ((ε, 1 / 2), ((-ε, 1 / 2), 1))
  have hm0 : spiralMPart z₀ = (0, 0) := by dsimp [spiralMPart, z₀]; ext <;> ring
  have he0 : spiralEPart z₀ = (2 * ε, 0) := by dsimp [spiralEPart, z₀]; ext <;> ring
  have hquad_m : pairToVec (spiralMPart z₀) ⬝ᵥ
      (planarHurwitzLyapunov spiralMs *ᵥ pairToVec (spiralMPart z₀)) = 0 := by
    rw [hm0]; simp [pairToVec, dotProduct, mulVec, Fin.sum_univ_two]
  have hquad_e := planarHurwitzLyapunov_quadForm_upper spiralMd (pairToVec (spiralEPart z₀))
  have he_sq : pairToVec (spiralEPart z₀) 0 ^ 2 + pairToVec (spiralEPart z₀) 1 ^ 2 = 4 * ε ^ 2 := by
    rw [he0]; simp [pairToVec]; ring
  obtain ⟨_, hMd_det, hMd_frob⟩ := spiralMd_trace_det_frob
  change pairToVec (spiralMPart z₀) ⬝ᵥ
      (planarHurwitzLyapunov spiralMs *ᵥ pairToVec (spiralMPart z₀)) +
    pairToVec (spiralEPart z₀) ⬝ᵥ
      (planarHurwitzLyapunov spiralMd *ᵥ pairToVec (spiralEPart z₀)) + (z₀.2.2 - 1) ^ 2 ≤ _
  rw [hquad_m, show (z₀.2.2 - 1) ^ 2 = 0 by dsimp [z₀]; ring, zero_add, add_zero]
  exact hquad_e.trans_eq (by rw [hMd_det, hMd_frob, he_sq]; ring)

private lemma abs_le_of_sq_le_sq {a b : ℝ} (hb : 0 < b) (h : a ^ 2 ≤ b ^ 2) : |a| ≤ b := by
  simpa only [Real.sqrt_sq_eq_abs, Real.sqrt_sq hb.le] using Real.sqrt_le_sqrt h

private lemma spiralLyapunov_sublevel {r : ℝ} (hr_pos : 0 < r) {z : (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    (hHz : spiralLyapunov z ≤ spiralLyapunov ((r / 100, 1 / 2), ((-(r / 100), 1 / 2), 1))) :
    z ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) (r / 2) ×ˢ
      closedBall ((0 : ℝ), (1 / 2 : ℝ)) (r / 2) ×ˢ closedBall (1 : ℝ) (r / 2) := by
  let ε : ℝ := r / 100
  have hH_le : spiralLyapunov z ≤ 1264 * ε ^ 2 := hHz.trans (spiralLyapunov_init_le ε)
  have hqm_low := planarHurwitzLyapunov_quadForm_lower spiralMs (pairToVec (spiralMPart z))
  have hqe_low := planarHurwitzLyapunov_quadForm_lower spiralMd (pairToVec (spiralEPart z))
  rw [spiralMs_trace_det.2] at hqm_low; rw [spiralMd_trace_det_frob.2.1] at hqe_low
  have hqm_nn : 0 ≤ pairToVec (spiralMPart z) ⬝ᵥ
      (planarHurwitzLyapunov spiralMs *ᵥ pairToVec (spiralMPart z)) :=
    (by positivity : 0 ≤ 20 * (pairToVec (spiralMPart z) 0 ^ 2 +
      pairToVec (spiralMPart z) 1 ^ 2)).trans hqm_low
  have hqe_nn : 0 ≤ pairToVec (spiralEPart z) ⬝ᵥ
      (planarHurwitzLyapunov spiralMd *ᵥ pairToVec (spiralEPart z)) :=
    (by positivity : 0 ≤ 22 * (pairToVec (spiralEPart z) 0 ^ 2 +
      pairToVec (spiralEPart z) 1 ^ 2)).trans hqe_low
  have hm_norm : ‖spiralMPart z‖ ≤ r / 8 := by
    have hsq : ‖spiralMPart z‖ ^ 2 ≤ (r / 8) ^ 2 := by
      have := norm_sq_le_sq_add_sq (spiralMPart z)
      dsimp [spiralLyapunov, pairToVec, ε] at hH_le hqm_low ⊢
      nlinarith [sq_nonneg (z.2.2 - 1), sq_nonneg r]
    simpa [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq (by positivity) hsq
  have he_norm : ‖spiralEPart z‖ ≤ r / 8 := by
    have hsq : ‖spiralEPart z‖ ^ 2 ≤ (r / 8) ^ 2 := by
      have := norm_sq_le_sq_add_sq (spiralEPart z)
      dsimp [spiralLyapunov, pairToVec, ε] at hH_le hqe_low ⊢
      nlinarith [sq_nonneg (z.2.2 - 1), sq_nonneg r]
    simpa [abs_of_nonneg (norm_nonneg _)] using abs_le_of_sq_le_sq (by positivity) hsq
  have hσ_norm : |z.2.2 - 1| ≤ r / 2 :=
    abs_le_of_sq_le_sq (by positivity)
      (by dsimp [spiralLyapunov, ε] at hH_le; nlinarith [sq_nonneg r])
  have hx₁_norm : ‖z.1 - (0, 1 / 2)‖ ≤ r / 2 := by
    rw [show z.1 - (0, 1 / 2) = spiralMPart z + (1 / 2 : ℝ) • spiralEPart z by
      ext <;> simp [spiralMPart, spiralEPart] <;> ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  have hx₂_norm : ‖z.2.1 - (0, 1 / 2)‖ ≤ r / 2 := by
    rw [show z.2.1 - (0, 1 / 2) = spiralMPart z - (1 / 2 : ℝ) • spiralEPart z by
      ext <;> simp [spiralMPart, spiralEPart] <;> ring]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  exact ⟨mem_closedBall.mpr (by simpa [dist_eq_norm] using hx₁_norm),
    mem_closedBall.mpr (by simpa [dist_eq_norm] using hx₂_norm),
    mem_closedBall.mpr (by simpa [Real.dist_eq] using hσ_norm)⟩

private lemma spiralLyapunov_deriv_nonpos {η r₁ r : ℝ} (hη_pos : 0 < η)
    (hη_bound : (max (3 * matL1Norm (planarHurwitzLyapunov spiralMs))
      (matL1Norm (planarHurwitzLyapunov spiralMs) +
        2 * matL1Norm (planarHurwitzLyapunov spiralMd)) + 1) * η ≤ 100)
    (hr_r₁ : r ≤ r₁)
    (hr_Cr : (4 * matL1Norm (planarHurwitzLyapunov spiralMd) + 4) * r ≤ 100)
    (hrem₁ : ∀ x₁ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r₁,
      ‖spiralMorrisLecarParams.singleField x₁ - spiralLin (x₁ - (0, 1 / 2))‖ ≤
        η * ‖x₁ - (0, 1 / 2)‖)
    (hrem₂ : ∀ x₁ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r₁,
      ∀ x₂ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r₁,
        ‖(spiralMorrisLecarParams.singleField x₁ - spiralMorrisLecarParams.singleField x₂) -
          spiralLin (x₁ - x₂)‖ ≤ η * ‖x₁ - x₂‖)
    {z₀ : (ℝ × ℝ) × (ℝ × ℝ) × ℝ} {T : ℝ} {z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    (hz : IsLocalForwardODESol (spiralMorrisLecarParams.adaptiveField 1)
      (ball ((0 : ℝ), (1 / 2 : ℝ)) r ×ˢ ball ((0 : ℝ), (1 / 2 : ℝ)) r ×ˢ ball (1 : ℝ) r) z₀ T z)
    {t : ℝ} (ht : t ∈ Ico 0 T) :
    ∃ d : ℝ, HasDerivWithinAt (spiralLyapunov ∘ z) d (Ici t) t ∧ d ≤ 0 := by
  let p := spiralMorrisLecarParams; let xStar : ℝ × ℝ := (0, 1 / 2)
  let Qs := planarHurwitzLyapunov spiralMs; let Qd := planarHurwitzLyapunov spiralMd
  let KQs := matL1Norm Qs; let KQd := matL1Norm Qd
  have hKQs_nn : 0 ≤ KQs := by dsimp [KQs, matL1Norm]; positivity
  have hKQd_nn : 0 ≤ KQd := by dsimp [KQd, matL1Norm]; positivity
  have hz_mem := hz.mem_domain (Ico_subset_Icc_self ht)
  have hr_pos : 0 < r := dist_nonneg.trans_lt (mem_ball.mp hz_mem.2.2)
  have hx₁_ball : (z t).1 ∈ closedBall xStar r₁ :=
    closedBall_subset_closedBall hr_r₁ (ball_subset_closedBall hz_mem.1)
  have hx₂_ball : (z t).2.1 ∈ closedBall xStar r₁ :=
    closedBall_subset_closedBall hr_r₁ (ball_subset_closedBall hz_mem.2.1)
  have hσ_ball : |(z t).2.2 - 1| ≤ r := by
    have h := mem_ball.mp hz_mem.2.2; rw [Real.dist_eq] at h; exact h.le
  have hzt' : HasDerivWithinAt z
      ((p.voltageRate (z t).1.1 (z t).1.2 + (z t).2.2 * ((z t).2.1.1 - (z t).1.1),
        p.gateRate (z t).1.1 (z t).1.2),
       (p.voltageRate (z t).2.1.1 (z t).2.1.2 + (z t).2.2 * ((z t).1.1 - (z t).2.1.1),
        p.gateRate (z t).2.1.1 (z t).2.1.2),
       2 * (1 : ℝ) * ((z t).1.1 - (z t).2.1.1) ^ 2) (Ici t) t :=
    (p.adaptiveField_apply 1 (z t).1.1 (z t).1.2 (z t).2.1.1 (z t).2.1.2 (z t).2.2) ▸
      hz.hasDerivWithinAt_Ici ht
  have hV₁ : HasDerivWithinAt (fun u ↦ (z u).1.1) _ (Ici t) t := hzt'.fst.fst
  have hN₁ : HasDerivWithinAt (fun u ↦ (z u).1.2) _ (Ici t) t := hzt'.fst.snd
  have hV₂ : HasDerivWithinAt (fun u ↦ (z u).2.1.1) _ (Ici t) t := hzt'.snd.fst.fst
  have hN₂ : HasDerivWithinAt (fun u ↦ (z u).2.1.2) _ (Ici t) t := hzt'.snd.fst.snd
  have hσd : HasDerivWithinAt (fun u ↦ (z u).2.2) _ (Ici t) t := hzt'.snd.snd
  let m := spiralMPart (z t); let e := spiralEPart (z t)
  let rem_m : ℝ × ℝ := ((1 / 2 : ℝ) • ((p.singleField (z t).1 - spiralLin ((z t).1 - xStar)) +
    (p.singleField (z t).2.1 - spiralLin ((z t).2.1 - xStar))))
  let rem_e : ℝ × ℝ :=
    ((p.singleField (z t).1 - p.singleField (z t).2.1) - spiralLin ((z t).1 - (z t).2.1)) +
      (-(2 * ((z t).2.2 - 1) * e.1), 0)
  have hm_vec : HasDerivWithinAt (fun u ↦ pairToVec (spiralMPart (z u)))
      (spiralMs *ᵥ pairToVec m + pairToVec rem_m) (Ici t) t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · refine ((hV₁.add hV₂).div_const 2).congr_deriv ?_
      simp [pairToVec, mulVec, spiralMs, rem_m, spiralLin_apply,
        MorrisLecarParams.singleField_fst, m, spiralMPart, xStar]; ring
    · refine (((hN₁.add hN₂).div_const 2).sub_const (1 / 2 : ℝ)).congr_deriv ?_
      simp [pairToVec, mulVec, spiralMs, rem_m, spiralLin_apply,
        MorrisLecarParams.singleField_snd, m, spiralMPart, xStar]; ring
  have he_vec : HasDerivWithinAt (fun u ↦ pairToVec (spiralEPart (z u)))
      (spiralMd *ᵥ pairToVec e + pairToVec rem_e) (Ici t) t := by
    rw [hasDerivWithinAt_pi]; intro i; fin_cases i
    · refine (hV₁.sub hV₂).congr_deriv ?_
      simp [pairToVec, mulVec, spiralMd, rem_e, spiralLin_apply,
        MorrisLecarParams.singleField_fst, e, spiralEPart]; ring
    · refine (hN₁.sub hN₂).congr_deriv ?_
      simp [pairToVec, mulVec, spiralMd, rem_e, spiralLin_apply,
        MorrisLecarParams.singleField_snd, e, spiralEPart]; ring
  have hQσ : HasDerivWithinAt (fun u ↦ ((z u).2.2 - 1) ^ 2)
      (4 * ((z t).2.2 - 1) * e.1 ^ 2) (Ici t) t :=
    ((hσd.sub_const 1).pow 2).congr_deriv (by dsimp [e, spiralEPart]; ring)
  refine ⟨_, ((hasDerivWithinAt_dotProduct_mulVec_finTwo Qs hm_vec).add
    (hasDerivWithinAt_dotProduct_mulVec_finTwo Qd he_vec)).add hQσ, ?_⟩
  have hQm_id := quadForm_deriv_shifted_eq spiralMs m rem_m
  have hQe_id := quadForm_deriv_shifted_eq spiralMd e rem_e
  rw [spiralMs_trace_det.1, spiralMs_trace_det.2] at hQm_id
  rw [spiralMd_trace_det_frob.1, spiralMd_trace_det_frob.2.1] at hQe_id
  dsimp only at hQm_id hQe_id
  have hrem_m_norm : ‖rem_m‖ ≤ η * (‖m‖ + (1 / 2 : ℝ) * ‖e‖) := by
    have hx₁_id : (z t).1 - xStar = m + (1 / 2 : ℝ) • e := by
      ext <;> simp [m, e, spiralMPart, spiralEPart, xStar] <;> ring
    have hx₂_id : (z t).2.1 - xStar = m - (1 / 2 : ℝ) • e := by
      ext <;> simp [m, e, spiralMPart, spiralEPart, xStar] <;> ring
    have hn1 : ‖(z t).1 - xStar‖ ≤ ‖m‖ + (1 / 2 : ℝ) * ‖e‖ := by
      rw [hx₁_id]; refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hn2 : ‖(z t).2.1 - xStar‖ ≤ ‖m‖ + (1 / 2 : ℝ) * ‖e‖ := by
      rw [hx₂_id]; refine (norm_sub_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    have hr1 := (hrem₁ (z t).1 hx₁_ball).trans (mul_le_mul_of_nonneg_left hn1 hη_pos.le)
    have hr2 := (hrem₁ (z t).2.1 hx₂_ball).trans (mul_le_mul_of_nonneg_left hn2 hη_pos.le)
    dsimp [rem_m]; rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
    calc (1 / 2 : ℝ) * ‖(p.singleField (z t).1 - spiralLin ((z t).1 - xStar)) +
          (p.singleField (z t).2.1 - spiralLin ((z t).2.1 - xStar))‖
        ≤ (1 / 2 : ℝ) * (‖p.singleField (z t).1 - spiralLin ((z t).1 - xStar)‖ +
            ‖p.singleField (z t).2.1 - spiralLin ((z t).2.1 - xStar)‖) := by
          gcongr; exact norm_add_le _ _
      _ ≤ (1 / 2 : ℝ) * (η * (‖m‖ + (1 / 2 : ℝ) * ‖e‖) +
            η * (‖m‖ + (1 / 2 : ℝ) * ‖e‖)) := by gcongr
      _ = η * (‖m‖ + (1 / 2 : ℝ) * ‖e‖) := by ring
  have hrem_e_norm : ‖rem_e‖ ≤ (η + 2 * r) * ‖e‖ := by
    have hnl := hrem₂ (z t).1 hx₁_ball (z t).2.1 hx₂_ball
    have he_eq : (z t).1 - (z t).2.1 = e := by ext <;> simp [e, spiralEPart]
    rw [he_eq] at hnl
    have hcoup : ‖(-(2 * ((z t).2.2 - 1) * e.1), (0 : ℝ))‖ ≤ 2 * r * ‖e‖ := by
      have he1 : |e.1| ≤ ‖e‖ := by simp [Prod.norm_def]
      have hnn : 0 ≤ 2 * |(z t).2.2 - 1| * |e.1| := by positivity
      have hnorm_eq : ‖(-(2 * ((z t).2.2 - 1) * e.1), (0 : ℝ))‖ =
          2 * |(z t).2.2 - 1| * |e.1| := by
        simp [Prod.norm_def, max_eq_left hnn]
      rw [hnorm_eq]; gcongr
    dsimp [rem_e]
    exact (norm_add_le _ _).trans ((add_le_add hnl hcoup).trans_eq (by ring))
  have hQm_rem : 2 * (pairToVec m ⬝ᵥ (Qs *ᵥ pairToVec rem_m)) ≤
      (3 * KQs * η) * ‖m‖ ^ 2 + (KQs * η) * ‖e‖ ^ 2 := by
    have h2 := (abs_dotProduct_mulVec_le Qs m rem_m).trans
      (mul_le_mul_of_nonneg_left hrem_m_norm (by positivity))
    have h3 := (le_abs_self _).trans h2
    have hamgm : ‖m‖ * ‖e‖ ≤ (1 / 2 : ℝ) * (‖m‖ ^ 2 + ‖e‖ ^ 2) := by
      nlinarith [sq_nonneg (‖m‖ - ‖e‖)]
    calc 2 * (pairToVec m ⬝ᵥ (Qs *ᵥ pairToVec rem_m))
        ≤ 2 * (KQs * ‖m‖ * (η * (‖m‖ + (1 / 2) * ‖e‖))) := by linarith
      _ = 2 * KQs * η * ‖m‖ ^ 2 + KQs * η * (‖m‖ * ‖e‖) := by ring
      _ ≤ 2 * KQs * η * ‖m‖ ^ 2 + KQs * η * ((1 / 2 : ℝ) * (‖m‖ ^ 2 + ‖e‖ ^ 2)) := by gcongr
      _ ≤ (3 * KQs * η) * ‖m‖ ^ 2 + (KQs * η) * ‖e‖ ^ 2 := by
          nlinarith [mul_nonneg hKQs_nn hη_pos.le, sq_nonneg ‖m‖, sq_nonneg ‖e‖]
  have hQe_rem : 2 * (pairToVec e ⬝ᵥ (Qd *ᵥ pairToVec rem_e)) ≤
      (2 * KQd * η + 4 * KQd * r) * ‖e‖ ^ 2 := by
    have h2 := (abs_dotProduct_mulVec_le Qd e rem_e).trans
      (mul_le_mul_of_nonneg_left hrem_e_norm (mul_nonneg hKQd_nn (norm_nonneg e)))
    linarith [le_abs_self (pairToVec e ⬝ᵥ (Qd *ᵥ pairToVec rem_e))]
  have hQσ_bd : 4 * ((z t).2.2 - 1) * e.1 ^ 2 ≤ (4 * r) * ‖e‖ ^ 2 := by
    have he1_sq : e.1 ^ 2 ≤ ‖e‖ ^ 2 := by
      have h : |e.1| ≤ ‖e‖ := by simp [Prod.norm_def]
      simpa [sq_abs] using sq_le_sq' (by linarith [abs_nonneg e.1, norm_nonneg e]) h
    calc 4 * ((z t).2.2 - 1) * e.1 ^ 2 ≤ 4 * |(z t).2.2 - 1| * e.1 ^ 2 := by
          gcongr; exact le_abs_self _
      _ ≤ 4 * r * ‖e‖ ^ 2 := by gcongr
  have hm_sq := norm_sq_le_sq_add_sq m; have he_sq := norm_sq_le_sq_add_sq e
  have hcoeff_m : 3 * KQs * η ≤ 200 := by
    have : 3 * KQs ≤ max (3 * KQs) (KQs + 2 * KQd) + 1 := by
      linarith [le_max_left (3 * KQs) (KQs + 2 * KQd)]
    nlinarith [hη_pos.le]
  have hcoeff_e : KQs * η + 2 * KQd * η + (4 * KQd + 4) * r ≤ 308 := by
    have h1 : KQs + 2 * KQd ≤ max (3 * KQs) (KQs + 2 * KQd) + 1 := by
      linarith [le_max_right (3 * KQs) (KQs + 2 * KQd)]
    have h2 : (KQs + 2 * KQd) * η ≤ 100 := by nlinarith [hη_pos.le]
    linarith
  rw [hQm_id, hQe_id]
  have hm_neg : 2 * (-5) * 20 * (pairToVec m 0 ^ 2 + pairToVec m 1 ^ 2) ≤ -200 * ‖m‖ ^ 2 := by
    dsimp [pairToVec]; linarith
  have he_neg : 2 * (-7) * 22 * (pairToVec e 0 ^ 2 + pairToVec e 1 ^ 2) ≤ -308 * ‖e‖ ^ 2 := by
    dsimp [pairToVec]; linarith
  have hdm := mul_nonpos_of_nonpos_of_nonneg
    (show -200 + 3 * KQs * η ≤ 0 by linarith) (sq_nonneg ‖m‖)
  have hde := mul_nonpos_of_nonpos_of_nonneg
    (show -308 + (KQs * η + 2 * KQd * η + (4 * KQd + 4) * r) ≤ 0 by linarith) (sq_nonneg ‖e‖)
  linarith

private lemma spiral_global_trap :
    ∃ r η ε : ℝ, 0 < r ∧ r ≤ 1 / 16 ∧ 0 < η ∧ η ≤ 1 / 16 ∧ 0 < ε ∧
      (∀ x₁ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r,
        ∀ x₂ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r,
          ‖(spiralMorrisLecarParams.singleField x₁ - spiralMorrisLecarParams.singleField x₂) -
            spiralLin (x₁ - x₂)‖ ≤ η * ‖x₁ - x₂‖) ∧
      ∃ z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ,
        IsGlobalForwardODESol (spiralMorrisLecarParams.adaptiveField 1) univ
          ((ε, 1 / 2), ((-ε, 1 / 2), 1)) z ∧
        ∀ t ≥ (0 : ℝ),
          (z t).1 ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) (r / 2) ∧
          (z t).2.1 ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) (r / 2) ∧
          (z t).2.2 ∈ closedBall (1 : ℝ) (r / 2) := by
  let KQs := matL1Norm (planarHurwitzLyapunov spiralMs)
  let KQd := matL1Norm (planarHurwitzLyapunov spiralMd)
  let Cη : ℝ := max (3 * KQs) (KQs + 2 * KQd) + 1
  let Cr : ℝ := 4 * KQd + 4
  have hCη_pos : 0 < Cη := by dsimp [Cη, KQs, KQd, matL1Norm]; positivity
  have hCr_pos : 0 < Cr := by dsimp [Cr, KQd, matL1Norm]; positivity
  let η : ℝ := min (1 / 16 : ℝ) (100 / Cη)
  have hη_pos : 0 < η := lt_min (by norm_num) (div_pos (by norm_num) hCη_pos)
  have hη_bound : Cη * η ≤ 100 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hCη_pos.le).trans_eq
      (mul_div_cancel₀ 100 hCη_pos.ne')
  obtain ⟨r₁, hr₁_pos, hrem₁, hrem₂⟩ := spiral_exists_lip_rem hη_pos
  let r : ℝ := min r₁ (min (1 / 16 : ℝ) (100 / Cr))
  have hr_pos : 0 < r := lt_min hr₁_pos (lt_min (by norm_num) (div_pos (by norm_num) hCr_pos))
  have hr_r₁ : r ≤ r₁ := min_le_left _ _
  have hr_16 : r ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have hr_Cr : Cr * r ≤ 100 :=
    (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_right _ _)) hCr_pos.le).trans_eq
      (mul_div_cancel₀ 100 hCr_pos.ne')
  let ε : ℝ := r / 100
  have hε_pos : 0 < ε := by dsimp [ε]; positivity
  let xStar : ℝ × ℝ := (0, 1 / 2)
  let z₀ : (ℝ × ℝ) × (ℝ × ℝ) × ℝ := ((ε, 1 / 2), ((-ε, 1 / 2), 1))
  let Ω : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) := ball xStar r ×ˢ ball xStar r ×ˢ ball 1 r
  let K : Set ((ℝ × ℝ) × (ℝ × ℝ) × ℝ) :=
    closedBall xStar (r / 2) ×ˢ closedBall xStar (r / 2) ×ˢ closedBall 1 (r / 2)
  have hΩ_open : IsOpen Ω := isOpen_ball.prod (isOpen_ball.prod isOpen_ball)
  have hK_comp : IsCompact K :=
    (isCompact_closedBall xStar (r / 2)).prod
      ((isCompact_closedBall xStar (r / 2)).prod (isCompact_closedBall 1 (r / 2)))
  have hKΩ : K ⊆ Ω := fun z hz ↦
    ⟨mem_ball.mpr ((mem_closedBall.mp hz.1).trans_lt (half_lt_self hr_pos)),
      mem_ball.mpr ((mem_closedBall.mp hz.2.1).trans_lt (half_lt_self hr_pos)),
      mem_ball.mpr ((mem_closedBall.mp hz.2.2).trans_lt (half_lt_self hr_pos))⟩
  have hz₀_K : z₀ ∈ K := spiralLyapunov_sublevel hr_pos le_rfl
  obtain ⟨z, hz, hzK, _, _⟩ := exists_globalForwardODESol_of_lyapunov_deriv_nonpos hΩ_open
    (spiralMorrisLecarParams.locallyLipschitzOn_adaptiveField 1 Ω) hK_comp hKΩ (hKΩ hz₀_K)
    continuous_spiralLyapunov.continuousOn (fun _ hz_sub ↦ spiralLyapunov_sublevel hr_pos hz_sub.2)
    (fun _ _ z_loc hz_loc _ ht ↦
      spiralLyapunov_deriv_nonpos hη_pos hη_bound hr_r₁ hr_Cr hrem₁ hrem₂ hz_loc ht)
  exact ⟨r, η, ε, hr_pos, hr_16, hη_pos, min_le_left _ _, hε_pos,
    fun x₁ hx₁ x₂ hx₂ ↦ hrem₂ x₁ (closedBall_subset_closedBall hr_r₁ hx₁)
      x₂ (closedBall_subset_closedBall hr_r₁ hx₂),
    z, hz.mono_domain (subset_univ _), fun t ht ↦ hzK t ht⟩

private lemma spiral_polar_phase {eV eN eV' eN' : ℝ → ℝ}
    (heV : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt eV (eV' t) (Ici 0) t)
    (heN : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt eN (eN' t) (Ici 0) t)
    (heV'_cont : ContinuousOn eV' (Ici 0)) (heN'_cont : ContinuousOn eN' (Ici 0))
    (hr_pos : ∀ t ∈ Ici (0 : ℝ), 0 < eV t ^ 2 + eN t ^ 2)
    (hrot : ∀ t ∈ Ici (0 : ℝ),
      (1 / 4 : ℝ) * (eV t ^ 2 + eN t ^ 2) ≤ eV t * eN' t - eV' t * eN t)
    (heV0 : 0 < eV 0) (heN0 : eN 0 = 0) :
    ∃ φ : ℝ → ℝ, ContinuousOn φ (Ici 0) ∧ (∀ t ∈ Ici (0 : ℝ), t / 4 ≤ φ t) ∧
      ∀ t ∈ Ici (0 : ℝ),
        eV t = Real.sqrt (eV t ^ 2 + eN t ^ 2) * Real.cos (φ t) ∧
        eN t = Real.sqrt (eV t ^ 2 + eN t ^ 2) * Real.sin (φ t) := by
  let rSq : ℝ → ℝ := fun t ↦ eV t ^ 2 + eN t ^ 2
  let r : ℝ → ℝ := fun t ↦ Real.sqrt (rSq t)
  let u₁ : ℝ → ℝ := fun t ↦ eV t / r t
  let u₂ : ℝ → ℝ := fun t ↦ eN t / r t
  let ω : ℝ → ℝ := fun t ↦ (eV t * eN' t - eV' t * eN t) / rSq t
  let φ : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, ω s
  have heV_cont : ContinuousOn eV (Ici 0) := fun t ht ↦ (heV t ht).continuousWithinAt
  have heN_cont : ContinuousOn eN (Ici 0) := fun t ht ↦ (heN t ht).continuousWithinAt
  have hrSq_cont : ContinuousOn rSq (Ici 0) := (heV_cont.pow 2).add (heN_cont.pow 2)
  have hω_cont : ContinuousOn ω (Ici 0) :=
    ((heV_cont.mul heN'_cont).sub (heV'_cont.mul heN_cont)).div hrSq_cont
      fun t ht ↦ (hr_pos t ht).ne'
  have hφ_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt φ (ω t) (Ici 0) t := fun t ht ↦ by
    let T : ℝ := t + 1
    have hsub : Icc (0 : ℝ) T ⊆ Ici 0 := Icc_subset_Ici_self
    have hu : t ∈ Icc (0 : ℝ) T := ⟨ht, by dsimp [T]; linarith⟩
    have hprim : HasDerivWithinAt φ (ω t) (Icc 0 T) t := by
      have : Fact (t ∈ Icc (0 : ℝ) T) := ⟨hu⟩
      exact intervalIntegral.integral_hasDerivWithinAt_right
        ((hω_cont.mono (by rw [uIcc_of_le hu.1]; exact Icc_subset_Ici_self)).intervalIntegrable)
        ((hω_cont.mono hsub).stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
        ((hω_cont.mono hsub) t hu)
    exact hprim.mono_of_mem_nhdsWithin <|
      mem_of_superset (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds (by dsimp [T]; linarith)))
        fun _ hs ↦ ⟨hs.1, hs.2.le⟩
  have hφ_cont : ContinuousOn φ (Ici 0) := fun t ht ↦ (hφ_deriv t ht).continuousWithinAt
  have hφ_lb : ∀ t ∈ Ici (0 : ℝ), t / 4 ≤ φ t := fun t ht ↦ by
    have hint1 : IntervalIntegrable (fun _ : ℝ ↦ (1 / 4 : ℝ)) MeasureTheory.volume 0 t :=
      intervalIntegrable_const
    have hint2 : IntervalIntegrable ω MeasureTheory.volume 0 t :=
      (hω_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self)).intervalIntegrable
    have hle := intervalIntegral.integral_mono_on ht hint1 hint2 fun s hs ↦ by
      rw [le_div_iff₀ (hr_pos s hs.1)]; exact hrot s hs.1
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hle
    exact (by ring : t / 4 = t * (1 / 4)).trans_le hle
  have hr_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt r ((eV t * eV' t + eN t * eN' t) / r t) (Ici 0) t := fun t ht ↦ by
    have hrSq_d : HasDerivWithinAt rSq (2 * eV t * eV' t + 2 * eN t * eN' t) (Ici 0) t :=
      (((heV t ht).pow 2).add ((heN t ht).pow 2)).congr_deriv (by ring)
    have hsq := (Real.hasDerivAt_sqrt (hr_pos t ht).ne').comp_hasDerivWithinAt t hrSq_d
    refine hsq.congr_deriv ?_
    have hr_ne : r t ≠ 0 := (Real.sqrt_pos.mpr (hr_pos t ht)).ne'
    dsimp [r, rSq] at hr_ne ⊢; field_simp [hr_ne]
  have hu₁_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u₁ (-u₂ t * ω t) (Ici 0) t := fun t ht ↦ by
    have hr_ne : r t ≠ 0 := (Real.sqrt_pos.mpr (hr_pos t ht)).ne'
    have hrSq_ne : rSq t ≠ 0 := (hr_pos t ht).ne'
    refine ((heV t ht).div (hr_deriv t ht) hr_ne).congr_deriv ?_
    dsimp [u₂, ω]; field_simp [hr_ne, hrSq_ne]
    rw [Real.sq_sqrt (hr_pos t ht).le]; dsimp [rSq]; ring
  have hu₂_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt u₂ (u₁ t * ω t) (Ici 0) t := fun t ht ↦ by
    have hr_ne : r t ≠ 0 := (Real.sqrt_pos.mpr (hr_pos t ht)).ne'
    have hrSq_ne : rSq t ≠ 0 := (hr_pos t ht).ne'
    refine ((heN t ht).div (hr_deriv t ht) hr_ne).congr_deriv ?_
    dsimp [u₁, ω]; field_simp [hr_ne, hrSq_ne]
    rw [Real.sq_sqrt (hr_pos t ht).le]; dsimp [rSq]; ring
  let D : ℝ → ℝ := fun t ↦ (u₁ t - Real.cos (φ t)) ^ 2 + (u₂ t - Real.sin (φ t)) ^ 2
  have hD_deriv : ∀ t ∈ Ici (0 : ℝ), HasDerivWithinAt D 0 (Ici 0) t := fun t ht ↦ by
    have hcos := (Real.hasDerivAt_cos (φ t)).comp_hasDerivWithinAt t (hφ_deriv t ht)
    have hsin := (Real.hasDerivAt_sin (φ t)).comp_hasDerivWithinAt t (hφ_deriv t ht)
    have h1 : HasDerivWithinAt (fun s ↦ (u₁ s - Real.cos (φ s)) ^ 2)
        (2 * (u₁ t - Real.cos (φ t)) * (-u₂ t * ω t - (-Real.sin (φ t) * ω t))) (Ici 0) t :=
      (((hu₁_deriv t ht).sub hcos).pow 2).congr_deriv (by simp)
    have h2 : HasDerivWithinAt (fun s ↦ (u₂ s - Real.sin (φ s)) ^ 2)
        (2 * (u₂ t - Real.sin (φ t)) * (u₁ t * ω t - Real.cos (φ t) * ω t)) (Ici 0) t :=
      (((hu₂_deriv t ht).sub hsin).pow 2).congr_deriv (by simp)
    exact (h1.add h2).congr_deriv (by ring)
  have hD0 : D 0 = 0 := by
    have hr0 : r 0 = eV 0 := by
      dsimp [r, rSq]; rw [heN0, zero_pow two_ne_zero, add_zero, Real.sqrt_sq heV0.le]
    dsimp [D, u₁, u₂]
    rw [hr0, heN0, show φ 0 = 0 from intervalIntegral.integral_same, div_self heV0.ne',
      zero_div, Real.cos_zero, Real.sin_zero]; norm_num
  have hD_zero : ∀ t ∈ Ici (0 : ℝ), D t = 0 := fun t ht ↦ by
    have hle := le_mul_exp_of_hasDerivWithinAt_le_neg_mul (V := D) (V' := fun _ ↦ (0 : ℝ))
      (a := 0) (lam := 0) (fun s hs ↦ (hD_deriv s hs).continuousWithinAt)
      (fun s hs ↦ (hD_deriv s hs).mono (Ici_subset_Ici.mpr hs)) (fun _ _ ↦ by simp) ht
    simp only [neg_zero, zero_mul, Real.exp_zero, mul_one, hD0] at hle
    exact le_antisymm hle (by dsimp [D]; positivity)
  refine ⟨φ, hφ_cont, hφ_lb, fun t ht ↦ ?_⟩
  have hDt := hD_zero t ht; have hr_ne : r t ≠ 0 := (Real.sqrt_pos.mpr (hr_pos t ht)).ne'
  have hu₁_eq : u₁ t = Real.cos (φ t) := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    dsimp [D] at hDt; nlinarith [sq_nonneg (u₂ t - Real.sin (φ t))]
  have hu₂_eq : u₂ t = Real.sin (φ t) := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    dsimp [D] at hDt; nlinarith [sq_nonneg (u₁ t - Real.cos (φ t))]
  exact ⟨(div_eq_iff hr_ne).mp hu₁_eq |>.trans (mul_comm _ _),
    (div_eq_iff hr_ne).mp hu₂_eq |>.trans (mul_comm _ _)⟩

private lemma spiral_error_rem_bounds {r η : ℝ} (hr_16 : r ≤ 1 / 16)
    (hrem₂ : ∀ x₁ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r,
      ∀ x₂ ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) r,
        ‖(spiralMorrisLecarParams.singleField x₁ - spiralMorrisLecarParams.singleField x₂) -
          spiralLin (x₁ - x₂)‖ ≤ η * ‖x₁ - x₂‖)
    {z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) × ℝ}
    (hzK : ∀ t ≥ (0 : ℝ),
      (z t).1 ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) (r / 2) ∧
      (z t).2.1 ∈ closedBall ((0 : ℝ), (1 / 2 : ℝ)) (r / 2) ∧
      (z t).2.2 ∈ closedBall (1 : ℝ) (r / 2))
    {t : ℝ} (ht : 0 ≤ t) :
    |spiralMorrisLecarParams.voltageDiff (z t).1.1 (z t).1.2 (z t).2.1.1 (z t).2.1.2 -
        (-4 * ((z t).1.1 - (z t).2.1.1) - 16 * ((z t).1.2 - (z t).2.1.2))| ≤
      η * ‖((z t).1.1 - (z t).2.1.1, (z t).1.2 - (z t).2.1.2)‖ ∧
    |spiralMorrisLecarParams.gateDiff (z t).1.1 (z t).1.2 (z t).2.1.1 (z t).2.1.2 -
        (((z t).1.1 - (z t).2.1.1) - ((z t).1.2 - (z t).2.1.2))| ≤
      η * ‖((z t).1.1 - (z t).2.1.1, (z t).1.2 - (z t).2.1.2)‖ ∧
    |(z t).2.2 - 1| ≤ 1 / 16 := by
  have hztK := hzK t ht
  have hr_nn : 0 ≤ r := by
    have := dist_nonneg (x := (z t).2.2) (y := 1)
    linarith [mem_closedBall.mp hztK.2.2]
  have hrem := hrem₂ (z t).1 (closedBall_subset_closedBall (by linarith) hztK.1)
    (z t).2.1 (closedBall_subset_closedBall (by linarith) hztK.2.1)
  have hdiff_eq : (z t).1 - (z t).2.1 = ((z t).1.1 - (z t).2.1.1, (z t).1.2 - (z t).2.1.2) := rfl
  rw [hdiff_eq] at hrem
  let remV := (spiralMorrisLecarParams.singleField (z t).1 -
      spiralMorrisLecarParams.singleField (z t).2.1) -
    spiralLin ((z t).1 - (z t).2.1)
  have h1 : |remV.1| ≤ ‖remV‖ := by simp [Prod.norm_def]
  have h2 : |remV.2| ≤ ‖remV‖ := by simp [Prod.norm_def]
  have hσt : |(z t).2.2 - 1| ≤ 1 / 16 := by
    have hs := mem_closedBall.mp hztK.2.2; rw [Real.dist_eq] at hs; linarith
  refine ⟨?_, ?_, hσt⟩
  · have hid : remV.1 =
        spiralMorrisLecarParams.voltageDiff (z t).1.1 (z t).1.2 (z t).2.1.1 (z t).2.1.2 -
          (-4 * ((z t).1.1 - (z t).2.1.1) - 16 * ((z t).1.2 - (z t).2.1.2)) := by
      simp [remV, MorrisLecarParams.voltageDiff_def, MorrisLecarParams.singleField_fst,
        spiralLin_apply]
    rw [← hid]; exact h1.trans hrem
  · have hid : remV.2 =
        spiralMorrisLecarParams.gateDiff (z t).1.1 (z t).1.2 (z t).2.1.1 (z t).2.1.2 -
          (((z t).1.1 - (z t).2.1.1) - ((z t).1.2 - (z t).2.1.2)) := by
      simp [remV, MorrisLecarParams.gateDiff_def, MorrisLecarParams.singleField_snd,
        spiralLin_apply]
    rw [← hid]; exact h2.trans hrem

private lemma spiral_rot_and_omega_pos {V₁ N₁ V₂ N₂ σ rem₁ rem₂ η : ℝ} (hη_le : η ≤ 1 / 16)
    (hr_pos : 0 < (V₁ - V₂) ^ 2 + (N₁ - N₂) ^ 2)
    (hrem₁_eq : rem₁ = spiralMorrisLecarParams.voltageDiff V₁ N₁ V₂ N₂ -
      (-4 * (V₁ - V₂) - 16 * (N₁ - N₂)))
    (hrem₂_eq : rem₂ = spiralMorrisLecarParams.gateDiff V₁ N₁ V₂ N₂ - ((V₁ - V₂) - (N₁ - N₂)))
    (hr1 : |rem₁| ≤ η * ‖(V₁ - V₂, N₁ - N₂)‖) (hr2 : |rem₂| ≤ η * ‖(V₁ - V₂, N₁ - N₂)‖)
    (hσt : |σ - 1| ≤ 1 / 16) :
    (1 / 4 : ℝ) * ((V₁ - V₂) ^ 2 + (N₁ - N₂) ^ 2) ≤
      (V₁ - V₂) * spiralMorrisLecarParams.gateDiff V₁ N₁ V₂ N₂ -
        (spiralMorrisLecarParams.voltageDiff V₁ N₁ V₂ N₂ - 2 * σ * (V₁ - V₂)) * (N₁ - N₂) ∧
    (V₁ - V₂ = -(N₁ - N₂) →
      0 < morrisLecarOmega spiralMorrisLecarParams V₁ N₁ V₂ N₂ σ) := by
  let eV := V₁ - V₂; let eN := N₁ - N₂
  have hn_sq := norm_sq_le_sq_add_sq (eV, eN)
  have heV_bd : |eV| ≤ ‖(eV, eN)‖ := by simp [Prod.norm_def]
  have heN_bd : |eN| ≤ ‖(eV, eN)‖ := by simp [Prod.norm_def]
  have hcommon : ‖(eV, eN)‖ * (η * ‖(eV, eN)‖) +
      ‖(eV, eN)‖ * (η * ‖(eV, eN)‖) ≤ (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) :=
    calc ‖(eV, eN)‖ * (η * ‖(eV, eN)‖) + ‖(eV, eN)‖ * (η * ‖(eV, eN)‖)
        = (2 * η) * ‖(eV, eN)‖ ^ 2 := by ring
      _ ≤ (2 * (1 / 16 : ℝ)) * (eV ^ 2 + eN ^ 2) := by gcongr
      _ = (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) := by ring
  have hrem_sum₁ : |eV| * |rem₁| + |eN| * |rem₂| ≤ (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) :=
    (add_le_add (mul_le_mul heV_bd hr1 (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul heN_bd hr2 (abs_nonneg _) (norm_nonneg _))).trans hcommon
  have hrem_sum₂ : |eV| * |rem₂| + |eN| * |rem₁| ≤ (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) :=
    (add_le_add (mul_le_mul heV_bd hr2 (abs_nonneg _) (norm_nonneg _))
      (mul_le_mul heN_bd hr1 (abs_nonneg _) (norm_nonneg _))).trans hcommon
  refine ⟨?_, fun he_opp ↦ ?_⟩
  · have hid : eV * spiralMorrisLecarParams.gateDiff V₁ N₁ V₂ N₂ -
        (spiralMorrisLecarParams.voltageDiff V₁ N₁ V₂ N₂ - 2 * σ * eV) * eN =
        (eV ^ 2 + 5 * eV * eN + 16 * eN ^ 2) + (eV * rem₂ - eN * rem₁) +
          2 * (σ - 1) * eV * eN := by rw [hrem₁_eq, hrem₂_eq]; dsimp [eV, eN]; ring
    have hquad : (7 / 16 : ℝ) * (eV ^ 2 + eN ^ 2) ≤ eV ^ 2 + 5 * eV * eN + 16 * eN ^ 2 := by
      nlinarith [sq_nonneg ((3 : ℝ) * eV + (20 / 3 : ℝ) * eN), sq_nonneg eN]
    have hrem_bd : |eV * rem₂ - eN * rem₁| ≤ (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) :=
      (abs_sub _ _).trans (by rw [abs_mul, abs_mul]; exact hrem_sum₂)
    have hσ_bd : |2 * (σ - 1) * eV * eN| ≤ (1 / 16 : ℝ) * (eV ^ 2 + eN ^ 2) := by
      have hprod : 2 * |eV| * |eN| ≤ eV ^ 2 + eN ^ 2 := by
        nlinarith [sq_nonneg (|eV| - |eN|), sq_abs eV, sq_abs eN]
      calc |2 * (σ - 1) * eV * eN| = |σ - 1| * (2 * |eV| * |eN|) := by
            rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (two_pos.le : (0 : ℝ) ≤ 2)]; ring
        _ ≤ (1 / 16 : ℝ) * (eV ^ 2 + eN ^ 2) := by gcongr
    have := neg_le_of_abs_le hrem_bd; have := neg_le_of_abs_le hσ_bd
    change (1 / 4 : ℝ) * (eV ^ 2 + eN ^ 2) ≤ _; rw [hid]; linarith
  · have hid : morrisLecarOmega spiralMorrisLecarParams V₁ N₁ V₂ N₂ σ =
        (-6 * eV ^ 2 - 15 * eV * eN - eN ^ 2) - 2 * (σ - 1) * eV ^ 2 +
          (eV * rem₁ + eN * rem₂) := by
      rw [morrisLecarOmega_def, hrem₁_eq, hrem₂_eq]; dsimp [eV, eN]; ring
    have hquad : -6 * eV ^ 2 - 15 * eV * eN - eN ^ 2 = 4 * (eV ^ 2 + eN ^ 2) := by
      change eV = -eN at he_opp; rw [he_opp]; ring
    have hrem_bd : |eV * rem₁ + eN * rem₂| ≤ (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul]; exact hrem_sum₁)
    have hσ_bd : |2 * (σ - 1) * eV ^ 2| ≤ (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) := by
      calc |2 * (σ - 1) * eV ^ 2| = 2 * |σ - 1| * eV ^ 2 := by
            rw [abs_mul, abs_mul, abs_of_nonneg (two_pos.le : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg eV)]
        _ ≤ 2 * (1 / 16 : ℝ) * (eV ^ 2 + eN ^ 2) := by gcongr; linarith [sq_nonneg eN]
        _ = (1 / 8 : ℝ) * (eV ^ 2 + eN ^ 2) := by ring
    have := neg_le_of_abs_le hrem_bd; have := le_of_abs_le hσ_bd
    change 0 < eV ^ 2 + eN ^ 2 at hr_pos; rw [hid, hquad]; linarith

/-- **Refutation of eventual nonpositivity of the quadratic Lyapunov goal derivative**:
for the biophysical parameter vector `spiralMorrisLecarParams` (`IsPhysical`) and adaptation gain
`γ = 1 > 0`, there exist a global adaptive trajectory `(V₁, N₁, V₂, N₂, σ)` on `[0, ∞)` with
positive initial coupling `σ 0 = 1 > 0`, distinct states at all finite times `t ≥ 0`, uniformly
bounded coordinates, asymptotic synchronization `morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t) → 0`,
and monotone finite-limit convergence of `σ`, such that the orbital derivative `morrisLecarOmega`
and `deriv (fun u ↦ morrisLecarGoal ...)` are strictly positive at arbitrarily large times. -/
theorem exists_physical_adaptiveSyncSol_lyapunov_deriv_pos_frequently :
    ∃ (V₁ N₁ V₂ N₂ σ : ℝ → ℝ) (M : ℝ),
      0 < M ∧
      spiralMorrisLecarParams.IsPhysical ∧
      spiralMorrisLecarParams.IsAdaptiveSyncSolOn 1 (Ici 0) V₁ N₁ V₂ N₂ σ ∧
      σ 0 = 1 ∧
      (V₁ 0, N₁ 0) ≠ (V₂ 0, N₂ 0) ∧
      (∀ t ≥ (0 : ℝ), (V₁ t, N₁ t) ≠ (V₂ t, N₂ t) ∧
        0 < morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) ∧
      (∀ t ≥ (0 : ℝ), |V₁ t| ≤ M ∧ |V₂ t| ≤ M ∧ |N₁ t| ≤ M ∧ |N₂ t| ≤ M) ∧
      IsAsymptoticallyCoordSynchronized (fun t ↦ (V₁ t, N₁ t)) (fun t ↦ (V₂ t, N₂ t)) ∧
      Tendsto (fun t ↦ morrisLecarGoal (V₁ t - V₂ t) (N₁ t - N₂ t)) atTop (𝓝 0) ∧
      MonotoneOn σ (Ici 0) ∧
      (∃ σInf : ℝ, Tendsto σ atTop (𝓝 σInf)) ∧
      (∀ T : ℝ, ∃ t ≥ T,
        0 < morrisLecarOmega spiralMorrisLecarParams (V₁ t) (N₁ t) (V₂ t) (N₂ t) (σ t) ∧
        0 < deriv (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) t) ∧
      (¬ ∃ T : ℝ, ∀ t ≥ T,
        morrisLecarOmega spiralMorrisLecarParams (V₁ t) (N₁ t) (V₂ t) (N₂ t) (σ t) ≤ 0) ∧
      (¬ ∃ T : ℝ, AntitoneOn (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) (Ici T)) ∧
      (¬ ∃ T ≥ (0 : ℝ), ∀ t ≥ T, (V₁ t, N₁ t) = (V₂ t, N₂ t)) := by
  let p := spiralMorrisLecarParams
  let xStar : ℝ × ℝ := (0, 1 / 2)
  obtain ⟨r, η, ε, hr_pos, hr_16, _, hη_le, hε_pos, hrem₂, z, hz_univ, hzK⟩ :=
    spiral_global_trap
  obtain ⟨hz0_eq, hsol⟩ :=
    (p.isGlobalForwardODESol_adaptiveField_iff 1 ((ε, 1 / 2), ((-ε, 1 / 2), 1)) z).mp hz_univ
  let V₁ : ℝ → ℝ := fun t ↦ (z t).1.1; let N₁ : ℝ → ℝ := fun t ↦ (z t).1.2
  let V₂ : ℝ → ℝ := fun t ↦ (z t).2.1.1; let N₂ : ℝ → ℝ := fun t ↦ (z t).2.1.2
  let σ : ℝ → ℝ := fun t ↦ (z t).2.2; let M : ℝ := 1 + r
  have hM_pos : 0 < M := by dsimp [M]; linarith
  have hbdd : ∀ t ≥ (0 : ℝ), |V₁ t| ≤ M ∧ |V₂ t| ≤ M ∧ |N₁ t| ≤ M ∧ |N₂ t| ≤ M := fun t ht ↦ by
    have hztK := hzK t ht
    have h1 := mem_closedBall.mp hztK.1; have h2 := mem_closedBall.mp hztK.2.1
    rw [dist_eq_norm] at h1 h2
    have hV1 : |V₁ t| ≤ ‖(z t).1 - xStar‖ := by simp [V₁, xStar, Prod.norm_def]
    have hN1 : |N₁ t - 1 / 2| ≤ ‖(z t).1 - xStar‖ := by simp [N₁, xStar, Prod.norm_def]
    have hV2 : |V₂ t| ≤ ‖(z t).2.1 - xStar‖ := by simp [V₂, xStar, Prod.norm_def]
    have hN2 : |N₂ t - 1 / 2| ≤ ‖(z t).2.1 - xStar‖ := by simp [N₂, xStar, Prod.norm_def]
    have hN1_abs : |N₁ t| ≤ M := abs_le.mpr
      ⟨by linarith [(abs_le.mp (hN1.trans h1)).1], by linarith [(abs_le.mp (hN1.trans h1)).2]⟩
    have hN2_abs : |N₂ t| ≤ M := abs_le.mpr
      ⟨by linarith [(abs_le.mp (hN2.trans h2)).1], by linarith [(abs_le.mp (hN2.trans h2)).2]⟩
    exact ⟨hV1.trans (h1.trans (by linarith)), hV2.trans (h2.trans (by linarith)),
      hN1_abs, hN2_abs⟩
  have hinit_σ : σ 0 = 1 := by change (z 0).2.2 = 1; rw [hz0_eq]
  have hinit_ne : (V₁ 0, N₁ 0) ≠ (V₂ 0, N₂ 0) := fun heq ↦ by
    have hV := congrArg Prod.fst heq
    have h1 : V₁ 0 = ε := by change (z 0).1.1 = ε; rw [hz0_eq]
    have h2 : V₂ 0 = -ε := by change (z 0).2.1.1 = -ε; rw [hz0_eq]
    linarith
  obtain ⟨hsync, _, _, hgoal_lim, hσ_mono, _, hσ_lim⟩ :=
    p.tendsto_sync_of_isAdaptiveSyncSolOn_Ici_bounded spiralMorrisLecarParams_isPhysical
      zero_lt_one hsol hbdd
  obtain ⟨hne_all, hpos_all, hnot_ev⟩ :=
    p.not_eventually_eq_of_isAdaptiveSyncSolOn_of_ne hsol hinit_ne
  let eV : ℝ → ℝ := fun t ↦ V₁ t - V₂ t; let eN : ℝ → ℝ := fun t ↦ N₁ t - N₂ t
  let eV' : ℝ → ℝ := fun t ↦ p.voltageDiff (V₁ t) (N₁ t) (V₂ t) (N₂ t) - 2 * σ t * eV t
  let eN' : ℝ → ℝ := fun t ↦ p.gateDiff (V₁ t) (N₁ t) (V₂ t) (N₂ t)
  have herr_deriv : ∀ t ∈ Ici (0 : ℝ),
      HasDerivWithinAt eV (eV' t) (Ici 0) t ∧ HasDerivWithinAt eN (eN' t) (Ici 0) t := fun t ht ↦
    p.hasDerivWithinAt_error_of_isCoupledSolOn hsol.isCoupledSolOn ht
  have hz_cont := hz_univ.continuousOn
  have h1c := continuous_fst.comp_continuousOn hz_cont
  have h2c := continuous_fst.comp_continuousOn (continuous_snd.comp_continuousOn hz_cont)
  have hσc := continuous_snd.comp_continuousOn (continuous_snd.comp_continuousOn hz_cont)
  have hsf := p.contDiff_singleField.continuous
  have heV'_cont : ContinuousOn eV' (Ici 0) := by
    have hvd : ContinuousOn (fun t ↦ p.voltageDiff (V₁ t) (N₁ t) (V₂ t) (N₂ t)) (Ici 0) :=
      (((continuous_fst.comp hsf).comp_continuousOn h1c).sub
        ((continuous_fst.comp hsf).comp_continuousOn h2c)).congr fun _ _ ↦ rfl
    exact hvd.sub ((continuousOn_const.mul hσc).mul
      ((continuous_fst.comp_continuousOn h1c).sub (continuous_fst.comp_continuousOn h2c)))
  have heN'_cont : ContinuousOn eN' (Ici 0) :=
    (((continuous_snd.comp hsf).comp_continuousOn h1c).sub
      ((continuous_snd.comp hsf).comp_continuousOn h2c)).congr fun _ _ ↦ rfl
  have hr_pos_all : ∀ t ∈ Ici (0 : ℝ), 0 < eV t ^ 2 + eN t ^ 2 := fun t ht ↦ by
    have h := hpos_all t ht; rw [morrisLecarGoal_def] at h; linarith
  have hrot_pos : ∀ t ∈ Ici (0 : ℝ),
      (1 / 4 : ℝ) * (eV t ^ 2 + eN t ^ 2) ≤ eV t * eN' t - eV' t * eN t ∧
      (eV t = -eN t → 0 < morrisLecarOmega p (V₁ t) (N₁ t) (V₂ t) (N₂ t) (σ t)) := fun t ht ↦ by
    obtain ⟨hr1, hr2, hσt⟩ := spiral_error_rem_bounds hr_16 hrem₂ hzK ht
    exact spiral_rot_and_omega_pos hη_le (hr_pos_all t ht) rfl rfl hr1 hr2 hσt
  have heV0_pos : 0 < eV 0 := by
    have h1 : V₁ 0 = ε := by change (z 0).1.1 = ε; rw [hz0_eq]
    have h2 : V₂ 0 = -ε := by change (z 0).2.1.1 = -ε; rw [hz0_eq]
    dsimp [eV]; linarith
  have heN0_zero : eN 0 = 0 := by
    have h1 : N₁ 0 = 1 / 2 := by change (z 0).1.2 = 1 / 2; rw [hz0_eq]
    have h2 : N₂ 0 = 1 / 2 := by change (z 0).2.1.2 = 1 / 2; rw [hz0_eq]
    dsimp [eN]; linarith
  obtain ⟨φ, hφ_cont, hφ_lb, hpolar⟩ := spiral_polar_phase (fun t ht ↦ (herr_deriv t ht).1)
    (fun t ht ↦ (herr_deriv t ht).2) heV'_cont heN'_cont hr_pos_all
    (fun t ht ↦ (hrot_pos t ht).1) heV0_pos heN0_zero
  have hfreq : ∀ T : ℝ, ∃ t ≥ T,
      0 < morrisLecarOmega p (V₁ t) (N₁ t) (V₂ t) (N₂ t) (σ t) ∧
      0 < deriv (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) t := by
    intro T
    let T₀ : ℝ := max T 1
    have hT₀_ge0 : 0 ≤ T₀ := zero_le_one.trans (le_max_right T 1)
    obtain ⟨k, hk⟩ : ∃ k : ℕ, φ T₀ < 3 * Real.pi / 4 + k * (2 * Real.pi) := by
      have htend : Tendsto (fun n : ℕ ↦ 3 * Real.pi / 4 + (n : ℝ) * (2 * Real.pi)) atTop atTop :=
        Filter.tendsto_atTop_add_const_left atTop (3 * Real.pi / 4)
          (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))
      exact (Filter.tendsto_atTop.mp htend (φ T₀ + 1)).exists.imp fun n hn ↦ by linarith
    let θ : ℝ := 3 * Real.pi / 4 + k * (2 * Real.pi)
    let T₁ : ℝ := max T₀ (4 * θ)
    have hθ_le : θ ≤ φ T₁ :=
      (by linarith [le_max_right T₀ (4 * θ)] : θ ≤ T₁ / 4).trans
        (hφ_lb T₁ (hT₀_ge0.trans (le_max_left _ _)))
    obtain ⟨t, ht_icc, hφt⟩ := intermediate_value_Icc (le_max_left T₀ (4 * θ))
      (hφ_cont.mono (fun _ hs ↦ hT₀_ge0.trans hs.1)) ⟨hk.le, hθ_le⟩
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans ht_icc.1)
    have hcos_eq : Real.cos (φ t) = -Real.sqrt 2 / 2 := by
      rw [hφt, Real.cos_add_nat_mul_two_pi, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.cos_pi_sub, Real.cos_pi_div_four]; ring
    have hsin_eq : Real.sin (φ t) = Real.sqrt 2 / 2 := by
      rw [hφt, Real.sin_add_nat_mul_two_pi, show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring,
        Real.sin_pi_sub, Real.sin_pi_div_four]
    have he_opp : eV t = -eN t := by
      obtain ⟨h1, h2⟩ := hpolar t ht_pos.le
      linear_combination h1 + h2 + Real.sqrt (eV t ^ 2 + eN t ^ 2) * (hcos_eq + hsin_eq)
    have hΩ_pos := (hrot_pos t ht_pos.le).2 he_opp
    have hderiv_eq : deriv (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) t =
        morrisLecarOmega p (V₁ t) (N₁ t) (V₂ t) (N₂ t) (σ t) :=
      ((hasDerivWithinAt_morrisLecarGoal_of_isCoupledSolOn hsol.isCoupledSolOn
        ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)).deriv
    exact ⟨t, (le_max_left T 1).trans ht_icc.1, hΩ_pos, hderiv_eq ▸ hΩ_pos⟩
  have hnot_ω : ¬ ∃ T : ℝ, ∀ t ≥ T,
      morrisLecarOmega p (V₁ t) (N₁ t) (V₂ t) (N₂ t) (σ t) ≤ 0 := by
    rintro ⟨T, hT⟩; obtain ⟨t, ht, hpos, _⟩ := hfreq T; linarith [hT t ht]
  have hnot_anti : ¬ ∃ T : ℝ,
      AntitoneOn (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) (Ici T) := by
    rintro ⟨T, hanti⟩
    obtain ⟨t, ht, _, hderiv_pos⟩ := hfreq (max T 1)
    have ht_geT : T ≤ t := (le_max_left T 1).trans ht
    have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right T 1).trans ht)
    have hd := (hasDerivWithinAt_morrisLecarGoal_of_isCoupledSolOn hsol.isCoupledSolOn
      ht_pos.le).hasDerivAt (Ici_mem_nhds ht_pos)
    have hd_gt : HasDerivWithinAt (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u))
        (deriv (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) t) (Ioi t) t := by
      rw [hd.deriv]; exact hd.hasDerivWithinAt
    have hslope : Tendsto (slope (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) t)
        (𝓝[>] t) (𝓝 (deriv (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) t)) :=
      (hasDerivWithinAt_iff_tendsto_slope.mp hd_gt).mono_left
        (nhdsWithin_mono t fun _ (hs : t < _) ↦ ⟨hs, hs.ne'⟩)
    have hle : deriv (fun u ↦ morrisLecarGoal (V₁ u - V₂ u) (N₁ u - N₂ u)) t ≤ 0 :=
      le_of_tendsto hslope <| eventually_nhdsWithin_of_forall fun s (hs : t < s) ↦ by
        rw [slope_def_field]
        exact div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hanti ht_geT (ht_geT.trans hs.le) hs.le)) (sub_nonneg.mpr hs.le)
    linarith
  exact ⟨V₁, N₁, V₂, N₂, σ, M, hM_pos, spiralMorrisLecarParams_isPhysical, hsol, hinit_σ,
    hinit_ne, fun t ht ↦ ⟨hne_all t ht, hpos_all t ht⟩, hbdd, hsync, hgoal_lim, hσ_mono, hσ_lim,
    hfreq, hnot_ω, hnot_anti, hnot_ev⟩

end Papers.arxiv_2311_06955
