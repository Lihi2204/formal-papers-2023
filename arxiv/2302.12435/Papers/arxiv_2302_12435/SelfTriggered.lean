module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masako Kishida, "Greedy Synthesis of Event- and Self-Triggered Controls with Control
Lyapunov-Barrier Function", arXiv:2302.12435 (v1), https://arxiv.org/abs/2302.12435. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2302.12435/README.md. -/

public import Papers.arxiv_2302_12435.EventTriggered

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Greedy Self-Triggered Control, Fixed-Point Solvability, and Digital Implementation

Formalization of the greedy self-triggered control synthesis, implicit velocity-horizon fixed-point
existence and uniqueness, digital sampled-data implementation, and statement discrepancies in the
self-triggered horizon and digital sample bounds:

1. **Self-triggered execution times and admissible horizon sets**:
   `Papers.«arxiv-2302.12435».selfTriggeredTimes`,
   `Papers.«arxiv-2302.12435».printedAdmissibleHorizonSet`, and
   `Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet`.
2. **Self-triggered step map and admissibility theorem**:
   `Papers.«arxiv-2302.12435».selfTriggeredStep`, `Papers.«arxiv-2302.12435».localVelSup`,
   trajectory invariant
   `Papers.«arxiv-2302.12435».selfTriggeredStep_mem_repairedAdmissibleHorizonSet`, interval safety
   and Lyapunov decay `Papers.«arxiv-2302.12435».selfTriggeredStep_safety_and_lyapunov`,
   degenerate zero-velocity companion
   `Papers.«arxiv-2302.12435».selfTriggered_zero_vel_margin_const`, and horizon bounds
   `Papers.«arxiv-2302.12435».selfTriggeredStep_le_repaired_withTop_sup` and
   `Papers.«arxiv-2302.12435».selfTriggeredStep_le_repaired_real_sup`.
3. **Implicit fixed-point existence and uniqueness**:
   `Papers.«arxiv-2302.12435».existsUnique_selfTriggered_fixedPoint` proving via uniform continuity
   on compact intervals and the Intermediate Value Theorem that the coupled local-supremum
   fixed-point equation admits a unique strictly positive solution `(Γₖ, Mₖ)` whenever
   `f(xₖ) + g(xₖ) uₖ ≠ 0`.
4. **Admissible horizon discrepancy counterexample**:
   `Papers.«arxiv-2302.12435».erratum_gamma_bd_printed_empty` constructing a genuine 1D CLF-CBF
   plant and global closed-loop trajectory with `p₀(x₀) = -9/8 < 0 < ε_clf` where the printed
   admissible set is empty (`= ∅`), whereas the repaired bound holds.
5. **Digital implementation and discrete-sample discrepancies**:
   `Papers.«arxiv-2302.12435».digitalSampleP`, `Papers.«arxiv-2302.12435».digitalSampleQ`,
   `Papers.«arxiv-2302.12435».digitalStepCount`,
   `Papers.«arxiv-2302.12435».digitalSelfTriggeredMap`, repaired bounds
   `Papers.«arxiv-2302.12435».digitalSelfTriggeredMap_bounds` and
   `Papers.«arxiv-2302.12435».digitalSamples_nonneg_of_lt_ceil`, and the counterexamples
   `Papers.«arxiv-2302.12435».erratum_digital_implementation_counterexamples`.

## Main declarations

- `Papers.«arxiv-2302.12435».selfTriggeredTimes`,
  `Papers.«arxiv-2302.12435».printedAdmissibleHorizonSet`,
  `Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet`.
- `Papers.«arxiv-2302.12435».selfTriggeredStep`, `Papers.«arxiv-2302.12435».localVelSup`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_pos`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_mem_repairedAdmissibleHorizonSet`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_le_repaired_withTop_sup`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_le_repaired_real_sup`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_le_repaired_real_sup_else`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_safety_and_lyapunov`,
  `Papers.«arxiv-2302.12435».selfTriggered_zero_vel_margin_const`.
- `Papers.«arxiv-2302.12435».existsUnique_selfTriggered_fixedPoint`.
- `Papers.«arxiv-2302.12435».erratum_gamma_bd_printed_empty`.
- `Papers.«arxiv-2302.12435».digitalSampleP`, `Papers.«arxiv-2302.12435».digitalSampleQ`,
  `Papers.«arxiv-2302.12435».digitalStepCount`, `Papers.«arxiv-2302.12435».digitalSelfTriggeredMap`,
  `Papers.«arxiv-2302.12435».digitalStepCount_le`,
  `Papers.«arxiv-2302.12435».mem_Icc_le_digitalStepCount`,
  `Papers.«arxiv-2302.12435».le_digitalStepCount_of_forall`,
  `Papers.«arxiv-2302.12435».digitalSelfTriggeredMap_bounds`,
  `Papers.«arxiv-2302.12435».digitalSamples_nonneg_of_lt_ceil`,
  `Papers.«arxiv-2302.12435».erratum_digital_implementation_counterexamples`.

## Source correspondence

- Source preprint: `arXiv:2302.12435v1` (`arxiv.tex`,
  `\label{sec:st}`).
- `\label{eq:update_time2}`: `Papers.«arxiv-2302.12435».selfTriggeredTimes`.
- `\label{eq:gamma_bd}`, `\label{thm:st_bound}`, `\label{eq:st_app}`, `\label{eq:M}` (first),
  `\label{eq:st_app1}`: `Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep`, `Papers.«arxiv-2302.12435».localVelSup`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_mem_repairedAdmissibleHorizonSet`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_le_repaired_withTop_sup`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_le_repaired_real_sup`,
  `Papers.«arxiv-2302.12435».selfTriggeredStep_safety_and_lyapunov`,
  `Papers.«arxiv-2302.12435».selfTriggered_zero_vel_margin_const`,
  `Papers.«arxiv-2302.12435».existsUnique_selfTriggered_fixedPoint`.
- `\label{eq:st_app3}`, `\label{eq:M}` (second): `Papers.«arxiv-2302.12435».digitalSampleP`,
  `Papers.«arxiv-2302.12435».digitalSampleQ`, `Papers.«arxiv-2302.12435».digitalStepCount`,
  `Papers.«arxiv-2302.12435».digitalSelfTriggeredMap`,
  `Papers.«arxiv-2302.12435».digitalSelfTriggeredMap_bounds`,
  `Papers.«arxiv-2302.12435».digitalSamples_nonneg_of_lt_ceil`.

## Formalization Notes

See `Papers/arxiv_2302_12435/README.md` (`## Formalization Notes`) for detailed discussion of
the following Section 4.2 and Section 4.3 statement adjustments and counterexamples:

- Section 4.2 (`\label{eq:gamma_bd}`): in the `else` branch (`p_k(x_k) < ε_clf`), the printed
  definition states `p_k(x(τ)) ≥ 0` instead of `q_k(x(τ)) ≥ 0` (and omits the lower bound
  `t_k ≤ τ`). Whenever `p_k(x_k) < 0`, the printed condition fails at `τ = t_k`, making
  `Papers.arxiv_2302_12435.printedAdmissibleHorizonSet` empty and invalidating the upper bound
  on `Γ(x_k)` as printed (`Papers.arxiv_2302_12435.erratum_gamma_bd_printed_empty`). Using
  `q_k(x(τ)) ≥ 0` for `τ ∈ [t_k, t]` restores Theorem 4.1
  (`Papers.arxiv_2302_12435.selfTriggeredStep_le_repaired_real_sup`).
- Section 4.3 (`\label{eq:st_app3}`):
  1. The printed sample bound asserts `p̄_k(n) ≥ 0 ∧ q̄_k(n) ≥ 0` for all
     `n ∈ [0, ⌈(t_{k+1} - t_k)/Δ⌉)`. This fails at `n = 0` when `p_k(x_k) < 0` and
     `t_{k+1} > t_k`, and fails for `n > n(x_k)` whenever `τ_min > n(x_k) Δ`.
  2. The printed step-count bound asserts `n(x) ∈ [N_min, N_max]` (`N_min = ⌊τ_min / Δ⌋`),
     which fails (`n(x_k) = 0`) when `τ_min ≥ Δ` and `p̄_k(1) < 0` or `q̄_k(1) < 0`. Instead,
     `⌊Γ(x_k) / Δ⌋ ∈ [N_min, N_max]` (`Papers.arxiv_2302_12435.digitalSelfTriggeredMap_bounds`),
     and `p̄_k(m) ≥ 0 ∧ q̄_k(m) ≥ 0` holds for `1 ≤ m < ⌈Γ(x_k) / Δ⌉` when `τ_min ≤ n(x_k) Δ`
     (`Papers.arxiv_2302_12435.digitalSamples_nonneg_of_lt_ceil`), as witnessed in
     `Papers.arxiv_2302_12435.erratum_digital_implementation_counterexamples`.
-/

@[expose] public section

namespace Papers.arxiv_2302_12435

open Filter Metric Set
open scoped BigOperators Matrix NNReal Topology

/-! ## 1. Self-Triggered Update Sequence and Admissible Horizon Sets -/

section SelfTriggeredHorizon

variable {E : Type*}

/-- Recursive self-triggered execution time sequence `t₀ = 0`, `tₖ₊₁ = tₖ + Γ(x(tₖ))`. -/
def selfTriggeredTimes (Γ : E → ℝ) (x : ℝ → E) : ℕ → ℝ
  | 0 => 0
  | k + 1 => selfTriggeredTimes Γ x k + Γ (x (selfTriggeredTimes Γ x k))

@[simp]
theorem selfTriggeredTimes_zero (Γ : E → ℝ) (x : ℝ → E) :
    selfTriggeredTimes Γ x 0 = 0 := rfl

theorem selfTriggeredTimes_succ (Γ : E → ℝ) (x : ℝ → E) (k : ℕ) :
    selfTriggeredTimes Γ x (k + 1) =
      selfTriggeredTimes Γ x k + Γ (x (selfTriggeredTimes Γ x k)) := rfl

/-- Inter-execution time `τₖ = tₖ₊₁ - tₖ = Γ(x(tₖ))` for self-triggered control. -/
theorem selfTriggeredTimes_succ_sub (Γ : E → ℝ) (x : ℝ → E) (k : ℕ) :
    selfTriggeredTimes Γ x (k + 1) - selfTriggeredTimes Γ x k =
      Γ (x (selfTriggeredTimes Γ x k)) := by
  rw [selfTriggeredTimes_succ, add_sub_cancel_left]

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Printed admissible horizon set, which requires `0 ≤ p_k(x(τ))` in the `else` branch. -/
noncomputable def printedAdmissibleHorizonSet {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (x : ℝ → E) (tₖ : ℝ)
    (uₖ : Fin m → ℝ) : Set ℝ :=
  {t : ℝ | tₖ < t ∧
    if εClf ≤ clfMargin f g V uₖ (x tₖ) then
      ∀ τ ∈ Set.Icc tₖ t, 0 ≤ clfMargin f g V uₖ (x τ) ∧ 0 ≤ cbfMargin f g h α uₖ (x τ)
    else
      (∀ τ ∈ Set.Icc tₖ t, 0 ≤ clfMargin f g V uₖ (x τ)) ∧ t ≤ tₖ + τBd}

theorem printedAdmissibleHorizonSet_def {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (x : ℝ → E) (tₖ : ℝ) (uₖ : Fin m → ℝ) :
    printedAdmissibleHorizonSet f g V h α εClf τBd x tₖ uₖ =
      {t : ℝ | tₖ < t ∧
        if εClf ≤ clfMargin f g V uₖ (x tₖ) then
          ∀ τ ∈ Set.Icc tₖ t, 0 ≤ clfMargin f g V uₖ (x τ) ∧ 0 ≤ cbfMargin f g h α uₖ (x τ)
        else
          (∀ τ ∈ Set.Icc tₖ t, 0 ≤ clfMargin f g V uₖ (x τ)) ∧ t ≤ tₖ + τBd} := rfl

/-- Repaired admissible horizon set requiring `0 ≤ q_k(x(τ))` and `t ≤ tₖ + τ_bd` in the `else`
branch so safety is maintained while stability violation is bounded in duration by `τ_bd`. -/
noncomputable def repairedAdmissibleHorizonSet {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (x : ℝ → E) (tₖ : ℝ)
    (uₖ : Fin m → ℝ) : Set ℝ :=
  {t : ℝ | tₖ < t ∧
    if εClf ≤ clfMargin f g V uₖ (x tₖ) then
      ∀ τ ∈ Set.Icc tₖ t, 0 ≤ clfMargin f g V uₖ (x τ) ∧ 0 ≤ cbfMargin f g h α uₖ (x τ)
    else
      (∀ τ ∈ Set.Icc tₖ t, 0 ≤ cbfMargin f g h α uₖ (x τ)) ∧ t ≤ tₖ + τBd}

theorem repairedAdmissibleHorizonSet_def {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (x : ℝ → E) (tₖ : ℝ) (uₖ : Fin m → ℝ) :
    repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ uₖ =
      {t : ℝ | tₖ < t ∧
        if εClf ≤ clfMargin f g V uₖ (x tₖ) then
          ∀ τ ∈ Set.Icc tₖ t, 0 ≤ clfMargin f g V uₖ (x τ) ∧ 0 ≤ cbfMargin f g h α uₖ (x τ)
        else
          (∀ τ ∈ Set.Icc tₖ t, 0 ≤ cbfMargin f g h α uₖ (x τ)) ∧ t ≤ tₖ + τBd} := rfl

/-- In the `else` branch `¬ (ε_clf ≤ p_k(x(tₖ)))`,
`Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet` is bounded above by `tₖ + τ_bd`. -/
theorem bddAbove_repairedAdmissibleHorizonSet_of_else {m : ℕ} (f : E → E)
    (g : Fin m → E → E) (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (x : ℝ → E) (tₖ : ℝ)
    (uₖ : Fin m → ℝ) (hp : ¬ εClf ≤ clfMargin f g V uₖ (x tₖ)) :
    BddAbove (repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ uₖ) := by
  refine ⟨tₖ + τBd, fun t ht ↦ ?_⟩
  simp only [repairedAdmissibleHorizonSet_def, Set.mem_ofPred_eq, hp, ↓reduceIte] at ht
  exact ht.2.2

end SelfTriggeredHorizon

/-! ## 2. Self-Triggered Step Map and Horizon Bound Theorem -/

section SelfTriggeredTheorem

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Self-triggered inter-execution time formula
$\Gamma(x_k) = \min\!\left(\frac{\varepsilon_{\mathrm{clf}}}{L_{\mathrm{clf}} M_k},\,
\frac{\varepsilon_{\mathrm{cbf}}}{L_{\mathrm{cbf}} M_k}\right)$ if
$p_k(x_k) \ge \varepsilon_{\mathrm{clf}}$,
and $\min\!\left(\frac{\varepsilon_{\mathrm{cbf}}}{L_{\mathrm{cbf}} M_k},\, \tau_{bd}\right)$
otherwise. -/
noncomputable def selfTriggeredStep (εClf εCbf τBd LClf LCbf Mk pAtXk : ℝ) : ℝ :=
  if εClf ≤ pAtXk then
    min (εClf / (LClf * Mk)) (εCbf / (LCbf * Mk))
  else
    min (εCbf / (LCbf * Mk)) τBd

theorem selfTriggeredStep_def (εClf εCbf τBd LClf LCbf Mk pAtXk : ℝ) :
    selfTriggeredStep εClf εCbf τBd LClf LCbf Mk pAtXk =
      if εClf ≤ pAtXk then
        min (εClf / (LClf * Mk)) (εCbf / (LCbf * Mk))
      else
        min (εCbf / (LCbf * Mk)) τBd := rfl

/-- Local velocity supremum $M_k = \sup_{t \in [t_k, t_k + \Gamma_k)} \|f(x(t)) + g(x(t)) u_k\|$. -/
noncomputable def localVelSup {m : ℕ} (f : E → E) (g : Fin m → E → E) (uₖ : Fin m → ℝ)
    (x : ℝ → E) (tₖ Γₖ : ℝ) : ℝ :=
  sSup ((fun t ↦ ‖ODE.controlAffineField f g uₖ (x t)‖) '' Set.Ico tₖ (tₖ + Γₖ))

theorem localVelSup_def {m : ℕ} (f : E → E) (g : Fin m → E → E) (uₖ : Fin m → ℝ)
    (x : ℝ → E) (tₖ Γₖ : ℝ) :
    localVelSup f g uₖ x tₖ Γₖ =
      sSup ((fun t ↦ ‖ODE.controlAffineField f g uₖ (x t)‖) '' Set.Ico tₖ (tₖ + Γₖ)) := rfl

/-- Strict positivity `0 < Papers.«arxiv-2302.12435».selfTriggeredStep` when all parameters and
`M_k` are strictly positive. -/
theorem selfTriggeredStep_pos {εClf εCbf τBd LClf LCbf Mk : ℝ} (pAtXk : ℝ)
    (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (hLClf : 0 < LClf) (hLCbf : 0 < LCbf) (hMk : 0 < Mk) :
    0 < selfTriggeredStep εClf εCbf τBd LClf LCbf Mk pAtXk := by
  rw [selfTriggeredStep_def]
  split_ifs
  · exact lt_min (div_pos hεClf (mul_pos hLClf hMk)) (div_pos hεCbf (mul_pos hLCbf hMk))
  · exact lt_min (div_pos hεCbf (mul_pos hLCbf hMk)) hτBd

/-- Trajectory displacement bound `‖x(τ) - x(tₖ)‖ ≤ M_k * Γ_k` for all `τ ∈ [tₖ, tₖ + Γ_k]` when
`0 < Γ_k` and `M_k = localVelSup f g uₖ x tₖ Γ_k` is finite (bounded above on `[tₖ, tₖ + Γ_k)`). -/
private lemma norm_sub_le_localVelSup_mul {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {uₖ : Fin m → ℝ} {x : ℝ → E} {tₖ Γₖ : ℝ} (hΓ : 0 < Γₖ)
    (hbdd : BddAbove ((fun t ↦ ‖ODE.controlAffineField f g uₖ (x t)‖) ''
      Set.Ico tₖ (tₖ + Γₖ)))
    (hxOde : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      HasDerivWithinAt x (ODE.controlAffineField f g uₖ (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) τ) :
    ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      ‖x τ - x tₖ‖ ≤ localVelSup f g uₖ x tₖ Γₖ * Γₖ := by
  let Mk : ℝ := localVelSup f g uₖ x tₖ Γₖ
  have hMk_nonneg : 0 ≤ Mk := by
    refine le_trans (norm_nonneg _) (le_csSup hbdd ⟨tₖ, ⟨le_rfl, by linarith⟩, rfl⟩)
  have hIco : ∀ τ ∈ Set.Ico tₖ (tₖ + Γₖ), ‖x τ - x tₖ‖ ≤ Mk * Γₖ := by
    intro τ hτ
    have hdisp : ‖x τ - x tₖ‖ ≤ Mk * (τ - tₖ) := by
      have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := x) (f' := fun s ↦ ODE.controlAffineField f g uₖ (x s))
        (s := Set.Icc tₖ τ) (C := Mk)
        (fun s hs ↦ (hxOde s ⟨hs.1, hs.2.trans hτ.2.le⟩).mono (Set.Icc_subset_Icc_right hτ.2.le))
        (fun s hs ↦ le_csSup hbdd ⟨s, ⟨hs.1, hs.2.trans_lt hτ.2⟩, rfl⟩)
        (convex_Icc tₖ τ) ⟨le_rfl, hτ.1⟩ ⟨hτ.1, le_rfl⟩
      simpa only [Real.norm_of_nonneg (sub_nonneg.mpr hτ.1)] using hmv
    exact hdisp.trans (mul_le_mul_of_nonneg_left (by linarith [hτ.2]) hMk_nonneg)
  intro τ hτ
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · have hcont : ContinuousWithinAt (fun s ↦ ‖x s - x tₖ‖) (Set.Icc tₖ (tₖ + Γₖ)) (tₖ + Γₖ) :=
      ((hxOde (tₖ + Γₖ) ⟨le_add_of_nonneg_right hΓ.le, le_rfl⟩).continuousWithinAt.sub
        continuousWithinAt_const).norm
    have hne : (𝓝[Set.Ico tₖ (tₖ + Γₖ)] (tₖ + Γₖ)).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico (by linarith : tₖ ≠ tₖ + Γₖ)]
      exact ⟨by linarith, le_rfl⟩
    have htend : Tendsto (fun s ↦ ‖x s - x tₖ‖) (𝓝[Set.Ico tₖ (tₖ + Γₖ)] (tₖ + Γₖ))
        (𝓝 ‖x (tₖ + Γₖ) - x tₖ‖) :=
      hcont.mono Set.Ico_subset_Icc_self
    refine le_of_tendsto htend (eventually_nhdsWithin_of_forall fun s hs ↦ hIco s hs)
  · exact hIco τ ⟨hτ.1, hlt⟩

/-- **Self-triggered horizon admissibility** (**Theorem 4.1**, `\label{thm:st_bound}`,
`\label{eq:gamma_bd}`, `\label{eq:st_app}`, `\label{eq:M}`; continuous-time counterpart to digital
`\label{eq:st_app3}`): under uniform velocity and margin Lipschitz bounds
(`Papers.«arxiv-2302.12435».EventTriggerLipschitzBounds`) and `CLF-CBF-R-QP` feasibility at
`x(tₖ)`, the endpoint `tₖ + Γₖ` generated by `Papers.«arxiv-2302.12435».selfTriggeredStep` belongs
to `Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet`, so both safety (`q_k(x(τ)) ≥ 0`) and
(in the primary branch) stability (`p_k(x(τ)) ≥ 0`) hold on `[tₖ, tₖ + Γₖ]`. -/
theorem selfTriggeredStep_mem_repairedAdmissibleHorizonSet {m : ℕ} {f : E → E}
    {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    {x : ℝ → E} {tₖ Γₖ Mk : ℝ}
    (hMkPos : 0 < Mk)
    (hΓEq : Γₖ = selfTriggeredStep εClf εCbf τBd B.lipClf B.lipCbf Mk
      (clfMargin f g V (uSeq k) (x tₖ)))
    (hMkEq : Mk = localVelSup f g (uSeq k) x tₖ Γₖ)
    (hvFeas : Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
      (greedyQPRhs f V h γ α εCbf (x tₖ)) vₖ)
    (hxD : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), x τ ∈ D)
    (hxOde : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) τ) :
    tₖ + Γₖ ∈ repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ (uSeq k) := by
  have hΓPos : 0 < Γₖ := by
    rw [hΓEq]
    exact selfTriggeredStep_pos _ hεClf hεCbf hτBd B.lipClf_pos B.lipCbf_pos hMkPos
  have hbdd : BddAbove ((fun t ↦ ‖ODE.controlAffineField f g (uSeq k) (x t)‖) ''
      Set.Ico tₖ (tₖ + Γₖ)) := by
    refine ⟨B.velBound, ?_⟩
    rintro _ ⟨τ, hτ, rfl⟩
    exact B.vel_le k (x τ) (hxD τ ⟨hτ.1, hτ.2.le⟩)
  have hdisp : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), ‖x τ - x tₖ‖ ≤ Mk * Γₖ := by
    rw [hMkEq]
    exact norm_sub_le_localVelSup_mul hΓPos hbdd hxOde
  have hq_tk : εCbf ≤ cbfMargin f g h α (uSeq k) (x tₖ) := by
    rw [huEq]
    exact εCbf_le_cbfMargin_of_greedyQP hvFeas
  have hcbf_all : Mk * Γₖ ≤ εCbf / (B.lipCbf : ℝ) →
      ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), 0 ≤ cbfMargin f g h α (uSeq k) (x τ) := by
    intro hbound τ hτ
    have hdist : dist (cbfMargin f g h α (uSeq k) (x tₖ))
        (cbfMargin f g h α (uSeq k) (x τ)) ≤ (B.lipCbf : ℝ) * dist (x tₖ) (x τ) :=
      (B.lipschitz_cbfMargin k).dist_le_mul (x tₖ)
        (hxD tₖ ⟨le_rfl, le_add_of_nonneg_right hΓPos.le⟩) (x τ) (hxD τ hτ)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hdist
    have hlip : cbfMargin f g h α (uSeq k) (x tₖ) - cbfMargin f g h α (uSeq k) (x τ) ≤
        (B.lipCbf : ℝ) * (Mk * Γₖ) :=
      (le_abs_self _).trans (hdist.trans (mul_le_mul_of_nonneg_left (hdisp τ hτ)
        B.lipCbf.coe_nonneg))
    have hmul : (B.lipCbf : ℝ) * (Mk * Γₖ) ≤ εCbf := by
      rwa [← le_div_iff₀' B.lipCbf_pos]
    linarith
  rw [repairedAdmissibleHorizonSet_def, Set.mem_ofPred_eq]
  refine ⟨by linarith, ?_⟩
  split_ifs with hp
  · have hΓ_clf : Mk * Γₖ ≤ εClf / (B.lipClf : ℝ) := by
      rw [hΓEq, selfTriggeredStep_def, ite_eq_left hp, mul_comm Mk _,
        ← le_div_iff₀ hMkPos, div_div]
      exact min_le_left _ _
    have hΓ_cbf : Mk * Γₖ ≤ εCbf / (B.lipCbf : ℝ) := by
      rw [hΓEq, selfTriggeredStep_def, ite_eq_left hp, mul_comm Mk _,
        ← le_div_iff₀ hMkPos, div_div]
      exact min_le_right _ _
    intro τ hτ
    refine ⟨?_, hcbf_all hΓ_cbf τ hτ⟩
    have hdist : dist (clfMargin f g V (uSeq k) (x tₖ))
        (clfMargin f g V (uSeq k) (x τ)) ≤ (B.lipClf : ℝ) * dist (x tₖ) (x τ) :=
      (B.lipschitz_clfMargin k).dist_le_mul (x tₖ)
        (hxD tₖ ⟨le_rfl, le_add_of_nonneg_right hΓPos.le⟩) (x τ) (hxD τ hτ)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hdist
    have hlip : clfMargin f g V (uSeq k) (x tₖ) - clfMargin f g V (uSeq k) (x τ) ≤
        (B.lipClf : ℝ) * (Mk * Γₖ) :=
      (le_abs_self _).trans (hdist.trans (mul_le_mul_of_nonneg_left (hdisp τ hτ)
        B.lipClf.coe_nonneg))
    have hmul : (B.lipClf : ℝ) * (Mk * Γₖ) ≤ εClf := by
      rwa [← le_div_iff₀' B.lipClf_pos]
    linarith
  · have hΓ_cbf : Mk * Γₖ ≤ εCbf / (B.lipCbf : ℝ) := by
      rw [hΓEq, selfTriggeredStep_def, ite_eq_right hp, mul_comm Mk _,
        ← le_div_iff₀ hMkPos, div_div]
      exact min_le_left _ _
    have hΓ_τ : Γₖ ≤ τBd := by
      rw [hΓEq, selfTriggeredStep_def, ite_eq_right hp]
      exact min_le_right _ _
    exact ⟨hcbf_all hΓ_cbf, by linarith⟩

/-- Unconditional `WithTop ℝ` supremum bound for `Papers.«arxiv-2302.12435».selfTriggeredStep`
(**Theorem 4.1**, `\label{thm:st_bound}`, `\label{eq:gamma_bd}`, `\label{eq:st_app}`,
`\label{eq:M}`): `((tₖ + Γₖ : ℝ) : WithTop ℝ) ≤ sSup ((↑) '' repairedAdmissibleHorizonSet ...)`. -/
theorem selfTriggeredStep_le_repaired_withTop_sup {m : ℕ} {f : E → E}
    {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    {x : ℝ → E} {tₖ Γₖ Mk : ℝ} (hMkPos : 0 < Mk)
    (hΓEq : Γₖ = selfTriggeredStep εClf εCbf τBd B.lipClf B.lipCbf Mk
      (clfMargin f g V (uSeq k) (x tₖ)))
    (hMkEq : Mk = localVelSup f g (uSeq k) x tₖ Γₖ)
    (hvFeas : Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
      (greedyQPRhs f V h γ α εCbf (x tₖ)) vₖ)
    (hxD : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), x τ ∈ D)
    (hxOde : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) τ) :
    ((tₖ + Γₖ : ℝ) : WithTop ℝ) ≤
      sSup (((↑) : ℝ → WithTop ℝ) ''
        repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ (uSeq k)) :=
  le_csSup ⟨⊤, fun _ _ ↦ le_top⟩
    ⟨tₖ + Γₖ, selfTriggeredStep_mem_repairedAdmissibleHorizonSet B hεClf hεCbf hτBd k huEq
      hMkPos hΓEq hMkEq hvFeas hxD hxOde, rfl⟩

/-- **Theorem 4.1** (`\label{thm:st_bound}`, `\label{eq:gamma_bd}`, `\label{eq:st_app}`,
`\label{eq:M}`; continuous-time counterpart to digital `\label{eq:st_app3}`): real-valued horizon
bound `Γₖ ≤ sSup (repairedAdmissibleHorizonSet ...) - tₖ` whenever the repaired admissible horizon
set is bounded above. -/
theorem selfTriggeredStep_le_repaired_real_sup {m : ℕ} {f : E → E}
    {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    {x : ℝ → E} {tₖ Γₖ Mk : ℝ} (hMkPos : 0 < Mk)
    (hΓEq : Γₖ = selfTriggeredStep εClf εCbf τBd B.lipClf B.lipCbf Mk
      (clfMargin f g V (uSeq k) (x tₖ)))
    (hMkEq : Mk = localVelSup f g (uSeq k) x tₖ Γₖ)
    (hvFeas : Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
      (greedyQPRhs f V h γ α εCbf (x tₖ)) vₖ)
    (hxD : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), x τ ∈ D)
    (hxOde : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) τ)
    (hbdd : BddAbove (repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ (uSeq k))) :
    Γₖ ≤ sSup (repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ (uSeq k)) - tₖ := by
  have hmem := selfTriggeredStep_mem_repairedAdmissibleHorizonSet B hεClf hεCbf hτBd k huEq
    hMkPos hΓEq hMkEq hvFeas hxD hxOde
  linarith [le_csSup hbdd hmem]

/-- Unconditional real-valued horizon bound `Γₖ ≤ sSup (repairedAdmissibleHorizonSet ...) - tₖ` in
the `else` branch `¬ (ε_clf ≤ p_k(x(tₖ)))` (where boundedness above by `tₖ + τ_bd` is automatic). -/
theorem selfTriggeredStep_le_repaired_real_sup_else {m : ℕ} {f : E → E}
    {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    {x : ℝ → E} {tₖ Γₖ Mk : ℝ} (hMkPos : 0 < Mk)
    (hp : ¬ εClf ≤ clfMargin f g V (uSeq k) (x tₖ))
    (hΓEq : Γₖ = selfTriggeredStep εClf εCbf τBd B.lipClf B.lipCbf Mk
      (clfMargin f g V (uSeq k) (x tₖ)))
    (hMkEq : Mk = localVelSup f g (uSeq k) x tₖ Γₖ)
    (hvFeas : Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
      (greedyQPRhs f V h γ α εCbf (x tₖ)) vₖ)
    (hxD : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), x τ ∈ D)
    (hxOde : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) τ) :
    Γₖ ≤ sSup (repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ (uSeq k)) - tₖ :=
  selfTriggeredStep_le_repaired_real_sup B hεClf hεCbf hτBd k huEq hMkPos hΓEq hMkEq hvFeas
    hxD hxOde (bddAbove_repairedAdmissibleHorizonSet_of_else f g V h α εClf τBd x tₖ (uSeq k) hp)

/-- **Interval safety and Lyapunov decay along the self-triggered step** (**Theorem 4.1**,
`\label{thm:st_bound}`, `\label{eq:gamma_bd}`, `\label{eq:st_app}`, `\label{eq:M}`): under the
hypotheses of `Papers.«arxiv-2302.12435».selfTriggeredStep_mem_repairedAdmissibleHorizonSet`, on
every `τ ∈ [tₖ, tₖ + Γₖ]`, safety `0 ≤ q_k(x(τ))` holds unconditionally; if
`ε_clf ≤ p_k(x(tₖ))`, then `0 ≤ p_k(x(τ))` and `V(x(τ)) ≤ V(x(tₖ))` hold on `[tₖ, tₖ + Γₖ]`;
otherwise the step duration satisfies `Γₖ ≤ τ_bd`. -/
theorem selfTriggeredStep_safety_and_lyapunov {m : ℕ} {f : E → E}
    {g : Fin m → E → E} {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    {x : ℝ → E} {tₖ Γₖ Mk : ℝ}
    (hMkPos : 0 < Mk)
    (hΓEq : Γₖ = selfTriggeredStep εClf εCbf τBd B.lipClf B.lipCbf Mk
      (clfMargin f g V (uSeq k) (x tₖ)))
    (hMkEq : Mk = localVelSup f g (uSeq k) x tₖ Γₖ)
    (hvFeas : Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
      (greedyQPRhs f V h γ α εCbf (x tₖ)) vₖ)
    (hxD : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), x τ ∈ D)
    (hxOde : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) τ)
    (hVDiff : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), DifferentiableAt ℝ V (x τ)) :
    (∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), 0 ≤ cbfMargin f g h α (uSeq k) (x τ)) ∧
    (εClf ≤ clfMargin f g V (uSeq k) (x tₖ) →
      (∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), 0 ≤ clfMargin f g V (uSeq k) (x τ)) ∧
      (∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), V (x τ) ≤ V (x tₖ))) ∧
    (¬ εClf ≤ clfMargin f g V (uSeq k) (x tₖ) → Γₖ ≤ τBd) := by
  have hmem := selfTriggeredStep_mem_repairedAdmissibleHorizonSet B hεClf hεCbf hτBd k huEq
    hMkPos hΓEq hMkEq hvFeas hxD hxOde
  rw [repairedAdmissibleHorizonSet_def, Set.mem_ofPred_eq] at hmem
  obtain ⟨htt, hbranch⟩ := hmem
  by_cases hp : εClf ≤ clfMargin f g V (uSeq k) (x tₖ)
  · simp only [hp, ↓reduceIte] at hbranch
    refine ⟨fun τ hτ ↦ (hbranch τ hτ).2, fun _ ↦ ⟨fun τ hτ ↦ (hbranch τ hτ).1, ?_⟩,
      fun hnot ↦ absurd hp hnot⟩
    have hVderiv : ∀ s ∈ Set.Icc tₖ (tₖ + Γₖ),
        HasDerivWithinAt (fun τ ↦ V (x τ)) (-clfMargin f g V (uSeq k) (x s))
          (Set.Icc tₖ (tₖ + Γₖ)) s :=
      fun s hs ↦ hasDerivWithinAt_comp_clfMargin f g V (uSeq k) (hxOde s hs) (hVDiff s hs)
    have hVcont : ContinuousOn (fun τ ↦ V (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) := fun s hs ↦
      (hVderiv s hs).continuousWithinAt
    have hanti : AntitoneOn (fun τ ↦ V (x τ)) (Set.Icc tₖ (tₖ + Γₖ)) :=
      antitoneOn_of_deriv_nonpos (convex_Icc tₖ (tₖ + Γₖ)) hVcont
        (fun s hs ↦ (hVderiv s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
        fun s hs ↦ by
          have hsIoo : s ∈ Set.Ioo tₖ (tₖ + Γₖ) := by rwa [interior_Icc] at hs
          have hsIcc : s ∈ Set.Icc tₖ (tₖ + Γₖ) := ⟨hsIoo.1.le, hsIoo.2.le⟩
          have hp_nonneg : 0 ≤ clfMargin f g V (uSeq k) (x s) := (hbranch s hsIcc).1
          have hderiv_at : HasDerivAt (fun τ ↦ V (x τ))
              (-clfMargin f g V (uSeq k) (x s)) s :=
            (hVderiv s hsIcc).hasDerivAt (Icc_mem_nhds hsIoo.1 hsIoo.2)
          rw [hderiv_at.deriv]
          linarith
    exact fun τ hτ ↦ hanti ⟨le_rfl, htt.le⟩ hτ hτ.1
  · simp only [hp, ↓reduceIte] at hbranch
    exact ⟨hbranch.1, fun hle ↦ absurd hle hp, fun _ ↦ by linarith [hbranch.2]⟩

/-- Degenerate zero-velocity companion lemma to **Theorem 4.1** (`\label{thm:st_bound}`): when
`f(x(tₖ)) + g(x(tₖ)) uₖ = 0` and the state remains constant `x(τ) = x(tₖ)` on `[tₖ, tₖ + Γₖ]`,
the local velocity supremum vanishes (`M_k = 0`) and both margins remain constant
(`p_k(x(τ)) = p_k(x(tₖ))`, `q_k(x(τ)) = q_k(x(tₖ))`); moreover, if `x(τ) = x(tₖ)` holds on
`[tₖ, tₖ + τ_bd]` with `0 < τ_bd`, `0 ≤ q_k(x(tₖ))`, and either `0 ≤ p_k(x(tₖ))` or
`¬ (ε_clf ≤ p_k(x(tₖ)))`, then `tₖ +
  τ_bd ∈ Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet`. -/
theorem selfTriggered_zero_vel_margin_const {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {α : ℝ → ℝ} {εClf τBd : ℝ}
    (x : ℝ → E) (tₖ Γₖ : ℝ) (uₖ : Fin m → ℝ)
    (hvel0 : ODE.controlAffineField f g uₖ (x tₖ) = 0)
    (hx_const : ∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ), x τ = x tₖ) :
    localVelSup f g uₖ x tₖ Γₖ = 0 ∧
    (∀ τ ∈ Set.Icc tₖ (tₖ + Γₖ),
      clfMargin f g V uₖ (x τ) = clfMargin f g V uₖ (x tₖ) ∧
      cbfMargin f g h α uₖ (x τ) = cbfMargin f g h α uₖ (x tₖ)) ∧
    ((∀ τ ∈ Set.Icc tₖ (tₖ + τBd), x τ = x tₖ) → 0 < τBd →
      0 ≤ cbfMargin f g h α uₖ (x tₖ) →
      (0 ≤ clfMargin f g V uₖ (x tₖ) ∨ ¬ εClf ≤ clfMargin f g V uₖ (x tₖ)) →
      tₖ + τBd ∈ repairedAdmissibleHorizonSet f g V h α εClf τBd x tₖ uₖ) := by
  refine ⟨?_, fun τ hτ ↦ ?_, fun hx_bd hτBd hq₀ hp_or ↦ ?_⟩
  · rw [localVelSup_def]
    rcases (Set.Ico tₖ (tₖ + Γₖ)).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.image_empty, Real.sSup_empty]
    · have himg : (fun t ↦ ‖ODE.controlAffineField f g uₖ (x t)‖) '' Set.Ico tₖ (tₖ + Γₖ) =
          {0} := by
        ext r
        simp only [Set.mem_image, Set.mem_singleton_iff]
        constructor
        · rintro ⟨τ, hτ, rfl⟩
          rw [hx_const τ ⟨hτ.1, hτ.2.le⟩, hvel0, norm_zero]
        · rintro rfl
          obtain ⟨τ, hτ⟩ := hne
          exact ⟨τ, hτ, by rw [hx_const τ ⟨hτ.1, hτ.2.le⟩, hvel0, norm_zero]⟩
      rw [himg, csSup_singleton]
  · rw [hx_const τ hτ]
    exact ⟨rfl, rfl⟩
  · rw [repairedAdmissibleHorizonSet_def, Set.mem_ofPred_eq]
    refine ⟨by linarith, ?_⟩
    split_ifs with hp
    · have hp₀ : 0 ≤ clfMargin f g V uₖ (x tₖ) := by
        rcases hp_or with hnonneg | hnot
        · exact hnonneg
        · exact (hnot hp).elim
      intro τ hτ
      rw [hx_bd τ hτ]
      exact ⟨hp₀, hq₀⟩
    · refine ⟨fun τ hτ ↦ ?_, le_rfl⟩
      rw [hx_bd τ hτ]
      exact hq₀

end SelfTriggeredTheorem

/-! ## 3. Existence and Uniqueness of the Implicit Velocity-Horizon Fixed Point -/

section FixedPointSolvability

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma sSup_image_Ico_eq_Icc_of_continuousOn {φ : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn φ (Set.Icc a b)) :
    sSup (φ '' Set.Ico a b) = sSup (φ '' Set.Icc a b) := by
  have hbdd : BddAbove (φ '' Set.Icc a b) :=
    (isCompact_Icc.image_of_continuousOn hcont).bddAbove
  refine le_antisymm (csSup_le_csSup hbdd ⟨φ a, ⟨a, ⟨le_rfl, hab⟩, rfl⟩⟩
    (Set.image_mono Set.Ico_subset_Icc_self)) ?_
  have hbddIco : BddAbove (φ '' Set.Ico a b) :=
    hbdd.mono (Set.image_mono Set.Ico_subset_Icc_self)
  refine csSup_le (s := φ '' Set.Icc a b) ⟨φ a, ⟨a, ⟨le_rfl, hab.le⟩, rfl⟩⟩ ?_
  rintro _ ⟨τ, hτ, rfl⟩
  rcases eq_or_lt_of_le hτ.2 with rfl | hlt
  · have hne : (𝓝[Set.Ico a τ] τ).NeBot := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hab.ne]
      exact ⟨hab.le, le_rfl⟩
    exact le_of_tendsto ((hcont τ ⟨hab.le, le_rfl⟩).mono Set.Ico_subset_Icc_self)
      (eventually_nhdsWithin_of_forall fun s hs ↦ le_csSup hbddIco ⟨s, hs, rfl⟩)
  · exact le_csSup hbddIco ⟨τ, ⟨hτ.1, hlt⟩, rfl⟩

private lemma continuousOn_runningSup {φ : ℝ → ℝ} {tₖ Tmax : ℝ}
    (hcont : ContinuousOn φ (Set.Icc tₖ (tₖ + Tmax))) :
    ContinuousOn (fun γ : ℝ ↦ sSup (φ '' Set.Icc tₖ (tₖ + γ))) (Set.Icc 0 Tmax) := by
  let M : ℝ → ℝ := fun γ ↦ sSup (φ '' Set.Icc tₖ (tₖ + γ))
  have hmono : MonotoneOn M (Set.Icc 0 Tmax) := fun γ₁ hγ₁ γ₂ hγ₂ hle ↦ by
    have hbdd₂ : BddAbove (φ '' Set.Icc tₖ (tₖ + γ₂)) :=
      (isCompact_Icc.image_of_continuousOn (hcont.mono (Set.Icc_subset_Icc_right
        (by linarith [hγ₂.2])))).bddAbove
    exact csSup_le_csSup hbdd₂ ⟨φ tₖ, ⟨tₖ, ⟨le_rfl, by linarith [hγ₁.1]⟩, rfl⟩⟩
      (Set.image_mono (Set.Icc_subset_Icc_right (by linarith)))
  have huc : UniformContinuousOn φ (Set.Icc tₖ (tₖ + Tmax)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hcont
  rw [Metric.continuousOn_iff]
  intro γ₀ hγ₀ ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, fun γ hγ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hdiff_le : ∀ a b : ℝ, a ∈ Set.Icc 0 Tmax → b ∈ Set.Icc 0 Tmax →
      a ≤ b → |b - a| < δ → M b - M a ≤ ε / 2 := by
    intro a b ha hb hab hba
    have hbdd_a : BddAbove (φ '' Set.Icc tₖ (tₖ + a)) :=
      (isCompact_Icc.image_of_continuousOn (hcont.mono (Set.Icc_subset_Icc_right
        (by linarith [ha.2])))).bddAbove
    rw [sub_le_iff_le_add]
    refine csSup_le (s := φ '' Set.Icc tₖ (tₖ + b))
      ⟨φ tₖ, ⟨tₖ, ⟨le_rfl, by linarith [hb.1]⟩, rfl⟩⟩ ?_
    rintro _ ⟨τ, hτ, rfl⟩
    let τ' : ℝ := min τ (tₖ + a)
    have hτ'_mem_a : τ' ∈ Set.Icc tₖ (tₖ + a) :=
      ⟨le_min hτ.1 (by linarith [ha.1]), min_le_right _ _⟩
    have hτ_mem_T : τ ∈ Set.Icc tₖ (tₖ + Tmax) := ⟨hτ.1, hτ.2.trans (by linarith [hb.2])⟩
    have hτ'_mem_T : τ' ∈ Set.Icc tₖ (tₖ + Tmax) :=
      ⟨hτ'_mem_a.1, hτ'_mem_a.2.trans (by linarith [ha.2])⟩
    have hτ_dist : dist τ τ' < δ := by
      rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr (min_le_left τ (tₖ + a)))]
      rcases le_total τ (tₖ + a) with hle | hle
      · simp [hle, hδ_pos]
      · simp only [min_eq_right hle]
        have h1 : τ - (tₖ + a) ≤ b - a := by linarith [hτ.2]
        have h2 : b - a ≤ |b - a| := le_abs_self _
        linarith
    have hφ_dist : |φ τ - φ τ'| < ε / 2 := by
      simpa only [Real.dist_eq] using hδ τ hτ_mem_T τ' hτ'_mem_T hτ_dist
    have hφ_le_Ma : φ τ' ≤ M a := le_csSup hbdd_a ⟨τ', hτ'_mem_a, rfl⟩
    linarith [(abs_lt.mp hφ_dist).2]
  rcases le_total γ γ₀ with hle | hle
  · have h1 : M γ ≤ M γ₀ := hmono hγ hγ₀ hle
    have h2 : M γ₀ - M γ ≤ ε / 2 := hdiff_le γ γ₀ hγ hγ₀ hle (by rwa [abs_sub_comm])
    rw [abs_of_nonpos (sub_nonpos.mpr h1), neg_sub]
    linarith
  · have h1 : M γ₀ ≤ M γ := hmono hγ₀ hγ hle
    have h2 : M γ - M γ₀ ≤ ε / 2 := hdiff_le γ₀ γ hγ₀ hγ hle hdist
    rw [abs_of_nonneg (sub_nonneg.mpr h1)]
    linarith

/-- **Implicit fixed-point existence and uniqueness**: whenever `0 < ‖f(x(tₖ)) + g(x(tₖ)) uₖ‖` and
the closed-loop ODE trajectory is continuous on `[tₖ, tₖ + Γ₀]` (where `Γ₀` is the step evaluated at
the initial speed `‖f(x(tₖ)) + g(x(tₖ)) uₖ‖`), there exists a unique pair `(Γₖ, Mₖ)` with
`0 < Γₖ` and `0 < Mₖ` satisfying simultaneously
`Mₖ = localVelSup f g uₖ x tₖ Γₖ` and
`Γₖ = selfTriggeredStep ε_clf ε_cbf τ_bd L_clf L_cbf Mₖ (p_k(x(tₖ)))`. -/
theorem existsUnique_selfTriggered_fixedPoint {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (uₖ : Fin m → ℝ) (x : ℝ → E) (tₖ : ℝ)
    {εClf εCbf τBd LClf LCbf : ℝ}
    (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (hLClf : 0 < LClf) (hLCbf : 0 < LCbf)
    (pAtXk : ℝ)
    (hv₀ : 0 < ‖ODE.controlAffineField f g uₖ (x tₖ)‖)
    (hcont : ContinuousOn (fun τ ↦ ‖ODE.controlAffineField f g uₖ (x τ)‖)
      (Set.Icc tₖ (tₖ + selfTriggeredStep εClf εCbf τBd LClf LCbf
        ‖ODE.controlAffineField f g uₖ (x tₖ)‖ pAtXk))) :
    ∃! pair : ℝ × ℝ, 0 < pair.1 ∧ 0 < pair.2 ∧
      pair.2 = localVelSup f g uₖ x tₖ pair.1 ∧
      pair.1 = selfTriggeredStep εClf εCbf τBd LClf LCbf pair.2 pAtXk := by
  let vNorm : ℝ → ℝ := fun τ ↦ ‖ODE.controlAffineField f g uₖ (x τ)‖
  let Tmax : ℝ := selfTriggeredStep εClf εCbf τBd LClf LCbf (vNorm tₖ) pAtXk
  have hTmax_pos : 0 < Tmax := selfTriggeredStep_pos pAtXk hεClf hεCbf hτBd hLClf hLCbf hv₀
  let Mfn : ℝ → ℝ := fun γ ↦ sSup (vNorm '' Set.Icc tₖ (tₖ + γ))
  have hMfn_ge : ∀ γ ∈ Set.Icc 0 Tmax, vNorm tₖ ≤ Mfn γ := by
    intro γ hγ
    have hbdd : BddAbove (vNorm '' Set.Icc tₖ (tₖ + γ)) :=
      (isCompact_Icc.image_of_continuousOn
        (hcont.mono (Set.Icc_subset_Icc_right (by linarith [hγ.2])))).bddAbove
    exact le_csSup hbdd ⟨tₖ, ⟨le_rfl, by linarith [hγ.1]⟩, rfl⟩
  have hMfn_pos : ∀ γ ∈ Set.Icc 0 Tmax, 0 < Mfn γ := fun γ hγ ↦ hv₀.trans_le (hMfn_ge γ hγ)
  have hMfn_zero : Mfn 0 = vNorm tₖ := by
    simp [Mfn]
  have hMfn_mono : MonotoneOn Mfn (Set.Icc 0 Tmax) := fun γ₁ hγ₁ γ₂ hγ₂ hle ↦ by
    have hbdd₂ : BddAbove (vNorm '' Set.Icc tₖ (tₖ + γ₂)) :=
      (isCompact_Icc.image_of_continuousOn
        (hcont.mono (Set.Icc_subset_Icc_right (by linarith [hγ₂.2])))).bddAbove
    exact csSup_le_csSup hbdd₂ ⟨vNorm tₖ, ⟨tₖ, ⟨le_rfl, by linarith [hγ₁.1]⟩, rfl⟩⟩
      (Set.image_mono (Set.Icc_subset_Icc_right (by linarith)))
  have hstep_anti : ∀ m₁ m₂ : ℝ, 0 < m₁ → m₁ ≤ m₂ →
      selfTriggeredStep εClf εCbf τBd LClf LCbf m₂ pAtXk ≤
        selfTriggeredStep εClf εCbf τBd LClf LCbf m₁ pAtXk := by
    intro m₁ m₂ hm₁ hm₁₂
    have hm₂ : 0 < m₂ := hm₁.trans_le hm₁₂
    rw [selfTriggeredStep_def, selfTriggeredStep_def]
    split_ifs
    · exact min_le_min
        (div_le_div_of_nonneg_left hεClf.le (mul_pos hLClf hm₁)
          (mul_le_mul_of_nonneg_left hm₁₂ hLClf.le))
        (div_le_div_of_nonneg_left hεCbf.le (mul_pos hLCbf hm₁)
          (mul_le_mul_of_nonneg_left hm₁₂ hLCbf.le))
    · exact min_le_min
        (div_le_div_of_nonneg_left hεCbf.le (mul_pos hLCbf hm₁)
          (mul_le_mul_of_nonneg_left hm₁₂ hLCbf.le))
        le_rfl
  let F : ℝ → ℝ := fun γ ↦ selfTriggeredStep εClf εCbf τBd LClf LCbf (Mfn γ) pAtXk
  have hF_anti : AntitoneOn F (Set.Icc 0 Tmax) := fun γ₁ hγ₁ γ₂ hγ₂ hle ↦
    hstep_anti (Mfn γ₁) (Mfn γ₂) (hMfn_pos γ₁ hγ₁) (hMfn_mono hγ₁ hγ₂ hle)
  have hF_cont : ContinuousOn F (Set.Icc 0 Tmax) := by
    have hM_cont := continuousOn_runningSup hcont
    have hDiv₂ : ContinuousOn (fun γ ↦ εCbf / (LCbf * Mfn γ)) (Set.Icc 0 Tmax) :=
      continuousOn_const.div (continuousOn_const.mul hM_cont)
        (fun γ hγ ↦ (mul_pos hLCbf (hMfn_pos γ hγ)).ne')
    dsimp only [F]
    simp_rw [selfTriggeredStep_def]
    split_ifs
    · have hDiv₁ : ContinuousOn (fun γ ↦ εClf / (LClf * Mfn γ)) (Set.Icc 0 Tmax) :=
        continuousOn_const.div (continuousOn_const.mul hM_cont)
          (fun γ hγ ↦ (mul_pos hLClf (hMfn_pos γ hγ)).ne')
      exact fun γ hγ ↦ (hDiv₁ γ hγ).min (hDiv₂ γ hγ)
    · exact fun γ hγ ↦ (hDiv₂ γ hγ).min continuousWithinAt_const
  have hdiff_cont : ContinuousOn (fun γ ↦ F γ - γ) (Set.Icc 0 Tmax) :=
    hF_cont.sub continuousOn_id
  have hdiff_zero : 0 ≤ F 0 - 0 := by
    have hF0 : F 0 = Tmax := by simp [F, hMfn_zero, Tmax]
    linarith
  have hdiff_Tmax : F Tmax - Tmax ≤ 0 := by
    have hF_le : F Tmax ≤ F 0 := hF_anti ⟨le_rfl, hTmax_pos.le⟩ ⟨hTmax_pos.le, le_rfl⟩
      hTmax_pos.le
    have hF0 : F 0 = Tmax := by simp [F, hMfn_zero, Tmax]
    linarith
  obtain ⟨Γₖ, hΓₖ_mem, hΓₖ_root⟩ := intermediate_value_Icc' hTmax_pos.le hdiff_cont
    ⟨hdiff_Tmax, hdiff_zero⟩
  have hΓₖ_eq_F : Γₖ = F Γₖ := by linarith
  have hΓₖ_pos : 0 < Γₖ := by
    rw [hΓₖ_eq_F]
    exact selfTriggeredStep_pos pAtXk hεClf hεCbf hτBd hLClf hLCbf (hMfn_pos Γₖ hΓₖ_mem)
  have hMk_eq : localVelSup f g uₖ x tₖ Γₖ = Mfn Γₖ := by
    rw [localVelSup_def]
    exact sSup_image_Ico_eq_Icc_of_continuousOn (by linarith)
      (hcont.mono (Set.Icc_subset_Icc_right (by linarith [hΓₖ_mem.2])))
  refine ⟨(Γₖ, Mfn Γₖ), ⟨hΓₖ_pos, hMfn_pos Γₖ hΓₖ_mem, hMk_eq.symm, hΓₖ_eq_F⟩, ?_⟩
  rintro ⟨Γ', M'⟩ hpair
  dsimp only at hpair
  obtain ⟨hΓ'_pos, hM'_pos, hM'_eq, hΓ'_eq⟩ := hpair
  have hbdd' : BddAbove (vNorm '' Set.Ico tₖ (tₖ + Γ')) := by
    by_contra hnb
    rw [hM'_eq, localVelSup_def, Real.sSup_of_not_bddAbove hnb] at hM'_pos
    exact lt_irrefl 0 hM'_pos
  have hv₀_le_M' : vNorm tₖ ≤ M' := by
    rw [hM'_eq, localVelSup_def]
    exact le_csSup hbdd' ⟨tₖ, ⟨le_rfl, by linarith⟩, rfl⟩
  have hΓ'_mem : Γ' ∈ Set.Icc 0 Tmax :=
    ⟨hΓ'_pos.le, hΓ'_eq ▸ hstep_anti (vNorm tₖ) M' hv₀ hv₀_le_M'⟩
  have hM'_eq_Mfn : M' = Mfn Γ' := by
    rw [hM'_eq, localVelSup_def]
    exact sSup_image_Ico_eq_Icc_of_continuousOn (by linarith)
      (hcont.mono (Set.Icc_subset_Icc_right (by linarith [hΓ'_mem.2])))
  have hΓ'_eq_F : Γ' = F Γ' := by
    dsimp only [F]
    rw [← hM'_eq_Mfn]
    exact hΓ'_eq
  have hΓ_eq : Γ' = Γₖ := by
    rcases lt_trichotomy Γ' Γₖ with hlt | heq | hgt
    · have hle : F Γₖ ≤ F Γ' := hF_anti hΓ'_mem hΓₖ_mem hlt.le
      linarith
    · exact heq
    · have hle : F Γ' ≤ F Γₖ := hF_anti hΓₖ_mem hΓ'_mem hgt.le
      linarith
  subst hΓ_eq
  rw [hM'_eq_Mfn]

end FixedPointSolvability

/-! ## 4. Admissible Horizon Discrepancy Counterexample -/

section HorizonDiscrepancy

private lemma erratum_1d_witness :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (V h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (w₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1))
      (v₀ : Fin 1 ⊕ Fin 2 → ℝ),
      w₁.PosDef ∧
      (∃ Lf : ℝ≥0, LipschitzOnWith Lf f (Metric.closedBall 0 2)) ∧
      (∀ j : Fin 1, ∃ Lg : ℝ≥0, LipschitzOnWith Lg (g j) (Metric.closedBall 0 2)) ∧
      IsCLFOn f g (Metric.closedBall 0 2) Set.univ V id ∧
      IsCBFOn f g (Metric.closedBall 0 2) Set.univ h id ∧
      x 0 ∈ safeSet h (Metric.closedBall 0 2) ∧
      (∀ t : ℝ, 0 ≤ t → x t ∈ Metric.closedBall 0 2) ∧
      (∀ t : ℝ, HasDerivAt x (ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x t)) t) ∧
      Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC 1 0)
        (greedyQPMat g V h (x 0)) (greedyQPRhs f V h id id 1 (x 0)) v₀ ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), f z = (-2 : ℝ) • z) ∧
      (∀ (j : Fin 1) (z : EuclideanSpace ℝ (Fin 1)),
        g j z = (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), V z = (z 0) ^ 2) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), h z = z 0 - 1 / 2) ∧
      (∀ t : ℝ, x t 0 = 9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * t)) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), lieDeriv f V z = -4 * (z 0) ^ 2) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), lieDerivVec g V z = fun _ ↦ 2 * z 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), lieDeriv f h z = -2 * z 0) ∧
      (∀ z : EuclideanSpace ℝ (Fin 1), lieDerivVec g h z = fun _ ↦ 1) ∧
      v₀ ∘ Sum.inl = (fun _ ↦ (9 / 4 : ℝ)) := by
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun z ↦ (-2 : ℝ) • z
  let g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun _ _ ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 1
  let V : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ (z 0) ^ 2
  let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ z 0 - 1 / 2
  let w₁ : Matrix (Fin 1) (Fin 1) ℝ := 1
  let u₀ : Fin 1 → ℝ := fun _ ↦ (9 / 4 : ℝ)
  let v₀ : Fin 1 ⊕ Fin 2 → ℝ := Sum.elim u₀ ![-(27 / 16 : ℝ), 1]
  let x : ℝ → EuclideanSpace ℝ (Fin 1) :=
    fun t ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ 9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * t)
  have hx_coord : ∀ t : ℝ, x t 0 = 9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * t) := fun _ ↦ rfl
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ r
      map_add' := fun a b ↦ by ext i; fin_cases i; rfl
      map_smul' := fun c a ↦ by ext i; fin_cases i; rfl
      cont := by
        rw [Metric.continuous_iff]
        intro r ε hε
        refine ⟨ε, hε, fun r' hr' ↦ ?_⟩
        rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Real.dist_eq, Real.sqrt_sq_eq_abs]
        simpa [Real.dist_eq] using hr' }
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (ODE.controlAffineField f g u₀ (x t)) t := by
    intro t
    have hcoord : HasDerivAt (fun s : ℝ ↦ 9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * s))
        (-2 * (9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * t)) + 9 / 4) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2 * 1)) t :=
        ((hasDerivAt_id' t).const_mul (-2 : ℝ)).exp
      have hmul : HasDerivAt (fun s : ℝ ↦ 9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * s))
          (0 - (3 / 8 : ℝ) * (Real.exp (-2 * t) * (-2 * 1))) t :=
        (hasDerivAt_const t (9 / 8 : ℝ)).sub (hexp.const_mul (3 / 8 : ℝ))
      convert hmul using 1
      ring
    have hlin : HasDerivAt
        (fun s ↦ L (9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * s)))
        (L (-2 * (9 / 8 - (3 / 8 : ℝ) * Real.exp (-2 * t)) + 9 / 4)) t :=
      L.hasFDerivAt.comp_hasDerivAt t hcoord
    convert hlin using 1
    ext i
    fin_cases i
    simp [ODE.controlAffineField_apply, f, g, u₀, hx_coord, L]
  have hx_mem_ball : ∀ t : ℝ, 0 ≤ t → x t ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 1)) 2 := by
    intro t ht
    rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
    have hexp_pos : 0 < Real.exp (-2 * t) := Real.exp_pos _
    have hexp_le : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hlo : (3 / 4 : ℝ) ≤ x t 0 := by
      rw [hx_coord]
      linarith
    have hhi : x t 0 ≤ 2 := by
      rw [hx_coord]
      linarith
    have habs : |x t 0| ≤ 2 := abs_le.mpr ⟨by linarith, hhi⟩
    simpa [Real.sqrt_sq_eq_abs] using habs
  have hV_fderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt V ((2 * z 0) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z := by
    intro z
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0 * y 0)
        (z 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1) +
          z 0 • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z := hproj.mul hproj
    convert hmul using 1
    · ext y
      simp [V, sq]
    · rw [two_mul, add_smul]
  have hh_fderiv : ∀ z : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt h (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z := by
    intro z
    have hproj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ y 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) z :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    simpa only [h] using hproj.sub_const (1 / 2 : ℝ)
  have hLfV : ∀ z, lieDeriv f V z = -4 * (z 0) ^ 2 := fun z ↦ by
    rw [lieDeriv_apply, (hV_fderiv z).fderiv]
    simp [f]
    ring
  have hLgV : ∀ z, lieDerivVec g V z = fun _ ↦ 2 * z 0 := fun z ↦ by
    ext j
    rw [lieDerivVec_apply, (hV_fderiv z).fderiv]
    simp [g]
  have hLfh : ∀ z, lieDeriv f h z = -2 * z 0 := fun z ↦ by
    rw [lieDeriv_apply, (hh_fderiv z).fderiv]
    simp [f]
  have hLgh : ∀ z, lieDerivVec g h z = fun _ ↦ 1 := fun z ↦ by
    ext j
    rw [lieDerivVec_apply, (hh_fderiv z).fderiv]
    simp [g]
  have hV_clf : IsCLFOn f g (Metric.closedBall 0 2) Set.univ V id := by
    rw [isCLFOn_univ_iff]
    refine ⟨⟨Metric.mem_closedBall_self (by norm_num), by simp [V], fun z _ ↦
      ⟨sq_nonneg _, fun hz ↦ ?_⟩⟩, fun z _ ↦ (hV_fderiv z).differentiableAt, ODE.isClassK_id,
      fun z _ hg0 ↦ ?_⟩
    · ext i
      fin_cases i
      exact sq_eq_zero_iff.mp hz
    · rw [hLgV z] at hg0
      have h2z : 2 * z 0 = 0 := congr_fun hg0 0
      have hz0 : z 0 = 0 := by linarith
      rw [hLfV z]
      simp [V, hz0]
  have hh_cbf : IsCBFOn f g (Metric.closedBall 0 2) Set.univ h id := by
    rw [isCBFOn_univ_iff]
    refine ⟨fun z _ ↦ (hh_fderiv z).differentiableAt, ODE.isClassKInf_id, fun z _ hg0 ↦ ?_⟩
    rw [hLgh z] at hg0
    have h10 : (1 : ℝ) = 0 := congr_fun hg0 0
    exact absurd h10 one_ne_zero
  have hx0_val : x 0 0 = 3 / 4 := by
    rw [hx_coord]
    norm_num
  have hx0_safe : x 0 ∈ safeSet h (Metric.closedBall 0 2) := by
    refine ⟨hx_mem_ball 0 le_rfl, ?_⟩
    simp [h, hx0_val]
    norm_num
  have hw₁_posdef : w₁.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨Matrix.isHermitian_one, fun z hz ↦ ?_⟩
    have hz0 : z 0 ≠ 0 := fun h0 ↦ hz (by ext i; fin_cases i; exact h0)
    simp only [w₁, Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Fin.isValue, Finset.sum_singleton, star_trivial]
    exact mul_self_pos.mpr hz0
  have hv₀_opt : Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC 1 0)
      (greedyQPMat g V h (x 0)) (greedyQPRhs f V h id id 1 (x 0)) v₀ := by
    refine ⟨?_, fun v hv ↦ ?_⟩
    · rw [isQPFeasible_greedyQP_iff]
      simp only [v₀, Sum.elim_comp_inl, Sum.elim_inr, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, bClf_apply, bCbf_apply, hLfV, hLgV, hLfh, hLgh, dotProduct,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hx0_val, V, h, id_eq, u₀]
      norm_num
    · obtain ⟨h1, h2, h3⟩ := (isQPFeasible_greedyQP_iff f g V h id id 1 (x 0) v).mp hv
      rw [bClf_apply, hLfV (x 0), hLgV (x 0)] at h1
      rw [bCbf_apply, hLfh (x 0), hLgh (x 0)] at h2
      simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
        Finset.sum_singleton, hx0_val, V, h, id_eq] at h1 h2
      have hu_ge : (9 / 4 : ℝ) ≤ (v ∘ Sum.inl) 0 := by linarith
      have hρ₁_le : v (Sum.inr 0) ≤ 27 / 16 - 3 / 2 * (v ∘ Sum.inl) 0 := by linarith
      rw [qpObj_greedyBlock_eq, qpObj_greedyBlock_eq]
      simp only [w₁, Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
        Fin.isValue, Finset.sum_singleton, v₀, Sum.elim_comp_inl, Sum.elim_inr,
        Matrix.cons_val_zero, Matrix.cons_val_one, u₀, zero_mul, sub_zero]
      have hsq : 0 ≤ ((v ∘ Sum.inl) 0 - 9 / 4) ^ 2 := sq_nonneg _
      nlinarith
  have hf_lip : ∃ Lf : ℝ≥0, LipschitzOnWith Lf f (Metric.closedBall 0 2) :=
    ⟨2, LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ by
      dsimp only [f]
      rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul]
      norm_num⟩
  have hg_lip : ∀ j : Fin 1, ∃ Lg : ℝ≥0, LipschitzOnWith Lg (g j) (Metric.closedBall 0 2) :=
    fun _ ↦ ⟨0, LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp [g]⟩
  exact ⟨f, g, V, h, w₁, x, v₀, hw₁_posdef, hf_lip, hg_lip, hV_clf, hh_cbf, hx0_safe, hx_mem_ball,
    hx_deriv, hv₀_opt, fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, hx_coord,
    hLfV, hLgV, hLfh, hLgh, rfl⟩

/-- Concrete 1D CLF-CBF plant and closed-loop trajectory with `p₀(x₀) = -9/8 < 0 < ε_clf` where
the printed admissible horizon set (requiring `0 ≤ p_k(x(τ))` in the `else` branch) is empty,
whereas the implicit self-triggered fixed point `(Γ₀, M₀)` satisfies `0 < Γ₀` and lies in
`Papers.«arxiv-2302.12435».repairedAdmissibleHorizonSet`. -/
theorem erratum_gamma_bd_printed_empty :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (V h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (w₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (εClf εCbf τBd : ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1))
      (v₀ : Fin 1 ⊕ Fin 2 → ℝ)
      (B : EventTriggerLipschitzBounds f g V h id (Metric.closedBall 0 2)
        (fun _ ↦ v₀ ∘ Sum.inl))
      (Γ₀ M₀ : ℝ),
      0 < εClf ∧ 0 < εCbf ∧ 0 < τBd ∧ w₁.PosDef ∧
      (∃ Lf : ℝ≥0, LipschitzOnWith Lf f (Metric.closedBall 0 2)) ∧
      (∀ j : Fin 1, ∃ Lg : ℝ≥0, LipschitzOnWith Lg (g j) (Metric.closedBall 0 2)) ∧
      IsCLFOn f g (Metric.closedBall 0 2) Set.univ V id ∧
      IsCBFOn f g (Metric.closedBall 0 2) Set.univ h id ∧
      x 0 ∈ safeSet h (Metric.closedBall 0 2) ∧
      (∀ t : ℝ, 0 ≤ t → x t ∈ Metric.closedBall 0 2) ∧
      (∀ t : ℝ, HasDerivAt x (ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x t)) t) ∧
      Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC 1 0)
        (greedyQPMat g V h (x 0)) (greedyQPRhs f V h id id εCbf (x 0)) v₀ ∧
      clfMargin f g V (v₀ ∘ Sum.inl) (x 0) < 0 ∧
      ¬ εClf ≤ clfMargin f g V (v₀ ∘ Sum.inl) (x 0) ∧
      0 < Γ₀ ∧ 0 < M₀ ∧
      M₀ = localVelSup f g (v₀ ∘ Sum.inl) x 0 Γ₀ ∧
      Γ₀ = selfTriggeredStep εClf εCbf τBd B.lipClf B.lipCbf M₀
        (clfMargin f g V (v₀ ∘ Sum.inl) (x 0)) ∧
      printedAdmissibleHorizonSet f g V h id εClf τBd x 0 (v₀ ∘ Sum.inl) = ∅ ∧
      ¬ (Γ₀ ≤ sSup (printedAdmissibleHorizonSet f g V h id εClf τBd x 0 (v₀ ∘ Sum.inl)) - 0) ∧
      0 + Γ₀ ∈ repairedAdmissibleHorizonSet f g V h id εClf τBd x 0 (v₀ ∘ Sum.inl) := by
  obtain ⟨f, g, V, h, w₁, x, v₀, hw₁_posdef, hf_lip, hg_lip, hV_clf, hh_cbf, hx0_safe, hx_mem_ball,
      hx_deriv, hv₀_opt, hf, hg, _, hh, hx_coord, hLfV, hLgV, hLfh, hLgh, hu₀⟩ := erratum_1d_witness
  have hx0_val : x 0 0 = 3 / 4 := by
    rw [hx_coord]
    norm_num
  have hp₀_val : clfMargin f g V (v₀ ∘ Sum.inl) (x 0) = -(9 / 8 : ℝ) := by
    rw [clfMargin_apply, hLfV (x 0), hLgV (x 0), hu₀]
    simp [dotProduct, hx0_val]
    norm_num
  have hprinted_empty :
      printedAdmissibleHorizonSet f g V h id (1 / 2) 1 x 0 (v₀ ∘ Sum.inl) = ∅ := by
    ext t
    rw [printedAdmissibleHorizonSet_def, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨htt, hbranch⟩
    have hnot : ¬ (1 / 2 : ℝ) ≤ clfMargin f g V (v₀ ∘ Sum.inl) (x 0) := by linarith
    split_ifs at hbranch
    linarith [hbranch.1 0 ⟨le_rfl, htt.le⟩]
  let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ (WithLp.equiv 2 (Fin 1 → ℝ)).symm fun _ ↦ r
      map_add' := fun a b ↦ by ext i; fin_cases i; rfl
      map_smul' := fun c a ↦ by ext i; fin_cases i; rfl
      cont := by
        rw [Metric.continuous_iff]
        intro r ε hε
        refine ⟨ε, hε, fun r' hr' ↦ ?_⟩
        rw [EuclideanSpace.dist_eq, Finset.univ_unique, Fin.default_eq_zero,
          Finset.sum_singleton, Real.dist_eq, Real.sqrt_sq_eq_abs]
        simpa [Real.dist_eq] using hr' }
  have hv₀_cont : ContinuousOn (fun τ ↦ ‖ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x τ)‖)
      (Set.Icc 0 (0 + selfTriggeredStep (1 / 2) 1 1 (41 / 2) 1
        ‖ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x 0)‖
        (clfMargin f g V (v₀ ∘ Sum.inl) (x 0)))) := by
    have heq : (fun τ ↦ ‖ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x τ)‖) =
        fun τ ↦ ‖L (-2 * x τ 0 + 9 / 4)‖ := by
      ext τ
      congr 1
      ext i
      fin_cases i
      simp [ODE.controlAffineField_apply, hf, hg, hu₀, L]
    rw [heq]
    have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt
    have hx0_cont : Continuous (fun τ ↦ x τ 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.comp hx_cont
    exact (L.continuous.comp
      ((continuous_const.mul hx0_cont).add continuous_const)).norm.continuousOn
  have hv₀_pos : 0 < ‖ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x 0)‖ := by
    have hval : ‖ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x 0)‖ = 3 / 4 := by
      have hv0 : (v₀ ∘ Sum.inl) 0 = 9 / 4 := by rw [hu₀]
      have hg0 : g 0 (x 0) 0 = 1 := by rw [hg]; rfl
      rw [EuclideanSpace.norm_eq]
      simp only [ODE.controlAffineField_apply, hf, PiLp.add_apply, PiLp.smul_apply,
        smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
        Real.norm_eq_abs, sq_abs]
      rw [hv0, hg0, hx0_val]
      have hsq : (-2 * (3 / 4 : ℝ) + 9 / 4 * 1) ^ 2 = (3 / 4 : ℝ) ^ 2 := by norm_num
      rw [hsq, Real.sqrt_sq (by norm_num)]
    linarith
  obtain ⟨⟨Γ₀, M₀⟩, ⟨hΓ₀_pos, hM₀_pos, hM₀_eq, hΓ₀_eq⟩, _⟩ :=
    existsUnique_selfTriggered_fixedPoint f g (v₀ ∘ Sum.inl) x 0
      (by norm_num : (0 : ℝ) < 1 / 2) zero_lt_one zero_lt_one
      (by norm_num : (0 : ℝ) < 41 / 2) zero_lt_one
      (clfMargin f g V (v₀ ∘ Sum.inl) (x 0)) hv₀_pos hv₀_cont
  let B : EventTriggerLipschitzBounds f g V h id (Metric.closedBall 0 2) (fun _ ↦ v₀ ∘ Sum.inl) :=
    { velBound := 25 / 4
      velBound_pos := by norm_num
      vel_le := fun _ z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hz
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
          sq_abs, Finset.sum_singleton, Real.sqrt_sq_eq_abs] at hz
        have hv0 : (v₀ ∘ Sum.inl) 0 = 9 / 4 := by rw [hu₀]
        have hg0 : g 0 z 0 = 1 := by rw [hg]; rfl
        rw [EuclideanSpace.norm_eq]
        simp only [ODE.controlAffineField_apply, hf, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton,
          Real.norm_eq_abs, sq_abs, Real.sqrt_sq_eq_abs]
        rw [hv0, hg0]
        have habs : |-2 * z 0 + 9 / 4 * 1| ≤ 2 * |z 0| + 9 / 4 := by
          calc
            |-2 * z 0 + 9 / 4 * 1| = |-2 * z 0 + 9 / 4| := by ring_nf
            _ ≤ |-2 * z 0| + |(9 / 4 : ℝ)| := abs_add_le _ _
            _ = 2 * |z 0| + 9 / 4 := by
              rw [abs_mul]
              norm_num
        linarith
      lipClf := ⟨41 / 2, by norm_num⟩
      lipClf_pos := by
        change (0 : ℝ) < 41 / 2
        norm_num
      lipschitz_clfMargin := fun _ ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
        rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq] at hy hz
        simp only [Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Real.norm_eq_abs,
          sq_abs, Finset.sum_singleton, Real.sqrt_sq_eq_abs] at hy hz
        have hv0 : (v₀ ∘ Sum.inl) 0 = 9 / 4 := by rw [hu₀]
        rw [Real.dist_eq, EuclideanSpace.dist_eq]
        simp only [clfMargin_apply, hLfV, hLgV, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, Real.dist_eq, sq_abs,
          Real.sqrt_sq_eq_abs]
        rw [hv0]
        have hfac : -(-4 * (y 0) ^ 2) - 2 * y 0 * (9 / 4) -
            (-(-4 * (z 0) ^ 2) - 2 * z 0 * (9 / 4)) =
            (4 * (y 0 + z 0) - 9 / 2) * (y 0 - z 0) := by ring
        rw [hfac, abs_mul]
        have hbd : |4 * (y 0 + z 0) - 9 / 2| ≤ (41 / 2 : ℝ) := by
          have h1 : |y 0 + z 0| ≤ |y 0| + |z 0| := abs_add_le _ _
          have h2 : |4 * (y 0 + z 0) - 9 / 2| ≤ 4 * |y 0 + z 0| + 9 / 2 := by
            calc
              |4 * (y 0 + z 0) - 9 / 2| = |4 * (y 0 + z 0) + -(9 / 2)| := by ring_nf
              _ ≤ |4 * (y 0 + z 0)| + |-(9 / 2 : ℝ)| := abs_add_le _ _
              _ = 4 * |y 0 + z 0| + 9 / 2 := by
                rw [abs_mul]
                norm_num
          linarith
        exact mul_le_mul_of_nonneg_right hbd (abs_nonneg _)
      lipCbf := 1
      lipCbf_pos := zero_lt_one
      lipschitz_cbfMargin := fun _ ↦ LipschitzOnWith.of_dist_le_mul fun y _ z _ ↦ by
        have hv0 : (v₀ ∘ Sum.inl) 0 = 9 / 4 := by rw [hu₀]
        rw [Real.dist_eq, EuclideanSpace.dist_eq]
        simp only [cbfMargin_apply, bCbf_apply, hLfh, hLgh, dotProduct, Finset.univ_unique,
          Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, hh, id_eq, Real.dist_eq, sq_abs,
          Real.sqrt_sq_eq_abs, NNReal.coe_one, one_mul]
        rw [hv0]
        have hfac : (9 / 4 + (-2 * y 0 + (y 0 - 1 / 2))) -
            (9 / 4 + (-2 * z 0 + (z 0 - 1 / 2))) = -(y 0 - z 0) := by ring
        rw [hfac, abs_neg] }
  have hnot_le_printed :
      ¬ (Γ₀ ≤ sSup (printedAdmissibleHorizonSet f g V h id (1 / 2) 1 x 0 (v₀ ∘ Sum.inl)) - 0) := by
    rw [hprinted_empty, Real.sSup_empty]
    linarith
  have hmem_rep :
      0 + Γ₀ ∈ repairedAdmissibleHorizonSet f g V h id (1 / 2) 1 x 0 (v₀ ∘ Sum.inl) :=
    selfTriggeredStep_mem_repairedAdmissibleHorizonSet B (by norm_num) zero_lt_one zero_lt_one 0
      rfl hM₀_pos hΓ₀_eq hM₀_eq hv₀_opt.feasible (fun τ hτ ↦ hx_mem_ball τ hτ.1)
      (fun τ _ ↦ (hx_deriv τ).hasDerivWithinAt)
  exact ⟨f, g, V, h, w₁, 1 / 2, 1, 1, x, v₀, B, Γ₀, M₀,
    by norm_num, zero_lt_one, zero_lt_one, hw₁_posdef, hf_lip, hg_lip, hV_clf, hh_cbf, hx0_safe,
    hx_mem_ball, hx_deriv, hv₀_opt, by linarith, by linarith, hΓ₀_pos, hM₀_pos, hM₀_eq, hΓ₀_eq,
    hprinted_empty, hnot_le_printed, hmem_rep⟩

end HorizonDiscrepancy

/-! ## 5. Digital Implementation and Discrete-Sample Discrepancies -/

section DigitalImplementation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Discrete-time stability margin sample $\bar{p}_k(n) = p_k(x(t_k + n \Delta))$. -/
noncomputable def digitalSampleP {m : ℕ} (f : E → E) (g : Fin m → E → E) (V : E → ℝ)
    (uₖ : Fin m → ℝ) (x : ℝ → E) (tₖ Δ : ℝ) (n : ℕ) : ℝ :=
  clfMargin f g V uₖ (x (tₖ + (n : ℝ) * Δ))

theorem digitalSampleP_def {m : ℕ} (f : E → E) (g : Fin m → E → E) (V : E → ℝ)
    (uₖ : Fin m → ℝ) (x : ℝ → E) (tₖ Δ : ℝ) (n : ℕ) :
    digitalSampleP f g V uₖ x tₖ Δ n = clfMargin f g V uₖ (x (tₖ + (n : ℝ) * Δ)) := rfl

/-- Discrete-time safety margin sample $\bar{q}_k(n) = q_k(x(t_k + n \Delta))$. -/
noncomputable def digitalSampleQ {m : ℕ} (f : E → E) (g : Fin m → E → E) (h : E → ℝ)
    (α : ℝ → ℝ) (uₖ : Fin m → ℝ) (x : ℝ → E) (tₖ Δ : ℝ) (n : ℕ) : ℝ :=
  cbfMargin f g h α uₖ (x (tₖ + (n : ℝ) * Δ))

theorem digitalSampleQ_def {m : ℕ} (f : E → E) (g : Fin m → E → E) (h : E → ℝ)
    (α : ℝ → ℝ) (uₖ : Fin m → ℝ) (x : ℝ → E) (tₖ Δ : ℝ) (n : ℕ) :
    digitalSampleQ f g h α uₖ x tₖ Δ n =
      cbfMargin f g h α uₖ (x (tₖ + (n : ℝ) * Δ)) := rfl

/-- Maximum nonnegative integer step count
$n(x_k) = \max \{ n \le N_{\max} \mid \forall m \in \{1, \dots, n\},\,
\bar{p}_k(m) \ge 0 \land \bar{q}_k(m) \ge 0 \}$. -/
noncomputable def digitalStepCount (Nmax : ℕ) (pSample qSample : ℕ → ℝ) : ℕ := by
  classical
  exact (Finset.range (Nmax + 1)).sup fun n ↦
    if ∀ m ∈ Finset.Icc 1 n, 0 ≤ pSample m ∧ 0 ≤ qSample m then n else 0

/-- Upper bound `digitalStepCount Nmax pSample qSample ≤ Nmax`. -/
theorem digitalStepCount_le (Nmax : ℕ) (pSample qSample : ℕ → ℝ) :
    digitalStepCount Nmax pSample qSample ≤ Nmax := by
  classical
  rw [digitalStepCount, Finset.sup_le_iff]
  intro n hn
  rw [Finset.mem_range, Nat.lt_succ_iff] at hn
  split_ifs
  · exact hn
  · exact Nat.zero_le Nmax

/-- Maximality characterization: if `n ≤ Nmax` and `0 ≤ pSample m ∧ 0 ≤ qSample m` for all
`1 ≤ m ≤ n`, then `n ≤ digitalStepCount Nmax pSample qSample`. -/
theorem le_digitalStepCount_of_forall {Nmax : ℕ} {pSample qSample : ℕ → ℝ} {n : ℕ}
    (hn : n ≤ Nmax) (hall : ∀ m ∈ Finset.Icc 1 n, 0 ≤ pSample m ∧ 0 ≤ qSample m) :
    n ≤ digitalStepCount Nmax pSample qSample := by
  classical
  rw [digitalStepCount]
  have hmem : n ∈ Finset.range (Nmax + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hn)
  have hle := Finset.le_sup (f := fun k ↦
    if ∀ m ∈ Finset.Icc 1 k, 0 ≤ pSample m ∧ 0 ≤ qSample m then k else 0) hmem
  split_ifs at hle
  exact hle

/-- Every positive sample index `m ∈ {1, ..., digitalStepCount Nmax pSample qSample}` satisfies
`0 ≤ pSample m ∧ 0 ≤ qSample m`. -/
theorem mem_Icc_le_digitalStepCount {Nmax : ℕ} {pSample qSample : ℕ → ℝ} {m : ℕ}
    (hm : m ∈ Finset.Icc 1 (digitalStepCount Nmax pSample qSample)) :
    0 ≤ pSample m ∧ 0 ≤ qSample m := by
  classical
  have hpos : 0 < digitalStepCount Nmax pSample qSample :=
    lt_of_lt_of_le Nat.zero_lt_one ((Finset.mem_Icc.mp hm).1.trans (Finset.mem_Icc.mp hm).2)
  have hex : ∃ n ∈ Finset.range (Nmax + 1),
      (if ∀ j ∈ Finset.Icc 1 n, 0 ≤ pSample j ∧ 0 ≤ qSample j then n else 0) =
        digitalStepCount Nmax pSample qSample := by
    obtain ⟨n, hn, hsup⟩ := Finset.exists_mem_eq_sup (Finset.range (Nmax + 1))
      ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ Nmax)⟩
      (fun k ↦ if ∀ j ∈ Finset.Icc 1 k, 0 ≤ pSample j ∧ 0 ≤ qSample j then k else 0)
    exact ⟨n, hn, hsup.symm⟩
  obtain ⟨n, _, hn⟩ := hex
  split_ifs at hn with hall
  · rw [← hn] at hm
    exact hall m hm
  · omega

/-- Digital self-triggered inter-execution map (`\label{eq:st_app3}`)
$\Gamma_{\mathrm{dig}}(x_k) = \max\{\tau_{\min},\, n(x_k) \Delta\}$. -/
noncomputable def digitalSelfTriggeredMap (τMin Δ : ℝ) (Nmax : ℕ)
    (pSample qSample : ℕ → ℝ) : ℝ :=
  max τMin ((digitalStepCount Nmax pSample qSample : ℝ) * Δ)

theorem digitalSelfTriggeredMap_def (τMin Δ : ℝ) (Nmax : ℕ) (pSample qSample : ℕ → ℝ) :
    digitalSelfTriggeredMap τMin Δ Nmax pSample qSample =
      max τMin ((digitalStepCount Nmax pSample qSample : ℝ) * Δ) := rfl

/-- Repaired bounds on the digital self-triggered step (`\label{eq:st_app3}`): for
`0 ≤ τ_min ≤ τ_max` and `0 < Δ`, `τ_min ≤ Γ_dig(x_k) ≤ τ_max` and
`⌊τ_min / Δ⌋ ≤ ⌊Γ_dig(x_k) / Δ⌋ ≤ ⌊τ_max / Δ⌋`. -/
theorem digitalSelfTriggeredMap_bounds {τMin τMax Δ : ℝ} (hτMin : 0 ≤ τMin)
    (hτLe : τMin ≤ τMax) (hΔ : 0 < Δ) (pSample qSample : ℕ → ℝ) :
    let Nmin : ℕ := Nat.floor (τMin / Δ)
    let Nmax : ℕ := Nat.floor (τMax / Δ)
    let Γdig : ℝ := digitalSelfTriggeredMap τMin Δ Nmax pSample qSample
    τMin ≤ Γdig ∧ Γdig ≤ τMax ∧ Nmin ≤ Nat.floor (Γdig / Δ) ∧ Nat.floor (Γdig / Δ) ≤ Nmax := by
  intro Nmin Nmax Γdig
  have hn_le : (digitalStepCount Nmax pSample qSample : ℝ) ≤ (Nmax : ℝ) :=
    Nat.cast_le.mpr (digitalStepCount_le Nmax pSample qSample)
  have hNmax_mul : (Nmax : ℝ) * Δ ≤ τMax := by
    have hfl : (Nmax : ℝ) ≤ τMax / Δ := Nat.floor_le (div_nonneg (hτMin.trans hτLe) hΔ.le)
    exact (mul_le_mul_of_nonneg_right hfl hΔ.le).trans_eq (div_mul_cancel₀ _ hΔ.ne')
  have hn_mul_le : (digitalStepCount Nmax pSample qSample : ℝ) * Δ ≤ τMax :=
    (mul_le_mul_of_nonneg_right hn_le hΔ.le).trans hNmax_mul
  have hlo : τMin ≤ Γdig := le_max_left _ _
  have hhi : Γdig ≤ τMax := max_le hτLe hn_mul_le
  refine ⟨hlo, hhi, ?_, ?_⟩
  · exact Nat.floor_mono (div_le_div_of_nonneg_right hlo hΔ.le)
  · exact Nat.floor_mono (div_le_div_of_nonneg_right hhi hΔ.le)

/-- Repaired discrete-sample invariant: when `τ_min ≤ n(x_k) * Δ` and `0 < Δ`, every sample index
`m` with `1 ≤ m < ⌈Γ_dig(x_k) / Δ⌉` satisfies `0 ≤ p̄_k(m) ∧ 0 ≤ q̄_k(m)`. -/
theorem digitalSamples_nonneg_of_lt_ceil {τMin Δ : ℝ} (hΔ : 0 < Δ) (Nmax : ℕ)
    (pSample qSample : ℕ → ℝ)
    (hdom : τMin ≤ (digitalStepCount Nmax pSample qSample : ℝ) * Δ)
    {m : ℕ} (hm1 : 1 ≤ m)
    (hm2 : m < Nat.ceil (digitalSelfTriggeredMap τMin Δ Nmax pSample qSample / Δ)) :
    0 ≤ pSample m ∧ 0 ≤ qSample m := by
  have hΓ : digitalSelfTriggeredMap τMin Δ Nmax pSample qSample =
      (digitalStepCount Nmax pSample qSample : ℝ) * Δ := max_eq_right hdom
  rw [hΓ, mul_div_cancel_right₀ _ hΔ.ne', Nat.ceil_natCast] at hm2
  exact mem_Icc_le_digitalStepCount (Finset.mem_Icc.mpr ⟨hm1, hm2.le⟩)

/-- Concrete counterexamples on the genuine 1D CLF-CBF plant and closed-loop trajectory
disproving the printed digital-implementation sample nonnegativity and step-count bounds:
1. At `n = 0`: `0 < ⌈Γ_dig(x₀) / Δ⌉` yet `p̄₀(0) = -9/8 < 0`.
2. When `τ_min = 2 > n(x₀) * Δ`: `1 < ⌈Γ_dig(x₀) / Δ⌉` yet `p̄₀(1) < 0`.
3. When `τ_min = 1/5 = Δ` (`N_min = 1`): `n(x₀) = 0 < N_min`. -/
theorem erratum_digital_implementation_counterexamples :
    ∃ (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (g : Fin 1 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (V h : EuclideanSpace ℝ (Fin 1) → ℝ)
      (w₁ : Matrix (Fin 1) (Fin 1) ℝ)
      (εClf εCbf τBd : ℝ)
      (x : ℝ → EuclideanSpace ℝ (Fin 1))
      (v₀ : Fin 1 ⊕ Fin 2 → ℝ),
      0 < εClf ∧ 0 < εCbf ∧ 0 < τBd ∧ w₁.PosDef ∧
      (∃ Lf : ℝ≥0, LipschitzOnWith Lf f (Metric.closedBall 0 2)) ∧
      (∀ j : Fin 1, ∃ Lg : ℝ≥0, LipschitzOnWith Lg (g j) (Metric.closedBall 0 2)) ∧
      IsCLFOn f g (Metric.closedBall 0 2) Set.univ V id ∧
      IsCBFOn f g (Metric.closedBall 0 2) Set.univ h id ∧
      x 0 ∈ safeSet h (Metric.closedBall 0 2) ∧
      (∀ t : ℝ, 0 ≤ t → x t ∈ Metric.closedBall 0 2) ∧
      (∀ t : ℝ, HasDerivAt x (ODE.controlAffineField f g (v₀ ∘ Sum.inl) (x t)) t) ∧
      Optimization.IsQPPrimalOpt (greedyBlockQ w₁) (greedyBlockC 1 0)
        (greedyQPMat g V h (x 0)) (greedyQPRhs f V h id id εCbf (x 0)) v₀ ∧
      let u₀ : Fin 1 → ℝ := v₀ ∘ Sum.inl
      let Δ : ℝ := 1 / 5
      let τMax : ℝ := 4
      let Nmax : ℕ := Nat.floor (τMax / Δ)
      let pS : ℕ → ℝ := digitalSampleP f g V u₀ x 0 Δ
      let qS : ℕ → ℝ := digitalSampleQ f g h id u₀ x 0 Δ
      0 < Nat.ceil (digitalSelfTriggeredMap (1 / 5) Δ Nmax pS qS / Δ) ∧
      pS 0 < 0 ∧
      1 < Nat.ceil (digitalSelfTriggeredMap 2 Δ Nmax pS qS / Δ) ∧
      pS 1 < 0 ∧
      digitalStepCount Nmax pS qS < Nat.floor ((1 / 5 : ℝ) / Δ) := by
  obtain ⟨f, g, V, h, w₁, x, v₀, hw₁_posdef, hf_lip, hg_lip, hV_clf, hh_cbf, hx0_safe, hx_mem_ball,
      hx_deriv, hv₀_opt, _, _, _, _, hx_coord, hLfV, hLgV, _, _, hu₀⟩ := erratum_1d_witness
  let u₀ : Fin 1 → ℝ := v₀ ∘ Sum.inl
  have hp_eval : ∀ t : ℝ, clfMargin f g V u₀ (x t) =
      4 * (x t 0) ^ 2 - (9 / 2 : ℝ) * x t 0 := fun t ↦ by
    rw [clfMargin_apply, hLfV (x t), hLgV (x t)]
    simp only [dotProduct, Finset.univ_unique, Fin.default_eq_zero, Fin.isValue,
      Finset.sum_singleton, u₀, hu₀]
    ring
  have hp0_neg : digitalSampleP f g V u₀ x 0 (1 / 5) 0 < 0 := by
    rw [digitalSampleP_def, hp_eval, hx_coord]
    norm_num
  have hp1_neg : digitalSampleP f g V u₀ x 0 (1 / 5) 1 < 0 := by
    rw [digitalSampleP_def, hp_eval, hx_coord]
    have hexp_lt : Real.exp (-(2 / 5 : ℝ)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    have hexp_gt : (1 / 2 : ℝ) < Real.exp (-(2 / 5 : ℝ)) := by
      have h1 := Real.add_one_le_exp (-(2 / 5 : ℝ))
      linarith
    have hx1_lo : (3 / 4 : ℝ) < 9 / 8 - (3 / 8 : ℝ) * Real.exp (-(2 / 5 : ℝ)) := by linarith
    have hx1_hi : 9 / 8 - (3 / 8 : ℝ) * Real.exp (-(2 / 5 : ℝ)) < 1 := by linarith
    nlinarith
  have hn_zero : ∀ Nmax : ℕ,
      digitalStepCount Nmax (digitalSampleP f g V u₀ x 0 (1 / 5))
        (digitalSampleQ f g h id u₀ x 0 (1 / 5)) = 0 := by
    intro Nmax
    by_contra hne
    have hpos : 0 < digitalStepCount Nmax (digitalSampleP f g V u₀ x 0 (1 / 5))
        (digitalSampleQ f g h id u₀ x 0 (1 / 5)) := Nat.pos_of_ne_zero hne
    have h1 := (mem_Icc_le_digitalStepCount (Finset.mem_Icc.mpr ⟨le_rfl, hpos⟩)).1
    linarith
  refine ⟨f, g, V, h, w₁, 1 / 2, 1, 1, x, v₀,
    by norm_num, zero_lt_one, zero_lt_one, hw₁_posdef, hf_lip, hg_lip, hV_clf, hh_cbf, hx0_safe,
    hx_mem_ball, hx_deriv, hv₀_opt, ?_, hp0_neg, ?_, hp1_neg, ?_⟩
  · have hpos : (0 : ℝ) < digitalSelfTriggeredMap (1 / 5) (1 / 5)
        (Nat.floor (4 / (1 / 5 : ℝ))) (digitalSampleP f g V u₀ x 0 (1 / 5))
        (digitalSampleQ f g h id u₀ x 0 (1 / 5)) / (1 / 5) := by
      rw [digitalSelfTriggeredMap_def]
      have h1 : (1 / 5 : ℝ) ≤ max (1 / 5 : ℝ)
          ((digitalStepCount (Nat.floor (4 / (1 / 5 : ℝ)))
            (digitalSampleP f g V u₀ x 0 (1 / 5))
            (digitalSampleQ f g h id u₀ x 0 (1 / 5)) : ℝ) * (1 / 5)) := le_max_left _ _
      linarith
    exact Nat.ceil_pos.mpr hpos
  · have hgt : (1 : ℝ) < digitalSelfTriggeredMap 2 (1 / 5)
        (Nat.floor (4 / (1 / 5 : ℝ))) (digitalSampleP f g V u₀ x 0 (1 / 5))
        (digitalSampleQ f g h id u₀ x 0 (1 / 5)) / (1 / 5) := by
      rw [digitalSelfTriggeredMap_def]
      have h1 : (2 : ℝ) ≤ max (2 : ℝ)
          ((digitalStepCount (Nat.floor (4 / (1 / 5 : ℝ)))
            (digitalSampleP f g V u₀ x 0 (1 / 5))
            (digitalSampleQ f g h id u₀ x 0 (1 / 5)) : ℝ) * (1 / 5)) := le_max_left _ _
      linarith
    exact Nat.lt_ceil.mpr (by simpa using hgt)
  · rw [hn_zero]
    have hfl : (1 / 5 : ℝ) / (1 / 5 : ℝ) = 1 := by norm_num
    rw [hfl]
    norm_num

end DigitalImplementation

end Papers.arxiv_2302_12435

