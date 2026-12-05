module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Masako Kishida, "Greedy Synthesis of Event- and Self-Triggered Controls with Control
Lyapunov-Barrier Function", arXiv:2302.12435 (v1), https://arxiv.org/abs/2302.12435. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2302.12435/README.md. -/

public import Papers.arxiv_2302_12435.GreedyQP

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Greedy Event-Triggered Control and Minimum Inter-Execution Time Lower Bound

Formalization of the greedy event-triggered control architecture, trigger conditions, interval
safety and stability invariants, and minimum inter-execution time (MIET) lower bound:

1. **Stability and safety margin functionals**: `Papers.«arxiv-2302.12435».clfMargin` ($p_k(x)$),
   `Papers.«arxiv-2302.12435».cbfMargin` ($q_k(x)$), Lyapunov time-derivative identity
   `Papers.«arxiv-2302.12435».hasDerivAt_comp_clfMargin` ($\dot{V}(x) = -p_k(x)$), and
   `CLF-CBF-R-QP` safety margin bound `Papers.«arxiv-2302.12435».εCbf_le_cbfMargin_of_greedyQP`.
2. **Event-triggered control law and trigger conditions**:
   `Papers.«arxiv-2302.12435».EventTriggerCondition`, guarded `WithTop ℝ` next-event operator
   `Papers.«arxiv-2302.12435».nextEventTime`, recursive event-time sequence
   `Papers.«arxiv-2302.12435».eventTimes`, and piecewise-constant control
   `Papers.«arxiv-2302.12435».piecewiseConstantControl`.
3. **Inter-execution safety and Lyapunov decay invariants**: positivity of `q_k(x(t))` on
   $[t_k, t_{k+1})$ (`Papers.«arxiv-2302.12435».cbfMargin_pos_on_Ico_of_eventTrigger`),
   positivity of `p_k(x(t))` when $p_k(x_k) \ge \varepsilon_{\mathrm{clf}}$
   (`Papers.«arxiv-2302.12435».clfMargin_pos_on_Ico_of_eventTrigger`), and finite dwell-time bound
   in the fallback branch (`Papers.«arxiv-2302.12435».nextEventTime_le_add_tauBd_of_else`).
4. **Uniform MIET lower bound and Zeno-freeness**:
      `Papers.«arxiv-2302.12435».EventTriggerLipschitzBounds` (Assumption 3.1),
      `Papers.«arxiv-2302.12435».exists_eventTriggerLipschitzBounds`,
      `Papers.«arxiv-2302.12435».mietLowerBound`, single-step and full-sequence MIET lower bounds
      `Papers.«arxiv-2302.12435».mietLowerBound_le_nextEventTime_sub`,
      `Papers.«arxiv-2302.12435».mietLowerBound_le_eventTime_succ_sub`,
      `Papers.«arxiv-2302.12435».mietLowerBound_le_eventTimes_succ_sub`, linear growth of event
      times `Papers.«arxiv-2302.12435».mul_mietLowerBound_le_eventTime` (excluding Zeno
      accumulation), closed-interval invariants
      `Papers.«arxiv-2302.12435».cbfMargin_nonneg_on_Icc_of_eventTrigger`, global closed-loop safety
      `Papers.«arxiv-2302.12435».eventTriggered_safeSet_invariant` and
      `Papers.«arxiv-2302.12435».eventTriggered_safeSet_invariant_of_eventTrigger`, and the
      guaranteed-feasibility combined-trigger MIET lower bound
      `Papers.«arxiv-2302.12435».combinedTrigger_mietLowerBound_le`.

## Main declarations

- `Papers.«arxiv-2302.12435».clfMargin`, `Papers.«arxiv-2302.12435».cbfMargin`,
  `Papers.«arxiv-2302.12435».hasDerivAt_comp_clfMargin`,
  `Papers.«arxiv-2302.12435».cbfMargin_nonneg_iff`,
  `Papers.«arxiv-2302.12435».εCbf_le_cbfMargin_of_greedyQP`.
- `Papers.«arxiv-2302.12435».EventTriggerCondition`, `Papers.«arxiv-2302.12435».nextEventTime`,
  `Papers.«arxiv-2302.12435».eventTimes`, `Papers.«arxiv-2302.12435».piecewiseConstantControl`,
  `Papers.«arxiv-2302.12435».piecewiseConstantControl_eq_of_mem_Ico`.
- `Papers.«arxiv-2302.12435».cbfMargin_pos_on_Ico_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».clfMargin_pos_on_Ico_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».cbfMargin_nonneg_on_Icc_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».eventTriggered_safeSet_invariant`,
  `Papers.«arxiv-2302.12435».eventTriggered_safeSet_invariant_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».nextEventTime_le_add_tauBd_of_else`.
- `Papers.«arxiv-2302.12435».EventTriggerLipschitzBounds`,
  `Papers.«arxiv-2302.12435».exists_eventTriggerLipschitzBounds`,
  `Papers.«arxiv-2302.12435».mietLowerBound`, `Papers.«arxiv-2302.12435».mietLowerBound_pos`,
  `Papers.«arxiv-2302.12435».add_mietLowerBound_le_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».mietLowerBound_le_nextEventTime_sub`,
  `Papers.«arxiv-2302.12435».mietLowerBound_le_eventTime_succ_sub`,
  `Papers.«arxiv-2302.12435».mietLowerBound_le_eventTimes_succ_sub`,
  `Papers.«arxiv-2302.12435».mul_mietLowerBound_le_eventTime`,
  `Papers.«arxiv-2302.12435».combinedTrigger_mietLowerBound_le`.

## Source correspondence

- Source preprint: `arXiv:2302.12435v1` (`arxiv.tex`,
  `\label{sec:et}`).
- `\label{eq:control_law}`, `\label{eq:update_time}`:
  `Papers.«arxiv-2302.12435».piecewiseConstantControl`,
  `Papers.«arxiv-2302.12435».nextEventTime`, `Papers.«arxiv-2302.12435».eventTimes`.
- `\label{eq:tc1}`, `\label{eq:tc2}`: `Papers.«arxiv-2302.12435».clfMargin`,
  `Papers.«arxiv-2302.12435».cbfMargin`, `Papers.«arxiv-2302.12435».EventTriggerCondition`,
  `Papers.«arxiv-2302.12435».cbfMargin_pos_on_Ico_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».clfMargin_pos_on_Ico_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».cbfMargin_nonneg_on_Icc_of_eventTrigger`,
  `Papers.«arxiv-2302.12435».eventTriggered_safeSet_invariant`,
  `Papers.«arxiv-2302.12435».eventTriggered_safeSet_invariant_of_eventTrigger`.
- `\label{ass}`, `\label{thm:lbound}`, `\label{eq:stab_cond}`, `\label{eq:safe_cond}`:
  `Papers.«arxiv-2302.12435».EventTriggerLipschitzBounds`,
  `Papers.«arxiv-2302.12435».exists_eventTriggerLipschitzBounds`,
  `Papers.«arxiv-2302.12435».mietLowerBound`,
  `Papers.«arxiv-2302.12435».mietLowerBound_le_nextEventTime_sub`,
  `Papers.«arxiv-2302.12435».mietLowerBound_le_eventTime_succ_sub`,
  `Papers.«arxiv-2302.12435».mietLowerBound_le_eventTimes_succ_sub`,
  `Papers.«arxiv-2302.12435».mul_mietLowerBound_le_eventTime`.
- `\label{eq:tc3}` (MIET bound): `Papers.«arxiv-2302.12435».combinedTrigger_mietLowerBound_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2302_12435

open Filter Metric Set
open scoped BigOperators Matrix NNReal Topology

/-! ## 1. Stability and Safety Margin Functionals -/

section MarginFunctionals

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Stability margin functional $p_k(x) = -L_f V(x) - L_g V(x) u$ along constant control `u`. -/
noncomputable def clfMargin {m : ℕ} (f : E → E) (g : Fin m → E → E) (V : E → ℝ)
    (u : Fin m → ℝ) (x : E) : ℝ :=
  -lieDeriv f V x - lieDerivVec g V x ⬝ᵥ u

theorem clfMargin_def {m : ℕ} (f : E → E) (g : Fin m → E → E) (V : E → ℝ)
    (u : Fin m → ℝ) (x : E) :
    clfMargin f g V u x = -lieDeriv f V x - lieDerivVec g V x ⬝ᵥ u := rfl

@[simp, grind =]
theorem clfMargin_apply {m : ℕ} (f : E → E) (g : Fin m → E → E) (V : E → ℝ)
    (u : Fin m → ℝ) (x : E) :
    clfMargin f g V u x = -lieDeriv f V x - lieDerivVec g V x ⬝ᵥ u := rfl

/-- Safety margin functional $q_k(x) = L_g h(x) u + b_{\mathrm{cbf}}(x)$ along constant control
`u`. -/
noncomputable def cbfMargin {m : ℕ} (f : E → E) (g : Fin m → E → E) (h : E → ℝ)
    (α : ℝ → ℝ) (u : Fin m → ℝ) (x : E) : ℝ :=
  lieDerivVec g h x ⬝ᵥ u + bCbf f h α x

theorem cbfMargin_def {m : ℕ} (f : E → E) (g : Fin m → E → E) (h : E → ℝ)
    (α : ℝ → ℝ) (u : Fin m → ℝ) (x : E) :
    cbfMargin f g h α u x = lieDerivVec g h x ⬝ᵥ u + bCbf f h α x := rfl

@[simp, grind =]
theorem cbfMargin_apply {m : ℕ} (f : E → E) (g : Fin m → E → E) (h : E → ℝ)
    (α : ℝ → ℝ) (u : Fin m → ℝ) (x : E) :
    cbfMargin f g h α u x = lieDerivVec g h x ⬝ᵥ u + bCbf f h α x := rfl

/-- Time-derivative identity $\frac{\mathrm{d}}{\mathrm{d}t} V(x(t)) = -p_k(x(t))$ along the
control-affine trajectory with constant input `u`. -/
theorem hasDerivAt_comp_clfMargin {m : ℕ} (f : E → E) (g : Fin m → E → E) (V : E → ℝ)
    (u : Fin m → ℝ) {x : ℝ → E} {t : ℝ}
    (hx : HasDerivAt x (ODE.controlAffineField f g u (x t)) t)
    (hV : DifferentiableAt ℝ V (x t)) :
    HasDerivAt (fun s ↦ V (x s)) (-clfMargin f g V u (x t)) t := by
  have hcomp : HasDerivAt (fun s ↦ V (x s))
      (fderiv ℝ V (x t) (ODE.controlAffineField f g u (x t))) t :=
    hV.hasFDerivAt.comp_hasDerivAt t hx
  refine hcomp.congr_deriv ?_
  rw [← lieDeriv_add_lieDerivVec_dotProduct, clfMargin_apply]
  ring

/-- Within-interval time-derivative identity for $V(x(t))$ along a switched trajectory with
constant input `u` on `S`. -/
theorem hasDerivWithinAt_comp_clfMargin {m : ℕ} (f : E → E) (g : Fin m → E → E) (V : E → ℝ)
    (u : Fin m → ℝ) {x : ℝ → E} {S : Set ℝ} {t : ℝ}
    (hx : HasDerivWithinAt x (ODE.controlAffineField f g u (x t)) S t)
    (hV : DifferentiableAt ℝ V (x t)) :
    HasDerivWithinAt (fun s ↦ V (x s)) (-clfMargin f g V u (x t)) S t := by
  have hcomp : HasDerivWithinAt (fun s ↦ V (x s))
      (fderiv ℝ V (x t) (ODE.controlAffineField f g u (x t))) S t :=
    hV.hasFDerivAt.comp_hasDerivWithinAt t hx
  refine hcomp.congr_deriv ?_
  rw [← lieDeriv_add_lieDerivVec_dotProduct, clfMargin_apply]
  ring

/-- Equivalence between `0 ≤ cbfMargin f g h α u x` and the CBF inequality
`-α(h(x)) ≤ L_f h(x) + L_g h(x) u`. -/
theorem cbfMargin_nonneg_iff {m : ℕ} (f : E → E) (g : Fin m → E → E) (h : E → ℝ)
    (α : ℝ → ℝ) (u : Fin m → ℝ) (x : E) :
    0 ≤ cbfMargin f g h α u x ↔
      -α (h x) ≤ lieDeriv f h x + lieDerivVec g h x ⬝ᵥ u := by
  rw [cbfMargin_apply, bCbf_apply]
  constructor <;> intro hle <;> linarith

/-- Any feasible (in particular primal optimal) vector `[u, ρ₁, ρ₂]` for `CLF-CBF-R-QP` at `x`
satisfies `ε_cbf ≤ cbfMargin f g h α u x`. -/
theorem εCbf_le_cbfMargin_of_greedyQP {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {εCbf : ℝ} {x : E} {v : Fin m ⊕ Fin 2 → ℝ}
    (hv : Optimization.IsQPFeasible (greedyQPMat g V h x) (greedyQPRhs f V h γ α εCbf x) v) :
    εCbf ≤ cbfMargin f g h α (v ∘ Sum.inl) x := by
  rw [cbfMargin_apply]
  exact εCbf_le_cbfMargin_of_isQPFeasible_greedyQP hv

end MarginFunctionals

/-! ## 2. Trigger Conditions and Event-Triggered Execution Times -/

section TriggerStructure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Two-branch event-triggered condition (`\label{eq:tc1}`–`\label{eq:tc2}`) at `(t, x(t))` relative
to the previous sample `(tₖ, xₖ)` and held control input `uₖ`: if `ε_clf ≤ p_k(xₖ)`, triggers
when `p_k(x(t)) = 0 ∨ q_k(x(t)) = 0` (`\label{eq:tc1}`); otherwise triggers when
`q_k(x(t)) = 0 ∨ t = tₖ + τ_bd` (`\label{eq:tc2}`). -/
noncomputable def EventTriggerCondition {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (xₖ : E) (uₖ : Fin m → ℝ)
    (tₖ t : ℝ) (xt : E) : Prop :=
  if εClf ≤ clfMargin f g V uₖ xₖ then
    clfMargin f g V uₖ xt = 0 ∨ cbfMargin f g h α uₖ xt = 0
  else
    cbfMargin f g h α uₖ xt = 0 ∨ t = tₖ + τBd

theorem eventTriggerCondition_def {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (xₖ : E) (uₖ : Fin m → ℝ)
    (tₖ t : ℝ) (xt : E) :
    EventTriggerCondition f g V h α εClf τBd xₖ uₖ tₖ t xt =
      (if εClf ≤ clfMargin f g V uₖ xₖ then
        clfMargin f g V uₖ xt = 0 ∨ cbfMargin f g h α uₖ xt = 0
      else
        cbfMargin f g h α uₖ xt = 0 ∨ t = tₖ + τBd) := rfl

/-- Trigger condition in the primary stability-and-safety branch `ε_clf ≤ p_k(xₖ)`
(`\label{eq:tc1}`). -/
theorem eventTriggerCondition_pos_branch {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (xₖ : E) (uₖ : Fin m → ℝ)
    (tₖ t : ℝ) (xt : E) (hp : εClf ≤ clfMargin f g V uₖ xₖ) :
    EventTriggerCondition f g V h α εClf τBd xₖ uₖ tₖ t xt ↔
      clfMargin f g V uₖ xt = 0 ∨ cbfMargin f g h α uₖ xt = 0 := by
  simp only [eventTriggerCondition_def, hp, ↓reduceIte]

/-- Trigger condition in the fallback safety-and-dwell branch `¬ (ε_clf ≤ p_k(xₖ))`
(`\label{eq:tc2}`). -/
theorem eventTriggerCondition_else_branch {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (εClf τBd : ℝ) (xₖ : E) (uₖ : Fin m → ℝ)
    (tₖ t : ℝ) (xt : E) (hp : ¬ εClf ≤ clfMargin f g V uₖ xₖ) :
    EventTriggerCondition f g V h α εClf τBd xₖ uₖ tₖ t xt ↔
      cbfMargin f g h α uₖ xt = 0 ∨ t = tₖ + τBd := by
  simp only [eventTriggerCondition_def, hp, ↓reduceIte]

end TriggerStructure

section EventTimeSequence

/-- Next event time operator (`\label{eq:update_time}`) guarded in `WithTop ℝ`: returns `⊤` if
`tₖ = ⊤` or no `s > tₖ` satisfies `P s`, and `((sInf {s : ℝ | tₖ < s ∧ P s} : ℝ) : WithTop ℝ)`
otherwise. -/
noncomputable def nextEventTime (P : ℝ → Prop) (tₖ : WithTop ℝ) : WithTop ℝ := by
  classical
  exact match tₖ with
    | ⊤ => ⊤
    | (t : ℝ) =>
      let S : Set ℝ := {s : ℝ | t < s ∧ P s}
      if S.Nonempty then ((sInf S : ℝ) : WithTop ℝ) else ⊤

theorem nextEventTime_top (P : ℝ → Prop) : nextEventTime P ⊤ = ⊤ := rfl

theorem nextEventTime_coe (P : ℝ → Prop) (t : ℝ) :
    nextEventTime P (t : WithTop ℝ) =
      let S : Set ℝ := {s : ℝ | t < s ∧ P s}
      @ite (WithTop ℝ) S.Nonempty (Classical.propDecidable S.Nonempty)
        ((sInf S : ℝ) : WithTop ℝ) ⊤ := rfl

/-- Monotonicity `tₖ ≤ nextEventTime P tₖ` in `WithTop ℝ`. -/
theorem le_nextEventTime (P : ℝ → Prop) (tₖ : WithTop ℝ) : tₖ ≤ nextEventTime P tₖ := by
  cases tₖ with
  | top => exact le_rfl
  | coe t =>
    rw [nextEventTime_coe]
    dsimp only
    split_ifs with hne
    · rw [WithTop.coe_le_coe]
      exact le_csInf hne fun _ hs ↦ hs.1.le
    · exact le_top

/-- Upper bound `nextEventTime P (t : WithTop ℝ) ≤ (s : WithTop ℝ)` whenever `t < s` and `P s`. -/
theorem nextEventTime_le_of_mem (P : ℝ → Prop) {t s : ℝ} (hts : t < s) (hs : P s) :
    nextEventTime P (t : WithTop ℝ) ≤ (s : WithTop ℝ) := by
  rw [nextEventTime_coe]
  dsimp only
  have hne : ({u : ℝ | t < u ∧ P u} : Set ℝ).Nonempty := ⟨s, hts, hs⟩
  split_ifs
  rw [WithTop.coe_le_coe]
  exact csInf_le ⟨t, fun _ hu ↦ hu.1.le⟩ ⟨hts, hs⟩

/-- Recursive event-time sequence (`\label{eq:update_time}`) in `WithTop ℝ` starting at
`t₀ = 0`. -/
noncomputable def eventTimes (P : ℕ → ℝ → Prop) : ℕ → WithTop ℝ
  | 0 => (0 : ℝ)
  | k + 1 => nextEventTime (P k) (eventTimes P k)

@[simp]
theorem eventTimes_zero (P : ℕ → ℝ → Prop) : eventTimes P 0 = (0 : ℝ) := rfl

theorem eventTimes_succ (P : ℕ → ℝ → Prop) (k : ℕ) :
    eventTimes P (k + 1) = nextEventTime (P k) (eventTimes P k) := rfl

/-- Monotonicity of the recursive event-time sequence `Papers.«arxiv-2302.12435».eventTimes`. -/
theorem monotone_eventTimes (P : ℕ → ℝ → Prop) : Monotone (eventTimes P) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  rw [eventTimes_succ]
  exact le_nextEventTime (P k) (eventTimes P k)

/-- Piecewise-constant zero-order-hold control input (`\label{eq:control_law}`) `u(t) = uₖ` on
`[tₖ, tₖ₊₁)`. -/
noncomputable def piecewiseConstantControl {m : ℕ} (tSeq : ℕ → WithTop ℝ)
    (uSeq : ℕ → Fin m → ℝ) (t : ℝ) : Fin m → ℝ := by
  classical
  exact if h : ∃ k : ℕ, tSeq k ≤ (t : WithTop ℝ) ∧ (t : WithTop ℝ) < tSeq (k + 1) then
    uSeq h.choose
  else
    uSeq 0

/-- Evaluation of `Papers.«arxiv-2302.12435».piecewiseConstantControl` on `[tₖ, tₖ₊₁)` for a
monotone sequence `tSeq`. -/
theorem piecewiseConstantControl_eq_of_mem_Ico {m : ℕ} {tSeq : ℕ → WithTop ℝ}
    (htMono : Monotone tSeq) (uSeq : ℕ → Fin m → ℝ) {k : ℕ} {t : ℝ}
    (htLo : tSeq k ≤ (t : WithTop ℝ)) (htHi : (t : WithTop ℝ) < tSeq (k + 1)) :
    piecewiseConstantControl tSeq uSeq t = uSeq k := by
  classical
  have hex : ∃ j : ℕ, tSeq j ≤ (t : WithTop ℝ) ∧ (t : WithTop ℝ) < tSeq (j + 1) :=
    ⟨k, htLo, htHi⟩
  rw [piecewiseConstantControl]
  split_ifs
  rcases lt_trichotomy hex.choose k with hlt | heq | hgt
  · have hle : tSeq (hex.choose + 1) ≤ tSeq k := htMono (Nat.succ_le_of_lt hlt)
    exact (not_lt_of_ge (hle.trans htLo) hex.choose_spec.2).elim
  · rw [heq]
  · have hle : tSeq (k + 1) ≤ tSeq hex.choose := htMono (Nat.succ_le_of_lt hgt)
    exact (not_lt_of_ge (hle.trans hex.choose_spec.1) htHi).elim

end EventTimeSequence

/-! ## 3. Inter-Execution Safety and Lyapunov Decay Invariants -/

section IntervalInvariants

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Positivity of the safety margin `q_k(x(t)) > 0` throughout `[tₖ, tₖ₊₁)` under the
event-triggered rule whenever `0 < ε_cbf` and `ε_cbf ≤ q_k(x(tₖ))`. -/
theorem cbfMargin_pos_on_Ico_of_eventTrigger {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {α : ℝ → ℝ} {εClf εCbf τBd : ℝ}
    (hεCbf : 0 < εCbf) (x : ℝ → E) (tₖ : ℝ) (uₖ : Fin m → ℝ)
    (hq₀ : εCbf ≤ cbfMargin f g h α uₖ (x tₖ))
    (hcont : ContinuousOn (fun s ↦ cbfMargin f g h α uₖ (x s)) (Set.Ici tₖ))
    {t : ℝ} (htLo : tₖ ≤ t)
    (htHi : (t : WithTop ℝ) < nextEventTime
      (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s))
      (tₖ : WithTop ℝ)) :
    0 < cbfMargin f g h α uₖ (x t) := by
  by_contra hle
  push Not at hle
  have h0_lt : 0 < cbfMargin f g h α uₖ (x tₖ) := hεCbf.trans_le hq₀
  have hmem : (0 : ℝ) ∈ Set.Icc (cbfMargin f g h α uₖ (x t)) (cbfMargin f g h α uₖ (x tₖ)) :=
    ⟨hle, h0_lt.le⟩
  obtain ⟨s, hsIcc, hs0⟩ := intermediate_value_Icc' htLo
    (hcont.mono fun z hz ↦ hz.1) hmem
  dsimp only at hs0
  have hts : tₖ < s := by
    refine lt_of_le_of_ne hsIcc.1 fun hEq ↦ ?_
    subst hEq
    rw [hs0] at h0_lt
    exact lt_irrefl 0 h0_lt
  have htrig : EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s) := by
    rw [eventTriggerCondition_def]
    split_ifs
    · exact Or.inr hs0
    · exact Or.inl hs0
  have hle_next := nextEventTime_le_of_mem
    (fun z ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ z (x z)) hts htrig
  have hs_le_t : (s : WithTop ℝ) ≤ (t : WithTop ℝ) := WithTop.coe_le_coe.mpr hsIcc.2
  exact not_lt_of_ge (hle_next.trans hs_le_t) htHi

/-- Positivity of the stability margin `p_k(x(t)) > 0` throughout `[tₖ, tₖ₊₁)` in the primary
branch `ε_clf ≤ p_k(x(tₖ))` when `0 < ε_clf`. -/
theorem clfMargin_pos_on_Ico_of_eventTrigger {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {α : ℝ → ℝ} {εClf τBd : ℝ}
    (hεClf : 0 < εClf) (x : ℝ → E) (tₖ : ℝ) (uₖ : Fin m → ℝ)
    (hp₀ : εClf ≤ clfMargin f g V uₖ (x tₖ))
    (hcont : ContinuousOn (fun s ↦ clfMargin f g V uₖ (x s)) (Set.Ici tₖ))
    {t : ℝ} (htLo : tₖ ≤ t)
    (htHi : (t : WithTop ℝ) < nextEventTime
      (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s))
      (tₖ : WithTop ℝ)) :
    0 < clfMargin f g V uₖ (x t) := by
  by_contra hle
  push Not at hle
  have h0_lt : 0 < clfMargin f g V uₖ (x tₖ) := hεClf.trans_le hp₀
  have hmem : (0 : ℝ) ∈ Set.Icc (clfMargin f g V uₖ (x t)) (clfMargin f g V uₖ (x tₖ)) :=
    ⟨hle, h0_lt.le⟩
  obtain ⟨s, hsIcc, hs0⟩ := intermediate_value_Icc' htLo
    (hcont.mono fun z hz ↦ hz.1) hmem
  dsimp only at hs0
  have hts : tₖ < s := by
    refine lt_of_le_of_ne hsIcc.1 fun hEq ↦ ?_
    subst hEq
    rw [hs0] at h0_lt
    exact lt_irrefl 0 h0_lt
  have htrig : EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s) := by
    rw [eventTriggerCondition_pos_branch (hp := hp₀)]
    exact Or.inl hs0
  have hle_next := nextEventTime_le_of_mem
    (fun z ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ z (x z)) hts htrig
  have hs_le_t : (s : WithTop ℝ) ≤ (t : WithTop ℝ) := WithTop.coe_le_coe.mpr hsIcc.2
  exact not_lt_of_ge (hle_next.trans hs_le_t) htHi

/-- In the fallback branch `¬ (ε_clf ≤ p_k(x(tₖ)))`, the next trigger time occurs at or before
`tₖ + τ_bd` whenever `0 < τ_bd`. -/
theorem nextEventTime_le_add_tauBd_of_else {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {α : ℝ → ℝ} {εClf τBd : ℝ} (hτBd : 0 < τBd)
    (x : ℝ → E) (tₖ : ℝ) (uₖ : Fin m → ℝ)
    (hp₀ : ¬ εClf ≤ clfMargin f g V uₖ (x tₖ)) :
    nextEventTime
        (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s))
        (tₖ : WithTop ℝ) ≤
      ((tₖ + τBd : ℝ) : WithTop ℝ) := by
  refine nextEventTime_le_of_mem
    (fun z ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ z (x z)) (by linarith) ?_
  rw [eventTriggerCondition_else_branch (hp := hp₀)]
  exact Or.inr rfl

/-- Closed-interval safety and stability invariants on `[tₖ, tNext]` with finite next event time
`tNext = nextEventTime ... tₖ` under `\label{eq:tc1}` and `\label{eq:tc2}`: `0 ≤ q_k(x(s))`
holds on `[tₖ, tNext]`, and if `ε_clf ≤ p_k(x(tₖ))` then `0 ≤ p_k(x(s))` on `[tₖ, tNext]` and
`V ∘ x` is antitone on `[tₖ, tNext]`. -/
theorem cbfMargin_nonneg_on_Icc_of_eventTrigger {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {α : ℝ → ℝ} {εClf εCbf τBd : ℝ}
    (hεClf : 0 < εClf) (hεCbf : 0 < εCbf)
    (x : ℝ → E) (tₖ tNext : ℝ) (uₖ : Fin m → ℝ)
    (hq₀ : εCbf ≤ cbfMargin f g h α uₖ (x tₖ))
    (hqCont : ContinuousOn (fun s ↦ cbfMargin f g h α uₖ (x s)) (Set.Icc tₖ tNext))
    (hnext : nextEventTime
      (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s))
      (tₖ : WithTop ℝ) = (tNext : WithTop ℝ)) :
    (∀ s ∈ Set.Icc tₖ tNext, 0 ≤ cbfMargin f g h α uₖ (x s)) ∧
    (εClf ≤ clfMargin f g V uₖ (x tₖ) →
      ContinuousOn (fun s ↦ clfMargin f g V uₖ (x s)) (Set.Icc tₖ tNext) →
      (∀ s ∈ Set.Icc tₖ tNext, DifferentiableAt ℝ V (x s)) →
      (∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField f g uₖ (x s)) (Set.Icc tₖ tNext) s) →
      (∀ s ∈ Set.Icc tₖ tNext, 0 ≤ clfMargin f g V uₖ (x s)) ∧
        AntitoneOn (fun s ↦ V (x s)) (Set.Icc tₖ tNext)) := by
  have htk_le : tₖ ≤ tNext := by
    have hle := le_nextEventTime
      (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s))
      (tₖ : WithTop ℝ)
    rwa [hnext, WithTop.coe_le_coe] at hle
  have hq_Ico : ∀ s ∈ Set.Ico tₖ tNext, 0 < cbfMargin f g h α uₖ (x s) := by
    intro s hs
    by_contra hle
    push Not at hle
    have h0_lt : 0 < cbfMargin f g h α uₖ (x tₖ) := hεCbf.trans_le hq₀
    have hmem : (0 : ℝ) ∈ Set.Icc (cbfMargin f g h α uₖ (x s))
        (cbfMargin f g h α uₖ (x tₖ)) := ⟨hle, h0_lt.le⟩
    obtain ⟨τ, hτIcc, hτ0⟩ := intermediate_value_Icc' hs.1
      (hqCont.mono (Set.Icc_subset_Icc_right hs.2.le)) hmem
    dsimp only at hτ0
    have htτ : tₖ < τ := lt_of_le_of_ne hτIcc.1 fun hEq ↦ by
      subst hEq
      rw [hτ0] at h0_lt
      exact lt_irrefl 0 h0_lt
    have htrig : EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ τ (x τ) := by
      rw [eventTriggerCondition_def]
      split_ifs
      · exact Or.inr hτ0
      · exact Or.inl hτ0
    have hle_next := nextEventTime_le_of_mem
      (fun z ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ z (x z)) htτ htrig
    rw [hnext, WithTop.coe_le_coe] at hle_next
    exact not_lt_of_ge (hle_next.trans hτIcc.2) hs.2
  have hq_Icc : ∀ s ∈ Set.Icc tₖ tNext, 0 ≤ cbfMargin f g h α uₖ (x s) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with hs_eq | hlt
    · rw [hs_eq]
      rcases eq_or_lt_of_le htk_le with rfl | hlt_int
      · exact (hεCbf.trans_le hq₀).le
      · have hne : (𝓝[Set.Ico tₖ tNext] tNext).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlt_int.ne]
          exact ⟨hlt_int.le, le_rfl⟩
        have htend : Tendsto (fun z ↦ cbfMargin f g h α uₖ (x z))
            (𝓝[Set.Ico tₖ tNext] tNext) (𝓝 (cbfMargin f g h α uₖ (x tNext))) :=
          (hqCont tNext ⟨hlt_int.le, le_rfl⟩).mono Set.Ico_subset_Icc_self
        exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun z hz ↦ (hq_Ico z hz).le)
    · exact (hq_Ico s ⟨hs.1, hlt⟩).le
  refine ⟨hq_Icc, fun hp₀ hpCont hVDiff hxOde ↦ ?_⟩
  have hp_Ico : ∀ s ∈ Set.Ico tₖ tNext, 0 < clfMargin f g V uₖ (x s) := by
    intro s hs
    by_contra hle
    push Not at hle
    have h0_lt : 0 < clfMargin f g V uₖ (x tₖ) := hεClf.trans_le hp₀
    have hmem : (0 : ℝ) ∈ Set.Icc (clfMargin f g V uₖ (x s))
        (clfMargin f g V uₖ (x tₖ)) := ⟨hle, h0_lt.le⟩
    obtain ⟨τ, hτIcc, hτ0⟩ := intermediate_value_Icc' hs.1
      (hpCont.mono (Set.Icc_subset_Icc_right hs.2.le)) hmem
    dsimp only at hτ0
    have htτ : tₖ < τ := lt_of_le_of_ne hτIcc.1 fun hEq ↦ by
      subst hEq
      rw [hτ0] at h0_lt
      exact lt_irrefl 0 h0_lt
    have htrig : EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ τ (x τ) := by
      rw [eventTriggerCondition_pos_branch (hp := hp₀)]
      exact Or.inl hτ0
    have hle_next := nextEventTime_le_of_mem
      (fun z ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ z (x z)) htτ htrig
    rw [hnext, WithTop.coe_le_coe] at hle_next
    exact not_lt_of_ge (hle_next.trans hτIcc.2) hs.2
  have hp_Icc : ∀ s ∈ Set.Icc tₖ tNext, 0 ≤ clfMargin f g V uₖ (x s) := by
    intro s hs
    rcases eq_or_lt_of_le hs.2 with hs_eq | hlt
    · rw [hs_eq]
      rcases eq_or_lt_of_le htk_le with rfl | hlt_int
      · exact (hεClf.trans_le hp₀).le
      · have hne : (𝓝[Set.Ico tₖ tNext] tNext).NeBot := by
          rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico hlt_int.ne]
          exact ⟨hlt_int.le, le_rfl⟩
        have htend : Tendsto (fun z ↦ clfMargin f g V uₖ (x z))
            (𝓝[Set.Ico tₖ tNext] tNext) (𝓝 (clfMargin f g V uₖ (x tNext))) :=
          (hpCont tNext ⟨hlt_int.le, le_rfl⟩).mono Set.Ico_subset_Icc_self
        exact ge_of_tendsto htend (eventually_nhdsWithin_of_forall fun z hz ↦ (hp_Ico z hz).le)
    · exact (hp_Ico s ⟨hs.1, hlt⟩).le
  have hVderiv : ∀ s ∈ Set.Icc tₖ tNext,
      HasDerivWithinAt (fun τ ↦ V (x τ)) (-clfMargin f g V uₖ (x s)) (Set.Icc tₖ tNext) s :=
    fun s hs ↦ hasDerivWithinAt_comp_clfMargin f g V uₖ (hxOde s hs) (hVDiff s hs)
  have hVcont : ContinuousOn (fun τ ↦ V (x τ)) (Set.Icc tₖ tNext) := fun s hs ↦
    (hVderiv s hs).continuousWithinAt
  have hanti : AntitoneOn (fun τ ↦ V (x τ)) (Set.Icc tₖ tNext) :=
    antitoneOn_of_deriv_nonpos (convex_Icc tₖ tNext) hVcont
      (fun s hs ↦ (hVderiv s (interior_subset hs)).differentiableWithinAt.mono interior_subset)
      fun s hs ↦ by
        have hsIoo : s ∈ Set.Ioo tₖ tNext := by rwa [interior_Icc] at hs
        have hsIcc : s ∈ Set.Icc tₖ tNext := ⟨hsIoo.1.le, hsIoo.2.le⟩
        have hp_nonneg : 0 ≤ clfMargin f g V uₖ (x s) := hp_Icc s hsIcc
        have hderiv_at : HasDerivAt (fun τ ↦ V (x τ)) (-clfMargin f g V uₖ (x s)) s :=
          (hVderiv s hsIcc).hasDerivAt (Icc_mem_nhds hsIoo.1 hsIoo.2)
        rw [hderiv_at.deriv]
        linarith
  exact ⟨hp_Icc, hanti⟩

private lemma nonneg_of_hasDerivWithinAt_ge_neg_Icc {φ α : ℝ → ℝ} {a b : ℝ}
    (hφ_cont : ContinuousOn φ (Set.Icc a b)) (hφa : 0 ≤ φ a)
    (hα_neg : ∀ r < 0, α r < 0)
    (hderiv : ∀ t ∈ Set.Ioc a b, φ t < 0 →
      ∃ d : ℝ, HasDerivWithinAt φ d (Set.Icc a b) t ∧ -α (φ t) ≤ d) :
    ∀ t ∈ Set.Icc a b, 0 ≤ φ t := by
  intro t₁ ht₁
  by_contra hnot
  obtain ⟨tmin, htmin_Icc, htmin_min⟩ := isCompact_Icc.exists_isMinOn ⟨a, le_rfl, ht₁.1⟩
    (hφ_cont.mono (Set.Icc_subset_Icc_right ht₁.2))
  have hφ_tmin_neg : φ tmin < 0 := (htmin_min ⟨ht₁.1, le_rfl⟩).trans_lt (not_le.mp hnot)
  have htmin_gt : a < tmin := lt_of_le_of_ne htmin_Icc.1 fun h0 ↦ by
    linarith [h0 ▸ hφa, hφ_tmin_neg]
  have htmin_le_b : tmin ≤ b := htmin_Icc.2.trans ht₁.2
  obtain ⟨d, hd, hd_ge⟩ := hderiv tmin ⟨htmin_gt, htmin_le_b⟩ hφ_tmin_neg
  have hd_pos : 0 < d := (neg_pos.mpr (hα_neg (φ tmin) hφ_tmin_neg)).trans_le hd_ge
  have hslope_lim : Tendsto (slope φ tmin) (𝓝[Set.Ico a tmin] tmin) (𝓝 d) := by
    have h1 := hasDerivWithinAt_iff_tendsto_slope.mp
      (hd.mono fun _ (hs : _ ∈ Set.Ico a tmin) ↦ ⟨hs.1, hs.2.le.trans htmin_le_b⟩)
    rwa [show Set.Ico a tmin \ {tmin} = Set.Ico a tmin by ext s; simp] at h1
  have hne : (𝓝[Set.Ico a tmin] tmin).NeBot := by
    rw [nhdsWithin_Ico_eq_nhdsLT htmin_gt]
    infer_instance
  have hd_nonpos : d ≤ 0 := le_of_tendsto hslope_lim <|
    eventually_nhdsWithin_of_forall fun s hs ↦ by
      rw [slope_def_field]
      exact div_nonpos_of_nonneg_of_nonpos
        (sub_nonneg.mpr (htmin_min ⟨hs.1, hs.2.le.trans htmin_Icc.2⟩)) (sub_nonpos.mpr hs.2.le)
  linarith

/-- Global closed-loop forward invariance of `Papers.«arxiv-2302.12435».safeSet h D` across all
event-triggered execution intervals covering `[0, ∞)` whenever `0 ≤ q_k(x(s))` holds on each
active interval `[tₖ, tₖ₊₁]` (or `[tₖ, ∞)` if `tₖ₊₁ = ⊤`). -/
theorem eventTriggered_safeSet_invariant {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {D : Set E} {h : E → ℝ} {α : ℝ → ℝ} (uSeq : ℕ → Fin m → ℝ)
    (tSeq : ℕ → WithTop ℝ) (x : ℝ → E)
    (hx0 : x 0 ∈ safeSet h D)
    (hxD : ∀ s : ℝ, 0 ≤ s → x s ∈ D)
    (hhDiff : ∀ z ∈ D, DifferentiableAt ℝ h z)
    (hα_neg : ∀ r < 0, α r < 0)
    (ht0 : tSeq 0 = (0 : ℝ))
    (htMono : Monotone tSeq)
    (htCover : ∀ t : ℝ, 0 ≤ t → ∃ k : ℕ, (t : WithTop ℝ) ≤ tSeq k)
    (hxOdeFin : ∀ k (tₖ tNext : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = (tNext : WithTop ℝ) →
      ∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ tNext) s)
    (hxOdeTop : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = ⊤ →
      ∀ s ∈ Set.Ici tₖ,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Ici tₖ) s)
    (hcbf : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      ∀ s : ℝ, tₖ ≤ s → (s : WithTop ℝ) ≤ tSeq (k + 1) →
        0 ≤ cbfMargin f g h α (uSeq k) (x s)) :
    ∀ t : ℝ, 0 ≤ t → x t ∈ safeSet h D := by
  have hstep : ∀ k (tₖ b : ℝ), tSeq k = (tₖ : WithTop ℝ) → 0 ≤ tₖ →
      tₖ ≤ b → (b : WithTop ℝ) ≤ tSeq (k + 1) → 0 ≤ h (x tₖ) →
      ∀ s ∈ Set.Icc tₖ b, 0 ≤ h (x s) := by
    intro k tₖ b htk hk0 hkb hb_le hfa
    have hxOde_b : ∀ s ∈ Set.Icc tₖ b,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ b) s := by
      cases hnext : tSeq (k + 1) with
      | top => exact fun s hs ↦ (hxOdeTop k tₖ htk hnext s hs.1).mono Set.Icc_subset_Ici_self
      | coe tNext =>
        have hbt : b ≤ tNext := by rwa [hnext, WithTop.coe_le_coe] at hb_le
        exact fun s hs ↦
          (hxOdeFin k tₖ tNext htk hnext s ⟨hs.1,
            hs.2.trans hbt⟩).mono (Set.Icc_subset_Icc_right hbt)
    have hh_deriv : ∀ s ∈ Set.Icc tₖ b,
        HasDerivWithinAt (fun τ ↦ h (x τ))
          (lieDeriv f h (x s) + lieDerivVec g h (x s) ⬝ᵥ uSeq k) (Set.Icc tₖ b) s := by
      intro s hs
      have hcomp := (hhDiff (x s) (hxD s (hk0.trans hs.1))).hasFDerivAt.comp_hasDerivWithinAt s
        (hxOde_b s hs)
      exact hcomp.congr_deriv (lieDeriv_add_lieDerivVec_dotProduct f g h (uSeq k) (x s)).symm
    have hh_cont : ContinuousOn (fun τ ↦ h (x τ)) (Set.Icc tₖ b) := fun s hs ↦
      (hh_deriv s hs).continuousWithinAt
    refine nonneg_of_hasDerivWithinAt_ge_neg_Icc hh_cont hfa hα_neg fun s hs _ ↦ ?_
    have hs_le_next : (s : WithTop ℝ) ≤ tSeq (k + 1) :=
      le_trans (WithTop.coe_le_coe.mpr hs.2) hb_le
    exact ⟨_, hh_deriv s ⟨hs.1.le, hs.2⟩,
      (cbfMargin_nonneg_iff f g h α (uSeq k) (x s)).mp (hcbf k tₖ htk s hs.1.le hs_le_next)⟩
  have hnode : ∀ k : ℕ, ∀ tₖ : ℝ, tSeq k = (tₖ : WithTop ℝ) → 0 ≤ tₖ ∧ 0 ≤ h (x tₖ) := by
    intro k
    induction k with
    | zero =>
      intro t₀ ht₀
      rw [ht0, WithTop.coe_eq_coe] at ht₀
      subst ht₀
      exact ⟨le_rfl, hx0.2⟩
    | succ k ih =>
      intro tNext htNext
      have hk_le : tSeq k ≤ (tNext : WithTop ℝ) := htNext ▸ htMono (Nat.le_succ k)
      cases hk : tSeq k with
      | top =>
        rw [hk, top_le_iff] at hk_le
        cases hk_le
      | coe tₖ =>
        obtain ⟨hk0, hhk⟩ := ih tₖ hk
        rw [hk, WithTop.coe_le_coe] at hk_le
        exact ⟨hk0.trans hk_le,
          hstep k tₖ tNext hk hk0 hk_le (htNext ▸ le_rfl) hhk tNext ⟨hk_le, le_rfl⟩⟩
  intro t ht
  refine ⟨hxD t ht, ?_⟩
  classical
  let k : ℕ := Nat.find (htCover t ht)
  have hk_spec : (t : WithTop ℝ) ≤ tSeq k := Nat.find_spec (htCover t ht)
  cases hk_eq : k with
  | zero =>
    rw [hk_eq, ht0, WithTop.coe_le_coe] at hk_spec
    have ht0_eq : t = 0 := le_antisymm hk_spec ht
    simpa only [ht0_eq] using hx0.2
  | succ j =>
    have hj_lt : tSeq j < (t : WithTop ℝ) :=
      lt_of_not_ge (Nat.find_min (htCover t ht)
        (show j < Nat.find (htCover t ht) by change j < k; rw [hk_eq]; exact Nat.lt_succ_self j))
    cases htj : tSeq j with
    | top =>
      rw [htj] at hj_lt
      exact (not_lt_of_ge le_top hj_lt).elim
    | coe tⱼ =>
      rw [htj, WithTop.coe_lt_coe] at hj_lt
      obtain ⟨hj0, hhj⟩ := hnode j tⱼ htj
      rw [hk_eq] at hk_spec
      exact hstep j tⱼ t htj hj0 hj_lt.le hk_spec hhj t ⟨hj_lt.le, le_rfl⟩

end IntervalInvariants

/-! ## 4. Uniform MIET Lower Bound and Zeno-Freeness -/

section MIETLowerBound

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Assumption 3.1** (`\label{ass}`): uniform velocity bound $M > 0$ and Lipschitz constants
$L_{\mathrm{clf}}, L_{\mathrm{cbf}} > 0$ on $\mathcal{D}$ for $p_k$ and $q_k$ along the control
sequence `uSeq`. -/
structure EventTriggerLipschitzBounds {m : ℕ} (f : E → E) (g : Fin m → E → E)
    (V h : E → ℝ) (α : ℝ → ℝ) (D : Set E) (uSeq : ℕ → Fin m → ℝ) where
  /-- Uniform upper bound $M > 0$ on $\|f(z) + g(z) u_k\|$ for $z \in \mathcal{D}$. -/
  velBound : ℝ
  /-- Strict positivity $M > 0$. -/
  velBound_pos : 0 < velBound
  /-- Velocity bound $\|f(z) + g(z) u_k\| \le M$ for all $k$ and $z \in \mathcal{D}$. -/
  vel_le : ∀ k : ℕ, ∀ z ∈ D, ‖ODE.controlAffineField f g (uSeq k) z‖ ≤ velBound
  /-- Lipschitz constant $L_{\mathrm{clf}} > 0$ for `clfMargin f g V (uSeq k)` on `D`. -/
  lipClf : ℝ≥0
  /-- Strict positivity $L_{\mathrm{clf}} > 0$. -/
  lipClf_pos : 0 < (lipClf : ℝ)
  /-- Lipschitz continuity of `clfMargin f g V (uSeq k)` on `D`. -/
  lipschitz_clfMargin : ∀ k : ℕ, LipschitzOnWith lipClf (clfMargin f g V (uSeq k)) D
  /-- Lipschitz constant $L_{\mathrm{cbf}} > 0$ for `cbfMargin f g h α (uSeq k)` on `D`. -/
  lipCbf : ℝ≥0
  /-- Strict positivity $L_{\mathrm{cbf}} > 0$. -/
  lipCbf_pos : 0 < (lipCbf : ℝ)
  /-- Lipschitz continuity of `cbfMargin f g h α (uSeq k)` on `D`. -/
  lipschitz_cbfMargin : ∀ k : ℕ, LipschitzOnWith lipCbf (cbfMargin f g h α (uSeq k)) D

/-- Minimum inter-execution time lower bound
$\tau^* = \min\!\left(\frac{\varepsilon_{\mathrm{clf}}}{M L_{\mathrm{clf}}},\,
\frac{\varepsilon_{\mathrm{cbf}}}{M L_{\mathrm{cbf}}},\, \tau_{bd}\right)$. -/
noncomputable def mietLowerBound (εClf εCbf τBd M LClf LCbf : ℝ) : ℝ :=
  min (εClf / (M * LClf)) (min (εCbf / (M * LCbf)) τBd)

theorem mietLowerBound_def (εClf εCbf τBd M LClf LCbf : ℝ) :
    mietLowerBound εClf εCbf τBd M LClf LCbf =
      min (εClf / (M * LClf)) (min (εCbf / (M * LCbf)) τBd) := rfl

/-- Strict positivity `0 < τ*` of the minimum inter-execution time lower bound when all parameters
are strictly positive. -/
theorem mietLowerBound_pos {εClf εCbf τBd M LClf LCbf : ℝ}
    (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (hM : 0 < M) (hLClf : 0 < LClf) (hLCbf : 0 < LCbf) :
    0 < mietLowerBound εClf εCbf τBd M LClf LCbf := by
  rw [mietLowerBound_def]
  exact lt_min (div_pos hεClf (mul_pos hM hLClf))
    (lt_min (div_pos hεCbf (mul_pos hM hLCbf)) hτBd)

private lemma sub_le_of_lipschitzOnWith_and_vel {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {D : Set E} {u : Fin m → ℝ} {φ : E → ℝ} {L : ℝ≥0} {M : ℝ}
    (hL : LipschitzOnWith L φ D)
    (hM : ∀ z ∈ D, ‖ODE.controlAffineField f g u z‖ ≤ M)
    {x : ℝ → E} {tₖ t : ℝ} (htt : tₖ ≤ t)
    (hxD : ∀ s ∈ Set.Icc tₖ t, x s ∈ D)
    (hxOde : ∀ s ∈ Set.Icc tₖ t,
      HasDerivWithinAt x (ODE.controlAffineField f g u (x s)) (Set.Icc tₖ t) s) :
    φ (x tₖ) - φ (x t) ≤ M * (L : ℝ) * (t - tₖ) := by
  have hdisp : ‖x t - x tₖ‖ ≤ M * (t - tₖ) := by
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := x) (f' := fun s ↦ ODE.controlAffineField f g u (x s))
      (s := Set.Icc tₖ t) (C := M)
      hxOde (fun s hs ↦ hM (x s) (hxD s hs))
      (convex_Icc tₖ t) ⟨le_rfl, htt⟩ ⟨htt, le_rfl⟩
    simpa only [Real.norm_of_nonneg (sub_nonneg.mpr htt)] using hmv
  have hlip : φ (x tₖ) - φ (x t) ≤ (L : ℝ) * ‖x t - x tₖ‖ := by
    have hdist : dist (φ (x tₖ)) (φ (x t)) ≤ (L : ℝ) * dist (x tₖ) (x t) :=
      hL.dist_le_mul (x tₖ) (hxD tₖ ⟨le_rfl, htt⟩) (x t) (hxD t ⟨htt, le_rfl⟩)
    rw [Real.dist_eq, dist_eq_norm, norm_sub_rev] at hdist
    exact (le_abs_self _).trans hdist
  calc
    φ (x tₖ) - φ (x t) ≤ (L : ℝ) * ‖x t - x tₖ‖ := hlip
    _ ≤ (L : ℝ) * (M * (t - tₖ)) := mul_le_mul_of_nonneg_left hdisp L.coe_nonneg
    _ = M * (L : ℝ) * (t - tₖ) := by ring

/-- Every trigger candidate time `t > tₖ` for the two-branch trigger rule satisfies
`tₖ + τ* ≤ t` under `Papers.«arxiv-2302.12435».EventTriggerLipschitzBounds` and `CLF-CBF-R-QP`
feasibility at `x(tₖ)`. -/
theorem add_mietLowerBound_le_of_eventTrigger {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    (εClf εCbf τBd : ℝ)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    {x : ℝ → E} {tₖ t : ℝ} (htt : tₖ < t)
    (hvFeas : Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
      (greedyQPRhs f V h γ α εCbf (x tₖ)) vₖ)
    (hxD : ∀ s ∈ Set.Icc tₖ t, x s ∈ D)
    (hxOde : ∀ s ∈ Set.Icc tₖ t,
      HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ t) s)
    (htrig : EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ t (x t)) :
    tₖ + mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ t := by
  have hcbf_step : cbfMargin f g h α (uSeq k) (x t) = 0 →
      tₖ + mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ t := by
    intro hq0
    have hq_ge : εCbf ≤ cbfMargin f g h α (uSeq k) (x tₖ) := by
      rw [huEq]
      exact εCbf_le_cbfMargin_of_greedyQP hvFeas
    have hsub := sub_le_of_lipschitzOnWith_and_vel (B.lipschitz_cbfMargin k) (B.vel_le k)
      htt.le hxD hxOde
    rw [hq0, sub_zero] at hsub
    have hdiv : εCbf / (B.velBound * B.lipCbf) ≤ t - tₖ := by
      rw [div_le_iff₀ (mul_pos B.velBound_pos B.lipCbf_pos)]
      linarith
    have hmin : mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ t - tₖ :=
      (min_le_right _ _).trans ((min_le_left _ _).trans hdiv)
    linarith
  rw [eventTriggerCondition_def] at htrig
  split_ifs at htrig with hp
  · rcases htrig with hp0 | hq0
    · have hsub := sub_le_of_lipschitzOnWith_and_vel (B.lipschitz_clfMargin k) (B.vel_le k)
        htt.le hxD hxOde
      rw [hp0, sub_zero] at hsub
      have hdiv : εClf / (B.velBound * B.lipClf) ≤ t - tₖ := by
        rw [div_le_iff₀ (mul_pos B.velBound_pos B.lipClf_pos)]
        linarith
      have hmin : mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ t - tₖ :=
        (min_le_left _ _).trans hdiv
      linarith
    · exact hcbf_step hq0
  · rcases htrig with hq0 | htEq
    · exact hcbf_step hq0
    · have hmin : mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ τBd :=
        (min_le_right _ _).trans (min_le_right _ _)
      linarith

private lemma exists_eventTrigger_of_nextEventTime_eq_coe {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {α : ℝ → ℝ} {εClf εCbf τBd : ℝ}
    (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (x : ℝ → E) (tₖ tNext : ℝ) (uₖ : Fin m → ℝ)
    (hq₀ : εCbf ≤ cbfMargin f g h α uₖ (x tₖ))
    (hpCont : ContinuousOn (fun s ↦ clfMargin f g V uₖ (x s)) (Set.Ici tₖ))
    (hqCont : ContinuousOn (fun s ↦ cbfMargin f g h α uₖ (x s)) (Set.Ici tₖ))
    (hnext : nextEventTime
      (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s))
      (tₖ : WithTop ℝ) = (tNext : WithTop ℝ)) :
    tₖ < tNext ∧ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ tNext (x tNext) := by
  let P : ℝ → Prop := fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) uₖ tₖ s (x s)
  let S : Set ℝ := {s : ℝ | tₖ < s ∧ P s}
  let F : Set ℝ := {s : ℝ | tₖ ≤ s ∧ P s}
  rw [nextEventTime_coe] at hnext
  dsimp only at hnext
  split_ifs at hnext with hne
  · rw [WithTop.coe_eq_coe] at hnext
    have hF_closed : IsClosed F := by
      have hpZero : IsClosed (Set.Ici tₖ ∩ (fun s ↦ clfMargin f g V uₖ (x s)) ⁻¹' {0}) :=
        hpCont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
      have hqZero : IsClosed (Set.Ici tₖ ∩ (fun s ↦ cbfMargin f g h α uₖ (x s)) ⁻¹' {0}) :=
        hqCont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
      have htPoint : IsClosed (Set.Ici tₖ ∩ ({tₖ + τBd} : Set ℝ)) :=
        isClosed_Ici.inter isClosed_singleton
      by_cases hp : εClf ≤ clfMargin f g V uₖ (x tₖ)
      · have hEqF : F = (Set.Ici tₖ ∩ (fun s ↦ clfMargin f g V uₖ (x s)) ⁻¹' {0}) ∪
            (Set.Ici tₖ ∩ (fun s ↦ cbfMargin f g h α uₖ (x s)) ⁻¹' {0}) := by
          ext s
          simp only [F, P, eventTriggerCondition_def, hp, ↓reduceIte, Set.mem_ofPred_eq,
            Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
            Set.mem_singleton_iff]
          tauto
        rw [hEqF]
        exact hpZero.union hqZero
      · have hEqF : F = (Set.Ici tₖ ∩ (fun s ↦ cbfMargin f g h α uₖ (x s)) ⁻¹' {0}) ∪
            (Set.Ici tₖ ∩ ({tₖ + τBd} : Set ℝ)) := by
          ext s
          simp only [F, P, eventTriggerCondition_def, hp, ↓reduceIte, Set.mem_ofPred_eq,
            Set.mem_union, Set.mem_inter_iff, Set.mem_Ici, Set.mem_preimage,
            Set.mem_singleton_iff]
          tauto
        rw [hEqF]
        exact hqZero.union htPoint
    have hbdd : BddBelow S := ⟨tₖ, fun _ hs ↦ hs.1.le⟩
    have htNext_mem : tNext ∈ F := by
      rw [← hF_closed.closure_eq, Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨s, hsS, hs_lt⟩ := exists_lt_of_csInf_lt hne (by linarith : sInf S < tNext + ε)
      have hs_le : tNext ≤ s := hnext ▸ csInf_le hbdd hsS
      refine ⟨s, ⟨hsS.1.le, hsS.2⟩, ?_⟩
      rw [Real.dist_eq, abs_of_nonpos (by linarith)]
      linarith
    obtain ⟨htk_le, htrig⟩ := htNext_mem
    have hne_tk : tNext ≠ tₖ := by
      intro hEq
      subst hEq
      dsimp only [P] at htrig
      rw [eventTriggerCondition_def] at htrig
      split_ifs at htrig with hp
      · rcases htrig with hp0 | hq0 <;> linarith
      · rcases htrig with hq0 | htEq <;> linarith
    exact ⟨lt_of_le_of_ne htk_le hne_tk.symm, htrig⟩
  · cases hnext

/-- Single-step MIET lower bound in `WithTop ℝ`: for step `k`,
`(tₖ : WithTop ℝ) + τ* ≤ nextEventTime ... (tₖ : WithTop ℝ)` unconditionally (whether the next
trigger is finite or `⊤`). -/
theorem mietLowerBound_le_nextEventTime_sub {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    (x : ℝ → E) (tₖ : ℝ)
    (hvFeas : Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
      (greedyQPRhs f V h γ α εCbf (x tₖ)) vₖ)
    (hxCont : ContinuousOn x (Set.Ici tₖ))
    (hxD : ∀ s, tₖ ≤ s → x s ∈ D)
    (hxOde : ∀ tNext : ℝ,
      nextEventTime
        (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
        (tₖ : WithTop ℝ) = (tNext : WithTop ℝ) →
      ∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ tNext) s) :
    ((tₖ + mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf : ℝ) : WithTop ℝ) ≤
      nextEventTime
        (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
        (tₖ : WithTop ℝ) := by
  cases hnext : nextEventTime
      (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
      (tₖ : WithTop ℝ) with
  | top => exact le_top
  | coe tNext =>
    rw [WithTop.coe_le_coe]
    have hq₀ : εCbf ≤ cbfMargin f g h α (uSeq k) (x tₖ) := by
      rw [huEq]
      exact εCbf_le_cbfMargin_of_greedyQP hvFeas
    have hpCont : ContinuousOn (fun s ↦ clfMargin f g V (uSeq k) (x s)) (Set.Ici tₖ) :=
      (B.lipschitz_clfMargin k).continuousOn.comp hxCont fun s hs ↦ hxD s hs
    have hqCont : ContinuousOn (fun s ↦ cbfMargin f g h α (uSeq k) (x s)) (Set.Ici tₖ) :=
      (B.lipschitz_cbfMargin k).continuousOn.comp hxCont fun s hs ↦ hxD s hs
    obtain ⟨htt, htrig⟩ := exists_eventTrigger_of_nextEventTime_eq_coe hεClf hεCbf hτBd x tₖ
      tNext (uSeq k) hq₀ hpCont hqCont hnext
    exact add_mietLowerBound_le_of_eventTrigger B εClf εCbf τBd k huEq htt hvFeas
      (fun s hs ↦ hxD s hs.1) (hxOde tNext hnext) htrig

/-- **Theorem 3.2** (`\label{thm:lbound}`): full-sequence MIET lower bound for all `k ∈ ℕ`. Under
Assumption 3.1 (`\label{ass}`), when `0 < ε_clf, ε_cbf, τ_bd`, the uniform lower bound `τ*` is
strictly positive, and whenever `tSeq k` and `tSeq (k + 1)` are finite real times `tₖ` and `tₖ₊₁`,
the inter-execution interval `τ_k = tₖ₊₁ - tₖ` satisfies `τ* ≤ tₖ₊₁ - tₖ`. -/
theorem mietLowerBound_le_eventTime_succ_sub {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (x : ℝ → E) (vSeq : ℕ → Fin m ⊕ Fin 2 → ℝ) (huEq : ∀ k, uSeq k = vSeq k ∘ Sum.inl)
    (tSeq : ℕ → WithTop ℝ)
    (ht0 : tSeq 0 = (0 : ℝ))
    (htTop : ∀ k, tSeq k = ⊤ → tSeq (k + 1) = ⊤)
    (htSucc : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = nextEventTime
        (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
        (tₖ : WithTop ℝ))
    (hvFeas : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
        (greedyQPRhs f V h γ α εCbf (x tₖ)) (vSeq k))
    (hxCont : ContinuousOn x (Set.Ici 0))
    (hxD : ∀ s : ℝ, 0 ≤ s → x s ∈ D)
    (hxOde : ∀ k (tₖ tNext : ℝ), tSeq k = (tₖ : WithTop ℝ) → tSeq (k + 1) = (tNext : WithTop ℝ) →
      ∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ tNext) s) :
    0 < mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ∧
    (∀ k : ℕ, ∀ tₖ tNext : ℝ,
      tSeq k = (tₖ : WithTop ℝ) → tSeq (k + 1) = (tNext : WithTop ℝ) →
        mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ tNext - tₖ) ∧
    (∀ k : ℕ, ∀ tₖ : ℝ, tSeq k = (tₖ : WithTop ℝ) →
      (k : ℝ) * mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ tₖ) := by
  have ht_pos : 0 < mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf :=
    mietLowerBound_pos hεClf hεCbf hτBd B.velBound_pos B.lipClf_pos B.lipCbf_pos
  have ht_nonneg : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) → 0 ≤ tₖ := by
    intro k
    induction k with
    | zero =>
      intro t₀ ht₀
      rw [ht0, WithTop.coe_eq_coe] at ht₀
      linarith
    | succ k ih =>
      intro tNext htNext
      cases hk : tSeq k with
      | top =>
        have htop := htTop k hk
        rw [htop] at htNext
        cases htNext
      | coe tₖ =>
        have hk0 : 0 ≤ tₖ := ih tₖ hk
        have hle : (tₖ : WithTop ℝ) ≤ tSeq (k + 1) := by
          rw [htSucc k tₖ hk]
          exact le_nextEventTime _ (tₖ : WithTop ℝ)
        rw [htNext, WithTop.coe_le_coe] at hle
        linarith
  have hstep : ∀ k : ℕ, ∀ tₖ tNext : ℝ,
      tSeq k = (tₖ : WithTop ℝ) → tSeq (k + 1) = (tNext : WithTop ℝ) →
        mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ tNext - tₖ := by
    intro k tₖ tNext htk htNext
    have hk0 : 0 ≤ tₖ := ht_nonneg k tₖ htk
    have hsucc : nextEventTime
        (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
        (tₖ : WithTop ℝ) = (tNext : WithTop ℝ) := by
      rw [← htSucc k tₖ htk, htNext]
    have hq₀ : εCbf ≤ cbfMargin f g h α (uSeq k) (x tₖ) := by
      rw [huEq k]
      exact εCbf_le_cbfMargin_of_greedyQP (hvFeas k tₖ htk)
    have hxCont_k : ContinuousOn x (Set.Ici tₖ) :=
      hxCont.mono fun s hs ↦ le_trans hk0 hs
    have hpCont : ContinuousOn (fun s ↦ clfMargin f g V (uSeq k) (x s)) (Set.Ici tₖ) :=
      (B.lipschitz_clfMargin k).continuousOn.comp hxCont_k fun s hs ↦ hxD s (le_trans hk0 hs)
    have hqCont : ContinuousOn (fun s ↦ cbfMargin f g h α (uSeq k) (x s)) (Set.Ici tₖ) :=
      (B.lipschitz_cbfMargin k).continuousOn.comp hxCont_k fun s hs ↦ hxD s (le_trans hk0 hs)
    obtain ⟨htt, htrig⟩ := exists_eventTrigger_of_nextEventTime_eq_coe hεClf hεCbf hτBd x tₖ
      tNext (uSeq k) hq₀ hpCont hqCont hsucc
    have hle := add_mietLowerBound_le_of_eventTrigger B εClf εCbf τBd k (huEq k) htt
      (hvFeas k tₖ htk) (fun s hs ↦ hxD s (le_trans hk0 hs.1))
      (hxOde k tₖ tNext htk htNext) htrig
    linarith
  refine ⟨ht_pos, hstep, fun k ↦ ?_⟩
  induction k with
  | zero =>
    intro t₀ ht₀
    rw [ht0, WithTop.coe_eq_coe] at ht₀
    simp [← ht₀]
  | succ k ih =>
    intro tNext htNext
    cases hk : tSeq k with
    | top =>
      have htop := htTop k hk
      rw [htop] at htNext
      cases htNext
    | coe tₖ =>
      have h1 := ih tₖ hk
      have h2 := hstep k tₖ tNext hk htNext
      push_cast
      linarith

/-- **Theorem 3.2** (`\label{thm:lbound}`): full-sequence MIET lower bound specialized directly to
the recursive event-time sequence `Papers.«arxiv-2302.12435».eventTimes P`
(`\label{eq:update_time}`) whenever `P k` agrees with
`Papers.«arxiv-2302.12435».EventTriggerCondition` (`\label{eq:tc1}`–`\label{eq:tc2}`) at each
finite execution time `tₖ`. -/
theorem mietLowerBound_le_eventTimes_succ_sub {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (x : ℝ → E) (vSeq : ℕ → Fin m ⊕ Fin 2 → ℝ) (huEq : ∀ k, uSeq k = vSeq k ∘ Sum.inl)
    (P : ℕ → ℝ → Prop)
    (hP : ∀ k (tₖ : ℝ), eventTimes P k = (tₖ : WithTop ℝ) →
      ∀ s : ℝ, P k s ↔
        EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
    (hvFeas : ∀ k (tₖ : ℝ), eventTimes P k = (tₖ : WithTop ℝ) →
      Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
        (greedyQPRhs f V h γ α εCbf (x tₖ)) (vSeq k))
    (hxCont : ContinuousOn x (Set.Ici 0))
    (hxD : ∀ s : ℝ, 0 ≤ s → x s ∈ D)
    (hxOde : ∀ k (tₖ tNext : ℝ), eventTimes P k = (tₖ : WithTop ℝ) →
      eventTimes P (k + 1) = (tNext : WithTop ℝ) →
      ∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ tNext) s) :
    0 < mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ∧
    (∀ k : ℕ, ∀ tₖ tNext : ℝ,
      eventTimes P k = (tₖ : WithTop ℝ) → eventTimes P (k + 1) = (tNext : WithTop ℝ) →
        mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ tNext - tₖ) ∧
    (∀ k : ℕ, ∀ tₖ : ℝ, eventTimes P k = (tₖ : WithTop ℝ) →
      (k : ℝ) * mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ tₖ) :=
  mietLowerBound_le_eventTime_succ_sub B hεClf hεCbf hτBd x vSeq huEq (eventTimes P)
    (eventTimes_zero P)
    (fun k hk ↦ by rw [eventTimes_succ, hk, nextEventTime_top])
    (fun k tₖ hk ↦ by
      rw [eventTimes_succ, hk]
      congr 1
      exact funext fun s ↦ propext (hP k tₖ hk s))
    hvFeas hxCont hxD hxOde

/-- Linear growth `(k : ℝ) * τ* ≤ tₖ` of event times along a sequence generated by
`Papers.«arxiv-2302.12435».eventTimes`, proving Zeno-freeness (`tₖ → +∞` when all `tₖ` are
finite). -/
theorem mul_mietLowerBound_le_eventTime {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (x : ℝ → E) (vSeq : ℕ → Fin m ⊕ Fin 2 → ℝ) (huEq : ∀ k, uSeq k = vSeq k ∘ Sum.inl)
    (tSeq : ℕ → WithTop ℝ) (ht0 : tSeq 0 = (0 : ℝ))
    (htTop : ∀ k, tSeq k = ⊤ → tSeq (k + 1) = ⊤)
    (htSucc : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = nextEventTime
        (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
        (tₖ : WithTop ℝ))
    (hvFeas : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
        (greedyQPRhs f V h γ α εCbf (x tₖ)) (vSeq k))
    (hxCont : ContinuousOn x (Set.Ici 0))
    (hxD : ∀ s : ℝ, 0 ≤ s → x s ∈ D)
    (hxOde : ∀ k (tₖ tNext : ℝ), tSeq k = (tₖ : WithTop ℝ) → tSeq (k + 1) = (tNext : WithTop ℝ) →
      ∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ tNext) s)
    (k : ℕ) (tₖ : ℝ) (htk : tSeq k = (tₖ : WithTop ℝ)) :
    (k : ℝ) * mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf ≤ tₖ :=
  (mietLowerBound_le_eventTime_succ_sub B hεClf hεCbf hτBd x vSeq huEq tSeq ht0 htTop htSucc
    hvFeas hxCont hxD hxOde).2.2 k tₖ htk

/-- Combined-trigger MIET lower bound in the guaranteed-feasibility setting: if `t > tₖ` is the
first time where `(L_g V(x(t)) uₖ - b_clf(x(t))) * (L_g h(x(t)) uₖ + b_cbf(x(t))) = 0` (so the
CLF margin remains nonnegative on `[tₖ, t)`), then
`tₖ + min (ε₁ / (M * L_clf)) (ε₂ / (M * L_cbf)) ≤ t`. -/
theorem combinedTrigger_mietLowerBound_le {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    (hγ : ODE.IsClassK γ)
    (ε₁ ε₂ : ℝ)
    (k : ℕ) {vₖ : Fin m ⊕ Fin 2 → ℝ} (huEq : uSeq k = vₖ ∘ Sum.inl)
    {x : ℝ → E} {tₖ t : ℝ} (htt : tₖ < t)
    (hvFeas : Optimization.IsQPFeasible (guaranteedQPMat g V h (x tₖ))
      (guaranteedQPRhs f V h γ α ε₁ ε₂ (x tₖ)) vₖ)
    (hxD : ∀ s ∈ Set.Icc tₖ t, x s ∈ D)
    (hxOde : ∀ s ∈ Set.Icc tₖ t,
      HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ t) s)
    (hVDiff : ∀ s ∈ Set.Icc tₖ t, DifferentiableAt ℝ V (x s))
    (hVNonneg : ∀ s ∈ Set.Icc tₖ t, 0 ≤ V (x s))
    (hFirst : ∀ s ∈ Set.Ico tₖ t,
      0 ≤ clfMargin f g V (uSeq k) (x s) - γ (V (x s)))
    (htrig : (lieDerivVec g V (x t) ⬝ᵥ uSeq k - bClf f V γ (x t)) *
      (lieDerivVec g h (x t) ⬝ᵥ uSeq k + bCbf f h α (x t)) = 0) :
    tₖ + min (ε₁ / (B.velBound * B.lipClf)) (ε₂ / (B.velBound * B.lipCbf)) ≤ t := by
  obtain ⟨hm1, hm2⟩ := margins_of_isQPFeasible_guaranteedQP hvFeas
  rw [← huEq] at hm1 hm2
  rw [combinedTrigger_eq_zero_iff] at htrig
  rcases htrig with hp | hq
  · have hVderiv : ∀ s ∈ Set.Icc tₖ t,
        HasDerivWithinAt (fun τ ↦ V (x τ)) (-clfMargin f g V (uSeq k) (x s)) (Set.Icc tₖ t) s :=
      fun s hs ↦ hasDerivWithinAt_comp_clfMargin f g V (uSeq k) (hxOde s hs) (hVDiff s hs)
    have hVcont : ContinuousOn (fun τ ↦ V (x τ)) (Set.Icc tₖ t) := fun s hs ↦
      (hVderiv s hs).continuousWithinAt
    have hV_le : V (x t) ≤ V (x tₖ) := by
      have hanti : AntitoneOn (fun τ ↦ V (x τ)) (Set.Icc tₖ t) :=
        antitoneOn_of_deriv_nonpos (convex_Icc tₖ t) hVcont
          (fun s hs ↦ (hVderiv s (interior_subset hs)).differentiableWithinAt.mono
            interior_subset)
          (fun s hs ↦ by
            have hsIoo : s ∈ Set.Ioo tₖ t := by rwa [interior_Icc] at hs
            have hsIco : s ∈ Set.Ico tₖ t := ⟨hsIoo.1.le, hsIoo.2⟩
            have hsIcc : s ∈ Set.Icc tₖ t := ⟨hsIco.1, hsIco.2.le⟩
            have h1 := hFirst s hsIco
            have h2 : 0 ≤ γ (V (x s)) := hγ.nonneg (hVNonneg s hsIcc)
            have hderiv_at : HasDerivAt (fun τ ↦ V (x τ))
                (-clfMargin f g V (uSeq k) (x s)) s :=
              (hVderiv s hsIcc).hasDerivAt (Icc_mem_nhds hsIoo.1 hsIoo.2)
            rw [hderiv_at.deriv]
            linarith)
      exact hanti ⟨le_rfl, htt.le⟩ ⟨htt.le, le_rfl⟩ htt.le
    have hγ_le : γ (V (x t)) ≤ γ (V (x tₖ)) :=
      hγ.monotoneOn (hVNonneg t ⟨htt.le, le_rfl⟩) (hVNonneg tₖ ⟨le_rfl, htt.le⟩) hV_le
    have hp_t : clfMargin f g V (uSeq k) (x t) = γ (V (x t)) := by
      rw [clfMargin_apply]
      linarith
    have hp_tk : γ (V (x tₖ)) + ε₁ ≤ clfMargin f g V (uSeq k) (x tₖ) := by
      rw [clfMargin_apply]
      linarith
    have hsub := sub_le_of_lipschitzOnWith_and_vel (B.lipschitz_clfMargin k) (B.vel_le k)
      htt.le hxD hxOde
    have hdiv : ε₁ / (B.velBound * B.lipClf) ≤ t - tₖ := by
      rw [div_le_iff₀ (mul_pos B.velBound_pos B.lipClf_pos)]
      linarith
    exact le_trans (add_le_add_right ((min_le_left _ _).trans hdiv) tₖ) (by linarith)
  · have hq0 : cbfMargin f g h α (uSeq k) (x t) = 0 := by
      rw [cbfMargin_apply]
      exact hq
    have hq_tk : ε₂ ≤ cbfMargin f g h α (uSeq k) (x tₖ) := by
      rw [cbfMargin_apply]
      exact hm2
    have hsub := sub_le_of_lipschitzOnWith_and_vel (B.lipschitz_cbfMargin k) (B.vel_le k)
      htt.le hxD hxOde
    rw [hq0, sub_zero] at hsub
    have hdiv : ε₂ / (B.velBound * B.lipCbf) ≤ t - tₖ := by
      rw [div_le_iff₀ (mul_pos B.velBound_pos B.lipCbf_pos)]
      linarith
    exact le_trans (add_le_add_right ((min_le_right _ _).trans hdiv) tₖ) (by linarith)

/-- Global closed-loop forward invariance of `Papers.«arxiv-2302.12435».safeSet h D` under the
two-branch event-triggered rule (`\label{eq:tc1}`–`\label{eq:tc2}`) and Assumption 3.1
(`\label{ass}`), combining `Papers.«arxiv-2302.12435».cbfMargin_nonneg_on_Icc_of_eventTrigger`,
`Papers.«arxiv-2302.12435».mul_mietLowerBound_le_eventTime`, and
`Papers.«arxiv-2302.12435».eventTriggered_safeSet_invariant`. -/
theorem eventTriggered_safeSet_invariant_of_eventTrigger {m : ℕ} {f : E → E} {g : Fin m → E → E}
    {V h : E → ℝ} {γ α : ℝ → ℝ} {D : Set E} {uSeq : ℕ → Fin m → ℝ}
    (B : EventTriggerLipschitzBounds f g V h α D uSeq)
    {εClf εCbf τBd : ℝ} (hεClf : 0 < εClf) (hεCbf : 0 < εCbf) (hτBd : 0 < τBd)
    (x : ℝ → E) (vSeq : ℕ → Fin m ⊕ Fin 2 → ℝ) (huEq : ∀ k, uSeq k = vSeq k ∘ Sum.inl)
    (tSeq : ℕ → WithTop ℝ) (ht0 : tSeq 0 = (0 : ℝ))
    (htTop : ∀ k, tSeq k = ⊤ → tSeq (k + 1) = ⊤)
    (htSucc : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = nextEventTime
        (fun s ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ s (x s))
        (tₖ : WithTop ℝ))
    (hvFeas : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      Optimization.IsQPFeasible (greedyQPMat g V h (x tₖ))
        (greedyQPRhs f V h γ α εCbf (x tₖ)) (vSeq k))
    (hx0 : x 0 ∈ safeSet h D)
    (hxCont : ContinuousOn x (Set.Ici 0))
    (hxD : ∀ s : ℝ, 0 ≤ s → x s ∈ D)
    (hhDiff : ∀ z ∈ D, DifferentiableAt ℝ h z)
    (hα_neg : ∀ r < 0, α r < 0)
    (hxOdeFin : ∀ k (tₖ tNext : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = (tNext : WithTop ℝ) →
      ∀ s ∈ Set.Icc tₖ tNext,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Icc tₖ tNext) s)
    (hxOdeTop : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      tSeq (k + 1) = ⊤ →
      ∀ s ∈ Set.Ici tₖ,
        HasDerivWithinAt x (ODE.controlAffineField f g (uSeq k) (x s)) (Set.Ici tₖ) s) :
    ∀ t : ℝ, 0 ≤ t → x t ∈ safeSet h D := by
  have htMono : Monotone tSeq := monotone_nat_of_le_succ fun k ↦ by
    cases hk : tSeq k with
    | top => rw [htTop k hk]
    | coe tₖ =>
      rw [htSucc k tₖ hk]
      exact le_nextEventTime _ (tₖ : WithTop ℝ)
  have htCover : ∀ t : ℝ, 0 ≤ t → ∃ k : ℕ, (t : WithTop ℝ) ≤ tSeq k := by
    intro t _
    by_cases htop : ∃ k : ℕ, tSeq k = ⊤
    · obtain ⟨k, hk⟩ := htop
      exact ⟨k, hk ▸ le_top⟩
    · push Not at htop
      have hmiet := mietLowerBound_le_eventTime_succ_sub B hεClf hεCbf hτBd x vSeq huEq tSeq
        ht0 htTop htSucc hvFeas hxCont hxD hxOdeFin
      obtain ⟨k, hk⟩ :=
        exists_nat_gt (t / mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf)
      cases htk : tSeq k with
      | top => exact (htop k htk).elim
      | coe tₖ =>
        refine ⟨k, ?_⟩
        rw [htk, WithTop.coe_le_coe]
        have h1 : t < (k : ℝ) * mietLowerBound εClf εCbf τBd B.velBound B.lipClf B.lipCbf :=
          (div_lt_iff₀ hmiet.1).mp hk
        exact h1.le.trans (hmiet.2.2 k tₖ htk)
  have hcbf : ∀ k (tₖ : ℝ), tSeq k = (tₖ : WithTop ℝ) →
      ∀ s : ℝ, tₖ ≤ s → (s : WithTop ℝ) ≤ tSeq (k + 1) →
        0 ≤ cbfMargin f g h α (uSeq k) (x s) := by
    intro k tₖ htk s hks hs_next
    have hk0 : 0 ≤ tₖ := by
      have hle := ht0 ▸ htMono (Nat.zero_le k)
      rwa [htk, WithTop.coe_le_coe] at hle
    have hq₀ : εCbf ≤ cbfMargin f g h α (uSeq k) (x tₖ) := by
      rw [huEq k]
      exact εCbf_le_cbfMargin_of_greedyQP (hvFeas k tₖ htk)
    have hqCont : ContinuousOn (fun τ ↦ cbfMargin f g h α (uSeq k) (x τ)) (Set.Ici tₖ) :=
      (B.lipschitz_cbfMargin k).continuousOn.comp (hxCont.mono fun τ hτ ↦ hk0.trans hτ)
        fun τ hτ ↦ hxD τ (hk0.trans hτ)
    cases hnext : tSeq (k + 1) with
    | top =>
      have hsucc : (s : WithTop ℝ) < nextEventTime
          (fun τ ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ τ (x τ))
          (tₖ : WithTop ℝ) := by
        rw [← htSucc k tₖ htk, hnext]
        exact WithTop.coe_lt_top s
      exact (cbfMargin_pos_on_Ico_of_eventTrigger hεCbf x tₖ (uSeq k) hq₀ hqCont hks hsucc).le
    | coe tNext =>
      have hst : s ≤ tNext := by rwa [hnext, WithTop.coe_le_coe] at hs_next
      have hsucc : nextEventTime
          (fun τ ↦ EventTriggerCondition f g V h α εClf τBd (x tₖ) (uSeq k) tₖ τ (x τ))
          (tₖ : WithTop ℝ) = (tNext : WithTop ℝ) := by
        rw [← htSucc k tₖ htk, hnext]
      exact (cbfMargin_nonneg_on_Icc_of_eventTrigger hεClf hεCbf x tₖ tNext (uSeq k) hq₀
        (hqCont.mono Set.Icc_subset_Ici_self) hsucc).1 s ⟨hks, hst⟩
  exact eventTriggered_safeSet_invariant uSeq tSeq x hx0 hxD hhDiff hα_neg ht0 htMono htCover
    hxOdeFin hxOdeTop hcbf

end MIETLowerBound

section AssumptionConstruction

private lemma bounded_norm_of_lipschitzOnWith {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] {D : Set E} (hD : Bornology.IsBounded D)
    {L : ℝ≥0} {φ : E → F} (hφ : LipschitzOnWith L φ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ D, ‖φ z‖ ≤ C := by
  rcases D.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact ⟨0, le_rfl, fun _ h ↦ False.elim h⟩
  · obtain ⟨R, hR⟩ := Metric.isBounded_iff.mp hD
    refine ⟨‖φ z₀‖ + (L : ℝ) * max R 0, by positivity, fun z hz ↦ ?_⟩
    have hdist : dist (φ z) (φ z₀) ≤ (L : ℝ) * dist z z₀ := hφ.dist_le_mul z hz z₀ hz₀
    rw [dist_eq_norm] at hdist
    have hRz : dist z z₀ ≤ max R 0 := (hR hz hz₀).trans (le_max_left R 0)
    calc
      ‖φ z‖ = ‖(φ z - φ z₀) + φ z₀‖ := by simp
      _ ≤ ‖φ z - φ z₀‖ + ‖φ z₀‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * dist z z₀ + ‖φ z₀‖ := by gcongr
      _ ≤ (L : ℝ) * max R 0 + ‖φ z₀‖ := by gcongr
      _ = ‖φ z₀‖ + (L : ℝ) * max R 0 := add_comm _ _

private lemma lipschitzOnWith_clm_apply {E F : Type*} [PseudoMetricSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {D : Set E}
    {φ : E → (F →L[ℝ] ℝ)} {Lφ : ℝ≥0} {Cφ : ℝ}
    (hφLip : LipschitzOnWith Lφ φ D) (hφBd : ∀ z ∈ D, ‖φ z‖ ≤ Cφ) (hCφ : 0 ≤ Cφ)
    {ψ : E → F} {Lψ : ℝ≥0} {Cψ : ℝ}
    (hψLip : LipschitzOnWith Lψ ψ D) (hψBd : ∀ z ∈ D, ‖ψ z‖ ≤ Cψ) (hCψ : 0 ≤ Cψ) :
    LipschitzOnWith (⟨Cφ * (Lψ : ℝ) + (Lφ : ℝ) * Cψ, by positivity⟩ : ℝ≥0)
      (fun z ↦ φ z (ψ z)) D := by
  refine LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ ?_
  rw [Real.dist_eq]
  change |φ y (ψ y) - φ z (ψ z)| ≤ (Cφ * (Lψ : ℝ) + (Lφ : ℝ) * Cψ) * dist y z
  have h1 : |φ y (ψ y) - φ z (ψ z)| ≤ ‖φ y (ψ y - ψ z)‖ + ‖(φ y - φ z) (ψ z)‖ := by
    have heq : φ y (ψ y) - φ z (ψ z) = φ y (ψ y - ψ z) + (φ y - φ z) (ψ z) := by
      rw [map_sub, sub_apply]
      ring
    rw [heq, ← Real.norm_eq_abs]
    exact norm_add_le _ _
  have h2 : ‖φ y (ψ y - ψ z)‖ ≤ Cφ * ((Lψ : ℝ) * dist y z) := by
    calc
      ‖φ y (ψ y - ψ z)‖ ≤ ‖φ y‖ * ‖ψ y - ψ z‖ := (φ y).le_opNorm _
      _ ≤ Cφ * dist (ψ y) (ψ z) := by
        rw [dist_eq_norm]
        exact mul_le_mul (hφBd y hy) le_rfl (norm_nonneg _) hCφ
      _ ≤ Cφ * ((Lψ : ℝ) * dist y z) :=
        mul_le_mul_of_nonneg_left (hψLip.dist_le_mul y hy z hz) hCφ
  have h3 : ‖(φ y - φ z) (ψ z)‖ ≤ ((Lφ : ℝ) * dist y z) * Cψ := by
    calc
      ‖(φ y - φ z) (ψ z)‖ ≤ ‖φ y - φ z‖ * ‖ψ z‖ := (φ y - φ z).le_opNorm _
      _ ≤ dist (φ y) (φ z) * Cψ := by
        rw [dist_eq_norm]
        exact mul_le_mul le_rfl (hψBd z hz) (norm_nonneg _) (norm_nonneg _)
      _ ≤ ((Lφ : ℝ) * dist y z) * Cψ :=
        mul_le_mul_of_nonneg_right (hφLip.dist_le_mul y hy z hz) hCψ
  calc
    |φ y (ψ y) - φ z (ψ z)| ≤ ‖φ y (ψ y - ψ z)‖ + ‖(φ y - φ z) (ψ z)‖ := h1
    _ ≤ Cφ * ((Lψ : ℝ) * dist y z) + ((Lφ : ℝ) * dist y z) * Cψ := add_le_add h2 h3
    _ = (Cφ * (Lψ : ℝ) + (Lφ : ℝ) * Cψ) * dist y z := by ring

/-- Verification of **Assumption 3.1** (`\label{ass}`): on any
`Papers.«arxiv-2302.12435».ControlAffinePlant` (whose operating domain $\mathcal{D}$ is bounded
and whose drift $f$ and control fields $g_j$ are Lipschitz on $\mathcal{D}$), if `uSeq` is
uniformly bounded on `ℕ`, `∇V` is Lipschitz on $\mathcal{D}$, `h` and `∇h` are Lipschitz on
$\mathcal{D}$, and `α` is Lipschitz on `h '' \mathcal{D}`, then
`Papers.«arxiv-2302.12435».EventTriggerLipschitzBounds` holds. -/
theorem exists_eventTriggerLipschitzBounds {n m : ℕ} (P : ControlAffinePlant n m)
    (V h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ → ℝ) (uSeq : ℕ → Fin m → ℝ)
    (huBdd : ∃ Cu : ℝ, ∀ k : ℕ, ∀ j : Fin m, |uSeq k j| ≤ Cu)
    (hVgrad : ∃ LV : ℝ≥0, LipschitzOnWith LV (fun z ↦ fderiv ℝ V z) P.domain)
    (hhLip : ∃ Lh : ℝ≥0, LipschitzOnWith Lh h P.domain)
    (hhgrad : ∃ Lh' : ℝ≥0, LipschitzOnWith Lh' (fun z ↦ fderiv ℝ h z) P.domain)
    (hαLip : ∃ Lα : ℝ≥0, LipschitzOnWith Lα α (h '' P.domain)) :
    Nonempty (EventTriggerLipschitzBounds P.f P.g V h α P.domain uSeq) := by
  obtain ⟨Cu, hCu⟩ := huBdd
  let Cu₀ : ℝ := max Cu 0
  have hCu₀_nn : 0 ≤ Cu₀ := le_max_right Cu 0
  have hCu₀ : ∀ k : ℕ, ∀ j : Fin m, |uSeq k j| ≤ Cu₀ := fun k j ↦
    (hCu k j).trans (le_max_left Cu 0)
  obtain ⟨Lf, hLf⟩ := P.lipschitz_f
  obtain ⟨Lg, hLg⟩ := Classical.axiomOfChoice P.lipschitz_g
  obtain ⟨LV, hLV⟩ := hVgrad
  obtain ⟨Lh, hLh⟩ := hhLip
  obtain ⟨Lh', hLh'⟩ := hhgrad
  obtain ⟨Lα, hLα⟩ := hαLip
  obtain ⟨Cf, hCf_nn, hCf⟩ := bounded_norm_of_lipschitzOnWith P.bounded_domain hLf
  obtain ⟨Cg, hCg⟩ := Classical.axiomOfChoice fun j ↦
    bounded_norm_of_lipschitzOnWith P.bounded_domain (hLg j)
  obtain ⟨CV, hCV_nn, hCV⟩ := bounded_norm_of_lipschitzOnWith P.bounded_domain hLV
  obtain ⟨Ch', hCh'_nn, hCh'⟩ := bounded_norm_of_lipschitzOnWith P.bounded_domain hLh'
  let L_fV : ℝ≥0 := ⟨CV * (Lf : ℝ) + (LV : ℝ) * Cf, by positivity⟩
  have hLip_fV := lipschitzOnWith_clm_apply hLV hCV hCV_nn hLf hCf hCf_nn
  let L_gV : Fin m → ℝ≥0 := fun j ↦ ⟨CV * (Lg j : ℝ) + (LV : ℝ) * Cg j, by
    exact add_nonneg (mul_nonneg hCV_nn (Lg j).coe_nonneg)
      (mul_nonneg LV.coe_nonneg (hCg j).1)⟩
  have hLip_gV : ∀ j : Fin m, LipschitzOnWith (L_gV j) (fun z ↦ fderiv ℝ V z (P.g j z))
      P.domain := fun j ↦
    lipschitzOnWith_clm_apply hLV hCV hCV_nn (hLg j) (fun z hz ↦ (hCg j).2 z hz) (hCg j).1
  let L_fh : ℝ≥0 := ⟨Ch' * (Lf : ℝ) + (Lh' : ℝ) * Cf, by positivity⟩
  have hLip_fh := lipschitzOnWith_clm_apply hLh' hCh' hCh'_nn hLf hCf hCf_nn
  let L_gh : Fin m → ℝ≥0 := fun j ↦ ⟨Ch' * (Lg j : ℝ) + (Lh' : ℝ) * Cg j, by
    exact add_nonneg (mul_nonneg hCh'_nn (Lg j).coe_nonneg)
      (mul_nonneg Lh'.coe_nonneg (hCg j).1)⟩
  have hLip_gh : ∀ j : Fin m, LipschitzOnWith (L_gh j) (fun z ↦ fderiv ℝ h z (P.g j z))
      P.domain := fun j ↦
    lipschitzOnWith_clm_apply hLh' hCh' hCh'_nn (hLg j) (fun z hz ↦ (hCg j).2 z hz) (hCg j).1
  let lipClfVal : ℝ≥0 := L_fV + (∑ j : Fin m, ⟨Cu₀, hCu₀_nn⟩ * L_gV j) + 1
  have hsum_V : (lipClfVal : ℝ) = (L_fV : ℝ) + (∑ j : Fin m, Cu₀ * (L_gV j : ℝ)) + 1 := by
    dsimp only [lipClfVal]
    push_cast
    exact congrArg (fun x ↦ (L_fV : ℝ) + x + 1) (Finset.sum_congr rfl fun _ _ ↦ rfl)
  let lipCbfVal : ℝ≥0 := L_fh + Lα * Lh + (∑ j : Fin m, ⟨Cu₀, hCu₀_nn⟩ * L_gh j) + 1
  have hsum_h :
      (lipCbfVal : ℝ) =
        (L_fh : ℝ) + (Lα : ℝ) * (Lh : ℝ) + (∑ j : Fin m, Cu₀ * (L_gh j : ℝ)) + 1 := by
    dsimp only [lipCbfVal]
    push_cast
    exact congrArg (fun x ↦ (L_fh : ℝ) + (Lα : ℝ) * (Lh : ℝ) + x + 1)
      (Finset.sum_congr rfl fun _ _ ↦ rfl)
  refine ⟨{
    velBound := Cf + ∑ j : Fin m, Cu₀ * Cg j + 1
    velBound_pos := by
      have hsum : 0 ≤ ∑ j : Fin m, Cu₀ * Cg j :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg hCu₀_nn (hCg j).1
      linarith
    vel_le := fun k z hz ↦ by
      rw [ODE.controlAffineField_apply]
      calc
        ‖P.f z + ∑ j : Fin m, uSeq k j • P.g j z‖
            ≤ ‖P.f z‖ + ‖∑ j : Fin m, uSeq k j • P.g j z‖ := norm_add_le _ _
        _ ≤ ‖P.f z‖ + ∑ j : Fin m, ‖uSeq k j • P.g j z‖ := by
            gcongr
            exact norm_sum_le _ _
        _ = ‖P.f z‖ + ∑ j : Fin m, |uSeq k j| * ‖P.g j z‖ := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [norm_smul, Real.norm_eq_abs]
        _ ≤ Cf + ∑ j : Fin m, Cu₀ * Cg j := by
            refine add_le_add (hCf z hz) (Finset.sum_le_sum fun j _ ↦ ?_)
            exact mul_le_mul (hCu₀ k j) ((hCg j).2 z hz) (norm_nonneg _) hCu₀_nn
        _ ≤ Cf + ∑ j : Fin m, Cu₀ * Cg j + 1 := le_add_of_nonneg_right zero_le_one
    lipClf := lipClfVal
    lipClf_pos := by
      rw [hsum_V]
      have hsum : 0 ≤ ∑ j : Fin m, Cu₀ * (L_gV j : ℝ) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg hCu₀_nn (L_gV j).coe_nonneg
      linarith [L_fV.coe_nonneg]
    lipschitz_clfMargin := fun k ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [Real.dist_eq, clfMargin_apply, clfMargin_apply]
      have heq : (-lieDeriv P.f V y - lieDerivVec P.g V y ⬝ᵥ uSeq k) -
          (-lieDeriv P.f V z - lieDerivVec P.g V z ⬝ᵥ uSeq k) =
          -(fderiv ℝ V y (P.f y) - fderiv ℝ V z (P.f z)) -
          ∑ j : Fin m, (fderiv ℝ V y (P.g j y) - fderiv ℝ V z (P.g j z)) * uSeq k j := by
        simp only [lieDeriv_apply, lieDerivVec_apply, dotProduct]
        have hsum : ∑ j : Fin m, fderiv ℝ V y (P.g j y) * uSeq k j -
            ∑ j : Fin m, fderiv ℝ V z (P.g j z) * uSeq k j =
            ∑ j : Fin m, (fderiv ℝ V y (P.g j y) - fderiv ℝ V z (P.g j z)) * uSeq k j := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [← sub_mul]
        linarith
      rw [heq]
      have h1 : |-(fderiv ℝ V y (P.f y) - fderiv ℝ V z (P.f z))| ≤ (L_fV : ℝ) * dist y z := by
        rw [abs_neg, ← Real.dist_eq]
        exact hLip_fV.dist_le_mul y hy z hz
      have h2 : |∑ j : Fin m, (fderiv ℝ V y (P.g j y) - fderiv ℝ V z (P.g j z)) * uSeq k j| ≤
          ∑ j : Fin m, (Cu₀ * (L_gV j : ℝ)) * dist y z := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        have hgj : |fderiv ℝ V y (P.g j y) - fderiv ℝ V z (P.g j z)| ≤
            (L_gV j : ℝ) * dist y z := by
          rw [← Real.dist_eq]
          exact (hLip_gV j).dist_le_mul y hy z hz
        calc
          |fderiv ℝ V y (P.g j y) - fderiv ℝ V z (P.g j z)| * |uSeq k j|
              ≤ ((L_gV j : ℝ) * dist y z) * Cu₀ :=
                mul_le_mul hgj (hCu₀ k j) (abs_nonneg _) (by positivity)
          _ = (Cu₀ * (L_gV j : ℝ)) * dist y z := by ring
      calc
        |-(fderiv ℝ V y (P.f y) - fderiv ℝ V z (P.f z)) -
            ∑ j : Fin m, (fderiv ℝ V y (P.g j y) - fderiv ℝ V z (P.g j z)) * uSeq k j|
            ≤ |-(fderiv ℝ V y (P.f y) - fderiv ℝ V z (P.f z))| +
              |∑ j : Fin m, (fderiv ℝ V y (P.g j y) - fderiv ℝ V z (P.g j z)) * uSeq k j| :=
              abs_sub _ _
        _ ≤ (L_fV : ℝ) * dist y z + ∑ j : Fin m, (Cu₀ * (L_gV j : ℝ)) * dist y z :=
              add_le_add h1 h2
        _ = ((L_fV : ℝ) + ∑ j : Fin m, Cu₀ * (L_gV j : ℝ)) * dist y z := by
              rw [← Finset.sum_mul, add_mul]
        _ ≤ (lipClfVal : ℝ) * dist y z := by
              rw [hsum_V]
              exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
    lipCbf := lipCbfVal
    lipCbf_pos := by
      rw [hsum_h]
      have hsum : 0 ≤ ∑ j : Fin m, Cu₀ * (L_gh j : ℝ) :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg hCu₀_nn (L_gh j).coe_nonneg
      linarith [L_fh.coe_nonneg, mul_nonneg Lα.coe_nonneg Lh.coe_nonneg]
    lipschitz_cbfMargin := fun k ↦ LipschitzOnWith.of_dist_le_mul fun y hy z hz ↦ by
      rw [Real.dist_eq, cbfMargin_apply, cbfMargin_apply]
      have heq : (lieDerivVec P.g h y ⬝ᵥ uSeq k + bCbf P.f h α y) -
          (lieDerivVec P.g h z ⬝ᵥ uSeq k + bCbf P.f h α z) =
          (∑ j : Fin m, (fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)) * uSeq k j) +
          (fderiv ℝ h y (P.f y) - fderiv ℝ h z (P.f z)) + (α (h y) - α (h z)) := by
        simp only [bCbf_apply, lieDeriv_apply, lieDerivVec_apply, dotProduct]
        have hsum : ∑ j : Fin m, fderiv ℝ h y (P.g j y) * uSeq k j -
            ∑ j : Fin m, fderiv ℝ h z (P.g j z) * uSeq k j =
            ∑ j : Fin m, (fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)) * uSeq k j := by
          rw [← Finset.sum_sub_distrib]
          simp_rw [← sub_mul]
        linarith
      rw [heq]
      have h1 : |fderiv ℝ h y (P.f y) - fderiv ℝ h z (P.f z)| ≤ (L_fh : ℝ) * dist y z := by
        rw [← Real.dist_eq]
        exact hLip_fh.dist_le_mul y hy z hz
      have h2 : |∑ j : Fin m, (fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)) * uSeq k j| ≤
          ∑ j : Fin m, (Cu₀ * (L_gh j : ℝ)) * dist y z := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        have hgj : |fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)| ≤
            (L_gh j : ℝ) * dist y z := by
          rw [← Real.dist_eq]
          exact (hLip_gh j).dist_le_mul y hy z hz
        calc
          |fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)| * |uSeq k j|
              ≤ ((L_gh j : ℝ) * dist y z) * Cu₀ :=
                mul_le_mul hgj (hCu₀ k j) (abs_nonneg _) (by positivity)
          _ = (Cu₀ * (L_gh j : ℝ)) * dist y z := by ring
      have h3 : |α (h y) - α (h z)| ≤ (Lα : ℝ) * (Lh : ℝ) * dist y z := by
        have hα_dist : |α (h y) - α (h z)| ≤ (Lα : ℝ) * |h y - h z| := by
          simpa only [Real.dist_eq] using hLα.dist_le_mul (h y) ⟨y, hy, rfl⟩ (h z) ⟨z, hz, rfl⟩
        have hh_dist : |h y - h z| ≤ (Lh : ℝ) * dist y z := by
          simpa only [Real.dist_eq] using hLh.dist_le_mul y hy z hz
        calc
          |α (h y) - α (h z)| ≤ (Lα : ℝ) * |h y - h z| := hα_dist
          _ ≤ (Lα : ℝ) * ((Lh : ℝ) * dist y z) := mul_le_mul_of_nonneg_left hh_dist Lα.coe_nonneg
          _ = (Lα : ℝ) * (Lh : ℝ) * dist y z := by ring
      calc
        |(∑ j : Fin m, (fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)) * uSeq k j) +
            (fderiv ℝ h y (P.f y) - fderiv ℝ h z (P.f z)) + (α (h y) - α (h z))|
            ≤ |(∑ j : Fin m, (fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)) * uSeq k j) +
                (fderiv ℝ h y (P.f y) - fderiv ℝ h z (P.f z))| + |α (h y) - α (h z)| :=
              abs_add_le _ _
        _ ≤ |∑ j : Fin m, (fderiv ℝ h y (P.g j y) - fderiv ℝ h z (P.g j z)) * uSeq k j| +
              |fderiv ℝ h y (P.f y) - fderiv ℝ h z (P.f z)| + |α (h y) - α (h z)| := by
              gcongr
              exact abs_add_le _ _
        _ ≤ (∑ j : Fin m, (Cu₀ * (L_gh j : ℝ)) * dist y z) + (L_fh : ℝ) * dist y z +
              (Lα : ℝ) * (Lh : ℝ) * dist y z :=
              add_le_add (add_le_add h2 h1) h3
        _ = ((L_fh : ℝ) + (Lα : ℝ) * (Lh : ℝ) + ∑ j : Fin m, Cu₀ * (L_gh j : ℝ)) * dist y z := by
              rw [← Finset.sum_mul]
              ring
        _ ≤ (lipCbfVal : ℝ) * dist y z := by
              rw [hsum_h]
              exact mul_le_mul_of_nonneg_right (by linarith) dist_nonneg
  }⟩

end AssumptionConstruction

end Papers.arxiv_2302_12435
