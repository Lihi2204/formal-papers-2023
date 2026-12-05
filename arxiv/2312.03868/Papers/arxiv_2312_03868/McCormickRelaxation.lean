module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dongwei Zhao, Vladimir Dvorkin, Stefanos
   Delikaraoglou, Alberto J. Lamadrid L., Audun Botterud, "Uncertainty-Informed Renewable Energy
   Scheduling: A Scalable Bilevel Framework", arXiv:2312.03868 (v1),
   https://arxiv.org/abs/2312.03868v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03868.BilevelStrongDuality
public import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BoxEnvelope

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# McCormick-Envelope LP Relaxation, Bound Choices, and Two-Stage Re-Evaluation (`BiD-McCormick`)

This module formalizes Section IV-B and Appendix D
of Dongwei Zhao, Vladimir Dvorkin, Stefanos Delikaraoglou, Alberto J. Lamadrid L., and Audun
Botterud, "Uncertainty-Informed Renewable Energy Scheduling: A Scalable Bilevel Framework"
(`arXiv:2312.03868v1`):

1. **McCormick-envelope LP relaxation (`BiD-McCormick`, Section IV-B1)**:
   - `dualObjWithZ`: linearized dual objective replacing `\overline{\lambda}_{k,t}^{\mathrm{W}}
     \cdot W_{k,t}` with auxiliary variables `z_{k,t}`.
   - `IsBiDMcCormickFeasible`, `bidMcCormickFeasibleSet`, `bidMcCormickObjImage`,
     `bidMcCormickOptVal`, and `IsBiDMcCormickOptimal`: single-level LP relaxation using
     `Optimization.IsBoxMcCormick`.
   - Relaxation embedding (`IsBiDSFeasible.to_isBiDMcCormickFeasible`), cost sandwich
     (`stdOptVal_le_bidMcCormickOptVal`, `bidMcCormickOptVal_le_bidOptVal`,
     `bidMcCormick_cost_sandwich`), four-edge boundary exactness
     (`IsBiDMcCormickFeasible.to_isBiDSFeasible_of_boundary`), bound-widening monotonicity
     (`IsBiDMcCormickFeasible.mono_bounds`, `bidMcCormickOptVal_anti_bounds`), and day-ahead
     suboptimality gap bound (`IsBiDMcCormickFeasible.da_duality_gap_le`).
2. **Envelope bound choices and KKT VRES price identity (Section IV-B2,
   Appendix D)**:
   - `myopicUpperBound` (`\beta_{k,t}^{\mathrm{W}} = \gamma \cdot
     \mathbb{E}_{\omega}[\widetilde{W}_{k,t,\omega}]`), `IsZeroVresDualWitness`, and
     `scaledDualUpperBound` (`\beta_{k,t}^{\lambda} = \xi \cdot
     \overline{\lambda}_{k,t}^{\mathrm{W}}(\mathbf{0})`).
   - `vresUpper_eq_balance_of_vresPower_pos` and `vresUpper_eq_balance_of_bid_pos_of_vresUpper_pos`:
     KKT price identity `\overline{\lambda}_{k,t}^{\mathrm{W}} = \lambda_{n,t}^b` when VRES
     dispatch/offer and upper multiplier are positive.
3. **Two-stage re-evaluation `S^{\mathrm{BiD}}`, relaxation error bounds, and non-vacuity
   (Sections IV-B3 and IV-B4)**:
   - `IsTwoStageEval`, `IsTwoStageEval.to_isBiDFeasible`, `twoStageEval_cost_bounds`,
     `twoStageEval_gap_le_std_gap`, and `bidMcCormick_gap_le_std_gap`.
   - `exists_solution_method_nonvacuity_witness`: concrete physical power-system witness jointly
     inhabiting `IsZeroVresDualWitness`, `IsTwoStageEval`, `IsBiDOptimal`, `IsBiDSOptimal`,
     `IsBiDMcCormickOptimal`, and `IsStDOptimal`.

## Main declarations

- **Section IV-B1 (`BiD-McCormick`)**: `dualObjWithZ` (`dualObjWithZ_def`, `dualObjWithZ_apply`,
  `dualObjWithZ_mul_eq_dualObj`), `IsBiDMcCormickFeasible` (`isBiDMcCormickFeasible_def`,
  `isBiDMcCormickFeasible_iff`), `bidMcCormickFeasibleSet`, `bidMcCormickObjImage`,
  `bidMcCormickOptVal`, `IsBiDMcCormickOptimal` (`isBiDMcCormickOptimal_def`,
  `isBiDMcCormickOptimal_iff`), `IsBiDSFeasible.to_isBiDMcCormickFeasible`,
  `IsBiDMcCormickFeasible.to_isStDFeasible`, `stdOptVal_le_bidMcCormickOptVal`,
  `bidMcCormickOptVal_le_bidOptVal`, `bidMcCormick_cost_sandwich`,
  `IsBiDMcCormickFeasible.to_isBiDSFeasible_of_boundary`, `IsBiDMcCormickFeasible.mono_bounds`,
  `bidMcCormickOptVal_anti_bounds`, `IsBiDMcCormickFeasible.da_duality_gap_le`.
- **Section IV-B2 & Appendix D (Bound choices)**: `myopicUpperBound` (`myopicUpperBound_def`,
  `myopicUpperBound_apply`, `myopicUpperBound_nonneg`, `myopicUpperBound_le_cap`),
  `IsZeroVresDualWitness` (`isZeroVresDualWitness_def`, `isZeroVresDualWitness_iff`),
  `scaledDualUpperBound` (`scaledDualUpperBound_def`, `scaledDualUpperBound_apply`),
  `vresUpper_eq_balance_of_vresPower_pos`, `vresUpper_eq_balance_of_bid_pos_of_vresUpper_pos`.
- **Sections IV-B3 & IV-B4 (Two-stage evaluation, error bounds, witness)**:
  `IsTwoStageEval` (`isTwoStageEval_def`, `isTwoStageEval_iff`), `IsTwoStageEval.to_isBiDFeasible`,
  `twoStageEval_cost_bounds`, `twoStageEval_gap_le_std_gap`, `bidMcCormick_gap_le_std_gap`,
  `exists_solution_method_nonvacuity_witness`.

## Source correspondence

Corresponds to `main_revision_nocolor.tex` (`arXiv:2312.03868v1`),
Section IV-B (`\eqref{eq:strongdualn}`, `\eqref{eq:mc_all}`, `\eqref{eq:gamma}`, Problem
`BiD-McCormick`) and Appendix D.
-/

@[expose] public section

open PaperLib

namespace Papers.arxiv_2312_03868

/-! ### 1. McCormick-Envelope LP Relaxation (`BiD-McCormick`, Section IV-B1) -/

section McCormickRelaxation

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

section DualObjWithZ

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]

/-- Linearized day-ahead dual objective `g^{\mathrm{DA}}(\bm{\lambda}, \bm{z})`
(`\eqref{eq:strongdualn}`) obtained by replacing each bilinear product
`\overline{\lambda}_{k,t}^{\mathrm{W}} \cdot W_{k,t}` with an auxiliary variable `z_{k,t}`. -/
noncomputable def dualObjWithZ (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) : ℝ :=
  (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
    (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
    (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
    (∑ k : VresUnit, ∑ t : Fin horizon, z k t) +
    ∑ i : ConvUnit, ∑ t : Fin horizon,
      if t.val = 0 then
        (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
          (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) * P.initCommit i
      else 0

lemma dualObjWithZ_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) :
    dualObjWithZ P lam z =
      (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
        (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
        (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, z k t) +
        ∑ i : ConvUnit, ∑ t : Fin horizon,
          if t.val = 0 then
            (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
              (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) *
                P.initCommit i
          else 0 := rfl

@[simp, grind =] lemma dualObjWithZ_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) :
    dualObjWithZ P lam z =
      (∑ n : Bus, ∑ t : Fin horizon, lam.balance n t * P.daLoad n t) -
        (∑ e : Line, ∑ t : Fin horizon, (lam.lineLower e t + lam.lineUpper e t) * P.lineCap e) -
        (∑ i : ConvUnit, ∑ t : Fin horizon, lam.commitUpper i t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, z k t) +
        ∑ i : ConvUnit, ∑ t : Fin horizon,
          if t.val = 0 then
            (lam.rampDown i t - lam.rampUp i t) * P.initGen i -
              (P.startupCost i * lam.startup1 i t + P.rampDown i * lam.rampDown i t) *
                P.initCommit i
          else 0 := rfl

/-- Evaluating `dualObjWithZ` at the exact bilinear product `z k t = lam.vresUpper k t * W k t`
recovers `dualObj P W lam`. -/
lemma dualObjWithZ_mul_eq_dualObj
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon) :
    dualObjWithZ P lam (fun k t ↦ lam.vresUpper k t * W k t) = dualObj P W lam := by
  rw [dualObjWithZ_apply, dualObj_apply]

/-- Difference between `dualObjWithZ P lam z` and `dualObj P W lam` equals the negative sum of
bilinear approximation residuals `z k t - lam.vresUpper k t * W k t`. -/
lemma dualObjWithZ_sub_dualObj
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) :
    dualObjWithZ P lam z - dualObj P W lam =
      -(∑ k : VresUnit, ∑ t : Fin horizon, (z k t - lam.vresUpper k t * W k t)) := by
  rw [dualObjWithZ_apply, dualObj_apply]
  have hSum :
      (∑ k : VresUnit, ∑ t : Fin horizon, z k t) -
        (∑ k : VresUnit, ∑ t : Fin horizon, lam.vresUpper k t * W k t) =
      ∑ k : VresUnit, ∑ t : Fin horizon, (z k t - lam.vresUpper k t * W k t) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [← Finset.sum_sub_distrib]
  linarith

end DualObjWithZ

section BiDMcCormickFeasible

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- McCormick-envelope LP relaxation (`\mathrm{BiD\text{-}McCormick}`, Section IV-B1) feasibility
predicate over box bounds `[\alpha_{k,t}^{\mathrm{W}}, \beta_{k,t}^{\mathrm{W}}] \times
[\alpha_{k,t}^{\lambda}, \beta_{k,t}^{\lambda}]`, using `Optimization.IsBoxMcCormick` for the
four envelope inequalities `\eqref{eq:mc_all}`. -/
def IsBiDMcCormickFeasible (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) : Prop :=
  (∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t) ∧
    (∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) ∧
    IsDAFeasible P W xDA ∧
    (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
    IsDADualNonneg lam ∧
    IsKKTStationary P lam ∧
    daCost P xDA = dualObjWithZ P lam z ∧
    ∀ k t, Optimization.IsBoxMcCormick (αW k t) (βW k t) (αLam k t) (βLam k t)
      (W k t) (lam.vresUpper k t) (z k t)

lemma isBiDMcCormickFeasible_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) :
    IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z =
      ((∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t) ∧
        (∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) ∧
        IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        daCost P xDA = dualObjWithZ P lam z ∧
        ∀ k t, Optimization.IsBoxMcCormick (αW k t) (βW k t) (αLam k t) (βLam k t)
          (W k t) (lam.vresUpper k t) (z k t)) := rfl

@[simp, grind =] lemma isBiDMcCormickFeasible_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    {z : VresUnit → Fin horizon → ℝ} :
    IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z ↔
      ((∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t) ∧
        (∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) ∧
        IsDAFeasible P W xDA ∧
        (∀ ω : Scenario, IsRTFeasible P xDA ω (y ω)) ∧
        IsDADualNonneg lam ∧
        IsKKTStationary P lam ∧
        daCost P xDA = dualObjWithZ P lam z ∧
        ∀ k t, Optimization.IsBoxMcCormick (αW k t) (βW k t) (αLam k t) (βLam k t)
          (W k t) (lam.vresUpper k t) (z k t)) := Iff.rfl

/-- Feasible set of tuples `(W, xDA, y, lam, z)` for Problem `BiD-McCormick`. -/
def bidMcCormickFeasibleSet (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) :
    Set ((VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ×
      DADual Bus Line ConvUnit VresUnit horizon ×
      (VresUnit → Fin horizon → ℝ)) :=
  {q | IsBiDMcCormickFeasible P αW βW αLam βLam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2}

lemma bidMcCormickFeasibleSet_def
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) :
    bidMcCormickFeasibleSet P αW βW αLam βLam =
      {q | IsBiDMcCormickFeasible P αW βW αLam βLam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2} := rfl

@[simp, grind =] lemma bidMcCormickFeasibleSet_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) :
    bidMcCormickFeasibleSet P αW βW αLam βLam =
      {q | IsBiDMcCormickFeasible P αW βW αLam βLam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2} := rfl

lemma mem_bidMcCormickFeasibleSet_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {q : (VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ×
      DADual Bus Line ConvUnit VresUnit horizon ×
      (VresUnit → Fin horizon → ℝ)} :
    q ∈ bidMcCormickFeasibleSet P αW βW αLam βLam ↔
      IsBiDMcCormickFeasible P αW βW αLam βLam q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2 := Iff.rfl

section McCormickProperties

variable {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
  {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
  {W : VresUnit → Fin horizon → ℝ}
  {xDA : DASchedule Bus ConvUnit VresUnit horizon}
  {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
  {lam : DADual Bus Line ConvUnit VresUnit horizon}
  {z : VresUnit → Fin horizon → ℝ}

/-- VRES offer box bounds for a `BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.bid_bounds
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z)
    (k : VresUnit) (t : Fin horizon) : αW k t ≤ W k t ∧ W k t ≤ βW k t :=
  h.1 k t

/-- Dual upper-multiplier box bounds for a `BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.vresUpper_bounds
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z)
    (k : VresUnit) (t : Fin horizon) :
    αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t :=
  h.2.1 k t

/-- Day-ahead primal feasibility for a `BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.da_feasible
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) :
    IsDAFeasible P W xDA :=
  h.2.2.1

/-- Scenario-wise real-time feasibility for a `BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.rt_feasible
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) (ω : Scenario) :
    IsRTFeasible P xDA ω (y ω) :=
  h.2.2.2.1 ω

/-- Day-ahead dual nonnegativity for a `BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.dual_nonneg
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) :
    IsDADualNonneg lam :=
  h.2.2.2.2.1

/-- Day-ahead KKT stationarity for a `BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.kkt_stationary
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) :
    IsKKTStationary P lam :=
  h.2.2.2.2.2.1

/-- Linearized strong-duality equation `daCost P xDA = dualObjWithZ P lam z` for a
`BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.linearized_strong_duality
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) :
    daCost P xDA = dualObjWithZ P lam z :=
  h.2.2.2.2.2.2.1

/-- Coordinatewise McCormick envelope membership for a `BiD-McCormick` feasible tuple. -/
theorem IsBiDMcCormickFeasible.box_mccormick
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z)
    (k : VresUnit) (t : Fin horizon) :
    Optimization.IsBoxMcCormick (αW k t) (βW k t) (αLam k t) (βLam k t)
      (W k t) (lam.vresUpper k t) (z k t) :=
  h.2.2.2.2.2.2.2 k t

/-- Coordinatewise membership in the convex polyhedron `Optimization.boxMcCormickSetOn`. -/
theorem IsBiDMcCormickFeasible.mem_boxMcCormickSetOn
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z)
    (k : VresUnit) (t : Fin horizon) :
    (W k t, lam.vresUpper k t, z k t) ∈
      Optimization.boxMcCormickSetOn (αW k t) (βW k t) (αLam k t) (βLam k t) :=
  Optimization.mem_boxMcCormickSetOn_iff.mpr
    ⟨(h.bid_bounds k t).1, (h.bid_bounds k t).2,
      (h.vresUpper_bounds k t).1, (h.vresUpper_bounds k t).2, h.box_mccormick k t⟩

/-- **Relaxation embedding (`BiD-S` into `BiD-McCormick`)**: every `BiD-S` feasible quadruple
`(W, xDA, y, lam)` lying in `[αW, βW] × [αLam, βLam]` embeds into `BiD-McCormick` via
`z k t = lam.vresUpper k t * W k t`. -/
theorem IsBiDSFeasible.to_isBiDMcCormickFeasible
    (h : IsBiDSFeasible P W xDA y lam)
    (hWBox : ∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t)
    (hLamBox : ∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) :
    IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam
      (fun k t ↦ lam.vresUpper k t * W k t) := by
  refine ⟨hWBox, hLamBox, h.da_feasible, h.rt_feasible, h.dual_nonneg, h.kkt_stationary, ?_, ?_⟩
  · rw [dualObjWithZ_mul_eq_dualObj]
    exact h.strong_duality
  · intro k t
    dsimp only
    rw [mul_comm]
    exact Optimization.isBoxMcCormick_mul_self
      (hWBox k t).1 (hWBox k t).2 (hLamBox k t).1 (hLamBox k t).2

/-- **Projection from `BiD-McCormick` to `StD`**: whenever `βW k t ≤ P.vresCap k`, every
`BiD-McCormick` feasible tuple yields a stochastic-dispatch feasible pair `(xDA, y)`. -/
theorem IsBiDMcCormickFeasible.to_isStDFeasible
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z)
    (hCap : ∀ k t, βW k t ≤ P.vresCap k) :
    IsStDFeasible P xDA y :=
  ⟨h.da_feasible.mono_bid fun k t ↦ (h.bid_bounds k t).2.trans (hCap k t), h.rt_feasible⟩

/-- **Four-edge boundary exactness of `BiD-McCormick`**: if `0 ≤ αW k t`, `βW k t ≤ P.vresCap k`,
and at every `(k, t)` either `W k t` or `lam.vresUpper k t` attains one of its box bounds, then
`z k t = lam.vresUpper k t * W k t` and `(W, xDA, y, lam)` is exact (`IsBiDSFeasible`). -/
theorem IsBiDMcCormickFeasible.to_isBiDSFeasible_of_boundary
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z)
    (hαW : ∀ k t, 0 ≤ αW k t)
    (hβW : ∀ k t, βW k t ≤ P.vresCap k)
    (hBnd : ∀ k t, W k t = αW k t ∨ W k t = βW k t ∨
      lam.vresUpper k t = αLam k t ∨ lam.vresUpper k t = βLam k t) :
    IsBiDSFeasible P W xDA y lam := by
  have hzEq : z = fun k t ↦ lam.vresUpper k t * W k t := by
    ext k t
    rw [(h.box_mccormick k t).eq_mul_of_boundary (hBnd k t), mul_comm]
  refine ⟨fun k t ↦ ⟨(hαW k t).trans (h.bid_bounds k t).1, (h.bid_bounds k t).2.trans (hβW k t)⟩,
    h.da_feasible, h.rt_feasible, h.dual_nonneg, h.kkt_stationary, ?_⟩
  have hLin := h.linearized_strong_duality
  rw [hzEq, dualObjWithZ_mul_eq_dualObj] at hLin
  exact hLin

/-- **Bound-widening monotonicity of `BiD-McCormick`**: enlarging `[αW, βW] × [αLam, βLam]` to
`[αW', βW'] × [αLam', βLam']` preserves `BiD-McCormick` feasibility. -/
theorem IsBiDMcCormickFeasible.mono_bounds
    {αW' βW' αLam' βLam' : VresUnit → Fin horizon → ℝ}
    (hαW : ∀ k t, αW' k t ≤ αW k t) (hβW : ∀ k t, βW k t ≤ βW' k t)
    (hαLam : ∀ k t, αLam' k t ≤ αLam k t) (hβLam : ∀ k t, βLam k t ≤ βLam' k t)
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) :
    IsBiDMcCormickFeasible P αW' βW' αLam' βLam' W xDA y lam z := by
  refine ⟨fun k t ↦ ⟨(hαW k t).trans (h.bid_bounds k t).1, (h.bid_bounds k t).2.trans (hβW k t)⟩,
    fun k t ↦ ⟨(hαLam k t).trans (h.vresUpper_bounds k t).1,
      (h.vresUpper_bounds k t).2.trans (hβLam k t)⟩,
    h.da_feasible, h.rt_feasible, h.dual_nonneg, h.kkt_stationary, h.linearized_strong_duality,
    fun k t ↦ (h.box_mccormick k t).mono_bounds (hαW k t) (hβW k t) (hαLam k t) (hβLam k t)
      (h.bid_bounds k t).1 (h.bid_bounds k t).2
      (h.vresUpper_bounds k t).1 (h.vresUpper_bounds k t).2⟩

/-- **Day-ahead suboptimality gap bound for `BiD-McCormick`**: for any `BiD-McCormick` feasible
tuple `(W, xDA, y, lam, z)`, the day-ahead duality gap `daCost P xDA - dualObj P W lam` is
nonnegative and bounded above by `\frac{1}{4}\sum_{k,t}(\beta_{k,t}^{\mathrm{W}} -
\alpha_{k,t}^{\mathrm{W}})(\beta_{k,t}^{\lambda} - \alpha_{k,t}^{\lambda})`. -/
theorem IsBiDMcCormickFeasible.da_duality_gap_le
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) :
    0 ≤ daCost P xDA - dualObj P W lam ∧
      daCost P xDA - dualObj P W lam ≤
        ∑ k : VresUnit, ∑ t : Fin horizon,
          (βW k t - αW k t) * (βLam k t - αLam k t) / 4 := by
  have hWeak : dualObj P W lam ≤ daCost P xDA :=
    daWeakDuality h.da_feasible h.dual_nonneg h.kkt_stationary
  refine ⟨sub_nonneg.mpr hWeak, ?_⟩
  have hGapEq : daCost P xDA - dualObj P W lam =
      -(∑ k : VresUnit, ∑ t : Fin horizon, (z k t - lam.vresUpper k t * W k t)) := by
    rw [h.linearized_strong_duality]
    exact dualObjWithZ_sub_dualObj P W lam z
  rw [hGapEq]
  calc -(∑ k : VresUnit, ∑ t : Fin horizon, (z k t - lam.vresUpper k t * W k t))
      = ∑ k : VresUnit, ∑ t : Fin horizon, (W k t * lam.vresUpper k t - z k t) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun t _ ↦ by ring
    _ ≤ ∑ k : VresUnit, ∑ t : Fin horizon, (βW k t - αW k t) * (βLam k t - αLam k t) / 4 :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun t _ ↦
          (h.box_mccormick k t).mul_sub_le_quarter
            (h.bid_bounds k t).1 (h.bid_bounds k t).2
            (h.vresUpper_bounds k t).1 (h.vresUpper_bounds k t).2

end McCormickProperties

end BiDMcCormickFeasible

section BiDMcCormickOpt

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
  [Fintype Scenario] [DecidableEq Bus]

/-- Set of expected system cost values attained by `BiD-McCormick` feasible tuples. -/
noncomputable def bidMcCormickObjImage
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) : Set ℝ :=
  (fun q ↦ systemCost P q.2.1 q.2.2.1) '' bidMcCormickFeasibleSet P αW βW αLam βLam

lemma bidMcCormickObjImage_def
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) :
    bidMcCormickObjImage P αW βW αLam βLam =
      (fun q ↦ systemCost P q.2.1 q.2.2.1) '' bidMcCormickFeasibleSet P αW βW αLam βLam := rfl

@[simp, grind =] lemma bidMcCormickObjImage_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) :
    bidMcCormickObjImage P αW βW αLam βLam =
      (fun q ↦ systemCost P q.2.1 q.2.2.1) '' bidMcCormickFeasibleSet P αW βW αLam βLam := rfl

lemma mem_bidMcCormickObjImage_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ} {r : ℝ} :
    r ∈ bidMcCormickObjImage P αW βW αLam βLam ↔
      ∃ W xDA y lam z,
        IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z ∧ systemCost P xDA y = r := by
  constructor
  · rintro ⟨⟨W, xDA, y, lam, z⟩, hq, rfl⟩
    exact ⟨W, xDA, y, lam, z, hq, rfl⟩
  · rintro ⟨W, xDA, y, lam, z, h, rfl⟩
    exact ⟨(W, xDA, y, lam, z), h, rfl⟩

/-- Optimal expected system cost `S^{\mathrm{BiD\text{-}McCormick}}` of the relaxed problem
`BiD-McCormick`. -/
noncomputable def bidMcCormickOptVal
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) : ℝ :=
  sInf (bidMcCormickObjImage P αW βW αLam βLam)

lemma bidMcCormickOptVal_def
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) :
    bidMcCormickOptVal P αW βW αLam βLam =
      sInf (bidMcCormickObjImage P αW βW αLam βLam) := rfl

@[simp, grind =] lemma bidMcCormickOptVal_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ) :
    bidMcCormickOptVal P αW βW αLam βLam =
      sInf (bidMcCormickObjImage P αW βW αLam βLam) := rfl

/-- Optimality predicate for Problem `BiD-McCormick`. -/
def IsBiDMcCormickOptimal
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) : Prop :=
  IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z ∧
    IsMinOn (fun q ↦ systemCost P q.2.1 q.2.2.1)
      (bidMcCormickFeasibleSet P αW βW αLam βLam) (W, xDA, y, lam, z)

lemma isBiDMcCormickOptimal_def
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon)
    (lam : DADual Bus Line ConvUnit VresUnit horizon)
    (z : VresUnit → Fin horizon → ℝ) :
    IsBiDMcCormickOptimal P αW βW αLam βLam W xDA y lam z =
      (IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z ∧
        IsMinOn (fun q ↦ systemCost P q.2.1 q.2.2.1)
          (bidMcCormickFeasibleSet P αW βW αLam βLam) (W, xDA, y, lam, z)) := rfl

@[simp, grind =] lemma isBiDMcCormickOptimal_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    {z : VresUnit → Fin horizon → ℝ} :
    IsBiDMcCormickOptimal P αW βW αLam βLam W xDA y lam z ↔
      (IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z ∧
        IsMinOn (fun q ↦ systemCost P q.2.1 q.2.2.1)
          (bidMcCormickFeasibleSet P αW βW αLam βLam) (W, xDA, y, lam, z)) := Iff.rfl

/-- Under physical market parameters and no-arbitrage costs, `bidMcCormickObjImage` is bounded
below. -/
theorem bddBelow_bidMcCormickObjImage
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ)
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P) :
    BddBelow (bidMcCormickObjImage P αW βW αLam βLam) := by
  refine (bddBelow_systemCost_bilevel P hPhys hCost).mono ?_
  rintro _ ⟨⟨W, xDA, y, lam, z⟩, hq, rfl⟩
  exact ⟨(W, xDA, y), ⟨hq.da_feasible, hq.rt_feasible⟩, rfl⟩

/-- Any `BiD-McCormick` feasible tuple upper-bounds `bidMcCormickOptVal`. -/
theorem bidMcCormickOptVal_le_of_isBiDMcCormickFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    {z : VresUnit → Fin horizon → ℝ}
    (hBdd : BddBelow (bidMcCormickObjImage P αW βW αLam βLam))
    (h : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z) :
    bidMcCormickOptVal P αW βW αLam βLam ≤ systemCost P xDA y :=
  csInf_le hBdd ⟨(W, xDA, y, lam, z), h, rfl⟩

/-- A `BiD-McCormick` optimal tuple is `BiD-McCormick` feasible. -/
theorem IsBiDMcCormickOptimal.feasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    {z : VresUnit → Fin horizon → ℝ}
    (h : IsBiDMcCormickOptimal P αW βW αLam βLam W xDA y lam z) :
    IsBiDMcCormickFeasible P αW βW αLam βLam W xDA y lam z :=
  h.1

/-- The expected system cost of a `BiD-McCormick` optimal tuple equals `bidMcCormickOptVal`. -/
theorem IsBiDMcCormickOptimal.systemCost_eq_bidMcCormickOptVal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    {z : VresUnit → Fin horizon → ℝ}
    (h : IsBiDMcCormickOptimal P αW βW αLam βLam W xDA y lam z) :
    systemCost P xDA y = bidMcCormickOptVal P αW βW αLam βLam :=
  (Optimization.sInf_eq_value_of_isMinOn h.2 h.1).symm

/-- **Stochastic-dispatch lower bound on `BiD-McCormick`**: whenever `βW k t ≤ P.vresCap k`,
`S^{\mathrm{StD}} \le S^{\mathrm{BiD\text{-}McCormick}}`. -/
theorem stdOptVal_le_bidMcCormickOptVal
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (αW βW αLam βLam : VresUnit → Fin horizon → ℝ)
    (hCap : ∀ k t, βW k t ≤ P.vresCap k)
    (hNe : (bidMcCormickFeasibleSet P αW βW αLam βLam).Nonempty)
    (hBdd : BddBelow (stdObjImage P)) :
    stdOptVal P ≤ bidMcCormickOptVal P αW βW αLam βLam := by
  let proj : (VresUnit → Fin horizon → ℝ) × DASchedule Bus ConvUnit VresUnit horizon ×
      (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) ×
      DADual Bus Line ConvUnit VresUnit horizon ×
      (VresUnit → Fin horizon → ℝ) →
      DASchedule Bus ConvUnit VresUnit horizon ×
        (Scenario → RTSchedule Bus ConvUnit VresUnit horizon) := fun q ↦ (q.2.1, q.2.2.1)
  have hSub : proj '' bidMcCormickFeasibleSet P αW βW αLam βLam ⊆ stdFeasibleSet P := by
    rintro _ ⟨q, hq, rfl⟩
    exact hq.to_isStDFeasible hCap
  have hImg :
      (fun z ↦ systemCost P z.1 z.2) '' (proj '' bidMcCormickFeasibleSet P αW βW αLam βLam) =
        bidMcCormickObjImage P αW βW αLam βLam := by
    ext r
    simp only [Set.mem_image, bidMcCormickObjImage_apply]
    constructor
    · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨q, hq, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      exact ⟨proj q, ⟨q, hq, rfl⟩, rfl⟩
  rw [stdOptVal_apply, bidMcCormickOptVal_apply, ← hImg]
  exact Optimization.csInf_le_csInf_of_relaxation hSub (hNe.image proj) hBdd

/-- **Upper bound on `BiD-McCormick` from any box-contained `BiD-S` feasible quadruple**:
`S^{\mathrm{BiD\text{-}McCormick}} \le \mathrm{systemCost}(x^{\mathrm{DA}}, y)`. -/
theorem bidMcCormickOptVal_le_of_isBiDSFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hBdd : BddBelow (bidMcCormickObjImage P αW βW αLam βLam))
    (h : IsBiDSFeasible P W xDA y lam)
    (hWBox : ∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t)
    (hLamBox : ∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) :
    bidMcCormickOptVal P αW βW αLam βLam ≤ systemCost P xDA y :=
  bidMcCormickOptVal_le_of_isBiDMcCormickFeasible hBdd
    (h.to_isBiDMcCormickFeasible hWBox hLamBox)

/-- **Upper bound on `BiD-McCormick` from a box-contained `BiD` optimum**:
`S^{\mathrm{BiD\text{-}McCormick}} \le S^{\mathrm{BiD}}`. -/
theorem bidMcCormickOptVal_le_bidOptVal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hBdd : BddBelow (bidMcCormickObjImage P αW βW αLam βLam))
    (hOpt : IsBiDSOptimal P W xDA y lam)
    (hWBox : ∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t)
    (hLamBox : ∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) :
    bidMcCormickOptVal P αW βW αLam βLam ≤ bidOptVal P := by
  rw [bidOptVal_eq_bidSOptVal, ← hOpt.systemCost_eq_bidSOptVal]
  exact bidMcCormickOptVal_le_of_isBiDSFeasible hBdd hOpt.1 hWBox hLamBox

/-- **Cost sandwich for `BiD-McCormick`**: when `βW k t ≤ P.vresCap k` and an optimal `BiD-S`
solution lies inside `[αW, βW] × [αLam, βLam]`,
`S^{\mathrm{StD}} \le S^{\mathrm{BiD\text{-}McCormick}} \le S^{\mathrm{BiD}}`. -/
theorem bidMcCormick_cost_sandwich
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P)
    (hCap : ∀ k t, βW k t ≤ P.vresCap k)
    (hOpt : IsBiDSOptimal P W xDA y lam)
    (hWBox : ∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t)
    (hLamBox : ∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) :
    stdOptVal P ≤ bidMcCormickOptVal P αW βW αLam βLam ∧
      bidMcCormickOptVal P αW βW αLam βLam ≤ bidOptVal P := by
  have hBddMcc := bddBelow_bidMcCormickObjImage P αW βW αLam βLam hPhys hCost
  have hNe : (bidMcCormickFeasibleSet P αW βW αLam βLam).Nonempty :=
    ⟨(W, xDA, y, lam, fun k t ↦ lam.vresUpper k t * W k t),
      hOpt.1.to_isBiDMcCormickFeasible hWBox hLamBox⟩
  exact ⟨stdOptVal_le_bidMcCormickOptVal P αW βW αLam βLam hCap hNe
      (bddBelow_stdObjImage P hPhys hCost),
    bidMcCormickOptVal_le_bidOptVal hBddMcc hOpt hWBox hLamBox⟩

/-- Monotonicity of `bidMcCormickOptVal` under box widening: larger boxes yield lower (or equal)
infimal relaxation costs. -/
theorem bidMcCormickOptVal_anti_bounds
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam αW' βW' αLam' βLam' : VresUnit → Fin horizon → ℝ}
    (hαW : ∀ k t, αW' k t ≤ αW k t) (hβW : ∀ k t, βW k t ≤ βW' k t)
    (hαLam : ∀ k t, αLam' k t ≤ αLam k t) (hβLam : ∀ k t, βLam k t ≤ βLam' k t)
    (hNe : (bidMcCormickFeasibleSet P αW βW αLam βLam).Nonempty)
    (hBdd' : BddBelow (bidMcCormickObjImage P αW' βW' αLam' βLam')) :
    bidMcCormickOptVal P αW' βW' αLam' βLam' ≤ bidMcCormickOptVal P αW βW αLam βLam := by
  have hSub :
      bidMcCormickFeasibleSet P αW βW αLam βLam ⊆
        bidMcCormickFeasibleSet P αW' βW' αLam' βLam' :=
    fun _ hq ↦ hq.mono_bounds hαW hβW hαLam hβLam
  rw [bidMcCormickOptVal_apply, bidMcCormickOptVal_apply, bidMcCormickObjImage_apply,
    bidMcCormickObjImage_apply]
  exact Optimization.csInf_le_csInf_of_relaxation hSub hNe hBdd'

end BiDMcCormickOpt

end McCormickRelaxation

/-! ### 2. McCormick Bound Choices and KKT VRES Price Identity (Section IV-B2 & Appendix D) -/

section BoundChoices

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

section PrimalBoundGamma

variable [Fintype Scenario]

/-- Forecast-scaled upper bound `\beta_{k,t}^{\mathrm{W}} = \gamma \cdot
\mathbb{E}_{\omega}[\widetilde{W}_{k,t,\omega}]` (`\eqref{eq:gamma}`, Section IV-B2). -/
noncomputable def myopicUpperBound
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (γ : ℝ) (k : VresUnit) (t : Fin horizon) : ℝ :=
  γ * myopicBid P k t

lemma myopicUpperBound_def
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (γ : ℝ) (k : VresUnit) (t : Fin horizon) :
    myopicUpperBound P γ k t = γ * myopicBid P k t := rfl

@[simp, grind =] lemma myopicUpperBound_apply
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (γ : ℝ) (k : VresUnit) (t : Fin horizon) :
    myopicUpperBound P γ k t = γ * myopicBid P k t := rfl

/-- At `γ = 1`, `myopicUpperBound P 1` equals `myopicBid P`. -/
lemma myopicUpperBound_one
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (k : VresUnit) (t : Fin horizon) :
    myopicUpperBound P 1 k t = myopicBid P k t := by
  rw [myopicUpperBound_apply, one_mul]

/-- Nonnegativity of `myopicUpperBound P γ` for `0 ≤ γ` under physical market parameters. -/
theorem myopicUpperBound_nonneg
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) {γ : ℝ} (hγ : 0 ≤ γ) (k : VresUnit) (t : Fin horizon) :
    0 ≤ myopicUpperBound P γ k t :=
  mul_nonneg hγ (myopicBid_bounds P hPhys k t).1

/-- For `γ ≤ 1`, `myopicUpperBound P γ` does not exceed the installed VRES capacity
`P.vresCap k`. -/
theorem myopicUpperBound_le_cap
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) {γ : ℝ} (hγ1 : γ ≤ 1)
    (k : VresUnit) (t : Fin horizon) :
    myopicUpperBound P γ k t ≤ P.vresCap k := by
  have hBnd := myopicBid_bounds P hPhys k t
  calc γ * myopicBid P k t
      ≤ 1 * myopicBid P k t := mul_le_mul_of_nonneg_right hγ1 hBnd.1
    _ = myopicBid P k t := one_mul _
    _ ≤ P.vresCap k := hBnd.2

/-- Monotonicity of `myopicUpperBound P γ` in `γ`. -/
theorem myopicUpperBound_mono
    (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (hPhys : IsPhysicalMarket P) {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂)
    (k : VresUnit) (t : Fin horizon) :
    myopicUpperBound P γ₁ k t ≤ myopicUpperBound P γ₂ k t :=
  mul_le_mul_of_nonneg_right hγ (myopicBid_bounds P hPhys k t).1

end PrimalBoundGamma

section DualBoundScaled

/-- Scaled zero-VRES dual upper bound `\beta_{k,t}^{\lambda} = \xi \cdot
\overline{\lambda}_{k,t}^{\mathrm{W}}(\mathbf{0})` (`\xi = 1` in Section IV-B2; `\xi \ge 0` in
Appendix D). -/
def scaledDualUpperBound
    (lamZero : DADual Bus Line ConvUnit VresUnit horizon)
    (ξ : ℝ) (k : VresUnit) (t : Fin horizon) : ℝ :=
  ξ * lamZero.vresUpper k t

lemma scaledDualUpperBound_def
    (lamZero : DADual Bus Line ConvUnit VresUnit horizon)
    (ξ : ℝ) (k : VresUnit) (t : Fin horizon) :
    scaledDualUpperBound lamZero ξ k t = ξ * lamZero.vresUpper k t := rfl

@[simp, grind =] lemma scaledDualUpperBound_apply
    (lamZero : DADual Bus Line ConvUnit VresUnit horizon)
    (ξ : ℝ) (k : VresUnit) (t : Fin horizon) :
    scaledDualUpperBound lamZero ξ k t = ξ * lamZero.vresUpper k t := rfl

/-- At `ξ = 1`, `scaledDualUpperBound lamZero 1` equals `lamZero.vresUpper`. -/
lemma scaledDualUpperBound_one
    (lamZero : DADual Bus Line ConvUnit VresUnit horizon)
    (k : VresUnit) (t : Fin horizon) :
    scaledDualUpperBound lamZero 1 k t = lamZero.vresUpper k t := by
  rw [scaledDualUpperBound_apply, one_mul]

/-- Nonnegativity of `scaledDualUpperBound lamZero ξ` for `0 ≤ ξ` and dual-nonnegative
`lamZero`. -/
theorem scaledDualUpperBound_nonneg
    {lamZero : DADual Bus Line ConvUnit VresUnit horizon}
    (hNonneg : IsDADualNonneg lamZero) {ξ : ℝ} (hξ : 0 ≤ ξ)
    (k : VresUnit) (t : Fin horizon) :
    0 ≤ scaledDualUpperBound lamZero ξ k t :=
  mul_nonneg hξ (hNonneg.vresUpper_nonneg k t)

/-- Monotonicity of `scaledDualUpperBound lamZero ξ` in `ξ`. -/
theorem scaledDualUpperBound_mono
    {lamZero : DADual Bus Line ConvUnit VresUnit horizon}
    (hNonneg : IsDADualNonneg lamZero) {ξ₁ ξ₂ : ℝ} (hξ : ξ₁ ≤ ξ₂)
    (k : VresUnit) (t : Fin horizon) :
    scaledDualUpperBound lamZero ξ₁ k t ≤ scaledDualUpperBound lamZero ξ₂ k t :=
  mul_le_mul_of_nonneg_right hξ (hNonneg.vresUpper_nonneg k t)

end DualBoundScaled

section DualBoundZeroVres

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- Zero-VRES day-ahead primal-dual optimality witness `(xZero, lamZero)` solving `\label{prob:DA}`
when all VRES producers bid `0` (`\bm{W} = \mathbf{0}`), providing
`\overline{\lambda}_{k,t}^{\mathrm{W}}(\mathbf{0})` in Section IV-B2 and Appendix D. -/
def IsZeroVresDualWitness (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xZero : DASchedule Bus ConvUnit VresUnit horizon)
    (lamZero : DADual Bus Line ConvUnit VresUnit horizon) : Prop :=
  IsDAFeasible P 0 xZero ∧
    IsDADualNonneg lamZero ∧
    IsKKTStationary P lamZero ∧
    daCost P xZero = dualObj P 0 lamZero

lemma isZeroVresDualWitness_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (xZero : DASchedule Bus ConvUnit VresUnit horizon)
    (lamZero : DADual Bus Line ConvUnit VresUnit horizon) :
    IsZeroVresDualWitness P xZero lamZero =
      (IsDAFeasible P 0 xZero ∧
        IsDADualNonneg lamZero ∧
        IsKKTStationary P lamZero ∧
        daCost P xZero = dualObj P 0 lamZero) := rfl

@[simp, grind =] lemma isZeroVresDualWitness_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xZero : DASchedule Bus ConvUnit VresUnit horizon}
    {lamZero : DADual Bus Line ConvUnit VresUnit horizon} :
    IsZeroVresDualWitness P xZero lamZero ↔
      (IsDAFeasible P 0 xZero ∧
        IsDADualNonneg lamZero ∧
        IsKKTStationary P lamZero ∧
        daCost P xZero = dualObj P 0 lamZero) := Iff.rfl

/-- Unconditional existence of a zero-VRES KKT dual witness whenever the zero-bid day-ahead
problem admits an optimal schedule `xZero`. -/
theorem exists_isZeroVresDualWitness_of_isDAOptimal
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {xZero : DASchedule Bus ConvUnit VresUnit horizon}
    (hxZero : IsDAOptimal P 0 xZero) :
    ∃ lamZero, IsZeroVresDualWitness P xZero lamZero := by
  obtain ⟨lamZero, hNonneg, hStat, hEq⟩ := exists_da_kkt_strongDual_of_isDAOptimal hxZero
  exact ⟨lamZero, hxZero.feasible, hNonneg, hStat, hEq⟩

end DualBoundZeroVres

section KKTPriceIdentity

variable [Fintype Line] [DecidableEq Bus]

/-- **KKT VRES marginal price identity** (`\eqref{eq:staw}`, Section IV-B2): whenever VRES
dispatch `x.vresPower k t` is strictly positive, complementary slackness forces
`\underline{\lambda}_{k,t}^{\mathrm{W}} = 0`, so `\overline{\lambda}_{k,t}^{\mathrm{W}} =
\lambda_{n,t}^b` at the unit's bus `n = P.vresBus k`. -/
theorem vresUpper_eq_balance_of_vresPower_pos
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hStat : IsKKTStationary P lam)
    (hSlack : IsDAComplementarySlack P W x lam)
    {k : VresUnit} {t : Fin horizon}
    (hPos : 0 < x.vresPower k t) :
    lam.vresUpper k t = lam.balance (P.vresBus k) t := by
  have hCs := hSlack.vresLower_cs k t
  have hLowerZero : lam.vresLower k t = 0 := by
    rcases mul_eq_zero.mp hCs with h1 | h2
    · exact h1
    · linarith
  have hSt := hStat.stat_vresPower k t
  linarith

/-- Whenever the VRES offer `W k t` and upper dual multiplier `lam.vresUpper k t` are both
strictly positive under day-ahead feasibility, KKT stationarity, and complementary slackness,
`x.vresPower k t = W k t > 0` and `\overline{\lambda}_{k,t}^{\mathrm{W}} = \lambda_{n,t}^b`. -/
theorem vresUpper_eq_balance_of_bid_pos_of_vresUpper_pos
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {x : DASchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hStat : IsKKTStationary P lam)
    (hSlack : IsDAComplementarySlack P W x lam)
    {k : VresUnit} {t : Fin horizon}
    (hWPos : 0 < W k t) (hLamPos : 0 < lam.vresUpper k t) :
    lam.vresUpper k t = lam.balance (P.vresBus k) t := by
  have hCs := hSlack.vresUpper_cs k t
  have hDispEq : x.vresPower k t = W k t := by
    rcases mul_eq_zero.mp hCs with h1 | h2
    · linarith
    · linarith
  exact vresUpper_eq_balance_of_vresPower_pos hStat hSlack (hDispEq ▸ hWPos)

end KKTPriceIdentity

end BoundChoices

/-! ### 3. Two-Stage Re-Evaluation `S^{\mathrm{BiD}}`, Error Bounds, and Non-Vacuity Witness -/

section TwoStageEvaluationAndWitness

variable {Bus Line ConvUnit VresUnit Scenario : Type*} {horizon : ℕ}

section TwoStageEval

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit] [DecidableEq Bus]

/-- Sequential two-stage market-clearing evaluation (`Section IV-B3`) for a given VRES quantity
offer `W` (such as the upper-level quantity solution `\bm{W}^\star` of `BiD-McCormick`): `xDA`
clears the day-ahead market `\label{prob:DA}` given `W`, and `y ω` clears the real-time market
`\label{prob:RT}` given `xDA` in every scenario `ω`. -/
def IsTwoStageEval (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) : Prop :=
  IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTOptimal P xDA ω (y ω)

lemma isTwoStageEval_def (P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon)
    (W : VresUnit → Fin horizon → ℝ)
    (xDA : DASchedule Bus ConvUnit VresUnit horizon)
    (y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon) :
    IsTwoStageEval P W xDA y =
      (IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTOptimal P xDA ω (y ω)) := rfl

@[simp, grind =] lemma isTwoStageEval_iff
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon} :
    IsTwoStageEval P W xDA y ↔
      (IsDAOptimal P W xDA ∧ ∀ ω : Scenario, IsRTOptimal P xDA ω (y ω)) := Iff.rfl

/-- Any two-stage evaluation `(xDA, y)` for a box-valid offer `0 ≤ W_{k,t} ≤ \overline{W}_k` is
bilevel-feasible (`IsBiDFeasible`) and stochastic-dispatch feasible (`IsStDFeasible`). -/
theorem IsTwoStageEval.to_isBiDFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hEval : IsTwoStageEval P W xDA y)
    (hW : ∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) :
    IsBiDFeasible P W xDA y :=
  ⟨hW, hEval.1, fun ω ↦ (hEval.2 ω).feasible⟩

/-- Any two-stage evaluation `(xDA, y)` for a `BiD-McCormick` feasible offer `W` (with `0 ≤ αW`
and `βW ≤ P.vresCap`) is bilevel-feasible. -/
theorem IsTwoStageEval.to_isBiDFeasible_of_isBiDMcCormickFeasible
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA_mcc xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y_mcc y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    {z : VresUnit → Fin horizon → ℝ}
    (hMcc : IsBiDMcCormickFeasible P αW βW αLam βLam W xDA_mcc y_mcc lam z)
    (hαW : ∀ k t, 0 ≤ αW k t)
    (hβW : ∀ k t, βW k t ≤ P.vresCap k)
    (hEval : IsTwoStageEval P W xDA y) :
    IsBiDFeasible P W xDA y :=
  hEval.to_isBiDFeasible fun k t ↦
    ⟨(hαW k t).trans (hMcc.bid_bounds k t).1, (hMcc.bid_bounds k t).2.trans (hβW k t)⟩

end TwoStageEval

section ApproximationErrorBounds

variable [Fintype Bus] [Fintype Line] [Fintype ConvUnit] [Fintype VresUnit]
  [Fintype Scenario] [DecidableEq Bus]

/-- **System cost sandwich for two-stage re-evaluation (`Section IV-B3`)**: any two-stage
re-evaluation `(xDA, y)` of a box-valid offer `W` satisfies
`S^{\mathrm{StD}} \le S^{\mathrm{BiD}} \le \mathrm{systemCost}(x^{\mathrm{DA}}, y)`. -/
theorem twoStageEval_cost_bounds
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P)
    (hEval : IsTwoStageEval P W xDA y)
    (hW : ∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) :
    stdOptVal P ≤ bidOptVal P ∧ bidOptVal P ≤ systemCost P xDA y := by
  have hBiD := hEval.to_isBiDFeasible hW
  exact ⟨stdOptVal_le_bidOptVal P ⟨(W, xDA, y), mem_bidFeasibleSet_iff.mpr hBiD⟩
      (bddBelow_stdObjImage P hPhys hCost),
    bidOptVal_le_of_isBiDFeasible (bddBelow_bidObjImage P hPhys hCost) hBiD⟩

/-- **Suboptimality upper bound via `StD` (`Section IV-B4`)**: the excess system cost of a
two-stage re-evaluated schedule `(xDA, y)` over the true bilevel optimum `S^{\mathrm{BiD}}` is
at most its gap over the stochastic-dispatch lower bound `S^{\mathrm{StD}}`. -/
theorem twoStageEval_gap_le_std_gap
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P)
    (hEval : IsTwoStageEval P W xDA y)
    (hW : ∀ k t, 0 ≤ W k t ∧ W k t ≤ P.vresCap k) :
    0 ≤ systemCost P xDA y - bidOptVal P ∧
      systemCost P xDA y - bidOptVal P ≤ systemCost P xDA y - stdOptVal P := by
  obtain ⟨h1, h2⟩ := twoStageEval_cost_bounds hPhys hCost hEval hW
  exact ⟨sub_nonneg.mpr h2, sub_le_sub_left h1 _⟩

/-- **McCormick relaxation error upper bound (`Section IV-B4`)**: whenever
`S^{\mathrm{StD}} \le S^{\mathrm{BiD\text{-}McCormick}} \le S^{\mathrm{BiD}}`, the relaxation
error `S^{\mathrm{BiD}} - S^{\mathrm{BiD\text{-}McCormick}}` is at most
`S^{\mathrm{BiD}} - S^{\mathrm{StD}}`. -/
theorem bidMcCormick_gap_le_std_gap
    {P : MarketParams Bus Line ConvUnit VresUnit Scenario horizon}
    {αW βW αLam βLam : VresUnit → Fin horizon → ℝ}
    {W : VresUnit → Fin horizon → ℝ}
    {xDA : DASchedule Bus ConvUnit VresUnit horizon}
    {y : Scenario → RTSchedule Bus ConvUnit VresUnit horizon}
    {lam : DADual Bus Line ConvUnit VresUnit horizon}
    (hPhys : IsPhysicalMarket P) (hCost : HasNoArbitrageCosts P)
    (hCap : ∀ k t, βW k t ≤ P.vresCap k)
    (hOpt : IsBiDSOptimal P W xDA y lam)
    (hWBox : ∀ k t, αW k t ≤ W k t ∧ W k t ≤ βW k t)
    (hLamBox : ∀ k t, αLam k t ≤ lam.vresUpper k t ∧ lam.vresUpper k t ≤ βLam k t) :
    0 ≤ bidOptVal P - bidMcCormickOptVal P αW βW αLam βLam ∧
      bidOptVal P - bidMcCormickOptVal P αW βW αLam βLam ≤ bidOptVal P - stdOptVal P := by
  obtain ⟨h1, h2⟩ := bidMcCormick_cost_sandwich hPhys hCost hCap hOpt hWBox hLamBox
  exact ⟨sub_nonneg.mpr h2, sub_le_sub_left h1 _⟩

end ApproximationErrorBounds

section NonVacuityWitness

/-- Concrete physical power-system parameters with one bus, one slow-startup conventional
generator, one VRES unit (`\overline{W}_0 = 20`), one time slot, and two equiprobable wind
scenarios (`20` MW and `0` MW). -/
private noncomputable def solWitnessParams :
    MarketParams (Fin 1) (Fin 0) (Fin 1) (Fin 1) (Fin 2) 1 where
  fromBus := Fin.elim0; toBus := Fin.elim0; reactance _ := 1; lineCap _ := 50
  convBus _ := 0; isFastStart _ := false; vresBus _ := 0
  genCost _ := 10; noLoadCost _ := 0; startupCost _ := 0; shedCost := 100
  upDispatchCost _ := 15; downDispatchCost _ := 5
  daLoad _ _ := 10; rtLoad _ _ _ := 10
  maxGen _ := 100; minGen _ := 0; rampUp _ := 100; rampDown _ := 100
  rtVres _ _ ω := if ω = 0 then 20 else 0; vresCap _ := 20
  initGen _ := 0; initCommit _ := 0; prob := Optimization.uniformWeights (Fin 2)

/-- Day-ahead schedule dispatching `10` MW of conventional generation and `0` MW of VRES. -/
private noncomputable def solWitnessDA : DASchedule (Fin 1) (Fin 1) (Fin 1) 1 where
  daAngle _ _ := 0; daStartup _ _ := 0; genPower _ _ := 10; vresPower _ _ := 0; daCommit _ _ := 1

/-- Real-time recourse schedule: dispatches down `10` MW and curtails `10` MW in high-wind
scenario `0`, and serves all `10` MW of load without shedding in zero-wind scenario `1`. -/
private noncomputable def solWitnessRT (ω : Fin 2) :
    RTSchedule (Fin 1) (Fin 1) (Fin 1) 1 where
  rtAngle _ _ := 0; rtStartup _ _ := 0; loadShed _ _ := 0
  vresCurtail _ _ := if ω = 0 then 10 else 0
  upDispatch _ _ := 0; downDispatch _ _ := if ω = 0 then 10 else 0
  rtCommit _ _ := 1

/-- KKT dual multiplier for `solWitnessDA` under `W = 0`, with nodal price `\lambda^b = 10` and
VRES upper-bound dual `\overline{\lambda}^{\mathrm{W}} = 10`. -/
private noncomputable def solWitnessDual : DADual (Fin 1) (Fin 0) (Fin 1) (Fin 1) 1 where
  balance _ _ := 10; lineLower := 0; lineUpper := 0
  vresLower := 0; vresUpper _ _ := 10
  genLower := 0; genUpper := 0; commitLower := 0; commitUpper := 0
  startup1 := 0; startup2 _ _ := 1; rampDown := 0; rampUp := 0

private lemma solWitnessParams_isPhysicalMarket : IsPhysicalMarket solWitnessParams := by
  rw [isPhysicalMarket_iff]
  refine ⟨fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, Optimization.isProbWeights_uniformWeights (Fin 2)⟩
  all_goals intro _; (try intro _); (try intro _); simp only [solWitnessParams]
  all_goals (try split_ifs) <;> norm_num

private lemma solWitnessParams_hasNoArbitrageCosts : HasNoArbitrageCosts solWitnessParams := by
  rw [hasNoArbitrageCosts_iff]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals (try intro _); norm_num [solWitnessParams]

private lemma myopicBid_solWitnessParams (k : Fin 1) (t : Fin 1) :
    myopicBid solWitnessParams k t = 10 := by
  rw [myopicBid_apply, Optimization.scenarioExpectation_apply, Fin.sum_univ_two]
  simp only [solWitnessParams, Optimization.uniformWeights_apply, Fintype.card_fin, smul_eq_mul]
  norm_num

private lemma systemCost_solWitnessParams (x : DASchedule (Fin 1) (Fin 1) (Fin 1) 1)
    (y : Fin 2 → RTSchedule (Fin 1) (Fin 1) (Fin 1) 1) :
    systemCost solWitnessParams x y =
      (10 * x.genPower 0 0 + x.daStartup 0 0) +
        (1 / 2) * (15 * (y 0).upDispatch 0 0 - 5 * (y 0).downDispatch 0 0 +
          (y 0).rtStartup 0 0 + 100 * (y 0).loadShed 0 0) +
        (1 / 2) * (15 * (y 1).upDispatch 0 0 - 5 * (y 1).downDispatch 0 0 +
          (y 1).rtStartup 0 0 + 100 * (y 1).loadShed 0 0) := by
  rw [systemCost_apply, daCost_apply, Fin.sum_univ_two]
  simp only [rtCost_apply, Fin.sum_univ_one, solWitnessParams,
    Optimization.uniformWeights_apply, Fintype.card_fin]
  norm_num
  ring

private lemma solWitness_zeroVresWitness :
    IsZeroVresDualWitness solWitnessParams solWitnessDA solWitnessDual := by
  have hPrevC : ∀ i t, prevValue solWitnessParams.initCommit solWitnessDA.daCommit i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hPrevG : ∀ i t, prevValue solWitnessParams.initGen solWitnessDA.genPower i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨fun n t ↦ ?_, fun e ↦ Fin.elim0 e,
      fun _ _ ↦ by simp [solWitnessDA],
      fun _ _ ↦ by simp [solWitnessParams, solWitnessDA]; norm_num,
      fun _ _ ↦ by simp [solWitnessDA],
      fun i t ↦ by rw [hPrevC]; simp [solWitnessParams, solWitnessDA],
      fun _ _ ↦ by simp [solWitnessDA],
      fun i t ↦ by rw [hPrevC, hPrevG]; simp [solWitnessParams, solWitnessDA],
      fun i t ↦ by rw [hPrevG]; simp [solWitnessParams, solWitnessDA]; norm_num⟩
    fin_cases n
    simp [solWitnessParams, solWitnessDA, netOutflow_apply]
  · refine ⟨fun e ↦ Fin.elim0 e, fun e ↦ Fin.elim0 e, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals intros; simp [solWitnessDual]
  · refine ⟨fun i t ↦ ?_, fun i t ↦ ?_, fun i t ↦ ?_, fun k t ↦ ?_, fun n t ↦ ?_⟩
    · rw [nextValue_apply, nextValue_apply]
      simp [solWitnessParams, solWitnessDual]
    · simp [solWitnessDual]
    · rw [nextValue_apply, nextValue_apply]
      simp [solWitnessParams, solWitnessDual]
    · simp [solWitnessParams, solWitnessDual]
    · simp
  · rw [daCost_apply, dualObj_apply, Fin.sum_univ_one, Fin.sum_univ_one,
      Fin.sum_univ_one, Fin.sum_univ_one, Fin.sum_univ_one]
    simp [Finset.univ_eq_empty, solWitnessParams, solWitnessDA, solWitnessDual]

private lemma solWitness_twoStageEval :
    IsTwoStageEval solWitnessParams 0 solWitnessDA solWitnessRT := by
  have hDAOpt : IsDAOptimal solWitnessParams 0 solWitnessDA :=
    daStrongDuality_implies_optimal solWitness_zeroVresWitness.1
      solWitness_zeroVresWitness.2.1 solWitness_zeroVresWitness.2.2.1
      solWitness_zeroVresWitness.2.2.2
  refine ⟨hDAOpt, fun ω ↦ ?_⟩
  have hPrevCRT : ∀ i t,
      prevValue solWitnessParams.initCommit (solWitnessRT ω).rtCommit i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hPrevGRT : ∀ i t,
      prevValue solWitnessParams.initGen (rtTotalGen solWitnessDA (solWitnessRT ω)) i t = 0 :=
    fun i t ↦ by rw [prevValue_zero _ _ _ (by simp)]; rfl
  have hRTFeas : IsRTFeasible solWitnessParams solWitnessDA ω (solWitnessRT ω) := by
    refine ⟨fun n t ↦ ?_, fun _ _ ↦ ?_, fun e ↦ Fin.elim0 e,
      fun _ _ ↦ by simp [solWitnessParams, solWitnessDA, solWitnessRT],
      fun _ _ ↦ by
        simp only [solWitnessParams, solWitnessDA, solWitnessRT, rtTotalGen_apply]
        fin_cases ω <;> constructor <;> norm_num,
      fun i t ↦ by rw [hPrevCRT]; simp [solWitnessParams, solWitnessDA, solWitnessRT],
      fun i t ↦ by
        rw [hPrevCRT, hPrevGRT]
        simp only [solWitnessParams, solWitnessDA, solWitnessRT, rtTotalGen_apply]
        fin_cases ω <;> norm_num,
      fun i t ↦ by
        rw [hPrevGRT]
        simp only [solWitnessParams, solWitnessDA, solWitnessRT, rtTotalGen_apply]
        fin_cases ω <;> norm_num,
      fun _ _ ↦ by simp [solWitnessRT],
      fun _ _ ↦ by simp [solWitnessRT],
      fun _ _ ↦ by simp only [solWitnessRT]; fin_cases ω <;> norm_num,
      fun _ _ ↦ by simp only [solWitnessParams, solWitnessRT]; fin_cases ω <;> norm_num⟩
    · fin_cases n
      simp only [solWitnessParams, solWitnessDA, solWitnessRT, rtTotalGen_apply,
        netOutflow_apply, Fin.sum_univ_one]
      fin_cases ω <;> norm_num
    · simp only [solWitnessParams, solWitnessRT]
      fin_cases ω <;> norm_num
  refine ⟨hRTFeas, ?_⟩
  clear hPrevCRT hPrevGRT hRTFeas
  revert ω
  refine Fin.forall_fin_two.mpr ⟨fun y' hy' ↦ ?_, fun y' hy' ↦ ?_⟩
  · change rtCost solWitnessParams solWitnessDA (solWitnessRT 0) ≤
      rtCost solWitnessParams solWitnessDA y'
    have hGenLo := (hy'.gen_bounds 0 0).1
    rw [rtTotalGen_apply] at hGenLo
    simp only [solWitnessParams, solWitnessDA] at hGenLo
    have hUpNonneg := hy'.upDispatch_nonneg 0 0
    have hStartNonneg := hy'.rtStartup_nonneg 0 0
    have hShedNonneg := (hy'.shed_bounds 0 0).1
    rw [rtCost_apply, rtCost_apply]
    simp only [Fin.sum_univ_one, solWitnessParams, solWitnessDA, solWitnessRT, ↓reduceIte]
    linarith
  · change rtCost solWitnessParams solWitnessDA (solWitnessRT 1) ≤
      rtCost solWitnessParams solWitnessDA y'
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hCurtZero : y'.vresCurtail 0 0 = 0 := by
      have hB := hy'.curtail_bounds 0 0
      simp only [solWitnessParams, h10, ↓reduceIte] at hB
      linarith
    have hBal := hy'.sum_rtTotalGen_add_vres_eq_load 0
    simp only [Fin.sum_univ_one, solWitnessParams, h10, ↓reduceIte,
      rtTotalGen_apply, solWitnessDA, hCurtZero, sub_zero] at hBal
    have hUpNonneg := hy'.upDispatch_nonneg 0 0
    have hStartNonneg := hy'.rtStartup_nonneg 0 0
    have hShedNonneg := (hy'.shed_bounds 0 0).1
    rw [rtCost_apply, rtCost_apply]
    simp only [Fin.sum_univ_one, solWitnessParams, solWitnessDA, solWitnessRT, h10, ↓reduceIte]
    linarith

private lemma solWitness_cost :
    systemCost solWitnessParams solWitnessDA solWitnessRT = 75 := by
  rw [systemCost_solWitnessParams]
  simp [solWitnessDA, solWitnessRT]
  norm_num

private lemma solWitness_std_lower_bound
    {x : DASchedule (Fin 1) (Fin 1) (Fin 1) 1}
    {y : Fin 2 → RTSchedule (Fin 1) (Fin 1) (Fin 1) 1}
    (h : IsStDFeasible solWitnessParams x y) :
    75 ≤ systemCost solWitnessParams x y := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hg0 : 0 ≤ x.genPower 0 0 + (y 0).upDispatch 0 0 - (y 0).downDispatch 0 0 := by
    have hB := ((h.rt_feasible 0).gen_bounds 0 0).1
    rw [rtTotalGen_apply, solWitnessParams] at hB
    simpa using hB
  have hCurt1Zero : (y 1).vresCurtail 0 0 = 0 := by
    have hB := (h.rt_feasible 1).curtail_bounds 0 0
    simp only [solWitnessParams, h10, ↓reduceIte] at hB
    linarith
  have hBal1 := (h.rt_feasible 1).sum_rtTotalGen_add_vres_eq_load 0
  simp only [Fin.sum_univ_one, solWitnessParams, h10, ↓reduceIte,
    rtTotalGen_apply, hCurt1Zero, sub_zero] at hBal1
  rw [systemCost_solWitnessParams]
  linarith [h.da_feasible.startup_nonneg 0 0, (h.rt_feasible 0).rtStartup_nonneg 0 0,
    (h.rt_feasible 1).rtStartup_nonneg 0 0, (h.rt_feasible 0).upDispatch_nonneg 0 0,
    (h.rt_feasible 1).downDispatch_nonneg 0 0, ((h.rt_feasible 0).shed_bounds 0 0).1,
    ((h.rt_feasible 1).shed_bounds 0 0).1]

/-- **Joint intended-domain non-vacuity and exactness witness for Section IV**: on the physical
power system `solWitnessParams` (`\overline{W}_0 = 20 > 0`), with forecast upper bound
`\beta^{\mathrm{W}} = \mathrm{myopicUpperBound}\ P\ 1` (`\gamma = 1`) and zero-VRES dual upper
bound `\beta^{\lambda} = \mathrm{scaledDualUpperBound}\ \lambda^{(0)}\ 1` (`\xi = 1`),
`(0, solWitnessDA, solWitnessRT, solWitnessDual, 0)` simultaneously inhabits
`IsZeroVresDualWitness`, `IsTwoStageEval`, `IsBiDOptimal`, `IsBiDSOptimal`,
`IsBiDMcCormickOptimal`, and `IsStDOptimal`, achieving exact equality
`stdOptVal P = bidMcCormickOptVal P 0 βW 0 βLam = bidOptVal P = 75`. -/
theorem exists_solution_method_nonvacuity_witness :
    ∃ (P : MarketParams (Fin 1) (Fin 0) (Fin 1) (Fin 1) (Fin 2) 1)
      (W : Fin 1 → Fin 1 → ℝ)
      (xDA : DASchedule (Fin 1) (Fin 1) (Fin 1) 1)
      (y : Fin 2 → RTSchedule (Fin 1) (Fin 1) (Fin 1) 1)
      (lam : DADual (Fin 1) (Fin 0) (Fin 1) (Fin 1) 1)
      (z : Fin 1 → Fin 1 → ℝ),
      let βW := myopicUpperBound P 1
      let βLam := scaledDualUpperBound lam 1
      IsPhysicalMarket P ∧ HasNoArbitrageCosts P ∧
        0 < P.vresCap 0 ∧ 0 < lam.vresUpper 0 0 ∧
        IsZeroVresDualWitness P xDA lam ∧
        IsTwoStageEval P W xDA y ∧
        IsBiDOptimal P W xDA y ∧
        IsBiDSOptimal P W xDA y lam ∧
        IsBiDMcCormickOptimal P 0 βW 0 βLam W xDA y lam z ∧
        IsStDOptimal P xDA y ∧
        stdOptVal P = 75 ∧ bidMcCormickOptVal P 0 βW 0 βLam = 75 ∧ bidOptVal P = 75 := by
  let P := solWitnessParams
  let βW := myopicUpperBound P 1
  let βLam := scaledDualUpperBound solWitnessDual 1
  have hWBox : ∀ k t, (0 : Fin 1 → Fin 1 → ℝ) k t ≤ (0 : Fin 1 → Fin 1 → ℝ) k t ∧
      (0 : Fin 1 → Fin 1 → ℝ) k t ≤ βW k t := fun k t ↦ by
    refine ⟨le_rfl, ?_⟩
    dsimp only [βW, P]
    rw [myopicUpperBound_one, myopicBid_solWitnessParams]
    norm_num
  have hLamBox : ∀ k t, (0 : Fin 1 → Fin 1 → ℝ) k t ≤ solWitnessDual.vresUpper k t ∧
      solWitnessDual.vresUpper k t ≤ βLam k t := fun k t ↦ by
    refine ⟨solWitness_zeroVresWitness.2.1.vresUpper_nonneg k t, ?_⟩
    dsimp only [βLam]
    rw [scaledDualUpperBound_one]
  have hBiDSFeas : IsBiDSFeasible P 0 solWitnessDA solWitnessRT solWitnessDual :=
    ⟨fun k t ↦ ⟨le_rfl, by simp [P, solWitnessParams]⟩,
      solWitness_zeroVresWitness.1,
      fun ω ↦ (solWitness_twoStageEval.2 ω).feasible,
      solWitness_zeroVresWitness.2.1,
      solWitness_zeroVresWitness.2.2.1,
      solWitness_zeroVresWitness.2.2.2⟩
  have hMccFeas : IsBiDMcCormickFeasible P 0 βW 0 βLam 0 solWitnessDA solWitnessRT
      solWitnessDual 0 := by
    have hEmb := hBiDSFeas.to_isBiDMcCormickFeasible hWBox hLamBox
    have hZero : (fun k t ↦ solWitnessDual.vresUpper k t * (0 : Fin 1 → Fin 1 → ℝ) k t) = 0 := by
      ext k t; simp
    rwa [hZero] at hEmb
  have hStDOpt : IsStDOptimal P solWitnessDA solWitnessRT :=
    ⟨hBiDSFeas.to_isBiDFeasible.to_isStDFeasible, isMinOn_iff.mpr fun ⟨_, _⟩ hz ↦ by
      change systemCost P solWitnessDA solWitnessRT ≤ systemCost P _ _
      rw [solWitness_cost]
      exact solWitness_std_lower_bound hz⟩
  have hMccOpt : IsBiDMcCormickOptimal P 0 βW 0 βLam 0 solWitnessDA solWitnessRT
      solWitnessDual 0 :=
    ⟨hMccFeas, isMinOn_iff.mpr fun ⟨_, _, _, _, _⟩ hz ↦ by
      change systemCost P solWitnessDA solWitnessRT ≤ systemCost P _ _
      rw [solWitness_cost]
      exact solWitness_std_lower_bound
        (hz.to_isStDFeasible fun k t ↦ myopicUpperBound_le_cap P
          solWitnessParams_isPhysicalMarket le_rfl k t)⟩
  have hBiDSOpt : IsBiDSOptimal P 0 solWitnessDA solWitnessRT solWitnessDual :=
    ⟨hBiDSFeas, isMinOn_iff.mpr fun ⟨_, _, _, _⟩ hz ↦ by
      change systemCost P solWitnessDA solWitnessRT ≤ systemCost P _ _
      rw [solWitness_cost]
      exact solWitness_std_lower_bound hz.to_isBiDFeasible.to_isStDFeasible⟩
  have hBiDOpt : IsBiDOptimal P 0 solWitnessDA solWitnessRT := hBiDSOpt.to_isBiDOptimal
  refine ⟨P, 0, solWitnessDA, solWitnessRT, solWitnessDual, 0,
    solWitnessParams_isPhysicalMarket, solWitnessParams_hasNoArbitrageCosts,
    by norm_num [P, solWitnessParams], by norm_num [solWitnessDual],
    solWitness_zeroVresWitness, solWitness_twoStageEval,
    hBiDOpt, hBiDSOpt, hMccOpt, hStDOpt,
    (hStDOpt.systemCost_eq_stdOptVal).symm.trans solWitness_cost,
    (hMccOpt.systemCost_eq_bidMcCormickOptVal).symm.trans solWitness_cost,
    (hBiDOpt.systemCost_eq_bidOptVal).symm.trans solWitness_cost⟩

end NonVacuityWitness

end TwoStageEvaluationAndWitness

end Papers.arxiv_2312_03868
