module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bertrand Ottino-Loffler, Gabriel Victora,
   "On Possible Indicators of Negative Selection in Germinal Centers", arXiv:2312.05785 (v1),
   https://arxiv.org/abs/2312.05785. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_05785.IntegrationLemmas
public import Papers.arxiv_2312_05785.MomentSystem
public import Papers.arxiv_2312_05785.SelectionModel

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Recursive Solution of the Hierarchical Mutation-Count Moment ODEs

Formalizes the exact polynomial-exponential recursion for the auxiliary and total mutation moments
`(\mathcal{S}_k(t), \mathcal{M}_k(t))` from Section V and Appendix D of Ottino-Loffler and
Victora, *On Possible Indicators of Negative Selection in Germinal Centers* (`arXiv:2312.05785v1`),
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
- Recursive polynomial and exponential-damping coefficients `coeffDS`, `coeffCS`, `coeffQS`,
  `coeffPS`, `coeffDM`, `coeffCM`, `coeffQM`, `coeffPM` (`\eqref{eq_dSk}`–`\eqref{eq_pM0}`),
- Exact polynomial-exponential solutions `momentS` and `momentM` (`\eqref{eq_Sgeneral}`,
  `\eqref{eq_Mgeneral}`), base cases `k = 0` and `k = 1`, initial values, ODE verification
  (`hasDerivAt_momentS_and_momentM`), and global uniqueness (`momentTotal_momentAux_eq_of_ode`),
- Closed-form diagonal leading coefficients `q_a^{Sa} = \tau \mu^a` and `q_a^{Ma} = \mu^a`
  (`\eqref{eq_qSa_final}`, `\eqref{eq_qMa_final}`) and subleading coefficients `q_{a-1}^{Sa}` and
  `q_{a-1}^{Ma}` (`\eqref{eq_qMa-1_final}`).
-/

namespace Papers.arxiv_2312_05785

public section

noncomputable section

/-! ## Appendix D: Recursive Polynomial-Exponential Moment Coefficients -/

mutual
/-- Polynomial forcing coefficient `d_k^{Sa}` in `\partial_t \mathcal{S}_a` (`\eqref{eq_dSk}`). -/
@[expose] def coeffDS (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | a + 1, k =>
    ∑ w ∈ (Finset.Icc k a).attach,
      (Nat.choose (a + 1) w.1 : ℝ) *
        (coeffSM p * coeffQM p thetaS thetaM w.1 k + coeffSS p * coeffQS p thetaS thetaM w.1 k)
termination_by a _ => (a, 0)
decreasing_by
  all_goals
    simp_wf
    have := (Finset.mem_Icc.mp ‹↥(Finset.Icc _ _)›.2).2
    omega

/-- Damped forcing coefficient `c_k^{Sa}` in `\partial_t \mathcal{S}_a` (`\eqref{eq_cSk}`). -/
@[expose] def coeffCS (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | a + 1, k =>
    ((a + 1 : ℕ) : ℝ) * coeffSM p * coeffPM p thetaS thetaM a k +
      coeffSM p * ∑ w ∈ (Finset.Ico k (a - 1)).attach,
        (Nat.choose (a + 1) (w.1 + 1) : ℝ) * coeffPM p thetaS thetaM (w.1 + 1) k +
      coeffSS p * ∑ w ∈ (Finset.Ico k (a - 1)).attach,
        (Nat.choose (a + 1) (w.1 + 2) : ℝ) * coeffPS p thetaS thetaM (w.1 + 2) k
termination_by a _ => (a, 0)
decreasing_by
  all_goals
    simp_wf
    try have := (Finset.mem_Ico.mp ‹↥(Finset.Ico _ _)›.2).2
    omega

/-- Polynomial coefficient `q_k^{Sa}` of `t^k` in `\mathcal{S}_a(t)`
(`\eqref{eq_qSk}`, `\eqref{eq_qS0}`). -/
@[expose] def coeffQS (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then tau p else 0
  | a + 1, k =>
    if k = 0 then
      thetaS (a + 1) +
        ∑ w ∈ Finset.range a,
          ((Nat.factorial w : ℝ) / tau p ^ (w + 1)) * coeffCS p thetaS thetaM (a + 1) w
    else
      coeffDS p thetaS thetaM (a + 1) (k - 1) / (k : ℝ)
termination_by a _ => (a, 1)

/-- Exponentially damped coefficient `p_k^{Sa}` of `t^k e^{-\tau t}` in `\mathcal{S}_a(t)`
(`\eqref{eq_pSk}`). -/
@[expose] def coeffPS (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | a + 1, k =>
    -∑ w ∈ Finset.Ico k a,
      coeffCS p thetaS thetaM (a + 1) w *
        ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau p ^ (w - k + 1))
termination_by a _ => (a, 1)

/-- Polynomial forcing coefficient `d_k^{Ma}` in `\partial_t \mathcal{M}_a + \tau \mathcal{M}_a`
(`\eqref{eq_dMk}`). -/
@[expose] def coeffDM (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | a + 1, k =>
    coeffQS p thetaS thetaM (a + 1) k +
      ∑ w ∈ (Finset.Icc k a).attach,
        (Nat.choose (a + 1) w.1 : ℝ) *
          (coeffMM p * coeffQM p thetaS thetaM w.1 k + coeffMS p * coeffQS p thetaS thetaM w.1 k)
termination_by a _ => (a, 2)
decreasing_by
  all_goals
    simp_wf
    try have := (Finset.mem_Icc.mp ‹↥(Finset.Icc _ _)›.2).2
    omega

/-- Damped forcing coefficient `c_k^{Ma}` in `\partial_t \mathcal{M}_a + \tau \mathcal{M}_a`
(`\eqref{eq_cMk}`). -/
@[expose] def coeffCM (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | a + 1, k =>
    coeffPS p thetaS thetaM (a + 1) k +
      coeffMM p * ((a + 1 : ℕ) : ℝ) * coeffPM p thetaS thetaM a k +
      ∑ w ∈ (Finset.Ico k (a - 1)).attach,
        ((Nat.choose (a + 1) (w.1 + 1) : ℝ) * coeffPM p thetaS thetaM (w.1 + 1) k * coeffMM p +
          (Nat.choose (a + 1) (w.1 + 2) : ℝ) * coeffPS p thetaS thetaM (w.1 + 2) k * coeffMS p)
termination_by a _ => (a, 2)
decreasing_by
  all_goals
    simp_wf
    try have := (Finset.mem_Ico.mp ‹↥(Finset.Ico _ _)›.2).2
    omega

/-- Polynomial coefficient `q_k^{Ma}` of `t^k` in `\mathcal{M}_a(t)` (`\eqref{eq_qMk}`). -/
@[expose] def coeffQM (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, k => if k = 0 then 1 else 0
  | a + 1, k => dampedPolyCoeff (coeffDM p thetaS thetaM (a + 1)) (a + 1) (tau p) k
termination_by a _ => (a, 3)

/-- Exponentially damped coefficient `p_k^{Ma}` of `t^k e^{-\tau t}` in `\mathcal{M}_a(t)`
(`\eqref{eq_pMk}`, `\eqref{eq_pM0}`). -/
@[expose] def coeffPM (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | a + 1, k =>
    if k = 0 then
      thetaM (a + 1) - coeffQM p thetaS thetaM (a + 1) 0
    else
      coeffCM p thetaS thetaM (a + 1) (k - 1) / (k : ℝ)
termination_by a _ => (a, 4)
end

@[simp]
theorem coeffDS_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffDS p thetaS thetaM 0 k = 0 := by simp [coeffDS]

theorem coeffDS_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffDS p thetaS thetaM (a + 1) k =
      ∑ w ∈ Finset.Icc k a,
        (Nat.choose (a + 1) w : ℝ) *
          (coeffSM p * coeffQM p thetaS thetaM w k + coeffSS p * coeffQS p thetaS thetaM w k) := by
  rw [coeffDS]
  exact Finset.sum_attach (Finset.Icc k a) (fun w =>
    (Nat.choose (a + 1) w : ℝ) *
      (coeffSM p * coeffQM p thetaS thetaM w k + coeffSS p * coeffQS p thetaS thetaM w k))

@[grind =]
theorem coeffDS_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffDS p thetaS thetaM a k =
      match a with
      | 0 => 0
      | a + 1 =>
        ∑ w ∈ Finset.Icc k a,
          (Nat.choose (a + 1) w : ℝ) *
            (coeffSM p * coeffQM p thetaS thetaM w k +
              coeffSS p * coeffQS p thetaS thetaM w k) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [coeffDS]
    exact Finset.sum_attach (Finset.Icc k a) (fun w =>
      (Nat.choose (a + 1) w : ℝ) *
        (coeffSM p * coeffQM p thetaS thetaM w k + coeffSS p * coeffQS p thetaS thetaM w k))

@[simp]
theorem coeffCS_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffCS p thetaS thetaM 0 k = 0 := by simp [coeffCS]

theorem coeffCS_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffCS p thetaS thetaM (a + 1) k =
      ((a + 1 : ℕ) : ℝ) * coeffSM p * coeffPM p thetaS thetaM a k +
        coeffSM p * ∑ w ∈ Finset.Ico k (a - 1),
          (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k +
        coeffSS p * ∑ w ∈ Finset.Ico k (a - 1),
          (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k := by
  rw [coeffCS,
    Finset.sum_attach (Finset.Ico k (a - 1))
      (fun w => (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k),
    Finset.sum_attach (Finset.Ico k (a - 1))
      (fun w => (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k)]

@[grind =]
theorem coeffCS_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffCS p thetaS thetaM a k =
      match a with
      | 0 => 0
      | a + 1 =>
        ((a + 1 : ℕ) : ℝ) * coeffSM p * coeffPM p thetaS thetaM a k +
          coeffSM p * ∑ w ∈ Finset.Ico k (a - 1),
            (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k +
          coeffSS p * ∑ w ∈ Finset.Ico k (a - 1),
            (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k := by
  cases a with
  | zero => simp
  | succ a =>
    rw [coeffCS,
      Finset.sum_attach (Finset.Ico k (a - 1))
        (fun w => (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k),
      Finset.sum_attach (Finset.Ico k (a - 1))
        (fun w => (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k)]

@[simp]
theorem coeffQS_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffQS p thetaS thetaM 0 k = if k = 0 then tau p else 0 := by simp [coeffQS]

theorem coeffQS_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffQS p thetaS thetaM (a + 1) k =
      if k = 0 then
        thetaS (a + 1) +
          ∑ w ∈ Finset.range a,
            ((Nat.factorial w : ℝ) / tau p ^ (w + 1)) * coeffCS p thetaS thetaM (a + 1) w
      else
        coeffDS p thetaS thetaM (a + 1) (k - 1) / (k : ℝ) := by
  simp [coeffQS]

@[grind =]
theorem coeffQS_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffQS p thetaS thetaM a k =
      match a with
      | 0 => if k = 0 then tau p else 0
      | a + 1 =>
        if k = 0 then
          thetaS (a + 1) +
            ∑ w ∈ Finset.range a,
              ((Nat.factorial w : ℝ) / tau p ^ (w + 1)) * coeffCS p thetaS thetaM (a + 1) w
        else
          coeffDS p thetaS thetaM (a + 1) (k - 1) / (k : ℝ) := by
  cases a <;> simp [coeffQS]

@[simp]
theorem coeffPS_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffPS p thetaS thetaM 0 k = 0 := by simp [coeffPS]

theorem coeffPS_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffPS p thetaS thetaM (a + 1) k =
      -∑ w ∈ Finset.Ico k a,
        coeffCS p thetaS thetaM (a + 1) w *
          ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau p ^ (w - k + 1)) := by
  simp [coeffPS]

@[grind =]
theorem coeffPS_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffPS p thetaS thetaM a k =
      match a with
      | 0 => 0
      | a + 1 =>
        -∑ w ∈ Finset.Ico k a,
          coeffCS p thetaS thetaM (a + 1) w *
            ((Nat.factorial w : ℝ) / (Nat.factorial k : ℝ)) * (1 / tau p ^ (w - k + 1)) := by
  cases a <;> simp [coeffPS]

@[simp]
theorem coeffDM_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffDM p thetaS thetaM 0 k = 0 := by simp [coeffDM]

theorem coeffDM_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffDM p thetaS thetaM (a + 1) k =
      coeffQS p thetaS thetaM (a + 1) k +
        ∑ w ∈ Finset.Icc k a,
          (Nat.choose (a + 1) w : ℝ) *
            (coeffMM p * coeffQM p thetaS thetaM w k +
              coeffMS p * coeffQS p thetaS thetaM w k) := by
  rw [coeffDM, Finset.sum_attach (Finset.Icc k a) (fun w =>
    (Nat.choose (a + 1) w : ℝ) *
      (coeffMM p * coeffQM p thetaS thetaM w k + coeffMS p * coeffQS p thetaS thetaM w k))]

@[grind =]
theorem coeffDM_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffDM p thetaS thetaM a k =
      match a with
      | 0 => 0
      | a + 1 =>
        coeffQS p thetaS thetaM (a + 1) k +
          ∑ w ∈ Finset.Icc k a,
            (Nat.choose (a + 1) w : ℝ) *
              (coeffMM p * coeffQM p thetaS thetaM w k +
                coeffMS p * coeffQS p thetaS thetaM w k) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [coeffDM, Finset.sum_attach (Finset.Icc k a) (fun w =>
      (Nat.choose (a + 1) w : ℝ) *
        (coeffMM p * coeffQM p thetaS thetaM w k +
          coeffMS p * coeffQS p thetaS thetaM w k))]

@[simp]
theorem coeffCM_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffCM p thetaS thetaM 0 k = 0 := by simp [coeffCM]

theorem coeffCM_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffCM p thetaS thetaM (a + 1) k =
      coeffPS p thetaS thetaM (a + 1) k +
        coeffMM p * ((a + 1 : ℕ) : ℝ) * coeffPM p thetaS thetaM a k +
        ∑ w ∈ Finset.Ico k (a - 1),
          ((Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k * coeffMM p +
            (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k * coeffMS p) := by
  rw [coeffCM, Finset.sum_attach (Finset.Ico k (a - 1)) (fun w =>
    (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k * coeffMM p +
      (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k * coeffMS p)]

@[grind =]
theorem coeffCM_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffCM p thetaS thetaM a k =
      match a with
      | 0 => 0
      | a + 1 =>
        coeffPS p thetaS thetaM (a + 1) k +
          coeffMM p * ((a + 1 : ℕ) : ℝ) * coeffPM p thetaS thetaM a k +
          ∑ w ∈ Finset.Ico k (a - 1),
            ((Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k * coeffMM p +
              (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k *
                coeffMS p) := by
  cases a with
  | zero => simp
  | succ a =>
    rw [coeffCM, Finset.sum_attach (Finset.Ico k (a - 1)) (fun w =>
      (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) k * coeffMM p +
        (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) k * coeffMS p)]

@[simp]
theorem coeffQM_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffQM p thetaS thetaM 0 k = if k = 0 then 1 else 0 := by simp [coeffQM]

theorem coeffQM_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffQM p thetaS thetaM (a + 1) k =
      dampedPolyCoeff (coeffDM p thetaS thetaM (a + 1)) (a + 1) (tau p) k := by
  simp [coeffQM]

@[grind =]
theorem coeffQM_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffQM p thetaS thetaM a k =
      match a with
      | 0 => if k = 0 then 1 else 0
      | a + 1 => dampedPolyCoeff (coeffDM p thetaS thetaM (a + 1)) (a + 1) (tau p) k := by
  cases a <;> simp [coeffQM]

@[simp]
theorem coeffPM_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    coeffPM p thetaS thetaM 0 k = 0 := by simp [coeffPM]

theorem coeffPM_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffPM p thetaS thetaM (a + 1) k =
      if k = 0 then
        thetaM (a + 1) - coeffQM p thetaS thetaM (a + 1) 0
      else
        coeffCM p thetaS thetaM (a + 1) (k - 1) / (k : ℝ) := by
  simp [coeffPM]

@[grind =]
theorem coeffPM_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a k : ℕ) :
    coeffPM p thetaS thetaM a k =
      match a with
      | 0 => 0
      | a + 1 =>
        if k = 0 then
          thetaM (a + 1) - coeffQM p thetaS thetaM (a + 1) 0
        else
          coeffCM p thetaS thetaM (a + 1) (k - 1) / (k : ℝ) := by
  cases a <;> simp [coeffPM]

/-! ### Degree Bounds and Closed-Form Solutions `momentS`, `momentM` -/

/-- `q_k^{Sa} = 0` for `k > a`. -/
theorem coeffQS_eq_zero_of_lt (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a k : ℕ} (hk : a < k) : coeffQS p thetaS thetaM a k = 0 := by
  cases a with
  | zero =>
    simp [Nat.ne_of_gt hk]
  | succ a =>
    have hk0 : k ≠ 0 := by omega
    have hIcc : Finset.Icc (k - 1) a = ∅ := Finset.Icc_eq_empty (by omega)
    rw [coeffQS_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), coeffDS_succ, hIcc]
    simp

/-- `p_k^{Sa} = 0` for `k ≥ a - 1`. -/
theorem coeffPS_eq_zero_of_sub_one_le (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a k : ℕ} (hk : a - 1 ≤ k) : coeffPS p thetaS thetaM a k = 0 := by
  cases a with
  | zero =>
    simp
  | succ a =>
    have hIco : Finset.Ico k a = ∅ := Finset.Ico_eq_empty (by omega)
    rw [coeffPS_succ, hIco]
    simp

/-- `q_k^{Ma} = 0` for `k > a`. -/
theorem coeffQM_eq_zero_of_lt (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a k : ℕ} (hk : a < k) : coeffQM p thetaS thetaM a k = 0 := by
  cases a with
  | zero =>
    simp [Nat.ne_of_gt hk]
  | succ a =>
    have hIcc : Finset.Icc k (a + 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [coeffQM_succ, dampedPolyCoeff_apply, hIcc]
    simp

/-- `p_k^{Ma} = 0` for `k ≥ a`. -/
theorem coeffPM_eq_zero_of_le (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a k : ℕ} (hk : a ≤ k) : coeffPM p thetaS thetaM a k = 0 := by
  induction a generalizing k with
  | zero =>
    simp
  | succ a ih =>
    have hk0 : k ≠ 0 := by omega
    have hIco : Finset.Ico (k - 1) (a - 1) = ∅ := Finset.Ico_eq_empty (by omega)
    rw [coeffPM_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h hk0), coeffCM_succ,
      coeffPS_eq_zero_of_sub_one_le p thetaS thetaM (show a + 1 - 1 ≤ k - 1 by omega),
      ih (show a ≤ k - 1 by omega), hIco]
    simp

private lemma coeffQS_succ_eq_purePolyCoeff (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a k : ℕ) :
    coeffQS p thetaS thetaM (a + 1) k =
      purePolyCoeff (coeffDS p thetaS thetaM (a + 1)) (coeffCS p thetaS thetaM (a + 1))
        (a - 1) (tau p) (thetaS (a + 1)) k := by
  rw [purePolyCoeff_apply, coeffQS_succ]
  split_ifs with hk0
  · rw [pureExpCoeff_apply, Nat.factorial_zero, Nat.cast_one]
    simp only [Nat.sub_zero, sub_neg_eq_add, add_right_inj]
    cases a with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, Finset.Icc_self,
        Finset.sum_singleton]
      rw [coeffCS_succ]
      simp
    | succ a =>
      have hIcc : Finset.Icc 0 (a + 1 - 1) = Finset.range (a + 1) := by
        ext w
        simp
      rw [hIcc]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      ring
  · rfl

private lemma coeffPS_succ_eq_pureExpCoeff (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a k : ℕ) :
    coeffPS p thetaS thetaM (a + 1) k =
      pureExpCoeff (coeffCS p thetaS thetaM (a + 1)) (a - 1) (tau p) k := by
  rw [pureExpCoeff_apply, coeffPS_succ]
  cases a with
  | zero =>
    have hIco : Finset.Ico k 0 = ∅ := Finset.Ico_eq_empty (by omega)
    rw [hIco, Finset.sum_empty, neg_zero]
    symm
    rw [neg_eq_zero]
    refine Finset.sum_eq_zero fun w _ ↦ ?_
    rw [coeffCS_succ]
    simp
  | succ a =>
    have hsub : a + 1 - 1 = a := rfl
    have hIco : Finset.Ico k (a + 1) = Finset.Icc k a := Finset.Ico_succ_right_eq_Icc k a
    rw [hsub, hIco]

/-- Closed-form auxiliary mutation moment `\mathcal{S}_k(t)` (`\eqref{eq_Sgeneral}`,
line 1068). -/
@[expose] def momentS (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ w ∈ Finset.range (k + 1), coeffQS p thetaS thetaM k w * t ^ w +
    ∑ w ∈ Finset.range (k - 1),
      coeffPS p thetaS thetaM k w * t ^ w * Real.exp (-tau p * t)

/-- Closed-form total mutation moment `\mathcal{M}_k(t)` (`\eqref{eq_Mgeneral}`,
line 1072). -/
@[expose] def momentM (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) : ℝ :=
  ∑ w ∈ Finset.range (k + 1), coeffQM p thetaS thetaM k w * t ^ w +
    ∑ w ∈ Finset.range k,
      coeffPM p thetaS thetaM k w * t ^ w * Real.exp (-tau p * t)

theorem momentS_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    momentS p thetaS thetaM k = fun t ↦
      ∑ w ∈ Finset.range (k + 1), coeffQS p thetaS thetaM k w * t ^ w +
        ∑ w ∈ Finset.range (k - 1),
          coeffPS p thetaS thetaM k w * t ^ w * Real.exp (-tau p * t) :=
  rfl

@[grind =]
theorem momentS_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    momentS p thetaS thetaM k t =
      ∑ w ∈ Finset.range (k + 1), coeffQS p thetaS thetaM k w * t ^ w +
        ∑ w ∈ Finset.range (k - 1),
          coeffPS p thetaS thetaM k w * t ^ w * Real.exp (-tau p * t) :=
  rfl

theorem momentM_def (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) :
    momentM p thetaS thetaM k = fun t ↦
      ∑ w ∈ Finset.range (k + 1), coeffQM p thetaS thetaM k w * t ^ w +
        ∑ w ∈ Finset.range k,
          coeffPM p thetaS thetaM k w * t ^ w * Real.exp (-tau p * t) :=
  rfl

@[grind =]
theorem momentM_apply (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    momentM p thetaS thetaM k t =
      ∑ w ∈ Finset.range (k + 1), coeffQM p thetaS thetaM k w * t ^ w +
        ∑ w ∈ Finset.range k,
          coeffPM p thetaS thetaM k w * t ^ w * Real.exp (-tau p * t) :=
  rfl

private lemma momentS_succ_eq_polyExpAnsatz (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a : ℕ) (t : ℝ) :
    momentS p thetaS thetaM (a + 1) t =
      polyExpAnsatz
        (purePolyCoeff (coeffDS p thetaS thetaM (a + 1)) (coeffCS p thetaS thetaM (a + 1))
          (a - 1) (tau p) (thetaS (a + 1)))
        (pureExpCoeff (coeffCS p thetaS thetaM (a + 1)) (a - 1) (tau p))
        (a + 1) (a - 1) (tau p) t := by
  rw [momentS_apply, polyExpAnsatz_apply]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeffQS_succ_eq_purePolyCoeff]
  · cases a with
    | zero =>
      simp only [Nat.add_sub_cancel, zero_tsub, Finset.range_zero, Finset.sum_empty]
      rw [Finset.sum_range_one, pureExpCoeff_apply, Finset.Icc_self, Finset.sum_singleton,
        coeffCS_succ]
      simp
    | succ a =>
      have hsub : a + 1 + 1 - 1 = a + 1 := rfl
      have hsucc : a + 1 - 1 + 1 = a + 1 := rfl
      rw [hsub, hsucc]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [coeffPS_succ_eq_pureExpCoeff]

private lemma momentM_succ_eq_polyExpAnsatz (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    (a : ℕ) (t : ℝ) :
    momentM p thetaS thetaM (a + 1) t =
      polyExpAnsatz
        (dampedPolyCoeff (coeffDM p thetaS thetaM (a + 1)) (a + 1) (tau p))
        (dampedExpCoeff (coeffDM p thetaS thetaM (a + 1)) (coeffCM p thetaS thetaM (a + 1))
          (a + 1) (tau p) (thetaM (a + 1)))
        (a + 1) (a - 1 + 1) (tau p) t := by
  rw [momentM_apply, polyExpAnsatz_apply]
  congr 1
  · refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [coeffQM_succ]
  · have h1 : ∀ w, coeffPM p thetaS thetaM (a + 1) w =
        dampedExpCoeff (coeffDM p thetaS thetaM (a + 1)) (coeffCM p thetaS thetaM (a + 1))
          (a + 1) (tau p) (thetaM (a + 1)) w := by
      intro w
      rw [coeffPM_succ, coeffQM_succ, dampedExpCoeff_apply]
    simp only [h1]
    cases a with
    | zero =>
      rw [Finset.sum_range_succ (n := 1), dampedExpCoeff_succ]
      have hcm : coeffCM p thetaS thetaM 1 0 = 0 := by
        rw [coeffCM_succ, coeffPS_succ]
        simp
      rw [hcm]
      simp
    | succ a =>
      have hsucc : a + 1 - 1 + 1 + 1 = a + 1 + 1 := rfl
      rw [hsucc]

/-! ### Base Cases, Initial Values, ODE Verification, and Uniqueness -/

/-- Zeroth auxiliary moment `\mathcal{S}_0(t) = \tau` (Section V, line 536). -/
@[simp]
theorem momentS_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    momentS p thetaS thetaM 0 t = tau p := by
  simp [momentS_apply]

/-- Zeroth total moment `\mathcal{M}_0(t) = 1` (Section V, line 536). -/
@[simp]
theorem momentM_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    momentM p thetaS thetaM 0 t = 1 := by
  simp [momentM_apply]

/-- First auxiliary moment `\mathcal{S}_1(t)` coincides with `solS1` (Section V, line 538). -/
theorem momentS_one_eq_solS1 (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    momentS p thetaS thetaM 1 t = solS1 (tau p) (mu p) (thetaS 1) t := by
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  have hch : (Nat.choose 1 0 : ℝ) = 1 := by norm_num
  rw [momentS_apply, solS1_apply, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [Nat.sub_self, Finset.range_zero, Finset.sum_empty, add_zero, pow_zero, mul_one,
    pow_one]
  rw [coeffQS_succ, coeffQS_succ, coeffDS_succ]
  simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty, add_zero, one_ne_zero,
    Finset.Icc_self, Finset.sum_singleton, mu_def]
  rw [coeffQM_zero, coeffQS_zero]
  simp only [↓reduceIte, mul_one, hch]
  field_simp [htau]
  ring

private lemma forcing_poly_eq (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (α β : ℝ)
    (a : ℕ) (t : ℝ) :
    α * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range (w + 1), coeffQM p thetaS thetaM w j * t ^ j) +
      β * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range (w + 1), coeffQS p thetaS thetaM w j * t ^ j) =
    ∑ j ∈ Finset.range (a + 1),
      (∑ w ∈ Finset.Icc j a, (Nat.choose (a + 1) w : ℝ) *
        (α * coeffQM p thetaS thetaM w j + β * coeffQS p thetaS thetaM w j)) * t ^ j := by
  have hM :
      ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range (w + 1), coeffQM p thetaS thetaM w j * t ^ j) =
      ∑ j ∈ Finset.range (a + 1),
        (∑ w ∈ Finset.Icc j a,
          (Nat.choose (a + 1) w : ℝ) * coeffQM p thetaS thetaM w j) * t ^ j := by
    simp_rw [Finset.mul_sum]
    rw [sum_swap_le a]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  have hS :
      ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range (w + 1), coeffQS p thetaS thetaM w j * t ^ j) =
      ∑ j ∈ Finset.range (a + 1),
        (∑ w ∈ Finset.Icc j a,
          (Nat.choose (a + 1) w : ℝ) * coeffQS p thetaS thetaM w j) * t ^ j := by
    simp_rw [Finset.mul_sum]
    rw [sum_swap_le a]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hM, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hfac :
      α * ((∑ w ∈ Finset.Icc j a, (Nat.choose (a + 1) w : ℝ) * coeffQM p thetaS thetaM w j) *
          t ^ j) +
        β * ((∑ w ∈ Finset.Icc j a, (Nat.choose (a + 1) w : ℝ) * coeffQS p thetaS thetaM w j) *
          t ^ j) =
      (α * ∑ w ∈ Finset.Icc j a, (Nat.choose (a + 1) w : ℝ) * coeffQM p thetaS thetaM w j +
        β * ∑ w ∈ Finset.Icc j a, (Nat.choose (a + 1) w : ℝ) * coeffQS p thetaS thetaM w j) *
        t ^ j := by
    ring
  rw [hfac, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun w _ ↦ by ring

private lemma forcing_exp_eq (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (α β : ℝ)
    (a : ℕ) (t : ℝ) :
    α * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range w, coeffPM p thetaS thetaM w j * t ^ j * Real.exp (-tau p * t)) +
      β * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range (w - 1),
          coeffPS p thetaS thetaM w j * t ^ j * Real.exp (-tau p * t)) =
    ∑ j ∈ Finset.range a,
      (((a + 1 : ℕ) : ℝ) * α * coeffPM p thetaS thetaM a j +
        α * ∑ w ∈ Finset.Ico j (a - 1),
          (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) j +
        β * ∑ w ∈ Finset.Ico j (a - 1),
          (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) j) *
        t ^ j * Real.exp (-tau p * t) := by
  have hM :
      ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range w, coeffPM p thetaS thetaM w j * t ^ j * Real.exp (-tau p * t)) =
      ∑ j ∈ Finset.range a,
        (((a + 1 : ℕ) : ℝ) * coeffPM p thetaS thetaM a j +
          ∑ w ∈ Finset.Ico j (a - 1),
            (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) j) *
          t ^ j * Real.exp (-tau p * t) := by
    simp_rw [Finset.mul_sum]
    rw [sum_swap_lt_one a]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hja : j < a := Finset.mem_range.mp hj
    have hIcc : Finset.Icc j (a - 1) = insert (a - 1) (Finset.Ico j (a - 1)) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ico]
      omega
    have hnot_mem : a - 1 ∉ Finset.Ico j (a - 1) := by simp
    have ha_sub1 : a - 1 + 1 = a := by omega
    rw [hIcc, Finset.sum_insert hnot_mem, ha_sub1, Nat.choose_succ_self_right, add_mul, add_mul]
    congr 1
    · ring
    · rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun w _ ↦ by ring
  have hS :
      ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        (∑ j ∈ Finset.range (w - 1),
          coeffPS p thetaS thetaM w j * t ^ j * Real.exp (-tau p * t)) =
      ∑ j ∈ Finset.range a,
        (∑ w ∈ Finset.Ico j (a - 1),
          (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) j) *
          t ^ j * Real.exp (-tau p * t) := by
    simp_rw [Finset.mul_sum]
    rw [sum_swap_lt_two a]
    cases a with
    | zero =>
      simp
    | succ a =>
      cases a with
      | zero =>
        simp
      | succ a =>
        have hsub1 : a + 1 + 1 - 1 = a + 1 := rfl
        have hsub2 : a + 1 + 1 - 2 = a := rfl
        rw [hsub1, hsub2,
          Finset.sum_range_succ
            (fun j ↦
              (∑ w ∈ Finset.Ico j (a + 1),
                (Nat.choose (a + 1 + 1 + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) j) *
                t ^ j * Real.exp (-tau p * t))
            (a + 1),
          Finset.Ico_self, Finset.sum_empty, zero_mul, zero_mul, add_zero]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.Ico_succ_right_eq_Icc, Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun w _ ↦ by ring
  rw [hM, hS, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma forcing_S_eq (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) (t : ℝ) :
    coeffSM p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        momentM p thetaS thetaM w t +
      coeffSS p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        momentS p thetaS thetaM w t =
    ∑ j ∈ Finset.range (a + 1), coeffDS p thetaS thetaM (a + 1) j * t ^ j +
      ∑ j ∈ Finset.range (a - 1 + 1),
        coeffCS p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) := by
  have hpoly := forcing_poly_eq p thetaS thetaM (coeffSM p) (coeffSS p) a t
  have hexp := forcing_exp_eq p thetaS thetaM (coeffSM p) (coeffSS p) a t
  have hexp_range :
      ∑ j ∈ Finset.range a,
        coeffCS p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) =
      ∑ j ∈ Finset.range (a - 1 + 1),
        coeffCS p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) := by
    cases a with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, zero_add,
        Finset.sum_range_one, pow_zero, mul_one]
      rw [coeffCS_succ]
      simp
    | succ a =>
      rfl
  simp only [momentM_apply, momentS_apply, mul_add, Finset.sum_add_distrib]
  calc
    coeffSM p *
          ∑ x ∈ Finset.range (a + 1),
            (Nat.choose (a + 1) x : ℝ) *
              ∑ w ∈ Finset.range (x + 1), coeffQM p thetaS thetaM x w * t ^ w +
        coeffSM p *
          ∑ x ∈ Finset.range (a + 1),
            (Nat.choose (a + 1) x : ℝ) *
              ∑ w ∈ Finset.range x, coeffPM p thetaS thetaM x w * t ^ w * Real.exp (-tau p * t) +
      (coeffSS p *
          ∑ x ∈ Finset.range (a + 1),
            (Nat.choose (a + 1) x : ℝ) *
              ∑ w ∈ Finset.range (x + 1), coeffQS p thetaS thetaM x w * t ^ w +
        coeffSS p *
          ∑ x ∈ Finset.range (a + 1),
            (Nat.choose (a + 1) x : ℝ) *
              ∑ w ∈ Finset.range (x - 1),
                coeffPS p thetaS thetaM x w * t ^ w * Real.exp (-tau p * t))
      = (coeffSM p * ∑ x ∈ Finset.range (a + 1), (Nat.choose (a + 1) x : ℝ) *
          ∑ w ∈ Finset.range (x + 1), coeffQM p thetaS thetaM x w * t ^ w +
        coeffSS p * ∑ x ∈ Finset.range (a + 1), (Nat.choose (a + 1) x : ℝ) *
          ∑ w ∈ Finset.range (x + 1), coeffQS p thetaS thetaM x w * t ^ w) +
        (coeffSM p * ∑ x ∈ Finset.range (a + 1), (Nat.choose (a + 1) x : ℝ) *
          ∑ w ∈ Finset.range x, coeffPM p thetaS thetaM x w * t ^ w * Real.exp (-tau p * t) +
        coeffSS p * ∑ x ∈ Finset.range (a + 1), (Nat.choose (a + 1) x : ℝ) *
          ∑ w ∈ Finset.range (x - 1),
            coeffPS p thetaS thetaM x w * t ^ w * Real.exp (-tau p * t)) := by ring
    _ = ∑ j ∈ Finset.range (a + 1), coeffDS p thetaS thetaM (a + 1) j * t ^ j +
          ∑ j ∈ Finset.range a,
            coeffCS p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) := by
          rw [hpoly, hexp]
          simp only [coeffDS_succ, coeffCS_succ]
    _ = _ := by rw [hexp_range]

private lemma forcing_M_eq (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) (t : ℝ) :
    momentS p thetaS thetaM (a + 1) t +
      coeffMM p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        momentM p thetaS thetaM w t +
      coeffMS p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
        momentS p thetaS thetaM w t =
    ∑ j ∈ Finset.range (a + 1 + 1), coeffDM p thetaS thetaM (a + 1) j * t ^ j +
      ∑ j ∈ Finset.range (a - 1 + 1),
        coeffCM p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) := by
  have hpoly := forcing_poly_eq p thetaS thetaM (coeffMM p) (coeffMS p) a t
  have hexp := forcing_exp_eq p thetaS thetaM (coeffMM p) (coeffMS p) a t
  have hpoly_top :
      (∑ j ∈ Finset.range (a + 1 + 1), coeffQS p thetaS thetaM (a + 1) j * t ^ j) +
        ∑ j ∈ Finset.range (a + 1),
          (∑ w ∈ Finset.Icc j a, (Nat.choose (a + 1) w : ℝ) *
            (coeffMM p * coeffQM p thetaS thetaM w j +
              coeffMS p * coeffQS p thetaS thetaM w j)) * t ^ j =
      ∑ j ∈ Finset.range (a + 1 + 1), coeffDM p thetaS thetaM (a + 1) j * t ^ j := by
    rw [Finset.sum_range_succ (fun j ↦ coeffQS p thetaS thetaM (a + 1) j * t ^ j) (a + 1),
      Finset.sum_range_succ (fun j ↦ coeffDM p thetaS thetaM (a + 1) j * t ^ j) (a + 1)]
    have htop :
        coeffDM p thetaS thetaM (a + 1) (a + 1) = coeffQS p thetaS thetaM (a + 1) (a + 1) := by
      rw [coeffDM_succ, Finset.Icc_eq_empty (Nat.not_succ_le_self a), Finset.sum_empty, add_zero]
    rw [htop]
    have hlow :
        (∑ j ∈ Finset.range (a + 1), coeffQS p thetaS thetaM (a + 1) j * t ^ j) +
          ∑ j ∈ Finset.range (a + 1),
            (∑ w ∈ Finset.Icc j a, (Nat.choose (a + 1) w : ℝ) *
              (coeffMM p * coeffQM p thetaS thetaM w j +
                coeffMS p * coeffQS p thetaS thetaM w j)) * t ^ j =
        ∑ j ∈ Finset.range (a + 1), coeffDM p thetaS thetaM (a + 1) j * t ^ j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeffDM_succ, add_mul]
    linarith
  have hexp_top :
      (∑ j ∈ Finset.range (a + 1 - 1),
          coeffPS p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t)) +
        ∑ j ∈ Finset.range a,
          (((a + 1 : ℕ) : ℝ) * coeffMM p * coeffPM p thetaS thetaM a j +
            coeffMM p * ∑ w ∈ Finset.Ico j (a - 1),
              (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) j +
            coeffMS p * ∑ w ∈ Finset.Ico j (a - 1),
              (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) j) *
            t ^ j * Real.exp (-tau p * t) =
      ∑ j ∈ Finset.range (a - 1 + 1),
        coeffCM p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) := by
    have hsub : a + 1 - 1 = a := rfl
    rw [hsub, ← Finset.sum_add_distrib]
    have hsum_a :
        ∑ j ∈ Finset.range a,
          (coeffPS p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) +
            (((a + 1 : ℕ) : ℝ) * coeffMM p * coeffPM p thetaS thetaM a j +
              coeffMM p * ∑ w ∈ Finset.Ico j (a - 1),
                (Nat.choose (a + 1) (w + 1) : ℝ) * coeffPM p thetaS thetaM (w + 1) j +
              coeffMS p * ∑ w ∈ Finset.Ico j (a - 1),
                (Nat.choose (a + 1) (w + 2) : ℝ) * coeffPS p thetaS thetaM (w + 2) j) *
              t ^ j * Real.exp (-tau p * t)) =
        ∑ j ∈ Finset.range a,
          coeffCM p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [coeffCM_succ, Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
      have hinner :
          ∑ x ∈ Finset.Ico j (a - 1),
            ((Nat.choose (a + 1) (x + 1) : ℝ) * coeffPM p thetaS thetaM (x + 1) j * coeffMM p +
              (Nat.choose (a + 1) (x + 2) : ℝ) * coeffPS p thetaS thetaM (x + 2) j * coeffMS p) =
          ∑ x ∈ Finset.Ico j (a - 1),
            (coeffMM p * ((Nat.choose (a + 1) (x + 1) : ℝ) * coeffPM p thetaS thetaM (x + 1) j) +
              coeffMS p * ((Nat.choose (a + 1) (x + 2) : ℝ) * coeffPS p thetaS thetaM (x + 2) j)) :=
        Finset.sum_congr rfl fun x _ ↦ by ring
      rw [hinner]
      ring
    rw [hsum_a]
    cases a with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_sub, zero_add,
        Finset.sum_range_one, pow_zero, mul_one]
      rw [coeffCM_succ, coeffPS_succ]
      simp
    | succ a =>
      rfl
  calc
    momentS p thetaS thetaM (a + 1) t +
        coeffMM p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
          momentM p thetaS thetaM w t +
        coeffMS p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
          momentS p thetaS thetaM w t
      = (∑ j ∈ Finset.range (a + 1 + 1), coeffQS p thetaS thetaM (a + 1) j * t ^ j +
          ∑ j ∈ Finset.range (a + 1 - 1),
            coeffPS p thetaS thetaM (a + 1) j * t ^ j * Real.exp (-tau p * t)) +
        ((coeffMM p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
            ∑ j ∈ Finset.range (w + 1), coeffQM p thetaS thetaM w j * t ^ j +
          coeffMS p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
            ∑ j ∈ Finset.range (w + 1), coeffQS p thetaS thetaM w j * t ^ j) +
        (coeffMM p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
            ∑ j ∈ Finset.range w, coeffPM p thetaS thetaM w j * t ^ j * Real.exp (-tau p * t) +
          coeffMS p * ∑ w ∈ Finset.range (a + 1), (Nat.choose (a + 1) w : ℝ) *
            ∑ j ∈ Finset.range (w - 1),
              coeffPS p thetaS thetaM w j * t ^ j * Real.exp (-tau p * t))) := by
          simp only [momentS_apply, momentM_apply, mul_add, Finset.sum_add_distrib]
          ring
    _ = _ := by
          rw [hpoly, hexp, ← hpoly_top, ← hexp_top]
          ring

/-- Initial value `\mathcal{S}_k(0) = \theta_k^S` for `k ≥ 1`. -/
theorem momentS_at_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) : momentS p thetaS thetaM k 0 = thetaS k := by
  cases k with
  | zero =>
    omega
  | succ a =>
    have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
    have hsol := solve_pure_ode_polyExp
      (coeffDS p thetaS thetaM (a + 1)) (coeffCS p thetaS thetaM (a + 1))
      a (a - 1) htau (thetaS (a + 1))
    rw [momentS_succ_eq_polyExpAnsatz]
    exact hsol.1

/-- Initial value `\mathcal{M}_k(0) = \theta_k^M` for `k ≥ 1`. -/
theorem momentM_at_zero (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) : momentM p thetaS thetaM k 0 = thetaM k := by
  cases k with
  | zero =>
    omega
  | succ a =>
    have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
    have hsol := solve_damped_ode_polyExp
      (coeffDM p thetaS thetaM (a + 1)) (coeffCM p thetaS thetaM (a + 1))
      (a + 1) (a - 1) htau (thetaM (a + 1))
    rw [momentM_succ_eq_polyExpAnsatz]
    exact hsol.1

/-- Exact ODE verification for `(\mathcal{S}_k, \mathcal{M}_k)` (`\eqref{eq_Sdot}`,
`\eqref{eq_Mdot}`, lines 1056–1057) for all `k ≥ 1`. -/
theorem hasDerivAt_momentS_and_momentM (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {k : ℕ} (hk : 1 ≤ k) (t : ℝ) :
    HasDerivAt (momentS p thetaS thetaM k)
        (coeffSM p * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * momentM p thetaS thetaM w t +
          coeffSS p * ∑ w ∈ Finset.range k,
            (Nat.choose k w : ℝ) * momentS p thetaS thetaM w t) t ∧
      HasDerivAt (momentM p thetaS thetaM k)
        (-tau p * momentM p thetaS thetaM k t + momentS p thetaS thetaM k t +
          coeffMM p * ∑ w ∈ Finset.range k, (Nat.choose k w : ℝ) * momentM p thetaS thetaM w t +
          coeffMS p * ∑ w ∈ Finset.range k,
            (Nat.choose k w : ℝ) * momentS p thetaS thetaM w t) t := by
  cases k with
  | zero =>
    omega
  | succ a =>
    have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
    refine ⟨?_, ?_⟩
    · have hsol := solve_pure_ode_polyExp
        (coeffDS p thetaS thetaM (a + 1)) (coeffCS p thetaS thetaM (a + 1))
        a (a - 1) htau (thetaS (a + 1))
      have hfun : momentS p thetaS thetaM (a + 1) =
          polyExpAnsatz
            (purePolyCoeff (coeffDS p thetaS thetaM (a + 1)) (coeffCS p thetaS thetaM (a + 1))
              (a - 1) (tau p) (thetaS (a + 1)))
            (pureExpCoeff (coeffCS p thetaS thetaM (a + 1)) (a - 1) (tau p))
            (a + 1) (a - 1) (tau p) :=
        funext (momentS_succ_eq_polyExpAnsatz p thetaS thetaM a)
      rw [hfun]
      convert hsol.2 t using 1
      exact forcing_S_eq p thetaS thetaM a t
    · have hsol := solve_damped_ode_polyExp
        (coeffDM p thetaS thetaM (a + 1)) (coeffCM p thetaS thetaM (a + 1))
        (a + 1) (a - 1) htau (thetaM (a + 1))
      have hfun : momentM p thetaS thetaM (a + 1) =
          polyExpAnsatz
            (dampedPolyCoeff (coeffDM p thetaS thetaM (a + 1)) (a + 1) (tau p))
            (dampedExpCoeff (coeffDM p thetaS thetaM (a + 1)) (coeffCM p thetaS thetaM (a + 1))
              (a + 1) (tau p) (thetaM (a + 1)))
            (a + 1) (a - 1 + 1) (tau p) :=
        funext (momentM_succ_eq_polyExpAnsatz p thetaS thetaM a)
      rw [hfun]
      convert hsol.2 t using 1
      have hM := forcing_M_eq p thetaS thetaM a t
      linarith

/-- Global uniqueness: any differentiable solution `(H, L)` of the steady-state moment ODEs
(`momentHDot`, `momentLDot`) starting from `H 0 0 = h` and `L 0 0 = 1 - h` has total and
auxiliary moments given identically by `momentM` and `momentS` under `1 < r_B r_D`. -/
theorem momentTotal_momentAux_eq_of_ode (p : SelectionParams) (hsel : 1 < p.rB * p.rD)
    (H L : ℕ → ℝ → ℝ)
    (hH0 : H 0 0 = steadyStateH p) (hL0 : L 0 0 = 1 - steadyStateH p)
    (hODE : ∀ k t,
      HasDerivAt (H k)
          (momentHDot p (steadyStateH p) 1 1 (fun w ↦ H w t) (fun w ↦ L w t) k) t ∧
        HasDerivAt (L k)
          (momentLDot p (steadyStateH p) 1 1 (fun w ↦ H w t) (fun w ↦ L w t) k) t)
    (k : ℕ) (t : ℝ) :
    let thetaS : ℕ → ℝ := fun w ↦ momentAux p (fun j ↦ H j 0) (fun j ↦ L j 0) w
    let thetaM : ℕ → ℝ := fun w ↦ momentTotal (fun j ↦ H j 0) (fun j ↦ L j 0) w
    momentTotal (fun w ↦ H w t) (fun w ↦ L w t) k = momentM p thetaS thetaM k t ∧
      momentAux p (fun w ↦ H w t) (fun w ↦ L w t) k = momentS p thetaS thetaM k t := by
  intro thetaS thetaM
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  have hall : ∀ n : ℕ, ∀ s : ℝ,
      momentTotal (fun w ↦ H w s) (fun w ↦ L w s) n = momentM p thetaS thetaM n s ∧
        momentAux p (fun w ↦ H w s) (fun w ↦ L w s) n = momentS p thetaS thetaM n s := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      have hderiv_pair : ∀ m s,
          HasDerivAt (fun x ↦ momentTotal (fun w ↦ H w x) (fun w ↦ L w x) m)
            (-tau p * momentTotal (fun w ↦ H w s) (fun w ↦ L w s) m +
              momentAux p (fun w ↦ H w s) (fun w ↦ L w s) m +
              coeffMM p * ∑ w ∈ Finset.range m,
                (Nat.choose m w : ℝ) * momentTotal (fun j ↦ H j s) (fun j ↦ L j s) w +
              coeffMS p * ∑ w ∈ Finset.range m,
                (Nat.choose m w : ℝ) * momentAux p (fun j ↦ H j s) (fun j ↦ L j s) w) s ∧
          HasDerivAt (fun x ↦ momentAux p (fun w ↦ H w x) (fun w ↦ L w x) m)
            (coeffSM p * ∑ w ∈ Finset.range m,
                (Nat.choose m w : ℝ) * momentTotal (fun j ↦ H j s) (fun j ↦ L j s) w +
              coeffSS p * ∑ w ∈ Finset.range m,
                (Nat.choose m w : ℝ) * momentAux p (fun j ↦ H j s) (fun j ↦ L j s) w) s := by
        intro m s
        have hode_m := ode_momentTotal_momentAux p hsel (fun w ↦ H w s) (fun w ↦ L w s) m
        refine ⟨?_, ?_⟩
        · exact ((hODE m s).1.add (hODE m s).2).congr_deriv hode_m.1
        · have h1 := (hODE m s).1.const_mul (p.rB * ssZB p * p.betaH / (1 - steadyStateH p))
          have h2 := (hODE m s).2.const_mul (ssZB p * p.betaL / steadyStateH p)
          exact (h1.add h2).congr_deriv hode_m.2
      cases n with
      | zero =>
        have hS0 : ∀ s : ℝ, momentAux p (fun w ↦ H w s) (fun w ↦ L w s) 0 = tau p := by
          have h0 : momentAux p (fun w ↦ H w 0) (fun w ↦ L w 0) 0 = tau p :=
            momentAux_zero p (fun w ↦ H w 0) (fun w ↦ L w 0) hH0 hL0
          have hconst : ∀ s : ℝ,
              HasDerivAt (fun x ↦ momentAux p (fun w ↦ H w x) (fun w ↦ L w x) 0) 0 s := by
            intro s
            exact (hderiv_pair 0 s).2.congr_deriv (by simp)
          intro s
          have huniq := solve_pure_ode_polyExp_unique (fun _ ↦ 0) (fun _ ↦ 0) 0 0 htau (tau p)
            (fun x ↦ momentAux p (fun w ↦ H w x) (fun w ↦ L w x) 0) h0
            (fun r ↦ by simpa using hconst r) s
          rw [huniq, polyExpAnsatz_apply]
          simp [purePolyCoeff_apply, pureExpCoeff_apply]
        have hM0 : ∀ s : ℝ, momentTotal (fun w ↦ H w s) (fun w ↦ L w s) 0 = 1 := by
          have h0 : momentTotal (fun w ↦ H w 0) (fun w ↦ L w 0) 0 = 1 :=
            momentTotal_zero p (fun w ↦ H w 0) (fun w ↦ L w 0) hH0 hL0
          have hode0 : ∀ s : ℝ,
              HasDerivAt (fun x ↦ momentTotal (fun w ↦ H w x) (fun w ↦ L w x) 0)
                (-tau p * momentTotal (fun w ↦ H w s) (fun w ↦ L w s) 0 + tau p) s := by
            intro s
            refine (hderiv_pair 0 s).1.congr_deriv ?_
            rw [hS0 s]
            simp
          intro s
          have huniq := solve_damped_ode_polyExp_unique
            (fun _ ↦ tau p) (fun _ ↦ 0) 0 0 htau 1
            (fun x ↦ momentTotal (fun w ↦ H w x) (fun w ↦ L w x) 0) h0
            (fun r ↦ by simpa using hode0 r) s
          rw [huniq, polyExpAnsatz_apply]
          simp [dampedPolyCoeff_apply, dampedExpCoeff_apply, htau]
        intro s
        simp [hM0 s, hS0 s]
      | succ a =>
        have hS_succ : ∀ s : ℝ,
            momentAux p (fun w ↦ H w s) (fun w ↦ L w s) (a + 1) =
              momentS p thetaS thetaM (a + 1) s := by
          have hode_S : ∀ s : ℝ,
              HasDerivAt (fun x ↦ momentAux p (fun w ↦ H w x) (fun w ↦ L w x) (a + 1))
                (∑ j ∈ Finset.range (a + 1), coeffDS p thetaS thetaM (a + 1) j * s ^ j +
                  ∑ j ∈ Finset.range (a - 1 + 1),
                    coeffCS p thetaS thetaM (a + 1) j * s ^ j * Real.exp (-tau p * s)) s := by
            intro s
            refine (hderiv_pair (a + 1) s).2.congr_deriv ?_
            have hsumM :
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentTotal (fun j ↦ H j s) (fun j ↦ L j s) w =
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentM p thetaS thetaM w s := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [(ih w (Finset.mem_range.mp hw) s).1]
            have hsumS :
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentAux p (fun j ↦ H j s) (fun j ↦ L j s) w =
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentS p thetaS thetaM w s := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [(ih w (Finset.mem_range.mp hw) s).2]
            rw [hsumM, hsumS, forcing_S_eq]
          intro s
          rw [momentS_succ_eq_polyExpAnsatz]
          exact solve_pure_ode_polyExp_unique
            (coeffDS p thetaS thetaM (a + 1)) (coeffCS p thetaS thetaM (a + 1))
            a (a - 1) htau (thetaS (a + 1))
            (fun x ↦ momentAux p (fun w ↦ H w x) (fun w ↦ L w x) (a + 1)) rfl hode_S s
        have hM_succ : ∀ s : ℝ,
            momentTotal (fun w ↦ H w s) (fun w ↦ L w s) (a + 1) =
              momentM p thetaS thetaM (a + 1) s := by
          have hode_M : ∀ s : ℝ,
              HasDerivAt (fun x ↦ momentTotal (fun w ↦ H w x) (fun w ↦ L w x) (a + 1))
                (-tau p * momentTotal (fun w ↦ H w s) (fun w ↦ L w s) (a + 1) +
                  (∑ j ∈ Finset.range (a + 1 + 1), coeffDM p thetaS thetaM (a + 1) j * s ^ j +
                    ∑ j ∈ Finset.range (a - 1 + 1),
                      coeffCM p thetaS thetaM (a + 1) j * s ^ j * Real.exp (-tau p * s))) s := by
            intro s
            refine (hderiv_pair (a + 1) s).1.congr_deriv ?_
            have hsumM :
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentTotal (fun j ↦ H j s) (fun j ↦ L j s) w =
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentM p thetaS thetaM w s := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [(ih w (Finset.mem_range.mp hw) s).1]
            have hsumS :
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentAux p (fun j ↦ H j s) (fun j ↦ L j s) w =
                ∑ w ∈ Finset.range (a + 1),
                  (Nat.choose (a + 1) w : ℝ) * momentS p thetaS thetaM w s := by
              refine Finset.sum_congr rfl fun w hw ↦ ?_
              rw [(ih w (Finset.mem_range.mp hw) s).2]
            rw [hS_succ s, hsumM, hsumS, ← forcing_M_eq]
            ring
          intro s
          rw [momentM_succ_eq_polyExpAnsatz]
          exact solve_damped_ode_polyExp_unique
            (coeffDM p thetaS thetaM (a + 1)) (coeffCM p thetaS thetaM (a + 1))
            (a + 1) (a - 1) htau (thetaM (a + 1))
            (fun x ↦ momentTotal (fun w ↦ H w x) (fun w ↦ L w x) (a + 1)) rfl hode_M s
        exact fun s ↦ ⟨hM_succ s, hS_succ s⟩
  exact hall k t

/-! ## Appendix D: Leading and Subleading Coefficients -/

/-- Diagonal relation `q_{a+1}^{M(a+1)} = (1 / \tau) q_{a+1}^{S(a+1)}` (`\eqref{eq_qMa+1}`,
line 1166). -/
theorem coeffQM_diag_eq_inv_tau_coeffQS (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    coeffQM p thetaS thetaM (a + 1) (a + 1) =
      (1 / tau p) * coeffQS p thetaS thetaM (a + 1) (a + 1) := by
  have hfact : (Nat.factorial (a + 1) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a + 1))
  rw [coeffQM_succ, dampedPolyCoeff_apply, Finset.Icc_self, Finset.sum_singleton, coeffDM_succ,
    Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero]
  simp only [Nat.sub_self, pow_zero, zero_add, pow_one]
  field_simp [hfact]

/-- Diagonal recurrence `q_{a+1}^{S(a+1)} = S_M q_a^{Ma} + S_S q_a^{Sa}` (`\eqref{eq_qSa+1}`,
line 1170). -/
theorem coeffQS_diag_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    coeffQS p thetaS thetaM (a + 1) (a + 1) =
      coeffSM p * coeffQM p thetaS thetaM a a + coeffSS p * coeffQS p thetaS thetaM a a := by
  have ha1 : ((a + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero a)
  rw [coeffQS_succ]
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    coeffDS_succ, Finset.Icc_self, Finset.sum_singleton, Nat.choose_succ_self_right]
  field_simp [ha1]

private theorem coeffQM_and_coeffQS_diag (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    coeffQM p thetaS thetaM a a = (mu p) ^ a ∧
      coeffQS p thetaS thetaM a a = tau p * (mu p) ^ a := by
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  induction a with
  | zero =>
    simp
  | succ a ih =>
    have hqS : coeffQS p thetaS thetaM (a + 1) (a + 1) = tau p * (mu p) ^ (a + 1) := by
      rw [coeffQS_diag_succ, ih.1, ih.2, pow_succ, mu_def]
      field_simp [htau]
    have hqM : coeffQM p thetaS thetaM (a + 1) (a + 1) = (mu p) ^ (a + 1) := by
      rw [coeffQM_diag_eq_inv_tau_coeffQS, hqS]
      field_simp [htau]
    exact ⟨hqM, hqS⟩

/-- Leading coefficient `q_a^{Ma} = \mu^a` (`\eqref{eq_qMa_final}`, lines 549 & 1174). -/
theorem coeffQM_diag (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    coeffQM p thetaS thetaM a a = (mu p) ^ a :=
  (coeffQM_and_coeffQS_diag p thetaS thetaM a).1

/-- Leading coefficient `q_a^{Sa} = \tau \mu^a` (`\eqref{eq_qSa_final}`, line 1175). -/
theorem coeffQS_diag (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    coeffQS p thetaS thetaM a a = tau p * (mu p) ^ a :=
  (coeffQM_and_coeffQS_diag p thetaS thetaM a).2

/-- Subleading auxiliary recurrence step (Appendix D, line 1180) for `a ≥ 1`. -/
theorem coeffQS_subdiag_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    coeffQS p thetaS thetaM (a + 1) a =
      ((a + 1 : ℝ) / 2) * tau p * (mu p) ^ a +
        ((a + 1 : ℝ) / (a : ℝ)) *
          (coeffSM p * coeffQM p thetaS thetaM a (a - 1) +
            coeffSS p * coeffQS p thetaS thetaM a (a - 1)) := by
  have ha0 : a ≠ 0 := by omega
  have ha_real : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr ha0
  have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hIcc : Finset.Icc (a - 1) a = insert (a - 1) {a} := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (by omega), ha_sub, Finset.Icc_self]
  have hnot_mem : a - 1 ∉ ({a} : Finset ℕ) := by
    simp only [Finset.mem_singleton]
    omega
  rw [coeffQS_succ, ite_eq_right_iff.mpr (fun h ↦ absurd h ha0), coeffDS_succ, hIcc,
    Finset.sum_insert hnot_mem, Finset.sum_singleton]
  have hdiag_prev :
      coeffSM p * coeffQM p thetaS thetaM (a - 1) (a - 1) +
        coeffSS p * coeffQS p thetaS thetaM (a - 1) (a - 1) =
      tau p * (mu p) ^ a := by
    rw [← coeffQS_diag_succ, ha_sub, coeffQS_diag]
  have hchoose : (Nat.choose (a + 1) (a - 1) : ℝ) = ((a + 1 : ℝ) * (a : ℝ)) / 2 := by
    have hch : Nat.choose (a + 1) (a - 1) = Nat.choose (a + 1) 2 := by
      rw [← Nat.choose_symm (by omega)]
      congr 1
      omega
    rw [hch, Nat.choose_two_right, Nat.add_sub_cancel]
    have hdvd : 2 ∣ (a + 1) * a := by
      rw [mul_comm]
      exact (Nat.even_mul_succ_self a).two_dvd
    rw [Nat.cast_div hdvd (by norm_num), Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Nat.cast_ofNat]
  rw [hdiag_prev, hchoose, Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  field_simp [ha_real]

/-- Subleading total-moment relation (Appendix D, line 1181) for all `a : ℕ`. -/
theorem coeffQM_subdiag_succ (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (a : ℕ) :
    coeffQM p thetaS thetaM (a + 1) a =
      coeffQS p thetaS thetaM (a + 1) a / tau p +
        (mu p) ^ a / tau p * ((a + 1 : ℕ) : ℝ) * (coeffMM p + coeffMS p * tau p - mu p) := by
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  have hfa : (Nat.factorial a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)
  have hfa1 : (Nat.factorial (a + 1) : ℝ) = ((a + 1 : ℕ) : ℝ) * (Nat.factorial a : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hIcc : Finset.Icc a (a + 1) = insert a {a + 1} := by
    rw [← Finset.insert_Icc_add_one_left_eq_Icc (Nat.le_succ a), Finset.Icc_self (a + 1)]
  have hnot_mem : a ∉ ({a + 1} : Finset ℕ) := by simp
  rw [coeffQM_succ, dampedPolyCoeff_apply, hIcc, Finset.sum_insert hnot_mem, Finset.sum_singleton]
  simp only [Nat.sub_self, pow_zero, zero_add, pow_one, Nat.add_sub_cancel_left]
  rw [coeffDM_succ, coeffDM_succ, Finset.Icc_self, Finset.sum_singleton,
    Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero, Nat.choose_succ_self_right,
    coeffQM_diag, coeffQS_diag, coeffQS_diag, hfa1]
  field_simp [htau, hfa]
  ring

/-- First total moment `\mathcal{M}_1(t)` coincides with `solM1` (Section V, line 539). -/
theorem momentM_one_eq_solM1 (p : SelectionParams) (thetaS thetaM : ℕ → ℝ) (t : ℝ) :
    momentM p thetaS thetaM 1 t =
      solM1 (tau p) (mu p) (coeffMM p) (coeffMS p) (thetaS 1) (thetaM 1) t := by
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  have hqM0 : coeffQM p thetaS thetaM 1 0 =
      (coeffMM p + tau p * coeffMS p + thetaS 1 - mu p) / tau p := by
    have h0 := coeffQM_subdiag_succ p thetaS thetaM 0
    have hqS0 : coeffQS p thetaS thetaM 1 0 = thetaS 1 := by rw [coeffQS_succ]; simp
    rw [h0, hqS0]
    simp only [zero_add, pow_zero, Nat.cast_one, mul_one]
    field_simp [htau]
    ring
  have hqM1 : coeffQM p thetaS thetaM 1 1 = mu p := by
    rw [coeffQM_diag, pow_one]
  have hpM0 : coeffPM p thetaS thetaM 1 0 = thetaM 1 - coeffQM p thetaS thetaM 1 0 := by
    rw [coeffPM_succ]
    simp
  rw [momentM_apply, solM1_apply, Finset.sum_range_succ, Finset.sum_range_one,
    Finset.sum_range_one, hpM0, hqM0, hqM1]
  simp only [pow_zero, mul_one, pow_one]
  ring

/-- Closed recurrence for the subleading auxiliary coefficient `q_a^{S(a+1)}`
(Appendix D, line 1185) for `a ≥ 1`. -/
theorem coeffQS_subdiag_rec (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    coeffQS p thetaS thetaM (a + 1) a =
      ((a + 1 : ℝ) / (a : ℝ)) * mu p * coeffQS p thetaS thetaM a (a - 1) +
        (mu p) ^ (a - 1) * (a + 1 : ℝ) *
          (mu p * tau p / 2 + coeffSM p * (coeffMM p / tau p + coeffMS p - mu p / tau p)) := by
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  have ha_real : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hqM : coeffQM p thetaS thetaM a (a - 1) =
      coeffQS p thetaS thetaM a (a - 1) / tau p +
        (mu p) ^ (a - 1) / tau p * (a : ℝ) * (coeffMM p + coeffMS p * tau p - mu p) := by
    have h := coeffQM_subdiag_succ p thetaS thetaM (a - 1)
    rw [ha_sub] at h
    exact h
  have hpow : (mu p) ^ a = (mu p) ^ (a - 1) * mu p := by
    conv_lhs => rw [← ha_sub, pow_succ]
  rw [coeffQS_subdiag_succ p thetaS thetaM ha, hqM, hpow, mu_def]
  field_simp [htau, ha_real]
  ring

private lemma prod_Icc_succ_div (a : ℕ) (ha : 1 ≤ a) :
    (∏ k ∈ Finset.Icc 1 (a - 1), ((k + 1 : ℝ) / (k : ℝ))) = (a : ℝ) := by
  induction a, ha using Nat.le_induction with
  | base =>
    simp
  | succ a ha ih =>
    have ha_sub : a + 1 - 1 = a := Nat.add_sub_cancel a 1
    have hIcc : Finset.Icc 1 a = insert a (Finset.Icc 1 (a - 1)) :=
      (Finset.insert_Icc_sub_one_right_eq_Icc ha).symm
    have hnot_mem : a ∉ Finset.Icc 1 (a - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      exact Nat.sub_lt ha Nat.zero_lt_one
    have ha_real : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [ha_sub, hIcc, Finset.prod_insert hnot_mem, ih, Nat.cast_add, Nat.cast_one]
    field_simp [ha_real]

private lemma prod_Icc_succ_div_from (k a : ℕ) (hka : k + 1 ≤ a) :
    (∏ w ∈ Finset.Icc (k + 1) (a - 1), ((w + 1 : ℝ) / (w : ℝ))) =
      (a : ℝ) / ((k + 1 : ℕ) : ℝ) := by
  induction a, hka using Nat.le_induction with
  | base =>
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    have hIcc : Finset.Icc (k + 1) (k + 1 - 1) = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hIcc, Finset.prod_empty, div_self hk1]
  | succ a hka ih =>
    have ha_sub : a + 1 - 1 = a := Nat.add_sub_cancel a 1
    have hIcc : Finset.Icc (k + 1) a = insert a (Finset.Icc (k + 1) (a - 1)) :=
      (Finset.insert_Icc_sub_one_right_eq_Icc hka).symm
    have hnot_mem : a ∉ Finset.Icc (k + 1) (a - 1) := by
      simp only [Finset.mem_Icc, not_and, not_le]
      intro _
      omega
    have ha_real : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hk1 : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    rw [ha_sub, hIcc, Finset.prod_insert hnot_mem, ih, Nat.cast_add, Nat.cast_one,
      Nat.cast_add, Nat.cast_one]
    field_simp [ha_real, hk1]

/-- Closed form for the subleading auxiliary coefficient `q_{a-1}^{Sa}` (Appendix D, line 1189)
for all `a ≥ 1`, avoiding negative powers at `a = 1`. -/
theorem coeffQS_subdiag_of_one_le (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    coeffQS p thetaS thetaM a (a - 1) =
      (a : ℝ) * (mu p) ^ (a - 1) * thetaS 1 +
        if a ≤ 1 then 0 else
          (a : ℝ) * ((a : ℝ) - 1) * (mu p) ^ (a - 2) *
            (mu p * tau p / 2 +
              coeffSM p * (coeffMM p / tau p + coeffMS p - mu p / tau p)) := by
  let X : ℕ → ℝ := fun n ↦ coeffQS p thetaS thetaM n (n - 1)
  let A : ℕ → ℝ := fun n ↦ ((n + 1 : ℝ) / (n : ℝ)) * mu p
  set C : ℝ := mu p * tau p / 2 + coeffSM p * (coeffMM p / tau p + coeffMS p - mu p / tau p)
  let B : ℕ → ℝ := fun n ↦ (mu p) ^ (n - 1) * (n + 1 : ℝ) * C
  have hlin := linear_recurrence_closed_form X A B
    (fun n hn ↦ coeffQS_subdiag_rec p thetaS thetaM hn) ha
  have hX1 : X 1 = thetaS 1 := by
    dsimp [X]
    rw [coeffQS_succ]
    simp
  have hprodA : (∏ k ∈ Finset.Icc 1 (a - 1), A k) = (a : ℝ) * (mu p) ^ (a - 1) := by
    simp only [A, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel]
    rw [prod_Icc_succ_div a ha]
  rw [hX1, hprodA] at hlin
  change coeffQS p thetaS thetaM a (a - 1) = _ at hlin
  rw [hlin]
  congr 1
  · ring
  · split_ifs with ha1
    · have ha_eq : a = 1 := by omega
      subst ha_eq
      simp
    · have ha2 : 2 ≤ a := by omega
      have hterm : ∀ k ∈ Finset.Icc 1 (a - 1),
          B k * (∏ w ∈ Finset.Icc (k + 1) (a - 1), A w) = (a : ℝ) * (mu p) ^ (a - 2) * C := by
        intro k hk
        rcases Finset.mem_Icc.mp hk with ⟨_, hka⟩
        have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
        have hprod_k :
            (∏ w ∈ Finset.Icc (k + 1) (a - 1), A w) =
              ((a : ℝ) / ((k + 1 : ℕ) : ℝ)) * (mu p) ^ (a - 1 - k) := by
          simp only [A, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
          have hcard : a - 1 + 1 - (k + 1) = a - 1 - k := by omega
          rw [hcard, prod_Icc_succ_div_from k a (by omega)]
        have hexp_eq : k - 1 + (a - 1 - k) = a - 2 := by omega
        dsimp only [B]
        rw [hprod_k, Nat.cast_add, Nat.cast_one]
        calc
          (mu p) ^ (k - 1) * ((k : ℝ) + 1) * C *
              (((a : ℝ) / ((k : ℝ) + 1)) * (mu p) ^ (a - 1 - k))
            = (((mu p) ^ (k - 1) * (mu p) ^ (a - 1 - k)) *
                (((k : ℝ) + 1) * ((a : ℝ) / ((k : ℝ) + 1)))) * C := by ring
          _ = ((mu p) ^ (a - 2) * (a : ℝ)) * C := by
                rw [← pow_add, hexp_eq, mul_div_cancel₀ _ hk1_ne]
          _ = (a : ℝ) * (mu p) ^ (a - 2) * C := by ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel,
        nsmul_eq_mul, Nat.cast_sub ha, Nat.cast_one]
      ring

/-- Closed form for the subleading auxiliary coefficient `q_{a-1}^{Sa}` (Appendix D, line 1189)
for `a ≥ 2`. -/
theorem coeffQS_subdiag (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 2 ≤ a) :
    coeffQS p thetaS thetaM a (a - 1) =
      (a : ℝ) * (mu p) ^ (a - 1) * thetaS 1 +
        (a : ℝ) * ((a : ℝ) - 1) * (mu p) ^ (a - 2) *
          (mu p * tau p / 2 +
            coeffSM p * (coeffMM p / tau p + coeffMS p - mu p / tau p)) := by
  rw [coeffQS_subdiag_of_one_le p thetaS thetaM (by omega),
    ite_eq_right_iff.mpr (fun h ↦ by omega)]

/-- Integer-power (`zpow`) closed form for `q_{a-1}^{Sa}` valid for all `a ≥ 1`. -/
theorem coeffQS_subdiag_zpow (p : SelectionParams)
    (thetaS thetaM : ℕ → ℝ) {a : ℕ} (ha : 1 ≤ a) :
    coeffQS p thetaS thetaM a (a - 1) =
      (a : ℝ) * (mu p) ^ (a - 1) * thetaS 1 +
        (a : ℝ) * ((a : ℝ) - 1) * (mu p) ^ ((a : ℤ) - 2) *
          (mu p * tau p / 2 +
            coeffSM p * (coeffMM p / tau p + coeffMS p - mu p / tau p)) := by
  rw [coeffQS_subdiag_of_one_le p thetaS thetaM ha]
  split_ifs with ha1
  · have ha_eq : a = 1 := by omega
    subst ha_eq
    simp
  · have ha2 : 2 ≤ a := by omega
    have hcast : ((a : ℤ) - 2) = ((a - 2 : ℕ) : ℤ) := by omega
    rw [hcast, zpow_natCast]

/-- Closed form for the subleading total-moment coefficient `q_{a-1}^{Ma}`
(`\eqref{eq_qMa-1_final}`, lines 553 & 1194) for `a ≥ 2`. -/
theorem coeffQM_subdiag (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 2 ≤ a) :
    coeffQM p thetaS thetaM a (a - 1) =
      ((a : ℝ) / tau p) * (mu p) ^ (a - 1) * thetaS 1 +
        (a : ℝ) * (mu p) ^ (a - 2) *
          (((a : ℝ) - 1) * mu p / 2 +
            (coeffSM p / tau p * ((a : ℝ) - 1) + mu p) *
              (coeffMM p / tau p + coeffMS p - mu p / tau p)) := by
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel (by omega)
  have hstep := coeffQM_subdiag_succ p thetaS thetaM (a - 1)
  rw [ha_sub] at hstep
  have hpow : (mu p) ^ (a - 1) = (mu p) ^ (a - 2) * mu p := by
    have h1 : a - 2 + 1 = a - 1 := by omega
    conv_lhs => rw [← h1, pow_succ]
  rw [hstep, coeffQS_subdiag p thetaS thetaM ha, hpow]
  field_simp [htau]
  ring

/-- Closed form for the subleading total-moment coefficient `q_{a-1}^{Ma}` valid for all `a ≥ 1`,
avoiding negative powers at `a = 1`. -/
theorem coeffQM_subdiag_of_one_le (p : SelectionParams) (thetaS thetaM : ℕ → ℝ)
    {a : ℕ} (ha : 1 ≤ a) :
    coeffQM p thetaS thetaM a (a - 1) =
      ((a : ℝ) / tau p) * (mu p) ^ (a - 1) * thetaS 1 +
        (a : ℝ) * (mu p) ^ (a - 1) * (coeffMM p / tau p + coeffMS p - mu p / tau p) +
        if a ≤ 1 then 0 else
          (a : ℝ) * ((a : ℝ) - 1) * (mu p) ^ (a - 2) *
            (mu p / 2 +
              (coeffSM p / tau p) * (coeffMM p / tau p + coeffMS p - mu p / tau p)) := by
  have htau : tau p ≠ 0 := ne_of_gt (tau_pos p)
  have ha_sub : a - 1 + 1 = a := Nat.sub_add_cancel ha
  have hstep := coeffQM_subdiag_succ p thetaS thetaM (a - 1)
  rw [ha_sub] at hstep
  rw [hstep, coeffQS_subdiag_of_one_le p thetaS thetaM ha]
  split_ifs with ha1
  · field_simp [htau]
    ring
  · field_simp [htau]
    ring

/-- Integer-power (`zpow`) closed form for `q_{a-1}^{Ma}` (`\eqref{eq_qMa-1_final}`) valid for
all `a ≥ 1` under `1 < r_B r_D`. -/
theorem coeffQM_subdiag_zpow (p : SelectionParams) (hsel : 1 < p.rB * p.rD)
    (thetaS thetaM : ℕ → ℝ) {a : ℕ} (ha : 1 ≤ a) :
    coeffQM p thetaS thetaM a (a - 1) =
      ((a : ℝ) / tau p) * (mu p) ^ (a - 1) * thetaS 1 +
        (a : ℝ) * (mu p) ^ ((a : ℤ) - 2) *
          (((a : ℝ) - 1) * mu p / 2 +
            (coeffSM p / tau p * ((a : ℝ) - 1) + mu p) *
              (coeffMM p / tau p + coeffMS p - mu p / tau p)) := by
  have hmu_ne : mu p ≠ 0 := ne_of_gt (mu_pos p hsel)
  rw [coeffQM_subdiag_of_one_le p thetaS thetaM ha]
  split_ifs with ha1
  · have ha_eq : a = 1 := by omega
    subst ha_eq
    simp only [Nat.cast_one, Nat.sub_self, pow_zero, mul_one, sub_self, zero_mul, zero_div,
      zero_add]
    have hz : ((1 : ℤ) - 2) = -1 := by norm_num
    rw [hz, zpow_neg_one]
    field_simp [hmu_ne]
    ring
  · have ha2 : 2 ≤ a := by omega
    have hcast : ((a : ℤ) - 2) = ((a - 2 : ℕ) : ℤ) := by omega
    have hpow : (mu p) ^ (a - 1) = (mu p) ^ (a - 2) * mu p := by
      have h1 : a - 2 + 1 = a - 1 := by omega
      conv_lhs => rw [← h1, pow_succ]
    rw [hcast, zpow_natCast, hpow]
    ring

end

end

end Papers.arxiv_2312_05785
