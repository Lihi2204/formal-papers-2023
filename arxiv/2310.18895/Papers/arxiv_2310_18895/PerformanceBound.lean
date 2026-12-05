module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jingzhou Sun, Lehan Wang, Zhaojun Nan,
   Yuxuan Sun, Sheng Zhou, Zhisheng Niu, "Optimizing Task-Specific Timeliness With Edge-Assisted
   Scheduling for Status Update", arXiv:2310.18895 (v1), https://arxiv.org/abs/2310.18895.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18895.Defs
public import Papers.arxiv_2310_18895.MaxWeight
public import Papers.arxiv_2310_18895.RandomizedPolicy
public import Papers.arxiv_2310_18895.PowerConjugate
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Performance Bound for Unit-Delay Power Penalties (`Proposition \ref{prop-2}`)

Formalizes Section III (`3-Policy.tex:183-207`) and Part E.3 of Appendix E
(`Appendix.tex:305-395`) of Sun et al., `arXiv:2310.18895v1`:

1. Direct one-step power-potential increment bound `priorityUnit_power_step_sub_le` and combined
   unit-delay Max-Weight drift inequality `combined_drift_maxWeight_unitDelay_power` for all
   `0 < p`.
2. Finite-horizon telescoping, Jensen, and Hölder bound comparing the unit-delay Max-Weight
   schedule against any **P4** active feasible allocation (`finite_horizon_prop2_of_feasible`).
3. Unit-delay asymptotic `limsup` performance bounds for Max-Weight scheduling against the convex
   relaxation lower bound `J*` of **P4** for all `0 < p`:
   `proposition_prop_2_of_feasible`, `proposition_prop_2`,
   `proposition_prop_2_paperB` (`E_bar n ≤ min (E_l n) (E_t n)` and
   `E_bar n ≤ (1/2) * max (E_l n) (E_t n)`), and `proposition_prop_2_limit_cor`.
4. `Remark 2` (`3-Policy.tex:197-207`, `remark_linear_performance_ratio`) giving the quadratic
   and competitive-ratio form `(J_MW / J*) ≤ 2 + 2 * √(B / J* + 1)` when `p = 1`.

All results are proved under standard Lean axioms (`0 sorry`, `0 axiom`, `0 megatheorem`).

## Main declarations

* `Papers.«arxiv-2310.18895».priorityUnit_power_step_sub_le`,
  `combined_drift_maxWeight_unitDelay_power`
* `Papers.«arxiv-2310.18895».finite_horizon_prop2_of_feasible`
* `Papers.«arxiv-2310.18895».proposition_prop_2_of_feasible`, `proposition_prop_2`,
  `proposition_prop_2_paperB`, `proposition_prop_2_limit_cor`
* `Papers.«arxiv-2310.18895».remark_linear_performance_ratio`,
  `remark_linear_performance_ratio_paperB`
-/

namespace Papers.arxiv_2310_18895

open MeasureTheory Filter Set
open scoped BigOperators Topology

public section
noncomputable section

/-! ### 1. Finite-Horizon Telescoping, Jensen, and Hölder Bound -/

private lemma integrable_rpow_traj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {h : ℕ → Ω → ℕ} (h_meas : ∀ k, Measurable (fun ω ↦ h k ω))
    (h_step : ∀ ω k, 1 ≤ k → h (k + 1) ω ≤ h k ω + 1) {q : ℝ} (hq : 0 ≤ q)
    (h_int1 : Integrable (fun ω ↦ (h 1 ω : ℝ) ^ q) P) :
    ∀ k, 1 ≤ k → Integrable (fun ω ↦ (h k ω : ℝ) ^ q) P := by
  have hle : ∀ k, 1 ≤ k → ∀ ω, h k ω ≤ h 1 ω + (k - 1) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => intro ω; simp
    | succ m hm ih =>
      intro ω
      have := h_step ω m hm
      have := ih ω
      omega
  intro k hk
  have hpow_m : Measurable (fun x : ℕ ↦ (x : ℝ) ^ q) :=
    (Real.continuous_rpow_const hq).measurable.comp measurable_from_top
  have haesm : AEStronglyMeasurable (fun ω ↦ (h k ω : ℝ) ^ q) P :=
    (hpow_m.comp (h_meas k)).aestronglyMeasurable
  have hdom_int : Integrable (fun ω ↦ (2 : ℝ) ^ q * ((h 1 ω : ℝ) ^ q + (k : ℝ) ^ q)) P :=
    (h_int1.add (integrable_const ((k : ℝ) ^ q))).const_mul _
  refine hdom_int.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  have hnn : 0 ≤ (h k ω : ℝ) ^ q := Real.rpow_nonneg (Nat.cast_nonneg _) q
  rw [Real.norm_of_nonneg hnn]
  have hcast : (h k ω : ℝ) ≤ (h 1 ω : ℝ) + (k : ℝ) := by
    have := hle k hk ω
    have : ((h k ω : ℕ) : ℝ) ≤ ((h 1 ω + (k - 1) : ℕ) : ℝ) := Nat.cast_le.2 this
    push_cast at this
    have hk_le : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := Nat.cast_le.2 (Nat.sub_le k 1)
    linarith
  have hmax_le : (h k ω : ℝ) ≤ 2 * max (h 1 ω : ℝ) (k : ℝ) := by
    have ha := le_max_left (h 1 ω : ℝ) (k : ℝ)
    have hb := le_max_right (h 1 ω : ℝ) (k : ℝ)
    linarith
  calc (h k ω : ℝ) ^ q ≤ (2 * max (h 1 ω : ℝ) (k : ℝ)) ^ q :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hmax_le hq
    _ = (2 : ℝ) ^ q * (max (h 1 ω : ℝ) (k : ℝ)) ^ q :=
        Real.mul_rpow (by norm_num) (le_max_of_le_left (Nat.cast_nonneg _))
    _ = (2 : ℝ) ^ q * max ((h 1 ω : ℝ) ^ q) ((k : ℝ) ^ q) := by
        rw [Real.rpow_max (Nat.cast_nonneg _) (Nat.cast_nonneg _) hq]
    _ ≤ (2 : ℝ) ^ q * ((h 1 ω : ℝ) ^ q + (k : ℝ) ^ q) := by
        gcongr
        exact max_le (le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg _) _))
          (le_add_of_nonneg_left (Real.rpow_nonneg (Nat.cast_nonneg _) _))

private lemma integrable_sq_traj {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Q : ℕ → Ω → ℝ} (h_meas : ∀ k, Measurable (fun ω ↦ Q k ω))
    (h_nn : ∀ ω k, 1 ≤ k → 0 ≤ Q k ω) {E : ℝ} (hE : 0 ≤ E)
    (h_step : ∀ ω k, 1 ≤ k → Q (k + 1) ω ≤ Q k ω + E)
    (h_int1 : Integrable (fun ω ↦ Q 1 ω ^ 2) P) :
    ∀ k, 1 ≤ k → Integrable (fun ω ↦ Q k ω ^ 2) P := by
  have hle : ∀ k, 1 ≤ k → ∀ ω, Q k ω ≤ Q 1 ω + (k : ℝ) * E := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro ω
      have h0 : (0 : ℝ) ≤ ((1 : ℕ) : ℝ) * E := mul_nonneg (Nat.cast_nonneg 1) hE
      linarith
    | succ m hm ih =>
      intro ω
      have hs := h_step ω m hm
      have him := ih ω
      push_cast
      linarith
  intro k hk
  have haesm : AEStronglyMeasurable (fun ω ↦ Q k ω ^ 2) P :=
    ((h_meas k).pow_const 2).aestronglyMeasurable
  have hdom_int : Integrable (fun ω ↦ 2 * Q 1 ω ^ 2 + 2 * ((k : ℝ) * E) ^ 2) P :=
    (h_int1.const_mul 2).add (integrable_const _)
  refine hdom_int.mono' haesm (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hq0 := h_nn ω k hk
  have hqk := hle k hk ω
  have hsq : Q k ω ^ 2 ≤ (Q 1 ω + (k : ℝ) * E) ^ 2 := by nlinarith
  have h2sq : (Q 1 ω + (k : ℝ) * E) ^ 2 ≤ 2 * Q 1 ω ^ 2 + 2 * ((k : ℝ) * E) ^ 2 := by
    nlinarith [sq_nonneg (Q 1 ω - (k : ℝ) * E)]
  exact hsq.trans h2sq

/-- Exact one-step increment bound for the unit-delay power priority index: for `0 ≤ α`, `0 < p`,
and `h ≥ 1`, `W(h) - W(h - 1) ≤ p * (α * h^p)`. -/
theorem priorityUnit_power_step_sub_le {α p : ℝ} (hα : 0 ≤ α) (hp : 0 < p) {h : ℕ}
    (hh : 1 ≤ h) :
    priorityUnit (powerExtPenalty α p) (h : ℝ) -
      priorityUnit (powerExtPenalty α p) ((h - 1 : ℕ) : ℝ) ≤
    p * (α * (h : ℝ) ^ p) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.2 hh
  have hh_ge1 : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh
  have hs : -1 ≤ -1 / (h : ℝ) := by
    rw [neg_div, neg_le_neg_iff]
    exact div_le_one_of_le₀ hh_ge1 hh_pos.le
  have hp1_ge1 : (1 : ℝ) ≤ p + 1 := by linarith
  have hp1_ne : p + 1 ≠ 0 := by linarith
  have hbern := one_add_mul_self_le_rpow_one_add hs hp1_ge1
  have hbase : 1 + (-1 / (h : ℝ)) = ((h - 1 : ℕ) : ℝ) / (h : ℝ) := by
    rw [Nat.cast_sub hh, Nat.cast_one]
    field_simp [hh_pos.ne']
    ring
  rw [hbase, Real.div_rpow (Nat.cast_nonneg _) hh_pos.le] at hbern
  have hp_eq : (p + 1) * (-1 / (h : ℝ)) = -((p + 1) / (h : ℝ)) := by ring
  rw [hp_eq] at hbern
  have h1 : 1 - ((h - 1 : ℕ) : ℝ) ^ (p + 1) / (h : ℝ) ^ (p + 1) ≤ (p + 1) / (h : ℝ) := by
    linarith
  have hpow_pos : (0 : ℝ) < (h : ℝ) ^ (p + 1) := Real.rpow_pos_of_pos hh_pos (p + 1)
  have hcoeff_nn : 0 ≤ (α * p / (p + 1)) * (h : ℝ) ^ (p + 1) := by positivity
  have h2 := mul_le_mul_of_nonneg_left h1 hcoeff_nn
  have hL : (α * p / (p + 1)) * (h : ℝ) ^ (p + 1) *
      (1 - ((h - 1 : ℕ) : ℝ) ^ (p + 1) / (h : ℝ) ^ (p + 1)) =
      (α * p / (p + 1)) * (h : ℝ) ^ (p + 1) -
        (α * p / (p + 1)) * ((h - 1 : ℕ) : ℝ) ^ (p + 1) := by
    field_simp [hpow_pos.ne', hp1_ne]
  have hR : (α * p / (p + 1)) * (h : ℝ) ^ (p + 1) * ((p + 1) / (h : ℝ)) =
      p * (α * (h : ℝ) ^ p) := by
    rw [Real.rpow_add_one' hh_pos.le hp1_ne]
    field_simp [hh_pos.ne', hp1_ne]
  rw [priorityUnit_powerExtPenalty hp (Nat.cast_nonneg _),
    priorityUnit_powerExtPenalty hp (Nat.cast_nonneg _)]
  linarith

/-- Combined one-step Lyapunov drift-plus-penalty bound for unit-delay power penalties
`f_tilde n = powerExtPenalty (α n) p` (`0 < p`, `0 ≤ α n`), bounding the exact age-potential
increment via `priorityUnit_power_step_sub_le`. -/
theorem combined_drift_maxWeight_unitDelay_power {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ℕ) {V p : ℝ} (hV : 0 ≤ V) (hp : 0 < p) {E_l E_t E_bar α : ι → ℝ}
    (hEl : ∀ n, 0 ≤ E_l n) (hEt : ∀ n, 0 ≤ E_t n) (hα : ∀ n, 0 ≤ α n)
    {h h_next : ι → ℕ} {Q Q_next : ι → ℝ}
    (hh : ∀ n, 1 ≤ h n) (hQ : ∀ n, 0 ≤ Q n)
    (w_l : ι → ℝ := fun n ↦
      priorityUnit (powerExtPenalty (α n) p) (h n) - V * E_l n * Q n)
    (w_t : ι → ℝ := fun n ↦
      priorityUnit (powerExtPenalty (α n) p) (h n) - V * E_t n * Q n)
    (hw_l : ∀ n, w_l n = priorityUnit (powerExtPenalty (α n) p) (h n) - V * E_l n * Q n)
    (hw_t : ∀ n, w_t n = priorityUnit (powerExtPenalty (α n) p) (h n) - V * E_t n * Q n)
    (hstep_h : ∀ n,
      h_next n = aoiStep (h n) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (hstep_Q : ∀ n,
      Q_next n = virtualQueueNext (Q n) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n)))
    {p_l p_t : ι → ℝ} (hp_lp : (p_l, p_t) ∈ lpPolicyFeasible M)
    (hpE : ∀ n, p_l n * E_l n + p_t n * E_t n ≤ E_bar n) :
    let f_tilde : ι → ℝ → ℝ := fun n ↦ powerExtPenalty (α n) p
    (agePotential f_tilde h_next - agePotential f_tilde h) +
        (V / 2) * ∑ n : ι, (Q_next n ^ 2 - Q n ^ 2) ≤
      driftConstant V E_l E_t E_bar +
        p * ∑ n : ι, α n * (h n : ℝ) ^ p -
        ∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n) := by
  intro f_tilde
  let u := maxWeightSchedule Finset.univ w_l w_t M
  have hu_bin : ∀ n, u.1 n + u.2 n ≤ 1 := fun n ↦
    (maxWeightSchedule_binary Finset.univ w_l w_t M n).2.2
  have hage : agePotential f_tilde h_next - agePotential f_tilde h ≤
      p * ∑ n : ι, α n * (h n : ℝ) ^ p -
        ∑ n : ι, priorityUnit (f_tilde n) (h n) * ((u.1 n : ℝ) + (u.2 n : ℝ)) := by
    rw [agePotential_def, agePotential_def, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have hstep_b := priorityUnit_power_step_sub_le (hα n) hp (hh n)
    have h0_pu : priorityUnit (f_tilde n) (0 : ℝ) = 0 := by simp [priorityUnit_def]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hu_bin n) with h0 | h1
    · have hnext_eq : h_next n = h n + 1 := by simp [hstep_h n, u, h0]
      have hu_real : (u.1 n : ℝ) + (u.2 n : ℝ) = 0 := by exact_mod_cast h0
      rw [hnext_eq, Nat.add_sub_cancel, hu_real, mul_zero, sub_zero]
      exact hstep_b
    · have hnext_eq : h_next n = 1 := by simp [hstep_h n, u, h1]
      have hu_real : (u.1 n : ℝ) + (u.2 n : ℝ) = 1 := by exact_mod_cast h1
      rw [hnext_eq, Nat.sub_self, Nat.cast_zero, h0_pu, zero_sub, hu_real, mul_one]
      linarith
  have hQ_drift : (V / 2) * ∑ n : ι, (Q_next n ^ 2 - Q n ^ 2) ≤
      driftConstant V E_l E_t E_bar +
        ∑ n : ι, V * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n) := by
    have hpt : ∀ n, Q_next n ^ 2 - Q n ^ 2 ≤
        max (E_bar n ^ 2) ((max (E_l n) (E_t n) - E_bar n) ^ 2) +
          2 * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n) := fun n ↦ by
      rw [hstep_Q n]
      exact (virtualQueueNext_sq_sub_sq_le _ _ _).trans
        (add_le_add (slotEnergy_sub_sq_le (hEl n) (hEt n) (hu_bin n)) le_rfl)
    have hsum := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun n _ ↦ hpt n) (by positivity : 0 ≤ V / 2)
    rw [Finset.sum_add_distrib, mul_add, ← driftConstant_def] at hsum
    refine hsum.trans_eq ?_
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun n _ ↦ by ring
  have hmw_exp : ∑ n : ι, (w_l n * p_l n + w_t n * p_t n) ≤
      ∑ n : ι, (w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ)) :=
    theorem_thm_MW_ge_lpFeasible M w_l w_t hp_lp
  have hcomb_eq :
      (p * ∑ n : ι, α n * (h n : ℝ) ^ p -
          ∑ n : ι, priorityUnit (f_tilde n) (h n) * ((u.1 n : ℝ) + (u.2 n : ℝ))) +
        (driftConstant V E_l E_t E_bar +
          ∑ n : ι, V * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n)) =
      driftConstant V E_l E_t E_bar +
        p * ∑ n : ι, α n * (h n : ℝ) ^ p -
        ∑ n : ι, (w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ)) -
        ∑ n : ι, V * Q n * E_bar n := by
    have hpair :
        -(∑ n : ι, priorityUnit (f_tilde n) (h n) * ((u.1 n : ℝ) + (u.2 n : ℝ))) +
          ∑ n : ι, V * Q n * (slotEnergy (E_l n) (E_t n) (u.1 n) (u.2 n) - E_bar n) =
        -(∑ n : ι, (w_l n * (u.1 n : ℝ) + w_t n * (u.2 n : ℝ))) -
          ∑ n : ι, V * Q n * E_bar n := by
      rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hw_l n, hw_t n, slotEnergy_def]
      ring
    linarith
  have hp_bound :
      -(∑ n : ι, (w_l n * p_l n + w_t n * p_t n)) - ∑ n : ι, V * Q n * E_bar n ≤
        -∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n) := by
    have hrew : -(∑ n : ι, (w_l n * p_l n + w_t n * p_t n)) - ∑ n : ι, V * Q n * E_bar n =
        -∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n) +
          ∑ n : ι, V * Q n * (p_l n * E_l n + p_t n * E_t n - E_bar n) := by
      have hterm : ∀ n, -(w_l n * p_l n + w_t n * p_t n) - V * Q n * E_bar n =
          -(p_l n + p_t n) * priorityUnit (f_tilde n) (h n) +
            V * Q n * (p_l n * E_l n + p_t n * E_t n - E_bar n) := fun n ↦ by
        rw [hw_l n, hw_t n]; ring
      rw [← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ ↦ by linarith [hterm n]
    rw [hrew]
    have hnonpos : ∑ n : ι, V * Q n * (p_l n * E_l n + p_t n * E_t n - E_bar n) ≤ 0 :=
      Finset.sum_nonpos fun n _ ↦
        mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hV (hQ n)) (sub_nonpos.2 (hpE n))
    linarith
  linarith

/-- Finite-horizon performance inequality comparing the unit-delay Max-Weight schedule against any
**P4** active feasible allocation `(ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar`. -/
theorem finite_horizon_prop2_of_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    {V p : ℝ} (hV : 0 ≤ V) (hp : 0 < p)
    {E_l E_t E_bar α : ι → ℝ} (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n)
    (hEbar_pos : ∀ n, 0 < E_bar n) (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hα : ∀ n, 0 < α n)
    {h : ι → ℕ → Ω → ℕ} {Q : ι → ℕ → Ω → ℝ}
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_Q : ∀ n k, Measurable (fun ω ↦ Q n k ω))
    (h_init_h : ∀ ω n, 1 ≤ h n 1 ω) (h_init_Q : ∀ ω n, 0 ≤ Q n 1 ω)
    (h_int_h1 : ∀ n, Integrable (fun ω ↦ (h n 1 ω : ℝ) ^ (p + 1)) P)
    (h_int_Q1 : ∀ n, Integrable (fun ω ↦ Q n 1 ω ^ 2) P)
    (h_step_h : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (h_step_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n)))
    {ρ_l ρ_t : ι → ℝ} (hfeas : (ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar) :
    let f : ι → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ p
    let f_tilde : ι → ℝ → ℝ := fun n ↦ powerExtPenalty (α n) p
    let L0 : ℝ := ∫ ω, agePotential f_tilde (fun n ↦ h n 1 ω) ∂P +
      (V / 2) * ∑ n : ι, ∫ ω, Q n 1 ω ^ 2 ∂P
    let J := fun K : ℕ ↦ (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P
    let J_feas := p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) f_tilde ρ_l ρ_t
    0 ≤ L0 ∧ ∀ K : ℕ, 1 ≤ K →
      (J K / (p + 1)) ^ (p + 1) ≤
        J_feas * ((driftConstant V E_l E_t E_bar + p * J K + L0 / (K : ℝ)) / p) ^ p := by
  intro f f_tilde L0 J J_feas
  have hf_mono : ∀ n, MonotoneOn (f_tilde n) (Set.Ici 0) := fun n ↦
    (monotone_powerExtPenalty (hα n).le hp.le).monotoneOn _
  have hh_pos : ∀ ω k, 1 ≤ k → ∀ n, 1 ≤ h n k ω := by
    intro ω k hk n
    induction k, hk using Nat.le_induction with
    | base => exact h_init_h ω n
    | succ m hm ih =>
      rw [h_step_h ω m hm n, aoiStep_def]
      split_ifs <;> omega
  have hQ_nn : ∀ ω k, 1 ≤ k → ∀ n, 0 ≤ Q n k ω := by
    intro ω k hk n
    induction k, hk using Nat.le_induction with
    | base => exact h_init_Q ω n
    | succ m hm ih =>
      rw [h_step_Q ω m hm n]
      exact virtualQueueNext_nonneg _ _ _
  have hh_step_le : ∀ n ω k, 1 ≤ k → h n (k + 1) ω ≤ h n k ω + 1 := by
    intro n ω k hk
    rw [h_step_h ω k hk n, aoiStep_def]
    split_ifs <;> omega
  have hint_rpow : ∀ n k, 1 ≤ k → Integrable (fun ω ↦ (h n k ω : ℝ) ^ (p + 1)) P :=
    fun n k hk ↦ integrable_rpow_traj (h_meas_h n) (hh_step_le n) (by linarith) (h_int_h1 n) k hk
  have hQ_step_le : ∀ n ω k, 1 ≤ k → Q n (k + 1) ω ≤ Q n k ω + max (E_l n) (E_t n) := by
    intro n ω k hk
    rw [h_step_Q ω k hk n, virtualQueueNext_def]
    refine max_le ?_ (add_nonneg (hQ_nn ω k hk n) (le_trans (hEl n).le (le_max_left _ _)))
    let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
    let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
    have hbin := (maxWeightSchedule_binary Finset.univ w_l w_t M n).2.2
    have hse := slotEnergy_le_max (E_l n) (E_t n) (hEl n).le hbin
    linarith [hEbar_pos n]
  have hint_Qsq : ∀ n k, 1 ≤ k → Integrable (fun ω ↦ Q n k ω ^ 2) P := fun n k hk ↦
    integrable_sq_traj (h_meas_Q n) (fun ω m hm ↦ hQ_nn ω m hm n)
      (le_trans (hEl n).le (le_max_left _ _)) (hQ_step_le n) (h_int_Q1 n) k hk
  have hint_f : ∀ n k, 1 ≤ k → Integrable (fun ω ↦ f n (h n k ω)) P := by
    intro n k hk
    have hf_m : Measurable (fun x : ℕ ↦ f n x) := measurable_from_top
    have haesm : AEStronglyMeasurable (fun ω ↦ f n (h n k ω)) P :=
      (hf_m.comp (h_meas_h n k)).aestronglyMeasurable
    refine ((hint_rpow n k hk).const_mul (α n)).mono' haesm (Eventually.of_forall fun ω ↦ ?_)
    have h1 : (1 : ℝ) ≤ (h n k ω : ℝ) := by exact_mod_cast hh_pos ω k hk n
    have hpow : (h n k ω : ℝ) ^ p ≤ (h n k ω : ℝ) ^ (p + 1) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    have hfn : 0 ≤ f n (h n k ω) :=
      mul_nonneg (hα n).le (Real.rpow_nonneg (Nat.cast_nonneg _) p)
    rw [Real.norm_of_nonneg hfn]
    exact mul_le_mul_of_nonneg_left hpow (hα n).le
  have hint_conj : ∀ n k, 1 ≤ k →
      Integrable (fun ω ↦ powerConjugate (α n) p (f n (h n k ω))) P := by
    intro n k hk
    have heq : (fun ω ↦ powerConjugate (α n) p (f n (h n k ω))) =
        fun ω ↦ (α n * p / (p + 1)) * (h n k ω : ℝ) ^ (p + 1) := by
      ext ω
      rw [← priorityUnit_power_eq_powerConjugate (hα n) hp (Nat.cast_nonneg _),
        priorityUnit_powerExtPenalty hp (Nat.cast_nonneg _)]
    rw [heq]
    exact (hint_rpow n k hk).const_mul _
  have hint_pu_sub : ∀ n k, 1 ≤ k →
      Integrable (fun ω ↦ priorityUnit (f_tilde n) ((h n k ω - 1 : ℕ) : ℝ)) P := by
    intro n k hk
    have hpu_m : Measurable (fun x : ℕ ↦ priorityUnit (f_tilde n) ((x - 1 : ℕ) : ℝ)) :=
      measurable_from_top
    have haesm : AEStronglyMeasurable
        (fun ω ↦ priorityUnit (f_tilde n) ((h n k ω - 1 : ℕ) : ℝ)) P :=
      (hpu_m.comp (h_meas_h n k)).aestronglyMeasurable
    have heq_dom : ∀ ω, (α n * p / (p + 1)) * (h n k ω : ℝ) ^ (p + 1) =
        priorityUnit (f_tilde n) (h n k ω : ℝ) :=
      fun ω ↦ (priorityUnit_powerExtPenalty hp (Nat.cast_nonneg _)).symm
    have hp1 : 0 < p + 1 := by linarith
    refine ((hint_rpow n k hk).const_mul (α n * p / (p + 1))).mono' haesm
      (Eventually.of_forall fun ω ↦ ?_)
    have hnn : 0 ≤ priorityUnit (f_tilde n) ((h n k ω - 1 : ℕ) : ℝ) :=
      priorityUnit_nonneg (hf_mono n) (Nat.cast_nonneg _)
    rw [Real.norm_of_nonneg hnn, heq_dom ω]
    have hsub_le : ((h n k ω - 1 : ℕ) : ℝ) ≤ (h n k ω : ℝ) :=
      Nat.cast_le.2 (Nat.sub_le _ 1)
    have hmono := priorityLocal_mono (monotone_powerExtPenalty (hα n).le hp.le) 1 0
      (Nat.cast_nonneg (h n k ω - 1)) hsub_le
    simpa [priorityLocal_unit_delay] using hmono
  have hint_age : ∀ k, 1 ≤ k → Integrable (fun ω ↦ agePotential f_tilde (fun n ↦ h n k ω)) P :=
    fun k hk ↦ by
      simp only [agePotential_def]
      exact integrable_finsetSum Finset.univ fun n _ ↦ hint_pu_sub n k hk
  have hL0_nn : 0 ≤ L0 := by
    refine add_nonneg (integral_nonneg fun ω ↦ agePotential_nonneg hf_mono _) ?_
    refine mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ integral_nonneg fun ω ↦
      sq_nonneg _)
  have hp4_conv := p4ActiveFeasible_to_lpPolicyFeasible hEl hEt (fun n ↦ (hEbar_pos n).le)
    hEbar_le hfeas
  rcases hp4_conv with ⟨hp_lp, hp_E, hp_pos, _⟩
  let p_l : ι → ℝ := fun n ↦ ρ_l n * E_bar n / E_l n
  let p_t : ι → ℝ := fun n ↦ ρ_t n * E_bar n / E_t n
  refine ⟨hL0_nn, fun K hK ↦ ?_⟩
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.2 hK
  have hpt_drift : ∀ ω,
      ∑ n : ι, (p_l n + p_t n) * ∑ k ∈ Finset.Icc 1 K, powerConjugate (α n) p (f n (h n k ω)) ≤
        (K : ℝ) * driftConstant V E_l E_t E_bar +
          p * ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) +
          agePotential f_tilde (fun n ↦ h n 1 ω) + (V / 2) * ∑ n : ι, Q n 1 ω ^ 2 := by
    intro ω
    have hslot : ∀ k ∈ Finset.Icc 1 K,
        (agePotential f_tilde (fun n ↦ h n (k + 1) ω) -
            agePotential f_tilde (fun n ↦ h n k ω)) +
          (V / 2) * ∑ n : ι, (Q n (k + 1) ω ^ 2 - Q n k ω ^ 2) ≤
        driftConstant V E_l E_t E_bar +
          p * ∑ n : ι, f n (h n k ω) -
          ∑ n : ι, (p_l n + p_t n) * powerConjugate (α n) p (f n (h n k ω)) := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Icc.1 hk).1
      have hcomb := combined_drift_maxWeight_unitDelay_power M hV hp (fun n ↦ (hEl n).le)
        (fun n ↦ (hEt n).le) (fun n ↦ (hα n).le) (hh_pos ω k hk1) (hQ_nn ω k hk1)
        _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) (h_step_h ω k hk1) (h_step_Q ω k hk1) hp_lp hp_E
      have hconj_eq : ∑ n : ι, (p_l n + p_t n) * priorityUnit (f_tilde n) (h n k ω) =
          ∑ n : ι, (p_l n + p_t n) * powerConjugate (α n) p (f n (h n k ω)) :=
        Finset.sum_congr rfl fun n _ ↦ by
          rw [priorityUnit_power_eq_powerConjugate (hα n) hp (Nat.cast_nonneg _)]
      dsimp only [f, f_tilde] at hcomb hconj_eq ⊢
      rwa [hconj_eq] at hcomb
    have hsum_slot := Finset.sum_le_sum hslot
    have hIcc_eq : Finset.Icc 1 K = Finset.Ico 1 (K + 1) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
    have htel_age : ∑ k ∈ Finset.Icc 1 K,
        (agePotential f_tilde (fun n ↦ h n (k + 1) ω) -
          agePotential f_tilde (fun n ↦ h n k ω)) =
        agePotential f_tilde (fun n ↦ h n (K + 1) ω) -
          agePotential f_tilde (fun n ↦ h n 1 ω) := by
      rw [hIcc_eq]
      exact Finset.sum_Ico_sub (fun k ↦ agePotential f_tilde (fun n ↦ h n k ω))
        (Nat.le_succ_of_le hK)
    have htel_Q : ∑ k ∈ Finset.Icc 1 K, (V / 2) * ∑ n : ι, (Q n (k + 1) ω ^ 2 - Q n k ω ^ 2) =
        (V / 2) * ∑ n : ι, (Q n (K + 1) ω ^ 2 - Q n 1 ω ^ 2) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hIcc_eq]
      exact Finset.sum_Ico_sub (fun k ↦ Q n k ω ^ 2) (Nat.le_succ_of_le hK)
    have hcard : (Finset.Icc 1 K).card = K := by simp
    have hLHS_eq :
        ∑ k ∈ Finset.Icc 1 K,
          ((agePotential f_tilde (fun n ↦ h n (k + 1) ω) -
              agePotential f_tilde (fun n ↦ h n k ω)) +
            (V / 2) * ∑ n : ι, (Q n (k + 1) ω ^ 2 - Q n k ω ^ 2)) =
        (agePotential f_tilde (fun n ↦ h n (K + 1) ω) -
            agePotential f_tilde (fun n ↦ h n 1 ω)) +
          (V / 2) * ∑ n : ι, (Q n (K + 1) ω ^ 2 - Q n 1 ω ^ 2) := by
      rw [Finset.sum_add_distrib, htel_age, htel_Q]
    have hRHS_eq :
        ∑ k ∈ Finset.Icc 1 K,
          (driftConstant V E_l E_t E_bar + p * ∑ n : ι, f n (h n k ω) -
            ∑ n : ι, (p_l n + p_t n) * powerConjugate (α n) p (f n (h n k ω))) =
        (K : ℝ) * driftConstant V E_l E_t E_bar +
          p * ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) -
          ∑ k ∈ Finset.Icc 1 K, ∑ n : ι,
            (p_l n + p_t n) * powerConjugate (α n) p (f n (h n k ω)) := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, hcard, nsmul_eq_mul,
        ← Finset.mul_sum]
    have hswap : ∑ k ∈ Finset.Icc 1 K, ∑ n : ι,
          (p_l n + p_t n) * powerConjugate (α n) p (f n (h n k ω)) =
        ∑ n : ι, (p_l n + p_t n) *
          ∑ k ∈ Finset.Icc 1 K, powerConjugate (α n) p (f n (h n k ω)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [Finset.mul_sum]
    have hage_K : 0 ≤ agePotential f_tilde (fun n ↦ h n (K + 1) ω) :=
      agePotential_nonneg hf_mono _
    have hQ_K : 0 ≤ (V / 2) * ∑ n : ι, Q n (K + 1) ω ^ 2 :=
      mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ sq_nonneg _)
    have hQ_split : (V / 2) * ∑ n : ι, (Q n (K + 1) ω ^ 2 - Q n 1 ω ^ 2) =
        (V / 2) * ∑ n : ι, Q n (K + 1) ω ^ 2 - (V / 2) * ∑ n : ι, Q n 1 ω ^ 2 := by
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hLHS_eq, hRHS_eq, hswap, hQ_split] at hsum_slot
    linarith
  have hint_lhs : Integrable (fun ω ↦ ∑ n : ι, (p_l n + p_t n) *
      ∑ k ∈ Finset.Icc 1 K, powerConjugate (α n) p (f n (h n k ω))) P :=
    integrable_finsetSum Finset.univ fun n _ ↦ (integrable_finsetSum (Finset.Icc 1 K) fun k hk ↦
      hint_conj n k (Finset.mem_Icc.1 hk).1).const_mul _
  have hint_sumf : Integrable (fun ω ↦ ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω)) P :=
    integrable_finsetSum (Finset.Icc 1 K) fun k hk ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_f n k (Finset.mem_Icc.1 hk).1
  have hint_sumQ : Integrable (fun ω ↦ ∑ n : ι, Q n 1 ω ^ 2) P :=
    integrable_finsetSum Finset.univ fun n _ ↦ hint_Qsq n 1 le_rfl
  have hint_rhs : Integrable (fun ω ↦ (K : ℝ) * driftConstant V E_l E_t E_bar +
      p * ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) +
      agePotential f_tilde (fun n ↦ h n 1 ω) + (V / 2) * ∑ n : ι, Q n 1 ω ^ 2) P :=
    (((integrable_const _).add (hint_sumf.const_mul _)).add (hint_age 1 le_rfl)).add
      (hint_sumQ.const_mul _)
  have hint_exp := integral_mono hint_lhs hint_rhs hpt_drift
  have hLHS_int : ∫ ω, (∑ n : ι, (p_l n + p_t n) *
        ∑ k ∈ Finset.Icc 1 K, powerConjugate (α n) p (f n (h n k ω))) ∂P =
      ∑ n : ι, (p_l n + p_t n) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, powerConjugate (α n) p (f n (h n k ω)) ∂P := by
    rw [integral_finsetSum Finset.univ fun n _ ↦
      (integrable_finsetSum (Finset.Icc 1 K) fun k hk ↦
        hint_conj n k (Finset.mem_Icc.1 hk).1).const_mul _]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul, integral_finsetSum (Finset.Icc 1 K) fun k hk ↦
      hint_conj n k (Finset.mem_Icc.1 hk).1]
  have hRHS_int : ∫ ω, ((K : ℝ) * driftConstant V E_l E_t E_bar +
        p * ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) +
        agePotential f_tilde (fun n ↦ h n 1 ω) + (V / 2) * ∑ n : ι, Q n 1 ω ^ 2) ∂P =
      (K : ℝ) * driftConstant V E_l E_t E_bar + p * (K : ℝ) * J K + L0 := by
    have h0 : Integrable (fun _ : Ω ↦ (K : ℝ) * driftConstant V E_l E_t E_bar) P :=
      integrable_const _
    have h1 : Integrable (fun ω ↦ p * ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω)) P :=
      hint_sumf.const_mul _
    have h2 : Integrable (fun ω ↦ agePotential f_tilde (fun n ↦ h n 1 ω)) P :=
      hint_age 1 le_rfl
    have h3 : Integrable (fun ω ↦ (V / 2) * ∑ n : ι, Q n 1 ω ^ 2) P :=
      hint_sumQ.const_mul _
    have ha1 := integral_add ((h0.add h1).add h2) h3
    have ha2 := integral_add (h0.add h1) h2
    have ha3 := integral_add h0 h1
    dsimp only [Pi.add_apply] at ha1 ha2 ha3
    rw [ha1, ha2, ha3, integral_const, probReal_univ, one_smul, integral_const_mul,
      integral_const_mul, integral_finsetSum Finset.univ fun n _ ↦ hint_Qsq n 1 le_rfl]
    have hJ_mul : (K : ℝ) * J K =
        ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P := by
      dsimp only [J]
      field_simp [hKpos.ne']
    rw [← hJ_mul]
    dsimp only [L0]
    ring
  rw [hLHS_int, hRHS_int] at hint_exp
  have hdiv_exp : ∑ n : ι, (p_l n + p_t n) * ((1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, powerConjugate (α n) p (f n (h n k ω)) ∂P) ≤
      driftConstant V E_l E_t E_bar + p * J K + L0 / (K : ℝ) := by
    have hdiv := div_le_div_of_nonneg_right hint_exp hKpos.le
    have hL_eq : (∑ n : ι, (p_l n + p_t n) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, powerConjugate (α n) p (f n (h n k ω)) ∂P) / (K : ℝ) =
        ∑ n : ι, (p_l n + p_t n) * ((1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
          ∫ ω, powerConjugate (α n) p (f n (h n k ω)) ∂P) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun n _ ↦ by ring
    have hR_eq : ((K : ℝ) * driftConstant V E_l E_t E_bar + p * (K : ℝ) * J K + L0) /
          (K : ℝ) =
        driftConstant V E_l E_t E_bar + p * J K + L0 / (K : ℝ) := by
      field_simp [hKpos.ne']
    rwa [hL_eq, hR_eq] at hdiv
  let u : ι → ℝ := fun n ↦
    (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K, ∫ ω, f n (h n k ω) ∂P
  have hu_nn : ∀ n, 0 ≤ u n := fun n ↦ mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ ↦
    integral_nonneg fun ω ↦ mul_nonneg (hα n).le (Real.rpow_nonneg (Nat.cast_nonneg _) p))
  have hJ_sum : J K = ∑ n : ι, u n := by
    dsimp only [J, u]
    rw [← Finset.mul_sum, Finset.sum_comm, integral_finsetSum (Finset.Icc 1 K) fun k hk ↦
      integrable_finsetSum Finset.univ fun n _ ↦ hint_f n k (Finset.mem_Icc.1 hk).1]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    exact integral_finsetSum Finset.univ fun n _ ↦ hint_f n k (Finset.mem_Icc.1 hk).1
  have hjensen : ∀ n, powerConjugate (α n) p (u n) ≤
      (1 / (K : ℝ)) * ∑ k ∈ Finset.Icc 1 K,
        ∫ ω, powerConjugate (α n) p (f n (h n k ω)) ∂P := by
    intro n
    have hconv := convexOn_powerConjugate (hα n) hp
    have hsum_j := hconv.map_sum_le (t := Finset.Icc 1 K)
      (w := fun _ ↦ 1 / (K : ℝ)) (p := fun k ↦ ∫ ω, f n (h n k ω) ∂P)
      (fun _ _ ↦ by positivity)
      (by simp [Finset.sum_const, Nat.card_Icc, one_div, mul_inv_cancel₀ hKpos.ne'])
      (fun k _ ↦ Set.mem_Ici.2 (integral_nonneg fun ω ↦
        mul_nonneg (hα n).le (Real.rpow_nonneg (Nat.cast_nonneg _) p)))
    simp only [smul_eq_mul, ← Finset.mul_sum] at hsum_j
    refine hsum_j.trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ ?_) (by positivity)
    exact hconv.map_integral_le (continuous_powerConjugate hp).continuousOn isClosed_Ici
      (Eventually.of_forall fun ω ↦ Set.mem_Ici.2
        (mul_nonneg (hα n).le (Real.rpow_nonneg (Nat.cast_nonneg _) p)))
      (hint_f n k (Finset.mem_Icc.1 hk).1) (hint_conj n k (Finset.mem_Icc.1 hk).1)
  have hS_le : ∑ n : ι, (p_l n + p_t n) * powerConjugate (α n) p (u n) ≤
      driftConstant V E_l E_t E_bar + p * J K + L0 / (K : ℝ) :=
    (Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hjensen n)
      (hp_pos n (hEbar_pos n)).le).trans hdiv_exp
  have hS_nn : 0 ≤ ∑ n : ι, (p_l n + p_t n) * powerConjugate (α n) p (u n) :=
    Finset.sum_nonneg fun n _ ↦ mul_nonneg (hp_pos n (hEbar_pos n)).le
      (powerConjugate_nonneg (hα n).le hp (hu_nn n))
  have hholder := holder_prop2_step hp hα (fun n ↦ hp_pos n (hEbar_pos n)) hu_nn
  rw [← hJ_sum, ← p4Obj_unit_power_eq hp hEl hEt hEbar_pos hfeas] at hholder
  refine hholder.trans (mul_le_mul_of_nonneg_left ?_ ?_)
  · exact Real.rpow_le_rpow (div_nonneg hS_nn hp.le)
      (div_le_div_of_nonneg_right hS_le hp.le) hp.le
  · exact p4Obj_unit_power_nonneg hp hEl hEt hEbar_pos hα hfeas

/-! ### 2. Asymptotic `limsup` Performance Bounds (`Proposition \ref{prop-2}` & `Remark 2`) -/

private lemma limsup_prop2_of_finite_horizon {J : ℕ → ℝ}
    (hJ_nn : ∀ K, 1 ≤ K → 0 ≤ J K)
    {J_feas B p q L0 : ℝ} (hJf : 0 ≤ J_feas) (hB : 0 ≤ B) (hp : 0 < p) (hq : 0 < q)
    (hL0 : 0 ≤ L0)
    (hfin : ∀ K, 1 ≤ K →
      (J K / (p + 1)) ^ (p + 1) ≤ J_feas * ((B + q * J K + L0 / (K : ℝ)) / p) ^ p) :
    0 ≤ limsup J atTop ∧
      (limsup J atTop / (p + 1)) ^ (p + 1) ≤
        J_feas * ((B + q * limsup J atTop) / p) ^ p := by
  let M_bnd : ℝ := max 1 ((p + 1) ^ (p + 1) * J_feas * ((B + L0 + q) / p) ^ p)
  have hbdd_ev : ∀ᶠ K : ℕ in atTop, J K ≤ M_bnd := by
    refine eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩
    by_cases hJ1 : J K ≤ 1
    · exact hJ1.trans (le_max_left _ _)
    · have hJK_ge1 : 1 ≤ J K := (not_le.1 hJ1).le
      have hJK_pos : 0 < J K := zero_lt_one.trans_le hJK_ge1
      have hK_ge1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
      have hL_le : L0 / (K : ℝ) ≤ L0 := div_le_self hL0 hK_ge1
      have harg_le : (B + q * J K + L0 / (K : ℝ)) / p ≤ ((B + L0 + q) / p) * J K := by
        rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hp]
        have hB_le : B ≤ B * J K := le_mul_of_one_le_right hB hJK_ge1
        have hL_le2 : L0 / (K : ℝ) ≤ L0 * J K := hL_le.trans (le_mul_of_one_le_right hL0 hJK_ge1)
        linarith
      have hfinK := hfin K hK
      have harg_nn : 0 ≤ (B + q * J K + L0 / (K : ℝ)) / p := by positivity
      have hrhs_le : J_feas * ((B + q * J K + L0 / (K : ℝ)) / p) ^ p ≤
          J_feas * (((B + L0 + q) / p) ^ p * J K ^ p) := by
        refine mul_le_mul_of_nonneg_left ?_ hJf
        calc ((B + q * J K + L0 / (K : ℝ)) / p) ^ p
            ≤ (((B + L0 + q) / p) * J K) ^ p := Real.rpow_le_rpow harg_nn harg_le hp.le
          _ = ((B + L0 + q) / p) ^ p * J K ^ p := Real.mul_rpow (by positivity) hJK_pos.le
      have hlhs_eq : (J K / (p + 1)) ^ (p + 1) =
          (J K / (p + 1) ^ (p + 1)) * J K ^ p := by
        rw [Real.div_rpow hJK_pos.le (by linarith), Real.rpow_add_one' hJK_pos.le (by linarith)]
        ring
      have hcomb := hfinK.trans hrhs_le
      rw [hlhs_eq] at hcomb
      have hpow_pos : 0 < J K ^ p := Real.rpow_pos_of_pos hJK_pos p
      have hdiv_le : J K / (p + 1) ^ (p + 1) ≤ J_feas * ((B + L0 + q) / p) ^ p :=
        le_of_mul_le_mul_right (by linarith) hpow_pos
      have hp1_pos : 0 < (p + 1) ^ (p + 1) := Real.rpow_pos_of_pos (by linarith) _
      have hJK_le : J K ≤ (p + 1) ^ (p + 1) * J_feas * ((B + L0 + q) / p) ^ p := by
        rw [div_le_iff₀ hp1_pos] at hdiv_le
        linarith
      exact hJK_le.trans (le_max_right _ _)
  have hbdd : IsBoundedUnder (· ≤ ·) atTop J := ⟨M_bnd, hbdd_ev⟩
  have hcob : IsCoboundedUnder (· ≤ ·) atTop J :=
    isCoboundedUnder_le_of_eventually_le atTop (x := 0) (eventually_atTop.2 ⟨1, hJ_nn⟩)
  have hlim_nn : 0 ≤ limsup J atTop := by
    refine le_limsup_of_frequently_le ?_ hbdd
    exact (eventually_atTop.2 ⟨1, hJ_nn⟩).frequently
  refine ⟨hlim_nn, ?_⟩
  rcases eq_or_lt_of_le hlim_nn with hzero | hpos
  · rw [← hzero, zero_div, Real.zero_rpow (by linarith)]
    positivity
  · have heps : ∀ ε : ℝ, 0 < ε → ε < limsup J atTop →
        ((limsup J atTop - ε) / (p + 1)) ^ (p + 1) ≤
          J_feas * ((B + q * limsup J atTop) / p) ^ p := by
      intro ε hε hε_lt
      have hdel : ∀ δ : ℝ, 0 < δ →
          ((limsup J atTop - ε) / (p + 1)) ^ (p + 1) ≤
            J_feas * ((B + q * (limsup J atTop + δ) + δ) / p) ^ p := by
        intro δ hδ
        have hfreq : ∃ᶠ K in atTop, limsup J atTop - ε < J K :=
          frequently_lt_of_lt_limsup hcob (by linarith)
        have hev1 : ∀ᶠ K in atTop, J K < limsup J atTop + δ :=
          eventually_lt_add_pos_of_limsup_le hbdd le_rfl hδ
        have hev2 : ∀ᶠ K : ℕ in atTop, L0 / (K : ℝ) < δ := by
          have htend : Tendsto (fun K : ℕ ↦ L0 / (K : ℝ)) atTop (𝓝 0) :=
            tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
          exact htend.eventually (gt_mem_nhds hδ)
        have hev3 : ∀ᶠ K : ℕ in atTop, 1 ≤ K := eventually_atTop.2 ⟨1, fun _ hk ↦ hk⟩
        have hjoint : ∃ᶠ K : ℕ in atTop,
            limsup J atTop - ε < J K ∧ J K < limsup J atTop + δ ∧ L0 / (K : ℝ) < δ ∧ 1 ≤ K :=
          hfreq.and_eventually (hev1.and (hev2.and hev3))
        obtain ⟨K, hlo, hhi, hL_lt, hK1⟩ := hjoint.exists
        have hJK0 : 0 ≤ J K := hJ_nn K hK1
        have hL_nn : 0 ≤ (limsup J atTop - ε) / (p + 1) := by
          have : 0 ≤ limsup J atTop - ε := by linarith
          positivity
        calc ((limsup J atTop - ε) / (p + 1)) ^ (p + 1)
            ≤ (J K / (p + 1)) ^ (p + 1) :=
              Real.rpow_le_rpow hL_nn (div_le_div_of_nonneg_right hlo.le (by linarith))
                (by linarith)
          _ ≤ J_feas * ((B + q * J K + L0 / (K : ℝ)) / p) ^ p := hfin K hK1
          _ ≤ J_feas * ((B + q * (limsup J atTop + δ) + δ) / p) ^ p := by
              refine mul_le_mul_of_nonneg_left ?_ hJf
              refine Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_right ?_ hp.le) hp.le
              linarith [mul_le_mul_of_nonneg_left hhi.le hq.le]
      let φ : ℝ → ℝ := fun δ ↦ J_feas * ((B + q * (limsup J atTop + δ) + δ) / p) ^ p
      have hφ_cont : Continuous φ :=
        continuous_const.mul ((Real.continuous_rpow_const hp.le).comp
          (((continuous_const.add (continuous_const.mul (continuous_const.add continuous_id))).add
            continuous_id).div_const p))
      have hev_del : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
          ((limsup J atTop - ε) / (p + 1)) ^ (p + 1) ≤ φ δ :=
        eventually_nhdsWithin_iff.2 (Eventually.of_forall fun δ hδ ↦ hdel δ hδ)
      have hle_t := ge_of_tendsto (hφ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        hev_del
      simpa [φ] using hle_t
    let ψ : ℝ → ℝ := fun ε ↦ ((limsup J atTop - ε) / (p + 1)) ^ (p + 1)
    have hψ_cont : Continuous ψ :=
      (Real.continuous_rpow_const (by linarith : 0 ≤ p + 1)).comp
        ((continuous_const.sub continuous_id).div_const _)
    have hev_eps : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ψ ε ≤ J_feas * ((B + q * limsup J atTop) / p) ^ p := by
      exact eventually_nhdsWithin_iff.2
        ((eventually_nhds_iff.2 ⟨Set.Iio (limsup J atTop), fun x hx hx0 ↦
          heps x hx0 hx, isOpen_Iio, hpos⟩).mono fun x hx hx0 ↦ hx hx0)
    have hle_e := le_of_tendsto (hψ_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) hev_eps
    simpa [ψ] using hle_e

/-- General unit-delay Max-Weight performance bound against any **P4** active feasible point
`(ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar` for any `0 < p` and `E_bar n ≤ min (E_l n) (E_t n)`. -/
theorem proposition_prop_2_of_feasible {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    {V p : ℝ} (hV : 0 ≤ V) (hp : 0 < p)
    {E_l E_t E_bar α : ι → ℝ} (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n)
    (hEbar_pos : ∀ n, 0 < E_bar n) (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hα : ∀ n, 0 < α n)
    {h : ι → ℕ → Ω → ℕ} {Q : ι → ℕ → Ω → ℝ}
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_Q : ∀ n k, Measurable (fun ω ↦ Q n k ω))
    (h_init_h : ∀ ω n, 1 ≤ h n 1 ω) (h_init_Q : ∀ ω n, 0 ≤ Q n 1 ω)
    (h_int_h1 : ∀ n, Integrable (fun ω ↦ (h n 1 ω : ℝ) ^ (p + 1)) P)
    (h_int_Q1 : ∀ n, Integrable (fun ω ↦ Q n 1 ω ^ 2) P)
    (h_step_h : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (h_step_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n)))
    {ρ_l ρ_t : ι → ℝ} (hfeas : (ρ_l, ρ_t) ∈ p4ActiveFeasible M E_t E_bar) :
    let f : ι → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ p
    let f_tilde : ι → ℝ → ℝ := fun n ↦ powerExtPenalty (α n) p
    let J_MW : ℝ := limsup (fun K : ℕ ↦
      (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P) atTop
    let J_feas : ℝ := p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0)
      (fun _ ↦ 0) f_tilde ρ_l ρ_t
    0 ≤ J_MW ∧
      (J_MW / (p + 1)) ^ (p + 1) ≤
        J_feas * ((driftConstant V E_l E_t E_bar + p * J_MW) / p) ^ p := by
  intro f f_tilde J_MW J_feas
  obtain ⟨hL0_nn, hfin⟩ := finite_horizon_prop2_of_feasible M hV hp hEl hEt hEbar_pos hEbar_le
    hα h_meas_h h_meas_Q h_init_h h_init_Q h_int_h1 h_int_Q1 h_step_h h_step_Q hfeas
  have hJ_nn : ∀ K : ℕ, 1 ≤ K → 0 ≤ (1 / (K : ℝ)) *
      ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P := fun K _ ↦
    mul_nonneg (by positivity) (integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦
      Finset.sum_nonneg fun n _ ↦ mul_nonneg (hα n).le (Real.rpow_nonneg (Nat.cast_nonneg _) p))
  have hJf_nn : 0 ≤ J_feas :=
    p4Obj_unit_power_nonneg hp hEl hEt hEbar_pos hα hfeas
  have hB_nn : 0 ≤ driftConstant V E_l E_t E_bar := by
    rw [driftConstant_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ le_max_of_le_left (sq_nonneg _))
  exact limsup_prop2_of_finite_horizon hJ_nn hJf_nn hB_nn hp hp hL0_nn hfin

/-- **Repaired Proposition 1 (`\label{prop-2}`, `3-Policy.tex:183-193`)** for all `0 < p` and
`E_bar n ≤ min (E_l n) (E_t n)` using the sharp drift constant `driftConstant`. -/
theorem proposition_prop_2 {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    {V p : ℝ} (hV : 0 ≤ V) (hp : 0 < p)
    {E_l E_t E_bar α : ι → ℝ} (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n)
    (hEbar_pos : ∀ n, 0 < E_bar n) (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hα : ∀ n, 0 < α n)
    {h : ι → ℕ → Ω → ℕ} {Q : ι → ℕ → Ω → ℝ}
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_Q : ∀ n k, Measurable (fun ω ↦ Q n k ω))
    (h_init_h : ∀ ω n, 1 ≤ h n 1 ω) (h_init_Q : ∀ ω n, 0 ≤ Q n 1 ω)
    (h_int_h1 : ∀ n, Integrable (fun ω ↦ (h n 1 ω : ℝ) ^ (p + 1)) P)
    (h_int_Q1 : ∀ n, Integrable (fun ω ↦ Q n 1 ω ^ 2) P)
    (h_step_h : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (h_step_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n))) :
    let f : ι → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ p
    let J_MW : ℝ := limsup (fun K : ℕ ↦
      (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P) atTop
    let J_star : ℝ := p4UnitPowerInf M E_l E_t E_bar α p
    let B : ℝ := driftConstant V E_l E_t E_bar
    0 ≤ J_MW ∧ 0 ≤ J_star ∧ (J_MW / (p + 1)) ^ (p + 1) ≤ J_star * (B / p + J_MW) ^ p := by
  intro f J_MW J_star B
  have hne : ((fun ρ : (ι → ℝ) × (ι → ℝ) ↦
      p4Obj E_l E_t E_bar (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
        (fun n ↦ powerExtPenalty (α n) p) ρ.1 ρ.2) '' p4ActiveFeasible M E_t E_bar).Nonempty :=
    (p4UnitPowerInf_nonempty M E_t E_bar).image _
  have hJ_star_nn : 0 ≤ J_star := by
    dsimp only [J_star]
    rw [p4UnitPowerInf_def]
    exact le_csInf hne (by
      rintro y ⟨⟨ρ_l, ρ_t⟩, hfeas, rfl⟩
      exact p4Obj_unit_power_nonneg hp hEl hEt hEbar_pos hα hfeas)
  obtain ⟨⟨ρ_l0, ρ_t0⟩, hfeas0⟩ := p4UnitPowerInf_nonempty M E_t E_bar
  have hMW0 := proposition_prop_2_of_feasible M hV hp hEl hEt hEbar_pos hEbar_le hα
    h_meas_h h_meas_Q h_init_h h_init_Q h_int_h1 h_int_Q1 h_step_h h_step_Q hfeas0
  have hJ_MW_nn : 0 ≤ J_MW := hMW0.1
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    rw [driftConstant_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ le_max_of_le_left (sq_nonneg _))
  refine ⟨hJ_MW_nn, hJ_star_nn, ?_⟩
  have hfac_eq : (B + p * J_MW) / p = B / p + J_MW := by
    field_simp [hp.ne']
  by_cases hfac : (B / p + J_MW) ^ p = 0
  · rw [hfac, mul_zero]
    have hb0 := hMW0.2
    rw [hfac_eq, hfac, mul_zero] at hb0
    exact hb0
  · have hfac_pos : 0 < (B / p + J_MW) ^ p :=
      lt_of_le_of_ne (Real.rpow_nonneg (add_nonneg (div_nonneg hB_nn hp.le) hJ_MW_nn) p)
        (Ne.symm hfac)
    rw [← div_le_iff₀ hfac_pos]
    dsimp only [J_star]
    rw [p4UnitPowerInf_def]
    refine le_csInf hne ?_
    rintro y ⟨⟨ρ_l, ρ_t⟩, hfeas, rfl⟩
    have hMW := (proposition_prop_2_of_feasible M hV hp hEl hEt hEbar_pos hEbar_le hα
      h_meas_h h_meas_Q h_init_h h_init_Q h_int_h1 h_int_Q1 h_step_h h_step_Q hfeas).2
    rw [hfac_eq] at hMW
    exact (div_le_iff₀ hfac_pos).2 hMW

/-- Specialization of `proposition_prop_2` with the paper's drift constant `driftConstantPaper`
for all `0 < p` when `E_bar n ≤ (1/2) * max (E_l n) (E_t n)` and
`E_bar n ≤ min (E_l n) (E_t n)`. -/
theorem proposition_prop_2_paperB {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    {V p : ℝ} (hV : 0 ≤ V) (hp : 0 < p)
    {E_l E_t E_bar α : ι → ℝ} (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n)
    (hEbar_pos : ∀ n, 0 < E_bar n) (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hEbar_half : ∀ n, E_bar n ≤ (1 / 2 : ℝ) * max (E_l n) (E_t n))
    (hα : ∀ n, 0 < α n)
    {h : ι → ℕ → Ω → ℕ} {Q : ι → ℕ → Ω → ℝ}
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_Q : ∀ n k, Measurable (fun ω ↦ Q n k ω))
    (h_init_h : ∀ ω n, 1 ≤ h n 1 ω) (h_init_Q : ∀ ω n, 0 ≤ Q n 1 ω)
    (h_int_h1 : ∀ n, Integrable (fun ω ↦ (h n 1 ω : ℝ) ^ (p + 1)) P)
    (h_int_Q1 : ∀ n, Integrable (fun ω ↦ Q n 1 ω ^ 2) P)
    (h_step_h : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (h_step_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n))) :
    let f : ι → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ p
    let J_MW : ℝ := limsup (fun K : ℕ ↦
      (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P) atTop
    let J_star : ℝ := p4UnitPowerInf M E_l E_t E_bar α p
    let B_paper : ℝ := driftConstantPaper V E_l E_t E_bar
    0 ≤ J_MW ∧ 0 ≤ J_star ∧ (J_MW / (p + 1)) ^ (p + 1) ≤ J_star * (B_paper / p + J_MW) ^ p := by
  have hmain := proposition_prop_2 M hV hp hEl hEt hEbar_pos hEbar_le hα h_meas_h h_meas_Q
    h_init_h h_init_Q h_int_h1 h_int_Q1 h_step_h h_step_Q
  rwa [driftConstant_eq_paper V hEbar_half (fun n ↦ (hEbar_pos n).le)] at hmain

/-- Convergence corollary matching `Appendix.tex:313,364-366` for all `0 < p`: when each device's
expected time-averaged penalty converges to `J_n n`, `J_MW = ∑ n, J_n n`. -/
theorem proposition_prop_2_limit_cor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    {V p : ℝ} (hV : 0 ≤ V) (hp : 0 < p)
    {E_l E_t E_bar α : ι → ℝ} (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n)
    (hEbar_pos : ∀ n, 0 < E_bar n) (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hα : ∀ n, 0 < α n)
    {h : ι → ℕ → Ω → ℕ} {Q : ι → ℕ → Ω → ℝ}
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_Q : ∀ n k, Measurable (fun ω ↦ Q n k ω))
    (h_init_h : ∀ ω n, 1 ≤ h n 1 ω) (h_init_Q : ∀ ω n, 0 ≤ Q n 1 ω)
    (h_int_h1 : ∀ n, Integrable (fun ω ↦ (h n 1 ω : ℝ) ^ (p + 1)) P)
    (h_int_Q1 : ∀ n, Integrable (fun ω ↦ Q n 1 ω ^ 2) P)
    (h_step_h : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (h_step_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) p
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n)))
    {J_n : ι → ℝ}
    (h_lim : ∀ n, Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) *
      ∫ ω, ∑ k ∈ Finset.Icc 1 K, α n * (h n k ω : ℝ) ^ p ∂P) atTop (𝓝 (J_n n))) :
    let J_MW : ℝ := ∑ n : ι, J_n n
    let J_star : ℝ := p4UnitPowerInf M E_l E_t E_bar α p
    let B : ℝ := driftConstant V E_l E_t E_bar
    (J_MW / (p + 1)) ^ (p + 1) ≤ J_star * (B / p + J_MW) ^ p := by
  intro J_MW J_star B
  have hh_pos : ∀ ω k, 1 ≤ k → ∀ n, 1 ≤ h n k ω := fun ω k hk n ↦ by
    induction k, hk using Nat.le_induction with
    | base => exact h_init_h ω n
    | succ m hm ih => rw [h_step_h ω m hm n, aoiStep_def]; split_ifs <;> omega
  have hint_f : ∀ n k, 1 ≤ k → Integrable (fun ω ↦ α n * (h n k ω : ℝ) ^ p) P := fun n k hk ↦ by
    have hstep_n : ∀ ω m, 1 ≤ m → h n (m + 1) ω ≤ h n m ω + 1 := fun ω m hm ↦ by
      rw [h_step_h ω m hm n, aoiStep_def]; split_ifs <;> omega
    have hr := integrable_rpow_traj (h_meas_h n) hstep_n (by linarith) (h_int_h1 n) k hk
    have hf_m : Measurable (fun x : ℕ ↦ α n * (x : ℝ) ^ p) := measurable_from_top
    have haesm : AEStronglyMeasurable (fun ω ↦ α n * (h n k ω : ℝ) ^ p) P :=
      (hf_m.comp (h_meas_h n k)).aestronglyMeasurable
    refine (hr.const_mul (α n)).mono' haesm (Eventually.of_forall fun ω ↦ ?_)
    have h1 : (1 : ℝ) ≤ (h n k ω : ℝ) := by exact_mod_cast hh_pos ω k hk n
    have hpow : (h n k ω : ℝ) ^ p ≤ (h n k ω : ℝ) ^ (p + 1) :=
      Real.rpow_le_rpow_of_exponent_le h1 (by linarith)
    rw [Real.norm_of_nonneg (mul_nonneg (hα n).le (Real.rpow_nonneg (Nat.cast_nonneg _) p))]
    exact mul_le_mul_of_nonneg_left hpow (hα n).le
  have htend_tot : Tendsto (fun K : ℕ ↦ (1 / (K : ℝ)) *
      ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, α n * (h n k ω : ℝ) ^ p ∂P) atTop (𝓝 J_MW) := by
    have hsum_t : Tendsto (fun K : ℕ ↦ ∑ n : ι, (1 / (K : ℝ)) *
        ∫ ω, ∑ k ∈ Finset.Icc 1 K, α n * (h n k ω : ℝ) ^ p ∂P) atTop (𝓝 (∑ n : ι, J_n n)) :=
      tendsto_finsetSum Finset.univ fun n _ ↦ h_lim n
    refine hsum_t.congr' (eventually_atTop.2 ⟨1, fun K hK ↦ ?_⟩)
    rw [← Finset.mul_sum]
    congr 1
    rw [← integral_finsetSum Finset.univ fun n _ ↦
      integrable_finsetSum (Finset.Icc 1 K) fun k hk ↦ hint_f n k (Finset.mem_Icc.1 hk).1]
    congr 1
    ext ω
    exact Finset.sum_comm
  have hmain := (proposition_prop_2 M hV hp hEl hEt hEbar_pos hEbar_le hα h_meas_h h_meas_Q
    h_init_h h_init_Q h_int_h1 h_int_Q1 h_step_h h_step_Q).2.2
  rwa [htend_tot.limsup_eq] at hmain

private lemma linear_performance_ratio_of_sq_ineq {J_MW J_star B : ℝ}
    (hB : 0 ≤ B) (hineq : (J_MW / 2) ^ 2 ≤ J_star * (B + J_MW)) :
    (J_MW - 2 * J_star) ^ 2 ≤ 4 * J_star * (B + J_star) ∧
    (0 < J_star → J_MW / J_star ≤ 2 + 2 * Real.sqrt (B / J_star + 1)) := by
  have hsq : (J_MW - 2 * J_star) ^ 2 ≤ 4 * J_star * (B + J_star) := by nlinarith
  refine ⟨hsq, fun hpos ↦ ?_⟩
  have hrad_nn : 0 ≤ B / J_star + 1 := add_nonneg (div_nonneg hB hpos.le) zero_le_one
  have hrhs_sq : 4 * J_star * (B + J_star) = (2 * J_star * Real.sqrt (B / J_star + 1)) ^ 2 := by
    calc 4 * J_star * (B + J_star) = 4 * J_star ^ 2 * (B / J_star + 1) := by
          field_simp [hpos.ne']
      _ = 4 * J_star ^ 2 * (Real.sqrt (B / J_star + 1)) ^ 2 := by
          rw [Real.sq_sqrt hrad_nn]
      _ = (2 * J_star * Real.sqrt (B / J_star + 1)) ^ 2 := by ring
  have hdiff_le : J_MW - 2 * J_star ≤ 2 * J_star * Real.sqrt (B / J_star + 1) := by
    nlinarith [sq_nonneg (J_MW - 2 * J_star), hsq, hrhs_sq,
      mul_nonneg (mul_nonneg zero_le_two hpos.le) (Real.sqrt_nonneg (B / J_star + 1))]
  rw [div_le_iff₀ hpos]
  linarith

/-- **Remark 2 (`3-Policy.tex:197-207`)**: when `p = 1` (linear AoI penalty), the Max-Weight
policy satisfies `(J_MW - 2 * J*)^2 ≤ 4 * J* * (B + J*)` and, for nonempty device set `ι`,
`J_MW / J* ≤ 2 + 2 * Real.sqrt (B / J* + 1)`. -/
theorem remark_linear_performance_ratio {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    {V : ℝ} (hV : 0 ≤ V)
    {E_l E_t E_bar α : ι → ℝ} (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n)
    (hEbar_pos : ∀ n, 0 < E_bar n) (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hα : ∀ n, 0 < α n)
    {h : ι → ℕ → Ω → ℕ} {Q : ι → ℕ → Ω → ℝ}
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_Q : ∀ n k, Measurable (fun ω ↦ Q n k ω))
    (h_init_h : ∀ ω n, 1 ≤ h n 1 ω) (h_init_Q : ∀ ω n, 0 ≤ Q n 1 ω)
    (h_int_h1 : ∀ n, Integrable (fun ω ↦ (h n 1 ω : ℝ) ^ ((1 : ℝ) + 1)) P)
    (h_int_Q1 : ∀ n, Integrable (fun ω ↦ Q n 1 ω ^ 2) P)
    (h_step_h : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) 1
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (h_step_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) 1
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n))) :
    let f : ι → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ (1 : ℝ)
    let J_MW : ℝ := limsup (fun K : ℕ ↦
      (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P) atTop
    let J_star : ℝ := p4UnitPowerInf M E_l E_t E_bar α 1
    let B : ℝ := driftConstant V E_l E_t E_bar
    (J_MW - 2 * J_star) ^ 2 ≤ 4 * J_star * (B + J_star) ∧
      J_MW / J_star ≤ 2 + 2 * Real.sqrt (B / J_star + 1) := by
  intro f J_MW J_star B
  have hprop := proposition_prop_2 M hV (p := 1) one_pos hEl hEt hEbar_pos hEbar_le hα
    h_meas_h h_meas_Q h_init_h h_init_Q h_int_h1 h_int_Q1 h_step_h h_step_Q
  have hB_nn : 0 ≤ B := by
    dsimp only [B]
    rw [driftConstant_def]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun n _ ↦ le_max_of_le_left (sq_nonneg _))
  have hineq : (J_MW / 2) ^ 2 ≤ J_star * (B + J_MW) := by
    have hp2 := hprop.2.2
    dsimp only at hp2
    rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Nat.cast_two, div_one,
      Real.rpow_one] at hp2
    exact hp2
  have hpos := p4_unit_delay_inf_pos M one_pos hEl hEt hEbar_pos hα
  have hres := linear_performance_ratio_of_sq_ineq hB_nn hineq
  exact ⟨hres.1, hres.2 hpos⟩

/-- Specialization of `remark_linear_performance_ratio` using `driftConstantPaper` when
`E_bar n ≤ (1/2) * max (E_l n) (E_t n)` for all `n`. -/
theorem remark_linear_performance_ratio_paperB {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (M : ℕ)
    {V : ℝ} (hV : 0 ≤ V)
    {E_l E_t E_bar α : ι → ℝ} (hEl : ∀ n, 0 < E_l n) (hEt : ∀ n, 0 < E_t n)
    (hEbar_pos : ∀ n, 0 < E_bar n) (hEbar_le : ∀ n, E_bar n ≤ min (E_l n) (E_t n))
    (hEbar_half : ∀ n, E_bar n ≤ (1 / 2 : ℝ) * max (E_l n) (E_t n))
    (hα : ∀ n, 0 < α n)
    {h : ι → ℕ → Ω → ℕ} {Q : ι → ℕ → Ω → ℝ}
    (h_meas_h : ∀ n k, Measurable (fun ω ↦ h n k ω))
    (h_meas_Q : ∀ n k, Measurable (fun ω ↦ Q n k ω))
    (h_init_h : ∀ ω n, 1 ≤ h n 1 ω) (h_init_Q : ∀ ω n, 0 ≤ Q n 1 ω)
    (h_int_h1 : ∀ n, Integrable (fun ω ↦ (h n 1 ω : ℝ) ^ ((1 : ℝ) + 1)) P)
    (h_int_Q1 : ∀ n, Integrable (fun ω ↦ Q n 1 ω ^ 2) P)
    (h_step_h : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) 1
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      h n (k + 1) ω = aoiStep (h n k ω) 1
        (decide ((maxWeightSchedule Finset.univ w_l w_t M).1 n +
          (maxWeightSchedule Finset.univ w_l w_t M).2 n = 1)))
    (h_step_Q : ∀ ω k, 1 ≤ k → ∀ n,
      let f_tilde := fun m ↦ powerExtPenalty (α m) 1
      let w_l := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_l m * Q m k ω
      let w_t := fun m ↦ priorityUnit (f_tilde m) (h m k ω) - V * E_t m * Q m k ω
      Q n (k + 1) ω = virtualQueueNext (Q n k ω) (E_bar n)
        (slotEnergy (E_l n) (E_t n)
          ((maxWeightSchedule Finset.univ w_l w_t M).1 n)
          ((maxWeightSchedule Finset.univ w_l w_t M).2 n))) :
    let f : ι → ℕ → ℝ := fun n x ↦ α n * (x : ℝ) ^ (1 : ℝ)
    let J_MW : ℝ := limsup (fun K : ℕ ↦
      (1 / (K : ℝ)) * ∫ ω, ∑ k ∈ Finset.Icc 1 K, ∑ n : ι, f n (h n k ω) ∂P) atTop
    let J_star : ℝ := p4UnitPowerInf M E_l E_t E_bar α 1
    let B_paper : ℝ := driftConstantPaper V E_l E_t E_bar
    (J_MW - 2 * J_star) ^ 2 ≤ 4 * J_star * (B_paper + J_star) ∧
      J_MW / J_star ≤ 2 + 2 * Real.sqrt (B_paper / J_star + 1) := by
  have hmain := remark_linear_performance_ratio M hV hEl hEt hEbar_pos hEbar_le hα
    h_meas_h h_meas_Q h_init_h h_init_Q h_int_h1 h_int_Q1 h_step_h h_step_Q
  rwa [driftConstant_eq_paper V hEbar_half (fun n ↦ (hEbar_pos n).le)] at hmain

end
end

end Papers.arxiv_2310_18895
