module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mateusz Basiak, Marcin Bienkowski,
   Agnieszka Tatarczuk, "An Improved Deterministic Algorithm for the Online Min-Sum Set Cover
   Problem", arXiv:2306.17755, https://arxiv.org/abs/2306.17755. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17755.Static
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis in the Dynamic Scenario (Section 5 and Appendix B)

This module formalizes Section 5 and Appendix B of Basiak, Bienkowski, and Tatarczuk
(`arXiv:2306.17755`): the `4`-approximation of any offline schedule by an MTF-based schedule
(Lemma 11, `lem:mtf_opt`), the Stage 2 amortized potential bound when `OFF ∈ MTFB` moves an
element to the front (Lemma 12, `lem:delta_phi_when_opt_moves`), and the strict
`O(r^2)`-competitiveness of `\DLM` in the dynamic scenario (Theorem 13, `thm:DLMDO`).

For Lemma 11 (`lem:mtf_opt`), we directly reuse the Sleator–Tarjan amortized inversion inequality
`Cslib.DataStructure.ListUpdate.inversions_moveToFront_le` and triangle inequality
`Cslib.DataStructure.ListUpdate.inversions_triangle` from `CslibFrontier`.

## Main results

* `Papers.arxiv_2306_17755.exists_mtfBased_le_four_mul`: Lemma 11 (`lem:mtf_opt`) — for any
  valid offline schedule `OFF`, there exists an MTF-based schedule `OFF* ∈ MTFB` with
  `cost(OFF*) ≤ 4 · cost(OFF)`.
* `Papers.arxiv_2306_17755.stage2_amortized_cost`: Lemma 12 (`lem:delta_phi_when_opt_moves`) —
  moving `z` to the front of `OFF`'s list satisfies `ΔΦ + ΔΨ ≤ 8 β · 2^κ · ΔOFF`.
* `Papers.arxiv_2306_17755.dlmWith_mtfBased_competitive`: strict `8 β · 2^κ`-competitiveness of
  `DLM` against any `OFF ∈ MTFB`.
* `Papers.arxiv_2306_17755.dlmWith_isCompetitive_explicit`,
  `Papers.arxiv_2306_17755.dlmWith_isCompetitive`,
  `Papers.arxiv_2306_17755.dlm_dynamic_competitive`: Theorem 13 (`thm:DLMDO`) — `DLM` is
  strictly `O(r^2)`-competitive (`IsCompetitive (60000 * r^2) 0`) in the dynamic scenario.
-/

public section

namespace Papers.arxiv_2306_17755

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

section DynamicAnalysis

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ### Lemma 11 (`lem:mtf_opt`) via Sleator–Tarjan from `CslibFrontier` -/

/-- Potential-form induction for Lemma 11 (`lem:mtf_opt`): starting from arrangements `m₀` and
`s₀`, for any valid offline schedule `offStates` from `s₀`, there exists an MTF-based schedule
`mtfStates` from `m₀` satisfying
`cost(mtfStates) + 2 · inv(final_mtf, final_off) ≤ 4 · cost(offStates) + 2 · inv(m₀, s₀)`. -/
private theorem exists_mtfBased_potential {r : ℕ} {m₀ s₀ : List α}
    (hm₀ : IsArrangement m₀) (hs₀ : IsArrangement s₀)
    {reqs : List (MSSCRequest α r)} {offStates : List (List α)}
    (hv : (msscProblem α r).ValidSchedule s₀ reqs offStates) :
    ∃ mtfStates : List (List α),
      IsMTFBasedSchedule m₀ reqs mtfStates ∧
        (msscProblem α r).scheduleCost m₀ reqs mtfStates +
            2 * inversions ((msscProblem α r).finalState m₀ mtfStates)
              ((msscProblem α r).finalState s₀ offStates) ≤
          4 * (msscProblem α r).scheduleCost s₀ reqs offStates + 2 * inversions m₀ s₀ := by
  induction hv using Problem.ValidSchedule.induction (P := msscProblem α r) generalizing m₀ with
  | nil s₀ =>
    exact ⟨[], trivial, by
      change 0 + 2 * inversions m₀ s₀ ≤ 4 * 0 + 2 * inversions m₀ s₀
      omega⟩
  | cons s₀ R rs s' ss hstep _ ih =>
    set x := firstElem s₀ R
    have hxR : x ∈ R.items := firstElem_mem hs₀ R
    have hpos_s₀ : pos s₀ x = accessCostStep s₀ R := pos_firstElem_eq_accessCostStep hs₀ R
    set m' := moveToFront x m₀
    have hm' : IsArrangement m' := isArrangement_moveToFront hm₀ x
    obtain ⟨mtfRest, hmtfRest, hbound⟩ := ih hm' hstep.2
    refine ⟨m' :: mtfRest, ⟨⟨x, hxR, rfl⟩, hmtfRest⟩, ?_⟩
    have hacc_m₀ : accessCostStep m₀ R ≤ m₀.idxOf x + 1 := accessCostStep_le_of_mem m₀ R hxR
    have hinv_m₀ : inversions m₀ m' = m₀.idxOf x := inversions_moveToFront hm₀ x
    have hst : m₀.idxOf x + 1 + inversions m' s₀ ≤ 2 * (s₀.idxOf x + 1) - 1 + inversions m₀ s₀ :=
      inversions_moveToFront_le hm₀ hs₀ x
    have htri := inversions_triangle m' hs₀ s'
    change msscStepCost m₀ R m' + (msscProblem α r).scheduleCost m' rs mtfRest +
        2 * inversions ((msscProblem α r).finalState m' mtfRest)
          ((msscProblem α r).finalState s' ss) ≤
      4 * (msscStepCost s₀ R s' + (msscProblem α r).scheduleCost s' rs ss) +
        2 * inversions m₀ s₀
    simp only [msscStepCost_eq, ← hpos_s₀, pos_eq_idxOf_add_one]
    omega

/-- **Lemma 11 (`lem:mtf_opt`)**: For any initial arrangement `s₀`, request sequence `reqs`, and
valid offline schedule `offStates` from `s₀`, there exists an MTF-based offline schedule
`mtfStates` (`IsMTFBasedSchedule s₀ reqs mtfStates`) whose cost is at most `4` times the cost of
`offStates`. -/
theorem exists_mtfBased_le_four_mul {r : ℕ} {s₀ : List α} (hs₀ : IsArrangement s₀)
    {reqs : List (MSSCRequest α r)} {offStates : List (List α)}
    (hv : (msscProblem α r).ValidSchedule s₀ reqs offStates) :
    ∃ mtfStates : List (List α),
      IsMTFBasedSchedule s₀ reqs mtfStates ∧
        (msscProblem α r).scheduleCost s₀ reqs mtfStates ≤
          4 * (msscProblem α r).scheduleCost s₀ reqs offStates := by
  obtain ⟨mtfStates, hmtf, hbound⟩ := exists_mtfBased_potential hs₀ hs₀ hv
  rw [inversions_self] at hbound
  exact ⟨mtfStates, hmtf, by omega⟩

/-! ### Lemma 12 (`lem:delta_phi_when_opt_moves`) -/

/-- **Lemma 12 (`lem:delta_phi_when_opt_moves`)**: In Stage 2 of any step (after `DLM` has
finished reordering, so `BudgetLtPos st` holds), when `OFF ∈ MTFB` moves an element `z` to the
front of `lOff`, the potential change satisfies `ΔΦ + ΔΨ ≤ 8 β · 2^κ · ΔOFF`. -/
theorem stage2_amortized_cost {r : ℕ} (P : PotentialParams r) {st : DLMState α}
    (hb : BudgetLtPos st) {lOff : List α} (hlOff : IsArrangement lOff) (z : α) :
    (phi P st.list (moveToFront z lOff) st.budget - phi P st.list lOff st.budget) +
      (psi P st.list (moveToFront z lOff) - psi P st.list lOff) ≤
      8 * P.β * (2 : ℝ) ^ P.κ * ((inversions lOff (moveToFront z lOff) : ℕ) : ℝ) := by
  have hβ := P.β_nonneg
  by_cases hpos1 : pos lOff z = 1
  · have heq : moveToFront z lOff = lOff := moveToFront_eq_self_of_pos_eq_one hlOff hpos1
    rw [heq, inversions_self]
    simp only [sub_self, add_zero, Nat.cast_zero, mul_zero, le_refl]
  · have hpos_ge2 : 2 ≤ pos lOff z := by
      have h1 := pos_ge_one lOff z
      omega
    -- Step 1: every `w ≠ z` has `ΔΦ_w ≤ 0` and `ΔΨ_w ≤ 0` (Lemma 6).
    have hother_phi : ∀ w ∈ Finset.univ.erase z,
        phiElem P st.list (moveToFront z lOff) st.budget w -
          phiElem P st.list lOff st.budget w ≤ 0 := by
      intro w hw
      have hwz : w ≠ z := (Finset.mem_erase.1 hw).1
      rcases lt_trichotomy (pos lOff w) (pos lOff z) with hlt | heq | hgt
      · have hpos' : pos (moveToFront z lOff) w = pos lOff w + 1 :=
          pos_moveToFront_of_lt hlOff hlt
        simp only [phiElem_eq_phiVal, hpos']
        exact opt_increments_phiVal P (hb.nonneg w) (le_of_lt (hb.lt_pos w))
      · exact absurd ((pos_inj hlOff).1 heq) hwz
      · have hpos' : pos (moveToFront z lOff) w = pos lOff w := pos_moveToFront_of_gt hlOff hgt
        simp only [phiElem_eq_phiVal, hpos', sub_self, le_refl]
    have hother_psi : ∀ w ∈ Finset.univ.erase z,
        psiElem P st.list (moveToFront z lOff) w - psiElem P st.list lOff w ≤ 0 := by
      intro w hw
      have hwz : w ≠ z := (Finset.mem_erase.1 hw).1
      rcases lt_trichotomy (pos lOff w) (pos lOff z) with hlt | heq | hgt
      · have hpos' : pos (moveToFront z lOff) w = pos lOff w + 1 :=
          pos_moveToFront_of_lt hlOff hlt
        simp only [psiElem_eq_psiVal, hpos']
        exact opt_increments_psiVal P (pos st.list w) (pos lOff w)
      · exact absurd ((pos_inj hlOff).1 heq) hwz
      · have hpos' : pos (moveToFront z lOff) w = pos lOff w := pos_moveToFront_of_gt hlOff hgt
        simp only [psiElem_eq_psiVal, hpos', sub_self, le_refl]
    have hphi_le :
        phi P st.list (moveToFront z lOff) st.budget - phi P st.list lOff st.budget ≤
          phiElem P st.list (moveToFront z lOff) st.budget z -
            phiElem P st.list lOff st.budget z := by
      rw [phi_sub_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have hsum : ∑ w ∈ Finset.univ.erase z,
          (phiElem P st.list (moveToFront z lOff) st.budget w -
            phiElem P st.list lOff st.budget w) ≤ 0 :=
        Finset.sum_nonpos hother_phi
      linarith
    have hpsi_le :
        psi P st.list (moveToFront z lOff) - psi P st.list lOff ≤
          psiElem P st.list (moveToFront z lOff) z - psiElem P st.list lOff z := by
      rw [psi_sub_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
      have hsum : ∑ w ∈ Finset.univ.erase z,
          (psiElem P st.list (moveToFront z lOff) w - psiElem P st.list lOff w) ≤ 0 :=
        Finset.sum_nonpos hother_psi
      linarith
    -- Step 2: bound `ΔΦ_z ≤ β · 2^{κ + 1} · π*(z)`.
    have hΔφ_z :
        phiElem P st.list (moveToFront z lOff) st.budget z -
          phiElem P st.list lOff st.budget z ≤
          P.β * (2 : ℝ) ^ (P.κ + 1) * (pos lOff z : ℝ) := by
      have hbz0 : (0 : ℝ) ≤ (st.budget z : ℝ) := by exact_mod_cast hb.nonneg z
      have hpos'_z : binExp (pos (moveToFront z lOff) z) = 0 := by
        simp only [pos_moveToFront_self, binExp_one]
      by_cases hle : binExp (pos st.list z) ≤ binExp (pos lOff z) + P.κ
      · have hlt_pos : pos st.list z < 2 ^ (binExp (pos st.list z) + 1) :=
          lt_pow_succ_binExp (pos st.list z)
        have hpow_le : 2 ^ (binExp (pos st.list z) + 1) ≤ 2 ^ (binExp (pos lOff z) + P.κ + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpow_off : 2 ^ binExp (pos lOff z) ≤ pos lOff z :=
          pow_binExp_le (pos_ge_one lOff z)
        have hpos_nat : pos st.list z ≤ 2 ^ (P.κ + 1) * pos lOff z := by
          have h1 : 2 ^ (binExp (pos lOff z) + P.κ + 1) =
              2 ^ (P.κ + 1) * 2 ^ binExp (pos lOff z) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            pos st.list z ≤ 2 ^ (binExp (pos st.list z) + 1) := Nat.le_of_lt hlt_pos
            _ ≤ 2 ^ (binExp (pos lOff z) + P.κ + 1) := hpow_le
            _ = 2 ^ (P.κ + 1) * 2 ^ binExp (pos lOff z) := h1
            _ ≤ 2 ^ (P.κ + 1) * pos lOff z := Nat.mul_le_mul_left _ hpow_off
        have hpos_real : (pos st.list z : ℝ) ≤ (2 : ℝ) ^ (P.κ + 1) * (pos lOff z : ℝ) := by
          exact_mod_cast hpos_nat
        have hαb : 0 ≤ P.α * (st.budget z : ℝ) := mul_nonneg P.α_nonneg hbz0
        have hγb : 0 ≤ P.γ * (st.budget z : ℝ) := mul_nonneg P.γ_nonneg hbz0
        rw [phiElem_eq_phiVal, phiElem_eq_phiVal, phiVal_of_le P _ hle]
        by_cases hle' : binExp (pos st.list z) ≤ binExp (pos (moveToFront z lOff) z) + P.κ
        · rw [phiVal_of_le P _ hle', sub_self]
          positivity
        · rw [phiVal_of_gt P _ (lt_of_not_ge hle')]
          nlinarith
      · have hgt : binExp (pos lOff z) + P.κ < binExp (pos st.list z) := lt_of_not_ge hle
        have hgt' : binExp (pos (moveToFront z lOff) z) + P.κ < binExp (pos st.list z) := by
          rw [hpos'_z]
          omega
        rw [phiElem_eq_phiVal, phiElem_eq_phiVal, phiVal_of_gt P _ hgt', phiVal_of_gt P _ hgt,
          sub_self]
        positivity
    -- Step 3: bound `ΔΨ_z ≤ 2 β · 2^κ · π*(z)`.
    have hΔψ_z :
        psiElem P st.list (moveToFront z lOff) z - psiElem P st.list lOff z ≤
          2 * P.β * (2 : ℝ) ^ P.κ * (pos lOff z : ℝ) := by
      have hpos'_z : binExp (pos (moveToFront z lOff) z) = 0 := by
        simp only [pos_moveToFront_self, binExp_one]
      by_cases hlt : binExp (pos st.list z) < binExp (pos lOff z) + P.κ
      · have hlt_pos : pos st.list z < 2 ^ (binExp (pos st.list z) + 1) :=
          lt_pow_succ_binExp (pos st.list z)
        have hpow_le : 2 ^ (binExp (pos st.list z) + 1) ≤ 2 ^ (binExp (pos lOff z) + P.κ) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        have hpow_off : 2 ^ binExp (pos lOff z) ≤ pos lOff z :=
          pow_binExp_le (pos_ge_one lOff z)
        have hpos_nat : pos st.list z ≤ 2 ^ P.κ * pos lOff z := by
          have h1 : 2 ^ (binExp (pos lOff z) + P.κ) = 2 ^ P.κ * 2 ^ binExp (pos lOff z) := by
            rw [← pow_add, Nat.add_comm]
          calc
            pos st.list z ≤ 2 ^ (binExp (pos st.list z) + 1) := Nat.le_of_lt hlt_pos
            _ ≤ 2 ^ (binExp (pos lOff z) + P.κ) := hpow_le
            _ = 2 ^ P.κ * 2 ^ binExp (pos lOff z) := h1
            _ ≤ 2 ^ P.κ * pos lOff z := Nat.mul_le_mul_left _ hpow_off
        have hpos_real : (pos st.list z : ℝ) ≤ (2 : ℝ) ^ P.κ * (pos lOff z : ℝ) := by
          exact_mod_cast hpos_nat
        have hq_le : (binRem (pos st.list z) : ℝ) ≤ (pos st.list z : ℝ) := by
          exact_mod_cast binRem_le_self (pos st.list z)
        rw [psiElem_eq_psiVal, psiElem_eq_psiVal, psiVal_of_lt P hlt, sub_zero]
        by_cases hlt' : binExp (pos st.list z) < binExp (pos (moveToFront z lOff) z) + P.κ
        · rw [psiVal_of_lt P hlt']
          positivity
        · rw [psiVal_of_ge P (le_of_not_gt hlt')]
          nlinarith
      · have hge : binExp (pos lOff z) + P.κ ≤ binExp (pos st.list z) := le_of_not_gt hlt
        have hge' : binExp (pos (moveToFront z lOff) z) + P.κ ≤ binExp (pos st.list z) := by
          rw [hpos'_z]
          omega
        rw [psiElem_eq_psiVal, psiElem_eq_psiVal, psiVal_of_ge P hge', psiVal_of_ge P hge, sub_self]
        positivity
    -- Step 4: combine with `π*(z) ≤ 2 · inversions lOff (moveToFront z lOff)`.
    have hinv_eq : inversions lOff (moveToFront z lOff) = lOff.idxOf z :=
      inversions_moveToFront hlOff z
    have hpos_le_two_inv : (pos lOff z : ℝ) ≤
        2 * ((inversions lOff (moveToFront z lOff) : ℕ) : ℝ) := by
      have hnat : pos lOff z ≤ 2 * inversions lOff (moveToFront z lOff) := by
        rw [hinv_eq]
        rw [pos_eq_idxOf_add_one] at hpos_ge2 ⊢
        omega
      exact_mod_cast hnat
    have hpow_succ : (2 : ℝ) ^ (P.κ + 1) = 2 * (2 : ℝ) ^ P.κ := by rw [pow_succ']
    have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P.κ := by positivity
    rw [hpow_succ] at hΔφ_z
    have h4_nn : 0 ≤ 4 * P.β * (2 : ℝ) ^ P.κ := by positivity
    have hmul : 4 * P.β * (2 : ℝ) ^ P.κ * (pos lOff z : ℝ) ≤
        8 * P.β * (2 : ℝ) ^ P.κ * ((inversions lOff (moveToFront z lOff) : ℕ) : ℝ) := by
      nlinarith
    linarith

/-! ### Combined bound against `MTFB` and Theorem 13 (`thm:DLMDO`) -/

/-- Telescoping dynamic bound against any MTF-based schedule `mtfStates` starting from `lOff`. -/
theorem dlmWith_mtfBased_bound_from {r : ℕ} (P : PotentialParams r) (tb : TieBreaker α)
    {st : DLMState α} (hl : IsArrangement st.list) (hb : BudgetLtPos st)
    {lOff : List α} (hlOff : IsArrangement lOff)
    {reqs : List (MSSCRequest α r)} {mtfStates : List (List α)}
    (hmtf : IsMTFBasedSchedule lOff reqs mtfStates) :
    (((dlmWith α r tb).costFrom st reqs : ℕ) : ℝ) +
      phi P ((dlmWith α r tb).runMem st reqs).list ((msscProblem α r).finalState lOff mtfStates)
        ((dlmWith α r tb).runMem st reqs).budget +
      psi P ((dlmWith α r tb).runMem st reqs).list ((msscProblem α r).finalState lOff mtfStates) ≤
      8 * P.β * (2 : ℝ) ^ P.κ * (((msscProblem α r).scheduleCost lOff reqs mtfStates : ℕ) : ℝ) +
        phi P st.list lOff st.budget + psi P st.list lOff := by
  induction reqs generalizing st lOff mtfStates with
  | nil =>
    cases mtfStates with
    | nil =>
      change ((0 : ℕ) : ℝ) + phi P st.list lOff st.budget + psi P st.list lOff ≤
        8 * P.β * (2 : ℝ) ^ P.κ * ((0 : ℕ) : ℝ) + phi P st.list lOff st.budget + psi P st.list lOff
      simp only [Nat.cast_zero, mul_zero, zero_add, le_refl]
    | cons _ _ => cases hmtf
  | cons R rs ih =>
    cases mtfStates with
    | nil => cases hmtf
    | cons lOff' ss =>
      obtain ⟨⟨z, _, rfl⟩, hrest⟩ := hmtf
      set st' := dlmStepWith tb st R
      have hst'_arr : IsArrangement st'.list :=
        isArrangement_dlmWhileWith tb (isArrangement_dlmPreWhile hl R R.items.card)
      have hst'_hb : BudgetLtPos st' := budgetLtPos_dlmStepWith tb hl hb R
      have hlOff' : IsArrangement (moveToFront z lOff) := isArrangement_moveToFront hlOff z
      have hs1 := stage1_amortized_cost P tb hl hb hlOff R
      have hs2 := stage2_amortized_cost P hst'_hb hlOff z
      have hrec := ih hst'_arr hst'_hb hlOff' hrest
      have hcoef_le : (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) ≤ 8 * P.β * (2 : ℝ) ^ P.κ := by
        have hpow : (2 : ℝ) ^ (P.κ + 1) = 2 * (2 : ℝ) ^ P.κ := by rw [pow_succ']
        have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ P.κ := by positivity
        rw [hpow]
        nlinarith [P.hα, P.hβ, P.γ_nonneg]
      have hacc_nn : (0 : ℝ) ≤ (accessCostStep lOff R : ℝ) := Nat.cast_nonneg _
      have hs1' :
          ((msscStepCost st.list R st'.list : ℕ) : ℝ) +
            (phi P st'.list lOff st'.budget - phi P st.list lOff st.budget) +
            (psi P st'.list lOff - psi P st.list lOff) ≤
            8 * P.β * (2 : ℝ) ^ P.κ * (accessCostStep lOff R : ℝ) :=
        hs1.trans (mul_le_mul_of_nonneg_right hcoef_le hacc_nn)
      change ((msscStepCost st.list R st'.list +
          (dlmWith α r tb).costFrom st' rs : ℕ) : ℝ) +
        phi P ((dlmWith α r tb).runMem st' rs).list
          ((msscProblem α r).finalState (moveToFront z lOff) ss)
          ((dlmWith α r tb).runMem st' rs).budget +
        psi P ((dlmWith α r tb).runMem st' rs).list
          ((msscProblem α r).finalState (moveToFront z lOff) ss) ≤
        8 * P.β * (2 : ℝ) ^ P.κ *
          ((msscStepCost lOff R (moveToFront z lOff) +
            (msscProblem α r).scheduleCost (moveToFront z lOff) rs ss : ℕ) : ℝ) +
          phi P st.list lOff st.budget + psi P st.list lOff
      simp only [msscStepCost_eq] at hs1' ⊢
      push_cast at hs1' ⊢
      linarith

/-- Strict `8 β · 2^κ`-competitiveness of `dlmWith` against every MTF-based schedule from the
same initial arrangement `s₀` (Equation `eq:dlm_competitive_against_mtf` with zero initial
potential). -/
theorem dlmWith_mtfBased_competitive {r : ℕ} (P : PotentialParams r) (tb : TieBreaker α)
    {s₀ : List α} (hs₀ : IsArrangement s₀) {reqs : List (MSSCRequest α r)}
    {mtfStates : List (List α)} (hmtf : IsMTFBasedSchedule s₀ reqs mtfStates) :
    (((dlmWith α r tb).cost s₀ reqs : ℕ) : ℝ) ≤
      8 * P.β * (2 : ℝ) ^ P.κ * (((msscProblem α r).scheduleCost s₀ reqs mtfStates : ℕ) : ℝ) := by
  have htel := dlmWith_mtfBased_bound_from P tb hs₀ (budgetLtPos_init s₀) hs₀ hmtf
  have hfin_valid : (dlmWith α r tb).ValidMem ((dlmWith α r tb).runMem (DLMState.init s₀) reqs) :=
    (dlmWith α r tb).validMem_runMem ⟨hs₀, budgetLtPos_init s₀⟩ reqs
  have hphi_fin_nn : 0 ≤ phi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list
      ((msscProblem α r).finalState s₀ mtfStates)
      ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).budget :=
    phi_nonneg P hfin_valid.2.toThreeHalves _
  have hpsi_fin_nn : 0 ≤ psi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list
      ((msscProblem α r).finalState s₀ mtfStates) :=
    psi_nonneg P _ _
  have htel' : (((dlmWith α r tb).costFrom (DLMState.init s₀) reqs : ℕ) : ℝ) +
      phi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list
        ((msscProblem α r).finalState s₀ mtfStates)
        ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).budget +
      psi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list
        ((msscProblem α r).finalState s₀ mtfStates) ≤
      8 * P.β * (2 : ℝ) ^ P.κ * (((msscProblem α r).scheduleCost s₀ reqs mtfStates : ℕ) : ℝ) +
        phi P s₀ s₀ (DLMState.init s₀).budget + psi P s₀ s₀ := htel
  have hphi0 := phi_init_same_eq_zero P s₀
  have hpsi0 := psi_init_same_eq_zero P s₀
  have hcost_eq : (dlmWith α r tb).cost s₀ reqs =
      (dlmWith α r tb).costFrom (DLMState.init s₀) reqs :=
    (dlmWith α r tb).cost_eq_costFrom hs₀ reqs
  rw [hcost_eq]
  linarith

/-- **Theorem 13 (explicit ratio, `thm:DLMDO`)**: For any `r : ℕ` and any tie-breaker `tb`,
`dlmWith α r tb` is strictly `((240 * r + 160) * 2 ^ canonicalKappa r)`-competitive (additive
constant `0`) in the dynamic scenario. -/
theorem dlmWith_isCompetitive_explicit (r : ℕ) (tb : TieBreaker α) :
    (dlmWith α r tb).IsCompetitive ((240 * r + 160) * 2 ^ canonicalKappa r) 0 := by
  intro s₀ hs₀ reqs offStates hv
  obtain ⟨mtfStates, hmtf, h4⟩ := exists_mtfBased_le_four_mul hs₀ hv
  set P := canonicalParams r
  have hmtf_bound := dlmWith_mtfBased_competitive P tb hs₀ hmtf
  have h4R : (((msscProblem α r).scheduleCost s₀ reqs mtfStates : ℕ) : ℝ) ≤
      4 * (((msscProblem α r).scheduleCost s₀ reqs offStates : ℕ) : ℝ) := by
    exact_mod_cast h4
  have hcoef_nn : (0 : ℝ) ≤ 8 * P.β * (2 : ℝ) ^ P.κ := by
    have hβ := P.β_nonneg
    positivity
  have hcoef_eq : 8 * P.β * (2 : ℝ) ^ P.κ * 4 =
      (((240 * r + 160) * 2 ^ canonicalKappa r : ℕ) : ℝ) := by
    rw [canonicalParams_β, canonicalParams_κ]
    push_cast
    ring
  have hreal : (((dlmWith α r tb).cost s₀ reqs : ℕ) : ℝ) ≤
      (((240 * r + 160) * 2 ^ canonicalKappa r *
        (msscProblem α r).scheduleCost s₀ reqs offStates + 0 : ℕ) : ℝ) := by
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_zero, ← hcoef_eq]
    nlinarith
  exact_mod_cast hreal

/-- **Theorem 13 (`thm:DLMDO`, explicit `60000 * r^2` strict ratio)**: For `1 ≤ r` and any
tie-breaker `tb`, `dlmWith α r tb` is strictly `(60000 * r^2)`-competitive in the dynamic
scenario. -/
theorem dlmWith_isCompetitive {r : ℕ} (hr : 1 ≤ r) (tb : TieBreaker α) :
    (dlmWith α r tb).IsCompetitive (60000 * r ^ 2) 0 := by
  refine (dlmWith_isCompetitive_explicit (α := α) r tb).mono ?_ (le_refl 0)
  have hpow := two_pow_canonicalKappa_lt r
  have h1 : 240 * r + 160 ≤ 400 * r := by omega
  have h2 : 2 ^ canonicalKappa r ≤ 150 * r := by omega
  calc
    (240 * r + 160) * 2 ^ canonicalKappa r ≤ (400 * r) * (150 * r) := Nat.mul_le_mul h1 h2
    _ = 60000 * r ^ 2 := by ring

end DynamicAnalysis

/-- **Theorem 13 (`thm:DLMDO`)**: `DLM` is strictly `O(r^2)`-competitive in the dynamic scenario:
there exists a universal constant `C` (`C = 60000`) independent of `r` and `n` such that for all
`r ≥ 1` and every finite universe `α`, `dlm α r` is `(C * r^2, 0)`-competitive against all
dynamic offline schedules. -/
theorem dlm_dynamic_competitive :
    ∃ C : ℕ, ∀ (r : ℕ), 1 ≤ r → ∀ (α : Type) [Fintype α] [DecidableEq α],
      (dlm α r).IsCompetitive (C * r ^ 2) 0 :=
  ⟨60000, fun _ hr _ _ _ => dlmWith_isCompetitive hr rightmostTieBreaker⟩

end Papers.arxiv_2306_17755
