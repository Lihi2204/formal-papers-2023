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

public import Papers.arxiv_2306_17755.Potential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analysis in the Static Scenario (Section 4)

This module formalizes Section 4 of Basiak, Bienkowski, and Tatarczuk (`arXiv:2306.17755`):
the amortized cost of `\fetch(z)` (Lemma 7, `lem:fetch_cost`), the non-positive amortized cost of
`while`-loop fetches (Lemma 8, `lem:amortized_cost_56`), the Stage 1 amortized cost bound
(Lemma 9, `lem:amortized_cost`), and the `O(r)`-competitiveness of `\DLM` in the static scenario
(Theorem 10, `thm:DLMSO`) and learning scenario.

## Main results

* `Papers.arxiv_2306_17755.fetch_cost_amortized`: Lemma 7 (`lem:fetch_cost`) — executing
  `\fetch(z)` satisfies `ΔDLM + ΔΨ + ∑_{w ≠ z} ΔΦ_w ≤ 2 π(z)`.
* `Papers.arxiv_2306_17755.while_fetch_amortized_nonpos`,
  `Papers.arxiv_2306_17755.dlmWhile_amortized_nonpos`: Lemma 8 (`lem:amortized_cost_56`) —
  Lines 5–6 of Algorithm 2 have non-positive amortized cost.
* `Papers.arxiv_2306_17755.stage1_amortized_cost`: Lemma 9 (`lem:amortized_cost`) — in Stage 1,
  `ΔDLM + ΔΦ + ΔΨ ≤ (3 + α) · 2^{κ + 1} · ΔOFF`.
* `Papers.arxiv_2306_17755.dlmWith_isStaticCompetitive`,
  `Papers.arxiv_2306_17755.dlm_static_competitive`: Theorem 10 (`thm:DLMSO`) — `\DLM` is
  `O(r)`-competitive in the static scenario (for any tie-breaking rule).
* `Papers.arxiv_2306_17755.dlm_learning_competitive`: corollary for the learning scenario.
-/

public section

namespace Papers.arxiv_2306_17755

open Cslib.DataStructure.Online Cslib.DataStructure.ListUpdate

section StaticAnalysis

variable {α : Type} [Fintype α] [DecidableEq α]

/-! ### Lemma 7 (`lem:fetch_cost`) -/

/-- **Lemma 7 (`lem:fetch_cost`)**: Whenever `DLM` executes `\fetch(z)` on an arrangement state
with nonnegative budgets, `ΔDLM + ΔΨ + ∑_{w ≠ z} ΔΦ_w ≤ 2 · π(z)`. -/
theorem fetch_cost_amortized {r : ℕ} (P : PotentialParams r) {st : DLMState α}
    (hl : IsArrangement st.list) (hb0 : ∀ w, 0 ≤ st.budget w)
    {lOff : List α} (hlOff : IsArrangement lOff) (z : α) :
    ((st.list.idxOf z : ℕ) : ℝ) +
      (psi P (dlmFetch st z).list lOff - psi P st.list lOff) +
      ∑ w ∈ Finset.univ.erase z,
        (phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget w -
          phiElem P st.list lOff st.budget w) ≤
      2 * (pos st.list z : ℝ) := by
  have hβ := P.β_nonneg
  -- Step 1: isolate `z` from `ΔΨ` and observe `ΔΨ_z ≤ 0`.
  have hpsi_split :
      psi P (dlmFetch st z).list lOff - psi P st.list lOff =
        (psiElem P (dlmFetch st z).list lOff z - psiElem P st.list lOff z) +
          ∑ w ∈ Finset.univ.erase z,
            (psiElem P (dlmFetch st z).list lOff w - psiElem P st.list lOff w) := by
    rw [psi_sub_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  have hpsi_z : psiElem P (dlmFetch st z).list lOff z - psiElem P st.list lOff z ≤ 0 := by
    have h0 : psiElem P (dlmFetch st z).list lOff z = 0 := by
      rw [psiElem_eq_psiVal, list_dlmFetch, pos_moveToFront_self, psiVal_one]
    have hnn := psiElem_nonneg P st.list lOff z
    linarith
  -- Step 2: combine sums over `w ≠ z` and bound by unsafe elements preceding `z`.
  classical
  set unsafeBefore : Finset α :=
    (Finset.univ.erase z).filter fun w => pos st.list w < pos st.list z ∧ ¬ IsSafe P st.list lOff w
  have hsum_erase :
      ∑ w ∈ Finset.univ.erase z,
        ((phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget w -
            phiElem P st.list lOff st.budget w) +
          (psiElem P (dlmFetch st z).list lOff w - psiElem P st.list lOff w)) ≤
        3 * P.β * (unsafeBefore.card : ℝ) := by
    have hpt : ∀ w ∈ Finset.univ.erase z,
        (phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget w -
            phiElem P st.list lOff st.budget w) +
          (psiElem P (dlmFetch st z).list lOff w - psiElem P st.list lOff w) ≤
          if w ∈ unsafeBefore then 3 * P.β else 0 := by
      intro w hw
      have hwz : w ≠ z := (Finset.mem_erase.1 hw).1
      have hbud : (dlmFetch st z).budget w = st.budget w := budget_dlmFetch_of_ne st hwz
      rcases lt_trichotomy (pos st.list w) (pos st.list z) with hlt | heq | hgt
      · have hpos' : pos (dlmFetch st z).list w = pos st.list w + 1 := pos_moveToFront_of_lt hl hlt
        by_cases hsafe : IsSafe P st.list lOff w
        · have hnot : w ∉ unsafeBefore := by
            simp only [unsafeBefore, Finset.mem_filter]
            exact fun h => h.2.2 hsafe
          simp only [hnot, ↓reduceIte, phiElem_eq_phiVal, psiElem_eq_psiVal, hpos', hbud]
          exact elem_back_change_safe P (pos_ge_one st.list w) ((isSafe_iff P _ _ _).1 hsafe)
        · have hmem : w ∈ unsafeBefore :=
            Finset.mem_filter.2 ⟨hw, hlt, hsafe⟩
          simp only [hmem, ↓reduceIte, phiElem_eq_phiVal, psiElem_eq_psiVal, hpos', hbud]
          exact elem_back_change_unsafe P (pos_ge_one st.list w) (hb0 w)
      · exact absurd ((pos_inj hl).1 heq) hwz
      · have hnot : w ∉ unsafeBefore := by
          simp only [unsafeBefore, Finset.mem_filter]
          intro h
          omega
        have hpos' : pos (dlmFetch st z).list w = pos st.list w := pos_moveToFront_of_gt hl hgt
        simp only [hnot, ↓reduceIte, phiElem_eq_phiVal, psiElem_eq_psiVal, hpos', hbud]
        linarith
    calc
      ∑ w ∈ Finset.univ.erase z,
          ((phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget w -
              phiElem P st.list lOff st.budget w) +
            (psiElem P (dlmFetch st z).list lOff w - psiElem P st.list lOff w))
        ≤ ∑ w ∈ Finset.univ.erase z, if w ∈ unsafeBefore then 3 * P.β else 0 :=
          Finset.sum_le_sum hpt
      _ = ∑ w ∈ (Finset.univ.erase z).filter (· ∈ unsafeBefore), (3 * P.β) := by
          rw [← Finset.sum_filter]
      _ = 3 * P.β * (unsafeBefore.card : ℝ) := by
          rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (Finset.filter_subset _ _)]
          simp only [Finset.sum_const, nsmul_eq_mul]
          ring
  -- Step 3: bound `3 * β * |unsafeBefore| ≤ π(z)`.
  have hcard_bound : 3 * P.β * (unsafeBefore.card : ℝ) ≤ (pos st.list z : ℝ) := by
    by_cases hsmall : binExp (pos st.list z) < P.κ
    · have hempty : unsafeBefore = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro w hw
        obtain ⟨_, hlt, hnsafe⟩ := Finset.mem_filter.1 hw
        have hmono : binExp (pos st.list w) ≤ binExp (pos st.list z) :=
          binExp_mono (Nat.le_of_lt hlt)
        exact hnsafe ((isSafe_iff P _ _ _).2 (by omega))
      rw [hempty, Finset.card_empty, Nat.cast_zero, mul_zero]
      exact Nat.cast_nonneg _
    · push Not at hsmall
      have hsub : unsafeBefore ⊆
          Finset.univ.filter (fun w => pos lOff w ≤ 2 ^ (binExp (pos st.list z) - P.κ + 1)) := by
        intro w hw
        obtain ⟨_, hlt, hnsafe⟩ := Finset.mem_filter.1 hw
        rw [isSafe_iff, not_lt] at hnsafe
        have hmono : binExp (pos st.list w) ≤ binExp (pos st.list z) :=
          binExp_mono (Nat.le_of_lt hlt)
        have hexp_off : binExp (pos lOff w) ≤ binExp (pos st.list z) - P.κ := by omega
        have hlt_off : pos lOff w < 2 ^ (binExp (pos lOff w) + 1) :=
          lt_pow_succ_binExp (pos lOff w)
        have hpow_mono : 2 ^ (binExp (pos lOff w) + 1) ≤ 2 ^ (binExp (pos st.list z) - P.κ + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        exact Finset.mem_filter.2 ⟨Finset.mem_univ w, by omega⟩
      have hcard_nat : unsafeBefore.card ≤ 2 ^ (binExp (pos st.list z) - P.κ + 1) :=
        (Finset.card_le_card hsub).trans (card_filter_pos_le hlOff _)
      have hcard_real : (unsafeBefore.card : ℝ) ≤
          (2 : ℝ) ^ (binExp (pos st.list z) - P.κ + 1) := by
        exact_mod_cast hcard_nat
      have hpow_split : (2 : ℝ) ^ (binExp (pos st.list z) - P.κ + 1) =
          2 * (2 : ℝ) ^ (binExp (pos st.list z) - P.κ) := by
        rw [pow_succ']
      have hpow_merge : (2 : ℝ) ^ P.κ * (2 : ℝ) ^ (binExp (pos st.list z) - P.κ) =
          (2 : ℝ) ^ binExp (pos st.list z) := by
        rw [← pow_add, Nat.add_sub_of_le hsmall]
      have hpow_le_pos : (2 : ℝ) ^ binExp (pos st.list z) ≤ (pos st.list z : ℝ) := by
        exact_mod_cast pow_binExp_le (pos_ge_one st.list z)
      have hpow_nn : (0 : ℝ) ≤ (2 : ℝ) ^ (binExp (pos st.list z) - P.κ) := by positivity
      calc
        3 * P.β * (unsafeBefore.card : ℝ)
          ≤ 3 * P.β * (2 : ℝ) ^ (binExp (pos st.list z) - P.κ + 1) := by nlinarith
        _ = (6 * P.β) * (2 : ℝ) ^ (binExp (pos st.list z) - P.κ) := by rw [hpow_split]; ring
        _ ≤ (2 : ℝ) ^ P.κ * (2 : ℝ) ^ (binExp (pos st.list z) - P.κ) := by nlinarith [P.hκ]
        _ = (2 : ℝ) ^ binExp (pos st.list z) := hpow_merge
        _ ≤ (pos st.list z : ℝ) := hpow_le_pos
  -- Step 4: assemble.
  have hidx_le : ((st.list.idxOf z : ℕ) : ℝ) ≤ (pos st.list z : ℝ) := by
    rw [pos_eq_idxOf_add_one, Nat.cast_add, Nat.cast_one]
    linarith
  rw [hpsi_split]
  have hcomb :
      (∑ w ∈ Finset.univ.erase z,
          (psiElem P (dlmFetch st z).list lOff w - psiElem P st.list lOff w)) +
        (∑ w ∈ Finset.univ.erase z,
          (phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget w -
            phiElem P st.list lOff st.budget w)) =
        ∑ w ∈ Finset.univ.erase z,
          ((phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget w -
              phiElem P st.list lOff st.budget w) +
            (psiElem P (dlmFetch st z).list lOff w - psiElem P st.list lOff w)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun w _ => ?_
    ring
  linarith

/-! ### Lemma 8 (`lem:amortized_cost_56`) -/

/-- **Lemma 8 (single `while` iteration, `lem:amortized_cost_56`)**: Whenever `DLM` fetches an
element `z ∈ eligible st` under `BudgetLtThreeHalvesPos st`, `ΔDLM + ΔΦ + ΔΨ ≤ 0`. -/
theorem while_fetch_amortized_nonpos {r : ℕ} (P : PotentialParams r) {st : DLMState α}
    (hl : IsArrangement st.list) (hb : BudgetLtThreeHalvesPos st)
    {lOff : List α} (hlOff : IsArrangement lOff) {z : α} (hz : z ∈ eligible st) :
    ((st.list.idxOf z : ℕ) : ℝ) +
      (phi P (dlmFetch st z).list lOff (dlmFetch st z).budget - phi P st.list lOff st.budget) +
      (psi P (dlmFetch st z).list lOff - psi P st.list lOff) ≤ 0 := by
  have hfetch := fetch_cost_amortized P hl (fun w => hb.nonneg w) hlOff z
  have hphi_split :
      phi P (dlmFetch st z).list lOff (dlmFetch st z).budget - phi P st.list lOff st.budget =
        (phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget z -
          phiElem P st.list lOff st.budget z) +
          ∑ w ∈ Finset.univ.erase z,
            (phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget w -
              phiElem P st.list lOff st.budget w) := by
    rw [phi_sub_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  -- After `fetch(z)`, `Φ'_z = 0`.
  have hphi'_z : phiElem P (dlmFetch st z).list lOff (dlmFetch st z).budget z = 0 := by
    rw [phiElem_eq_phiVal, list_dlmFetch, pos_moveToFront_self, budget_dlmFetch_self,
      phiVal_one_zero]
  -- Before `fetch(z)`, `Φ_z ≥ 2 * π(z)`.
  have hbz_ge : (pos st.list z : ℝ) ≤ (st.budget z : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 (mem_eligible.1 hz)
    push_cast at h
    exact h
  have hbz_le : (st.budget z : ℝ) ≤ (3 / 2 : ℝ) * (pos st.list z : ℝ) := by
    have h := (Rat.cast_le (K := ℝ)).2 (le_of_lt (hb.lt_three_halves z))
    push_cast at h
    exact h
  have hpos_nn : (0 : ℝ) ≤ (pos st.list z : ℝ) := Nat.cast_nonneg _
  have hphi_z_ge : 2 * (pos st.list z : ℝ) ≤ phiElem P st.list lOff st.budget z := by
    rw [phiElem_eq_phiVal]
    by_cases hle : binExp (pos st.list z) ≤ binExp (pos lOff z) + P.κ
    · rw [phiVal_of_le P _ hle]
      nlinarith [P.hα]
    · rw [phiVal_of_gt P _ (lt_of_not_ge hle)]
      nlinarith [P.hα, P.hβ, P.γ_nonneg]
  linarith

/-- **Lemma 8 (full `while` loop, `lem:amortized_cost_56`)**: The entire `while` loop of
Algorithm 2 (Lines 5–6) has non-positive amortized cost under any tie-breaker `tb`. -/
theorem dlmWhile_amortized_nonpos {r : ℕ} (P : PotentialParams r) (tb : TieBreaker α)
    {st : DLMState α} (hl : IsArrangement st.list) (hb : BudgetLtThreeHalvesPos st)
    {lOff : List α} (hlOff : IsArrangement lOff) :
    ((dlmWhileSwapCost tb st : ℕ) : ℝ) +
      (phi P (dlmWhileWith tb st).list lOff (dlmWhileWith tb st).budget -
        phi P st.list lOff st.budget) +
      (psi P (dlmWhileWith tb st).list lOff - psi P st.list lOff) ≤ 0 := by
  induction hcard : (eligible st).card using Nat.strong_induction_on generalizing st with
  | _ k ih =>
    subst hcard
    cases hch : tb.choose st with
    | none =>
      rw [dlmWhileWith_of_choose_none tb hl hch, dlmWhileSwapCost_of_choose_none tb hl hch]
      simp only [Nat.cast_zero]
      linarith
    | some z =>
      have hz := tb.choose_mem_eligible st z hl hch
      have hlt := card_eligible_dlmFetch_lt hl hz
      have hstep := while_fetch_amortized_nonpos P hl hb hlOff hz
      have hrec := ih _ hlt (isArrangement_dlmFetch hl z)
        (budgetLtThreeHalvesPos_dlmFetch hl hb z) rfl
      rw [dlmWhileWith_of_choose_some tb hl hch, dlmWhileSwapCost_of_choose_some tb hl hch]
      simp only [Nat.cast_add]
      linarith

/-! ### Lemma 9 (`lem:amortized_cost`) -/

/-- **Lemma 9 (`lem:amortized_cost`)**: In Stage 1 of any step (where `DLM` pays access +
reordering cost and `OFF` pays access cost), for any tie-breaker `tb` and valid parameters `P`,
`ΔDLM + ΔΦ + ΔΨ ≤ (3 + α) · 2^{κ + 1} · ΔOFF`. -/
theorem stage1_amortized_cost {r : ℕ} (P : PotentialParams r) (tb : TieBreaker α)
    {st : DLMState α} (hl : IsArrangement st.list) (hb : BudgetLtPos st)
    {lOff : List α} (hlOff : IsArrangement lOff) (R : MSSCRequest α r) :
    ((msscStepCost st.list R (dlmStepWith tb st R).list : ℕ) : ℝ) +
      (phi P (dlmStepWith tb st R).list lOff (dlmStepWith tb st R).budget -
        phi P st.list lOff st.budget) +
      (psi P (dlmStepWith tb st R).list lOff - psi P st.list lOff) ≤
      (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) * (accessCostStep lOff R : ℝ) := by
  set x := firstElem st.list R
  set st1 := dlmFetch st x
  set pre := dlmPreWhile st R R.items.card
  set fin := dlmStepWith tb st R
  have hxR : x ∈ R.items := firstElem_mem hl R
  have hpos_x : pos st.list x = accessCostStep st.list R := pos_firstElem_eq_accessCostStep hl R
  have hpre_eq : pre = increaseBudgets st1 R.items x ((pos st.list x : ℚ) / (R.items.card : ℚ)) :=
    dlmPreWhile_eq hl R R.items.card
  have hpre_list : pre.list = st1.list := by rw [hpre_eq, list_increaseBudgets]
  have hpre_arr : IsArrangement pre.list := isArrangement_dlmPreWhile hl R R.items.card
  have hpre_hb : BudgetLtThreeHalvesPos pre := budgetLtThreeHalvesPos_dlmPreWhile hl hb R
  -- Step 1: reduce true MSSC step cost to access + `fetch(x)` swaps + `while` swaps.
  have hcost_le :
      ((msscStepCost st.list R fin.list : ℕ) : ℝ) ≤
        (pos st.list x : ℝ) + ((st.list.idxOf x : ℕ) : ℝ) +
          ((dlmWhileSwapCost tb pre : ℕ) : ℝ) := by
    have hinv : inversions st.list fin.list ≤ st.list.idxOf x + dlmWhileSwapCost tb pre :=
      inversions_dlmStepWith_le tb hl R
    have hnat : msscStepCost st.list R fin.list ≤
        pos st.list x + st.list.idxOf x + dlmWhileSwapCost tb pre := by
      rw [msscStepCost_eq, ← hpos_x]
      omega
    exact_mod_cast hnat
  -- Step 2: `while` loop amortized cost is ≤ 0 (Lemma 8).
  have hwhile :
      ((dlmWhileSwapCost tb pre : ℕ) : ℝ) +
        (phi P fin.list lOff fin.budget - phi P pre.list lOff pre.budget) +
        (psi P fin.list lOff - psi P pre.list lOff) ≤ 0 :=
    dlmWhile_amortized_nonpos P tb hpre_arr hpre_hb hlOff
  -- Step 3: `fetch(x)` amortized cost is ≤ 2 π(x) - Φ_x (Lemma 7 + Φ'_x = 0).
  have hfetch := fetch_cost_amortized P hl (fun w => hb.nonneg w) hlOff x
  have hphi_st1_x : phiElem P st1.list lOff st1.budget x = 0 := by
    rw [phiElem_eq_phiVal, list_dlmFetch, pos_moveToFront_self, budget_dlmFetch_self,
      phiVal_one_zero]
  have hfetch_full :
      ((st.list.idxOf x : ℕ) : ℝ) +
        (phi P st1.list lOff st1.budget - phi P st.list lOff st.budget) +
        (psi P st1.list lOff - psi P st.list lOff) ≤
        2 * (pos st.list x : ℝ) - phiElem P st.list lOff st.budget x := by
    have hphi_split :
        phi P st1.list lOff st1.budget - phi P st.list lOff st.budget =
          (phiElem P st1.list lOff st1.budget x - phiElem P st.list lOff st.budget x) +
            ∑ w ∈ Finset.univ.erase x,
              (phiElem P st1.list lOff st1.budget w - phiElem P st.list lOff st.budget w) := by
      rw [phi_sub_eq_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ x)]
    linarith
  -- Step 4: budget increase step (Lines 3–4): `ΔΨ = 0`, only `y ∈ R \ {x}` change `Φ`.
  have hpsi_inc : psi P pre.list lOff = psi P st1.list lOff := by rw [hpre_list]
  have hphi_inc :
      phi P pre.list lOff pre.budget - phi P st1.list lOff st1.budget =
        ∑ y ∈ R.items.erase x,
          (phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y) := by
    rw [phi_sub_eq_sum, hpre_list]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hw => ?_
    have hnot : ¬ (w ∈ R.items ∧ w ≠ x) := by
      intro ⟨h1, h2⟩
      exact hw (Finset.mem_erase.2 ⟨h2, h1⟩)
    have hbw : pre.budget w = st1.budget w := by
      rw [hpre_eq, budget_increaseBudgets_of_not _ _ hnot]
    rw [phiElem_eq_phiVal, phiElem_eq_phiVal, hbw, sub_self]
  -- Combine Steps 1–4 into Equation (eq:alg_cost_1).
  have halg1 :
      ((msscStepCost st.list R fin.list : ℕ) : ℝ) +
        (phi P fin.list lOff fin.budget - phi P st.list lOff st.budget) +
        (psi P fin.list lOff - psi P st.list lOff) ≤
        3 * (pos st.list x : ℝ) - phiElem P st.list lOff st.budget x +
          ∑ y ∈ R.items.erase x,
            (phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y) := by
    linarith
  -- Helper: pointwise change `ΔΦ_y` for `y ∈ R \ {x}`.
  set δ : ℝ := (pos st.list x : ℝ) / (R.items.card : ℝ)
  have hδ_nn : 0 ≤ δ := by positivity
  have hcard_pos : (0 : ℝ) < (R.items.card : ℝ) := by
    exact_mod_cast Finset.card_pos.2 R.nonempty
  have hΔφ_y : ∀ y ∈ R.items.erase x,
      phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y =
        if binExp (pos st1.list y) ≤ binExp (pos lOff y) + P.κ then P.α * δ else -P.γ * δ := by
    intro y hy
    obtain ⟨hyx, hyR⟩ := Finset.mem_erase.1 hy
    have hbyQ : pre.budget y = st1.budget y + (pos st.list x : ℚ) / (R.items.card : ℚ) := by
      rw [hpre_eq, budget_increaseBudgets_of_mem _ _ hyR hyx]
    have hby : (pre.budget y : ℝ) = (st1.budget y : ℝ) + δ := by
      rw [hbyQ]
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_natCast, δ]
    exact phiElem_budget_add_sub P st1.list lOff hby
  have hΔφ_y_le : ∀ y ∈ R.items.erase x,
      phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y ≤ P.α * δ := by
    intro y hy
    rw [hΔφ_y y hy]
    split_ifs
    · exact le_refl _
    · nlinarith [P.α_nonneg, P.γ_nonneg]
  have hsum_erase_le :
      ∑ y ∈ R.items.erase x,
        (phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y) ≤
        P.α * (pos st.list x : ℝ) := by
    have hcard_er : (R.items.erase x).card = R.items.card - 1 := Finset.card_erase_of_mem hxR
    have hcard_le : ((R.items.erase x).card : ℝ) ≤ (R.items.card : ℝ) := by
      exact_mod_cast (by omega : (R.items.erase x).card ≤ R.items.card)
    calc
      ∑ y ∈ R.items.erase x,
          (phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y)
        ≤ ∑ _y ∈ R.items.erase x, (P.α * δ) := Finset.sum_le_sum hΔφ_y_le
      _ = ((R.items.erase x).card : ℝ) * (P.α * δ) := by
          simp only [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (R.items.card : ℝ) * (P.α * δ) := by
          have h1 : 0 ≤ P.α * δ := mul_nonneg P.α_nonneg hδ_nn
          nlinarith
      _ = P.α * (pos st.list x : ℝ) := by
          simp only [δ]
          rw [mul_left_comm, mul_div_cancel₀ _ (ne_of_gt hcard_pos)]
  -- Step 5: pick `u ∈ R` attaining `accessCostStep lOff R = pos lOff u` and split into 3 cases.
  obtain ⟨u, huR, hu_pos⟩ := exists_mem_pos_eq_accessCostStep lOff R
  have hphi_x_nn : 0 ≤ phiElem P st.list lOff st.budget x :=
    phiElem_nonneg P hb.toThreeHalves lOff x
  have hrhs_nn : 0 ≤ (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) * (accessCostStep lOff R : ℝ) := by
    have h3a : 0 ≤ 3 + P.α := by linarith [P.α_nonneg]
    positivity
  by_cases hcase1 : binExp (pos st.list x) ≤ binExp (pos lOff u) + P.κ
  · -- Case 1: `p(x) ≤ p*(u) + κ`
    have hpx_lt : pos st.list x < 2 ^ (binExp (pos st.list x) + 1) :=
      lt_pow_succ_binExp (pos st.list x)
    have hpow_le : 2 ^ (binExp (pos st.list x) + 1) ≤ 2 ^ (binExp (pos lOff u) + P.κ + 1) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hpow_u : 2 ^ binExp (pos lOff u) ≤ pos lOff u := pow_binExp_le (pos_ge_one lOff u)
    have hpos_x_le_nat : pos st.list x ≤ 2 ^ (P.κ + 1) * pos lOff u := by
      have h1 : 2 ^ (binExp (pos lOff u) + P.κ + 1) = 2 ^ (P.κ + 1) * 2 ^ binExp (pos lOff u) := by
        rw [← pow_add]
        congr 1
        omega
      calc
        pos st.list x ≤ 2 ^ (binExp (pos st.list x) + 1) := Nat.le_of_lt hpx_lt
        _ ≤ 2 ^ (binExp (pos lOff u) + P.κ + 1) := hpow_le
        _ = 2 ^ (P.κ + 1) * 2 ^ binExp (pos lOff u) := h1
        _ ≤ 2 ^ (P.κ + 1) * pos lOff u := Nat.mul_le_mul_left _ hpow_u
    have hpos_x_le : (pos st.list x : ℝ) ≤ (2 : ℝ) ^ (P.κ + 1) * (accessCostStep lOff R : ℝ) := by
      rw [← hu_pos]
      exact_mod_cast hpos_x_le_nat
    have h3a : 0 ≤ 3 + P.α := by linarith [P.α_nonneg]
    nlinarith
  · push Not at hcase1
    by_cases hux : u = x
    · -- Case 2: `p(x) ≥ p*(x) + κ + 1` and `u = x`
      subst hux
      have hbu_le : (st.budget x : ℝ) ≤ (3 / 2 : ℝ) * (pos st.list x : ℝ) := by
        have h := (Rat.cast_le (K := ℝ)).2 (le_of_lt (hb.toThreeHalves.lt_three_halves x))
        push_cast at h
        exact h
      have hpos_x_nn : (0 : ℝ) ≤ (pos st.list x : ℝ) := Nat.cast_nonneg _
      have hphi_x_ge : (P.β - (3 / 2 : ℝ) * P.γ) * (pos st.list x : ℝ) ≤
          phiElem P st.list lOff st.budget x := by
        rw [phiElem_eq_phiVal, phiVal_of_gt P _ hcase1]
        nlinarith [P.γ_nonneg]
      nlinarith [P.hβ]
    · -- Case 3: `p(x) ≥ p*(u) + κ + 1` and `u ∈ R \ {x}`
      have hu_er : u ∈ R.items.erase x := Finset.mem_erase.2 ⟨hux, huR⟩
      have hpos_lt : pos st.list x < pos st.list u := pos_firstElem_lt_of_mem_ne hl R huR hux
      have hpos_st1_u : pos st1.list u = pos st.list u := pos_moveToFront_of_gt hl hpos_lt
      have hexp_u : binExp (pos st.list x) ≤ binExp (pos st1.list u) := by
        rw [hpos_st1_u]
        exact binExp_mono (Nat.le_of_lt hpos_lt)
      have hnot_le_u : ¬ binExp (pos st1.list u) ≤ binExp (pos lOff u) + P.κ := by omega
      have hΔφ_u :
          phiElem P st1.list lOff pre.budget u - phiElem P st1.list lOff st1.budget u =
            -P.γ * δ := by
        rw [hΔφ_y u hu_er]
        simp only [hnot_le_u, ↓reduceIte]
      have hsum_case3 :
          ∑ y ∈ R.items.erase x,
            (phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y) ≤
            (P.α - P.γ / (r : ℝ)) * (pos st.list x : ℝ) := by
        rw [← Finset.add_sum_erase _ _ hu_er, hΔφ_u]
        have hrest_le :
            ∑ y ∈ (R.items.erase x).erase u,
              (phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y) ≤
              (((R.items.erase x).erase u).card : ℝ) * (P.α * δ) := by
          calc
            ∑ y ∈ (R.items.erase x).erase u,
                (phiElem P st1.list lOff pre.budget y - phiElem P st1.list lOff st1.budget y)
              ≤ ∑ _y ∈ (R.items.erase x).erase u, (P.α * δ) :=
                Finset.sum_le_sum fun y hy => hΔφ_y_le y (Finset.mem_of_mem_erase hy)
            _ = (((R.items.erase x).erase u).card : ℝ) * (P.α * δ) := by
                simp only [Finset.sum_const, nsmul_eq_mul]
        have hcard_er2 : ((R.items.erase x).erase u).card ≤ R.items.card :=
          (Finset.card_le_card (Finset.erase_subset _ _)).trans
            (Finset.card_le_card (Finset.erase_subset _ _))
        have hcard_er2R : (((R.items.erase x).erase u).card : ℝ) ≤ (R.items.card : ℝ) := by
          exact_mod_cast hcard_er2
        have hrest_le_α :
            (((R.items.erase x).erase u).card : ℝ) * (P.α * δ) ≤ P.α * (pos st.list x : ℝ) := by
          have h1 : 0 ≤ P.α * δ := mul_nonneg P.α_nonneg hδ_nn
          have h2 : (R.items.card : ℝ) * (P.α * δ) = P.α * (pos st.list x : ℝ) := by
            simp only [δ]
            rw [mul_left_comm, mul_div_cancel₀ _ (ne_of_gt hcard_pos)]
          nlinarith
        have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast R.one_le_bound
        have hs_le_r : (R.items.card : ℝ) ≤ (r : ℝ) := by exact_mod_cast R.card_le
        have hγ_div : P.γ / (r : ℝ) * (pos st.list x : ℝ) ≤ P.γ * δ := by
          have hpx_nn : (0 : ℝ) ≤ (pos st.list x : ℝ) := Nat.cast_nonneg _
          have hγx_nn : 0 ≤ P.γ * (pos st.list x : ℝ) := mul_nonneg P.γ_nonneg hpx_nn
          have hdiv := div_le_div_of_nonneg_left hγx_nn hcard_pos hs_le_r
          simp only [δ]
          linarith [show P.γ / (r : ℝ) * (pos st.list x : ℝ) =
            P.γ * (pos st.list x : ℝ) / (r : ℝ) by ring,
            show P.γ * ((pos st.list x : ℝ) / (R.items.card : ℝ)) =
            P.γ * (pos st.list x : ℝ) / (R.items.card : ℝ) by ring]
        linarith
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast R.one_le_bound
      have h3a_le : 3 + P.α ≤ P.γ / (r : ℝ) := (le_div_iff₀ hr_pos).2 P.hγ
      have hpos_x_nn : (0 : ℝ) ≤ (pos st.list x : ℝ) := Nat.cast_nonneg _
      nlinarith

/-! ### Theorem 10 (`thm:DLMSO`) — Static and Learning Scenarios -/

/-- Telescoping static amortized bound for `dlmWith` from any valid memory state `st`. -/
theorem dlmWith_static_bound_from {r : ℕ} (P : PotentialParams r) (tb : TieBreaker α)
    {st : DLMState α} (hl : IsArrangement st.list) (hb : BudgetLtPos st)
    {lOff : List α} (hlOff : IsArrangement lOff) (reqs : List (MSSCRequest α r)) :
    (((dlmWith α r tb).costFrom st reqs : ℕ) : ℝ) +
      phi P ((dlmWith α r tb).runMem st reqs).list lOff
        ((dlmWith α r tb).runMem st reqs).budget +
      psi P ((dlmWith α r tb).runMem st reqs).list lOff ≤
      (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) * (staticCost lOff reqs : ℝ) +
        phi P st.list lOff st.budget + psi P st.list lOff := by
  induction reqs generalizing st with
  | nil =>
    change ((0 : ℕ) : ℝ) + phi P st.list lOff st.budget + psi P st.list lOff ≤
      (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) * ((0 : ℕ) : ℝ) +
        phi P st.list lOff st.budget + psi P st.list lOff
    simp only [Nat.cast_zero, mul_zero, zero_add, le_refl]
  | cons R rs ih =>
    have hstep := stage1_amortized_cost P tb hl hb hlOff R
    have hnext_arr : IsArrangement (dlmStepWith tb st R).list :=
      isArrangement_dlmWhileWith tb (isArrangement_dlmPreWhile hl R R.items.card)
    have hnext_hb : BudgetLtPos (dlmStepWith tb st R) := budgetLtPos_dlmStepWith tb hl hb R
    have hrec := ih hnext_arr hnext_hb
    change ((msscStepCost st.list R (dlmStepWith tb st R).list +
        (dlmWith α r tb).costFrom (dlmStepWith tb st R) rs : ℕ) : ℝ) +
      phi P ((dlmWith α r tb).runMem (dlmStepWith tb st R) rs).list lOff
        ((dlmWith α r tb).runMem (dlmStepWith tb st R) rs).budget +
      psi P ((dlmWith α r tb).runMem (dlmStepWith tb st R) rs).list lOff ≤
      (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) * ((accessCostStep lOff R + staticCost lOff rs : ℕ) : ℝ) +
        phi P st.list lOff st.budget + psi P st.list lOff
    push_cast
    linarith

/-- **Theorem 10 (explicit ratio, `thm:DLMSO`)**: For any tie-breaker `tb`, `dlmWith α r tb` is
`(10 * 2^κ, (45r + 30) * n * (n + 1))`-competitive in the static scenario (where `10 * 2^κ <
900 r + 600`). -/
theorem dlmWith_isStaticCompetitive_explicit (r : ℕ) (tb : TieBreaker α) :
    IsStaticCompetitive (dlmWith α r tb)
      (10 * 2 ^ canonicalKappa r)
      ((45 * r + 30) * (Fintype.card α * (Fintype.card α + 1))) := by
  intro s₀ lOff reqs hs₀ hlOff
  set P := canonicalParams r
  have htel := dlmWith_static_bound_from P tb hs₀ (budgetLtPos_init s₀) hlOff reqs
  have hfin_valid : (dlmWith α r tb).ValidMem ((dlmWith α r tb).runMem (DLMState.init s₀) reqs) :=
    (dlmWith α r tb).validMem_runMem ⟨hs₀, budgetLtPos_init s₀⟩ reqs
  have hphi_fin_nn : 0 ≤ phi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list lOff
      ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).budget :=
    phi_nonneg P hfin_valid.2.toThreeHalves lOff
  have hpsi_fin_nn : 0 ≤ psi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list lOff :=
    psi_nonneg P _ lOff
  have hinit := phi_add_psi_init_le P hs₀ lOff
  have hcost_eq : (dlmWith α r tb).cost s₀ reqs =
      (dlmWith α r tb).costFrom (DLMState.init s₀) reqs :=
    (dlmWith α r tb).cost_eq_costFrom hs₀ reqs
  have hcoef : (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) = ((10 * 2 ^ canonicalKappa r : ℕ) : ℝ) := by
    rw [canonicalParams_α, canonicalParams_κ]
    push_cast
    rw [pow_succ']
    ring
  have hadd : 3 * P.β * ((Fintype.card α * (Fintype.card α + 1) : ℕ) : ℝ) / 2 ≤
      (((45 * r + 30) * (Fintype.card α * (Fintype.card α + 1)) : ℕ) : ℝ) := by
    rw [canonicalParams_β]
    push_cast
    have hnn : (0 : ℝ) ≤ (Fintype.card α : ℝ) * ((Fintype.card α : ℝ) + 1) := by positivity
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    nlinarith
  have hreal : (((dlmWith α r tb).cost s₀ reqs : ℕ) : ℝ) ≤
      (((10 * 2 ^ canonicalKappa r) * staticCost lOff reqs +
        (45 * r + 30) * (Fintype.card α * (Fintype.card α + 1)) : ℕ) : ℝ) := by
    have htel' : (((dlmWith α r tb).costFrom (DLMState.init s₀) reqs : ℕ) : ℝ) +
        phi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list lOff
          ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).budget +
        psi P ((dlmWith α r tb).runMem (DLMState.init s₀) reqs).list lOff ≤
        (3 + P.α) * (2 : ℝ) ^ (P.κ + 1) * (staticCost lOff reqs : ℝ) +
          phi P s₀ lOff (DLMState.init s₀).budget + psi P s₀ lOff := htel
    rw [hcost_eq, Nat.cast_add, Nat.cast_mul, ← hcoef]
    linarith
  exact_mod_cast hreal

/-- **Theorem 10 (`thm:DLMSO`, explicit `1500 * r` ratio)**: For `1 ≤ r` and any tie-breaker `tb`,
`dlmWith α r tb` is `(1500 * r, (45r + 30) * n * (n + 1))`-competitive in the static scenario. -/
theorem dlmWith_isStaticCompetitive {r : ℕ} (hr : 1 ≤ r) (tb : TieBreaker α) :
    IsStaticCompetitive (dlmWith α r tb)
      (1500 * r)
      ((45 * r + 30) * (Fintype.card α * (Fintype.card α + 1))) := by
  intro s₀ lOff reqs hs₀ hlOff
  have hexp := dlmWith_isStaticCompetitive_explicit (α := α) r tb s₀ lOff reqs hs₀ hlOff
  have hpow := two_pow_canonicalKappa_lt r
  have hratio : 10 * 2 ^ canonicalKappa r ≤ 1500 * r := by omega
  calc
    (dlmWith α r tb).cost s₀ reqs
      ≤ 10 * 2 ^ canonicalKappa r * staticCost lOff reqs +
          (45 * r + 30) * (Fintype.card α * (Fintype.card α + 1)) := hexp
    _ ≤ 1500 * r * staticCost lOff reqs +
          (45 * r + 30) * (Fintype.card α * (Fintype.card α + 1)) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hratio) _

end StaticAnalysis

/-- **Theorem 10 (`thm:DLMSO`)**: `DLM` is `O(r)`-competitive in the static scenario: there exists
a universal constant `C` (`C = 1500`) independent of `r` and `n` such that for all `r ≥ 1` and
every finite universe `α`, `dlm α r` is `(C * r, ξ)`-competitive in the static scenario for an
additive constant `ξ` independent of the initial arrangements and request sequence. -/
theorem dlm_static_competitive :
    ∃ C : ℕ, ∀ (r : ℕ), 1 ≤ r → ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∃ ξ : ℕ, IsStaticCompetitive (dlm α r) (C * r) ξ :=
  ⟨1500, fun r hr α _ _ =>
    ⟨(45 * r + 30) * (Fintype.card α * (Fintype.card α + 1)),
      dlmWith_isStaticCompetitive hr rightmostTieBreaker⟩⟩

/-- **Learning scenario corollary (Section 1.4)**: `DLM` is `O(r)`-competitive in the learning
scenario. -/
theorem dlm_learning_competitive :
    ∃ C : ℕ, ∀ (r : ℕ), 1 ≤ r → ∀ (α : Type) [Fintype α] [DecidableEq α],
      ∃ ξ : ℕ, IsLearningCompetitive (dlm α r) (C * r) ξ := by
  obtain ⟨C, hC⟩ := dlm_static_competitive
  refine ⟨C, fun r hr α _ _ => ?_⟩
  obtain ⟨ξ, hξ⟩ := hC r hr α
  exact ⟨ξ, hξ.toLearning⟩

end Papers.arxiv_2306_17755
