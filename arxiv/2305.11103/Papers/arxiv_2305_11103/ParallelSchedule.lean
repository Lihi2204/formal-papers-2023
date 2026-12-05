module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Thiru Senthil, "Blockwise inversion and
   algorithms for inverting large partitioned matrices", arXiv:2305.11103,
   https://arxiv.org/abs/2305.11103. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11103.BlockingPartition

import Mathlib.Tactic.Ring

/-!
# `stepid`/`loopid` Parallel Schedule and Iterative Update Map

This module formalizes the `stepid`/`loopid` execution schedule, decoded operation rules,
and `fig:updownmap` iterative accumulation map from Sections 5.3--5.4 and 5.6 of
R. Thiru Senthil, *"Blockwise inversion and algorithms for inverting large partitioned
matrices"* (`arXiv:2305.11103`), building on `BlockingPartition` under standard Lean axioms.

## Main declarations

- **Sections 5.3--5.4 (`stepid`/`loopid` schedule and binary characterization)**:
  `stepCount`, `setBitPosDesc`, `loopId`, `loopId_antitone`, `loopId_strictAnti_on_pos`,
  `lastNonZeroLoc`, `lastNonZeroLoc_eq_bitWeight`,
  `loopId_prefix_preserved_of_exists_clear_lt`, `loopId_carry_of_decrement_chain`,
  `lastNonZeroVal`, `lastNonZeroVal_eq`, `arrowLevelsFromList`,
  `arrowLevelsFromList_eq_range'`, `decodeStepOp`, `decodeStepOp_odd`, `decodeStepOp_even`,
  `decodeStepOp_provisional_bounds`, `loopId_table_k3`, and `tabComplete_discrepancies_k3`.
- **Section 5.6 (`fig:updownmap` iterative accumulation map)**:
  `upDownIterCount`, `upDownIterCount_self`, `upDownIterCount_eq_one_iff`,
  `upDownIterCount_symm`, `upDownIterCount_triangle`, `upDownIterCount_le_add_one`,
  `upDownIterCount_le_subblock_order`, `upDownIterCount_step_pred`,
  `upDownIterCount_fig_eight`.

## Source correspondence

- Sections 5.3--5.4, Fig. 5 and Tables 3--5: `stepCount`, `setBitPosDesc`, `loopId`,
  `decodeStepOp`, `loopId_table_k3`, `tabComplete_discrepancies_k3`.
- Section 5.6, Fig. 6: `upDownIterCount`, `upDownIterCount_self`,
  `upDownIterCount_step_pred`, `upDownIterCount_fig_eight`.

## Formalization Notes

Several indexing and table entries in Section 5 of `arXiv:2305.11103` differ from the
algorithm's governing rules:
1. In Section 5.1, the generic bottom row of Table 2 labels block sizes as `m_0, ..., m_{N_k}`
   (`N_k + 1` labels), whereas `N_k` blocks are indexed `0, ..., N_k - 1`.
2. In Section 5.2, the subproblem count `k / (2^1)` and `2^{(k/j)}` stands in for
   `2^k / 2^(j+1) = 2^{k-j-1}`, and the 0-based quadrant block offsets `l * 2^j` and `(l+1) * 2^j`
   would overlap across consecutive subproblems `l, l+1`; disjoint blocks require `2 * l * 2^j`
   and `(2 * l + 1) * 2^j` (verified in `naiveQuadrantOffset_overlap`).
3. In Section 5.4, the two bullets defining the `loopid` rules write "first non-zero element" in
   place of "last non-zero element" and write `p_{i+1} = p_i` in place of `p_{i+1} = p_i + 1`.
4. In Table 5 (`tab:complete`), rows `5`, `6`, `9`, `10`, and `N_s - 2`, `N_s - 1` list source `M`
   instead of `T_{p_1 - 1}` (`T_2` or `T_3`), and rows `6`, `7` list location `1`, `2` instead of
   `2`, `3` (verified formally in `tabComplete_discrepancies_k3`).
5. In Section 5.5, the prose swaps `B^l` and `C^l` when stating which block orders match the
   row-orders of `A^l` and `D^l`; compatibility requires `rowOrders(B^l) = colOrders(C^l) =
   orders(A^l)` and `colOrders(B^l) = rowOrders(C^l) = orders(D^l)`.
-/

@[expose] public section

namespace Papers.arxiv_2305_11103

/-! ### 1. Sections 5.3--5.4: `stepid`, `loopid` Schedule, and Operation Decoding -/

section LoopIdSchedule

/-- Total number of parallel steps `N_s = 2 * 2^k - 1 = 2^(k+1) - 1`. -/
def stepCount (k : ℕ) : ℕ := 2 * 2 ^ k - 1

/-- Definitional formula for `stepCount`. -/
theorem stepCount_def (k : ℕ) : stepCount k = 2 * 2 ^ k - 1 := rfl

@[simp, grind =] theorem stepCount_zero : stepCount 0 = 1 := rfl

/-- Exponential form `stepCount k = 2 ^ (k + 1) - 1`. -/
theorem stepCount_eq_two_pow_sub_one (k : ℕ) : stepCount k = 2 ^ (k + 1) - 1 := by
  rw [stepCount, Nat.pow_succ, Nat.mul_comm]

/-- `stepCount k` is always positive. -/
theorem stepCount_pos (k : ℕ) : 0 < stepCount k := by
  rw [stepCount_eq_two_pow_sub_one]
  have : 2 ≤ 2 ^ (k + 1) :=
    le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
  omega

/-- Descending list of `1`-based set-bit positions of `s` below `k + 1`. -/
def setBitPosDesc (k s : ℕ) : List ℕ :=
  ((List.range (k + 1)).reverse.filter fun b => s.testBit b).map (· + 1)

/-- Definitional formula for `setBitPosDesc`. -/
theorem setBitPosDesc_def (k s : ℕ) :
    setBitPosDesc k s = ((List.range (k + 1)).reverse.filter fun b => s.testBit b).map (· + 1) :=
  rfl

/-- The `loopid` array of length `n = k + 1` at step `s`, formed by listing the `1`-based
active bit positions of `s` in descending order and right-padding with zeros. -/
def loopId (k s : ℕ) (i : Fin (k + 1)) : ℕ := (setBitPosDesc k s).getD i.val 0

/-- Definitional formula for `loopId`. -/
theorem loopId_def (k s : ℕ) (i : Fin (k + 1)) :
    loopId k s i = (setBitPosDesc k s).getD i.val 0 := rfl

/-- Membership characterization for `setBitPosDesc k s`. -/
theorem mem_setBitPosDesc_iff {k s x : ℕ} :
    x ∈ setBitPosDesc k s ↔ 1 ≤ x ∧ x ≤ k + 1 ∧ s.testBit (x - 1) = true := by
  simp only [setBitPosDesc, List.mem_map, List.mem_filter, List.mem_reverse, List.mem_range]
  constructor
  · rintro ⟨b, ⟨hb, hbit⟩, rfl⟩; exact ⟨by omega, by omega, hbit⟩
  · rintro ⟨hx1, hxk, hbit⟩; refine ⟨x - 1, ⟨by omega, ?_⟩, by omega⟩; simpa using hbit

/-- Every entry of `setBitPosDesc k s` is strictly positive. -/
theorem setBitPosDesc_pos {k s x : ℕ} (hx : x ∈ setBitPosDesc k s) : 0 < x :=
  (mem_setBitPosDesc_iff.mp hx).1

/-- Length of `setBitPosDesc k s` is at most `k + 1`. -/
theorem setBitPosDesc_length_le (k s : ℕ) : (setBitPosDesc k s).length ≤ k + 1 := by
  unfold setBitPosDesc; rw [List.length_map]
  exact List.length_filter_le _ _ |>.trans_eq (by simp)

/-- `setBitPosDesc k s` is strictly decreasing. -/
theorem setBitPosDesc_pairwise_gt (k s : ℕ) : (setBitPosDesc k s).Pairwise (· > ·) := by
  unfold setBitPosDesc; rw [List.pairwise_map]; apply List.Pairwise.filter
  have hrange : (List.range (k + 1)).Pairwise (· < ·) := by
    rw [List.pairwise_iff_get]; intro i j hij; simpa using hij
  exact (List.pairwise_reverse.mpr hrange).imp fun {a b} hab => Nat.succ_lt_succ hab

/-- Prepending bit `k + 1` when `s.testBit (k + 1) = true`. -/
theorem setBitPosDesc_succ_of_testBit_true {k s : ℕ} (h : s.testBit (k + 1) = true) :
    setBitPosDesc (k + 1) s = (k + 2) :: setBitPosDesc k s := by
  unfold setBitPosDesc; rw [List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.filter_cons, h]; simp

/-- Preserving `setBitPosDesc` when `s.testBit (k + 1) = false`. -/
theorem setBitPosDesc_succ_of_testBit_false {k s : ℕ} (h : s.testBit (k + 1) = false) :
    setBitPosDesc (k + 1) s = setBitPosDesc k s := by
  unfold setBitPosDesc; rw [List.range_succ, List.reverse_append, List.reverse_singleton,
    List.singleton_append, List.filter_cons, h]; simp

/-- Extending `k` preserves `setBitPosDesc k s` whenever `s < 2 ^ (k + 1)`. -/
theorem setBitPosDesc_succ_eq_of_lt {k s : ℕ} (h : s < 2 ^ (k + 1)) :
    setBitPosDesc (k + 1) s = setBitPosDesc k s :=
  setBitPosDesc_succ_of_testBit_false (Nat.testBit_eq_false_of_lt h)

private theorem testBit_add_two_pow_lt {k s b : ℕ} (hb : b < k + 1) :
    (2 ^ (k + 1) + s).testBit b = s.testBit b := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  obtain ⟨d, hd⟩ : ∃ d, k + 1 = b + (d + 1) := ⟨k - b, by omega⟩
  rw [hd, Nat.pow_add, Nat.mul_add_div (Nat.two_pow_pos b), Nat.pow_succ]
  have hmod : (2 ^ d * 2 + s / 2 ^ b) % 2 = (s / 2 ^ b) % 2 := by omega
  simp [Nat.one_and_eq_mod_two, hmod]

/-- Dyadic upper-half recurrence: adding `2 ^ (k + 1)` prepends `k + 2` to `setBitPosDesc k s`. -/
theorem setBitPosDesc_add_two_pow {k s : ℕ} (hs : s < 2 ^ (k + 1)) :
    setBitPosDesc (k + 1) (2 ^ (k + 1) + s) = (k + 2) :: setBitPosDesc k s := by
  have hself : (2 ^ (k + 1) + s).testBit (k + 1) = true := by
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.add_comm, Nat.add_div_right _ (Nat.two_pow_pos (k + 1)), Nat.div_eq_of_lt hs]; decide
  rw [setBitPosDesc_succ_of_testBit_true hself]; congr 1; unfold setBitPosDesc; congr 1
  refine List.filter_congr fun b hb => ?_
  simp only [List.mem_reverse, List.mem_range] at hb; exact testBit_add_two_pow_lt hb

private theorem testBit_succ_div_two (n b : ℕ) : n.testBit (b + 1) = (n / 2).testBit b := by
  simp [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

/-- Right-shift decomposition of `setBitPosDesc (k + 1) s`. -/
theorem setBitPosDesc_step_div_two (k s : ℕ) :
    setBitPosDesc (k + 1) s =
      (setBitPosDesc k (s / 2)).map (· + 1) ++ if s.testBit 0 then [1] else [] := by
  unfold setBitPosDesc
  rw [List.range_succ_eq_map, List.reverse_cons, ← List.map_reverse, List.filter_append,
    List.map_append]
  have hhead : ((List.range (k + 1)).reverse.map Nat.succ).filter (fun b => s.testBit b) =
      ((List.range (k + 1)).reverse.filter (fun b => (s / 2).testBit b)).map Nat.succ := by
    rw [List.filter_map]; congr 1
    exact List.filter_congr fun b _ => testBit_succ_div_two s b
  rw [hhead, List.map_map]
  have htail :
      ([0].filter (fun b => s.testBit b)).map (· + 1) = if s.testBit 0 then [1] else [] := by
    cases h0 : s.testBit 0 <;> simp [h0]
  rw [htail]

/-- For `s < 2 ^ (k + 1)`, `(setBitPosDesc k s).length` equals `bitWeight s`. -/
theorem setBitPosDesc_length_eq_bitWeight {k s : ℕ} (hs : s < 2 ^ (k + 1)) :
    (setBitPosDesc k s).length = bitWeight s := by
  rw [bitWeight_eq_countP_range hs]; unfold setBitPosDesc
  rw [List.length_map, List.filter_reverse, List.length_reverse, ← List.countP_eq_length_filter]

/-- `lastNonZeroLoc k s` (the 1-based location of the last nonzero entry of `loopId k s`)
equals `(setBitPosDesc k s).length`. -/
def lastNonZeroLoc (k s : ℕ) : ℕ := (setBitPosDesc k s).length

/-- Definitional formula for `lastNonZeroLoc`. -/
theorem lastNonZeroLoc_def (k s : ℕ) : lastNonZeroLoc k s = (setBitPosDesc k s).length := rfl

/-- For `s ≤ stepCount k`, `lastNonZeroLoc k s = bitWeight s`. -/
theorem lastNonZeroLoc_eq_bitWeight {k s : ℕ} (hs : s ≤ stepCount k) :
    lastNonZeroLoc k s = bitWeight s := by
  rw [lastNonZeroLoc_def]; apply setBitPosDesc_length_eq_bitWeight
  rw [stepCount_eq_two_pow_sub_one] at hs; have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _; omega

/-- For `1 ≤ s ≤ stepCount k`, `setBitPosDesc k s` is nonempty. -/
theorem setBitPosDesc_ne_nil {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k) :
    setBitPosDesc k s ≠ [] := by
  intro hnil
  have hbw : bitWeight s = 0 := by
    have := lastNonZeroLoc_eq_bitWeight hs
    rw [lastNonZeroLoc_def, hnil, List.length_nil] at this; exact this.symm
  rw [bitWeight_eq_zero_iff] at hbw; omega

private theorem list_getD_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by simp [List.getD, hi]

private theorem list_getD_ge {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : l.length ≤ i) :
    l.getD i d = d := by simp [List.getD, hi]

/-- Positivity of `loopId k s` below `lastNonZeroLoc k s`. -/
theorem loopId_pos_of_lt {k s : ℕ} {i : Fin (k + 1)} (hi : i.val < lastNonZeroLoc k s) :
    0 < loopId k s i := by
  rw [loopId_def]; rw [lastNonZeroLoc_def] at hi; rw [list_getD_lt _ _ hi]
  exact setBitPosDesc_pos (List.getElem_mem hi)

/-- Zero padding of `loopId k s` at and beyond `lastNonZeroLoc k s`. -/
theorem loopId_eq_zero_of_ge {k s : ℕ} {i : Fin (k + 1)} (hi : lastNonZeroLoc k s ≤ i.val) :
    loopId k s i = 0 := by
  rw [loopId_def]; rw [lastNonZeroLoc_def] at hi; exact list_getD_ge _ _ hi

@[simp, grind =] theorem loopId_ne_zero_iff {k s : ℕ} {i : Fin (k + 1)} :
    loopId k s i ≠ 0 ↔ i.val < lastNonZeroLoc k s :=
  ⟨fun hne => by by_contra hge; exact hne (loopId_eq_zero_of_ge (Nat.le_of_not_lt hge)),
   fun hlt => (loopId_pos_of_lt hlt).ne'⟩

/-- `loopId k s` is monotonically non-increasing across its array indices. -/
theorem loopId_antitone (k s : ℕ) : Antitone (loopId k s) := by
  intro i j hij
  rcases Nat.lt_or_ge j.val (setBitPosDesc k s).length with hj | hj
  · have hi : i.val < (setBitPosDesc k s).length := lt_of_le_of_lt hij hj
    rw [loopId_def, loopId_def, list_getD_lt _ _ hi, list_getD_lt _ _ hj]
    rcases eq_or_lt_of_le hij with heq | hlt
    · subst heq; exact le_rfl
    · exact le_of_lt ((List.pairwise_iff_getElem.mp (setBitPosDesc_pairwise_gt k s))
        i.val j.val hi hj hlt)
  · rw [loopId_eq_zero_of_ge hj]; exact Nat.zero_le _

/-- On nonzero positions, `loopId k s` is strictly decreasing. -/
theorem loopId_strictAnti_on_pos {k s : ℕ} {i j : Fin (k + 1)} (hij : i < j)
    (hj : loopId k s j ≠ 0) : loopId k s j < loopId k s i := by
  have hjlen : j.val < (setBitPosDesc k s).length := loopId_ne_zero_iff.mp hj
  have hilen : i.val < (setBitPosDesc k s).length := lt_trans hij hjlen
  rw [loopId_def, loopId_def, list_getD_lt _ _ hilen, list_getD_lt _ _ hjlen]
  exact (List.pairwise_iff_getElem.mp (setBitPosDesc_pairwise_gt k s))
    i.val j.val hilen hjlen hij

private theorem testBit_succ_eq_self_of_exists_clear_lt {s b : ℕ}
    (hex : ∃ c < b, s.testBit c = false) : ∀ d ≥ b, (s + 1).testBit d = s.testBit d := by
  induction b generalizing s with
  | zero => rcases hex with ⟨c, hc, _⟩; omega
  | succ b ih =>
    intro d hd; rcases hex with ⟨c, hcb, hc0⟩
    by_cases h0 : s.testBit 0 = false
    · have heven : s % 2 = 0 := by
        rw [testBit_zero_eq_decide] at h0; simp only [decide_eq_false_iff_not] at h0; omega
      have hdiv : (s + 1) / 2 = s / 2 := by omega
      cases d with | zero => omega | succ d =>
        rw [testBit_succ_div_two, testBit_succ_div_two, hdiv]
    · have h0t : s.testBit 0 = true := by cases hs0 : s.testBit 0 <;> simp_all
      have hcpos : 0 < c := by
        rcases eq_or_ne c 0 with rfl | hc0'
        · rw [h0t] at hc0; cases hc0
        · exact Nat.pos_of_ne_zero hc0'
      have hodd : s % 2 = 1 := by rw [testBit_zero_eq_decide] at h0t; simpa using h0t
      have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
      have hdivc : (s / 2).testBit (c - 1) = false := by
        rw [← testBit_succ_div_two, Nat.sub_add_cancel hcpos]; exact hc0
      cases d with | zero => omega | succ d =>
        rw [testBit_succ_div_two, testBit_succ_div_two, hdiv]
        exact ih ⟨c - 1, by omega, hdivc⟩ d (by omega)

/-- Persistence property: if `x` appears in `loopId k s` (`x = b + 1`) and some lower bit
`c < b` is `0`, then all bits `≥ b` are unchanged in `s + 1`. -/
theorem loopId_prefix_preserved_of_exists_clear_lt {k s b : ℕ}
    (hex : ∃ c < b, s.testBit c = false) :
    (setBitPosDesc k (s + 1)).filter (fun v => b + 1 ≤ v) =
      (setBitPosDesc k s).filter (fun v => b + 1 ≤ v) := by
  unfold setBitPosDesc; rw [List.filter_map, List.filter_map]; congr 1
  simp only [List.filter_filter]
  refine List.filter_congr fun d _ => ?_
  by_cases hdb : b + 1 ≤ d + 1
  · rw [testBit_succ_eq_self_of_exists_clear_lt hex d (by omega)]
  · simp [hdb]

private theorem testBit_succ_of_forall_true_le {s b : ℕ} (hall : ∀ c ≤ b, s.testBit c = true) :
    (∀ c ≤ b, (s + 1).testBit c = false) ∧ (s + 1).testBit (b + 1) = !s.testBit (b + 1) := by
  induction b generalizing s with
  | zero =>
    have h0 : s.testBit 0 = true := hall 0 le_rfl
    have hodd : s % 2 = 1 := by rw [testBit_zero_eq_decide] at h0; simpa using h0
    refine ⟨fun c hc => ?_, ?_⟩
    · have hc0 : c = 0 := by omega
      subst hc0; rw [testBit_zero_eq_decide]; simp [show (s + 1) % 2 ≠ 1 by omega]
    · have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
      rw [testBit_succ_div_two, testBit_succ_div_two, hdiv, testBit_zero_eq_decide,
        testBit_zero_eq_decide]
      rcases Nat.mod_two_eq_zero_or_one (s / 2) with hm | hm <;> simp [Nat.add_mod, hm]
  | succ b ih =>
    have h0 : s.testBit 0 = true := hall 0 (Nat.zero_le _)
    have hodd : s % 2 = 1 := by rw [testBit_zero_eq_decide] at h0; simpa using h0
    have hdiv : (s + 1) / 2 = s / 2 + 1 := by omega
    obtain ⟨ihlo, ihhi⟩ := ih fun c hc => by
      rw [← testBit_succ_div_two]; exact hall (c + 1) (by omega)
    refine ⟨fun c hc => ?_, ?_⟩
    · cases c with
      | zero => rw [testBit_zero_eq_decide]; simp [show (s + 1) % 2 ≠ 1 by omega]
      | succ c => rw [testBit_succ_div_two, hdiv]; exact ihlo c (by omega)
    · rw [testBit_succ_div_two, hdiv, ihhi, ← testBit_succ_div_two]

/-- Carry termination property: once all positions `b + 1, b, ..., 1` below `x` are active
(`s.testBit c = true` for `c ≤ b`), advancing `s ↦ s + 1` clears `1, ..., b + 1` and toggles
bit `b + 1`. -/
theorem loopId_carry_of_decrement_chain {s b : ℕ} (hall : ∀ c ≤ b, s.testBit c = true) :
    (∀ c ≤ b, (s + 1).testBit c = false) ∧ (s + 1).testBit (b + 1) = !s.testBit (b + 1) :=
  testBit_succ_of_forall_true_le hall

/-- Value of the last nonzero entry in `loopId k s` (returning `0` when `s = 0`). -/
def lastNonZeroVal (k s : ℕ) : ℕ := (setBitPosDesc k s).getLast?.getD 0

/-- Definitional formula for `lastNonZeroVal`. -/
theorem lastNonZeroVal_def (k s : ℕ) :
    lastNonZeroVal k s = (setBitPosDesc k s).getLast?.getD 0 := rfl

/-- For `1 ≤ s ≤ stepCount k`, `lastNonZeroVal k s = 1 + bitTrailingZeros s`. -/
theorem lastNonZeroVal_eq {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k) :
    lastNonZeroVal k s = 1 + bitTrailingZeros s := by
  have hlt : s < 2 ^ (k + 1) := by
    rw [stepCount_eq_two_pow_sub_one] at hs; have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _; omega
  clear hs
  induction k generalizing s with
  | zero =>
    have hs1 : s = 1 := by omega
    subst hs1; rw [bitTrailingZeros_eq_zero_of_odd (by decide)]; decide
  | succ k ih =>
    rw [lastNonZeroVal_def, setBitPosDesc_step_div_two]
    by_cases h0 : s.testBit 0 = true
    · have hodd : s % 2 = 1 := by rw [testBit_zero_eq_decide] at h0; simpa using h0
      simp only [h0, ite_true, List.getLast?_append_of_ne_nil _ (List.cons_ne_nil 1 [])]
      rw [bitTrailingZeros_eq_zero_of_odd hodd]; rfl
    · have h0f : s.testBit 0 = false := by cases hb : s.testBit 0 <;> simp_all
      have heven : s % 2 = 0 := by
        rw [testBit_zero_eq_decide] at h0f; simp only [decide_eq_false_iff_not] at h0f; omega
      have hsdivlt : s / 2 < 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact Nat.div_lt_of_lt_mul hlt
      have hne : setBitPosDesc k (s / 2) ≠ [] :=
        setBitPosDesc_ne_nil (by omega) (by rw [stepCount_eq_two_pow_sub_one]; omega)
      simp only [h0f, Bool.false_eq_true, ite_false, List.append_nil]; rw [List.getLast?_map]
      have ihs := ih (by omega) hsdivlt; rw [lastNonZeroVal_def] at ihs
      cases hgl : (setBitPosDesc k (s / 2)).getLast? with
      | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
      | some v =>
        rw [hgl] at ihs; simp only [Option.getD_some] at ihs
        rw [bitTrailingZeros_eq_succ_div_two (by omega) heven]
        simp only [Option.map_some, Option.getD_some]; omega

/-- For `1 ≤ s ≤ stepCount k`, `lastNonZeroVal k s = 1` iff `s` is odd. -/
theorem lastNonZeroVal_eq_one_iff {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k) :
    lastNonZeroVal k s = 1 ↔ s % 2 = 1 := by
  rw [lastNonZeroVal_eq hs0 hs]; constructor
  · intro h; by_contra hne; rw [bitTrailingZeros_eq_succ_div_two (by omega) (by omega)] at h; omega
  · intro hodd; rw [bitTrailingZeros_eq_zero_of_odd hodd]

/-- Extracts consecutive `↑↓` buffer indices `T_1, T_2, ...` from a reversed `loopId` list. -/
def trailingIncChain (expected : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: xs => if x = expected then (expected - 1) :: trailingIncChain (expected + 1) xs else []

@[simp, grind =] theorem trailingIncChain_nil (expected : ℕ) :
    trailingIncChain expected [] = [] := rfl
@[simp, grind =] theorem trailingIncChain_cons (expected x : ℕ) (xs : List ℕ) :
    trailingIncChain expected (x :: xs) =
      if x = expected then (expected - 1) :: trailingIncChain (expected + 1) xs else [] := rfl

private theorem trailingIncChain_map_succ {e : ℕ} (he : 1 ≤ e) (xs : List ℕ) :
    trailingIncChain (e + 1) (xs.map (· + 1)) = (trailingIncChain e xs).map (· + 1) := by
  induction xs generalizing e with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, trailingIncChain_cons]; split_ifs with h1 h2
    · rw [Nat.add_sub_cancel, show e = (e - 1) + 1 by omega, ih (by omega)]; rfl
    · omega
    · omega
    · simp

/-- `arrowLevelsFromList l` gives `[1, 2, ..., r - 1]` used for `↑` and `↓` after `◇`. -/
def arrowLevelsFromList (l : List ℕ) : List ℕ :=
  match l.reverse with | 1 :: rest => trailingIncChain 2 rest | _ => []

/-- Definitional formula for `arrowLevelsFromList`. -/
theorem arrowLevelsFromList_def (l : List ℕ) :
    arrowLevelsFromList l =
      match l.reverse with | 1 :: rest => trailingIncChain 2 rest | _ => [] := rfl

private theorem arrowLevelsFromList_of_reverse {l rest : List ℕ} (h : l.reverse = 1 :: rest) :
    arrowLevelsFromList l = trailingIncChain 2 rest := by
  rw [arrowLevelsFromList_def, h]; rfl

private theorem reverse_setBitPosDesc_head_odd {k s : ℕ} (hodd : s % 2 = 1) :
    ∃ rest, (setBitPosDesc (k + 1) s).reverse = 1 :: rest ∧
      rest = (setBitPosDesc k (s / 2)).reverse.map (· + 1) := by
  have h0 : s.testBit 0 = true := by rw [testBit_zero_eq_decide]; simp [hodd]
  rw [setBitPosDesc_step_div_two]
  simp only [h0, ite_true, List.reverse_append, List.reverse_singleton, List.singleton_append,
    ← List.map_reverse]
  exact ⟨(setBitPosDesc k (s / 2)).reverse.map (· + 1), rfl, rfl⟩

/-- Exact binary characterization of the `↑↓` chain length for odd `stepid`. -/
theorem arrowLevelsFromList_eq_range' {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k)
    (hodd : s % 2 = 1) :
    arrowLevelsFromList (setBitPosDesc k s) = List.range' 1 (bitTrailingZeros (s + 1) - 1) := by
  have hlt : s < 2 ^ (k + 1) := by
    rw [stepCount_eq_two_pow_sub_one] at hs; have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _; omega
  clear hs
  induction k generalizing s with
  | zero =>
    have hs1 : s = 1 := by omega
    subst hs1
    have h2 : bitTrailingZeros (1 + 1) = 1 := by
      rw [bitTrailingZeros_eq_succ_div_two (by decide) (by decide),
        bitTrailingZeros_eq_zero_of_odd (by decide)]
    rw [h2]; decide
  | succ k ih =>
    obtain ⟨rest, hrev, rfl⟩ := reverse_setBitPosDesc_head_odd hodd
    rw [bitTrailingZeros_eq_succ_div_two (by omega) (by omega),
      show (s + 1) / 2 = s / 2 + 1 by omega, Nat.add_sub_cancel]
    by_cases hqodd : (s / 2) % 2 = 1
    · have hq0 : 1 ≤ s / 2 := by omega
      have hqlt : s / 2 < 2 ^ (k + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm] at hlt; exact Nat.div_lt_of_lt_mul hlt
      have ihq := ih hq0 hqodd hqlt
      have hsub_rev : ∃ rest', (setBitPosDesc k (s / 2)).reverse = 1 :: rest' := by
        cases k with
        | zero =>
          have hq1 : s / 2 = 1 := by omega
          rw [hq1]; exact ⟨[], rfl⟩
        | succ k' => obtain ⟨r', hr', _⟩ := reverse_setBitPosDesc_head_odd hqodd; exact ⟨r', hr'⟩
      rcases hsub_rev with ⟨rest', hr'⟩
      rw [arrowLevelsFromList_of_reverse hr'] at ihq
      have hrev' : (setBitPosDesc (k + 1) s).reverse = 1 :: (2 :: rest'.map (· + 1)) := by
        rw [hrev, hr', List.map_cons]
      rw [arrowLevelsFromList_of_reverse hrev', trailingIncChain_cons]
      simp only [ite_true, trailingIncChain_map_succ (by decide : 1 ≤ 2), ihq]
      have htz_pos : 1 ≤ bitTrailingZeros (s / 2 + 1) := by
        rw [bitTrailingZeros_eq_succ_div_two (by omega) (by omega)]; omega
      have hmap : ∀ n s0, (List.range' s0 n).map (· + 1) = List.range' (s0 + 1) n := by
        intro n; induction n with
        | zero => intro s0; rfl
        | succ n ihn => intro s0; exact congrArg ((s0 + 1) :: ·) (ihn (s0 + 1))
      rw [hmap]
      exact (show 1 :: List.range' 2 _ = List.range' 1 (_ + 1) from rfl).trans
        (congrArg (List.range' 1) (by omega))
    · have hqeven : (s / 2) % 2 = 0 := by omega
      rw [arrowLevelsFromList_of_reverse hrev,
        bitTrailingZeros_eq_zero_of_odd (by omega : (s / 2 + 1) % 2 = 1), List.range'_zero]
      have hno1 : 1 ∉ setBitPosDesc k (s / 2) := by
        rw [mem_setBitPosDesc_iff]; rintro ⟨_, _, hbit⟩
        rw [testBit_zero_eq_decide] at hbit; simp [hqeven] at hbit
      cases hrevq : (setBitPosDesc k (s / 2)).reverse with
      | nil => simp
      | cons head tail =>
        have hhead_ne1 : head ≠ 1 :=
          fun h => hno1 (h ▸ List.mem_reverse.mp (hrevq ▸ List.mem_cons_self))
        simp only [List.map_cons, trailingIncChain_cons]; split_ifs with h <;> [omega; rfl]

/-- Input source matrix for a step: input `M` or provisional buffer `T_cid`. -/
inductive MatrixSource : Type | inputMatrix | provisional (cid : ℕ) deriving DecidableEq, Repr

/-- Output target matrix for a step: `M_inv` or provisional buffer `T_sid`. -/
inductive MatrixTarget : Type | invMatrix | provisional (sid : ℕ) deriving DecidableEq, Repr

/-- Decoded operation executed at a given `stepid`. -/
inductive StepOp : Type
  | diagAndUpDown (src : MatrixSource) (arrowLevels : List ℕ)
  | computeLRS (src : MatrixSource) (sid : ℕ)
  deriving DecidableEq, Repr

/-- Output target determined by a decoded `StepOp`. -/
def stepTarget : StepOp → MatrixTarget
  | .diagAndUpDown _ _ => .invMatrix
  | .computeLRS _ sid => .provisional sid

/-- Decodes `setBitPosDesc k s` into operation, source, and destination. -/
def decodeStepOp (k s : ℕ) : StepOp :=
  let l := setBitPosDesc k s
  let src : MatrixSource :=
    if h : l.length ≤ 1 then .inputMatrix else .provisional (l[l.length - 2]'(by omega) - 1)
  let lastVal := l.getLast?.getD 0
  if lastVal ≤ 1 then .diagAndUpDown src (arrowLevelsFromList l)
  else .computeLRS src (lastVal - 1)

/-- Definitional formula for `decodeStepOp`. -/
theorem decodeStepOp_def (k s : ℕ) :
    decodeStepOp k s =
      let l := setBitPosDesc k s
      let src : MatrixSource :=
        if h : l.length ≤ 1 then .inputMatrix else .provisional (l[l.length - 2]'(by omega) - 1)
      let lastVal := l.getLast?.getD 0
      if lastVal ≤ 1 then .diagAndUpDown src (arrowLevelsFromList l)
      else .computeLRS src (lastVal - 1) := rfl

private theorem setBitPosDesc_clear_last {k s : ℕ} (hs0 : 1 ≤ s) (hs : s < 2 ^ (k + 1)) :
    setBitPosDesc k (s - 2 ^ bitTrailingZeros s) = (setBitPosDesc k s).dropLast := by
  let t := bitTrailingZeros s
  have hpow_le : 2 ^ t ≤ s := Nat.ge_two_pow_of_testBit (testBit_bitTrailingZeros (by omega))
  have hsplit : s = (s - 2 ^ t) + 2 ^ t := (Nat.sub_add_cancel hpow_le).symm
  have hdvd : 2 ^ (t + 1) ∣ s - 2 ^ t := dvd_sub_pow_bitTrailingZeros hs0
  have hbit_eq : ∀ b, b ≤ k → (s - 2 ^ t).testBit b = (s.testBit b && decide (b ≠ t)) := by
    intro b _; have hprop := testBit_eq_of_dvd_two_pow (u := s - 2 ^ t) (t := t) (b := b) hdvd
    rcases lt_trichotomy b t with hbt | rfl | htb
    · simp [hprop.1 hbt.le, testBit_lt_bitTrailingZeros hbt]
    · simp [hprop.1 le_rfl]
    · have hsame : s.testBit b = (s - 2 ^ t).testBit b := by
        conv_lhs => rw [hsplit]
        exact hprop.2 htb
      rw [hsame]; cases (s - 2 ^ t).testBit b <;> simp [htb.ne']
  have hfilter : setBitPosDesc k (s - 2 ^ t) = (setBitPosDesc k s).filter (· ≠ t + 1) := by
    unfold setBitPosDesc; rw [List.filter_map]; congr 1; rw [List.filter_filter]
    refine List.filter_congr fun b hb => ?_
    simp only [List.mem_reverse, List.mem_range] at hb
    rw [hbit_eq b (by omega)]; simp [Bool.and_comm]
  rw [hfilter]
  have hne : setBitPosDesc k s ≠ [] :=
    setBitPosDesc_ne_nil hs0 (by rw [stepCount_eq_two_pow_sub_one]; omega)
  have hlast_eq : (setBitPosDesc k s).getLast hne = t + 1 := by
    have hlv :=
      lastNonZeroVal_eq hs0 (by rw [stepCount_eq_two_pow_sub_one]; omega : s ≤ stepCount k)
    rw [lastNonZeroVal_def, List.getLast?_eq_some_getLast hne, Option.getD_some] at hlv
    rw [hlv, Nat.add_comm]
  have hdrop : setBitPosDesc k s = (setBitPosDesc k s).dropLast ++ [t + 1] := by
    rw [← hlast_eq]; exact (List.dropLast_concat_getLast hne).symm
  nth_rw 1 [hdrop]; rw [List.filter_append]
  have hpre : ((setBitPosDesc k s).dropLast).filter (· ≠ t + 1) = (setBitPosDesc k s).dropLast := by
    rw [List.filter_eq_self]; intro x hx
    have hpw := setBitPosDesc_pairwise_gt k s; rw [hdrop, List.pairwise_append] at hpw
    have hxgt := hpw.2.2 x hx (t + 1) (List.mem_singleton_self _)
    simp only [ne_eq, decide_not, Bool.not_eq_true', decide_eq_false_iff_not]; omega
  rw [hpre, show ([t + 1] : List ℕ).filter (· ≠ t + 1) = [] by simp, List.append_nil,
    hdrop, List.dropLast_concat]

private theorem second_from_last_eq {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k)
    (hlen : 1 < (setBitPosDesc k s).length) :
    (setBitPosDesc k s)[(setBitPosDesc k s).length - 2]'(by omega) - 1 =
      bitTrailingZeros (s - 2 ^ bitTrailingZeros s) := by
  have hlt : s < 2 ^ (k + 1) := by
    rw [stepCount_eq_two_pow_sub_one] at hs; have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _; omega
  let s' := s - 2 ^ bitTrailingZeros s
  have hdrop : setBitPosDesc k s' = (setBitPosDesc k s).dropLast :=
    setBitPosDesc_clear_last hs0 hlt
  have hpow_le : 2 ^ bitTrailingZeros s ≤ s :=
    Nat.ge_two_pow_of_testBit (testBit_bitTrailingZeros (by omega))
  have hs'_pos : 1 ≤ s' := by
    by_contra h0
    have hnil : setBitPosDesc k s' = [] := by unfold setBitPosDesc; simp [show s' = 0 by omega]
    rw [hdrop] at hnil
    have hlen_drop : (setBitPosDesc k s).dropLast.length = (setBitPosDesc k s).length - 1 :=
      List.length_dropLast
    rw [hnil, List.length_nil] at hlen_drop; omega
  have hgl := lastNonZeroVal_eq hs'_pos (Nat.le_trans (Nat.sub_le _ _) hs)
  rw [lastNonZeroVal_def, hdrop] at hgl
  have hdl_ne : (setBitPosDesc k s).dropLast ≠ [] := by
    intro hnil
    have hlen_drop : (setBitPosDesc k s).dropLast.length = (setBitPosDesc k s).length - 1 :=
      List.length_dropLast
    rw [hnil, List.length_nil] at hlen_drop; omega
  have hgetlast : (setBitPosDesc k s).dropLast.getLast hdl_ne =
      (setBitPosDesc k s)[(setBitPosDesc k s).length - 2]'(by omega) := by
    rw [List.getLast_eq_getElem]
    have hlen_dl : (setBitPosDesc k s).dropLast.length = (setBitPosDesc k s).length - 1 :=
      List.length_dropLast
    have hlt_dl : (setBitPosDesc k s).length - 2 < (setBitPosDesc k s).dropLast.length := by omega
    simp_rw [show (setBitPosDesc k s).dropLast.length - 1 = (setBitPosDesc k s).length - 2 by omega]
    exact List.getElem_dropLast hlt_dl
  rw [List.getLast?_eq_some_getLast hdl_ne, Option.getD_some, hgetlast] at hgl
  dsimp [s'] at hgl; omega

/-- Closed-form decoding for odd `stepid` (`lastNonZeroVal = 1`). -/
theorem decodeStepOp_odd {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k) (hodd : s % 2 = 1) :
    decodeStepOp k s =
      .diagAndUpDown
        (if s = 1 then .inputMatrix else .provisional (bitTrailingZeros (s - 1)))
        (List.range' 1 (bitTrailingZeros (s + 1) - 1)) := by
  have hlt : s < 2 ^ (k + 1) := by
    rw [stepCount_eq_two_pow_sub_one] at hs; have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _; omega
  have hlast : lastNonZeroVal k s = 1 := (lastNonZeroVal_eq_one_iff hs0 hs).2 hodd
  rw [decodeStepOp_def]; dsimp only
  have hlast' : (setBitPosDesc k s).getLast?.getD 0 = 1 := hlast
  rw [hlast']; simp only [le_refl, ite_true, arrowLevelsFromList_eq_range' hs0 hs hodd]
  have hl_len : (setBitPosDesc k s).length = bitWeight s := setBitPosDesc_length_eq_bitWeight hlt
  congr 1
  by_cases hs1 : s = 1
  · subst hs1; have h1 : (setBitPosDesc k 1).length ≤ 1 := by rw [hl_len, bitWeight_one]
    simp [h1]
  · have hbw_gt1 : 1 < bitWeight s := by
      have hbit0 : s.testBit 0 = true := by rw [testBit_zero_eq_decide]; simp [hodd]
      have hdec := bitWeight_xor_two_pow_of_testBit hbit0
      rw [Nat.pow_zero, Nat.xor_one_of_odd (Nat.odd_iff.mpr hodd)] at hdec
      have hpos : 0 < bitWeight (s - 1) := bitWeight_pos_iff.mpr (by omega)
      omega
    have hgt1 : ¬ (setBitPosDesc k s).length ≤ 1 := by omega
    split_ifs; congr 1
    have htz0 : bitTrailingZeros s = 0 := bitTrailingZeros_eq_zero_of_odd hodd
    have hsec := second_from_last_eq hs0 hs (by omega)
    simpa [htz0] using hsec

/-- Closed-form decoding for even `stepid` (`lastNonZeroVal = 1 + bitTrailingZeros s > 1`). -/
theorem decodeStepOp_even {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k) (heven : s % 2 = 0) :
    let sid := bitTrailingZeros s
    decodeStepOp k s =
      .computeLRS
        (if s = 2 ^ sid then .inputMatrix else .provisional (bitTrailingZeros (s - 2 ^ sid)))
        sid := by
  intro sid
  have hlt : s < 2 ^ (k + 1) := by
    rw [stepCount_eq_two_pow_sub_one] at hs; have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _; omega
  have htz_pos : 1 ≤ sid := by
    dsimp [sid]; rw [bitTrailingZeros_eq_succ_div_two (by omega) heven]; omega
  have hlast : lastNonZeroVal k s = 1 + sid := lastNonZeroVal_eq hs0 hs
  rw [decodeStepOp_def]; dsimp only
  have hlast' : (setBitPosDesc k s).getLast?.getD 0 = 1 + sid := hlast
  rw [hlast']
  simp only [show ¬ 1 + sid ≤ 1 by omega, ↓reduceIte, Nat.add_sub_cancel_left]
  congr 1
  have hl_len : (setBitPosDesc k s).length = bitWeight s := setBitPosDesc_length_eq_bitWeight hlt
  have htest_sid : s.testBit sid = true := testBit_bitTrailingZeros (by omega)
  have hpow_le : 2 ^ sid ≤ s := Nat.ge_two_pow_of_testBit htest_sid
  have hdec := bitWeight_xor_two_pow_of_testBit htest_sid
  have hdvd : 2 ^ (sid + 1) ∣ s - 2 ^ sid := dvd_sub_pow_bitTrailingZeros hs0
  have hxor_eq : s ^^^ 2 ^ sid = s - 2 ^ sid := by
    apply Nat.eq_of_testBit_eq; intro b
    have hprop := testBit_eq_of_dvd_two_pow (u := s - 2 ^ sid) (t := sid) (b := b) hdvd
    have hs_eq : s = (s - 2 ^ sid) + 2 ^ sid := (Nat.sub_add_cancel hpow_le).symm
    rcases lt_trichotomy b sid with hbs | rfl | hsb
    · rw [Nat.testBit_xor, testBit_lt_bitTrailingZeros hbs, hprop.1 hbs.le, Nat.testBit_two_pow]
      simp [show sid ≠ b by omega]
    · rw [Nat.testBit_xor, htest_sid, Nat.testBit_two_pow, hprop.1 le_rfl]; simp
    · have hsame : s.testBit b = (s - 2 ^ sid).testBit b := by
        conv_lhs => rw [hs_eq]
        exact hprop.2 hsb
      rw [Nat.testBit_xor, hsame, Nat.testBit_two_pow]; simp [show sid ≠ b by omega]
  rw [hxor_eq] at hdec
  by_cases hpow : s = 2 ^ sid
  · have hbw1 : bitWeight s = 1 := by rw [← hdec, show s - 2 ^ sid = 0 by omega]; simp
    have hle1 : (setBitPosDesc k s).length ≤ 1 := by omega
    rw [hpow] at hle1; simp only [hpow, hle1, ↓reduceDIte, ↓reduceIte]
  · have hbw_pos : 0 < bitWeight (s - 2 ^ sid) := bitWeight_pos_iff.mpr (by omega)
    have hgt1 : ¬ (setBitPosDesc k s).length ≤ 1 := by omega
    simp only [hpow, hgt1, ↓reduceDIte, ↓reduceIte]
    congr 1; exact second_from_last_eq hs0 hs (by omega)

/-- Every provisional buffer index decoded for `1 ≤ s ≤ stepCount k` lies in `{1, ..., k}`. -/
theorem decodeStepOp_provisional_bounds {k s : ℕ} (hs0 : 1 ≤ s) (hs : s ≤ stepCount k) :
    (match decodeStepOp k s with
      | .diagAndUpDown src arrows =>
        (∀ cid, src = .provisional cid → 1 ≤ cid ∧ cid ≤ k) ∧ (∀ m ∈ arrows, 1 ≤ m ∧ m ≤ k)
      | .computeLRS src sid =>
        (∀ cid, src = .provisional cid → 1 ≤ cid ∧ cid ≤ k) ∧ (1 ≤ sid ∧ sid ≤ k)) := by
  have hlt : s < 2 ^ (k + 1) := by
    rw [stepCount_eq_two_pow_sub_one] at hs; have : 0 < 2 ^ (k + 1) := Nat.two_pow_pos _; omega
  rcases Nat.mod_two_eq_zero_or_one s with he | ho
  · rw [decodeStepOp_even hs0 hs he]; dsimp only; set sid := bitTrailingZeros s
    have htz_pos : 1 ≤ sid := by
      dsimp [sid]; rw [bitTrailingZeros_eq_succ_div_two (by omega) he]; omega
    have htz_lt : sid < k + 1 := bitTrailingZeros_lt_of_lt_two_pow (by omega) hlt
    refine ⟨?_, ⟨htz_pos, by omega⟩⟩
    intro cid hcid; split_ifs at hcid with hpow; cases hcid
    have hle : 2 ^ sid ≤ s := Nat.ge_two_pow_of_testBit (testBit_bitTrailingZeros (by omega))
    have hsub_ne : s - 2 ^ sid ≠ 0 := by omega
    have htz_sub : bitTrailingZeros (s - 2 ^ sid) < k + 1 :=
      bitTrailingZeros_lt_of_lt_two_pow hsub_ne (lt_of_le_of_lt (Nat.sub_le _ _) hlt)
    have hdvd : 2 ^ (sid + 1) ∣ s - 2 ^ sid := dvd_sub_pow_bitTrailingZeros hs0
    have htz_gt : sid < bitTrailingZeros (s - 2 ^ sid) := by
      by_contra hle_sub
      have hbit := (testBit_eq_of_dvd_two_pow (u := s - 2 ^ sid) (t := sid)
        (b := bitTrailingZeros (s - 2 ^ sid)) hdvd).1 (Nat.le_of_not_lt hle_sub)
      rw [testBit_bitTrailingZeros hsub_ne] at hbit; cases hbit
    omega
  · rw [decodeStepOp_odd hs0 hs ho]; refine ⟨?_, ?_⟩
    · intro cid hcid; split_ifs at hcid with hs1; cases hcid
      have hsub_ne : s - 1 ≠ 0 := by omega
      have htz_pos : 1 ≤ bitTrailingZeros (s - 1) := by
        rw [bitTrailingZeros_eq_succ_div_two hsub_ne (by omega)]; omega
      have htz_lt : bitTrailingZeros (s - 1) < k + 1 :=
        bitTrailingZeros_lt_of_lt_two_pow hsub_ne (by omega)
      omega
    · intro m hm; rw [List.mem_range'] at hm
      have htz_s1 : bitTrailingZeros (s + 1) ≤ k + 1 := by
        by_cases heq : s + 1 = 2 ^ (k + 1)
        · rw [heq, bitTrailingZeros_two_pow]
        · exact (bitTrailingZeros_lt_of_lt_two_pow (by omega) (by omega)).le
      omega

/-- Exact check of `loopId` for `k = 3` (`blocksize = 8`, `n = 4`, `N_s = 15`). -/
theorem loopId_table_k3 :
    stepCount 3 = 15 ∧
    List.ofFn (loopId 3 1) = [1, 0, 0, 0] ∧ List.ofFn (loopId 3 2) = [2, 0, 0, 0] ∧
    List.ofFn (loopId 3 3) = [2, 1, 0, 0] ∧ List.ofFn (loopId 3 4) = [3, 0, 0, 0] ∧
    List.ofFn (loopId 3 5) = [3, 1, 0, 0] ∧ List.ofFn (loopId 3 6) = [3, 2, 0, 0] ∧
    List.ofFn (loopId 3 7) = [3, 2, 1, 0] ∧ List.ofFn (loopId 3 8) = [4, 0, 0, 0] ∧
    List.ofFn (loopId 3 9) = [4, 1, 0, 0] ∧ List.ofFn (loopId 3 10) = [4, 2, 0, 0] ∧
    List.ofFn (loopId 3 11) = [4, 2, 1, 0] ∧ List.ofFn (loopId 3 12) = [4, 3, 0, 0] ∧
    List.ofFn (loopId 3 13) = [4, 3, 1, 0] ∧ List.ofFn (loopId 3 14) = [4, 3, 2, 0] ∧
    List.ofFn (loopId 3 15) = [4, 3, 2, 1] := by decide

/-- Exact verification of decoded schedule entries for `k = 3`, exposing all source-table
discrepancies at steps `5, 6, 7, 9, 10, 13, 14`. -/
theorem tabComplete_discrepancies_k3 :
    (decodeStepOp 3 1 = .diagAndUpDown .inputMatrix []) ∧
    (decodeStepOp 3 2 = .computeLRS .inputMatrix 1) ∧
    (decodeStepOp 3 3 = .diagAndUpDown (.provisional 1) [1]) ∧
    (decodeStepOp 3 4 = .computeLRS .inputMatrix 2) ∧
    (lastNonZeroLoc 3 5 = 2 ∧ decodeStepOp 3 5 = .diagAndUpDown (.provisional 2) []) ∧
    (lastNonZeroLoc 3 6 = 2 ∧ decodeStepOp 3 6 = .computeLRS (.provisional 2) 1) ∧
    (lastNonZeroLoc 3 7 = 3 ∧ decodeStepOp 3 7 = .diagAndUpDown (.provisional 1) [1, 2]) ∧
    (decodeStepOp 3 8 = .computeLRS .inputMatrix 3) ∧
    (lastNonZeroLoc 3 9 = 2 ∧ decodeStepOp 3 9 = .diagAndUpDown (.provisional 3) []) ∧
    (lastNonZeroLoc 3 10 = 2 ∧ decodeStepOp 3 10 = .computeLRS (.provisional 3) 1) ∧
    (decodeStepOp 3 11 = .diagAndUpDown (.provisional 1) [1]) ∧
    (decodeStepOp 3 12 = .computeLRS (.provisional 3) 2) ∧
    (decodeStepOp 3 13 = .diagAndUpDown (.provisional 2) []) ∧
    (decodeStepOp 3 14 = .computeLRS (.provisional 2) 1) ∧
    (decodeStepOp 3 15 = .diagAndUpDown (.provisional 1) [1, 2, 3]) := by decide

end LoopIdSchedule

/-! ### 2. Section 5.6: `fig:updownmap` Iterative Accumulation Map -/

section UpDownMap

/-- Entry `(i, j)` of the iterative accumulation table: `1 + popcount(i ^^^ j)`. -/
def upDownIterCount (i j : ℕ) : ℕ := 1 + bitWeight (i ^^^ j)

/-- Definitional formula for `upDownIterCount`. -/
theorem upDownIterCount_def (i j : ℕ) : upDownIterCount i j = 1 + bitWeight (i ^^^ j) := rfl

/-- Every entry of the accumulation table is at least `1`. -/
theorem one_le_upDownIterCount (i j : ℕ) : 1 ≤ upDownIterCount i j := by
  rw [upDownIterCount_def]; omega

@[simp, grind =] theorem upDownIterCount_self (i : ℕ) : upDownIterCount i i = 1 := by
  simp [upDownIterCount_def]

@[simp, grind =] theorem upDownIterCount_eq_one_iff {i j : ℕ} :
    upDownIterCount i j = 1 ↔ i = j := by
  rw [upDownIterCount_def]; constructor <;> intro h
  · have hbw : bitWeight (i ^^^ j) = 0 := by omega
    rwa [bitWeight_eq_zero_iff, xor_eq_zero_iff] at hbw
  · subst h; simp

/-- Symmetry of the iterative accumulation table. -/
theorem upDownIterCount_symm (i j : ℕ) : upDownIterCount i j = upDownIterCount j i := by
  rw [upDownIterCount_def, upDownIterCount_def, Nat.xor_comm]

/-- Triangle inequality for the iterative accumulation count. -/
theorem upDownIterCount_triangle (i j k : ℕ) :
    upDownIterCount i k ≤ upDownIterCount i j + upDownIterCount j k - 1 := by
  rw [upDownIterCount_def, upDownIterCount_def, upDownIterCount_def]
  have hxor : i ^^^ k = (i ^^^ j) ^^^ (j ^^^ k) := by
    rw [Nat.xor_assoc, ← Nat.xor_assoc j, Nat.xor_self, Nat.zero_xor]
  have htri := bitWeight_xor_le (i ^^^ j) (j ^^^ k); rw [← hxor] at htri; omega

/-- Uniform upper bound `k + 1` on `2^k × 2^k` block indices. -/
theorem upDownIterCount_le_add_one {k i j : ℕ} (hi : i < 2 ^ k) (hj : j < 2 ^ k) :
    upDownIterCount i j ≤ k + 1 := by
  rw [upDownIterCount_def]
  have hle := bitWeight_le_of_lt_two_pow (xor_lt_two_pow hi hj); omega

private theorem testBit_mod_two_pow_of_lt {i r b : ℕ} (hbr : b < r) :
    (i % 2 ^ r).testBit b = i.testBit b := by
  have hsplit : 2 ^ r = 2 ^ b * 2 ^ (r - b) := by
    rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
  have h2 : 2 ∣ 2 ^ (r - b) := by
    rw [show r - b = (r - b - 1) + 1 by omega, Nat.pow_succ]; exact ⟨2 ^ (r - b - 1), by ring⟩
  have hmod_i : i = 2 ^ r * (i / 2 ^ r) + i % 2 ^ r := (Nat.div_add_mod i (2 ^ r)).symm
  have hdiv : i / 2 ^ b = 2 ^ (r - b) * (i / 2 ^ r) + (i % 2 ^ r) / 2 ^ b := by
    conv_lhs => rw [hmod_i]
    nth_rw 1 [hsplit]; rw [mul_assoc, Nat.mul_add_div (Nat.two_pow_pos b)]
  rcases h2 with ⟨t, ht⟩
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.one_and_eq_mod_two]
  rw [hdiv, ht, mul_assoc, Nat.mul_add_mod]

/-- Every block `(i, j)` inside a `[2^r × 2^r]` diagonal superblock finishes by `r + 1`. -/
theorem upDownIterCount_le_subblock_order {r i j : ℕ} (hsame : i / 2 ^ r = j / 2 ^ r) :
    upDownIterCount i j ≤ r + 1 := by
  rw [upDownIterCount_def]
  have hmod : i ^^^ j = (i % 2 ^ r) ^^^ (j % 2 ^ r) := by
    apply Nat.eq_of_testBit_eq; intro b
    by_cases hbr : b < r
    · rw [Nat.testBit_xor, Nat.testBit_xor, testBit_mod_two_pow_of_lt hbr,
        testBit_mod_two_pow_of_lt hbr]
    · have hrb : r ≤ b := by omega
      have hdiv : i / 2 ^ b = j / 2 ^ b := by
        have hsplit : 2 ^ b = 2 ^ r * 2 ^ (b - r) := by
          rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
        rw [hsplit, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hsame]
      have hl : i.testBit b = j.testBit b := by simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
      have hr1 : (i % 2 ^ r).testBit b = false := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos r)) (Nat.pow_le_pow_right (by decide) hrb))
      have hr2 : (j % 2 ^ r).testBit b = false := Nat.testBit_eq_false_of_lt
        (lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos r)) (Nat.pow_le_pow_right (by decide) hrb))
      simp [Nat.testBit_xor, hl, hr1, hr2]
  have hlt : i ^^^ j < 2 ^ r := by
    rw [hmod]
    exact xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos r)) (Nat.mod_lt _ (Nat.two_pow_pos r))
  have hle := bitWeight_le_of_lt_two_pow hlt; omega

/-- Clearing a differing bit `b` between `i` and `j` decrements `upDownIterCount` by `1`. -/
theorem upDownIterCount_step_pred {i j b : ℕ} (hb : (i ^^^ j).testBit b = true) :
    upDownIterCount (i ^^^ 2 ^ b) j + 1 = upDownIterCount i j := by
  rw [upDownIterCount_def, upDownIterCount_def]
  have hassoc : (i ^^^ 2 ^ b) ^^^ j = (i ^^^ j) ^^^ 2 ^ b := by
    rw [Nat.xor_assoc, Nat.xor_comm (2 ^ b) j, ← Nat.xor_assoc]
  rw [hassoc]; have hstep := bitWeight_xor_two_pow_of_testBit hb; omega

/-- Exact verification of the `8 × 8` `upDownIterCount` table. -/
theorem upDownIterCount_fig_eight :
    List.ofFn (fun i : Fin 8 => List.ofFn (fun j : Fin 8 => upDownIterCount i.val j.val)) =
      [ [1, 2, 2, 3, 2, 3, 3, 4], [2, 1, 3, 2, 3, 2, 4, 3],
        [2, 3, 1, 2, 3, 4, 2, 3], [3, 2, 2, 1, 4, 3, 3, 2],
        [2, 3, 3, 4, 1, 2, 2, 3], [3, 2, 4, 3, 2, 1, 3, 2],
        [3, 4, 2, 3, 2, 3, 1, 2], [4, 3, 3, 2, 3, 2, 2, 1] ] := by decide

end UpDownMap

end Papers.arxiv_2305_11103
