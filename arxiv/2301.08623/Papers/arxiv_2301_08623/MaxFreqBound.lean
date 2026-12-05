module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karma Dajani, Slade Sanderson, "Ergodic
   properties of a parameterised family of symmetric golden maps: the matching phenomenon
   revisited", arXiv:2301.08623, https://arxiv.org/abs/2301.08623. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_08623.Cascades

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximal Frequency Word Bound and Threshold Witness Family

This module formalizes the combinatorial and algebraic core of Lemma 3.4 (`freq_func_bdd_lem`)
and the threshold witness family `d^n = 1 (w_2 w_0)^n 001` of Subsection 3.3 of Dajani and
Sanderson (arXiv:2301.08623):
- the threshold infinite sequences `altW2W0Seq` (`1 (w_2 w_0)^∞`), `altW0W2Seq` (`(w_0 w_2)^∞`),
  and `altW2W0TailSeq` (`(w_2 w_0)^∞`) with their exact valuations;
- strict monotonicity of `seqVal` with respect to `seqLt` on `{0, 1}` sequences avoiding `11`
  with infinitely many `00` occurrences;
- the word inequality `β * wordVal (XiWord d) + 5 * KConst d ≤ 0` and frequency bound
  `1 + KConst d / (β * wordVal (XiWord d)) ≤ 4 / 5` for every `d ∈ ℳ` with `nCount d = 1`,
  with equality if and only if `padZero d ≺ altW2W0Seq`;
- the witness family `witnessWord n = 1 (w_2 w_0)^n 001`, its Property `M` membership, exact
  valuation convergence to `2 * β / (β + 2)` (reciprocal limit `1 / 2 + 1 / β`), and threshold
  separation around `1 / 2 + 1 / β`.
-/

@[expose] public section

namespace Papers.arxiv_2301_08623

open Filter Topology

private lemma padZero_apply (w : List ℤ) (k : ℕ) : padZero w k = w.getD k 0 := rfl
private lemma shift_apply (k : ℕ) (s : ℕ → ℤ) (n : ℕ) : shift k s n = s (n + k) := rfl
private lemma repeatWord_zero (u : List ℤ) : repeatWord u 0 = [] := rfl
private lemma repeatWord_succ (u : List ℤ) (n : ℕ) :
    repeatWord u (n + 1) = u ++ repeatWord u n := rfl

/-! ### Threshold infinite sequences and valuations -/

/-- The threshold infinite sequence `1 (w_2 w_0)^∞ = 1 0100 0100 ⋯` (Lemma 3.4). -/
def altW2W0Seq : ℕ → ℤ
  | 0 => 1
  | k + 1 => match k % 4 with
    | 0 => 0
    | 1 => 1
    | 2 => 0
    | _ => 0

/-- The periodic sequence `(w_0 w_2)^∞ = 0001 0001 ⋯`. -/
def altW0W2Seq (k : ℕ) : ℤ := if k % 4 = 3 then 1 else 0

/-- The periodic sequence `(w_2 w_0)^∞ = 0100 0100 ⋯`. -/
def altW2W0TailSeq (k : ℕ) : ℤ := if k % 4 = 1 then 1 else 0

private lemma altW2W0Seq_succ (k : ℕ) : altW2W0Seq (k + 1) = altW2W0TailSeq k := by
  have hk : k % 4 < 4 := Nat.mod_lt _ (by omega)
  interval_cases h : k % 4 <;> simp [altW2W0Seq, altW2W0TailSeq, h]

private lemma shift_one_altW2W0Seq : shift 1 altW2W0Seq = altW2W0TailSeq := by
  ext k; simp [shift_apply, altW2W0Seq_succ]
private lemma shift_four_altW0W2Seq : shift 4 altW0W2Seq = altW0W2Seq := by
  ext k; simp [shift_apply, altW0W2Seq]
private lemma shift_four_altW2W0TailSeq : shift 4 altW2W0TailSeq = altW2W0TailSeq := by
  ext k; simp [shift_apply, altW2W0TailSeq]
private lemma shift_two_altW2W0TailSeq : shift 2 altW2W0TailSeq = altW0W2Seq := by
  ext k; simp [shift_apply, altW2W0TailSeq, altW0W2Seq]; omega

private lemma altW0W2Seq_zero_or_one (k : ℕ) : altW0W2Seq k = 0 ∨ altW0W2Seq k = 1 := by
  unfold altW0W2Seq; split_ifs <;> simp
private lemma altW2W0TailSeq_zero_or_one (k : ℕ) :
    altW2W0TailSeq k = 0 ∨ altW2W0TailSeq k = 1 := by
  unfold altW2W0TailSeq; split_ifs <;> simp
private lemma altW2W0Seq_zero_or_one (k : ℕ) : altW2W0Seq k = 0 ∨ altW2W0Seq k = 1 := by
  cases k with
  | zero => exact Or.inr rfl
  | succ k => rw [altW2W0Seq_succ]; exact altW2W0TailSeq_zero_or_one k

private lemma altW0W2Seq_no_one_one (k : ℕ) (hk : altW0W2Seq k = 1) :
    altW0W2Seq (k + 1) = 0 := by
  unfold altW0W2Seq at hk ⊢; split_ifs at hk ⊢ <;> omega
private lemma altW2W0TailSeq_no_one_one (k : ℕ) (hk : altW2W0TailSeq k = 1) :
    altW2W0TailSeq (k + 1) = 0 := by
  unfold altW2W0TailSeq at hk ⊢; split_ifs at hk ⊢ <;> omega
private lemma altW2W0Seq_no_one_one (k : ℕ) (hk : altW2W0Seq k = 1) :
    altW2W0Seq (k + 1) = 0 := by
  cases k with
  | zero => rfl
  | succ k => rw [altW2W0Seq_succ] at hk ⊢; exact altW2W0TailSeq_no_one_one k hk

private lemma altW0W2Seq_inf_zero_zero (N : ℕ) :
    ∃ m ≥ N, altW0W2Seq m = 0 ∧ altW0W2Seq (m + 1) = 0 := by
  refine ⟨4 * N, by omega, ?_, ?_⟩ <;> simp [altW0W2Seq]
private lemma altW2W0Seq_inf_zero_zero (N : ℕ) :
    ∃ m ≥ N, altW2W0Seq m = 0 ∧ altW2W0Seq (m + 1) = 0 := by
  refine ⟨4 * N + 3, by omega, ?_, ?_⟩ <;> rw [altW2W0Seq_succ] <;> simp [altW2W0TailSeq]

private lemma abs_le_one_of_zero_or_one {s : ℕ → ℤ} (hs : ∀ i, s i = 0 ∨ s i = 1) (i : ℕ) :
    |(s i : ℝ)| ≤ 1 := by rcases hs i with h | h <;> simp [h]

private lemma summable_seqVal_term {s : ℕ → ℤ} (hs : ∀ i, |(s i : ℝ)| ≤ 1) :
    Summable (fun i : ℕ => (s i : ℝ) / β ^ (i + 1)) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one inv_β_pos.le inv_β_lt_one).mul_left (1 / β)) fun i => ?_
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos β_pos _)]
  calc |(s i : ℝ)| / β ^ (i + 1)
      ≤ 1 / β ^ (i + 1) := div_le_div_of_nonneg_right (hs i) (pow_nonneg β_pos.le _)
    _ = 1 / β * (1 / β) ^ i := by
      have hβ := β_ne_zero; rw [one_div_pow, pow_succ']; field_simp

private lemma seqVal_split {s : ℕ → ℤ} (hs : ∀ i, |(s i : ℝ)| ≤ 1) (k : ℕ) :
    seqVal s =
      (∑ i ∈ Finset.range k, (s i : ℝ) / β ^ (i + 1)) + (1 / β ^ k) * seqVal (shift k s) := by
  rw [seqVal_def, seqVal_def]
  rw [← (summable_seqVal_term hs).sum_add_tsum_nat_add k, ← tsum_mul_left]
  congr 1; refine tsum_congr fun i => ?_
  have hβ := β_ne_zero; simp only [shift_apply]
  rw [show i + k + 1 = k + (i + 1) by omega, pow_add]; field_simp

/-- Exact valuation `v((w_0 w_2)^∞) = 1 / (β (β^2 + 1))`. -/
theorem seqVal_altW0W2Seq : seqVal altW0W2Seq = 1 / (β * (β ^ 2 + 1)) := by
  have h := seqVal_split (abs_le_one_of_zero_or_one altW0W2Seq_zero_or_one) 4
  rw [shift_four_altW0W2Seq,
    show ∑ i ∈ Finset.range 4, (altW0W2Seq i : ℝ) / β ^ (i + 1) = 1 / β ^ 4 by
      simp [Finset.sum_range_succ, altW0W2Seq]] at h
  have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
  have h4 : β ^ 4 - 1 = β * (β ^ 2 + 1) := by nlinarith [β_sq, β_pow_four]
  field_simp at h ⊢
  have h5 : seqVal altW0W2Seq * (β ^ 4 - 1) = 1 := by linarith
  rw [h4] at h5; linarith

/-- Exact valuation `v((w_2 w_0)^∞) = β / (β^2 + 1)`. -/
theorem seqVal_altW2W0TailSeq : seqVal altW2W0TailSeq = β / (β ^ 2 + 1) := by
  have h := seqVal_split (abs_le_one_of_zero_or_one altW2W0TailSeq_zero_or_one) 2
  rw [shift_two_altW2W0TailSeq, seqVal_altW0W2Seq,
    show ∑ i ∈ Finset.range 2, (altW2W0TailSeq i : ℝ) / β ^ (i + 1) = 1 / β ^ 2 by
      simp [Finset.sum_range_succ, altW2W0TailSeq]] at h
  have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
  rw [h]; field_simp; nlinarith [β_sq, β_cube]

/-- Exact valuation `v(1 (w_2 w_0)^∞) = 2 β / (β + 2)`. -/
theorem seqVal_altW2W0Seq : seqVal altW2W0Seq = 2 * β / (β + 2) := by
  have h := seqVal_split (abs_le_one_of_zero_or_one altW2W0Seq_zero_or_one) 1
  rw [shift_one_altW2W0Seq, seqVal_altW2W0TailSeq] at h
  simp only [Finset.sum_range_one, altW2W0Seq, Int.cast_one, Nat.zero_add, pow_one] at h
  have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
  have hβp : β + 2 ≠ 0 := by linarith [β_pos]
  rw [h]; field_simp; nlinarith [β_sq]

/-- Reciprocal threshold identity `1 / (2 β / (β + 2)) = 1 / 2 + 1 / β`. -/
theorem inv_seqVal_altW2W0Seq : 1 / (2 * β / (β + 2)) = 1 / 2 + 1 / β := by
  have hβ := β_ne_zero; have hβp : β + 2 ≠ 0 := by linarith [β_pos]
  field_simp

/-- Reciprocal threshold valuation `1 / v(1 (w_2 w_0)^∞) = 1 / 2 + 1 / β`. -/
theorem one_div_seqVal_altW2W0Seq : 1 / seqVal altW2W0Seq = 1 / 2 + 1 / β := by
  rw [seqVal_altW2W0Seq, inv_seqVal_altW2W0Seq]

/-! ### Strict monotonicity of `seqVal` on `{0, 1}` sequences avoiding `11` -/

private lemma partialSum_le_of_no_one_one {u : ℕ → ℤ}
    (hu01 : ∀ i, u i = 0 ∨ u i = 1) (hu11 : ∀ i, u i = 1 → u (i + 1) = 0) (n : ℕ) :
    (∑ i ∈ Finset.range n, (u i : ℝ) / β ^ (i + 1)) ≤ 1 - 1 / β ^ (n + 1) ∧
    (n = 0 ∨ u (n - 1) = 0 →
      (∑ i ∈ Finset.range n, (u i : ℝ) / β ^ (i + 1)) ≤ 1 - 1 / β ^ n) := by
  induction n with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Nat.zero_add, pow_one, pow_zero, div_one,
      sub_self, le_refl, implies_true, and_true]
    linarith [inv_β_lt_one]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases hu01 n with h0 | h1
    · rw [h0, Int.cast_zero, zero_div, add_zero]
      have hmono : 1 / β ^ (n + 2) ≤ 1 / β ^ (n + 1) :=
        div_le_div_of_nonneg_left zero_le_one (pow_pos β_pos _)
          (pow_le_pow_right₀ one_lt_β.le (Nat.le_succ _))
      exact ⟨by linarith [ih.1], fun _ => ih.1⟩
    · have hprev : n = 0 ∨ u (n - 1) = 0 := by
        cases n with
        | zero => exact Or.inl rfl
        | succ m =>
          right
          rcases hu01 m with hm | hm
          · exact hm
          · have := hu11 m hm; omega
      have hle := ih.2 hprev; rw [h1, Int.cast_one]
      have hstep := inv_β_pow_add n
      refine ⟨by linarith, fun h => ?_⟩
      rcases h with h0 | h0
      · omega
      · simp only [Nat.add_sub_cancel] at h0; omega

private lemma seqVal_le_one_of_no_one_one {u : ℕ → ℤ}
    (hu01 : ∀ i, u i = 0 ∨ u i = 1) (hu11 : ∀ i, u i = 1 → u (i + 1) = 0) : seqVal u ≤ 1 := by
  have hs := (summable_seqVal_term (abs_le_one_of_zero_or_one hu01)).hasSum
  refine le_of_tendsto hs.tendsto_sum_nat (Eventually.of_forall fun n => ?_)
  linarith [(partialSum_le_of_no_one_one hu01 hu11 n).1,
    div_pos zero_lt_one (pow_pos β_pos (n + 1))]

private lemma seqVal_lt_one_of_zero_zero {u : ℕ → ℤ}
    (hu01 : ∀ i, u i = 0 ∨ u i = 1) (hu11 : ∀ i, u i = 1 → u (i + 1) = 0)
    {m : ℕ} (hm0 : u m = 0) (hm1 : u (m + 1) = 0) : seqVal u < 1 := by
  rw [seqVal_split (abs_le_one_of_zero_or_one hu01) (m + 2)]
  have hpre : ∑ i ∈ Finset.range (m + 2), (u i : ℝ) / β ^ (i + 1) ≤ 1 - 1 / β ^ (m + 1) := by
    rw [Finset.sum_range_succ, hm1, Int.cast_zero, zero_div, add_zero]
    exact (partialSum_le_of_no_one_one hu01 hu11 (m + 1)).2 (Or.inr hm0)
  have htail : seqVal (shift (m + 2) u) ≤ 1 :=
    seqVal_le_one_of_no_one_one (fun _ => hu01 _) fun i hi => by
      simpa [shift_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        hu11 (i + (m + 2)) hi
  have hpos1 : 0 < 1 / β ^ (m + 2) := div_pos zero_lt_one (pow_pos β_pos _)
  have hpos2 : 0 < 1 / β ^ (m + 3) := div_pos zero_lt_one (pow_pos β_pos _)
  have hstep := inv_β_pow_add (m + 1)
  nlinarith

private lemma seqVal_lt_of_seqLt {s t : ℕ → ℤ}
    (hs01 : ∀ i, s i = 0 ∨ s i = 1) (ht01 : ∀ i, t i = 0 ∨ t i = 1)
    (hs11 : ∀ i, s i = 1 → s (i + 1) = 0)
    (hs00 : ∀ N, ∃ m ≥ N, s m = 0 ∧ s (m + 1) = 0)
    (hlt : seqLt s t) : seqVal s < seqVal t := by
  rcases hlt with ⟨k, hpre, hlt_k⟩
  have hsk : s k = 0 := by rcases hs01 k with h | h <;> rcases ht01 k with h' | h' <;> omega
  have htk : t k = 1 := by rcases hs01 k with h | h <;> rcases ht01 k with h' | h' <;> omega
  rw [seqVal_split (abs_le_one_of_zero_or_one hs01) (k + 1),
    seqVal_split (abs_le_one_of_zero_or_one ht01) (k + 1),
    Finset.sum_range_succ, Finset.sum_range_succ, hsk, htk,
    Finset.sum_congr rfl fun i hi => by rw [hpre i (Finset.mem_range.mp hi)],
    Int.cast_zero, zero_div, add_zero, Int.cast_one]
  obtain ⟨m, hm, hm0, hm1⟩ := hs00 (k + 1)
  have hs_tail : seqVal (shift (k + 1) s) < 1 :=
    seqVal_lt_one_of_zero_zero (fun _ => hs01 _)
      (fun i hi => by
        simpa [shift_apply, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
          hs11 (i + (k + 1)) hi)
      (m := m - (k + 1)) (by simpa [shift_apply, Nat.sub_add_cancel hm] using hm0)
      (by simpa [shift_apply, show m - (k + 1) + 1 + (k + 1) = m + 1 by omega] using hm1)
  have ht_tail : 0 ≤ seqVal (shift (k + 1) t) := tsum_nonneg fun i =>
    div_nonneg (by rcases ht01 (i + (k + 1)) with h | h <;> simp [shift_apply, h])
      (pow_nonneg β_pos.le _)
  have hpos : 0 < 1 / β ^ (k + 1) := div_pos zero_lt_one (pow_pos β_pos _)
  nlinarith

/-! ### List, prefix-order, and `{0, 1}` / no-`11` invariants for block words -/

private lemma getD_of_lt {α : Type*} (l : List α) {i : ℕ} (a : α) (h : i < l.length) :
    l.getD i a = l[i]'h := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
private lemma getD_append_left {α : Type*} (u v : List α) {i : ℕ} (a : α) (h : i < u.length) :
    (u ++ v).getD i a = u.getD i a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
private lemma getD_append_right {α : Type*} (u v : List α) {i : ℕ} (a : α) (h : u.length ≤ i) :
    (u ++ v).getD i a = v.getD (i - u.length) a := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_right h]
private lemma getLastD_eq_getLast {α : Type*} {l : List α} (hne : l ≠ []) (a : α) :
    l.getLastD a = l.getLast hne := by cases l with | nil => exact absurd rfl hne | cons _ _ => rfl
private lemma validBlocks_last_zero_or_two {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    bs.getLast hbs.1 = 0 ∨ bs.getLast hbs.1 = 2 := by
  have h := hbs.2.1; generalize bs.getLast hbs.1 = b at h ⊢; fin_cases b <;> simp_all

private lemma seqLt_prepend_padZero_right {u v : List ℤ} {s : ℕ → ℤ}
    (hs : ∀ i < u.length, s i = u.getD i 0) (hlt : seqLt (shift u.length s) (padZero v)) :
    seqLt s (padZero (u ++ v)) := by
  rcases hlt with ⟨k, hk, hlt⟩
  refine ⟨u.length + k, fun j hj => ?_, ?_⟩
  · by_cases hju : j < u.length
    · rw [hs j hju, padZero_append, ite_eq_left hju]; rfl
    · have := hk (j - u.length) (by omega)
      simp only [shift_apply, Nat.sub_add_cancel (Nat.le_of_not_lt hju)] at this
      rw [this, padZero_append, ite_eq_right hju]
  · rw [padZero_append, ite_eq_right (show ¬(u.length + k < u.length) by omega),
      Nat.add_sub_cancel_left]
    simpa [shift_apply, Nat.add_comm] using hlt

private lemma seqLt_prepend_padZero_left {u v : List ℤ} {s : ℕ → ℤ}
    (hs : ∀ i < u.length, s i = u.getD i 0) (hlt : seqLt (padZero v) (shift u.length s)) :
    seqLt (padZero (u ++ v)) s := by
  rcases hlt with ⟨k, hk, hlt⟩
  refine ⟨u.length + k, fun j hj => ?_, ?_⟩
  · by_cases hju : j < u.length
    · rw [hs j hju, padZero_append, ite_eq_left hju]; rfl
    · have := hk (j - u.length) (by omega)
      simp only [shift_apply, Nat.sub_add_cancel (Nat.le_of_not_lt hju)] at this
      rw [← this, padZero_append, ite_eq_right hju]
  · rw [padZero_append, ite_eq_right (show ¬(u.length + k < u.length) by omega),
      Nat.add_sub_cancel_left]
    simpa [shift_apply, Nat.add_comm] using hlt

private lemma padZero_inf_zero_zero (w : List ℤ) (N : ℕ) :
    ∃ m ≥ N, padZero w m = 0 ∧ padZero w (m + 1) = 0 :=
  ⟨max N w.length, le_max_left _ _, padZero_getD_eq_zero (le_max_right _ _),
    padZero_getD_eq_zero (le_trans (le_max_right _ _) (Nat.le_succ _))⟩

private lemma padZero_zero_or_one_of_forall {w : List ℤ} (hw : ∀ x ∈ w, x = 0 ∨ x = 1) (i : ℕ) :
    padZero w i = 0 ∨ padZero w i = 1 := by
  by_cases hi : i < w.length
  · rw [padZero_apply, getD_of_lt _ _ hi]; exact hw _ (List.getElem_mem hi)
  · exact Or.inl (padZero_getD_eq_zero (Nat.le_of_not_lt hi))

private lemma no_one_one_padZero_append {u v : List ℤ}
    (hu : ∀ i, padZero u i = 1 → padZero u (i + 1) = 0)
    (hv : ∀ i, padZero v i = 1 → padZero v (i + 1) = 0)
    (hb : padZero v 0 = 0) (i : ℕ) (hi : padZero (u ++ v) i = 1) :
    padZero (u ++ v) (i + 1) = 0 := by
  rw [padZero_append] at hi ⊢
  by_cases h1 : i < u.length
  · rw [ite_eq_left h1] at hi
    by_cases h2 : i + 1 < u.length
    · rw [ite_eq_left h2]; exact hu i hi
    · rw [ite_eq_right h2, show i + 1 - u.length = 0 by omega]; exact hb
  · rw [ite_eq_right h1] at hi
    rw [ite_eq_right (show ¬(i + 1 < u.length) by omega),
      show i + 1 - u.length = i - u.length + 1 by omega]
    exact hv (i - u.length) hi

private lemma wBlock_props (b : Fin 3) :
    (∀ x ∈ wBlock b, x = 0 ∨ x = 1) ∧ padZero (wBlock b) 0 = 0 ∧
    (∀ i, padZero (wBlock b) i = 1 → padZero (wBlock b) (i + 1) = 0) := by
  fin_cases b
  · refine ⟨by simp [wBlock_zero], rfl, fun i hi => ?_⟩
    by_cases h : i < 2
    · interval_cases i <;> simp [padZero_apply, wBlock_zero] at hi
    · rw [padZero_getD_eq_zero (by simp [wBlock_zero]; omega)] at hi; omega
  · refine ⟨by simp [wBlock_one], rfl, fun i hi => ?_⟩
    by_cases h : i < 3
    · interval_cases i <;> simp [padZero_apply, wBlock_one] at hi ⊢
    · rw [padZero_getD_eq_zero (by simp [wBlock_one]; omega)] at hi; omega
  · refine ⟨by simp [wBlock_two], rfl, fun i hi => ?_⟩
    by_cases h : i < 2
    · interval_cases i <;> simp [padZero_apply, wBlock_two] at hi ⊢
    · rw [padZero_getD_eq_zero (by simp [wBlock_two]; omega)] at hi; omega

private lemma suffix_props (u : List (Fin 3)) {lb : Fin 3} (hlb : lb = 0 ∨ lb = 2) :
    let suf := u.flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])
    (∀ i, padZero suf i = 0 ∨ padZero suf i = 1) ∧ padZero suf 0 = 0 ∧
    (∀ i, padZero suf i = 1 → padZero suf (i + 1) = 0) := by
  have hu01 : ∀ x ∈ u.flatMap wBlock, x = 0 ∨ x = 1 := fun x hx => by
    rcases List.mem_flatMap.mp hx with ⟨b, _, hxb⟩; exact (wBlock_props b).1 x hxb
  have hu0 : ∀ v : List (Fin 3), padZero (v.flatMap wBlock) 0 = 0 := fun v => by
    cases v with | nil => rfl | cons b _ => fin_cases b <;> rfl
  have hu11 : ∀ v : List (Fin 3), ∀ i, padZero (v.flatMap wBlock) i = 1 →
      padZero (v.flatMap wBlock) (i + 1) = 0 := fun v => by
    induction v with
    | nil => intro i hi; simp [padZero_apply] at hi
    | cons b v ih =>
      intro i hi; rw [List.flatMap_cons] at hi ⊢
      exact no_one_one_padZero_append (wBlock_props b).2.2 ih (hu0 v) i hi
  have he : (∀ x ∈ wBlock lb ++ [blockEndDigit lb], x = 0 ∨ x = 1) ∧
      padZero (wBlock lb ++ [blockEndDigit lb]) 0 = 0 ∧
      (∀ i, padZero (wBlock lb ++ [blockEndDigit lb]) i = 1 →
        padZero (wBlock lb ++ [blockEndDigit lb]) (i + 1) = 0) := by
    rcases hlb with rfl | rfl
    · refine ⟨by simp [wBlock_zero, blockEndDigit_zero], rfl, fun i hi => ?_⟩
      by_cases h : i < 3
      · interval_cases i <;> simp [padZero_apply, wBlock_zero, blockEndDigit_zero] at hi ⊢
      · rw [padZero_getD_eq_zero (by simp [wBlock_zero]; omega)] at hi; omega
    · refine ⟨by simp [wBlock_two, blockEndDigit_two], rfl, fun i hi => ?_⟩
      by_cases h : i < 3
      · interval_cases i <;> simp [padZero_apply, wBlock_two, blockEndDigit_two] at hi ⊢
      · rw [padZero_getD_eq_zero (by simp [wBlock_two]; omega)] at hi; omega
  refine ⟨padZero_zero_or_one_of_forall fun x hx => by
      rcases List.mem_append.mp hx with h | h
      · exact hu01 x h
      · exact he.1 x h,
    by
      rw [padZero_append]; split_ifs with h
      · exact hu0 u
      · simpa using he.2.1,
    no_one_one_padZero_append (hu11 u) he.2.2 he.2.1⟩

private lemma admWord_props {d : List ℤ} (hd : IsAdmissibleBlockForm d) :
    (∀ i, padZero d i = 0 ∨ padZero d i = 1) ∧
    (∀ i, padZero d i = 1 → padZero d (i + 1) = 0) ∧ 1 / β ≤ wordVal d := by
  rcases hd with rfl | ⟨bs, hbs, rfl⟩
  · refine ⟨padZero_zero_or_one_of_forall (by simp), fun i hi => ?_, by
      simp [wordVal_def, Finset.sum_range_succ]⟩
    by_cases h : i < 2
    · interval_cases i <;> simp [padZero_apply] at hi ⊢
    · rw [padZero_getD_eq_zero (by simp; omega)] at hi; omega
  · set u := bs.dropLast; set lb := bs.getLast hbs.1
    have hlb : lb = 0 ∨ lb = 2 := validBlocks_last_zero_or_two hbs
    have hd_eq : blockWord bs = [1] ++ (u.flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])) := by
      simp only [blockWord_def, getLastD_eq_getLast hbs.1 0]
      rw [show bs.flatMap wBlock = u.flatMap wBlock ++ wBlock lb by
        conv_lhs => rw [← List.dropLast_append_getLast hbs.1]
        simp [List.flatMap_append, u, lb], List.append_assoc, List.append_assoc]
    obtain ⟨hS01, hS0, hS11⟩ := suffix_props u hlb
    rw [hd_eq]
    refine ⟨fun i => by
        rw [padZero_append]; split_ifs with h
        · rw [show i = 0 by simp at h; omega]; exact Or.inr rfl
        · exact hS01 _,
      no_one_one_padZero_append (fun _ _ => padZero_getD_eq_zero (by simp)) hS11 hS0, ?_⟩
    rw [wordVal_append, wordVal_singleton, Int.cast_one]
    have hnn : 0 ≤ wordVal (u.flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])) := by
      rw [wordVal_def]
      refine Finset.sum_nonneg fun i _ => div_nonneg ?_ (pow_nonneg β_pos.le _)
      rcases hS01 i with h | h <;> rw [padZero_apply] at h <;> rw [h] <;> norm_num
    have h1 : 0 ≤ 1 / β ^ ([1] : List ℤ).length :=
      div_nonneg zero_le_one (pow_nonneg β_pos.le _)
    linarith [mul_nonneg h1 hnn]

/-! ### Block-level algebraic reduction of `β * wordVal (XiWord d) + 5 * KConst d` -/

private noncomputable def blockRes (u : List (Fin 3)) (k : ℕ) : ℝ :=
  let p := blockPos u k
  match u.getD k 0 with
  | ⟨0, _⟩ => -wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock) -
      (1 / (β ^ 2 + 1)) * (1 / β ^ p - 1 / β ^ (p + 2))
  | ⟨1, _⟩ => 0
  | ⟨2, _⟩ => wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock) +
      1 / β ^ (p + 3) - (1 / (β ^ 2 + 1)) * (1 / β ^ p - 1 / β ^ (p + 2))

private lemma blockPos_append_left (u v : List (Fin 3)) {k : ℕ} (hk : k ≤ u.length) :
    blockPos (u ++ v) k = blockPos u k := by simp [blockPos_def, List.take_append_of_le_length hk]

private lemma blockPos_succ (u : List (Fin 3)) {k : ℕ} (hk : k < u.length) :
    blockPos u (k + 1) = blockPos u k + (wBlock (u.getD k 0)).length := by
  simp only [blockPos_def, getD_of_lt _ _ hk, List.take_succ_eq_append_getElem hk,
    List.flatMap_append, List.flatMap_singleton, List.length_append]; omega

private lemma wordVal_one_append_flatMap_wBlock (u : List (Fin 3)) :
    wordVal ([1] ++ u.flatMap wBlock) =
      1 / β + ∑ k ∈ Finset.range u.length, wordVal (wBlock (u.getD k 0)) / β ^ (blockPos u k) := by
  induction u using List.reverseRecOn with
  | nil => simp [wordVal_singleton]
  | append_singleton u b ih =>
    rw [List.flatMap_append, List.flatMap_singleton, ← List.append_assoc, wordVal_append, ih,
      show (u ++ [b]).length = u.length + 1 by simp, Finset.sum_range_succ,
      getD_append_right _ _ _ le_rfl, Nat.sub_self,
      show (([1] : List ℤ) ++ u.flatMap wBlock).length = blockPos (u ++ [b]) u.length by
        simp [blockPos_def]; omega]
    have hcongr : ∑ k ∈ Finset.range u.length,
        wordVal (wBlock ((u ++ [b]).getD k 0)) / β ^ (blockPos (u ++ [b]) k) =
      ∑ k ∈ Finset.range u.length, wordVal (wBlock (u.getD k 0)) / β ^ (blockPos u k) :=
      Finset.sum_congr rfl fun k hk => by
        have hlt := Finset.mem_range.mp hk
        rw [getD_append_left _ _ _ hlt, blockPos_append_left u [b] hlt.le]
    rw [hcongr, show ([b] : List (Fin 3)).getD 0 0 = b from rfl]; ring

private lemma filter_sub_sum_eq (u : List (Fin 3)) (F : ℕ → ℝ) :
    (∑ k ∈ (Finset.range u.length).filter (fun k => u.getD k 0 = 2), F k) -
    (∑ k ∈ (Finset.range u.length).filter (fun k => u.getD k 0 = 0), F k) =
      ∑ k ∈ Finset.range u.length,
        if u.getD k 0 = 2 then F k else if u.getD k 0 = 0 then -F k else 0 := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  generalize u.getD k 0 = b; fin_cases b <;> simp

private lemma freq_comb_eq_five_mul_sum_blockRes {bs : List (Fin 3)} (hbs : ValidBlocks bs) :
    β * wordVal (XiWord (blockWord bs)) + 5 * KConst (blockWord bs) =
      5 * ∑ k ∈ Finset.range bs.dropLast.length, blockRes bs.dropLast k := by
  set u := bs.dropLast; set lb := bs.getLast hbs.1; set d := blockWord bs
  have hdec : bs = u ++ [lb] := (List.dropLast_append_getLast hbs.1).symm
  have hlb : lb = 0 ∨ lb = 2 := validBlocks_last_zero_or_two hbs
  have hlen_bs : bs.length = u.length + 1 := by rw [hdec]; simp
  have hfl : bs.flatMap wBlock = u.flatMap wBlock ++ wBlock lb := by
    conv_lhs => rw [hdec]
    simp [List.flatMap_append]
  have hd_split : d = ([1] ++ u.flatMap wBlock) ++ (wBlock lb ++ [blockEndDigit lb]) := by
    simp only [d, blockWord_def, getLastD_eq_getLast hbs.1 0, hfl, List.append_assoc]; rfl
  have hlen_d : d.length = (u.flatMap wBlock).length + 4 := by
    rw [hd_split]; rcases hlb with h | h <;> simp [h, wBlock_zero, wBlock_two]
  have htake_d : d.take (d.length - 3) = [1] ++ u.flatMap wBlock := by
    rw [show d.length - 3 = (([1] : List ℤ) ++ u.flatMap wBlock).length by simp [hlen_d],
      hd_split, List.take_left]
  set P := blockPos u u.length
  have hP_eq : P = (u.flatMap wBlock).length + 1 := by simp [P, blockPos_def]; omega
  have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
  have hXi : β * wordVal (XiWord d) =
      1 + (∑ k ∈ Finset.range u.length,
          ((wBlock (u.getD k 0)).length : ℝ) / β ^ (blockPos u k + 1)) +
        2 / β ^ (P + 1) + 1 / β ^ (P + 3) := by
    rw [wordVal_XiWord_blockWord hbs, hlen_bs, Finset.sum_range_succ, mul_add, mul_add, mul_add,
      Finset.mul_sum]
    have hlast_len : ((wBlock (bs.getD u.length 0)).length : ℝ) = 2 := by
      rw [hdec, getD_append_right _ _ _ le_rfl, Nat.sub_self]
      rcases hlb with h | h <;> simp [h, wBlock_zero, wBlock_two]
    have hsum_eq : ∑ k ∈ Finset.range u.length,
        β * (((wBlock (bs.getD k 0)).length : ℝ) / β ^ (blockPos bs k + 2)) =
      ∑ k ∈ Finset.range u.length,
        ((wBlock (u.getD k 0)).length : ℝ) / β ^ (blockPos u k + 1) :=
      Finset.sum_congr rfl fun k hk => by
        have hlt := Finset.mem_range.mp hk
        rw [hdec, getD_append_left _ _ _ hlt, blockPos_append_left u [lb] hlt.le,
          show blockPos u k + 2 = (blockPos u k + 1) + 1 by omega, pow_succ]
        field_simp
    rw [hsum_eq, hlast_len,
      show blockPos bs u.length = P by rw [hdec, blockPos_append_left u [lb] le_rfl],
      show d.length + 1 = (P + 3) + 1 by omega, show P + 2 = (P + 1) + 1 by omega,
      pow_succ β (P + 1), pow_succ β (P + 3)]
    field_simp; ring
  have hK : KConst d =
      -1 / β +
      (∑ k ∈ Finset.range u.length,
        if u.getD k 0 = 2 then wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock)
        else if u.getD k 0 = 0 then -wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock) else 0) +
      (∑ k ∈ Finset.range u.length, wordVal (wBlock (u.getD k 0)) / β ^ (blockPos u k + 1)) +
      1 / β ^ (P + 2) := by
    rw [KConst_blockWord_eq hbs, htake_d, wordVal_one_append_flatMap_wBlock, mul_add,
      Finset.mul_sum, show bs.length - 1 = u.length by omega, show d.length - 1 = P + 2 by omega]
    have hfilt (a : Fin 3) :
        ∑ k ∈ (Finset.range u.length).filter (fun k => bs.getD k 0 = a),
          wordVal ([1] ++ (bs.take (k + 1)).flatMap wBlock) =
        ∑ k ∈ (Finset.range u.length).filter (fun k => u.getD k 0 = a),
          wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock) := by
      rw [Finset.filter_congr fun k hk => by
        rw [hdec, getD_append_left _ _ _ (Finset.mem_range.mp hk)]]
      exact Finset.sum_congr rfl fun k hk => by
        have hlt := Finset.mem_range.mp (Finset.mem_filter.mp hk).1
        rw [hdec, List.take_append_of_le_length (by omega)]
    have hmul_eq : ∑ k ∈ Finset.range u.length,
        1 / β * (wordVal (wBlock (u.getD k 0)) / β ^ (blockPos u k)) =
      ∑ k ∈ Finset.range u.length, wordVal (wBlock (u.getD k 0)) / β ^ (blockPos u k + 1) :=
      Finset.sum_congr rfl fun k _ => by rw [pow_succ]; field_simp
    rw [hfilt 2, hfilt 0, add_sub_assoc, filter_sub_sum_eq, hmul_eq]
    have hinv : (-1 : ℝ) + 1 / β * (1 / β) = -1 / β := by
      have := inv_β_add_inv_β_sq; field_simp at this ⊢; linarith
    linarith
  have htel : ∑ k ∈ Finset.range u.length,
      (5 - β) * (1 / β ^ (blockPos u k) - 1 / β ^ (blockPos u (k + 1))) =
      (5 - β) * (1 / β - 1 / β ^ P) := by
    rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k => 1 / β ^ (blockPos u k)) u.length]
    simp [blockPos_def, P]
  have hconst : 1 + 5 * (-1 / β) + (2 / β ^ (P + 1) + 5 * (1 / β ^ (P + 2)) + 1 / β ^ (P + 3)) +
      (5 - β) * (1 / β - 1 / β ^ P) = 0 := by
    have hβP : β ^ P ≠ 0 := pow_ne_zero _ hβ
    rw [pow_add, pow_add, pow_add]; field_simp; nlinarith [β_sq, β_cube]
  have hstep : ∀ k ∈ Finset.range u.length,
      ((wBlock (u.getD k 0)).length : ℝ) / β ^ (blockPos u k + 1) +
        5 * (if u.getD k 0 = 2 then wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock)
             else if u.getD k 0 = 0 then -wordVal ([1] ++ (u.take (k + 1)).flatMap wBlock)
             else 0) +
        5 * (wordVal (wBlock (u.getD k 0)) / β ^ (blockPos u k + 1)) -
        (5 - β) * (1 / β ^ (blockPos u k) - 1 / β ^ (blockPos u (k + 1))) =
      5 * blockRes u k := by
    intro k hk
    rw [blockPos_succ u (Finset.mem_range.mp hk)]
    unfold blockRes; dsimp only
    set p := blockPos u k; have hβp : β ^ p ≠ 0 := pow_ne_zero _ hβ
    have hb : u.getD k 0 = 0 ∨ u.getD k 0 = 1 ∨ u.getD k 0 = 2 := by
      generalize u.getD k 0 = b; fin_cases b <;> simp
    rcases hb with hb | hb | hb <;> rw [hb]
    · have hv : wordVal (wBlock 0) = 0 := by simp [wBlock_zero, wordVal_def, Finset.sum_range_succ]
      simp only [hv, zero_div, mul_zero, show (0 : Fin 3) ≠ 2 by decide, ↓reduceIte,
        show (wBlock 0).length = 2 from rfl, Nat.cast_ofNat]
      rw [pow_succ, pow_add]; field_simp; rw [β_sq]; ring_nf; rw [β_cube, β_sq]; ring
    · have hv : wordVal (wBlock 1) = 1 / β ^ 3 := by
        simp [wBlock_one, wordVal_def, Finset.sum_range_succ]
      simp only [hv, show (1 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 0 by decide, ↓reduceIte,
        show (wBlock 1).length = 3 from rfl, Nat.cast_ofNat, mul_zero]
      rw [pow_succ, pow_add]; field_simp; rw [β_pow_four, β_cube]; ring_nf; rw [β_cube, β_sq]; ring
    · have hv : wordVal (wBlock 2) = 1 / β ^ 2 := by
        simp [wBlock_two, wordVal_def, Finset.sum_range_succ]
      simp only [hv, ↓reduceIte, show (wBlock 2).length = 2 from rfl, Nat.cast_ofNat]
      rw [pow_succ, pow_add, pow_add]; field_simp
      rw [β_cube, β_sq]; ring_nf; rw [β_pow_four, β_cube, β_sq]; ring
  rw [hXi, hK, Finset.mul_sum, ← Finset.sum_congr rfl hstep]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, htel]
  linarith

/-! ### Minimal-length token decomposition and sign analysis -/

private inductive BlockTok : Type
  | A | B | C | D | E
  deriving DecidableEq

private def BlockTok.blocks : BlockTok → List (Fin 3)
  | .A => [2] | .B => [2, 0] | .C => [0] | .D => [0, 2] | .E => [1]

private def decodeToks (ts : List BlockTok) : List (Fin 3) := ts.flatMap BlockTok.blocks

private lemma decodeToks_append (ts₁ ts₂ : List BlockTok) :
    decodeToks (ts₁ ++ ts₂) = decodeToks ts₁ ++ decodeToks ts₂ := List.flatMap_append

private lemma exists_min_toks (u : List (Fin 3)) :
    ∃ ts : List BlockTok, decodeToks ts = u ∧
      ∀ ts' : List BlockTok, decodeToks ts' = u → ts.length ≤ ts'.length := by
  have hex : ∃ n : ℕ, ∃ ts : List BlockTok, decodeToks ts = u ∧ ts.length = n := by
    refine ⟨u.length, u.map (fun b => if b = 0 then .C else if b = 1 then .E else .A), ?_,
      List.length_map _⟩
    induction u with
    | nil => rfl
    | cons b u ih =>
      simp only [decodeToks, List.map_cons, List.flatMap_cons] at ih ⊢
      rw [ih]; fin_cases b <;> rfl
  classical
  obtain ⟨ts, hdec, hlen⟩ := Nat.find_spec hex
  exact ⟨ts, hdec, fun ts' hdec' => hlen ▸ Nat.find_min' hex ⟨ts', hdec', rfl⟩⟩

private lemma count_decodeToks_two (ts : List BlockTok) :
    (decodeToks ts).count 2 = ts.count .A + ts.count .B + ts.count .D := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [decodeToks, BlockTok.blocks] at ih ⊢ <;> omega

private lemma count_decodeToks_zero (ts : List BlockTok) :
    (decodeToks ts).count 0 = ts.count .C + ts.count .B + ts.count .D := by
  induction ts with
  | nil => rfl
  | cons t ts ih => cases t <;> simp [decodeToks, BlockTok.blocks] at ih ⊢ <;> omega

private noncomputable def tokRes (u : List (Fin 3)) (t : BlockTok) : ℝ :=
  let p := blockPos u u.length
  match t with
  | .A => wordVal ([1] ++ (u ++ [2]).flatMap wBlock) +
      1 / β ^ (p + 3) - (1 / (β ^ 2 + 1)) * (1 / β ^ p - 1 / β ^ (p + 2))
  | .C => -wordVal ([1] ++ (u ++ [0]).flatMap wBlock) -
      (1 / (β ^ 2 + 1)) * (1 / β ^ p - 1 / β ^ (p + 2))
  | .B | .D | .E => 0

private noncomputable def adjTokRes (d : List ℤ) (u : List (Fin 3)) (t : BlockTok) : ℝ :=
  match t with
  | .A => tokRes u .A - wordVal d
  | .C => tokRes u .C + wordVal d
  | .B | .D | .E => 0

private lemma sum_blockRes_append_tok (u : List (Fin 3)) (t : BlockTok) :
    ∑ k ∈ Finset.range (u ++ t.blocks).length, blockRes (u ++ t.blocks) k =
      (∑ k ∈ Finset.range u.length, blockRes u k) + tokRes u t := by
  rw [List.length_append, Finset.sum_range_add]
  rw [Finset.sum_congr rfl fun k hk => by
    have hlt := Finset.mem_range.mp hk; unfold blockRes
    rw [blockPos_append_left u t.blocks hlt.le, getD_append_left _ _ _ hlt,
      List.take_append_of_le_length (by omega)]]
  congr 1
  set p := blockPos u u.length
  have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
  have hβp : β ^ p ≠ 0 := pow_ne_zero _ hβ
  have hpair : 1 / β ^ (p + 3) - (1 / (β ^ 2 + 1)) * (1 / β ^ p - 1 / β ^ (p + 4)) = 0 := by
    rw [pow_add, pow_add]; field_simp; nlinarith [β_sq, β_cube, β_pow_four]
  have htake1 (a : Fin 3) (v : List (Fin 3)) : (u ++ a :: v).take (u.length + 1) = u ++ [a] := by
    rw [List.take_append]; simp
  have htake2 (a b : Fin 3) : (u ++ [a, b]).take (u.length + 2) = u ++ [a, b] := by
    rw [show u.length + 2 = (u ++ [a, b]).length by simp, List.take_length]
  cases t
  · simp only [BlockTok.blocks, List.length_singleton, Finset.sum_range_one, add_zero]
    unfold blockRes tokRes; dsimp only [p]
    rw [blockPos_append_left u [2] le_rfl, getD_append_right _ _ _ le_rfl, Nat.sub_self, htake1]
    rfl
  · simp only [BlockTok.blocks, List.length_cons, List.length_nil, zero_add,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, tokRes]
    have hb0 : blockRes (u ++ [2, 0]) u.length =
        wordVal ([1] ++ (u ++ [2]).flatMap wBlock) + 1 / β ^ (p + 3) -
          (1 / (β ^ 2 + 1)) * (1 / β ^ p - 1 / β ^ (p + 2)) := by
      unfold blockRes
      rw [blockPos_append_left u [2, 0] le_rfl, getD_append_right _ _ _ le_rfl, Nat.sub_self,
        htake1]; rfl
    have hb1 : blockRes (u ++ [2, 0]) (u.length + 1) =
        -wordVal ([1] ++ (u ++ [2, 0]).flatMap wBlock) -
          (1 / (β ^ 2 + 1)) * (1 / β ^ (p + 2) - 1 / β ^ (p + 4)) := by
      unfold blockRes
      have hpos1 : blockPos (u ++ [2, 0]) (u.length + 1) = p + 2 := by
        rw [blockPos_succ _ (by simp), blockPos_append_left u [2, 0] le_rfl,
          getD_append_right _ _ _ le_rfl, Nat.sub_self]; rfl
      rw [hpos1, getD_append_right _ _ _ (Nat.le_succ _),
        show u.length + 1 - u.length = 1 by omega, show u.length + 1 + 1 = u.length + 2 by omega,
        htake2]; rfl
    have hval : wordVal ([1] ++ (u ++ [2, 0]).flatMap wBlock) =
        wordVal ([1] ++ (u ++ [2]).flatMap wBlock) := by
      have hstr : ([1] : List ℤ) ++ (u ++ [2, 0]).flatMap wBlock =
          (([1] : List ℤ) ++ (u ++ [2]).flatMap wBlock) ++ [0, 0] := by
        simp [List.flatMap_append, wBlock_zero, wBlock_two, List.append_assoc]
      rw [hstr, wordVal_append,
        show wordVal [0, 0] = 0 by simp [wordVal_def, Finset.sum_range_succ], mul_zero, add_zero]
    rw [hb0, hb1, hval]; linarith
  · simp only [BlockTok.blocks, List.length_singleton, Finset.sum_range_one, add_zero]
    unfold blockRes tokRes; dsimp only [p]
    rw [blockPos_append_left u [0] le_rfl, getD_append_right _ _ _ le_rfl, Nat.sub_self, htake1]
    rfl
  · simp only [BlockTok.blocks, List.length_cons, List.length_nil, zero_add,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, add_zero, tokRes]
    have hb0 : blockRes (u ++ [0, 2]) u.length =
        -wordVal ([1] ++ (u ++ [0]).flatMap wBlock) -
          (1 / (β ^ 2 + 1)) * (1 / β ^ p - 1 / β ^ (p + 2)) := by
      unfold blockRes
      rw [blockPos_append_left u [0, 2] le_rfl, getD_append_right _ _ _ le_rfl, Nat.sub_self,
        htake1]; rfl
    have hb1 : blockRes (u ++ [0, 2]) (u.length + 1) =
        wordVal ([1] ++ (u ++ [0, 2]).flatMap wBlock) + 1 / β ^ (p + 5) -
          (1 / (β ^ 2 + 1)) * (1 / β ^ (p + 2) - 1 / β ^ (p + 4)) := by
      unfold blockRes
      have hpos1 : blockPos (u ++ [0, 2]) (u.length + 1) = p + 2 := by
        rw [blockPos_succ _ (by simp), blockPos_append_left u [0, 2] le_rfl,
          getD_append_right _ _ _ le_rfl, Nat.sub_self]; rfl
      rw [hpos1, getD_append_right _ _ _ (Nat.le_succ _),
        show u.length + 1 - u.length = 1 by omega, show u.length + 1 + 1 = u.length + 2 by omega,
        htake2]; rfl
    have hdiff : wordVal ([1] ++ (u ++ [0, 2]).flatMap wBlock) -
        wordVal ([1] ++ (u ++ [0]).flatMap wBlock) = 1 / β ^ (p + 4) := by
      have hstr : ([1] : List ℤ) ++ (u ++ [0, 2]).flatMap wBlock =
          (([1] : List ℤ) ++ (u ++ [0]).flatMap wBlock) ++ [0, 1] := by
        simp [List.flatMap_append, wBlock_zero, wBlock_two, List.append_assoc]
      have hlen : (([1] : List ℤ) ++ (u ++ [0]).flatMap wBlock).length = p + 2 := by
        simp [p, blockPos_def, List.flatMap_append, wBlock_zero]; omega
      rw [hstr, wordVal_append, hlen,
        show wordVal [0, 1] = 1 / β ^ 2 by simp [wordVal_def, Finset.sum_range_succ],
        show p + 4 = (p + 2) + 2 by omega, pow_add]; field_simp; ring
    have hstep := inv_β_pow_add (p + 3)
    rw [hb0, hb1]; linarith
  · simp only [BlockTok.blocks, List.length_singleton, Finset.sum_range_one, add_zero]
    unfold blockRes tokRes; rw [getD_append_right _ _ _ le_rfl, Nat.sub_self]; rfl

private lemma sum_blockRes_eq_sum_adjTokRes (d : List ℤ) (ts : List BlockTok) :
    ∑ k ∈ Finset.range (decodeToks ts).length, blockRes (decodeToks ts) k =
      (∑ i ∈ Finset.range ts.length,
        adjTokRes d (decodeToks (ts.take i)) (ts.getD i .E)) +
      ((ts.count .A : ℝ) - (ts.count .C : ℝ)) * wordVal d := by
  induction ts using List.reverseRecOn with
  | nil => simp [decodeToks]
  | append_singleton ts t ih =>
    have hpre : ∑ i ∈ Finset.range ts.length,
          adjTokRes d (decodeToks ((ts ++ [t]).take i)) ((ts ++ [t]).getD i .E) =
        ∑ i ∈ Finset.range ts.length,
          adjTokRes d (decodeToks (ts.take i)) (ts.getD i .E) :=
      Finset.sum_congr rfl fun i hi => by
        have hlt := Finset.mem_range.mp hi
        rw [List.take_append_of_le_length hlt.le, getD_append_left _ _ _ hlt]
    rw [decodeToks_append, show decodeToks [t] = t.blocks by simp [decodeToks],
      sum_blockRes_append_tok, ih, show (ts ++ [t]).length = ts.length + 1 by simp,
      Finset.sum_range_succ, hpre, List.take_left, getD_append_right _ _ _ le_rfl, Nat.sub_self,
      show ([t] : List BlockTok).getD 0 .E = t from rfl, List.count_append, List.count_append]
    cases t <;> simp [adjTokRes, tokRes] <;> ring

private lemma seqLt_altW0W2_of_after_A {ts₂ : List BlockTok} {lb : Fin 3} (hlb : lb = 0 ∨ lb = 2)
    (hmin : ∀ ts', decodeToks ts' = [2] ++ decodeToks ts₂ → ts₂.length + 1 ≤ ts'.length) :
    seqLt altW0W2Seq
      (padZero ((decodeToks ts₂).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb]))) := by
  induction ts₂ with
  | nil =>
    rcases hlb with rfl | rfl
    · exact ⟨2, fun j hj => by interval_cases j <;> rfl, by decide⟩
    · exact ⟨1, fun j hj => by interval_cases j; rfl, by decide⟩
  | cons t rest ih =>
    cases t with
    | A | B => exact ⟨1, fun j hj => by interval_cases j; rfl, by change (0 : ℤ) < 1; decide⟩
    | E => exact ⟨2, fun j hj => by interval_cases j <;> rfl, by change (0 : ℤ) < 1; decide⟩
    | C =>
      have h := hmin (.B :: rest) (by simp [decodeToks, BlockTok.blocks]); simp at h
    | D =>
      have hmin' : ∀ ts', decodeToks ts' = [2] ++ decodeToks rest →
          rest.length + 1 ≤ ts'.length := fun ts' hdec' => by
        have h := hmin (.B :: ts') (by
          simp only [decodeToks, List.flatMap_cons, BlockTok.blocks] at hdec' ⊢
          rw [hdec']; simp)
        simp at h; omega
      rw [show (decodeToks (.D :: rest)).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb]) =
          [0, 0, 0, 1] ++
            ((decodeToks rest).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])) by
        simp [decodeToks, BlockTok.blocks, wBlock_zero, wBlock_two]]
      refine seqLt_prepend_padZero_right (fun i hi => by simp at hi; interval_cases i <;> rfl) ?_
      rw [show ([0, 0, 0, 1] : List ℤ).length = 4 from rfl, shift_four_altW0W2Seq]
      exact ih hmin'

private lemma seqLt_altW2W0Tail_of_after_C {ts₂ : List BlockTok} {lb : Fin 3}
    (hlb : lb = 0 ∨ lb = 2)
    (hmin : ∀ ts', decodeToks ts' = [0] ++ decodeToks ts₂ → ts₂.length + 1 ≤ ts'.length) :
    seqLt (padZero ((decodeToks ts₂).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])))
      altW2W0TailSeq := by
  induction ts₂ with
  | nil =>
    rcases hlb with rfl | rfl
    · exact ⟨1, fun j hj => by interval_cases j; rfl, by decide⟩
    · exact ⟨5, fun j hj => by interval_cases j <;> rfl, by decide⟩
  | cons t rest ih =>
    cases t with
    | C | D | E => exact ⟨1, fun j hj => by interval_cases j; rfl, by change (0 : ℤ) < 1; decide⟩
    | A =>
      have h := hmin (.D :: rest) (by simp [decodeToks, BlockTok.blocks]); simp at h
    | B =>
      have hmin' : ∀ ts', decodeToks ts' = [0] ++ decodeToks rest →
          rest.length + 1 ≤ ts'.length := fun ts' hdec' => by
        have h := hmin (.D :: ts') (by
          simp only [decodeToks, List.flatMap_cons, BlockTok.blocks] at hdec' ⊢
          rw [hdec']; simp)
        simp at h; omega
      rw [show (decodeToks (.B :: rest)).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb]) =
          [0, 1, 0, 0] ++
            ((decodeToks rest).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])) by
        simp [decodeToks, BlockTok.blocks, wBlock_zero, wBlock_two]]
      refine seqLt_prepend_padZero_left (fun i hi => by simp at hi; interval_cases i <;> rfl) ?_
      rw [show ([0, 1, 0, 0] : List ℤ).length = 4 from rfl, shift_four_altW2W0TailSeq]
      exact ih hmin'

private lemma adjTokRes_neg_of_A_or_C {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    {ts : List BlockTok} (hdec : decodeToks ts = bs.dropLast)
    (hmin : ∀ ts', decodeToks ts' = bs.dropLast → ts.length ≤ ts'.length)
    {i : ℕ} (hi : i < ts.length) :
    adjTokRes (blockWord bs) (decodeToks (ts.take i)) (ts.getD i .E) ≤ 0 ∧
    (adjTokRes (blockWord bs) (decodeToks (ts.take i)) (ts.getD i .E) = 0 ↔
      ts.getD i .E ≠ .A ∧ ts.getD i .E ≠ .C) := by
  set d := blockWord bs; set lb := bs.getLast hbs.1
  have hlb : lb = 0 ∨ lb = 2 := validBlocks_last_zero_or_two hbs
  set ts₁ := ts.take i; set t := ts.getD i .E; set ts₂ := ts.drop (i + 1)
  have hts_eq : ts = ts₁ ++ [t] ++ ts₂ := by
    rw [show t = ts[i]'hi from getD_of_lt _ _ hi, List.append_assoc, List.singleton_append,
      List.cons_getElem_drop_succ, List.take_append_drop]
  set u := decodeToks ts₁; set v := decodeToks ts₂
  set suf : List ℤ := v.flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])
  set p := blockPos u u.length
  have hd_split : d = ([1] ++ (u ++ t.blocks).flatMap wBlock) ++ suf := by
    have hbs_eq : bs = u ++ t.blocks ++ v ++ [lb] := by
      calc bs = bs.dropLast ++ [lb] := (List.dropLast_append_getLast hbs.1).symm
        _ = decodeToks (ts₁ ++ [t] ++ ts₂) ++ [lb] := by rw [← hts_eq, hdec]
        _ = u ++ t.blocks ++ v ++ [lb] := by simp [decodeToks, u, v, List.append_assoc]
    simp only [d, blockWord_def, getLastD_eq_getLast hbs.1 0]
    rw [show bs.flatMap wBlock = (u ++ t.blocks).flatMap wBlock ++ v.flatMap wBlock ++ wBlock lb by
      conv_lhs => rw [hbs_eq]
      simp [List.flatMap_append, List.append_assoc]]
    simp [suf, List.append_assoc]; rfl
  have hsubmin : ∀ ts', decodeToks ts' = t.blocks ++ v → ts₂.length + 1 ≤ ts'.length := by
    intro ts' hdec'
    have h := hmin (ts₁ ++ ts') (by
      rw [← hdec, hts_eq, decodeToks_append, decodeToks_append, decodeToks_append,
        show decodeToks [t] = t.blocks by simp [decodeToks], List.append_assoc, ← hdec'])
    rw [hts_eq] at h; simp at h; omega
  have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
  have hβp : β ^ p ≠ 0 := pow_ne_zero _ hβ
  have hpos : 0 < 1 / β ^ (p + 2) := div_pos zero_lt_one (pow_pos β_pos _)
  obtain ⟨hS01, _, hS11⟩ := suffix_props v hlb
  cases ht : t
  · rw [ht] at hd_split hsubmin
    have hlen : (([1] : List ℤ) ++ (u ++ [2]).flatMap wBlock).length = p + 2 := by
      simp [p, blockPos_def, List.flatMap_append, wBlock_two]; omega
    have hadj : adjTokRes d u .A = (1 / β ^ (p + 2)) * (seqVal altW0W2Seq - wordVal suf) := by
      simp only [adjTokRes, tokRes, seqVal_altW0W2Seq]
      rw [show blockPos u u.length = p from rfl, hd_split, show BlockTok.A.blocks = [2] from rfl,
        wordVal_append ([1] ++ _), hlen, show p + 3 = (p + 2) + 1 by omega, pow_succ, pow_add]
      field_simp; nlinarith [β_sq, β_cube]
    have hval_lt : seqVal altW0W2Seq < wordVal suf := by
      rw [wordVal_eq_seqVal_padZero]
      exact seqVal_lt_of_seqLt altW0W2Seq_zero_or_one hS01 altW0W2Seq_no_one_one
        altW0W2Seq_inf_zero_zero (seqLt_altW0W2_of_after_A hlb hsubmin)
    have hneg : adjTokRes d u .A < 0 := by rw [hadj]; nlinarith
    exact ⟨hneg.le, ⟨fun h => absurd h hneg.ne, fun h => absurd rfl h.1⟩⟩
  · simp [adjTokRes]
  · rw [ht] at hd_split hsubmin
    have hlen : (([1] : List ℤ) ++ (u ++ [0]).flatMap wBlock).length = p + 2 := by
      simp [p, blockPos_def, List.flatMap_append, wBlock_zero]; omega
    have hadj : adjTokRes d u .C = (1 / β ^ (p + 2)) * (wordVal suf - seqVal altW2W0TailSeq) := by
      simp only [adjTokRes, tokRes, seqVal_altW2W0TailSeq]
      rw [show blockPos u u.length = p from rfl, hd_split, show BlockTok.C.blocks = [0] from rfl,
        wordVal_append ([1] ++ _), hlen, pow_add]
      field_simp; nlinarith [β_sq]
    have hval_lt : wordVal suf < seqVal altW2W0TailSeq := by
      rw [wordVal_eq_seqVal_padZero]
      exact seqVal_lt_of_seqLt hS01 altW2W0TailSeq_zero_or_one hS11 (padZero_inf_zero_zero suf)
        (seqLt_altW2W0Tail_of_after_C hlb hsubmin)
    have hneg : adjTokRes d u .C < 0 := by rw [hadj]; nlinarith
    exact ⟨hneg.le, ⟨fun h => absurd h hneg.ne, fun h => absurd rfl h.2⟩⟩
  · simp [adjTokRes]
  · simp [adjTokRes]

/-! ### Equality characterization: `∀ t ∈ ts, t ≠ .A ∧ t ≠ .C ↔ padZero d ≺ altW2W0Seq` -/

private lemma flatMap_wBlock_decodeToks_replicate_B (k : ℕ) :
    (decodeToks (List.replicate k .B)).flatMap wBlock = repeatWord [0, 1, 0, 0] k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, show decodeToks (.B :: List.replicate k .B) =
        [2, 0] ++ decodeToks (List.replicate k .B) from rfl, List.flatMap_append, ih]
    rfl

private lemma seqLt_prepend_B_rep_right (k : ℕ) (suf : List ℤ)
    (hlt : seqLt altW2W0TailSeq (padZero suf)) :
    seqLt altW2W0TailSeq (padZero (repeatWord [0, 1, 0, 0] k ++ suf)) := by
  induction k with
  | zero => simpa [repeatWord_zero] using hlt
  | succ k ih =>
    rw [repeatWord_succ, List.append_assoc]
    refine seqLt_prepend_padZero_right (fun i hi => by simp at hi; interval_cases i <;> rfl) ?_
    rw [show ([0, 1, 0, 0] : List ℤ).length = 4 from rfl, shift_four_altW2W0TailSeq]; exact ih

private lemma seqLt_altW2W0Seq_of_no_AC {ts : List BlockTok} {lb : Fin 3} (hlb : lb = 0 ∨ lb = 2)
    (hno : ∀ t ∈ ts, t ≠ .A ∧ t ≠ .C) :
    seqLt (padZero ([1] ++ ((decodeToks ts).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb]))))
      altW2W0Seq := by
  have htail : seqLt (padZero ((decodeToks ts).flatMap wBlock ++
      (wBlock lb ++ [blockEndDigit lb]))) altW2W0TailSeq := by
    induction ts with
    | nil =>
      rcases hlb with rfl | rfl
      · exact ⟨1, fun j hj => by interval_cases j; rfl, by decide⟩
      · exact ⟨5, fun j hj => by interval_cases j <;> rfl, by decide⟩
    | cons t rest ih =>
      have ht := hno t (by simp)
      cases t with
      | A => exact absurd rfl ht.1
      | C => exact absurd rfl ht.2
      | D | E => exact ⟨1, fun j hj => by interval_cases j; rfl, by change (0 : ℤ) < 1; decide⟩
      | B =>
        rw [show (decodeToks (.B :: rest)).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb]) =
            [0, 1, 0, 0] ++
              ((decodeToks rest).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])) by
          simp [decodeToks, BlockTok.blocks, wBlock_zero, wBlock_two]]
        refine seqLt_prepend_padZero_left (fun i hi => by simp at hi; interval_cases i <;> rfl) ?_
        rw [show ([0, 1, 0, 0] : List ℤ).length = 4 from rfl, shift_four_altW2W0TailSeq]
        exact ih fun x hx => hno x (by simp [hx])
  refine seqLt_prepend_padZero_left
    (fun i hi => by simp only [List.length_singleton, Nat.lt_one_iff] at hi; subst hi; rfl) ?_
  rw [show ([1] : List ℤ).length = 1 from rfl, shift_one_altW2W0Seq]; exact htail

private lemma split_before_A (ts₁ : List BlockTok)
    (hmin : ∀ ts', decodeToks ts' = decodeToks ts₁ ++ [2] → ts₁.length + 1 ≤ ts'.length) :
    ∃ pre : List BlockTok, ∃ k : ℕ, ts₁ = pre ++ List.replicate k .B ∧
      (pre = [] ∨ ∃ hne : pre ≠ [],
        pre.getLast hne = .A ∨ pre.getLast hne = .D ∨ pre.getLast hne = .E) := by
  induction ts₁ using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl, Or.inl rfl⟩
  | append_singleton init t ih =>
    cases t with
    | A => exact ⟨init ++ [.A], 0, by simp, Or.inr ⟨by simp, Or.inl (by simp)⟩⟩
    | D => exact ⟨init ++ [.D], 0, by simp, Or.inr ⟨by simp, Or.inr (Or.inl (by simp))⟩⟩
    | E => exact ⟨init ++ [.E], 0, by simp, Or.inr ⟨by simp, Or.inr (Or.inr (by simp))⟩⟩
    | C =>
      have h := hmin (init ++ [.D]) (by simp [decodeToks, BlockTok.blocks, List.append_assoc])
      simp at h
    | B =>
      have hmin' : ∀ ts', decodeToks ts' = decodeToks init ++ [2] →
          init.length + 1 ≤ ts'.length := fun ts' hdec' => by
        have h := hmin (ts' ++ [.D]) (by
          rw [decodeToks_append, decodeToks_append, hdec']
          simp [decodeToks, BlockTok.blocks, List.append_assoc])
        simp at h; omega
      obtain ⟨pre, k, hpre, hlast⟩ := ih hmin'
      exact ⟨pre, k + 1, by rw [hpre, List.replicate_succ', List.append_assoc], hlast⟩

private lemma not_seqLt_altW2W0Seq_of_mem_A {bs : List (Fin 3)} (hbs : ValidBlocks bs)
    (hM : HasPropertyM (blockWord bs)) {ts : List BlockTok} (hdec : decodeToks ts = bs.dropLast)
    (hmin : ∀ ts', decodeToks ts' = bs.dropLast → ts.length ≤ ts'.length)
    (hA : .A ∈ ts) : ¬seqLt (padZero (blockWord bs)) altW2W0Seq := by
  obtain ⟨i, hi, hti⟩ := List.getElem_of_mem hA
  set d := blockWord bs; set lb := bs.getLast hbs.1
  have hlb : lb = 0 ∨ lb = 2 := validBlocks_last_zero_or_two hbs
  set ts₁ := ts.take i; set ts₂ := ts.drop (i + 1)
  have hts_eq : ts = ts₁ ++ [.A] ++ ts₂ := by
    rw [← hti, List.append_assoc, List.singleton_append, List.cons_getElem_drop_succ,
      List.take_append_drop]
  have hmin₁ : ∀ ts', decodeToks ts' = decodeToks ts₁ ++ [2] → ts₁.length + 1 ≤ ts'.length := by
    intro ts' hdec'
    have h := hmin (ts' ++ ts₂) (by
      rw [← hdec, hts_eq, decodeToks_append, decodeToks_append, decodeToks_append,
        show decodeToks [.A] = [2] by simp [decodeToks, BlockTok.blocks], ← hdec'])
    rw [hts_eq] at h; simp at h; omega
  have hmin₂ : ∀ ts', decodeToks ts' = [2] ++ decodeToks ts₂ → ts₂.length + 1 ≤ ts'.length := by
    intro ts' hdec'
    have h := hmin (ts₁ ++ ts') (by
      rw [← hdec, hts_eq, decodeToks_append, decodeToks_append, decodeToks_append,
        show decodeToks [.A] = [2] by simp [decodeToks, BlockTok.blocks], List.append_assoc,
        ← hdec'])
    rw [hts_eq] at h; simp at h; omega
  obtain ⟨pre, k, hpre_eq, hpre_last⟩ := split_before_A ts₁ hmin₁
  set suf : List ℤ := (decodeToks ts₂).flatMap wBlock ++ (wBlock lb ++ [blockEndDigit lb])
  have htail_gt : seqLt altW2W0Seq
      (padZero ([1] ++ (repeatWord [0, 1, 0, 0] k ++ ([0, 1] ++ suf)))) := by
    have h01 : seqLt altW2W0TailSeq (padZero ([0, 1] ++ suf)) := by
      refine seqLt_prepend_padZero_right (fun j hj => by simp at hj; interval_cases j <;> rfl) ?_
      rw [show ([0, 1] : List ℤ).length = 2 from rfl, shift_two_altW2W0TailSeq]
      exact seqLt_altW0W2_of_after_A hlb hmin₂
    refine seqLt_prepend_padZero_right
      (fun j hj => by simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj; rfl) ?_
    rw [show ([1] : List ℤ).length = 1 from rfl, shift_one_altW2W0Seq]
    exact seqLt_prepend_B_rep_right k ([0, 1] ++ suf) h01
  have hd_eq : d = [1] ++ (decodeToks pre).flatMap wBlock ++
      (repeatWord [0, 1, 0, 0] k ++ ([0, 1] ++ suf)) := by
    have hbs_eq : bs = decodeToks pre ++ decodeToks (List.replicate k .B) ++ [2] ++
        decodeToks ts₂ ++ [lb] := by
      calc bs = bs.dropLast ++ [lb] := (List.dropLast_append_getLast hbs.1).symm
        _ = decodeToks (pre ++ List.replicate k .B ++ [.A] ++ ts₂) ++ [lb] := by
          rw [← hpre_eq, ← hts_eq, hdec]
        _ = _ := by simp [decodeToks, BlockTok.blocks, List.append_assoc]
    simp only [d, blockWord_def, getLastD_eq_getLast hbs.1 0]
    rw [show bs.flatMap wBlock = (decodeToks pre).flatMap wBlock ++
        repeatWord [0, 1, 0, 0] k ++ [0, 1] ++ (decodeToks ts₂).flatMap wBlock ++ wBlock lb by
      conv_lhs => rw [hbs_eq]
      simp [List.flatMap_append, flatMap_wBlock_decodeToks_replicate_B, wBlock_two,
        List.append_assoc]]
    simp [suf, List.append_assoc]; rfl
  set pos := ((decodeToks pre).flatMap wBlock).length
  have hshift : shift pos (padZero d) =
      padZero ([1] ++ (repeatWord [0, 1, 0, 0] k ++ ([0, 1] ++ suf))) := by
    rcases hpre_last with rfl | ⟨hne, hlast⟩
    · simp only [pos, decodeToks, List.flatMap_nil, List.length_nil, shift_zero]
      rw [hd_eq]; simp [decodeToks]
    · have hend1 : ∃ w : List ℤ, (decodeToks pre).flatMap wBlock = w ++ [1] := by
        rw [(List.dropLast_append_getLast hne).symm, decodeToks_append, List.flatMap_append]
        rcases hlast with h | h | h <;> rw [h]
        · exact ⟨(decodeToks pre.dropLast).flatMap wBlock ++ [0], by
            simp [decodeToks, BlockTok.blocks, wBlock_two]⟩
        · exact ⟨(decodeToks pre.dropLast).flatMap wBlock ++ [0, 0, 0], by
            simp [decodeToks, BlockTok.blocks, wBlock_zero, wBlock_two]⟩
        · exact ⟨(decodeToks pre.dropLast).flatMap wBlock ++ [0, 0], by
            simp [decodeToks, BlockTok.blocks, wBlock_one]⟩
      obtain ⟨w, hw⟩ := hend1
      have hpos : pos = ([1] ++ w).length := by dsimp only [pos]; rw [hw]; simp
      rw [hd_eq, hw, show [1] ++ (w ++ [1]) ++ (repeatWord [0, 1, 0, 0] k ++ ([0, 1] ++ suf)) =
          ([1] ++ w) ++ ([1] ++ (repeatWord [0, 1, 0, 0] k ++ ([0, 1] ++ suf))) by
            simp [List.append_assoc], hpos, shift_padZero_append]
  have hlt_d : seqLt altW2W0Seq (padZero d) := by
    rcases (hM.2 pos).1 with heq | hlt_shift
    · rw [← heq, hshift]; exact htail_gt
    · exact seqLt_trans (hshift ▸ htail_gt) hlt_shift
  exact seqLt_asymm hlt_d

/-! ### Lemma 3.4: Core word inequality and frequency bound -/

/-- Lemma 3.4 (`freq_func_bdd_lem`, core inequality): for every `d ∈ ℳ` with `𝔫(d) = 1`,
`β v(Ξ(d)) + 5 K_d ≤ 0`. -/
theorem freq_bound_word_ineq {d : List ℤ} (hd : HasPropertyM d) (hn : nCount d = 1) :
    β * wordVal (XiWord d) + 5 * KConst d ≤ 0 := by
  rcases hd.1 with rfl | ⟨bs, hbs, rfl⟩
  · rw [nCount_one_zero] at hn; omega
  · obtain ⟨ts, hdec, hmin⟩ := exists_min_toks bs.dropLast
    have hcnt : ts.count .A = ts.count .C := by
      have h1 := nCount_blockWord hbs
      rw [hn, ← hdec, count_decodeToks_two, count_decodeToks_zero] at h1; omega
    rw [freq_comb_eq_five_mul_sum_blockRes hbs, ← hdec,
      sum_blockRes_eq_sum_adjTokRes (blockWord bs), hcnt, sub_self, zero_mul, add_zero]
    have hle : ∑ i ∈ Finset.range ts.length,
        adjTokRes (blockWord bs) (decodeToks (ts.take i)) (ts.getD i .E) ≤ 0 :=
      Finset.sum_nonpos fun i hi =>
        (adjTokRes_neg_of_A_or_C hbs hdec hmin (Finset.mem_range.mp hi)).1
    linarith

/-- Lemma 3.4 (`freq_func_bdd_lem`, equality characterization): for `d ∈ ℳ` with `𝔫(d) = 1`,
`β v(Ξ(d)) + 5 K_d = 0` if and only if `d ≺ 1 (w_2 w_0)^∞`. -/
theorem freq_bound_word_eq_iff {d : List ℤ} (hd : HasPropertyM d) (hn : nCount d = 1) :
    β * wordVal (XiWord d) + 5 * KConst d = 0 ↔ seqLt (padZero d) altW2W0Seq := by
  rcases hd.1 with rfl | ⟨bs, hbs, rfl⟩
  · rw [nCount_one_zero] at hn; omega
  · obtain ⟨ts, hdec, hmin⟩ := exists_min_toks bs.dropLast
    have hcnt : ts.count .A = ts.count .C := by
      have h1 := nCount_blockWord hbs
      rw [hn, ← hdec, count_decodeToks_two, count_decodeToks_zero] at h1; omega
    rw [freq_comb_eq_five_mul_sum_blockRes hbs, ← hdec,
      sum_blockRes_eq_sum_adjTokRes (blockWord bs), hcnt, sub_self, zero_mul, add_zero, mul_eq_zero]
    simp only [OfNat.ofNat_ne_zero, false_or]
    rw [Finset.sum_eq_zero_iff_of_nonpos fun i hi =>
      (adjTokRes_neg_of_A_or_C hbs hdec hmin (Finset.mem_range.mp hi)).1]
    have hall : (∀ i ∈ Finset.range ts.length,
        adjTokRes (blockWord bs) (decodeToks (ts.take i)) (ts.getD i .E) = 0) ↔
        ∀ t ∈ ts, t ≠ .A ∧ t ≠ .C := by
      refine ⟨fun h t ht => ?_, fun h i hi => ?_⟩
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
        have := (adjTokRes_neg_of_A_or_C hbs hdec hmin hi).2.mp (h i (Finset.mem_range.mpr hi))
        rwa [getD_of_lt _ _ hi] at this
      · have hlt := Finset.mem_range.mp hi
        exact (adjTokRes_neg_of_A_or_C hbs hdec hmin hlt).2.mpr
          (by rw [getD_of_lt _ _ hlt]; exact h _ (List.getElem_mem hlt))
    rw [hall]; constructor
    · intro hno
      rw [show blockWord bs = [1] ++ ((decodeToks ts).flatMap wBlock ++
          (wBlock (bs.getLast hbs.1) ++ [blockEndDigit (bs.getLast hbs.1)])) by
        simp only [blockWord_def, getLastD_eq_getLast hbs.1 0]
        rw [show bs.flatMap wBlock = (decodeToks ts).flatMap wBlock ++ wBlock (bs.getLast hbs.1) by
          conv_lhs => rw [← List.dropLast_append_getLast hbs.1, ← hdec]
          simp [List.flatMap_append]]; simp [List.append_assoc]]
      exact seqLt_altW2W0Seq_of_no_AC (validBlocks_last_zero_or_two hbs) hno
    · intro hlt; by_contra hnot; push Not at hnot; obtain ⟨t, ht, hAC⟩ := hnot
      have hA : .A ∈ ts := by
        by_cases h1 : t = .A
        · rwa [← h1]
        · exact List.count_pos_iff.mp (hcnt ▸ List.count_pos_iff.mpr ((hAC h1) ▸ ht))
      exact not_seqLt_altW2W0Seq_of_mem_A hbs hd hdec hmin hA hlt

/-- Lemma 3.4 (`freq_func_bdd_lem`, frequency bound): for `d ∈ ℳ` with `𝔫(d) = 1`,
`1 + K_d / (β v(Ξ(d))) ≤ 4 / 5`. -/
theorem freq_formula_le_four_fifths {d : List ℤ} (hd : HasPropertyM d) (hn : nCount d = 1) :
    1 + KConst d / (β * wordVal (XiWord d)) ≤ 4 / 5 := by
  have hden : 0 < β * wordVal (XiWord d) := mul_pos β_pos (wordVal_XiWord_pos hd.1)
  have hdiv : KConst d / (β * wordVal (XiWord d)) ≤ -(1 / 5) := by
    rw [div_le_iff₀ hden]; linarith [freq_bound_word_ineq hd hn]
  linarith

/-- Lemma 3.4 (`freq_func_bdd_lem`, frequency equality characterization): for `d ∈ ℳ` with
`𝔫(d) = 1`, `1 + K_d / (β v(Ξ(d))) = 4 / 5 ↔ d ≺ 1 (w_2 w_0)^∞`. -/
theorem freq_formula_eq_four_fifths_iff {d : List ℤ} (hd : HasPropertyM d) (hn : nCount d = 1) :
    1 + KConst d / (β * wordVal (XiWord d)) = 4 / 5 ↔ seqLt (padZero d) altW2W0Seq := by
  have hden : 0 < β * wordVal (XiWord d) := mul_pos β_pos (wordVal_XiWord_pos hd.1)
  rw [← freq_bound_word_eq_iff hd hn]; constructor
  · intro h; have hd' : KConst d / (β * wordVal (XiWord d)) = -(1 / 5) := by linarith
    rw [div_eq_iff hden.ne'] at hd'; linarith
  · intro h; have hd' : KConst d / (β * wordVal (XiWord d)) = -(1 / 5) := by
      rw [div_eq_iff hden.ne']; linarith
    linarith

/-! ### Witness family `d^n = 1 (w_2 w_0)^n 001` and threshold comparison (line 1306) -/

/-- The witness word family `d^n = 1 (w_2 w_0)^n 001` (Subsection 3.3, line 1306). -/
def witnessWord (n : ℕ) : List ℤ :=
  blockWord (List.flatten (List.replicate n [2, 0]) ++ [0])

private lemma validBlocks_witness (n : ℕ) :
    ValidBlocks (List.flatten (List.replicate n ([2, 0] : List (Fin 3))) ++ [0]) := by
  refine ⟨by simp, by rw [List.getLast_append_singleton]; decide, fun hlen => ?_⟩
  cases n with | zero => simp at hlen | succ n => simp [List.replicate_succ]

private lemma witnessWord_eq (n : ℕ) :
    witnessWord n = [1] ++ repeatWord [0, 1, 0, 0] n ++ [0, 0, 1] := by
  have hfl : (List.flatten (List.replicate n ([2, 0] : List (Fin 3)))).flatMap wBlock =
      repeatWord [0, 1, 0, 0] n := by
    induction n with
    | zero => rfl
    | succ n ih => simp [List.replicate_succ, wBlock_zero, wBlock_two, repeatWord_succ, ih]
  rw [witnessWord, blockWord_def, getLastD_eq_getLast (by simp) 0, List.getLast_append_singleton,
    List.flatMap_append, hfl]
  simp [wBlock_zero, blockEndDigit_zero, List.append_assoc]

private lemma negWord_phiWord_witnessWord (n : ℕ) :
    negWord (phiWord (witnessWord n)) = [0] ++ repeatWord [0, 0, 0, 1] n ++ [0, 1, 0] := by
  have hfl : (List.flatten (List.replicate n ([2, 0] : List (Fin 3)))).flatMap
      (fun i => wBlock (dualBlock i)) = repeatWord [0, 0, 0, 1] n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.flatMap_append, ih]; rfl
  rw [witnessWord, phiWord_blockWord (validBlocks_witness n), phiBlocks_def, negWord_negWord,
    getLastD_eq_getLast (by simp) 0, List.getLast_append_singleton, List.flatMap_append, hfl]
  simp [dualBlock_zero, wBlock_two, blockEndDigit_two, List.append_assoc]

private lemma repeatWord_length (u : List ℤ) (n : ℕ) :
    (repeatWord u n).length = n * u.length := by
  induction n with
  | zero => simp [repeatWord_zero]
  | succ n ih => simp [repeatWord_succ, ih]; ring

private lemma getD_repeatWord (u : List ℤ) (n k : ℕ) (hk : k < n * u.length) :
    (repeatWord u n).getD k 0 = u.getD (k % u.length) 0 := by
  induction n generalizing k with
  | zero => simp at hk
  | succ n ih =>
    rw [repeatWord_succ]
    by_cases hku : k < u.length
    · rw [getD_append_left _ _ _ hku, Nat.mod_eq_of_lt hku]
    · have hle : u.length ≤ k := Nat.le_of_not_lt hku
      have hlt : k - u.length < n * u.length := by rw [Nat.succ_mul] at hk; omega
      rw [getD_append_right _ _ _ hle, ih (k - u.length) hlt,
        show k = (k - u.length) + u.length by omega, Nat.add_mod_right, Nat.add_sub_cancel]

private lemma padZero_witnessWord_apply (n k : ℕ) :
    padZero (witnessWord n) k =
      if k = 0 then 1
      else if k < 4 * n + 1 then (if (k - 1) % 4 = 1 then 1 else 0)
      else if k = 4 * n + 3 then 1
      else 0 := by
  rw [witnessWord_eq, padZero_apply]
  have hlen1 : (([1] : List ℤ) ++ repeatWord [0, 1, 0, 0] n).length = 4 * n + 1 := by
    simp [repeatWord_length]; ring
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k < 4 * n + 1
    · rw [getD_append_left _ _ _ (by omega), getD_append_right [1] _ _ (by simp; omega),
        List.length_singleton, getD_repeatWord [0, 1, 0, 0] n (k - 1) (by simp; omega)]
      simp only [hk0, hk1, ↓reduceIte, List.length_cons, List.length_nil]
      have hmod : (k - 1) % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases h : (k - 1) % 4 <;> rfl
    · rw [getD_append_right _ _ _ (by omega), hlen1]; simp only [hk0, hk1, ↓reduceIte]
      by_cases hk2 : k < 4 * n + 4
      · have hsub : k - (4 * n + 1) < 3 := by omega
        interval_cases h : k - (4 * n + 1)
        · rw [ite_eq_right (by omega)]; rfl
        · rw [ite_eq_right (by omega)]; rfl
        · rw [ite_eq_left (by omega)]; rfl
      · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]; rfl

private lemma padZero_witnessWord_eq_altW2W0Seq {n k : ℕ} (hk : k < 4 * n + 1) :
    padZero (witnessWord n) k = altW2W0Seq k := by
  rw [padZero_witnessWord_apply]
  cases k with
  | zero => rfl
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, hk, Nat.add_sub_cancel, altW2W0Seq_succ,
      altW2W0TailSeq]

private lemma padZero_negPhi_witnessWord_apply (n k : ℕ) :
    padZero (negWord (phiWord (witnessWord n))) k =
      if k = 0 then 0
      else if k < 4 * n + 1 then (if (k - 1) % 4 = 3 then 1 else 0)
      else if k = 4 * n + 2 then 1
      else 0 := by
  rw [negWord_phiWord_witnessWord, padZero_apply]
  have hlen1 : (([0] : List ℤ) ++ repeatWord [0, 0, 0, 1] n).length = 4 * n + 1 := by
    simp [repeatWord_length]; ring
  by_cases hk0 : k = 0
  · subst hk0; simp
  · by_cases hk1 : k < 4 * n + 1
    · rw [getD_append_left _ _ _ (by omega), getD_append_right [0] _ _ (by simp; omega),
        List.length_singleton, getD_repeatWord [0, 0, 0, 1] n (k - 1) (by simp; omega)]
      simp only [hk0, hk1, ↓reduceIte, List.length_cons, List.length_nil]
      have hmod : (k - 1) % 4 < 4 := Nat.mod_lt _ (by omega)
      interval_cases h : (k - 1) % 4 <;> rfl
    · rw [getD_append_right _ _ _ (by omega), hlen1]; simp only [hk0, hk1, ↓reduceIte]
      by_cases hk2 : k < 4 * n + 4
      · have hsub : k - (4 * n + 1) < 3 := by omega
        interval_cases h : k - (4 * n + 1)
        · rw [ite_eq_right (by omega)]; rfl
        · rw [ite_eq_left (by omega)]; rfl
        · rw [ite_eq_right (by omega)]; rfl
      · rw [ite_eq_right (by omega), List.getD_eq_getElem?_getD,
          List.getElem?_eq_none (by simp; omega)]; rfl

/-- Every witness word `d^n` (`n ≥ 1`) satisfies Property `M`. -/
theorem hasPropertyM_witnessWord {n : ℕ} (hn : 1 ≤ n) : HasPropertyM (witnessWord n) := by
  have hd0 : padZero (witnessWord n) 0 = 1 := by simp [padZero_witnessWord_apply]
  have hd1 : padZero (witnessWord n) 1 = 0 := by
    rw [padZero_witnessWord_apply]; simp [show 1 < 4 * n + 1 by omega]
  have hd2 : padZero (witnessWord n) 2 = 1 := by
    rw [padZero_witnessWord_apply]; simp [show 2 < 4 * n + 1 by omega]
  refine ⟨Or.inr ⟨_, validBlocks_witness n, rfl⟩, fun j => ⟨?_, ?_⟩⟩
  · by_cases hj0 : j = 0
    · rw [hj0, shift_zero]; exact seqLe_refl _
    · by_cases hj_val : padZero (witnessWord n) j = 1
      · right
        have hj_cases : (j < 4 * n + 1 ∧ (j - 1) % 4 = 1) ∨ j = 4 * n + 3 := by
          rw [padZero_witnessWord_apply] at hj_val
          split_ifs at hj_val with h1 h2 h3 <;> simp_all
        have hj1 : padZero (witnessWord n) (j + 1) = 0 := by
          rw [padZero_witnessWord_apply]
          rcases hj_cases with ⟨hlt, hmod⟩ | rfl
          · simp [show j + 1 < 4 * n + 1 by omega, show j % 4 ≠ 1 by omega]
          · simp [show ¬(4 * n + 3 + 1 < 4 * n + 1) by omega]
        have hj2 : padZero (witnessWord n) (j + 2) = 0 := by
          rw [padZero_witnessWord_apply]
          rcases hj_cases with ⟨hlt, hmod⟩ | rfl
          · simp [show j + 2 < 4 * n + 1 by omega, show (j + 1) % 4 ≠ 1 by omega]
          · simp [show ¬(4 * n + 3 + 2 < 4 * n + 1) by omega]
        refine ⟨2, fun i hi => ?_, by
          simp only [shift_apply]; rw [show 2 + j = j + 2 by omega, hj2, hd2]; decide⟩
        interval_cases i
        · simp only [shift_apply, Nat.zero_add, hj_val, hd0]
        · simp only [shift_apply, show 1 + j = j + 1 by omega, hj1, hd1]
      · right
        have hj_zero : padZero (witnessWord n) j = 0 := by
          rw [padZero_witnessWord_apply] at hj_val ⊢
          split_ifs at hj_val ⊢ <;> simp_all
        exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), by
          simp only [shift_apply, Nat.zero_add, hj_zero, hd0]; decide⟩
  · by_cases hj_val : padZero (negWord (phiWord (witnessWord n))) j = 1
    · right
      by_cases hj_4n : j = 4 * n
      · subst hj_4n
        have he_ge3 : ∀ k ≥ 3, padZero (negWord (phiWord (witnessWord n))) (k + 4 * n) = 0 := by
          intro k hk; rw [padZero_negPhi_witnessWord_apply]
          simp [show ¬(k + 4 * n < 4 * n + 1) by omega, show k + 4 * n ≠ 4 * n + 2 by omega]
        by_cases hn1 : n = 1
        · subst hn1
          refine ⟨7, fun i hi => ?_, by
            simp only [shift_apply, he_ge3 7 (by omega)]; rw [padZero_witnessWord_apply]; norm_num⟩
          interval_cases i <;>
            simp [shift_apply, padZero_negPhi_witnessWord_apply, padZero_witnessWord_apply]
        · refine ⟨6, fun i hi => ?_, by
            simp only [shift_apply, he_ge3 6 (by omega)]
            rw [padZero_witnessWord_apply]; simp [show 6 < 4 * n + 1 by omega]⟩
          interval_cases i
          · simp [shift_apply, padZero_negPhi_witnessWord_apply, padZero_witnessWord_apply,
              show 4 * n ≠ 0 by omega, show (4 * n - 1) % 4 = 3 by omega]
          · simp [shift_apply, padZero_negPhi_witnessWord_apply, padZero_witnessWord_apply,
              show 1 < 4 * n + 1 by omega, show 1 + 4 * n ≠ 4 * n + 2 by omega]
          · simp [shift_apply, padZero_negPhi_witnessWord_apply, padZero_witnessWord_apply,
              show 2 < 4 * n + 1 by omega, show 2 + 4 * n = 4 * n + 2 by omega]
          · simp [shift_apply, he_ge3 3 (by omega), padZero_witnessWord_apply,
              show 3 < 4 * n + 1 by omega]
          · simp [shift_apply, he_ge3 4 (by omega), padZero_witnessWord_apply,
              show 4 < 4 * n + 1 by omega]
          · simp [shift_apply, he_ge3 5 (by omega), padZero_witnessWord_apply,
              show 5 < 4 * n + 1 by omega]
      · have hj_cases : (1 ≤ j ∧ j < 4 * n + 1 ∧ (j - 1) % 4 = 3) ∨ j = 4 * n + 2 := by
          rw [padZero_negPhi_witnessWord_apply] at hj_val
          split_ifs at hj_val with h1 h2 h3 <;> simp_all; omega
        have hj1 : padZero (negWord (phiWord (witnessWord n))) (j + 1) = 0 := by
          rw [padZero_negPhi_witnessWord_apply]
          rcases hj_cases with ⟨_, hlt, hmod⟩ | rfl
          · simp [show j + 1 < 4 * n + 1 by omega, show j % 4 ≠ 3 by omega]
          · simp [show ¬(4 * n + 2 + 1 < 4 * n + 1) by omega]
        have hj2 : padZero (negWord (phiWord (witnessWord n))) (j + 2) = 0 := by
          rw [padZero_negPhi_witnessWord_apply]
          rcases hj_cases with ⟨_, hlt, hmod⟩ | rfl
          · simp [show j + 2 < 4 * n + 1 by omega, show (j + 1) % 4 ≠ 3 by omega]
          · simp [show ¬(4 * n + 2 + 2 < 4 * n + 1) by omega]
        refine ⟨2, fun i hi => ?_, by
          simp only [shift_apply]; rw [show 2 + j = j + 2 by omega, hj2, hd2]; decide⟩
        interval_cases i
        · simp only [shift_apply, Nat.zero_add, hj_val, hd0]
        · simp only [shift_apply, show 1 + j = j + 1 by omega, hj1, hd1]
    · right
      have hj_zero : padZero (negWord (phiWord (witnessWord n))) j = 0 := by
        rw [padZero_negPhi_witnessWord_apply] at hj_val ⊢
        split_ifs at hj_val ⊢ <;> simp_all
      exact ⟨0, fun _ h => absurd h (Nat.not_lt_zero _), by
        simp only [shift_apply, Nat.zero_add, hj_zero, hd0]; decide⟩

/-- Every witness word `d^n` (`n ≥ 1`) belongs to `ℳ_U`. -/
theorem isUnexceptionalM_witnessWord {n : ℕ} (hn : 1 ≤ n) :
    IsUnexceptionalM (witnessWord n) := by
  have hlen : (witnessWord n).length = 4 * n + 4 := by
    rw [witnessWord_eq]; simp [repeatWord_length]; ring
  exact ⟨hasPropertyM_witnessWord hn,
    fun h => by rw [h] at hlen; simp at hlen,
    fun h => by rw [h] at hlen; simp at hlen; omega⟩

/-- Every witness word `d^n` satisfies `d^n ≺ 1 (w_2 w_0)^∞`. -/
theorem seqLt_witnessWord_altW2W0Seq (n : ℕ) :
    seqLt (padZero (witnessWord n)) altW2W0Seq := by
  refine ⟨4 * n + 2, fun j hj => ?_, ?_⟩
  · by_cases hj1 : j < 4 * n + 1
    · exact padZero_witnessWord_eq_altW2W0Seq hj1
    · rw [show j = 4 * n + 1 by omega, padZero_witnessWord_apply, altW2W0Seq_succ, altW2W0TailSeq]
      simp [show (4 * n) % 4 = 0 by omega]
  · rw [padZero_witnessWord_apply, altW2W0Seq_succ, altW2W0TailSeq]
    simp [show (4 * n + 1) % 4 = 1 by omega]

/-- Exact valuation of the witness word `d^n = 1 (w_2 w_0)^n 001`. -/
theorem wordVal_witnessWord (n : ℕ) :
    wordVal (witnessWord n) = 2 * β / (β + 2) - 2 / ((β + 2) * β ^ (4 * n + 3)) := by
  rw [witnessWord_eq, wordVal_append ([1] ++ _), wordVal_append [1], wordVal_singleton,
    wordVal_repeat_0c00 1 n,
    show (([1] : List ℤ) ++ repeatWord [0, 1, 0, 0] n).length = 4 * n + 1 by
      simp [repeatWord_length]; ring,
    show wordVal [0, 0, 1] = 1 / β ^ 3 by simp [wordVal_def, Finset.sum_range_succ]]
  simp only [List.length_singleton, pow_one, Int.cast_one, one_mul]
  have hβ := β_ne_zero; have hβ2 : β ^ 2 + 1 ≠ 0 := by positivity [β_pos]
  have hβp : β + 2 ≠ 0 := by linarith [β_pos]
  have hβ4n : β ^ (4 * n) ≠ 0 := pow_ne_zero _ hβ
  rw [pow_add, pow_add]; field_simp
  rw [β_pow_four, β_cube, β_sq]; ring_nf; rw [β_cube, β_sq]; ring_nf

/-- Strict upper bound `v(d^n) < 2 β / (β + 2)`. -/
theorem wordVal_witnessWord_lt (n : ℕ) : wordVal (witnessWord n) < 2 * β / (β + 2) := by
  rw [wordVal_witnessWord]
  have hpos : 0 < 2 / ((β + 2) * β ^ (4 * n + 3)) :=
    div_pos two_pos (mul_pos (by linarith [β_pos]) (pow_pos β_pos _))
  linarith

/-- Valuation convergence `v(d^n) → 2 β / (β + 2)` as `n → ∞`. -/
theorem tendsto_wordVal_witnessWord :
    Tendsto (fun n => wordVal (witnessWord n)) atTop (𝓝 (2 * β / (β + 2))) := by
  simp_rw [wordVal_witnessWord]
  have h0 : Tendsto (fun n : ℕ => 2 / ((β + 2) * β ^ (4 * n + 3))) atTop (𝓝 0) := by
    have hpow : Tendsto (fun n : ℕ => (1 / β ^ 4) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity [β_pos])
        (by rw [div_lt_one (pow_pos β_pos 4)]; exact one_lt_pow₀ one_lt_β (by decide))
    have hmul := hpow.const_mul (2 / ((β + 2) * β ^ 3)); rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    have hβ := β_ne_zero; have hβp : β + 2 ≠ 0 := by linarith [β_pos]
    rw [one_div_pow, ← pow_mul, pow_add]; field_simp
  simpa using tendsto_const_nhds.sub h0

/-- Reciprocal valuation convergence `1 / v(d^n) → 1 / 2 + 1 / β` as `n → ∞`. -/
theorem tendsto_inv_wordVal_witnessWord :
    Tendsto (fun n => 1 / wordVal (witnessWord n)) atTop (𝓝 (1 / 2 + 1 / β)) := by
  rw [← inv_seqVal_altW2W0Seq]
  exact tendsto_const_nhds.div tendsto_wordVal_witnessWord
    (div_ne_zero (mul_ne_zero two_ne_zero β_ne_zero) (by linarith [β_pos]))

/-- Threshold separation (below): every `d ∈ ℳ` with `d ≺ 1 (w_2 w_0)^∞` is separated from the
threshold `1 / 2 + 1 / β` by some witness word `d^n` (`n ≥ 1`). -/
theorem exists_witnessWord_of_seqLt {d : List ℤ} (hd : HasPropertyM d)
    (hlt : seqLt (padZero d) altW2W0Seq) :
    ∃ n ≥ 1, seqLt (padZero d) (padZero (witnessWord n)) ∧
      wordVal d < wordVal (witnessWord n) ∧
      1 / 2 + 1 / β < 1 / wordVal (witnessWord n) ∧
      1 / wordVal (witnessWord n) < 1 / wordVal d := by
  rcases hlt with ⟨k, hpre, hlt_k⟩
  have hlt_w : seqLt (padZero d) (padZero (witnessWord (k + 1))) :=
    ⟨k, fun j hj => by rw [padZero_witnessWord_eq_altW2W0Seq (by omega)]; exact hpre j hj,
      by rw [padZero_witnessWord_eq_altW2W0Seq (by omega)]; exact hlt_k⟩
  obtain ⟨hd01, hd11, hd_ge⟩ := admWord_props hd.1
  obtain ⟨hw01, _, hw_ge⟩ := admWord_props (hasPropertyM_witnessWord (n := k + 1) (by omega)).1
  have hv_lt : wordVal d < wordVal (witnessWord (k + 1)) := by
    rw [wordVal_eq_seqVal_padZero, wordVal_eq_seqVal_padZero]
    exact seqVal_lt_of_seqLt hd01 hw01 hd11 (padZero_inf_zero_zero d) hlt_w
  refine ⟨k + 1, by omega, hlt_w, hv_lt, ?_,
    one_div_lt_one_div_of_lt (lt_of_lt_of_le inv_β_pos hd_ge) hv_lt⟩
  rw [← inv_seqVal_altW2W0Seq]
  exact one_div_lt_one_div_of_lt (lt_of_lt_of_le inv_β_pos hw_ge) (wordVal_witnessWord_lt (k + 1))

/-- Threshold separation (above): every `d ∈ ℳ` with `¬(d ≺ 1 (w_2 w_0)^∞)` satisfies
`2 β / (β + 2) < v(d)` and `1 / v(d) < 1 / 2 + 1 / β`. -/
theorem threshold_gt_of_not_seqLt {d : List ℤ} (hd : HasPropertyM d)
    (hge : ¬seqLt (padZero d) altW2W0Seq) :
    2 * β / (β + 2) < wordVal d ∧ 1 / wordVal d < 1 / 2 + 1 / β := by
  have hgt : seqLt altW2W0Seq (padZero d) := by
    rcases seqLt_trichotomy (padZero d) altW2W0Seq with h | heq | h
    · exact absurd h hge
    · exfalso; have h1 := congrFun heq (4 * d.length + 2)
      rw [padZero_getD_eq_zero (by omega), altW2W0Seq_succ, altW2W0TailSeq] at h1
      simp [show (4 * d.length + 1) % 4 = 1 by omega] at h1
    · exact h
  obtain ⟨hd01, _, _⟩ := admWord_props hd.1
  have hv_gt : 2 * β / (β + 2) < wordVal d := by
    rw [← seqVal_altW2W0Seq, wordVal_eq_seqVal_padZero]
    exact seqVal_lt_of_seqLt altW2W0Seq_zero_or_one hd01 altW2W0Seq_no_one_one
      altW2W0Seq_inf_zero_zero hgt
  exact ⟨hv_gt, by
    rw [← inv_seqVal_altW2W0Seq]
    exact one_div_lt_one_div_of_lt (div_pos (mul_pos two_pos β_pos) (by linarith [β_pos])) hv_gt⟩

end Papers.arxiv_2301_08623
