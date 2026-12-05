module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aditya Mittal, Karthik Mittal, "Determining
   Smallest Path Size of Multiplication Transducers Without a Restricted Digit Set",
   arXiv:2306.14904, https://arxiv.org/abs/2306.14904. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14904.Defs
public import Mathlib.Data.Set.Card
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith

/-!
# Shortest Closed Loops of Multiplication Transducers (Section 3)

This module proves the main results of Section 3 of Aditya Mittal and Karthik Mittal,
*"Determining Smallest Path Size of Multiplication Transducers Without a Restricted Digit Set"*
(`arXiv:2306.14904`):

* Sharp repaired **Conjecture 1** (`main.tex:254-260`): for `b ≥ 2` and `m ≥ b`, the recursive
  carry path `c₀ = 0`, `c₁ = ⌊m / b⌋`, `c_{i+1} = ⌊c_i / b⌋` is a simple closed loop achieving
  minimum length and is the unique pointwise-minimal simple closed loop starting and ending at `0`.
  (For `2 ≤ m < b`, we also establish the exact shortest nonzero-carry loop `[0, 1, 0]` of
  length `3`.)
* Sharp repaired **Theorem 1** (`main.tex:266-282`): for `b ≥ 2` and `m ≥ b`, the canonical
  pointwise-minimal closed loop is uniquely realized by read value `r = [1]_b = 1` and emits write
  value `w = m` (with digit list `Nat.digits b m`).
* Sharp repaired **Corollary 1** (`main.tex:315-326`): for `b ≥ 2` and `m ≥ b`, the minimum
  closed-loop carry-path length is `Nat.log b m + 2` (correcting the paper's algebraic inversion
  slip `⌊m^{1/b}⌋ + 2`, refuted in `Counterexamples.lean`, which also establishes the real
  logarithm equality `Nat.log b m + 2 = ⌊Real.log m / Real.log b⌋₊ + 2`).
* Full **Corollary 2** (`main.tex:329-342`): for all `n ≥ 3` and `b ≥ 2`, the multipliers `m ≥ 2`
  whose shortest closed loop in `T_{m, b}` has length `n + 1` form the exact interval
  `[b ^ (n - 1), b ^ n - 1]`, with cardinality `b ^ (n - 1) * (b - 1)`.
-/

public section

namespace Papers.arxiv_2306_14904

namespace MulTransducer

variable {b : ℕ}

private lemma runCarry_replicate_zero_val (T : MulTransducer b) :
    ∀ (k : ℕ) (c : Fin T.multiplier),
      (T.runCarry c (List.replicate k ⟨0, T.hb⟩)).val = c.val / b ^ k
  | 0, c => by simp
  | k + 1, c => by
    rw [List.replicate_succ, runCarry_cons, runCarry_replicate_zero_val T k,
      val_nextCarry, zero_mul, zero_add, Nat.div_div_eq_div_mul, pow_succ']

private lemma carryPath_replicate_zero_getElem (T : MulTransducer b) :
    ∀ (k : ℕ) (c : Fin T.multiplier) (i : ℕ)
      (hi : i < (T.carryPath c (List.replicate k ⟨0, T.hb⟩)).length),
      ((T.carryPath c (List.replicate k ⟨0, T.hb⟩))[i]'hi).val = c.val / b ^ i
  | 0, c, 0, _ => by simp
  | 0, _, i + 1, hi => by simp at hi
  | k + 1, c, 0, _ => by simp [List.replicate_succ]
  | k + 1, c, i + 1, hi => by
    have hi' : i < (T.carryPath (T.nextCarry c ⟨0, T.hb⟩)
        (List.replicate k ⟨0, T.hb⟩)).length := by
      simp only [List.replicate_succ, carryPath_cons, List.length_cons] at hi
      omega
    have hstep :
        (T.carryPath c (List.replicate (k + 1) ⟨0, T.hb⟩))[i + 1]'hi =
        (T.carryPath (T.nextCarry c ⟨0, T.hb⟩) (List.replicate k ⟨0, T.hb⟩))[i]'hi' := by
      simp [List.replicate_succ]
    rw [hstep, carryPath_replicate_zero_getElem T k (T.nextCarry c ⟨0, T.hb⟩) i hi',
      val_nextCarry, zero_mul, zero_add, Nat.div_div_eq_div_mul, pow_succ']

/-- The `i`-th carry state of the canonical path equals `canonicalCarry T.multiplier b i`. -/
public theorem carryPath_canonicalReadDigits_getElem (T : MulTransducer b) (hb : 2 ≤ b)
    (i : ℕ) (hi : i < (T.carryPath T.zeroState (T.canonicalReadDigits hb)).length) :
    ((T.carryPath T.zeroState (T.canonicalReadDigits hb))[i]'hi).val =
      canonicalCarry T.multiplier b i := by
  cases i with
  | zero =>
    simp [T.canonicalReadDigits_eq hb]
  | succ j =>
    have hj : j < (T.carryPath (T.nextCarry T.zeroState ⟨1, by omega⟩)
        (List.replicate (Nat.log b T.multiplier) ⟨0, T.hb⟩)).length := by
      simp only [length_carryPath, length_canonicalReadDigits, List.length_replicate] at hi ⊢
      omega
    have hstep :
        (T.carryPath T.zeroState (T.canonicalReadDigits hb))[j + 1]'hi =
        (T.carryPath (T.nextCarry T.zeroState ⟨1, by omega⟩)
          (List.replicate (Nat.log b T.multiplier) ⟨0, T.hb⟩))[j]'hj := by
      simp [T.canonicalReadDigits_eq hb]
    rw [hstep, carryPath_replicate_zero_getElem T (Nat.log b T.multiplier) _ j hj,
      val_nextCarry, val_zeroState, one_mul, add_zero, Nat.div_div_eq_div_mul,
      ← pow_succ', canonicalCarry_succ]

/-- The canonical input `canonicalReadDigits` returns the transducer to carry state `0`. -/
public theorem runCarry_canonicalReadDigits (T : MulTransducer b) (hb : 2 ≤ b) :
    T.runCarry T.zeroState (T.canonicalReadDigits hb) = T.zeroState := by
  apply Fin.ext
  rw [T.canonicalReadDigits_eq hb, runCarry_cons, runCarry_replicate_zero_val, val_nextCarry,
    val_zeroState, one_mul, add_zero, Nat.div_div_eq_div_mul, ← pow_succ']
  exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by omega) T.multiplier)

private lemma ofDigits_replicate_zero (b k : ℕ) :
    Nat.ofDigits b (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, Nat.ofDigits_cons, ih]
    simp

/-- The canonical read digit sequence represents the integer `r = [1]_b = 1`. -/
public theorem ofDigits_canonicalReadDigits (T : MulTransducer b) (hb : 2 ≤ b) :
    Nat.ofDigits b ((T.canonicalReadDigits hb).map Fin.val) = 1 := by
  rw [T.canonicalReadDigits_eq hb, List.map_cons, Nat.ofDigits_cons, List.map_replicate,
    ofDigits_replicate_zero]
  simp

/-- The write digits emitted on `canonicalReadDigits` represent `w = T.multiplier`. -/
public theorem ofDigits_writeDigits_canonicalReadDigits (T : MulTransducer b) (hb : 2 ≤ b) :
    Nat.ofDigits b ((T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val) =
      T.multiplier := by
  rw [T.ofDigits_writeDigits_eq_mul (T.runCarry_canonicalReadDigits hb),
    T.ofDigits_canonicalReadDigits hb, mul_one]

private lemma writeDigits_replicate_zero_getElem (T : MulTransducer b) :
    ∀ (k : ℕ) (c : Fin T.multiplier) (i : ℕ)
      (hi : i < (T.writeDigits c (List.replicate k ⟨0, T.hb⟩)).length),
      ((T.writeDigits c (List.replicate k ⟨0, T.hb⟩))[i]'hi).val = (c.val / b ^ i) % b
  | 0, _, _, hi => by simp at hi
  | k + 1, c, 0, _ => by
    simp [List.replicate_succ]
  | k + 1, c, i + 1, hi => by
    have hi' : i < (T.writeDigits (T.nextCarry c ⟨0, T.hb⟩)
        (List.replicate k ⟨0, T.hb⟩)).length := by
      simp only [List.replicate_succ, writeDigits_cons, List.length_cons] at hi
      omega
    have hstep :
        (T.writeDigits c (List.replicate (k + 1) ⟨0, T.hb⟩))[i + 1]'hi =
        (T.writeDigits (T.nextCarry c ⟨0, T.hb⟩) (List.replicate k ⟨0, T.hb⟩))[i]'hi' := by
      simp [List.replicate_succ]
    rw [hstep, writeDigits_replicate_zero_getElem T k (T.nextCarry c ⟨0, T.hb⟩) i hi',
      val_nextCarry, zero_mul, zero_add, Nat.div_div_eq_div_mul, pow_succ']

/-- The write digits emitted by `T_{m, b}` on `canonicalReadDigits` are exactly the base-`b`
digits `Nat.digits b T.multiplier`. -/
public theorem writeDigits_canonicalReadDigits_eq_digits (T : MulTransducer b) (hb : 2 ≤ b) :
    (T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val =
      Nat.digits b T.multiplier := by
  have h1 : 1 < b := by omega
  have hm0 : T.multiplier ≠ 0 := Nat.ne_of_gt T.hm
  have hlt : ∀ d ∈ (T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val, d < b := by
    intro d hd
    rcases List.mem_map.1 hd with ⟨w, _, rfl⟩
    exact w.isLt
  have hlast : ∀ hne : (T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val ≠ [],
      ((T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val).getLast hne ≠ 0 := by
    intro hne
    rw [List.getLast_eq_getElem]
    have hlen : ((T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val).length =
        Nat.log b T.multiplier + 1 := by
      simp
    have hidx : Nat.log b T.multiplier <
        (T.writeDigits T.zeroState (T.canonicalReadDigits hb)).length := by
      simp
    have hget : ((T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val)[
        ((T.writeDigits T.zeroState (T.canonicalReadDigits hb)).map Fin.val).length - 1] =
        ((T.writeDigits T.zeroState (T.canonicalReadDigits hb))[Nat.log b T.multiplier]'hidx).val
        := by
      simp [hlen]
    rw [hget]
    by_cases hlog0 : Nat.log b T.multiplier = 0
    · have hmlt : T.multiplier < b := by
        have := Nat.lt_pow_succ_log_self h1 T.multiplier
        simpa [hlog0] using this
      have hget0 :
          ((T.writeDigits T.zeroState (T.canonicalReadDigits hb))[Nat.log b T.multiplier]'hidx).val
            = (T.writeDigit T.zeroState ⟨1, by omega⟩).val := by
        simp [T.canonicalReadDigits_eq hb, hlog0]
      rw [hget0, val_writeDigit, val_zeroState, one_mul, add_zero, Nat.mod_eq_of_lt hmlt]
      exact hm0
    · obtain ⟨k, hk_eq⟩ := Nat.exists_eq_succ_of_ne_zero hlog0
      have hk : k < (T.writeDigits (T.nextCarry T.zeroState ⟨1, by omega⟩)
          (List.replicate (Nat.log b T.multiplier) ⟨0, T.hb⟩)).length := by
        simp [hk_eq]
      have hstep :
          (T.writeDigits T.zeroState (T.canonicalReadDigits hb))[Nat.log b T.multiplier]'hidx =
          (T.writeDigits (T.nextCarry T.zeroState ⟨1, by omega⟩)
            (List.replicate (Nat.log b T.multiplier) ⟨0, T.hb⟩))[k]'hk := by
        simp [T.canonicalReadDigits_eq hb, hk_eq]
      rw [hstep, writeDigits_replicate_zero_getElem T (Nat.log b T.multiplier) _ k hk,
        val_nextCarry, val_zeroState, one_mul, add_zero, Nat.div_div_eq_div_mul, ← pow_succ',
        ← Nat.succ_eq_add_one, ← hk_eq]
      have hpow_le : b ^ Nat.log b T.multiplier ≤ T.multiplier := Nat.pow_log_le_self b hm0
      have hpow_gt : T.multiplier < b ^ (Nat.log b T.multiplier + 1) :=
        Nat.lt_pow_succ_log_self h1 T.multiplier
      have hq_pos : 0 < T.multiplier / b ^ Nat.log b T.multiplier :=
        Nat.div_pos hpow_le (Nat.pow_pos T.hb)
      have hq_lt : T.multiplier / b ^ Nat.log b T.multiplier < b := by
        rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos T.hb), ← pow_succ']
        exact hpow_gt
      rw [Nat.mod_eq_of_lt hq_lt]
      exact Nat.ne_of_gt hq_pos
  have hdig := Nat.digits_ofDigits b h1 _ hlt hlast
  rw [T.ofDigits_writeDigits_canonicalReadDigits hb] at hdig
  exact hdig.symm

/-- `canonicalReadDigits` is always a valid nonzero-read closed loop (`IsNonzeroReadLoop`)
for every `b ≥ 2` and `m ≥ 1`. -/
public theorem isNonzeroReadLoop_canonicalReadDigits (T : MulTransducer b) (hb : 2 ≤ b) :
    T.IsNonzeroReadLoop (T.canonicalReadDigits hb) := by
  rw [T.isNonzeroReadLoop_iff]
  refine ⟨T.runCarry_canonicalReadDigits hb, ⟨1, by omega⟩, ?_, one_ne_zero⟩
  rw [T.canonicalReadDigits_eq hb]
  exact List.mem_cons_self ..

private lemma canonicalCarry_pos_of_le_log {b m i : ℕ} (hb : 2 ≤ b) (hm : m ≠ 0)
    (hi1 : 1 ≤ i) (hil : i ≤ Nat.log b m) :
    0 < canonicalCarry m b i := by
  cases i with
  | zero => omega
  | succ j =>
    rw [canonicalCarry_succ]
    have hpow : b ^ (j + 1) ≤ b ^ Nat.log b m := Nat.pow_le_pow_right (by omega) hil
    have hle : b ^ (j + 1) ≤ m := le_trans hpow (Nat.pow_log_le_self b hm)
    exact Nat.div_pos hle (Nat.pow_pos (by omega))

private lemma canonicalCarry_strictAnti_step {b m i : ℕ} (hb : 2 ≤ b) (hm : m ≠ 0)
    (hi1 : 1 ≤ i) (hil : i ≤ Nat.log b m) :
    canonicalCarry m b (i + 1) < canonicalCarry m b i := by
  cases i with
  | zero => omega
  | succ j =>
    rw [canonicalCarry_add_two]
    have hpos : 0 < canonicalCarry m b (j + 1) := canonicalCarry_pos_of_le_log hb hm hi1 hil
    exact Nat.div_lt_self hpos (by omega)

private lemma canonicalCarry_strictAnti {b m i j : ℕ} (hb : 2 ≤ b) (hm : m ≠ 0)
    (hi1 : 1 ≤ i) (hij : i < j) (hjl : j ≤ Nat.log b m + 1) :
    canonicalCarry m b j < canonicalCarry m b i := by
  induction j with
  | zero => omega
  | succ k ih =>
    by_cases heq : i = k
    · subst heq
      exact canonicalCarry_strictAnti_step hb hm hi1 (by omega)
    · have hik : i < k := by omega
      exact lt_trans (canonicalCarry_strictAnti_step hb hm (by omega) (by omega))
        (ih hik (by omega))

/-- For `b ≥ 2` and `T.multiplier ≥ b`, the canonical carry path is a valid simple closed loop
(`IsClosedLoop`) starting and ending at `0`. -/
public theorem isClosedLoop_canonicalCarryPath (T : MulTransducer b) (hb : 2 ≤ b)
    (hbm : b ≤ T.multiplier) :
    T.IsClosedLoop (T.carryPath T.zeroState (T.canonicalReadDigits hb)) := by
  have hm0 : T.multiplier ≠ 0 := Nat.ne_of_gt T.hm
  have hlog_pos : 1 ≤ Nat.log b T.multiplier := Nat.log_pos (by omega) hbm
  rw [T.isClosedLoop_iff, T.isClosedWalk_iff]
  refine ⟨⟨T.head?_carryPath _ _, ?_, T.isChain_carryPath _ _, ?_⟩, ?_⟩
  · rw [T.getLast?_carryPath, T.runCarry_canonicalReadDigits hb]
  · have h1 : 1 < (T.carryPath T.zeroState (T.canonicalReadDigits hb)).length := by
      simp
    refine ⟨(T.carryPath T.zeroState (T.canonicalReadDigits hb))[1]'h1,
      List.getElem_mem h1, ?_⟩
    intro heq
    have hval := congrArg Fin.val heq
    rw [T.carryPath_canonicalReadDigits_getElem hb 1 h1, val_zeroState, canonicalCarry_one] at hval
    have hpos : 0 < T.multiplier / b := Nat.div_pos hbm T.hb
    omega
  · rw [List.nodup_iff_injective_getElem]
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    have hlen : (T.carryPath T.zeroState (T.canonicalReadDigits hb)).dropLast.length =
        Nat.log b T.multiplier + 1 := by
      simp
    have hi_le : i ≤ Nat.log b T.multiplier := by omega
    have hj_le : j ≤ Nat.log b T.multiplier := by omega
    have hi' : i < (T.carryPath T.zeroState (T.canonicalReadDigits hb)).length := by
      simp only [length_carryPath, length_canonicalReadDigits]
      omega
    have hj' : j < (T.carryPath T.zeroState (T.canonicalReadDigits hb)).length := by
      simp only [length_carryPath, length_canonicalReadDigits]
      omega
    have hval : canonicalCarry T.multiplier b i = canonicalCarry T.multiplier b j := by
      have h1 := congrArg Fin.val heq
      dsimp only at h1
      rw [List.getElem_dropLast, List.getElem_dropLast,
        T.carryPath_canonicalReadDigits_getElem hb i hi',
        T.carryPath_canonicalReadDigits_getElem hb j hj'] at h1
      exact h1
    apply Fin.ext
    change i = j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · cases i with
      | zero =>
        rw [canonicalCarry_zero] at hval
        have hpos := canonicalCarry_pos_of_le_log hb hm0 (by omega) hj_le
        omega
      | succ i' =>
        have hlt' := canonicalCarry_strictAnti hb hm0 (by omega) hlt (by omega)
        omega
    · cases j with
      | zero =>
        rw [canonicalCarry_zero] at hval
        have hpos := canonicalCarry_pos_of_le_log hb hm0 (by omega) hi_le
        omega
      | succ j' =>
        have hlt' := canonicalCarry_strictAnti hb hm0 (by omega) hgt (by omega)
        omega

private lemma ofDigits_pos_of_exists_ne_zero {b : ℕ} (hb : 0 < b) :
    ∀ {rs : List (Fin b)}, (∃ r ∈ rs, r.val ≠ 0) → 0 < Nat.ofDigits b (rs.map Fin.val)
  | [], ⟨_, h, _⟩ => by cases h
  | r :: rs, ⟨x, hx, hx0⟩ => by
    rw [List.map_cons, Nat.ofDigits_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · omega
    · have hpos := ofDigits_pos_of_exists_ne_zero hb ⟨x, hx', hx0⟩
      have hmul : 0 < b * Nat.ofDigits b (rs.map Fin.val) := Nat.mul_pos hb hpos
      omega

/-- Every nonzero-read closed loop in `T_{m, b}` (`b ≥ 2`) has carry-path length at least
`Nat.log b T.multiplier + 2`. -/
public theorem log_add_two_le_length_of_isNonzeroReadLoop (T : MulTransducer b) (hb : 2 ≤ b)
    {rs : List (Fin b)} (hloop : T.IsNonzeroReadLoop rs) :
    Nat.log b T.multiplier + 2 ≤ rs.length + 1 := by
  have hr_pos : 1 ≤ Nat.ofDigits b (rs.map Fin.val) :=
    ofDigits_pos_of_exists_ne_zero T.hb hloop.exists_ne_zero
  have hm_le : T.multiplier ≤ Nat.ofDigits b ((T.writeDigits T.zeroState rs).map Fin.val) := by
    rw [T.ofDigits_writeDigits_eq_mul hloop.runCarry_eq]
    exact Nat.le_mul_of_pos_right T.multiplier hr_pos
  have hw_lt : Nat.ofDigits b ((T.writeDigits T.zeroState rs).map Fin.val) < b ^ rs.length := by
    have hlen : ((T.writeDigits T.zeroState rs).map Fin.val).length = rs.length := by simp
    rw [← hlen]
    apply Nat.ofDigits_lt_base_pow_length (by omega)
    intro d hd
    rcases List.mem_map.1 hd with ⟨w, _, rfl⟩
    exact w.isLt
  have hlt : T.multiplier < b ^ rs.length := lt_of_le_of_lt hm_le hw_lt
  have hlog : Nat.log b T.multiplier < rs.length := Nat.log_lt_of_lt_pow (Nat.ne_of_gt T.hm) hlt
  omega

private lemma carryPath_all_zero_of_all_read_zero (T : MulTransducer b) :
    ∀ {rs : List (Fin b)}, (∀ r ∈ rs, r.val = 0) →
      ∀ c ∈ T.carryPath T.zeroState rs, c = T.zeroState
  | [], _, c, hc => by
    simp only [carryPath_nil, List.mem_singleton] at hc
    exact hc
  | r :: rs, hzero, c, hc => by
    have hr0 : r.val = 0 := hzero r (List.mem_cons_self ..)
    have hnext : T.nextCarry T.zeroState r = T.zeroState := by
      apply Fin.ext
      simp [hr0]
    rw [carryPath_cons, hnext, List.mem_cons] at hc
    rcases hc with rfl | hc'
    · rfl
    · exact carryPath_all_zero_of_all_read_zero T
        (fun x hx => hzero x (List.mem_cons_of_mem _ hx)) c hc'

/-- Every nontrivial closed walk (`IsClosedWalk`) starting and ending at `0` in `T_{m, b}` (`b ≥ 2`)
is realized by a nonzero-read closed loop and has length at least `Nat.log b T.multiplier + 2`. -/
public theorem log_add_two_le_length_of_isClosedWalk (T : MulTransducer b) (hb : 2 ≤ b)
    {cs : List (Fin T.multiplier)} (hwalk : T.IsClosedWalk cs) :
    Nat.log b T.multiplier + 2 ≤ cs.length := by
  rcases (T.isChain_iff_exists_carryPath T.zeroState cs).1
      ⟨hwalk.head?_eq, hwalk.isChain⟩ with ⟨rs, rfl⟩
  have hrc : T.runCarry T.zeroState rs = T.zeroState := by
    have hlast := hwalk.getLast?_eq
    rw [T.getLast?_carryPath, Option.some.injEq] at hlast
    exact hlast
  have hne : ∃ r ∈ rs, r.val ≠ 0 := by
    by_contra hall
    push Not at hall
    rcases hwalk.exists_ne_zero with ⟨c, hc, hc0⟩
    exact hc0 (carryPath_all_zero_of_all_read_zero T hall c hc)
  have hle := T.log_add_two_le_length_of_isNonzeroReadLoop hb
    ((T.isNonzeroReadLoop_iff rs).2 ⟨hrc, hne⟩)
  simpa using hle

/-- Every nontrivial closed walk (`IsClosedWalk`) has at least 3 carry states (start `0`, at least
one nonzero intermediate carry, and end `0`). -/
public theorem three_le_length_of_isClosedWalk (T : MulTransducer b)
    {cs : List (Fin T.multiplier)} (hwalk : T.IsClosedWalk cs) :
    3 ≤ cs.length := by
  rcases (T.isClosedWalk_iff cs).1 hwalk with ⟨hhead, hlast, _, ⟨c, hc, hc0⟩⟩
  match cs with
  | [] => simp at hhead
  | [x] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.mem_singleton] at hc
    exact absurd (hc.trans hhead) hc0
  | [x, y] =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, Option.some.injEq] at hlast
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact absurd hhead hc0
    · exact absurd hlast hc0
  | _ :: _ :: _ :: _ =>
    simp only [List.length_cons]
    omega

private lemma isChain_take {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} (n : ℕ), l.IsChain R → (l.take n).IsChain R
  | [], _, _ => by simp
  | _, 0, _ => by simp
  | [a], _ + 1, _ => by simp
  | a :: b :: t, 1, _ => by simp
  | a :: b :: t, n + 2, h => by
    rw [List.isChain_cons_cons] at h
    simp only [List.take_succ_cons, List.isChain_cons_cons]
    exact ⟨h.1, isChain_take (n + 1) h.2⟩

private lemma isChain_drop {α : Type*} {R : α → α → Prop} :
    ∀ {l : List α} (n : ℕ), l.IsChain R → (l.drop n).IsChain R
  | [], _, _ => by simp
  | l, 0, h => h
  | _ :: t, n + 1, h => by
    simp only [List.drop_succ_cons]
    exact isChain_drop n (List.IsChain.tail h)

private lemma isChain_append_of_adj {α : Type*} {R : α → α → Prop} {l₁ l₂ : List α}
    (h₁ : l₁.IsChain R) (h₂ : l₂.IsChain R)
    (hbridge : ∀ x ∈ l₁.getLast?, ∀ y ∈ l₂.head?, R x y) :
    (l₁ ++ l₂).IsChain R := by
  induction l₁ with
  | nil => simpa using h₂
  | cons a t ih =>
    cases t with
    | nil =>
      cases l₂ with
      | nil => simp
      | cons b t₂ =>
        rw [List.singleton_append, List.isChain_cons_cons]
        exact ⟨hbridge a (by simp) b (by simp), h₂⟩
    | cons b t₁ =>
      rw [List.isChain_cons_cons] at h₁
      rw [List.cons_append, List.cons_append, List.isChain_cons_cons]
      refine ⟨h₁.1, ih h₁.2 ?_⟩
      intro x hx y hy
      exact hbridge x (by simpa using hx) y hy

/-- Every minimum-length nontrivial closed walk starting and ending at `0` is automatically a
simple closed loop (`IsClosedLoop`, i.e., `cs.dropLast.Nodup`). -/
public theorem isClosedLoop_of_min_isClosedWalk (T : MulTransducer b)
    {cs : List (Fin T.multiplier)} (hwalk : T.IsClosedWalk cs)
    (hmin : ∀ cs', T.IsClosedWalk cs' → cs.length ≤ cs'.length) :
    T.IsClosedLoop cs := by
  rw [T.isClosedLoop_iff]
  refine ⟨hwalk, ?_⟩
  by_contra hnot
  rw [List.nodup_iff_injective_getElem] at hnot
  have hex : ∃ (i j : ℕ) (_ : i < j) (hj : j < cs.dropLast.length),
      cs.dropLast[i]'(by omega) = cs.dropLast[j]'hj := by
    by_contra hno
    push Not at hno
    apply hnot
    intro ⟨i, hi⟩ ⟨j, hj⟩ heq
    apply Fin.ext
    change i = j
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact absurd heq (hno i j hlt hj)
    · rfl
    · exact absurd heq.symm (hno j i hgt hi)
  rcases hex with ⟨i, j, hij, hj_drop, hdup⟩
  have hlen3 : 3 ≤ cs.length := T.three_le_length_of_isClosedWalk hwalk
  have hj_lt : j + 1 < cs.length := by
    rw [List.length_dropLast] at hj_drop
    omega
  have hi_lt : i < cs.length := by omega
  have hj_lt' : j < cs.length := by omega
  have hdup_cs : cs[i]'hi_lt = cs[j]'hj_lt' := by
    simpa only [List.getElem_dropLast] using hdup
  have hcs0 : cs[0]'(by omega) = T.zeroState := by
    have := hwalk.head?_eq
    rw [List.head?_eq_some_iff] at this
    rcases this with ⟨t, hcs⟩
    simp [hcs]
  have hcsLast : cs[cs.length - 1]'(by omega) = T.zeroState := by
    have := hwalk.getLast?_eq
    rw [List.getLast?_eq_some_getLast (by intro h; simp [h] at hlen3), Option.some.injEq,
      List.getLast_eq_getElem] at this
    exact this
  by_cases hci : cs[i]'hi_lt = T.zeroState
  · have hcj : cs[j]'hj_lt' = T.zeroState := hdup_cs.symm.trans hci
    have hj_pos : 0 < j := by omega
    let cs₁ : List (Fin T.multiplier) := cs.take (j + 1)
    let cs₂ : List (Fin T.multiplier) := cs.drop j
    have hcs₁_len : cs₁.length = j + 1 := List.length_take_of_le (by omega)
    have hcs₂_len : cs₂.length = cs.length - j := List.length_drop
    have hcs₁_head : cs₁.head? = some T.zeroState := by
      have hne : cs₁ ≠ [] := by intro h; simp [h] at hcs₁_len
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), List.getElem_take, hcs0]
    have hcs₁_last : cs₁.getLast? = some T.zeroState := by
      have hne : cs₁ ≠ [] := by intro h; simp [h] at hcs₁_len
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      congr 1
      have hidx : cs₁.length - 1 = j := by omega
      simp only [cs₁, hidx, List.getElem_take]
      exact hcj
    have hcs₂_head : cs₂.head? = some T.zeroState := by
      have hne : cs₂ ≠ [] := by intro h; simp [h] at hcs₂_len; omega
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      simp only [cs₂, List.getElem_drop, add_zero]
      exact congrArg some hcj
    have hcs₂_last : cs₂.getLast? = some T.zeroState := by
      have hne : cs₂ ≠ [] := by intro h; simp [h] at hcs₂_len; omega
      rw [List.getLast?_eq_some_getLast hne, List.getLast_eq_getElem]
      congr 1
      have hidx : j + (cs₂.length - 1) = cs.length - 1 := by omega
      simp only [cs₂, List.getElem_drop, hidx]
      exact hcsLast
    rcases hwalk.exists_ne_zero with ⟨c, hc, hc0⟩
    rw [List.mem_iff_getElem] at hc
    rcases hc with ⟨idx, hidx, rfl⟩
    by_cases hle : idx < j + 1
    · have hmem₁ : cs[idx]'hidx ∈ cs₁ := by
        rw [List.mem_iff_getElem]
        exact ⟨idx, by omega, by simp [cs₁]⟩
      have hw₁ : T.IsClosedWalk cs₁ :=
        (T.isClosedWalk_iff cs₁).2
          ⟨hcs₁_head, hcs₁_last, isChain_take (j + 1) hwalk.isChain, ⟨_, hmem₁, hc0⟩⟩
      have := hmin cs₁ hw₁
      omega
    · have hmem₂ : cs[idx]'hidx ∈ cs₂ := by
        rw [List.mem_iff_getElem]
        refine ⟨idx - j, by omega, ?_⟩
        have heq_idx : j + (idx - j) = idx := by omega
        simp [cs₂, heq_idx]
      have hw₂ : T.IsClosedWalk cs₂ :=
        (T.isClosedWalk_iff cs₂).2
          ⟨hcs₂_head, hcs₂_last, isChain_drop j hwalk.isChain, ⟨_, hmem₂, hc0⟩⟩
      have := hmin cs₂ hw₂
      omega
  · let cs' : List (Fin T.multiplier) := cs.take (i + 1) ++ cs.drop (j + 1)
    have htake_len : (cs.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
    have hdrop_len : (cs.drop (j + 1)).length = cs.length - (j + 1) := List.length_drop
    have htake_ne : cs.take (i + 1) ≠ [] := by intro h; simp [h] at htake_len
    have hdrop_ne : cs.drop (j + 1) ≠ [] := by intro h; simp [h] at hdrop_len; omega
    have hcs'_head : cs'.head? = some T.zeroState := by
      rw [List.head?_append_of_ne_nil _ htake_ne, List.head?_eq_getElem?,
        List.getElem?_eq_getElem (by omega), List.getElem_take, hcs0]
    have hcs'_last : cs'.getLast? = some T.zeroState := by
      rw [List.getLast?_append_of_ne_nil _ hdrop_ne, List.getLast?_eq_some_getLast hdrop_ne,
        List.getLast_eq_getElem]
      congr 1
      have hidx : (j + 1) + ((cs.drop (j + 1)).length - 1) = cs.length - 1 := by omega
      simp only [List.getElem_drop, hidx]
      exact hcsLast
    have hbridge : ∀ x ∈ (cs.take (i + 1)).getLast?, ∀ y ∈ (cs.drop (j + 1)).head?,
        T.toDigraph.Adj x y := by
      intro x hx y hy
      rw [List.getLast?_eq_some_getLast htake_ne, Option.mem_some_iff] at hx
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega), Option.mem_some_iff] at hy
      have hx' : x = cs[i]'hi_lt := by
        rw [← hx, List.getLast_eq_getElem]
        simp only [List.getElem_take, htake_len, Nat.add_sub_cancel]
      have hy' : y = cs[j + 1]'hj_lt := by
        rw [← hy]
        simp
      rw [hx', hy', hdup_cs]
      exact List.isChain_iff_getElem.1 hwalk.isChain j (by omega)
    have hmem' : cs[i]'hi_lt ∈ cs' := by
      apply List.mem_append_left
      rw [List.mem_iff_getElem]
      exact ⟨i, by omega, by simp⟩
    have hw' : T.IsClosedWalk cs' :=
      (T.isClosedWalk_iff cs').2
        ⟨hcs'_head, hcs'_last,
          isChain_append_of_adj (isChain_take (i + 1) hwalk.isChain)
            (isChain_drop (j + 1) hwalk.isChain) hbridge,
          ⟨cs[i]'hi_lt, hmem', hci⟩⟩
    have hlen' : cs'.length = (i + 1) + (cs.length - (j + 1)) := by
      simp [cs', htake_len, hdrop_len]
    have := hmin cs' hw'
    omega

/-- Pointwise monotonicity of `nextCarry` with respect to the carry state and read digit. -/
public theorem val_nextCarry_mono (T : MulTransducer b) {c₁ c₂ : Fin T.multiplier} {r₁ r₂ : Fin b}
    (hc : c₁.val ≤ c₂.val) (hr : r₁.val ≤ r₂.val) :
    (T.nextCarry c₁ r₁).val ≤ (T.nextCarry c₂ r₂).val := by
  simp only [val_nextCarry]
  exact Nat.div_le_div_right (by nlinarith)

/-- Every simple closed loop (`IsClosedLoop`) starting and ending at `0` in `T_{m, b}` satisfies
the pointwise lower bound `canonicalCarry T.multiplier b i ≤ cs[i]` at every index `i`. -/
public theorem canonicalCarry_le_of_isClosedLoop (T : MulTransducer b)
    {cs : List (Fin T.multiplier)} (hloop : T.IsClosedLoop cs) :
    ∀ (i : ℕ) (hi : i < cs.length), canonicalCarry T.multiplier b i ≤ (cs[i]'hi).val := by
  have hlen3 : 3 ≤ cs.length := T.three_le_length_of_isClosedWalk hloop.toWalk
  rcases (T.isChain_iff_exists_carryPath T.zeroState cs).1
      ⟨hloop.toWalk.head?_eq, hloop.toWalk.isChain⟩ with ⟨rs, rfl⟩
  have hrs_ne : rs ≠ [] := by
    intro h
    simp [h] at hlen3
  cases rs with
  | nil => exact absurd rfl hrs_ne
  | cons r₀ rs' =>
    have hr₀_pos : 1 ≤ r₀.val := by
      by_contra h0
      have hr₀0 : r₀.val = 0 := by omega
      have hnext0 : T.nextCarry T.zeroState r₀ = T.zeroState := by
        apply Fin.ext
        simp [hr₀0]
      have hnodup := hloop.dropLast_nodup
      rw [carryPath_cons, hnext0] at hnodup
      have hlen_rs' : 1 ≤ rs'.length := by
        simp only [length_carryPath, List.length_cons] at hlen3
        omega
      cases rs' with
      | nil => simp at hlen_rs'
      | cons r₁ rs'' =>
        have hne_tail : T.carryPath (T.nextCarry T.zeroState r₁) rs'' ≠ [] := by
          intro h
          have := congrArg List.length h
          simp at this
        simp only [carryPath_cons, List.dropLast_cons_cons,
          List.dropLast_cons_of_ne_nil hne_tail, List.nodup_cons, List.mem_cons, true_or,
          not_true_eq_false, false_and] at hnodup
    intro i hi
    induction i with
    | zero => simp
    | succ j ih =>
      cases j with
      | zero =>
        simp only [carryPath_cons, List.getElem_cons_succ]
        have hstep : (T.carryPath (T.nextCarry T.zeroState r₀) rs')[0]'(by simp) =
            T.nextCarry T.zeroState r₀ := by
          cases rs' <;> simp
        rw [hstep, canonicalCarry_one, val_nextCarry, val_zeroState, add_zero]
        exact Nat.div_le_div_right (Nat.le_mul_of_pos_left T.multiplier hr₀_pos)
      | succ k =>
        have hk_lt : k + 1 < (T.carryPath T.zeroState (r₀ :: rs')).length := by omega
        have hih := ih hk_lt
        have hadj : T.toDigraph.Adj
            ((T.carryPath T.zeroState (r₀ :: rs'))[k + 1]'hk_lt)
            ((T.carryPath T.zeroState (r₀ :: rs'))[k + 2]'hi) :=
          List.isChain_iff_getElem.1 (T.isChain_carryPath T.zeroState (r₀ :: rs')) (k + 1)
            (by omega)
        rcases (T.toDigraph_adj_iff _ _).1 hadj with ⟨r, hr⟩
        rw [canonicalCarry_add_two, hr, val_nextCarry]
        have hdiv : canonicalCarry T.multiplier b (k + 1) / b ≤
            ((T.carryPath T.zeroState (r₀ :: rs'))[k + 1]'hk_lt).val / b :=
          Nat.div_le_div_right hih
        exact le_trans hdiv (Nat.div_le_div_right (Nat.le_add_left _ _))

private lemma replicate_zero_eq_of_carryPath_eq (T : MulTransducer b) (hbm : b ≤ T.multiplier) :
    ∀ (k : ℕ) (c : Fin T.multiplier) (rs : List (Fin b)),
      T.carryPath c rs = T.carryPath c (List.replicate k ⟨0, T.hb⟩) →
      rs = List.replicate k ⟨0, T.hb⟩
  | 0, c, [], _ => rfl
  | 0, c, r :: rs, h => by
    have := congrArg List.length h
    simp at this
  | k + 1, c, [], h => by
    have := congrArg List.length h
    simp at this
  | k + 1, c, r :: rs, h => by
    simp only [List.replicate_succ, carryPath_cons, List.cons.injEq, true_and] at h
    have hhead : T.nextCarry c r = T.nextCarry c ⟨0, T.hb⟩ := by
      have hh := congrArg List.head? h
      simpa using hh
    have hr0 : r = ⟨0, T.hb⟩ := by
      apply Fin.ext
      by_contra hne
      have hr1 : 1 ≤ r.val := Nat.pos_of_ne_zero hne
      have hval := congrArg Fin.val hhead
      simp only [val_nextCarry, zero_mul, zero_add] at hval
      have hge : b + c.val ≤ r.val * T.multiplier + c.val := by nlinarith
      have hdiv : c.val / b + 1 ≤ (r.val * T.multiplier + c.val) / b := by
        have h1 : (b + c.val) / b = c.val / b + 1 := by
          rw [add_comm, Nat.add_div_right _ T.hb]
        rw [← h1]
        exact Nat.div_le_div_right hge
      omega
    subst hr0
    rw [List.replicate_succ]
    congr 1
    exact replicate_zero_eq_of_carryPath_eq T hbm k (T.nextCarry c ⟨0, T.hb⟩) rs h

/-- **Repaired Corollary 1** (`main.tex:315-326`, for `b ≥ 2` and `T.multiplier ≥ b`):
the minimum number of carry states in a simple closed loop starting and ending at `0` in `T_{m, b}`
is `Nat.log b T.multiplier + 2` (correcting the paper's `⌊m^{1/b}⌋ + 2`). -/
public theorem corollary_1_repaired (T : MulTransducer b) (hb : 2 ≤ b) (hbm : b ≤ T.multiplier) :
    T.minClosedLoopLength = Nat.log b T.multiplier + 2 := by
  apply le_antisymm
  · have h := T.minClosedLoopLength_le (T.isClosedLoop_canonicalCarryPath hb hbm)
    simpa using h
  · apply T.le_minClosedLoopLength
    · exact ⟨_, T.isClosedLoop_canonicalCarryPath hb hbm⟩
    · intro cs hloop
      exact T.log_add_two_le_length_of_isClosedWalk hb hloop.toWalk

/-- Minimum carry-path length for nonzero-read closed loops (`IsNonzeroReadLoop`) equals
`Nat.log b T.multiplier + 2` for ALL `b ≥ 2` and `m ≥ 1` (including `1 ≤ m < b`, where `[0, 0]`
via `r = 1` has length `2`). -/
public theorem corollary_1_nonzeroRead (T : MulTransducer b) (hb : 2 ≤ b) :
    T.minNonzeroReadLoopLength = Nat.log b T.multiplier + 2 := by
  apply le_antisymm
  · have h := T.minNonzeroReadLoopLength_le (T.isNonzeroReadLoop_canonicalReadDigits hb)
    simpa using h
  · apply T.le_minNonzeroReadLoopLength
    · exact ⟨_, T.isNonzeroReadLoop_canonicalReadDigits hb⟩
    · intro rs hloop
      exact T.log_add_two_le_length_of_isNonzeroReadLoop hb hloop

/-- Exact characterization of the `2 ≤ m < b` regime for nonzero-carry simple closed loops:
`[0, 1, 0]` (realized by `r₀ = ⌈b / m⌉ = (b + m - 1) / m`, `r₁ = 0`) is a simple closed loop
of minimum length `3`. -/
public theorem exists_closedLoop_length_three_of_lt_base (T : MulTransducer b)
    (hm : 2 ≤ T.multiplier) (hmb : T.multiplier < b) :
    let r₀ : Fin b := ⟨(b + T.multiplier - 1) / T.multiplier, by
      rw [Nat.div_lt_iff_lt_mul T.hm]
      have h1 : b + T.multiplier - 1 < b + T.multiplier := by omega
      nlinarith⟩
    let rs : List (Fin b) := [r₀, ⟨0, T.hb⟩]
    T.IsClosedLoop (T.carryPath T.zeroState rs) ∧
    (T.carryPath T.zeroState rs).map Fin.val = [0, 1, 0] ∧
    (T.carryPath T.zeroState rs).length = 3 := by
  have hb2 : 2 ≤ b := by omega
  let r₀ : Fin b := ⟨(b + T.multiplier - 1) / T.multiplier, by
    rw [Nat.div_lt_iff_lt_mul T.hm]
    have h1 : b + T.multiplier - 1 < b + T.multiplier := by omega
    nlinarith⟩
  have hmul_ge : b ≤ r₀.val * T.multiplier := by
    have hdm := Nat.div_add_mod (b + T.multiplier - 1) T.multiplier
    have hmod : (b + T.multiplier - 1) % T.multiplier < T.multiplier := Nat.mod_lt _ T.hm
    change b ≤ ((b + T.multiplier - 1) / T.multiplier) * T.multiplier
    rw [mul_comm]
    omega
  have hmul_lt : r₀.val * T.multiplier < 2 * b := by
    have hle : r₀.val * T.multiplier ≤ b + T.multiplier - 1 := by
      change ((b + T.multiplier - 1) / T.multiplier) * T.multiplier ≤ b + T.multiplier - 1
      rw [mul_comm]
      exact Nat.mul_div_le (b + T.multiplier - 1) T.multiplier
    omega
  have hc1_val : (T.nextCarry T.zeroState r₀).val = 1 := by
    rw [val_nextCarry, val_zeroState, add_zero]
    have hge1 : 1 ≤ r₀.val * T.multiplier / b := Nat.div_pos hmul_ge T.hb
    have hlt2 : r₀.val * T.multiplier / b < 2 := by
      rw [Nat.div_lt_iff_lt_mul T.hb]
      linarith
    omega
  have hc1 : T.nextCarry T.zeroState r₀ = ⟨1, by omega⟩ := Fin.ext hc1_val
  have hc2 : T.nextCarry ⟨1, by omega⟩ ⟨0, T.hb⟩ = T.zeroState := by
    apply Fin.ext
    rw [val_nextCarry, val_zeroState, zero_mul, zero_add]
    exact Nat.div_eq_of_lt (by omega)
  have hpath : T.carryPath T.zeroState [r₀, ⟨0, T.hb⟩] =
      [T.zeroState, ⟨1, by omega⟩, T.zeroState] := by
    simp [carryPath_cons, hc1, hc2]
  refine ⟨?_, ?_, ?_⟩
  · rw [T.isClosedLoop_iff, T.isClosedWalk_iff]
    refine ⟨⟨T.head?_carryPath _ _, ?_, T.isChain_carryPath _ _, ?_⟩, ?_⟩
    · rw [hpath]; rfl
    · rw [hpath]
      refine ⟨⟨1, by omega⟩, by simp, ?_⟩
      intro heq
      have := congrArg Fin.val heq
      simp at this
    · rw [hpath]
      simp only [List.dropLast_cons_cons, List.dropLast_singleton, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, not_false_eq_true, List.nodup_nil, and_self, and_true]
      intro heq
      have := congrArg Fin.val heq
      simp at this
  · rw [hpath]; simp
  · rw [hpath]; rfl

/-- For `2 ≤ m < b`, the minimum length of a simple closed loop containing a nonzero carry state
is `3` (realized by `[0, 1, 0]`). -/
public theorem minClosedLoopLength_of_lt_base (T : MulTransducer b)
    (hm : 2 ≤ T.multiplier) (hmb : T.multiplier < b) :
    T.minClosedLoopLength = 3 := by
  rcases T.exists_closedLoop_length_three_of_lt_base hm hmb with ⟨hloop, _, hlen⟩
  apply le_antisymm
  · rw [← hlen]
    exact T.minClosedLoopLength_le hloop
  · apply T.le_minClosedLoopLength ⟨_, hloop⟩
    intro cs hcs
    exact T.three_le_length_of_isClosedWalk hcs.toWalk

/-- For every `b ≥ 2` and `m ≥ 2`, the minimum closed-loop length equals the minimum closed-walk
length (`IsClosedWalk`). -/
public theorem minClosedLoopLength_eq_sInf_isClosedWalk (T : MulTransducer b)
    (hb : 2 ≤ b) (hm : 2 ≤ T.multiplier) :
    T.minClosedLoopLength = sInf { k : ℕ | ∃ cs, T.IsClosedWalk cs ∧ cs.length = k } := by
  have hne_loop : ∃ cs, T.IsClosedLoop cs := by
    by_cases hbm : b ≤ T.multiplier
    · exact ⟨_, T.isClosedLoop_canonicalCarryPath hb hbm⟩
    · rcases T.exists_closedLoop_length_three_of_lt_base hm (by omega) with ⟨hloop, _, _⟩
      exact ⟨_, hloop⟩
  have hne_walk : { k : ℕ | ∃ cs, T.IsClosedWalk cs ∧ cs.length = k }.Nonempty := by
    rcases hne_loop with ⟨cs, hloop⟩
    exact ⟨cs.length, cs, hloop.toWalk, rfl⟩
  apply le_antisymm
  · rcases Nat.sInf_mem hne_walk with ⟨cs, hwalk, hlen⟩
    have hmin : ∀ cs', T.IsClosedWalk cs' → cs.length ≤ cs'.length := by
      intro cs' hwalk'
      rw [hlen]
      exact Nat.sInf_le ⟨cs', hwalk', rfl⟩
    have hloop : T.IsClosedLoop cs := T.isClosedLoop_of_min_isClosedWalk hwalk hmin
    rw [← hlen]
    exact T.minClosedLoopLength_le hloop
  · apply T.le_minClosedLoopLength hne_loop
    intro cs hloop
    exact Nat.sInf_le ⟨cs, hloop.toWalk, rfl⟩

/-- **Sharp Repaired Conjecture 1** (`main.tex:254-260`): for all `b ≥ 2` and `m ≥ b`,
the recursive carry sequence `c₀ = 0`, `c₁ = ⌊m / b⌋`, `c_i = ⌊c_{i-1} / b⌋` (terminated at
`c_{Nat.log b m + 1} = 0`) is a simple closed loop starting and ending at `0`, achieves the
minimum closed-loop length `T.minClosedLoopLength`, and is the unique pointwise-minimal simple
closed loop starting and ending at `0`. -/
public theorem conjecture_1_repaired (T : MulTransducer b) (hb : 2 ≤ b) (hbm : b ≤ T.multiplier) :
    let csStar := T.carryPath T.zeroState (T.canonicalReadDigits hb)
    T.IsClosedLoop csStar ∧
    csStar.length = T.minClosedLoopLength ∧
    (∀ i (hi : i < csStar.length), (csStar[i]'hi).val = canonicalCarry T.multiplier b i) ∧
    (∀ cs, T.IsClosedLoop cs → ∀ i (hi : i < cs.length),
      canonicalCarry T.multiplier b i ≤ (cs[i]'hi).val) := by
  refine ⟨T.isClosedLoop_canonicalCarryPath hb hbm, ?_, ?_, ?_⟩
  · rw [T.corollary_1_repaired hb hbm]
    simp
  · intro i hi
    exact T.carryPath_canonicalReadDigits_getElem hb i hi
  · intro cs hloop i hi
    exact T.canonicalCarry_le_of_isClosedLoop hloop i hi

/-- **Sharp Repaired Theorem 1** (`main.tex:263-282`): for all `b ≥ 2` and `m ≥ b`, any read
digit sequence `rs` realizing the canonical (pointwise-minimal) closed loop of Conjecture 1 is
uniquely `canonicalReadDigits` (`r₀ = 1` and `r_i = 0` for `i ≥ 1`), so its read value is
`r = [1]_b = 1` and its write value is `w = m` (with write digits `Nat.digits b m`). -/
public theorem theorem_1_repaired (T : MulTransducer b) (hb : 2 ≤ b) (hbm : b ≤ T.multiplier)
    {rs : List (Fin b)}
    (hpath : T.carryPath T.zeroState rs =
      T.carryPath T.zeroState (T.canonicalReadDigits hb)) :
    rs = T.canonicalReadDigits hb ∧
    Nat.ofDigits b (rs.map Fin.val) = 1 ∧
    Nat.ofDigits b ((T.writeDigits T.zeroState rs).map Fin.val) = T.multiplier ∧
    (T.writeDigits T.zeroState rs).map Fin.val = Nat.digits b T.multiplier := by
  have hrs : rs = T.canonicalReadDigits hb := by
    cases rs with
    | nil =>
      have := congrArg List.length hpath
      simp at this
    | cons r₀ rs' =>
      rw [T.canonicalReadDigits_eq hb] at hpath
      simp only [carryPath_cons, List.cons.injEq, true_and] at hpath
      have hhead : T.nextCarry T.zeroState r₀ = T.nextCarry T.zeroState ⟨1, by omega⟩ := by
        have hh := congrArg List.head? hpath
        simpa using hh
      have hr₀ : r₀ = ⟨1, by omega⟩ := by
        apply Fin.ext
        have hval := congrArg Fin.val hhead
        simp only [val_nextCarry, val_zeroState, add_zero, one_mul] at hval
        change r₀.val = 1
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have hr0 : r₀.val = 0 := by omega
          rw [hr0, zero_mul, Nat.zero_div] at hval
          have hpos : 0 < T.multiplier / b := Nat.div_pos hbm T.hb
          omega
        · have hge : T.multiplier + b ≤ r₀.val * T.multiplier := by nlinarith
          have hdiv : T.multiplier / b + 1 ≤ (r₀.val * T.multiplier) / b := by
            have h1 : (T.multiplier + b) / b = T.multiplier / b + 1 :=
              Nat.add_div_right T.multiplier T.hb
            rw [← h1]
            exact Nat.div_le_div_right hge
          omega
      rw [hr₀] at hpath ⊢
      rw [T.canonicalReadDigits_eq hb]
      congr 1
      exact replicate_zero_eq_of_carryPath_eq T hbm (Nat.log b T.multiplier) _ rs' hpath
  subst hrs
  exact ⟨rfl, T.ofDigits_canonicalReadDigits hb,
    T.ofDigits_writeDigits_canonicalReadDigits hb,
    T.writeDigits_canonicalReadDigits_eq_digits hb⟩

/-- **Theorem 1 (existence form for nonzero-read loops, all `b ≥ 2`, `m ≥ 1`)**:
the canonical input `rs = [1, 0, …, 0]` achieves the minimum nonzero-read closed-loop length
with `r = 1` and `w = T.multiplier`. -/
public theorem theorem_1_nonzeroRead (T : MulTransducer b) (hb : 2 ≤ b) :
    let rs := T.canonicalReadDigits hb
    T.IsNonzeroReadLoop rs ∧
    rs.length + 1 = T.minNonzeroReadLoopLength ∧
    Nat.ofDigits b (rs.map Fin.val) = 1 ∧
    Nat.ofDigits b ((T.writeDigits T.zeroState rs).map Fin.val) = T.multiplier := by
  refine ⟨T.isNonzeroReadLoop_canonicalReadDigits hb, ?_,
    T.ofDigits_canonicalReadDigits hb, T.ofDigits_writeDigits_canonicalReadDigits hb⟩
  rw [T.corollary_1_nonzeroRead hb]
  simp

/-- Monotonicity of `minClosedLoopLength` with respect to the multiplier `m` for `b ≥ 2` and
`m ≥ 2` (used in the proof of Corollary 2, `main.tex:332-334`). -/
public theorem minClosedLoopLength_mono {b : ℕ} (T₁ T₂ : MulTransducer b) (hb : 2 ≤ b)
    (hm₁ : 2 ≤ T₁.multiplier) (hle : T₁.multiplier ≤ T₂.multiplier) :
    T₁.minClosedLoopLength ≤ T₂.minClosedLoopLength := by
  by_cases h1 : b ≤ T₁.multiplier
  · have h2 : b ≤ T₂.multiplier := le_trans h1 hle
    rw [T₁.corollary_1_repaired hb h1, T₂.corollary_1_repaired hb h2]
    exact Nat.add_le_add_right (Nat.log_mono_right hle) 2
  · rw [T₁.minClosedLoopLength_of_lt_base hm₁ (by omega)]
    by_cases h2 : b ≤ T₂.multiplier
    · rw [T₂.corollary_1_repaired hb h2]
      have hpos : 1 ≤ Nat.log b T₂.multiplier := Nat.log_pos (by omega) h2
      omega
    · rw [T₂.minClosedLoopLength_of_lt_base (by omega) (by omega)]

/-- Sharp lower-bound value in Corollary 2 (`main.tex:336`):
at `m = b ^ (n - 1)` (`n ≥ 3, b ≥ 2`), the shortest closed loop has length `n + 1`. -/
public theorem minClosedLoopLength_pow_pred {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    (MulTransducer.mk (b ^ (n - 1)) (Nat.pow_pos (by omega)) (by omega) :
      MulTransducer b).minClosedLoopLength = n + 1 := by
  have hbm : b ≤ b ^ (n - 1) := by
    calc b = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  rw [corollary_1_repaired _ hb hbm, Nat.log_pow (by omega)]
  omega

/-- Sharp below-lower-bound value in Corollary 2 (`main.tex:339`):
at `m = b ^ (n - 1) - 1` (`n ≥ 3, b ≥ 2`), the shortest closed loop has length `n`. -/
public theorem minClosedLoopLength_pow_pred_sub_one {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    (MulTransducer.mk (b ^ (n - 1) - 1) (by
        have h : 4 ≤ b ^ (n - 1) := by
          calc 4 = 2 ^ 2 := by norm_num
            _ ≤ b ^ 2 := Nat.pow_le_pow_left hb 2
            _ ≤ b ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega) (by omega) :
      MulTransducer b).minClosedLoopLength = n := by
  have hge_pow : b ^ (n - 2) ≤ b ^ (n - 1) - 1 := by
    have hmul : b ^ (n - 1) = b ^ (n - 2) * b := by
      have heq : n - 1 = (n - 2) + 1 := by omega
      rw [heq, pow_succ]
    have hpos : 1 ≤ b ^ (n - 2) := Nat.one_le_pow _ _ (by omega)
    have h2 : b ^ (n - 2) * 2 ≤ b ^ (n - 2) * b := Nat.mul_le_mul_left _ hb
    omega
  have hbm : b ≤ b ^ (n - 1) - 1 := by
    have hb_le : b ≤ b ^ (n - 2) := by
      calc b = b ^ 1 := (pow_one b).symm
        _ ≤ b ^ (n - 2) := Nat.pow_le_pow_right (by omega) (by omega)
    exact le_trans hb_le hge_pow
  rw [corollary_1_repaired _ hb hbm]
  have hlog : Nat.log b (b ^ (n - 1) - 1) = n - 2 := by
    apply Nat.log_eq_of_pow_le_of_lt_pow hge_pow
    have heq : (n - 2) + 1 = n - 1 := by omega
    rw [heq]
    have hpos : 1 ≤ b ^ (n - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  rw [hlog]
  omega

/-- Sharp upper-bound value in Corollary 2 (`main.tex:342`):
at `m = b ^ n - 1` (`n ≥ 3, b ≥ 2`), the shortest closed loop has length `n + 1`. -/
public theorem minClosedLoopLength_pow_sub_one {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    (MulTransducer.mk (b ^ n - 1) (by
        have h : 8 ≤ b ^ n := by
          calc 8 = 2 ^ 3 := by norm_num
            _ ≤ b ^ 3 := Nat.pow_le_pow_left hb 3
            _ ≤ b ^ n := Nat.pow_le_pow_right (by omega) hn
        omega) (by omega) :
      MulTransducer b).minClosedLoopLength = n + 1 := by
  have h := minClosedLoopLength_pow_pred_sub_one hb (show 3 ≤ n + 1 by omega)
  simpa using h

/-- Sharp above-upper-bound value in Corollary 2 (`main.tex:342`):
at `m = b ^ n` (`n ≥ 3, b ≥ 2`), the shortest closed loop has length `n + 2`. -/
public theorem minClosedLoopLength_pow {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    (MulTransducer.mk (b ^ n) (Nat.pow_pos (by omega)) (by omega) :
      MulTransducer b).minClosedLoopLength = n + 2 := by
  have h := minClosedLoopLength_pow_pred hb (show 3 ≤ n + 1 by omega)
  simpa using h

/-- **Corollary 2 (Part 1 — Exact Multiplier Range, `main.tex:329`)**:
for all `n ≥ 3`, `b ≥ 2`, and `m ≥ 2`, the shortest closed loop starting and ending at `0` in
`T_{m, b}` has length `n + 1` if and only if `m ∈ [b ^ (n - 1), b ^ n - 1]`. -/
public theorem corollary_2_range (T : MulTransducer b) {n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n)
    (hm : 2 ≤ T.multiplier) :
    T.minClosedLoopLength = n + 1 ↔ b ^ (n - 1) ≤ T.multiplier ∧ T.multiplier ≤ b ^ n - 1 := by
  have hpow_pos : 1 ≤ b ^ n := Nat.one_le_pow _ _ (by omega)
  have hb_lt_pow : b < b ^ (n - 1) := by
    calc b = b ^ 1 := (pow_one b).symm
      _ < b ^ 2 := Nat.pow_lt_pow_right (by omega) (by omega)
      _ ≤ b ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  by_cases hbm : b ≤ T.multiplier
  · rw [T.corollary_1_repaired hb hbm]
    have heq_sub : (Nat.log b T.multiplier + 2 = n + 1) ↔ Nat.log b T.multiplier = n - 1 := by
      omega
    rw [heq_sub, Nat.log_eq_iff (Or.inr ⟨by omega, by omega⟩)]
    have hsucc : (n - 1) + 1 = n := by omega
    rw [hsucc]
    omega
  · rw [T.minClosedLoopLength_of_lt_base hm (by omega)]
    constructor <;> omega

/-- The set of multipliers `m ≥ 2` whose shortest closed loop in `T_{m, b}` has length `n + 1`
equals `Set.Icc (b ^ (n - 1)) (b ^ n - 1)` for all `n ≥ 3` and `b ≥ 2`. -/
public theorem corollary_2_set_eq {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    { m : ℕ | ∃ (hm : 2 ≤ m),
        (MulTransducer.mk m (by omega) (by omega) : MulTransducer b).minClosedLoopLength =
          n + 1 } =
      Set.Icc (b ^ (n - 1)) (b ^ n - 1) := by
  ext m
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨hm, hlen⟩
    exact (corollary_2_range _ hb hn hm).1 hlen
  · rintro ⟨hlo, hhi⟩
    have hm : 2 ≤ m := by
      have h2 : 2 ≤ b ^ (n - 1) := by
        calc 2 ≤ b := hb
          _ = b ^ 1 := (pow_one b).symm
          _ ≤ b ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact ⟨hm, (corollary_2_range _ hb hn hm).2 ⟨hlo, hhi⟩⟩

/-- **Corollary 2 (Part 2 — Exact Multiplier Count, Finset form, `main.tex:329`)**:
the number of integers in `[b ^ (n - 1), b ^ n - 1]` is `b ^ (n - 1) * (b - 1)`. -/
public theorem corollary_2_finset_card {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    (Finset.Icc (b ^ (n - 1)) (b ^ n - 1)).card = b ^ (n - 1) * (b - 1) := by
  rw [Nat.card_Icc]
  have hpow : b ^ n = b ^ (n - 1) * b := by
    have heq : n = (n - 1) + 1 := by omega
    conv_lhs => rw [heq, pow_succ]
  have hpos : 1 ≤ b ^ n := Nat.one_le_pow _ _ (by omega)
  have hsub : b ^ n - 1 + 1 = b ^ n := Nat.sub_add_cancel hpos
  rw [hsub, hpow, Nat.mul_sub_left_distrib, mul_one]

/-- **Corollary 2 (Part 2 — Exact Multiplier Count, `main.tex:329`)**:
for all `n ≥ 3` and `b ≥ 2`, the number of multipliers `m ≥ 2` having shortest closed-loop length
`n + 1` in `T_{m, b}` is `b ^ (n - 1) * (b - 1)`. -/
public theorem corollary_2_card {b n : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n) :
    { m : ℕ | ∃ (hm : 2 ≤ m),
        (MulTransducer.mk m (by omega) (by omega) : MulTransducer b).minClosedLoopLength =
          n + 1 }.ncard =
      b ^ (n - 1) * (b - 1) := by
  rw [corollary_2_set_eq hb hn, ← Finset.coe_Icc, Set.ncard_coe_finset]
  exact corollary_2_finset_card hb hn

/-- Corollary 2 also holds identically under the nonzero-read loop length
`minNonzeroReadLoopLength` (and in fact for all `n ≥ 2` as well as `n ≥ 3`). -/
public theorem corollary_2_nonzeroRead_range (T : MulTransducer b) {n : ℕ} (hb : 2 ≤ b)
    (hn : 2 ≤ n) :
    T.minNonzeroReadLoopLength = n + 1 ↔ b ^ (n - 1) ≤ T.multiplier ∧ T.multiplier ≤ b ^ n - 1 := by
  rw [T.corollary_1_nonzeroRead hb]
  have heq_sub : (Nat.log b T.multiplier + 2 = n + 1) ↔ Nat.log b T.multiplier = n - 1 := by
    omega
  rw [heq_sub, Nat.log_eq_iff (Or.inr ⟨by omega, Nat.ne_of_gt T.hm⟩)]
  have hsucc : (n - 1) + 1 = n := by omega
  have hpow_pos : 1 ≤ b ^ n := Nat.one_le_pow _ _ (by omega)
  rw [hsucc]
  omega

end MulTransducer

end Papers.arxiv_2306_14904
