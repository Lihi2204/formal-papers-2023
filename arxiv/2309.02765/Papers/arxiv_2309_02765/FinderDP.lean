module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, Sonja Linghui Shan, "A
   General Approach to Proving Properties of Fibonacci Representations via Automata Theory",
   arXiv:2309.02765, https://arxiv.org/abs/2309.02765, DOI:
   https://doi.org/10.4204/EPTCS.386.18. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_02765.DecisionProcedure
public import Mathlib.Data.Nat.Log

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic.Linarith

/-!
# Pure Layered-DAG DP Specification for Theorem 4 (Section 3)

Pure mathematical specification of the `O(log n)`-time representation-finding algorithm of
Theorem 4 (`main.tex:325-336`), separated cleanly from the Word RAM machine execution in
`Papers.arxiv_2309_02765.WordRAMFinder`:
- `fibLen n` and `greedyBits n`: greedy Fibonacci decomposition of `n` in `m ≤ 2 * Nat.log 2 n + 2`
  steps (`fibVal (greedyBits n) = n`, `n < Nat.fib (fibLen n + 2)`).
- Pigeonhole bound `exists_short_rep`: every `n : ℕ` admits a representation `x ∈ M.lang` with
  `fibVal x = n` and `x.length ≤ M.numStates + fibLen n`.
- Product automaton `finderWidth M = (M.numStates + 1) * 16`, uniform 3-action transition table
  `finderStep M`, and layered-DAG DP `dpLayer M y`, `dpAcceptState M y`, `dpBacktrack M y`,
  proved to recover a valid `x ∈ M.lang` with `fibVal x = n`.

## Main definitions

- `Papers.arxiv_2309_02765.fibLen`, `Papers.arxiv_2309_02765.greedyBits`.
- `Papers.arxiv_2309_02765.finderWidth`, `Papers.arxiv_2309_02765.finderStart`,
  `Papers.arxiv_2309_02765.finderAccept`, `Papers.arxiv_2309_02765.finderStep`,
  `Papers.arxiv_2309_02765.finderTransTable`, `Papers.arxiv_2309_02765.finderAccTable`.
- `Papers.arxiv_2309_02765.dpStepLayer`, `Papers.arxiv_2309_02765.dpLayer`,
  `Papers.arxiv_2309_02765.dpAcceptState`, `Papers.arxiv_2309_02765.dpBacktrackRev`,
  `Papers.arxiv_2309_02765.dpFindRep`.

## Main results

- `Papers.arxiv_2309_02765.fibLen_le_two_log_add_two`,
  `Papers.arxiv_2309_02765.fibVal_greedyBits`.
- `Papers.arxiv_2309_02765.dpFindRep_spec`: for any complete `CompDFA Bool` `M` and `n : ℕ`,
  `dpFindRep M n ∈ M.lang ∧ fibVal (dpFindRep M n) = n`.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Greedy Fibonacci decomposition and `O(log n)` length bound -/

/-- Strict linear-Fibonacci growth bound `n < F_{n+2}`. -/
theorem lt_fib_add_two (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib]
  | succ k ih =>
    have h : k + 1 + 2 = (k + 1) + 2 := rfl
    rw [h, Nat.fib_add_two]
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2]
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    omega

/-- Exponential lower bound `2 ^ j ≤ F_{2j + 2}` used to bound `fibLen n` by `2 log₂ n + 2`. -/
theorem two_pow_le_fib_two_mul_add_two (j : ℕ) : 2 ^ j ≤ Nat.fib (2 * j + 2) := by
  induction j with
  | zero => simp [Nat.fib]
  | succ k ih =>
    have h1 : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
    rw [h1, Nat.fib_add_two]
    have hmono : Nat.fib (2 * k + 2) ≤ Nat.fib (2 * k + 2 + 1) := Nat.fib_mono (by omega)
    rw [pow_succ]
    omega

/-- Number `m` of Fibonacci numbers `F_2, F_3, ..., F_{m+1} ≤ n` (equivalently the least `m` with
`n < F_{m+2}`). -/
@[expose]
def fibLen (n : ℕ) : ℕ :=
  Nat.find (⟨n, lt_fib_add_two n⟩ : ∃ k, n < Nat.fib (k + 2))

theorem lt_fib_fibLen_add_two (n : ℕ) : n < Nat.fib (fibLen n + 2) :=
  Nat.find_spec (⟨n, lt_fib_add_two n⟩ : ∃ k, n < Nat.fib (k + 2))

theorem fib_le_of_lt_fibLen {n k : ℕ} (hk : k < fibLen n) : Nat.fib (k + 2) ≤ n := by
  have h := Nat.find_min (⟨n, lt_fib_add_two n⟩ : ∃ j, n < Nat.fib (j + 2)) hk
  omega

/-- Logarithmic upper bound `fibLen n ≤ 2 * Nat.log 2 n + 2`. -/
theorem fibLen_le_two_log_add_two (n : ℕ) : fibLen n ≤ 2 * Nat.log 2 n + 2 := by
  apply Nat.find_min'
  have hpow : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  have hfib : 2 ^ (Nat.log 2 n + 1) ≤ Nat.fib (2 * (Nat.log 2 n + 1) + 2) :=
    two_pow_le_fib_two_mul_add_two (Nat.log 2 n + 1)
  have heq : 2 * (Nat.log 2 n + 1) + 2 = 2 * Nat.log 2 n + 2 + 2 := by omega
  rw [heq] at hfib
  omega

/-- Pure greedy Fibonacci bit extraction from `k` down to `0` starting with remainder `rem`. -/
@[expose]
def greedyStep : ℕ → ℕ → List Bool × ℕ
  | 0, rem => ([], rem)
  | k + 1, rem =>
      let f := Nat.fib (k + 2)
      if rem < f then
        let res := greedyStep k rem
        (false :: res.1, res.2)
      else
        let res := greedyStep k (rem - f)
        (true :: res.1, res.2)

theorem length_greedyStep (k rem : ℕ) : (greedyStep k rem).1.length = k := by
  induction k generalizing rem with
  | zero => rfl
  | succ j ih =>
    simp only [greedyStep]
    split_ifs <;> simp [ih]

theorem greedyStep_spec (k rem : ℕ) (hrem : rem < Nat.fib (k + 2)) :
    fibVal (greedyStep k rem).1 = rem ∧ (greedyStep k rem).2 = 0 := by
  induction k generalizing rem with
  | zero =>
    have hf2 : Nat.fib (0 + 2) = 1 := rfl
    simp only [greedyStep, fibVal_nil]
    omega
  | succ j ih =>
    simp only [greedyStep]
    have hfib : Nat.fib (j + 1 + 2) = Nat.fib (j + 1) + Nat.fib (j + 2) := by
      have : j + 1 + 2 = (j + 1) + 2 := rfl
      rw [this, Nat.fib_add_two]
    split_ifs with hlt
    · have ⟨hv, hr⟩ := ih rem hlt
      exact ⟨by simp [hv], hr⟩
    · have hsub : rem - Nat.fib (j + 2) < Nat.fib (j + 2) := by
        have hmono : Nat.fib (j + 1) ≤ Nat.fib (j + 2) := Nat.fib_mono (by omega)
        omega
      have ⟨hv, hr⟩ := ih (rem - Nat.fib (j + 2)) hsub
      refine ⟨?_, hr⟩
      simp only [fibVal_cons_true, length_greedyStep, hv]
      omega

/-- Greedy Fibonacci representation bits of `n` (length `fibLen n`, value `n`). -/
@[expose]
def greedyBits (n : ℕ) : List Bool :=
  (greedyStep (fibLen n) n).1

theorem length_greedyBits (n : ℕ) : (greedyBits n).length = fibLen n :=
  length_greedyStep (fibLen n) n

theorem fibVal_greedyBits (n : ℕ) : fibVal (greedyBits n) = n :=
  (greedyStep_spec (fibLen n) n (lt_fib_fibLen_add_two n)).1

/-- Loop-indexed greedy remainder `greedyRem n i` after processing the first `i` bits
(`0 ≤ i ≤ fibLen n`). -/
@[expose]
def greedyRem (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i + 1 =>
      let r := greedyRem n i
      let f := Nat.fib (fibLen n - 1 - i + 2)
      if r < f then r else r - f

theorem greedyRem_le (n i : ℕ) : greedyRem n i ≤ n := by
  induction i with
  | zero => exact le_rfl
  | succ k ih =>
    simp only [greedyRem]
    split_ifs <;> omega

/-- Match `greedyStep` with forward indexing `i = 0 .. k - 1` via `greedyRem`. -/
theorem greedyStep_getElem_and_rem (n : ℕ) :
    ∀ (i : ℕ), i ≤ fibLen n →
      greedyStep (fibLen n - i) (greedyRem n i) =
        ((greedyBits n).drop i, 0) := by
  intro i
  induction i with
  | zero =>
    intro _
    simp only [Nat.sub_zero, greedyRem, greedyBits, List.drop_zero]
    exact Prod.ext rfl (greedyStep_spec (fibLen n) n (lt_fib_fibLen_add_two n)).2
  | succ k ih =>
    intro hle
    have hk_lt : k < fibLen n := by omega
    have hprev := ih (by omega)
    have hsub : fibLen n - k = (fibLen n - (k + 1)) + 1 := by omega
    have hidx : fibLen n - 1 - k = fibLen n - (k + 1) := by omega
    rw [hsub] at hprev
    simp only [greedyStep] at hprev
    have hrem : greedyRem n (k + 1) =
        if greedyRem n k < Nat.fib (fibLen n - (k + 1) + 2) then greedyRem n k
        else greedyRem n k - Nat.fib (fibLen n - (k + 1) + 2) := by
      simp only [greedyRem, hidx]
    rw [hrem]
    split_ifs with hlt
    · simp only [hlt, ↓reduceIte] at hprev
      have h1 := congrArg Prod.fst hprev
      have h2 := congrArg Prod.snd hprev
      simp only at h1 h2
      refine Prod.ext ?_ h2
      have hd : (greedyBits n).drop (k + 1) = ((greedyBits n).drop k).tail := by
        rw [List.drop_add_one_eq_tail_drop]
      rw [hd, ← h1]; rfl
    · simp only [hlt, ↓reduceIte] at hprev
      have h1 := congrArg Prod.fst hprev
      have h2 := congrArg Prod.snd hprev
      simp only at h1 h2
      refine Prod.ext ?_ h2
      have hd : (greedyBits n).drop (k + 1) = ((greedyBits n).drop k).tail := by
        rw [List.drop_add_one_eq_tail_drop]
      rw [hd, ← h1]; rfl

theorem greedyBits_getElem_eq (n i : ℕ) (hi : i < fibLen n) :
    (greedyBits n)[i]'(by rw [length_greedyBits]; exact hi) =
      decide (Nat.fib (fibLen n - 1 - i + 2) ≤ greedyRem n i) := by
  have h := congrArg Prod.fst (greedyStep_getElem_and_rem n i (by omega))
  have hsub : fibLen n - i = (fibLen n - 1 - i) + 1 := by omega
  rw [hsub] at h
  simp only [greedyStep] at h
  have hhead : ((greedyBits n).drop i).head? =
      some ((greedyBits n)[i]'(by rw [length_greedyBits]; exact hi)) := by
    rw [List.head?_drop, List.getElem?_eq_getElem]
  rw [← h] at hhead
  split_ifs at hhead with hlt
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [← hhead]; simp [show ¬ (Nat.fib (fibLen n - 1 - i + 2) ≤ greedyRem n i) by omega]
  · simp only [List.head?_cons, Option.some.injEq] at hhead
    rw [← hhead]; simp [show Nat.fib (fibLen n - 1 - i + 2) ≤ greedyRem n i by omega]

/-! ## Pigeonhole length bound for any regular complete language -/

/-- For any `x : List Bool` with `fibVal x = n`, `(stripLeadingZeros x).length ≤ fibLen n`. -/
theorem length_stripLeadingZeros_le_fibLen {x : List Bool} {n : ℕ} (h : fibVal x = n) :
    (stripLeadingZeros x).length ≤ fibLen n := by
  have hfv : fibVal (stripLeadingZeros x) = n := by rw [fibVal_stripLeadingZeros, h]
  cases hs : stripLeadingZeros x with
  | nil => simp
  | cons b xs =>
    have hb : b = true := by
      have hnlz : stripLeadingZeros (b :: xs) = b :: xs := by
        rw [← hs, stripLeadingZeros_idem]
      cases b with
      | false =>
        exfalso
        have hlen := congrArg List.length hnlz
        have hle : ∀ w : List Bool, (stripLeadingZeros w).length ≤ w.length := by
          intro w
          induction w with
          | nil => exact le_rfl
          | cons c cs ih =>
            cases c with
            | false => simp; omega
            | true => simp
        have := hle xs
        simp only [stripLeadingZeros_cons_false, List.length_cons] at hlen
        omega
      | true => rfl
    subst hb
    rw [hs, fibVal_cons_true] at hfv
    have hlt : Nat.fib (xs.length + 2) < Nat.fib (fibLen n + 2) := by
      have := lt_fib_fibLen_add_two n; omega
    by_contra hgt
    have hle : fibLen n + 2 ≤ xs.length + 2 := by simp at hgt; omega
    have hmono : Nat.fib (fibLen n + 2) ≤ Nat.fib (xs.length + 2) := Nat.fib_mono hle
    omega

/-- Pigeonhole length bound: if `M : CompDFA Bool` is complete, every `n : ℕ` has a
representation `x ∈ M.lang` with `fibVal x = n` and `x.length ≤ M.numStates + fibLen n`. -/
theorem exists_short_rep (M : CompDFA Bool) (hcomp : IsCompleteNat M.lang) (n : ℕ) :
    ∃ x ∈ M.lang, fibVal x = n ∧ x.length ≤ M.numStates + fibLen n := by
  have hex : ∃ L : ℕ, ∃ x ∈ M.lang, fibVal x = n ∧ x.length = L := by
    obtain ⟨x, hx, hfv⟩ := hcomp n
    exact ⟨x.length, x, hx, hfv, rfl⟩
  classical
  let L := Nat.find hex
  obtain ⟨x, hx, hfv, hlen⟩ := Nat.find_spec hex
  refine ⟨x, hx, hfv, ?_⟩
  obtain ⟨k, hkx⟩ := exists_replicate_false_append_strip x
  have hstrip_le : (stripLeadingZeros x).length ≤ fibLen n :=
    length_stripLeadingZeros_le_fibLen hfv
  have hk_lt : k < M.numStates := by
    by_contra hge
    have hle : M.numStates ≤ k := by omega
    let f : Fin (M.numStates + 1) → Fin M.numStates :=
      fun i ↦ M.toDFA.eval (List.replicate i.val false)
    have hcard : Fintype.card (Fin M.numStates) < Fintype.card (Fin (M.numStates + 1)) := by
      simp
    obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    have hlt_or : i.val < j.val ∨ j.val < i.val := by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
      · exact .inl h
      · exact .inr h
    suffices hshort : ∀ a b : Fin (M.numStates + 1), a.val < b.val → f a = f b → False by
      rcases hlt_or with h | h
      · exact hshort i j h heq
      · exact hshort j i h heq.symm
    intro a b hab hfab
    let k' := k - (b.val - a.val)
    let x' := List.replicate k' false ++ stripLeadingZeros x
    have hx'_len : x'.length < L := by
      have hx_len := congrArg List.length hkx
      simp only [List.length_append, List.length_replicate] at hx_len
      simp only [x', List.length_append, List.length_replicate]
      omega
    have hx'_fv : fibVal x' = n := by
      simp only [x', fibVal_replicate_false_append, fibVal_stripLeadingZeros, hfv]
    have hx'_mem : x' ∈ M.lang := by
      change M.toDFA.eval x' ∈ M.toDFA.accept
      have hx_acc : M.toDFA.eval x ∈ M.toDFA.accept := hx
      have hsplit1 : x = List.replicate b.val false ++
          (List.replicate (k - b.val) false ++ stripLeadingZeros x) := by
        rw [hkx, ← List.append_assoc, ← List.replicate_add]
        congr 2; omega
      have hsplit2 : x' = List.replicate a.val false ++
          (List.replicate (k - b.val) false ++ stripLeadingZeros x) := by
        simp only [x', ← List.append_assoc, ← List.replicate_add]
        congr 2; omega
      rw [hsplit2, DFA.eval, DFA.evalFrom_of_append]
      change M.toDFA.evalFrom (f a) _ ∈ M.toDFA.accept
      rw [hfab]
      rw [hsplit1, DFA.eval, DFA.evalFrom_of_append] at hx_acc
      exact hx_acc
    exact Nat.find_min hex hx'_len ⟨x', hx'_mem, hx'_fv, rfl⟩
  have hx_len := congrArg List.length hkx
  simp only [List.length_append, List.length_replicate] at hx_len
  omega

/-! ## Product automaton and uniform 3-action layered-DAG DP -/

/-- State equivalence `Option (Fin S) ≃ Fin (S + 1)` (`none ↦ 0`, `some q ↦ q.val + 1`). -/
@[expose]
def finderOptEquiv (S : ℕ) : Option (Fin S) ≃ Fin (S + 1) where
  toFun
    | none => ⟨0, by omega⟩
    | some q => ⟨q.val + 1, by omega⟩
  invFun i := if h : i.val = 0 then none else some ⟨i.val - 1, by omega⟩
  left_inv o := by cases o <;> simp
  right_inv i := by
    by_cases h : i.val = 0
    · ext; simp [h]
    · ext; simp [h]; omega

/-- Product state count `K = (M.numStates + 1) * 50` for the representation-finding layered DAG
(combining `Option (Fin M.numStates)` with `Option (FibCarry 1)` via `fibCarryEquiv 1`). -/
@[expose]
def finderWidth (M : CompDFA Bool) : ℕ :=
  (M.numStates + 1) * ((6 * 1 + 1) * (6 * 1 + 1) + 1)

theorem finderWidth_pos (M : CompDFA Bool) : 0 < finderWidth M := by
  unfold finderWidth; omega

/-- Product state equivalence `Option (Fin M.numStates) × Option (FibCarry 1) ≃ Fin K`. -/
@[expose]
def finderStateEquiv (M : CompDFA Bool) :
    Option (Fin M.numStates) × Option (FibCarry 1) ≃ Fin (finderWidth M) :=
  ((finderOptEquiv M.numStates).prodCongr (fibCarryEquiv 1)).trans finProdFinEquiv

/-- Initial product state: `(none, some (FibCarry.zero 1))`. -/
@[expose]
def finderStart (M : CompDFA Bool) : Fin (finderWidth M) :=
  finderStateEquiv M (none, some (FibCarry.zero 1))

/-- Accepting predicate on product states: zero carry `c.val = 0` and `M` accepts (either `some q`
with `M.accept q = true`, or `none` when `M.accept M.start = true` for `x = []`). -/
@[expose]
def finderAccept (M : CompDFA Bool) (s : Fin (finderWidth M)) : Bool :=
  match (finderStateEquiv M).symm s with
  | (none, some c) => decide (c.val = 0) && M.accept M.start
  | (some q, some c) => decide (c.val = 0) && M.accept q
  | (_, none) => false

/-- Helper stepping the `M`-component of the product state (starting from `M.start` when `none`). -/
@[expose]
def finderStepM (M : CompDFA Bool) (om : Option (Fin M.numStates)) (b : Bool) : Fin M.numStates :=
  match om with
  | none => M.step M.start b
  | some q => M.step q b

/-- Uniform 3-action transition function `finderStep M s yBit act`:
- `act = 0`: emit `false`, advance `M` on `false` (starting from `M.start` if `none`).
- `act = 1`: emit `true`, advance `M` on `true` (starting from `M.start` if `none`).
- `act = 2`: skip virtual leading `false` (valid only when `om = none`; returns invalid `K`
  when `om = some _`).
Returns the next state index `< K`, or `K` when the action is invalid. -/
@[expose]
def finderStep (M : CompDFA Bool) (s : Fin (finderWidth M)) (yBit : Bool) (act : Fin 3) : ℕ :=
  let (om, oc) := (finderStateEquiv M).symm s
  match act.val with
  | 0 =>
      let oc' := (fibZeroSumDFA 1).step oc (boolPairDiff (false, yBit))
      (finderStateEquiv M (some (finderStepM M om false), oc')).val
  | 1 =>
      let oc' := (fibZeroSumDFA 1).step oc (boolPairDiff (true, yBit))
      (finderStateEquiv M (some (finderStepM M om true), oc')).val
  | _ =>
      match om with
      | none =>
          let oc' := (fibZeroSumDFA 1).step oc (boolPairDiff (false, yBit))
          (finderStateEquiv M (none, oc')).val
      | some _ => finderWidth M

theorem finderStep_le (M : CompDFA Bool) (s : Fin (finderWidth M)) (yBit : Bool) (act : Fin 3) :
    finderStep M s yBit act ≤ finderWidth M := by
  unfold finderStep
  rcases (finderStateEquiv M).symm s with ⟨om, oc⟩
  rcases act with ⟨a, ha⟩
  match a with
  | 0 => exact le_of_lt (Fin.isLt _)
  | 1 => exact le_of_lt (Fin.isLt _)
  | 2 => cases om <;> simp [le_of_lt (Fin.isLt _)]

/-- Flat transition table of length `6 * K`, storing `finderStep M s yBit act` at
`6 * s + 3 * yBit.toNat + act`. -/
@[expose]
def finderTransTable (M : CompDFA Bool) : List ℕ :=
  (List.range (6 * finderWidth M)).map fun idx ↦
    let s := idx / 6
    let rem := idx % 6
    let yBit := decide (3 ≤ rem)
    let act := rem % 3
    if hs : s < finderWidth M then
      finderStep M ⟨s, hs⟩ yBit ⟨act, by omega⟩
    else finderWidth M

/-- Flat acceptance table of length `K`, storing `1` if `finderAccept M s` else `0`. -/
@[expose]
def finderAccTable (M : CompDFA Bool) : List ℕ :=
  (List.range (finderWidth M)).map fun s ↦
    if hs : s < finderWidth M then (finderAccept M ⟨s, hs⟩).toNat else 0

theorem length_finderTransTable (M : CompDFA Bool) :
    (finderTransTable M).length = 6 * finderWidth M := by
  simp [finderTransTable]

theorem length_finderAccTable (M : CompDFA Bool) :
    (finderAccTable M).length = finderWidth M := by
  simp [finderAccTable]

theorem getElem_finderTransTable (M : CompDFA Bool) (s : Fin (finderWidth M)) (yBit : Bool)
    (act : Fin 3) :
    (finderTransTable M)[6 * s.val + 3 * yBit.toNat + act.val]'(by
      rw [length_finderTransTable]; cases yBit <;> simp <;> omega) =
      finderStep M s yBit act := by
  simp only [finderTransTable, List.getElem_map, List.getElem_range]
  have hdiv : (6 * s.val + 3 * yBit.toNat + act.val) / 6 = s.val := by
    cases yBit <;> simp <;> omega
  have hmod : (6 * s.val + 3 * yBit.toNat + act.val) % 6 = 3 * yBit.toNat + act.val := by
    cases yBit <;> simp <;> omega
  have hy : decide (3 ≤ 3 * yBit.toNat + act.val) = yBit := by
    cases yBit <;> simp
  have ha : (3 * yBit.toNat + act.val) % 3 = act.val := by
    cases yBit <;> simp
  simp only [hdiv, hmod, hy, ha, s.isLt, ↓reduceDIte]

theorem getElem_finderAccTable (M : CompDFA Bool) (s : Fin (finderWidth M)) :
    (finderAccTable M)[s.val]'(by rw [length_finderAccTable]; exact s.isLt) =
      (finderAccept M s).toNat := by
  simp [finderAccTable, s.isLt]

theorem mem_finderTransTable_le (M : CompDFA Bool) {v : ℕ} (hv : v ∈ finderTransTable M) :
    v ≤ finderWidth M := by
  rw [List.mem_iff_getElem] at hv
  obtain ⟨idx, hidx, rfl⟩ := hv
  simp only [finderTransTable, List.getElem_map, List.getElem_range]
  split_ifs with hs
  · exact finderStep_le M ⟨idx / 6, hs⟩ (decide (3 ≤ idx % 6)) ⟨idx % 6 % 3, by omega⟩
  · exact le_rfl

theorem mem_finderAccTable_le (M : CompDFA Bool) {v : ℕ} (hv : v ∈ finderAccTable M) :
    v ≤ 1 := by
  rw [List.mem_iff_getElem] at hv
  obtain ⟨idx, hidx, rfl⟩ := hv
  simp only [finderAccTable, List.getElem_map, List.getElem_range]
  split_ifs
  · cases finderAccept M _ <;> simp
  · omega

/-- Single `(s, act)` update of the next DP layer `next : ℕ → ℕ` (recording `1 + 3 * s + act`
in `next s'` whenever `prev s > 0` and `s' = finderStep M s yBit act < K`). -/
@[expose]
def dpApplyEdge (M : CompDFA Bool) (yBit : Bool) (prev : ℕ → ℕ)
    (s : Fin (finderWidth M)) (act : Fin 3) (next : ℕ → ℕ) : ℕ → ℕ :=
  if 0 < prev s.val then
    let s' := finderStep M s yBit act
    if s' < finderWidth M then Function.update next s' (1 + 3 * s.val + act.val) else next
  else next

/-- Update `next` over all `act < a` from a single state `s`. -/
@[expose]
def dpApplyActs (M : CompDFA Bool) (yBit : Bool) (prev : ℕ → ℕ) (s : Fin (finderWidth M)) :
    ℕ → (ℕ → ℕ) → (ℕ → ℕ)
  | 0, next => next
  | a + 1, next =>
      let next' := dpApplyActs M yBit prev s a next
      if ha : a < 3 then dpApplyEdge M yBit prev s ⟨a, ha⟩ next' else next'

/-- Update `next` over all `s < k` for one DP layer transition on `yBit`. -/
@[expose]
def dpStepPrefix (M : CompDFA Bool) (yBit : Bool) (prev : ℕ → ℕ) : ℕ → (ℕ → ℕ)
  | 0 => fun _ ↦ 0
  | k + 1 =>
      let next' := dpStepPrefix M yBit prev k
      if hk : k < finderWidth M then dpApplyActs M yBit prev ⟨k, hk⟩ 3 next' else next'

/-- Full one-layer DP transition on `yBit`. -/
@[expose]
def dpStepLayer (M : CompDFA Bool) (yBit : Bool) (prev : ℕ → ℕ) : ℕ → ℕ :=
  dpStepPrefix M yBit prev (finderWidth M)

/-- Layer `t` of the DP table for input word `y` (`0 ≤ t ≤ y.length`). -/
@[expose]
def dpLayer (M : CompDFA Bool) (y : List Bool) : ℕ → (ℕ → ℕ)
  | 0 => Function.update (fun _ ↦ 0) (finderStart M).val 1
  | t + 1 => dpStepLayer M (y.getD t false) (dpLayer M y t)

theorem dpApplyEdge_of_pos_lt (M : CompDFA Bool) (yBit : Bool) (prev next : ℕ → ℕ)
    (s : Fin (finderWidth M)) (act : Fin 3) (hp : 0 < prev s.val)
    (hlt : finderStep M s yBit act < finderWidth M) :
    dpApplyEdge M yBit prev s act next =
      Function.update next (finderStep M s yBit act) (1 + 3 * s.val + act.val) := by
  unfold dpApplyEdge; simp [hp, hlt]

theorem dpApplyEdge_of_not_lt (M : CompDFA Bool) (yBit : Bool) (prev next : ℕ → ℕ)
    (s : Fin (finderWidth M)) (act : Fin 3) (hnot : ¬ finderStep M s yBit act < finderWidth M) :
    dpApplyEdge M yBit prev s act next = next := by
  unfold dpApplyEdge; by_cases hp : 0 < prev s.val <;> simp [hp, hnot]

theorem dpStepPrefix_succ_eq (M : CompDFA Bool) (yBit : Bool) (prev : ℕ → ℕ) {k : ℕ}
    (hk : k < finderWidth M) :
    dpStepPrefix M yBit prev (k + 1) =
      dpApplyEdge M yBit prev ⟨k, hk⟩ ⟨2, by omega⟩
        (dpApplyEdge M yBit prev ⟨k, hk⟩ ⟨1, by omega⟩
          (dpApplyEdge M yBit prev ⟨k, hk⟩ ⟨0, by omega⟩ (dpStepPrefix M yBit prev k))) := by
  simp only [dpStepPrefix, hk, ↓reduceDIte, dpApplyActs,
    show (0 : ℕ) < 3 by omega, show (1 : ℕ) < 3 by omega, show (2 : ℕ) < 3 by omega]

theorem dpStepPrefix_succ_of_not_pos (M : CompDFA Bool) (yBit : Bool) (prev : ℕ → ℕ) {k : ℕ}
    (hk : k < finderWidth M) (hnp : ¬ 0 < prev k) :
    dpStepPrefix M yBit prev (k + 1) = dpStepPrefix M yBit prev k := by
  rw [dpStepPrefix_succ_eq M yBit prev hk]
  simp only [dpApplyEdge, hnp, ↓reduceIte]

theorem dpLayer_zero (M : CompDFA Bool) (y : List Bool) :
    dpLayer M y 0 = Function.update (fun _ ↦ 0) (finderStart M).val 1 := rfl

theorem dpLayer_succ (M : CompDFA Bool) (y : List Bool) (t : ℕ) :
    dpLayer M y (t + 1) = dpStepLayer M (y.getD t false) (dpLayer M y t) := rfl

/-! ### Invariants of `dpStepLayer` and `dpLayer` -/

private theorem dpApplyEdge_spec (M : CompDFA Bool) (yBit : Bool) (prev next : ℕ → ℕ)
    (s : Fin (finderWidth M)) (act : Fin 3) :
    (∀ u, 0 < dpApplyEdge M yBit prev s act next u ↔
      0 < next u ∨ (0 < prev s.val ∧ finderStep M s yBit act = u ∧ u < finderWidth M)) ∧
    (∀ u, dpApplyEdge M yBit prev s act next u ≠ next u →
      0 < prev s.val ∧ finderStep M s yBit act = u ∧ u < finderWidth M ∧
      dpApplyEdge M yBit prev s act next u = 1 + 3 * s.val + act.val) := by
  by_cases h1 : 0 < prev s.val
  · by_cases h2 : finderStep M s yBit act < finderWidth M
    · have hif : dpApplyEdge M yBit prev s act next =
          Function.update next (finderStep M s yBit act) (1 + 3 * s.val + act.val) := by
        unfold dpApplyEdge; simp [h1, h2]
      rw [hif]
      refine ⟨fun u ↦ ?_, fun u hne ↦ ?_⟩
      · by_cases hu : u = finderStep M s yBit act
        · subst hu; simp [Function.update_self, h1, h2]
        · simp [Function.update_of_ne hu, Ne.symm hu]
      · by_cases hu : u = finderStep M s yBit act
        · subst hu; exact ⟨h1, rfl, h2, Function.update_self _ _ _⟩
        · exfalso; exact hne (Function.update_of_ne hu _ _)
    · have hif : dpApplyEdge M yBit prev s act next = next := by
        unfold dpApplyEdge; simp [h1, h2]
      rw [hif]
      refine ⟨fun u ↦ ?_, fun u hne ↦ (hne rfl).elim⟩
      constructor
      · exact Or.inl
      · rintro (h | ⟨_, rfl, hu⟩)
        · exact h
        · exact (h2 hu).elim
  · have hif : dpApplyEdge M yBit prev s act next = next := by
      unfold dpApplyEdge; simp [h1]
    rw [hif]
    refine ⟨fun u ↦ ?_, fun u hne ↦ (hne rfl).elim⟩
    constructor
    · exact Or.inl
    · rintro (h | ⟨h1', _, _⟩)
      · exact h
      · exact (h1 h1').elim

private theorem dpApplyActs_spec (M : CompDFA Bool) (yBit : Bool) (prev next : ℕ → ℕ)
    (s : Fin (finderWidth M)) : ∀ (a : ℕ), a ≤ 3 →
    (∀ u, 0 < dpApplyActs M yBit prev s a next u ↔
      0 < next u ∨ (0 < prev s.val ∧ ∃ act : Fin 3, act.val < a ∧
        finderStep M s yBit act = u ∧ u < finderWidth M)) ∧
    (∀ u, dpApplyActs M yBit prev s a next u ≠ next u →
      0 < prev s.val ∧ ∃ act : Fin 3, act.val < a ∧
        finderStep M s yBit act = u ∧ u < finderWidth M ∧
        dpApplyActs M yBit prev s a next u = 1 + 3 * s.val + act.val) := by
  intro a
  induction a with
  | zero =>
    intro _; refine ⟨fun u ↦ by simp [dpApplyActs], fun u h ↦ (h rfl).elim⟩
  | succ j ih =>
    intro hle
    have hj3 : j < 3 := by omega
    have ⟨ih1, ih2⟩ := ih (by omega)
    have ⟨he1, he2⟩ := dpApplyEdge_spec M yBit prev (dpApplyActs M yBit prev s j next) s ⟨j, hj3⟩
    simp only [dpApplyActs, hj3, ↓reduceDIte]
    refine ⟨fun u ↦ ?_, fun u hne ↦ ?_⟩
    · rw [he1, ih1]
      constructor
      · rintro ((h | ⟨hp, act, ha, hstep, hu⟩) | ⟨hp, hstep, hu⟩)
        · exact .inl h
        · exact .inr ⟨hp, act, by omega, hstep, hu⟩
        · exact .inr ⟨hp, ⟨j, hj3⟩, by simp, hstep, hu⟩
      · rintro (h | ⟨hp, act, ha, hstep, hu⟩)
        · exact .inl (.inl h)
        · by_cases hja : act.val = j
          · have : act = ⟨j, hj3⟩ := Fin.ext hja
            subst this; exact .inr ⟨hp, hstep, hu⟩
          · exact .inl (.inr ⟨hp, act, by omega, hstep, hu⟩)
    · by_cases hchg : dpApplyEdge M yBit prev s ⟨j, hj3⟩ (dpApplyActs M yBit prev s j next) u ≠
          dpApplyActs M yBit prev s j next u
      · obtain ⟨hp, hstep, hu, hval⟩ := he2 u hchg
        exact ⟨hp, ⟨j, hj3⟩, by simp, hstep, hu, hval⟩
      · push Not at hchg
        rw [hchg] at hne ⊢
        obtain ⟨hp, act, ha, hstep, hu, hval⟩ := ih2 u hne
        exact ⟨hp, act, by omega, hstep, hu, hval⟩

theorem dpStepLayer_spec (M : CompDFA Bool) (yBit : Bool) (prev : ℕ → ℕ) :
    (∀ u, 0 < dpStepLayer M yBit prev u ↔
      u < finderWidth M ∧
      ∃ (s : Fin (finderWidth M)) (act : Fin 3),
        0 < prev s.val ∧ finderStep M s yBit act = u) ∧
    (∀ u, 0 < dpStepLayer M yBit prev u →
      ∃ (s : Fin (finderWidth M)) (act : Fin 3),
        0 < prev s.val ∧ finderStep M s yBit act = u ∧
        dpStepLayer M yBit prev u = 1 + 3 * s.val + act.val) := by
  suffices h : ∀ k ≤ finderWidth M,
      (∀ u, 0 < dpStepPrefix M yBit prev k u ↔
        u < finderWidth M ∧
        ∃ (s : Fin (finderWidth M)) (act : Fin 3),
          s.val < k ∧ 0 < prev s.val ∧ finderStep M s yBit act = u) ∧
      (∀ u, 0 < dpStepPrefix M yBit prev k u →
        ∃ (s : Fin (finderWidth M)) (act : Fin 3),
          s.val < k ∧ 0 < prev s.val ∧ finderStep M s yBit act = u ∧
          dpStepPrefix M yBit prev k u = 1 + 3 * s.val + act.val) by
    obtain ⟨h1, h2⟩ := h (finderWidth M) le_rfl
    refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
    · rw [dpStepLayer, h1]
      constructor
      · rintro ⟨hu, s, act, _, hp, hs⟩; exact ⟨hu, s, act, hp, hs⟩
      · rintro ⟨hu, s, act, hp, hs⟩; exact ⟨hu, s, act, s.isLt, hp, hs⟩
    · obtain ⟨s, act, _, hp, hs, hval⟩ := h2 u hu
      exact ⟨s, act, hp, hs, hval⟩
  intro k
  induction k with
  | zero =>
    intro _; refine ⟨fun u ↦ by simp [dpStepPrefix], fun u h ↦ by simp [dpStepPrefix] at h⟩
  | succ m ih =>
    intro hle
    have hm : m < finderWidth M := by omega
    have ⟨ih1, ih2⟩ := ih (by omega)
    have ⟨ha1, ha2⟩ := dpApplyActs_spec M yBit prev (dpStepPrefix M yBit prev m) ⟨m, hm⟩ 3 le_rfl
    simp only [dpStepPrefix, hm, ↓reduceDIte]
    refine ⟨fun u ↦ ?_, fun u hu ↦ ?_⟩
    · rw [ha1, ih1]
      constructor
      · rintro (⟨hu, s, act, hs, hp, hst⟩ | ⟨hp, act, _, hst, hu⟩)
        · exact ⟨hu, s, act, by omega, hp, hst⟩
        · exact ⟨hu, ⟨m, hm⟩, act, by simp, hp, hst⟩
      · rintro ⟨hu, s, act, hs, hp, hst⟩
        by_cases hsm : s.val = m
        · have : s = ⟨m, hm⟩ := Fin.ext hsm
          subst this; exact .inr ⟨hp, act, act.isLt, hst, hu⟩
        · exact .inl ⟨hu, s, act, by omega, hp, hst⟩
    · by_cases hchg : dpApplyActs M yBit prev ⟨m, hm⟩ 3 (dpStepPrefix M yBit prev m) u ≠
          dpStepPrefix M yBit prev m u
      · obtain ⟨hp, act, _, hst, _, hval⟩ := ha2 u hchg
        exact ⟨⟨m, hm⟩, act, by simp, hp, hst, hval⟩
      · push Not at hchg
        rw [hchg] at hu ⊢
        obtain ⟨s, act, hs, hp, hst, hval⟩ := ih2 u hu
        exact ⟨s, act, by omega, hp, hst, hval⟩

theorem dpLayer_bound (M : CompDFA Bool) (y : List Bool) (t u : ℕ) :
    dpLayer M y t u ≤ 3 * finderWidth M := by
  cases t with
  | zero =>
    simp only [dpLayer]
    by_cases h : u = (finderStart M).val
    · rw [h, Function.update_self]; have := finderWidth_pos M; omega
    · rw [Function.update_of_ne h]; omega
  | succ t' =>
    simp only [dpLayer]
    by_cases hpos : 0 < dpStepLayer M (y.getD t' false) (dpLayer M y t') u
    · obtain ⟨s, act, _, _, hval⟩ := (dpStepLayer_spec M _ _).2 u hpos
      rw [hval]; omega
    · omega

/-- Scan `0 .. k - 1` for an accepting reachable state in `layer` (returns `K` if none). -/
@[expose]
def dpScanAccept (M : CompDFA Bool) (layer : ℕ → ℕ) : ℕ → ℕ
  | 0 => finderWidth M
  | k + 1 =>
      let prev := dpScanAccept M layer k
      if hk : k < finderWidth M then
        if 0 < layer k ∧ finderAccept M ⟨k, hk⟩ = true then k else prev
      else prev

/-- Accepting state found at layer `y.length`. -/
@[expose]
def dpAcceptState (M : CompDFA Bool) (y : List Bool) : ℕ :=
  dpScanAccept M (dpLayer M y y.length) (finderWidth M)

theorem dpScanAccept_zero (M : CompDFA Bool) (layer : ℕ → ℕ) :
    dpScanAccept M layer 0 = finderWidth M := rfl

theorem dpScanAccept_succ_of_hit (M : CompDFA Bool) (layer : ℕ → ℕ) {k : ℕ}
    (hk : k < finderWidth M) (hp : 0 < layer k) (ha : finderAccept M ⟨k, hk⟩ = true) :
    dpScanAccept M layer (k + 1) = k := by
  simp [dpScanAccept, hk, hp, ha]

theorem dpScanAccept_succ_of_not_acc (M : CompDFA Bool) (layer : ℕ → ℕ) {k : ℕ}
    (hk : k < finderWidth M) (ha : finderAccept M ⟨k, hk⟩ = false) :
    dpScanAccept M layer (k + 1) = dpScanAccept M layer k := by
  simp [dpScanAccept, hk, ha]

theorem dpScanAccept_succ_of_not_pos (M : CompDFA Bool) (layer : ℕ → ℕ) {k : ℕ}
    (hk : k < finderWidth M) (hp : ¬ 0 < layer k) :
    dpScanAccept M layer (k + 1) = dpScanAccept M layer k := by
  simp [dpScanAccept, hk, hp]

theorem dpAcceptState_eq (M : CompDFA Bool) (y : List Bool) :
    dpAcceptState M y = dpScanAccept M (dpLayer M y y.length) (finderWidth M) := rfl

theorem dpScanAccept_spec (M : CompDFA Bool) (layer : ℕ → ℕ) : ∀ k ≤ finderWidth M,
    (dpScanAccept M layer k < finderWidth M →
      0 < layer (dpScanAccept M layer k) ∧
      ∀ hlt : dpScanAccept M layer k < finderWidth M,
        finderAccept M ⟨dpScanAccept M layer k, hlt⟩ = true) ∧
    ((∃ s : Fin (finderWidth M), s.val < k ∧ 0 < layer s.val ∧ finderAccept M s = true) →
      dpScanAccept M layer k < finderWidth M) := by
  intro k
  induction k with
  | zero =>
    intro _; refine ⟨fun h ↦ by simp [dpScanAccept] at h, fun ⟨_, h, _, _⟩ ↦ by omega⟩
  | succ m ih =>
    intro hle
    have hm : m < finderWidth M := by omega
    have ⟨ih1, ih2⟩ := ih (by omega)
    simp only [dpScanAccept, hm, ↓reduceDIte]
    split_ifs with hcond
    · refine ⟨fun _ ↦ ⟨hcond.1, fun _ ↦ hcond.2⟩, fun _ ↦ hm⟩
    · refine ⟨ih1, ?_⟩
      rintro ⟨s, hs, hl, ha⟩
      by_cases hsm : s.val = m
      · exfalso
        have : s = ⟨m, hm⟩ := Fin.ext hsm
        subst this; exact hcond ⟨hl, ha⟩
      · exact ih2 ⟨s, by omega, hl, ha⟩

/-- Backtrack `steps` layers starting from `(t, cur)` producing emitted bits in reverse
(LSB-first) order. -/
@[expose]
def dpBacktrackRev (M : CompDFA Bool) (y : List Bool) : ℕ → ℕ → List Bool
  | 0, _ => []
  | t + 1, cur =>
      let code := dpLayer M y (t + 1) cur
      let prev := (code - 1) / 3
      let act := (code - 1) % 3
      let rest := dpBacktrackRev M y t prev
      if act = 0 then false :: rest
      else if act = 1 then true :: rest
      else rest

/-- Representation found by the layered-DAG DP for input `n : ℕ`. -/
@[expose]
def dpFindRep (M : CompDFA Bool) (n : ℕ) : List Bool :=
  let y := List.replicate M.numStates false ++ greedyBits n
  (dpBacktrackRev M y y.length (dpAcceptState M y)).reverse

theorem dpBacktrackRev_zero (M : CompDFA Bool) (y : List Bool) (cur : ℕ) :
    dpBacktrackRev M y 0 cur = [] := rfl

theorem dpBacktrackRev_succ (M : CompDFA Bool) (y : List Bool) (t cur : ℕ) :
    dpBacktrackRev M y (t + 1) cur =
      let code := dpLayer M y (t + 1) cur
      let rest := dpBacktrackRev M y t ((code - 1) / 3)
      if (code - 1) % 3 = 0 then false :: rest
      else if (code - 1) % 3 = 1 then true :: rest
      else rest := rfl

theorem dpFindRep_eq (M : CompDFA Bool) (n : ℕ) :
    let y := List.replicate M.numStates false ++ greedyBits n
    dpFindRep M n = (dpBacktrackRev M y y.length (dpAcceptState M y)).reverse := rfl

/-! ### Correctness of `dpFindRep` -/

private theorem finderStep_semantics (M : CompDFA Bool) (s : Fin (finderWidth M)) (yBit : Bool)
    (act : Fin 3) (s' : Fin (finderWidth M)) (hstep : finderStep M s yBit act = s'.val) :
    let om := ((finderStateEquiv M).symm s).1
    let oc := ((finderStateEquiv M).symm s).2
    let om' := ((finderStateEquiv M).symm s').1
    let oc' := ((finderStateEquiv M).symm s').2
    match act.val with
    | 0 =>
        om' = some (finderStepM M om false) ∧
        oc' = (fibZeroSumDFA 1).step oc (boolPairDiff (false, yBit))
    | 1 =>
        om' = some (finderStepM M om true) ∧
        oc' = (fibZeroSumDFA 1).step oc (boolPairDiff (true, yBit))
    | _ =>
        om = none ∧ om' = none ∧
        oc' = (fibZeroSumDFA 1).step oc (boolPairDiff (false, yBit)) := by
  rcases act with ⟨a, ha⟩
  unfold finderStep at hstep
  dsimp only at hstep ⊢
  rcases hs_eq : (finderStateEquiv M).symm s with ⟨om, oc⟩
  rw [hs_eq] at hstep
  match a with
  | 0 =>
    dsimp only at hstep ⊢
    have hfin : finderStateEquiv M
        (some (finderStepM M om false),
          (fibZeroSumDFA 1).step oc (boolPairDiff (false, yBit))) = s' := Fin.ext hstep
    rw [← hfin, Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  | 1 =>
    dsimp only at hstep ⊢
    have hfin : finderStateEquiv M
        (some (finderStepM M om true),
          (fibZeroSumDFA 1).step oc (boolPairDiff (true, yBit))) = s' := Fin.ext hstep
    rw [← hfin, Equiv.symm_apply_apply]
    exact ⟨rfl, rfl⟩
  | 2 =>
    dsimp only at hstep ⊢
    cases om with
    | none =>
      have hfin : finderStateEquiv M
          (none, (fibZeroSumDFA 1).step oc (boolPairDiff (false, yBit))) = s' := Fin.ext hstep
      rw [← hfin, Equiv.symm_apply_apply]
      exact ⟨rfl, rfl, rfl⟩
    | some q =>
      change finderWidth M = s'.val at hstep
      exfalso; have := s'.isLt; omega

private theorem dpBacktrackRev_sound (M : CompDFA Bool) (y : List Bool) :
    ∀ (t : ℕ), t ≤ y.length → ∀ (cur : Fin (finderWidth M)),
      0 < dpLayer M y t cur.val →
      let x := (dpBacktrackRev M y t cur.val).reverse
      let om := ((finderStateEquiv M).symm cur).1
      let oc := ((finderStateEquiv M).symm cur).2
      x.length ≤ t ∧
      (match om with
       | none => x = []
       | some q => x ≠ [] ∧ M.toDFA.eval x = q) ∧
      oc = (fibZeroSumDFA 1).eval
        (List.zipWith (fun a b ↦ boolPairDiff (a, b))
          (List.replicate (t - x.length) false ++ x) (y.take t)) := by
  intro t
  induction t with
  | zero =>
    intro _ cur hpos
    have hcur : cur = finderStart M := by
      simp only [dpLayer] at hpos
      by_cases h : cur.val = (finderStart M).val
      · exact Fin.ext h
      · rw [Function.update_of_ne h] at hpos; omega
    subst hcur
    simp only [dpBacktrackRev, List.reverse_nil, finderStart, Equiv.symm_apply_apply,
      List.length_nil, Nat.sub_zero, List.replicate_zero, List.nil_append, List.take_zero,
      List.zipWith_nil_right]
    exact ⟨le_rfl, trivial, rfl⟩
  | succ k ih =>
    intro hle cur hpos
    obtain ⟨prev, act, hprev_pos, hstep, hcode⟩ := (dpStepLayer_spec M _ _).2 cur.val hpos
    have hdiv : (dpLayer M y (k + 1) cur.val - 1) / 3 = prev.val := by
      simp only [dpLayer]; rw [hcode]; omega
    have hmod : (dpLayer M y (k + 1) cur.val - 1) % 3 = act.val := by
      simp only [dpLayer]; rw [hcode]; omega
    have ⟨hlen_p, hom_p, hoc_p⟩ := ih (by omega) prev hprev_pos
    have hsem := finderStep_semantics M prev (y.getD k false) act cur hstep
    have hytake : y.take (k + 1) = y.take k ++ [y.getD k false] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < y.length)]
    have hlen_take : (y.take k).length = k := by simp; omega
    dsimp only at hsem hom_p hoc_p ⊢
    generalize hpm : ((finderStateEquiv M).symm prev).1 = om at hom_p hsem
    generalize hpc : ((finderStateEquiv M).symm prev).2 = oc at hoc_p hsem
    generalize hcm : ((finderStateEquiv M).symm cur).1 = om' at hsem ⊢
    generalize hcc : ((finderStateEquiv M).symm cur).2 = oc' at hsem ⊢
    simp only [dpBacktrackRev, hdiv, hmod]
    rcases act with ⟨a, ha⟩
    match a with
    | 0 =>
      simp only [↓reduceIte, List.reverse_cons]
      obtain ⟨rfl, rfl⟩ := hsem
      set x0 := (dpBacktrackRev M y k prev.val).reverse
      refine ⟨by simp; omega, ⟨by simp, ?_⟩, ?_⟩
      · cases om with
        | none =>
          rw [hom_p]; rfl
        | some q =>
          rw [DFA.eval, DFA.evalFrom_of_append]
          change M.step (M.toDFA.eval x0) false = M.step q false
          rw [hom_p.2]
      · have hpad : List.replicate (k + 1 - (x0 ++ [false]).length) false ++ (x0 ++ [false]) =
            (List.replicate (k - x0.length) false ++ x0) ++ [false] := by
          have : k + 1 - (x0 ++ [false]).length = k - x0.length := by simp
          rw [this, List.append_assoc]
        rw [hpad, hytake, List.zipWith_append (by simp; omega), DFA.eval, DFA.evalFrom_of_append]
        change (fibZeroSumDFA 1).step oc (boolPairDiff (false, y.getD k false)) =
          (fibZeroSumDFA 1).step ((fibZeroSumDFA 1).eval _) (boolPairDiff (false, y.getD k false))
        rw [hoc_p]
    | 1 =>
      simp only [one_ne_zero, ↓reduceIte, List.reverse_cons]
      obtain ⟨rfl, rfl⟩ := hsem
      set x0 := (dpBacktrackRev M y k prev.val).reverse
      refine ⟨by simp; omega, ⟨by simp, ?_⟩, ?_⟩
      · cases om with
        | none =>
          rw [hom_p]; rfl
        | some q =>
          rw [DFA.eval, DFA.evalFrom_of_append]
          change M.step (M.toDFA.eval x0) true = M.step q true
          rw [hom_p.2]
      · have hpad : List.replicate (k + 1 - (x0 ++ [true]).length) false ++ (x0 ++ [true]) =
            (List.replicate (k - x0.length) false ++ x0) ++ [true] := by
          have : k + 1 - (x0 ++ [true]).length = k - x0.length := by simp
          rw [this, List.append_assoc]
        rw [hpad, hytake, List.zipWith_append (by simp; omega), DFA.eval, DFA.evalFrom_of_append]
        change (fibZeroSumDFA 1).step oc (boolPairDiff (true, y.getD k false)) =
          (fibZeroSumDFA 1).step ((fibZeroSumDFA 1).eval _) (boolPairDiff (true, y.getD k false))
        rw [hoc_p]
    | 2 =>
      simp only [OfNat.ofNat_ne_zero, Nat.reduceEqDiff, ↓reduceIte]
      obtain ⟨rfl, rfl, rfl⟩ := hsem
      have hx0 : (dpBacktrackRev M y k prev.val).reverse = [] := hom_p
      refine ⟨by rw [hx0]; simp, hx0, ?_⟩
      have hpad : List.replicate (k + 1 - ([] : List Bool).length) false ++ [] =
          (List.replicate (k - ([] : List Bool).length) false ++ []) ++ [false] := by
        simp [List.replicate_succ']
      rw [hx0, hpad, hytake, List.zipWith_append (by simp; omega), DFA.eval, DFA.evalFrom_of_append]
      rw [hx0] at hoc_p
      change (fibZeroSumDFA 1).step oc (boolPairDiff (false, y.getD k false)) =
        (fibZeroSumDFA 1).step ((fibZeroSumDFA 1).eval _) (boolPairDiff (false, y.getD k false))
      rw [hoc_p]

private theorem dpLayer_complete_path (M : CompDFA Bool) (y : List Bool) (x : List Bool)
    (hx_len : x.length ≤ y.length) :
    let p := y.length - x.length
    let om : Option (Fin M.numStates) := if x = [] then none else some (M.toDFA.eval x)
    let oc := (fibZeroSumDFA 1).eval
      (List.zipWith (fun a b ↦ boolPairDiff (a, b)) (List.replicate p false ++ x) y)
    0 < dpLayer M y y.length (finderStateEquiv M (om, oc)).val := by
  suffices h : ∀ (t : ℕ), t ≤ y.length → ∀ (p : ℕ) (x : List Bool),
      p + x.length = t →
      let om : Option (Fin M.numStates) := if x = [] then none else some (M.toDFA.eval x)
      let oc := (fibZeroSumDFA 1).eval
        (List.zipWith (fun a b ↦ boolPairDiff (a, b)) (List.replicate p false ++ x) (y.take t))
      0 < dpLayer M y t (finderStateEquiv M (om, oc)).val by
    have h1 := h y.length le_rfl (y.length - x.length) x (by omega)
    simpa [List.take_length] using h1
  intro t
  induction t with
  | zero =>
    intro _ p x hpx
    have hp0 : p = 0 := by omega
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0; subst hx0
    simp only [↓reduceIte, List.replicate_zero, List.nil_append, List.take_zero,
      List.zipWith_nil_right, dpLayer]
    change 0 < Function.update (fun _ ↦ 0) (finderStart M).val 1 (finderStart M).val
    rw [Function.update_self]; omega
  | succ k ih =>
    intro hle p x hpx
    have hytake : y.take (k + 1) = y.take k ++ [y.getD k false] := by
      rw [List.take_succ_eq_append_getElem (by omega)]
      congr 2
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : k < y.length)]
    rw [dpLayer, (dpStepLayer_spec M _ _).1]
    refine ⟨Fin.isLt _, ?_⟩
    cases x using List.reverseRecOn with
    | nil =>
      have hp_pos : 1 ≤ p := by simp at hpx; omega
      let s0 := finderStateEquiv M (none, (fibZeroSumDFA 1).eval
        (List.zipWith (fun a b ↦ boolPairDiff (a, b))
          (List.replicate (p - 1) false ++ []) (y.take k)))
      refine ⟨s0, ⟨2, by omega⟩, ?_, ?_⟩
      · simpa [s0] using ih (by omega) (p - 1) [] (by simp at hpx ⊢; omega)
      · unfold finderStep
        simp only [s0, Equiv.symm_apply_apply, ↓reduceIte]
        congr 2
        have hrep : List.replicate p false ++ [] =
            (List.replicate (p - 1) false ++ []) ++ [false] := by
          have : p = (p - 1) + 1 := by omega
          conv_lhs => rw [this, List.replicate_succ']
          simp
        rw [hrep, hytake, List.zipWith_append (by simp at hpx ⊢; omega),
          DFA.eval, DFA.evalFrom_of_append]
        rfl
    | append_singleton xs b =>
      let om0 : Option (Fin M.numStates) := if xs = [] then none else some (M.toDFA.eval xs)
      let oc0 := (fibZeroSumDFA 1).eval
        (List.zipWith (fun a b ↦ boolPairDiff (a, b)) (List.replicate p false ++ xs) (y.take k))
      let s0 := finderStateEquiv M (om0, oc0)
      let act : Fin 3 := if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
      refine ⟨s0, act, ih (by omega) p xs (by simp at hpx; omega), ?_⟩
      have hne : xs ++ [b] ≠ [] := by simp
      have hstep_m : finderStepM M om0 b = M.toDFA.eval (xs ++ [b]) := by
        cases xs with
        | nil => simp [om0, finderStepM]; rfl
        | cons a as =>
          simp only [om0, reduceCtorEq, ↓reduceIte, finderStepM]
          rw [DFA.eval, DFA.evalFrom_of_append]
          rfl
      have hstep_c : (fibZeroSumDFA 1).step oc0 (boolPairDiff (b, y.getD k false)) =
          (fibZeroSumDFA 1).eval (List.zipWith (fun a b ↦ boolPairDiff (a, b))
            (List.replicate p false ++ (xs ++ [b])) (y.take (k + 1))) := by
        rw [← List.append_assoc, hytake, List.zipWith_append (by simp at hpx ⊢; omega),
          DFA.eval, DFA.evalFrom_of_append]
        rfl
      cases b with
      | false =>
        simp only [act, Bool.false_eq_true, ↓reduceIte, finderStep, s0, Equiv.symm_apply_apply,
          hne, hstep_m, hstep_c]
      | true =>
        simp only [act, ↓reduceIte, finderStep, s0, Equiv.symm_apply_apply, hne, hstep_m, hstep_c]

private theorem boolPairDiff_zipWith_spec {u v : List Bool} (hlen : u.length = v.length) :
    (∀ d ∈ List.zipWith (fun a b ↦ boolPairDiff (a, b)) u v, |d| ≤ (1 : ℤ)) ∧
    fibValℤ (List.zipWith (fun a b ↦ boolPairDiff (a, b)) u v) =
      (fibVal u : ℤ) - (fibVal v : ℤ) := by
  constructor
  · intro d hd
    rw [List.mem_iff_getElem] at hd
    obtain ⟨i, hi, rfl⟩ := hd
    have hi1 : i < u.length := by simp at hi; omega
    have hi2 : i < v.length := by simp at hi; omega
    rw [List.getElem_zipWith]
    cases u[i] <;> cases v[i] <;> decide
  · have hmap : List.zipWith (fun a b ↦ boolPairDiff (a, b)) u v =
        List.zipWith (· - ·) (u.map (fun b ↦ if b then (1 : ℤ) else 0))
          (v.map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      apply List.ext_getElem (by simp [hlen])
      intro i hi1 hi2
      have hiu : i < u.length := by simp at hi1; omega
      have hiv : i < v.length := by simp at hi1; omega
      rw [List.getElem_zipWith, List.getElem_zipWith, List.getElem_map, List.getElem_map]
      cases u[i] <;> cases v[i] <;> rfl
    rw [hmap, fibValℤ_zipWith_sub (by simp [hlen]), fibValℤ_map_bool, fibValℤ_map_bool]

/-- When `M` is complete, `dpAcceptState M y` finds a valid reachable accepting product state
at the final layer for `y = List.replicate M.numStates false ++ greedyBits n`. -/
theorem dpAcceptState_spec (M : CompDFA Bool) (hcomp : IsCompleteNat M.lang) (n : ℕ) :
    let y := List.replicate M.numStates false ++ greedyBits n
    dpAcceptState M y < finderWidth M ∧
    0 < dpLayer M y y.length (dpAcceptState M y) ∧
    ∀ (hlt : dpAcceptState M y < finderWidth M),
      finderAccept M ⟨dpAcceptState M y, hlt⟩ = true := by
  intro y
  have hy_len : y.length = M.numStates + fibLen n := by simp [y, length_greedyBits]
  have hy_fv : fibVal y = n := by simp [y, fibVal_greedyBits]
  obtain ⟨x0, hx0_mem, hx0_fv, hx0_len⟩ := exists_short_rep M hcomp n
  have hacc_ex : ∃ s : Fin (finderWidth M), s.val < finderWidth M ∧
      0 < dpLayer M y y.length s.val ∧ finderAccept M s = true := by
    have hreach := dpLayer_complete_path M y x0 (by omega)
    let p := y.length - x0.length
    let om : Option (Fin M.numStates) := if x0 = [] then none else some (M.toDFA.eval x0)
    have hlen_pad : (List.replicate p false ++ x0).length = y.length := by simp [p]; omega
    have ⟨hbd, hsub⟩ := boolPairDiff_zipWith_spec hlen_pad
    let w := List.zipWith (fun a b ↦ boolPairDiff (a, b)) (List.replicate p false ++ x0) y
    have hfv_eq : fibValℤ w = 0 := by
      rw [hsub, fibVal_replicate_false_append, hx0_fv, hy_fv]; omega
    have hacc_c : w ∈ (fibZeroSumDFA 1).accepts := (mem_fibZeroSumDFA_accepts_iff hbd).mpr hfv_eq
    change ∃ c, (fibZeroSumDFA 1).eval w = some c ∧ c.val = 0 at hacc_c
    obtain ⟨c, heval_c, hc0⟩ := hacc_c
    refine ⟨finderStateEquiv M (om, some c), Fin.isLt _, ?_, ?_⟩
    · rw [← heval_c]; exact hreach
    · simp only [finderAccept, Equiv.symm_apply_apply]
      cases hx0_nil : x0 with
      | nil =>
        simp only [om, hx0_nil, ↓reduceIte, hc0, decide_true, Bool.true_and]
        rw [hx0_nil] at hx0_mem
        exact (CompDFA.mem_lang_nil_iff M).mp hx0_mem
      | cons _ _ =>
        simp only [om, hx0_nil, reduceCtorEq, ↓reduceIte, hc0, decide_true, Bool.true_and]
        exact (CompDFA.mem_lang_iff M _).mp (hx0_nil ▸ hx0_mem)
  have ⟨hscan1, hscan2⟩ := dpScanAccept_spec M (dpLayer M y y.length) (finderWidth M) le_rfl
  have hcur_lt : dpAcceptState M y < finderWidth M := hscan2 hacc_ex
  have ⟨hcur_pos, hcur_acc⟩ := hscan1 hcur_lt
  exact ⟨hcur_lt, hcur_pos, hcur_acc⟩

/-- Main pure correctness theorem for the layered-DAG DP: if `M` is complete, `dpFindRep M n`
belongs to `M.lang` and evaluates to `n` under `fibVal`. -/
theorem dpFindRep_spec (M : CompDFA Bool) (hcomp : IsCompleteNat M.lang) (n : ℕ) :
    dpFindRep M n ∈ M.lang ∧ fibVal (dpFindRep M n) = n := by
  let y := List.replicate M.numStates false ++ greedyBits n
  have hy_fv : fibVal y = n := by simp [y, fibVal_greedyBits]
  have ⟨hcur_lt, hcur_pos, hcur_acc⟩ := dpAcceptState_spec M hcomp n
  let cur : Fin (finderWidth M) := ⟨dpAcceptState M y, hcur_lt⟩
  have hcur_a : finderAccept M cur = true := hcur_acc hcur_lt
  have ⟨hx_len, hom, hoc⟩ := dpBacktrackRev_sound M y y.length le_rfl cur hcur_pos
  set x := (dpBacktrackRev M y y.length cur.val).reverse
  change x ∈ M.lang ∧ fibVal x = n
  rcases hdec : (finderStateEquiv M).symm cur with ⟨om, oc⟩
  rw [hdec] at hom hoc
  simp only [finderAccept, hdec] at hcur_a
  cases oc with
  | none => cases om <;> simp at hcur_a
  | some c =>
    have hc0 : c.val = 0 := by
      cases om <;> simp only [Bool.and_eq_true, decide_eq_true_eq] at hcur_a <;> exact hcur_a.1
    have hmem : x ∈ M.lang := by
      cases om with
      | none =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcur_a
        rw [hom]
        exact (CompDFA.mem_lang_nil_iff M).mpr hcur_a.2
      | some q =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcur_a
        rw [CompDFA.mem_lang_iff, hom.2]
        exact hcur_a.2
    refine ⟨hmem, ?_⟩
    have hlen_pad : (List.replicate (y.length - x.length) false ++ x).length = y.length := by
      simp; omega
    have ⟨hbd, hsub⟩ := boolPairDiff_zipWith_spec hlen_pad
    let w := List.zipWith (fun a b ↦ boolPairDiff (a, b))
      (List.replicate (y.length - x.length) false ++ x) y
    have hacc_w : w ∈ (fibZeroSumDFA 1).accepts := by
      change ∃ c', (fibZeroSumDFA 1).eval w = some c' ∧ c'.val = 0
      rw [List.take_length] at hoc
      exact ⟨c, hoc.symm, hc0⟩
    have hfv0 : fibValℤ w = 0 := (mem_fibZeroSumDFA_accepts_iff hbd).mp hacc_w
    rw [hsub, fibVal_replicate_false_append, hy_fv] at hfv0
    omega

end Papers.arxiv_2309_02765
