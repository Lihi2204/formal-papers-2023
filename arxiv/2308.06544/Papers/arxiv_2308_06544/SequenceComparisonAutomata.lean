module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "Proving properties of
   some greedily-defined integer recurrences via automata theory", arXiv:2308.06544,
   https://arxiv.org/abs/2308.06544, DOI: https://doi.org/10.1016/j.tcs.2023.114363. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_06544.SequenceComparison

import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Explicit Zeckendorf Automata for Comparing Venkatachala and Avdispahić–Zejnulahi

This module formalizes the explicit incomplete deterministic finite automata
(`Automata.PartialFinDFA Bool`) and regularity theorems from Section 5, Remark 7 (lines 551–569) of
Jeffrey Shallit, *Proving properties of some greedily-defined integer recurrences via automata
theory* (`arXiv:2308.06544`), under standard Lean axioms. For each of the four solution sets
relating `azZ` and `venkatachalaF` characterized in `SequenceComparison`, we construct a `4`-,
`5`-, `7`-, or `9`-state incomplete DFA over `Bool` (`5`-, `6`-, `8`-, or `10`-state complete
`FinDFA` via `toFinDFA`) accepting the corresponding most-significant-digit Zeckendorf language
and prove its exact acceptance characterization, regularity, and Myhill–Nerode lower bounds
for Case 3.

## Main declarations

* `azEqVenkatachalaDFA`, `mem_accepts_azEqVenkatachalaDFA_iff`,
  `zeckendorfDigits_mem_accepts_azEqVenkatachalaDFA_iff`,
  `isRegular_accepts_azEqVenkatachalaDFA`: `4`-state unary DFA (`5` complete states) and
  regularity for `azZ n = venkatachalaF n`.
* `azEqVenkatachalaAddSelfDFA`, `mem_accepts_azEqVenkatachalaAddSelfDFA_iff`,
  `zeckendorfDigits_mem_accepts_azEqVenkatachalaAddSelfDFA_iff`,
  `isRegular_accepts_azEqVenkatachalaAddSelfDFA`: `5`-state unary DFA (`6` complete states) and
  regularity for `azZ n = venkatachalaF n + n`.
* `azEqVenkatachalaAddOneDFA`, `mem_accepts_azEqVenkatachalaAddOneDFA_iff`,
  `zeckendorfDigits_mem_accepts_azEqVenkatachalaAddOneDFA_iff`,
  `isRegular_accepts_azEqVenkatachalaAddOneDFA`,
  `no_partialFinDFA_le_six_azEqVenkatachalaAddOne`,
  `no_partialFinDFA_le_six_canon_azEqVenkatachalaAddOne`,
  `no_finDFA_le_seven_azEqVenkatachalaAddOne`: `7`-state unary DFA (`8` complete states),
  regularity, and minimal state-count lower-bound counterexamples (`≥ 7` live / `≥ 8` complete
  states) for `azZ n = venkatachalaF n + 1`.
* `azAddSelfEqVenkatachalaDFA`, `mem_accepts_azAddSelfEqVenkatachalaDFA_iff`,
  `zeckendorfDigits_mem_accepts_azAddSelfEqVenkatachalaDFA_iff`,
  `isRegular_accepts_azAddSelfEqVenkatachalaDFA`: `9`-state unary DFA (`10` complete states) and
  regularity for `azZ n + n = venkatachalaF n`.

## Source correspondence

* `venkat2.tex` (`arXiv:2308.06544`), Section 5, Remark 7
  (lines 551–569): `azEqVenkatachalaDFA`, `mem_accepts_azEqVenkatachalaDFA_iff`,
  `zeckendorfDigits_mem_accepts_azEqVenkatachalaDFA_iff`, `isRegular_accepts_azEqVenkatachalaDFA`,
  `azEqVenkatachalaAddSelfDFA`, `mem_accepts_azEqVenkatachalaAddSelfDFA_iff`,
  `zeckendorfDigits_mem_accepts_azEqVenkatachalaAddSelfDFA_iff`,
  `isRegular_accepts_azEqVenkatachalaAddSelfDFA`, `azEqVenkatachalaAddOneDFA`,
  `mem_accepts_azEqVenkatachalaAddOneDFA_iff`,
  `zeckendorfDigits_mem_accepts_azEqVenkatachalaAddOneDFA_iff`,
  `isRegular_accepts_azEqVenkatachalaAddOneDFA`,
  `no_partialFinDFA_le_six_azEqVenkatachalaAddOne`,
  `no_partialFinDFA_le_six_canon_azEqVenkatachalaAddOne`,
  `no_finDFA_le_seven_azEqVenkatachalaAddOne`, `azAddSelfEqVenkatachalaDFA`,
  `mem_accepts_azAddSelfEqVenkatachalaDFA_iff`,
  `zeckendorfDigits_mem_accepts_azAddSelfEqVenkatachalaDFA_iff`,
  `isRegular_accepts_azAddSelfEqVenkatachalaDFA`.

## Formalization Notes

* Section 5, Remark 7 (lines 553–556 of `venkat2.tex`, `arXiv:2308.06544`): the paper states that
  the sets of `n` satisfying `z(n) = f(n)`, `z(n) = f(n) + n`, `z(n) = f(n) + 1`, and
  `z(n) = f(n) - n` are accepted by automata of `7`, `5`, `6`, and `9` states, respectively.
  Minimal live `PartialFinDFA` (resp. complete `FinDFA`) state counts for both all valid MSD
  Zeckendorf words and canonical leading-`1` words are `(4, 5)`, `(5, 6)`, `(7, 8)`, and
  `(9, 10)`: in particular, Case 1 requires only `4` live (`5` complete) states
  (`azEqVenkatachalaDFA`), while Case 3 (`z(n) = f(n) + 1`) admits no `PartialFinDFA` with `≤ 6`
  states (`no_partialFinDFA_le_six_azEqVenkatachalaAddOne`,
  `no_partialFinDFA_le_six_canon_azEqVenkatachalaAddOne`) and no complete `FinDFA` with `≤ 7`
  states (`no_finDFA_le_seven_azEqVenkatachalaAddOne`). See `Papers/arxiv_2308_06544/README.md`
  (`## Formalization Notes` §5).
-/

public section

namespace Papers.arxiv_2308_06544

open Automata Nat

/-! ### Local Fibonacci and Zeckendorf Helper Lemmas -/

private lemma fib_three_eq : fib 3 = 2 := by decide
private lemma fib_four_eq : fib 4 = 3 := by decide
private lemma fib_five_eq : fib 5 = 5 := by decide
private lemma zeckendorf_one_eq : (1 : ℕ).zeckendorf = [2] := zeckendorf_fib (k := 2) (by decide)
private lemma three_le_fib_of_four_le {k : ℕ} (hk : 4 ≤ k) : 3 ≤ fib k := fib_four_eq ▸ fib_mono hk
private lemma five_le_fib_of_five_le {k : ℕ} (hk : 5 ≤ k) : 5 ≤ fib k := fib_five_eq ▸ fib_mono hk

private lemma fib_sub_one_ne_fib {k : ℕ} (hk : 5 ≤ k) (j : ℕ) : fib k - 1 ≠ fib j := by
  rcases eq_or_lt_of_le hk with rfl | hk6
  · rw [show fib 5 - 1 = 4 by decide]
    rcases lt_or_ge j 5 with hj5 | hj5; · interval_cases j <;> decide
    have := five_le_fib_of_five_le hj5; omega
  · obtain ⟨r, rfl⟩ : ∃ r, k = r + 2 := ⟨k - 2, by omega⟩
    have := fib_add_two (n := r); have := three_le_fib_of_four_le (show 4 ≤ r by omega)
    rcases lt_or_ge j (r + 2) with hjk | hkj
    · have := fib_mono (show j ≤ r + 1 by omega); omega
    · have := fib_mono hkj; omega

private lemma exists_mem_zeckendorf_getLast_of_pos {x : ℕ} (hx : 1 ≤ x) :
    ∃ k₀ : ℕ, k₀ ∈ x.zeckendorf.getLast? := by
  cases hzl : x.zeckendorf with
  | nil => have hsum := sum_zeckendorf_fib x; rw [hzl] at hsum; simp at hsum; omega
  | cons a t => exact ⟨(a :: t).getLast (List.cons_ne_nil a t), List.getLast?_eq_some_getLast _⟩
private lemma one_le_length_zeckendorf {n : ℕ} (hn : 1 ≤ n) : 1 ≤ n.zeckendorf.length := by
  rw [zeckendorf_of_pos hn, List.length_cons]; omega
private lemma dropLast_ne_nil_of_two_le_length {n : ℕ} (hlen : 2 ≤ n.zeckendorf.length) :
    n.zeckendorf.dropLast ≠ [] := fun he ↦ by
  have := @List.length_dropLast _ n.zeckendorf; rw [he] at this; simp at this; omega

private lemma getLast_eq_some_two_of_two_mem_rep :
    ∀ {l : List ℕ}, l.IsZeckendorfRep → 2 ∈ l → l.getLast? = some 2
  | [], _, hm => nomatch hm
  | [c], _, hm => by simp only [List.mem_singleton] at hm; simp [hm]
  | c :: d :: t, hl, hm => by
    have := hl.of_cons.two_le_of_mem List.mem_cons_self
    have := (List.pairwise_cons.mp hl.pairwise_add_two_le).1 d List.mem_cons_self
    simpa using getLast_eq_some_two_of_two_mem_rep hl.of_cons
      ((List.mem_cons.mp hm).resolve_left (by omega))
private lemma getLast_zeckendorf_eq_some_two_of_two_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) :
    n.zeckendorf.getLast? = some 2 :=
  getLast_eq_some_two_of_two_mem_rep (isZeckendorfRep_zeckendorf n) h2
private lemma two_mem_zeckendorf_fib_two_mul_add_one_sub_one {m : ℕ} (hm : 1 ≤ m) :
    2 ∈ (fib (2 * m + 1) - 1).zeckendorf := by
  rw [zeckendorf_fib_two_mul_add_one_sub_one, List.mem_reverse, List.mem_map]
  exact ⟨0, List.mem_range.mpr hm, rfl⟩
private lemma two_notMem_zeckendorf_fib_two_mul_sub_one {m : ℕ} (hm : 1 ≤ m) :
    2 ∉ (fib (2 * m) - 1).zeckendorf := by
  rw [zeckendorf_fib_two_mul_sub_one hm, List.mem_reverse, List.mem_map]; rintro ⟨i, _, hi⟩; omega
private lemma getLast_zeckendorf_odd_of_even_fib_sub_one {m : ℕ} (hm : 2 ≤ m) :
    ∀ k ∈ (fib (2 * m) - 1).zeckendorf.getLast?, Odd k := fun k hk ↦ by
  have hmem := List.mem_of_mem_getLast? hk
  rw [zeckendorf_fib_two_mul_sub_one (by omega), List.mem_reverse, List.mem_map] at hmem
  rcases hmem with ⟨i, _, rfl⟩; exact ⟨i + 1, by omega⟩
private lemma two_notMem_succ_zeckendorf_of_two_mem {x : ℕ} (h2 : 2 ∈ x.zeckendorf) :
    2 ∉ (x + 1).zeckendorf :=
  mem_range_fibSuccShift_iff.mp ⟨fibPredShift x, fibSuccShift_fibPredShift_of_two_mem h2⟩
private lemma two_notMem_zeckendorf_of_getLast_odd {x : ℕ}
    (hodd : ∀ j ∈ x.zeckendorf.getLast?, Odd j) : 2 ∉ x.zeckendorf := fun h2 ↦
  absurd (hodd 2 (Option.mem_def.mpr (getLast_zeckendorf_eq_some_two_of_two_mem h2))) (by decide)

private lemma succ_mem_lower_iff_two_notMem {m : ℕ} :
    m + 1 ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ↔ 2 ∉ m.zeckendorf := by
  rw [← mem_range_fibSuccShift_iff]
  refine ⟨fun ⟨k, hk, heq⟩ ↦ ?_, fun ⟨q, hq⟩ ↦
    ⟨q + 1, Nat.succ_pos q, hq ▸ Beatty.natSeq_goldenRatio_succ q⟩⟩
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Beatty.natSeq_goldenRatio_succ] at heq; exact ⟨q, by omega⟩
private lemma succ_mem_upper_iff_two_mem {m : ℕ} :
    m + 1 ∈ Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 ↔ 2 ∈ m.zeckendorf := by
  have hcov : m + 1 ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 ∪
      Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 := by
    rw [Beatty.natSeq_pos_union Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational]
    exact Nat.le_add_left 1 m
  refine ⟨fun hup ↦ ?_, fun h2 ↦ hcov.resolve_left fun hl ↦ succ_mem_lower_iff_two_notMem.mp hl h2⟩
  by_contra hnot2
  exact Set.disjoint_left.mp
    (Beatty.disjoint_natSeq_pos Beatty.holderConjugate_goldenRatio Real.goldenRatio_irrational)
    (succ_mem_lower_iff_two_notMem.mpr hnot2) hup

/-! ### Unary Zeckendorf DFA Certification Infrastructure -/

private def unaryForbidsDoubleOne (M : PartialFinDFA Bool) : Bool :=
  (List.finRange M.stateCount).all fun q ↦
    match M.step q true with | some q₁ => !(M.step q₁ true).isSome | none => true

private lemma isZeckendorfWord_of_unaryForbidsDoubleOne {M : PartialFinDFA Bool}
    (hforb : unaryForbidsDoubleOne M = true) {q : Fin M.stateCount} {w : List Bool}
    (hw : (M.evalFrom q w).isSome = true) : w.IsZeckendorfWord := by
  dsimp only [unaryForbidsDoubleOne] at hforb; simp only [List.all_eq_true] at hforb
  induction w generalizing q with
  | nil => exact List.isZeckendorfWord_nil
  | cons a u ih =>
    cases u with
    | nil => exact List.isZeckendorfWord_singleton a
    | cons b u' =>
      rw [PartialFinDFA.evalFrom_cons] at hw
      cases h1 : M.step q a with
      | none => simp [h1] at hw
      | some q₁ =>
        simp only [h1] at hw
        refine List.isZeckendorfWord_cons_cons.mpr ⟨?_, ih hw⟩
        cases a <;> cases b <;> try rfl
        have h2 : (M.step q₁ true).isSome = true := by cases hstep2 : M.step q₁ true <;> simp_all
        have hf := hforb q (List.mem_finRange q); simp [h1, h2] at hf

private lemma eval_zeckendorfWord_of_inv {M : PartialFinDFA Bool}
    (Inv : Fin M.stateCount → ℕ → Prop) (hstart : Inv M.start 0)
    (hstep : ∀ q b q' n, Inv q n → M.step q b = some q' →
      (b = true → 2 ∉ n.zeckendorf) → Inv q' (fibSuccShift n + b.toNat))
    {w : List Bool} (hw : w.IsZeckendorfWord) {q : Fin M.stateCount}
    (heval : M.eval w = some q) : Inv q w.fibEval := by
  induction w using List.reverseRecOn generalizing q with
  | nil => rw [PartialFinDFA.eval_nil, Option.some.injEq] at heval; exact heval ▸ hstart
  | append_singleton u b ih =>
    have hu : u.IsZeckendorfWord := (List.isZeckendorfWord_append_singleton_iff.mp hw).1
    rw [PartialFinDFA.eval_def, PartialFinDFA.evalFrom_append_singleton, ← PartialFinDFA.eval_def,
      Option.bind_eq_some_iff] at heval
    rcases heval with ⟨q₀, heval₀, hstep₀⟩
    rw [List.fibEval_append_singleton_of_isZeckendorfWord hw]
    exact hstep q₀ b q u.fibEval (ih hu heval₀) hstep₀
      (by rintro rfl; exact List.two_notMem_zeckendorf_fibEval_of_append_true hw)

private def unaryTotalOnZeckendorf (M : PartialFinDFA Bool)
    (cert : List (Bool × Fin M.stateCount)) : Bool :=
  decide ((false, M.start) ∈ cert) && cert.all fun (pa, q) ↦
    match M.step q false with
    | none => false
    | some qf => decide ((false, qf) ∈ cert) &&
        (pa || match M.step q true with | none => false | some qt => decide ((true, qt) ∈ cert))

private lemma isSome_eval_of_unaryTotalOnZeckendorf {M : PartialFinDFA Bool}
    {cert : List (Bool × Fin M.stateCount)} (htot : unaryTotalOnZeckendorf M cert = true)
    {w : List Bool} (hw : w.IsZeckendorfWord) : (M.eval w).isSome = true := by
  dsimp only [unaryTotalOnZeckendorf] at htot
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Prod.forall] at htot
  rcases htot with ⟨hinit, hall⟩
  suffices ∀ (u : List Bool) (pa : Bool) (q : Fin M.stateCount),
      (pa, q) ∈ cert → (pa :: u).IsZeckendorfWord → (M.evalFrom q u).isSome = true from
    this w false M.start hinit (List.isZeckendorfWord_false_cons.mpr hw)
  intro u; induction u with
  | nil => intros; rfl
  | cons b u' ih =>
    intro pa q hmem hzw
    rcases List.isZeckendorfWord_cons_cons.mp hzw with ⟨hpa, hu'⟩
    have hq := hall pa q hmem
    cases b
    · cases hf : M.step q false with
      | none => simp [hf] at hq
      | some qf =>
        simp only [hf, Bool.and_eq_true, decide_eq_true_eq] at hq
        rw [PartialFinDFA.evalFrom_cons, hf]; exact ih false qf hq.1 hu'
    · obtain rfl : pa = false := by cases pa <;> simp_all
      cases hf : M.step q false with
      | none => simp [hf] at hq
      | some qf =>
        cases ht : M.step q true with
        | none => simp [hf, ht] at hq
        | some qt =>
          simp only [hf, ht, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hq
          rw [PartialFinDFA.evalFrom_cons, ht]; exact ih true qt hq.2 hu'

private lemma mem_accepts_unary_total_of_inv (M : PartialFinDFA Bool) (P : ℕ → Prop)
    (cert : List (Bool × Fin M.stateCount)) (hforb : unaryForbidsDoubleOne M = true)
    (htot : unaryTotalOnZeckendorf M cert = true)
    (Inv : Fin M.stateCount → ℕ → Prop) (hstart : Inv M.start 0)
    (hstep : ∀ q b q' n, Inv q n → M.step q b = some q' →
      (b = true → 2 ∉ n.zeckendorf) → Inv q' (fibSuccShift n + b.toNat))
    (hacc : ∀ q n, Inv q n → (M.accept q = true ↔ P n)) (w : List Bool) :
    w ∈ M.accepts ↔ w.IsZeckendorfWord ∧ P w.fibEval := by
  rw [PartialFinDFA.mem_accepts_iff, PartialFinDFA.evalBool_def]
  refine ⟨fun hev ↦ ?_, fun ⟨hw, hp⟩ ↦ ?_⟩
  · cases hq : M.eval w with
    | none => simp [hq] at hev
    | some q =>
      simp only [hq] at hev
      have hsome : (M.evalFrom M.start w).isSome = true := by rw [← PartialFinDFA.eval_def, hq]; rfl
      exact ⟨isZeckendorfWord_of_unaryForbidsDoubleOne hforb hsome,
        (hacc q w.fibEval (eval_zeckendorfWord_of_inv Inv hstart hstep
          (isZeckendorfWord_of_unaryForbidsDoubleOne hforb hsome) hq)).mp hev⟩
  · have hsome := isSome_eval_of_unaryTotalOnZeckendorf htot hw
    cases hq : M.eval w with
    | none => simp [hq] at hsome
    | some q =>
      exact (hacc q w.fibEval (eval_zeckendorfWord_of_inv Inv hstart hstep hw hq)).mpr hp

/-! ### Case 1: `azZ n = venkatachalaF n` (`4`-state DFA) -/

/-- The `4`-state incomplete deterministic finite automaton over `Bool` accepting valid
most-significant-digit Zeckendorf representations of `n` satisfying `azZ n = venkatachalaF n`. -/
@[expose] def azEqVenkatachalaDFA : PartialFinDFA Bool where
  stateCount := 4
  step q b := match q.val, b with
    | 0, false => some 0 | 0, true => some 1 | 1, false => some 2
    | 2, false => some 3 | 3, false => some 2 | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 1, 2] : List ℕ))

private def azEqVenkatachalaInv (q : Fin 4) (n : ℕ) : Prop := match q.val with
  | 0 => n = 0 | 1 => n = 1
  | 2 => ∃ k ≥ 1, n = fib (2 * k + 1) | _ => ∃ k ≥ 2, n = fib (2 * k)

private lemma eval_fib_zeckendorfDigits (m : ℕ) :
    ∀ j : ℕ, azEqVenkatachalaDFA.evalFrom (if Even m then ⟨3, by decide⟩ else ⟨2, by decide⟩)
      (List.replicate j false) =
        some (if Even (m + j) then ⟨3, by decide⟩ else ⟨2, by decide⟩)
  | 0 => by rw [List.replicate_zero, PartialFinDFA.evalFrom_nil, Nat.add_zero]
  | j + 1 => by
    rw [List.replicate_succ', PartialFinDFA.evalFrom_append_singleton,
      eval_fib_zeckendorfDigits m j]
    dsimp only [Option.bind, azEqVenkatachalaDFA]
    by_cases hev : Even (m + j)
    · have hnot : ¬ Even (m + (j + 1)) := by rw [Nat.even_iff] at hev ⊢; omega
      simp [hev, hnot]
    · have hev' : Even (m + (j + 1)) := by rw [Nat.even_iff] at hev ⊢; omega
      simp [hev, hev']

private lemma zeckendorfDigits_fib_eq {k : ℕ} (hk : 2 ≤ k) :
    zeckendorfDigits (fib k) = true :: List.replicate (k - 2) false := by
  have hpos : 0 < fib k := fib_pos.mpr (by omega)
  have hgf : (fib k).greatestFib = k := greatestFib_fib (show k ≠ 1 by omega)
  have hz : (fib k).zeckendorf = [k] := zeckendorf_fib hk
  rw [zeckendorfDigits_def]; simp only [hpos.ne', ↓reduceIte, hgf, hz]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [show d + 2 - 1 = d + 1 by omega, show d + 2 - 2 = d by omega, List.range_succ,
    List.reverse_append, List.reverse_singleton, List.singleton_append, List.map_cons]
  simp only [List.mem_singleton, decide_true, List.cons.injEq, true_and]
  have hmap : ∀ r : List ℕ, (∀ j ∈ r, j + 2 ≠ d + 2) →
      (r.map fun j ↦ decide (j + 2 = d + 2)) = List.replicate r.length false := by
    intro r hr; induction r with
    | nil => rfl
    | cons a t ih =>
      rw [List.map_cons, decide_eq_false (hr a List.mem_cons_self),
        ih (fun j hj ↦ hr j (List.mem_cons_of_mem a hj)), List.length_cons, List.replicate_succ]
  rw [hmap (List.range d).reverse (fun j hj ↦ by
    rw [List.mem_reverse, List.mem_range] at hj; omega)]; simp

/-- Acceptance characterization for `azEqVenkatachalaDFA` on arbitrary binary words: a word
`w : List Bool` is accepted if and only if `w` is a valid Zeckendorf word whose Fibonacci
evaluation `n = w.fibEval` satisfies `azZ n = venkatachalaF n`. -/
theorem mem_accepts_azEqVenkatachalaDFA_iff (w : List Bool) :
    w ∈ azEqVenkatachalaDFA.accepts ↔
      w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval := by
  rw [azZ_eq_venkatachalaF_iff, PartialFinDFA.mem_accepts_iff, PartialFinDFA.evalBool_def]
  refine ⟨fun hev ↦ ?_, fun ⟨hw, hor⟩ ↦ ?_⟩
  · cases hq : azEqVenkatachalaDFA.eval w with
    | none => simp [hq] at hev
    | some q =>
      simp only [hq] at hev
      have hsome : (azEqVenkatachalaDFA.evalFrom azEqVenkatachalaDFA.start w).isSome = true := by
        rw [← PartialFinDFA.eval_def, hq]; rfl
      have hw : w.IsZeckendorfWord :=
        isZeckendorfWord_of_unaryForbidsDoubleOne (by decide) hsome
      have hinv : azEqVenkatachalaInv q w.fibEval := by
        refine eval_zeckendorfWord_of_inv azEqVenkatachalaInv rfl ?_ hw hq
        intro q₀ b q₁ n hn hstep _
        fin_cases q₀ <;> cases b <;> dsimp only [azEqVenkatachalaDFA] at hstep <;> cases hstep <;>
          simp only [azEqVenkatachalaInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero] at hn ⊢
        · subst hn; simp
        · subst hn; simp
        · subst hn
          exact ⟨1, le_rfl, by simpa [fib_two] using fibSuccShift_fib (k := 2) (by decide)⟩
        · rcases hn with ⟨k, hk1, rfl⟩
          exact ⟨k + 1, by omega, by
            rw [fibSuccShift_fib (by omega), show 2 * (k + 1) = 2 * k + 1 + 1 by omega]⟩
        · rcases hn with ⟨k, hk2, rfl⟩; exact ⟨k, by omega, fibSuccShift_fib (by omega)⟩
      refine ⟨hw, ?_⟩
      fin_cases q <;> simp only [azEqVenkatachalaDFA, decide_eq_true_eq] at hev <;>
        dsimp only [azEqVenkatachalaInv] at hinv
      · exact Or.inl hinv
      · exact Or.inr ⟨0, by simpa using hinv⟩
      · rcases hinv with ⟨k, _, hk⟩; exact Or.inr ⟨k, hk⟩
      · exact absurd hev (by decide)
  · obtain ⟨r, hr⟩ := eq_replicate_false_append_zeckendorfDigits hw
    have h0 : azEqVenkatachalaDFA.step azEqVenkatachalaDFA.start false =
        some azEqVenkatachalaDFA.start := rfl
    rw [hr, azEqVenkatachalaDFA.eval_replicate_append_of_step_start h0 r]
    rcases hor with h0_eq | ⟨k, hk_eq⟩
    · rw [h0_eq, zeckendorfDigits_zero]; rfl
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · rw [hk_eq, Nat.mul_zero, Nat.zero_add, fib_one, zeckendorfDigits_one]; rfl
      · rw [hk_eq, zeckendorfDigits_fib_eq (by omega)]
        obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le' hk_pos
        have h1 : azEqVenkatachalaDFA.step azEqVenkatachalaDFA.start true = some ⟨1, by decide⟩ :=
          rfl
        have h2 : azEqVenkatachalaDFA.step ⟨1, by decide⟩ false = some ⟨2, by decide⟩ := rfl
        rw [show 2 * (d + 1) + 1 - 2 = 2 * d + 1 by omega, List.replicate_succ,
          PartialFinDFA.eval_def, PartialFinDFA.evalFrom_cons, h1]
        dsimp only; rw [PartialFinDFA.evalFrom_cons, h2]; dsimp only
        have hev_step := eval_fib_zeckendorfDigits 3 (2 * d)
        have hnot3 : ¬ Even 3 := by decide
        have hnot_end : ¬ Even (3 + 2 * d) := by rw [Nat.even_iff]; omega
        simp only [hnot3, hnot_end, ↓reduceIte] at hev_step; rw [hev_step]; rfl

/-- Canonical Zeckendorf-digit specialization for `azEqVenkatachalaDFA`. -/
theorem zeckendorfDigits_mem_accepts_azEqVenkatachalaDFA_iff (n : ℕ) :
    zeckendorfDigits n ∈ azEqVenkatachalaDFA.accepts ↔ azZ n = venkatachalaF n := by
  simpa [fibEval_zeckendorfDigits, isZeckendorfWord_zeckendorfDigits] using
    mem_accepts_azEqVenkatachalaDFA_iff (zeckendorfDigits n)

/-- The MSD Zeckendorf language `{w | w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval}`
accepted by `azEqVenkatachalaDFA` is regular. -/
theorem isRegular_accepts_azEqVenkatachalaDFA : azEqVenkatachalaDFA.accepts.IsRegular :=
  azEqVenkatachalaDFA.isRegular_accepts

/-! ### Case 2: `azZ n = venkatachalaF n + n` (`5`-state DFA) -/

/-- The `5`-state incomplete deterministic finite automaton over `Bool` accepting valid
most-significant-digit Zeckendorf representations of `n` satisfying
`azZ n = venkatachalaF n + n`. -/
@[expose] def azEqVenkatachalaAddSelfDFA : PartialFinDFA Bool where
  stateCount := 5
  step q b := match q.val, b with
    | 0, false => some 0 | 0, true => some 1 | 1, false => some 2
    | 2, false => some 3 | 2, true => some 1 | 3, false => some 2
    | 3, true => some 4 | 4, false => some 2 | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 3, 4] : List ℕ))

private def azEqVenkatachalaAddSelfInv (q : Fin 5) (n : ℕ) : Prop := match q.val with
  | 0 => n = 0 | 1 => 2 ∈ n.zeckendorf ∧ ∀ j ∈ (n.zeckendorf.dropLast).getLast?, Even j
  | 2 => 1 ≤ n ∧ ∀ j ∈ n.zeckendorf.getLast?, Odd j
  | 3 => 1 ≤ n ∧ 2 ∉ n.zeckendorf ∧ ∀ j ∈ n.zeckendorf.getLast?, Even j
  | _ => 2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧
      ∀ j ∈ (n.zeckendorf.dropLast).getLast?, Odd j

private lemma getLast_fibSuccShift_even_of_odd {n : ℕ}
    (hodd : ∀ k ∈ n.zeckendorf.getLast?, Odd k) :
    ∀ k ∈ (fibSuccShift n).zeckendorf.getLast?, Even k := fun k hk ↦ by
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨k₀, hk₀, rfl⟩
  have := Nat.odd_iff.mp (hodd k₀ hk₀); exact Nat.even_iff.mpr (by omega)
private lemma getLast_fibSuccShift_odd_of_even {n : ℕ}
    (heven : ∀ k ∈ n.zeckendorf.getLast?, Even k) :
    ∀ k ∈ (fibSuccShift n).zeckendorf.getLast?, Odd k := fun k hk ↦ by
  rw [zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def, Option.map_eq_some_iff] at hk
  rcases hk with ⟨k₀, hk₀, rfl⟩
  have := Nat.even_iff.mp (heven k₀ hk₀); exact Nat.odd_iff.mpr (by omega)
private lemma pos_of_mem_zeckendorf {n k : ℕ} (h : k ∈ n.zeckendorf) : 1 ≤ n :=
  Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at h
private lemma getLast_fibSuccShift_odd_of_two_mem {n : ℕ} (h2 : 2 ∈ n.zeckendorf) :
    ∀ k ∈ (fibSuccShift n).zeckendorf.getLast?, Odd k :=
  getLast_fibSuccShift_odd_of_even fun j hj ↦ by
    rw [getLast_zeckendorf_eq_some_two_of_two_mem h2, Option.mem_some_iff] at hj
    exact hj ▸ ⟨1, rfl⟩

private lemma mem_upper_succ_iff_dfa2_acc (n : ℕ) :
    (n = 0 ∨ ∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1) ↔
      n = 0 ∨ (1 ≤ n ∧ 2 ∉ n.zeckendorf ∧ ∀ j ∈ n.zeckendorf.getLast?, Even j) ∨
        (2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧
          ∀ j ∈ (n.zeckendorf.dropLast).getLast?, Odd j) := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp
    · simp only [show (1 = 0) ↔ False by decide, false_or, zeckendorf_one_eq, List.mem_singleton,
        not_true_eq_false, false_and, and_false, List.length_singleton, show ¬ (2 ≤ 1) by decide]
      refine ⟨fun ⟨k, hk, hk1⟩ ↦ ?_, False.elim⟩
      rw [← Beatty.natSeq_def] at hk1
      have := Beatty.natSeq_pos Beatty.holderConjugate_goldenRatio.symm.lt.le hk; omega
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hm1 : 1 ≤ m := by omega
    have hup_iff : (∃ k : ℕ, 1 ≤ k ∧ m + 1 = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊ + 1) ↔
        m ∈ Beatty.natSeq (Real.goldenRatio ^ 2) '' Set.Ioi 0 :=
      ⟨fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, by rw [Beatty.natSeq_def]; omega⟩,
        fun ⟨k, hk, heq⟩ ↦ ⟨k, hk, by rw [← Beatty.natSeq_def, heq]⟩⟩
    simp only [show m + 1 ≠ 0 by omega, false_or, hup_iff,
      Beatty.mem_natSeq_goldenRatio_sq_pos_iff hm1]
    refine ⟨fun hm_odd ↦ ?_, fun hacc ↦ ?_⟩
    · obtain ⟨q, rfl⟩ :=
        mem_range_fibSuccShift_iff.mpr (two_notMem_zeckendorf_of_getLast_odd hm_odd)
      by_cases h2q : 2 ∈ q.zeckendorf
      · left
        have hs_pos : 1 ≤ fibSuccShift (q + 1) := by rw [fibSuccShift_add_one_of_two_mem h2q]; omega
        rw [(fibSuccShift_add_one_of_two_mem h2q).symm]
        exact ⟨hs_pos, mem_range_fibSuccShift_iff.mp ⟨q + 1, rfl⟩,
          getLast_fibSuccShift_even_of_odd ((Beatty.mem_natSeq_goldenRatio_sq_pos_iff (by omega)).mp
            (succ_mem_upper_iff_two_mem.mpr h2q))⟩
      · right
        have hq_pos : 1 ≤ q := by
          rcases Nat.eq_zero_or_pos q with rfl | hp <;> [simp at hm1; exact hp]
        rw [zeckendorf_fibSuccShift_add_one h2q]
        refine ⟨by simp [one_le_length_zeckendorf hq_pos], by simp, ?_⟩
        rwa [List.dropLast_concat, ← zeckendorf_fibSuccShift]
    · rcases hacc with ⟨_, hn_not2, hn_ev⟩ | ⟨_, hn_2, hn_drop_odd⟩
      · obtain ⟨r, hr⟩ := mem_range_fibSuccShift_iff.mpr hn_not2
        have hr_pos : 1 ≤ r := by
          rcases Nat.eq_zero_or_pos r with rfl | hp <;> [simp at hr; exact hp]
        have hr_odd : ∀ j ∈ r.zeckendorf.getLast?, Odd j := fun j hj ↦ by
          have hj1 : j + 1 ∈ (m + 1).zeckendorf.getLast? := by
            rw [← hr, zeckendorf_fibSuccShift, List.getLast?_map, Option.mem_def,
              Option.map_eq_some_iff]; exact ⟨j, hj, rfl⟩
          have := Nat.even_iff.mp (hn_ev (j + 1) hj1); exact Nat.odd_iff.mpr (by omega)
        obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le' hr_pos
        have h2q : 2 ∈ q.zeckendorf := succ_mem_upper_iff_two_mem.mp
          ((Beatty.mem_natSeq_goldenRatio_sq_pos_iff (by omega)).mpr hr_odd)
        have hm_eq : m = fibSuccShift q := by have := fibSuccShift_add_one_of_two_mem h2q; omega
        exact hm_eq ▸ getLast_fibSuccShift_odd_of_two_mem h2q
      · have hm_not2 : 2 ∉ m.zeckendorf := fun h2m ↦ two_notMem_succ_zeckendorf_of_two_mem h2m hn_2
        obtain ⟨q, rfl⟩ := mem_range_fibSuccShift_iff.mpr hm_not2
        have hnot2_q : 2 ∉ q.zeckendorf := fun h2q ↦
          (mem_range_fibSuccShift_iff.mp ⟨q + 1, fibSuccShift_add_one_of_two_mem h2q⟩) hn_2
        rwa [zeckendorf_fibSuccShift_add_one hnot2_q, List.dropLast_concat,
          ← zeckendorf_fibSuccShift] at hn_drop_odd

/-- Acceptance characterization for `azEqVenkatachalaAddSelfDFA` on arbitrary binary words: a
word `w : List Bool` is accepted if and only if `w` is a valid Zeckendorf word whose Fibonacci
evaluation `n = w.fibEval` satisfies `azZ n = venkatachalaF n + n`. -/
theorem mem_accepts_azEqVenkatachalaAddSelfDFA_iff (w : List Bool) :
    w ∈ azEqVenkatachalaAddSelfDFA.accepts ↔
      w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval + w.fibEval := by
  let cert : List (Bool × Fin 5) := [(false, 0), (true, 1), (false, 2), (false, 3), (true, 4)]
  refine mem_accepts_unary_total_of_inv azEqVenkatachalaAddSelfDFA
    (fun n ↦ azZ n = venkatachalaF n + n) cert (by decide) (by decide)
    azEqVenkatachalaAddSelfInv rfl ?_ ?_ w
  · intro q b q' n hinv hstep hb2
    fin_cases q <;> cases b <;> dsimp only [azEqVenkatachalaAddSelfDFA] at hstep <;>
      cases hstep <;>
      simp only [azEqVenkatachalaAddSelfInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
        at hinv ⊢
    · subst hinv; simp
    · subst hinv; rw [fibSuccShift_zero, zero_add, zeckendorf_one_eq]; simp
    · rcases hinv with ⟨hn2, _⟩
      exact ⟨by have := lt_fibSuccShift (pos_of_mem_zeckendorf hn2); omega,
        getLast_fibSuccShift_odd_of_two_mem hn2⟩
    · rcases hinv with ⟨hn_pos, hodd⟩
      exact ⟨by have := lt_fibSuccShift hn_pos; omega,
        mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩, getLast_fibSuccShift_even_of_odd hodd⟩
    · rcases hinv with ⟨_, hodd⟩
      rw [zeckendorf_fibSuccShift_add_one (hb2 rfl)]
      exact ⟨by simp, by
        rw [List.dropLast_concat, ← zeckendorf_fibSuccShift]
        exact getLast_fibSuccShift_even_of_odd hodd⟩
    · rcases hinv with ⟨hn_pos, _, hev⟩
      exact ⟨by have := lt_fibSuccShift hn_pos; omega, getLast_fibSuccShift_odd_of_even hev⟩
    · rcases hinv with ⟨hn_pos, _, hev⟩
      rw [zeckendorf_fibSuccShift_add_one (hb2 rfl)]
      exact ⟨by simp [one_le_length_zeckendorf hn_pos], by simp, by
        rw [List.dropLast_concat, ← zeckendorf_fibSuccShift]
        exact getLast_fibSuccShift_odd_of_even hev⟩
    · rcases hinv with ⟨_, hn2, _⟩
      exact ⟨by have := lt_fibSuccShift (pos_of_mem_zeckendorf hn2); omega,
        getLast_fibSuccShift_odd_of_two_mem hn2⟩
  · intro q n hinv
    rw [azZ_eq_venkatachalaF_add_self_iff, mem_upper_succ_iff_dfa2_acc]
    fin_cases q <;> simp only [azEqVenkatachalaAddSelfDFA, azEqVenkatachalaAddSelfInv] at hinv ⊢
    · exact ⟨fun _ ↦ Or.inl hinv, fun _ ↦ by decide⟩
    · refine ⟨fun hc ↦ absurd hc (by decide), fun h ↦ False.elim ?_⟩
      rcases h with rfl | ⟨_, hnot2, _⟩ | ⟨hlen, _, hodd⟩
      · simp at hinv
      · exact hnot2 hinv.1
      · have hk₀ := List.getLast?_eq_some_getLast (dropLast_ne_nil_of_two_le_length hlen)
        exact Nat.not_odd_iff_even.mpr (hinv.2 _ hk₀) (hodd _ hk₀)
    · refine ⟨fun hc ↦ absurd hc (by decide), fun h ↦ False.elim ?_⟩
      rcases h with rfl | ⟨_, _, hev⟩ | ⟨_, h2, _⟩
      · have := hinv.1; omega
      · obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos hinv.1
        exact Nat.not_odd_iff_even.mpr (hev k₀ hk₀) (hinv.2 k₀ hk₀)
      · exact two_notMem_zeckendorf_of_getLast_odd hinv.2 h2
    · exact ⟨fun _ ↦ Or.inr (Or.inl hinv), fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr hinv), fun _ ↦ by decide⟩

/-- Canonical Zeckendorf-digit specialization for `azEqVenkatachalaAddSelfDFA`. -/
theorem zeckendorfDigits_mem_accepts_azEqVenkatachalaAddSelfDFA_iff (n : ℕ) :
    zeckendorfDigits n ∈ azEqVenkatachalaAddSelfDFA.accepts ↔ azZ n = venkatachalaF n + n := by
  simpa [fibEval_zeckendorfDigits, isZeckendorfWord_zeckendorfDigits] using
    mem_accepts_azEqVenkatachalaAddSelfDFA_iff (zeckendorfDigits n)

/-- The MSD Zeckendorf language
`{w | w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval + w.fibEval}` accepted by
`azEqVenkatachalaAddSelfDFA` is regular. -/
theorem isRegular_accepts_azEqVenkatachalaAddSelfDFA :
    azEqVenkatachalaAddSelfDFA.accepts.IsRegular := azEqVenkatachalaAddSelfDFA.isRegular_accepts

/-! ### Case 3: `azZ n = venkatachalaF n + 1` (`7`-state DFA) -/

private abbrev IsOddFibSubOneGe (c n : ℕ) : Prop := ∃ k : ℕ, c ≤ k ∧ n = fib (2 * k + 1) - 1
private abbrev IsEvenFibSubOneGe (c n : ℕ) : Prop := ∃ k : ℕ, c ≤ k ∧ n = fib (2 * k) - 1

private lemma fibSuccShift_fib_two_mul_add_one_sub_one {k : ℕ} (hk : 1 ≤ k) :
    fibSuccShift (fib (2 * k + 1) - 1) = fib (2 * (k + 1)) - 1 := by
  have hnot2 := two_notMem_zeckendorf_fib_two_mul_sub_one (m := k + 1) (by omega)
  have hp : fibPredShift (fib (2 * (k + 1)) - 1) = fib (2 * k + 1) - 1 := by
    rw [fibPredShift_fib_two_mul_sub_one (by omega), show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
  rw [← hp, fibSuccShift_fibPredShift_of_two_notMem hnot2]
private lemma fibSuccShift_fib_two_mul_sub_one_add_one {k : ℕ} (hk : 2 ≤ k) :
    fibSuccShift (fib (2 * k) - 1) + 1 = fib (2 * k + 1) - 1 := by
  rw [fibSuccShift_eq_add_fibPredShift, fibPredShift_fib_two_mul_sub_one (by omega)]
  have : fib (2 * k + 1) = fib (2 * k - 1) + fib (2 * k) := by
    rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, show 2 * k = (2 * k - 1) + 1 by omega]
    exact fib_add_two
  have := fib_pos.mpr (show 0 < 2 * k - 1 by omega)
  have := fib_pos.mpr (show 0 < 2 * k by omega); omega
private lemma isEvenFibSubOneGe_fibSuccShift_iff {c n : ℕ} (hc : 1 ≤ c) :
    IsEvenFibSubOneGe (c + 1) (fibSuccShift n) ↔ IsOddFibSubOneGe c n := by
  refine ⟨fun ⟨k, hk, h⟩ ↦ ?_, fun ⟨k, hk, h⟩ ↦
    ⟨k + 1, by omega, h ▸ fibSuccShift_fib_two_mul_add_one_sub_one (by omega)⟩⟩
  have hp := congrArg fibPredShift h
  rw [fibPredShift_fibSuccShift, fibPredShift_fib_two_mul_sub_one (by omega)] at hp
  exact ⟨k - 1, by omega, by rw [hp, show 2 * (k - 1) + 1 = 2 * k - 1 by omega]⟩
private lemma isOddFibSubOneGe_fibSuccShift_add_one_iff {c n : ℕ} (hc : 1 ≤ c)
    (hn : fib (2 * c) ≤ n) :
    IsOddFibSubOneGe c (fibSuccShift n + 1) ↔ IsEvenFibSubOneGe (c + 1) n := by
  refine ⟨fun ⟨k, hk, h⟩ ↦ ?_, fun ⟨k, hk, h⟩ ↦
    ⟨k, by omega, h ▸ fibSuccShift_fib_two_mul_sub_one_add_one (by omega)⟩⟩
  have hp := congrArg fibPredShift h
  rw [fibPredShift_fibSuccShift_add_one, fibPredShift_fib_two_mul_add_one_sub_one] at hp
  rcases eq_or_lt_of_le hk with rfl | hlt
  · omega
  · exact ⟨k, hlt, by omega⟩

/-- The `7`-state incomplete deterministic finite automaton over `Bool` accepting valid
most-significant-digit Zeckendorf representations of `n` satisfying
`azZ n = venkatachalaF n + 1`. -/
@[expose] def azEqVenkatachalaAddOneDFA : PartialFinDFA Bool where
  stateCount := 7
  step q b := match q.val, b with
    | 0, false => some 0 | 0, true => some 1 | 1, false => some 2
    | 2, false => some 3 | 2, true => some 1 | 3, false => some 4
    | 3, true => some 5 | 4, false => some 3 | 4, true => some 6
    | 5, false => some 4 | 6, false => some 4 | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([6] : List ℕ))

private def azEqVenkatachalaAddOneInv (q : Fin 7) (n : ℕ) : Prop := match q.val with
  | 0 => n = 0 | 1 => IsOddFibSubOneGe 1 n | 2 => IsEvenFibSubOneGe 2 n
  | 3 => 1 ≤ n ∧ 2 ∉ n.zeckendorf ∧ ∀ j ∈ n.zeckendorf.getLast?, Even j
  | 4 => 1 ≤ n ∧ ¬ IsEvenFibSubOneGe 2 n ∧ ∀ j ∈ n.zeckendorf.getLast?, Odd j
  | 5 => 2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧
      ∀ j ∈ (n.zeckendorf.dropLast).getLast?, Odd j
  | _ => 2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ ¬ IsOddFibSubOneGe 1 n ∧
      ∀ j ∈ (n.zeckendorf.dropLast).getLast?, Even j

private lemma mem_add_one_iff_dfa3_acc (n : ℕ) :
    (2 ≤ n ∧ (∃ k : ℕ, 1 ≤ k ∧ n - 1 = ⌊(k : ℝ) * Real.goldenRatio⌋₊) ∧
      2 ∉ (n - 1).zeckendorf ∧ ¬ ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1) ↔
      2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ ¬ IsOddFibSubOneGe 1 n ∧
        ∀ j ∈ (n.zeckendorf.dropLast).getLast?, Even j := by
  rcases lt_or_ge n 2 with hn2 | hn2
  · interval_cases n
    · simp
    · exact ⟨fun ⟨h2le, _⟩ ↦ by omega,
        fun ⟨hlen, _⟩ ↦ by rw [zeckendorf_one_eq] at hlen; simp at hlen⟩
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    have hm1 : 1 ≤ m := by omega
    have hlow_iff : (∃ k : ℕ, 1 ≤ k ∧ m + 1 - 1 = ⌊(k : ℝ) * Real.goldenRatio⌋₊) ↔
        m ∈ Beatty.natSeq Real.goldenRatio '' Set.Ioi 0 := by
      rw [Nat.add_sub_cancel]
      exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [Beatty.natSeq_def]; exact h.symm⟩,
        fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [← Beatty.natSeq_def]; exact h.symm⟩⟩
    have hodd_iff : (∃ j : ℕ, 2 ≤ j ∧ m + 1 = fib (2 * j + 1) - 1) ↔
        IsOddFibSubOneGe 1 (m + 1) := by
      refine ⟨fun ⟨j, hj2, h⟩ ↦ ⟨j, by omega, h⟩, fun ⟨j, hj1, h⟩ ↦ ?_⟩
      rcases eq_or_lt_of_le hj1 with rfl | hj2
      · have : fib (2 * 1 + 1) - 1 = 1 := by decide
        omega
      · exact ⟨j, hj2, h⟩
    simp only [hn2, true_and, hlow_iff, Beatty.mem_natSeq_goldenRatio_pos_iff hm1, hodd_iff]
    rw [show m + 1 - 1 = m by omega]
    refine ⟨fun ⟨hm_ev, hm_not2, hno⟩ ↦ ?_, fun ⟨hlen, hn2_mem, hno, hdrop_ev⟩ ↦ ?_⟩
    · obtain ⟨q, rfl⟩ := mem_range_fibSuccShift_iff.mpr hm_not2
      have hq_pos : 1 ≤ q := by
        rcases Nat.eq_zero_or_pos q with rfl | hp <;> [simp at hm1; exact hp]
      have hnot2_q : 2 ∉ q.zeckendorf := fun h2q ↦ by
        obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos hm1
        exact Nat.not_odd_iff_even.mpr (hm_ev k₀ hk₀)
          (getLast_fibSuccShift_odd_of_two_mem h2q k₀ hk₀)
      rw [zeckendorf_fibSuccShift_add_one hnot2_q]
      refine ⟨by simp [one_le_length_zeckendorf hq_pos], by simp, hno, ?_⟩
      rwa [List.dropLast_concat, ← zeckendorf_fibSuccShift]
    · have hm_not2 : 2 ∉ m.zeckendorf := fun h2m ↦ two_notMem_succ_zeckendorf_of_two_mem h2m hn2_mem
      obtain ⟨q, rfl⟩ := mem_range_fibSuccShift_iff.mpr hm_not2
      have hnot2_q : 2 ∉ q.zeckendorf := fun h2q ↦
        (mem_range_fibSuccShift_iff.mp ⟨q + 1, fibSuccShift_add_one_of_two_mem h2q⟩) hn2_mem
      rw [zeckendorf_fibSuccShift_add_one hnot2_q, List.dropLast_concat,
        ← zeckendorf_fibSuccShift] at hdrop_ev
      exact ⟨hdrop_ev, hm_not2, hno⟩

private lemma three_le_of_two_le_length_zeckendorf {m : ℕ} (hlen : 2 ≤ m.zeckendorf.length) :
    3 ≤ m := by
  rcases lt_or_ge m 3 with hlt | hge
  · interval_cases m
    · simp at hlen
    · rw [zeckendorf_one_eq] at hlen; simp at hlen
    · rw [show (2 : ℕ).zeckendorf = [3] by
        rw [← fib_three_eq]; exact zeckendorf_fib (k := 3) (by decide)] at hlen; simp at hlen
  · exact hge

/-- Acceptance characterization for `azEqVenkatachalaAddOneDFA` on arbitrary binary words: a
word `w : List Bool` is accepted if and only if `w` is a valid Zeckendorf word whose Fibonacci
evaluation `n = w.fibEval` satisfies `azZ n = venkatachalaF n + 1`. -/
theorem mem_accepts_azEqVenkatachalaAddOneDFA_iff (w : List Bool) :
    w ∈ azEqVenkatachalaAddOneDFA.accepts ↔
      w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval + 1 := by
  let cert : List (Bool × Fin 7) :=
    [(false, 0), (true, 1), (false, 2), (false, 3), (false, 4), (true, 5), (true, 6)]
  refine mem_accepts_unary_total_of_inv azEqVenkatachalaAddOneDFA
    (fun n ↦ azZ n = venkatachalaF n + 1) cert (by decide) (by decide)
    azEqVenkatachalaAddOneInv rfl ?_ ?_ w
  · intro q b q' n hinv hstep hb2
    fin_cases q <;> cases b <;> dsimp only [azEqVenkatachalaAddOneDFA] at hstep <;>
      cases hstep <;>
      simp only [azEqVenkatachalaAddOneInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
        at hinv ⊢
    · subst hinv; simp
    · subst hinv; rw [fibSuccShift_zero, zero_add]; exact ⟨1, le_rfl, by decide⟩
    · exact (isEvenFibSubOneGe_fibSuccShift_iff (c := 1) le_rfl).mpr hinv
    · rcases hinv with ⟨k, hk2, rfl⟩
      have hn_pos : 1 ≤ fib (2 * k) - 1 := by
        have := three_le_fib_of_four_le (show 4 ≤ 2 * k by omega); omega
      exact ⟨by have := lt_fibSuccShift hn_pos; omega, mem_range_fibSuccShift_iff.mp ⟨_, rfl⟩,
        getLast_fibSuccShift_even_of_odd (getLast_zeckendorf_odd_of_even_fib_sub_one hk2)⟩
    · rcases hinv with ⟨k, hk2, rfl⟩
      have := three_le_fib_of_four_le (show 4 ≤ 2 * k by omega)
      exact (isOddFibSubOneGe_fibSuccShift_add_one_iff (c := 1) le_rfl
        (by rw [fib_two]; omega)).mpr ⟨k, hk2, rfl⟩
    · rcases hinv with ⟨hn_pos, hnot2, hev⟩
      refine ⟨by have := lt_fibSuccShift hn_pos; omega, ?_, getLast_fibSuccShift_odd_of_even hev⟩
      rw [isEvenFibSubOneGe_fibSuccShift_iff (c := 1) le_rfl]
      rintro ⟨k, hk1, rfl⟩; exact hnot2 (two_mem_zeckendorf_fib_two_mul_add_one_sub_one hk1)
    · rcases hinv with ⟨hn_pos, _, hev⟩
      rw [zeckendorf_fibSuccShift_add_one (hb2 rfl)]
      exact ⟨by simp [one_le_length_zeckendorf hn_pos], by simp, by
        rw [List.dropLast_concat, ← zeckendorf_fibSuccShift]
        exact getLast_fibSuccShift_odd_of_even hev⟩
    · rcases hinv with ⟨hn_pos, _, hodd⟩
      exact ⟨by have := lt_fibSuccShift hn_pos; omega,
        mem_range_fibSuccShift_iff.mp ⟨n, rfl⟩, getLast_fibSuccShift_even_of_odd hodd⟩
    · rcases hinv with ⟨hn_pos, hne, hodd⟩
      rw [zeckendorf_fibSuccShift_add_one (hb2 rfl)]
      exact ⟨by simp [one_le_length_zeckendorf hn_pos], by simp,
        (isOddFibSubOneGe_fibSuccShift_add_one_iff (c := 1) le_rfl
          (by rw [fib_two]; exact hn_pos)).not.mpr hne, by
          rw [List.dropLast_concat, ← zeckendorf_fibSuccShift]
          exact getLast_fibSuccShift_even_of_odd hodd⟩
    · rcases hinv with ⟨hlen, hn2, hdrop⟩
      have hn_pos := pos_of_mem_zeckendorf hn2
      refine ⟨by have := lt_fibSuccShift hn_pos; omega, ?_, getLast_fibSuccShift_odd_of_two_mem hn2⟩
      rw [isEvenFibSubOneGe_fibSuccShift_iff (c := 1) le_rfl]
      rintro ⟨k, hk1, rfl⟩
      rcases eq_or_lt_of_le hk1 with rfl | hk2
      · have := three_le_of_two_le_length_zeckendorf hlen; rw [fib_three_eq] at this; omega
      · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hk2
        have h4 : 4 ∈ ((fib (2 * (r + 2) + 1) - 1).zeckendorf.dropLast).getLast? := by
          rw [zeckendorf_fib_two_mul_add_one_sub_one, show r + 2 = (r + 1) + 1 by omega,
            List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.dropLast_concat,
            List.getLast?_reverse, List.range_succ_eq_map]; rfl
        exact absurd (hdrop 4 h4) (by decide)
    · rcases hinv with ⟨_, hn2, hno, _⟩
      exact ⟨by have := lt_fibSuccShift (pos_of_mem_zeckendorf hn2); omega,
        (isEvenFibSubOneGe_fibSuccShift_iff (c := 1) le_rfl).not.mpr hno,
        getLast_fibSuccShift_odd_of_two_mem hn2⟩
  · intro q n hinv
    rw [azZ_eq_venkatachalaF_add_one_iff, mem_add_one_iff_dfa3_acc]
    fin_cases q <;> simp only [azEqVenkatachalaAddOneDFA, azEqVenkatachalaAddOneInv] at hinv ⊢
    · exact ⟨fun hc ↦ absurd hc (by decide), fun ⟨hlen, _⟩ ↦ by subst hinv; simp at hlen⟩
    · exact ⟨fun hc ↦ absurd hc (by decide), fun ⟨_, _, hno, _⟩ ↦ False.elim (hno hinv)⟩
    · refine ⟨fun hc ↦ absurd hc (by decide), fun ⟨_, h2, _, _⟩ ↦ False.elim ?_⟩
      rcases hinv with ⟨k, hk2, rfl⟩; exact two_notMem_zeckendorf_fib_two_mul_sub_one (by omega) h2
    · exact ⟨fun hc ↦ absurd hc (by decide), fun ⟨_, h2, _, _⟩ ↦ False.elim (hinv.2.1 h2)⟩
    · exact ⟨fun hc ↦ absurd hc (by decide),
        fun ⟨_, h2, _, _⟩ ↦ False.elim (two_notMem_zeckendorf_of_getLast_odd hinv.2.2 h2)⟩
    · refine ⟨fun hc ↦ absurd hc (by decide), fun ⟨hlen, _, _, hev⟩ ↦ False.elim ?_⟩
      have hk₀ := List.getLast?_eq_some_getLast (dropLast_ne_nil_of_two_le_length hlen)
      exact Nat.not_odd_iff_even.mpr (hev _ hk₀) (hinv.2.2 _ hk₀)
    · exact ⟨fun _ ↦ hinv, fun _ ↦ by decide⟩

/-- Canonical Zeckendorf-digit specialization for `azEqVenkatachalaAddOneDFA`. -/
theorem zeckendorfDigits_mem_accepts_azEqVenkatachalaAddOneDFA_iff (n : ℕ) :
    zeckendorfDigits n ∈ azEqVenkatachalaAddOneDFA.accepts ↔ azZ n = venkatachalaF n + 1 := by
  simpa [fibEval_zeckendorfDigits, isZeckendorfWord_zeckendorfDigits] using
    mem_accepts_azEqVenkatachalaAddOneDFA_iff (zeckendorfDigits n)

/-- The MSD Zeckendorf language
`{w | w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval + 1}` accepted by
`azEqVenkatachalaAddOneDFA` is regular. -/
theorem isRegular_accepts_azEqVenkatachalaAddOneDFA :
    azEqVenkatachalaAddOneDFA.accepts.IsRegular := azEqVenkatachalaAddOneDFA.isRegular_accepts

/-! ### Case 4: `azZ n + n = venkatachalaF n` (`9`-state DFA) -/

/-- The `9`-state incomplete deterministic finite automaton over `Bool` accepting valid
most-significant-digit Zeckendorf representations of `n` satisfying
`azZ n + n = venkatachalaF n`. -/
@[expose] def azAddSelfEqVenkatachalaDFA : PartialFinDFA Bool where
  stateCount := 9
  step q b := match q.val, b with
    | 0, false => some 0 | 0, true => some 1 | 1, false => some 2
    | 2, false => some 3 | 2, true => some 4 | 3, false => some 3 | 3, true => some 5
    | 4, false => some 6 | 5, false => some 7 | 6, false => some 8 | 6, true => some 4
    | 7, false => some 8 | 7, true => some 5 | 8, false => some 7 | 8, true => some 5
    | _, _ => none
  start := 0
  accept q := decide (q.val ∈ ([0, 4, 6, 7] : List ℕ))

private def azAddSelfEqVenkatachalaInv (q : Fin 9) (n : ℕ) : Prop := match q.val with
  | 0 => n = 0 | 1 => n = 1 | 2 => n = 2 | 3 => ∃ k ≥ 4, n = fib k
  | 4 => IsOddFibSubOneGe 2 n
  | 5 => 2 ≤ n.zeckendorf.length ∧ 2 ∈ n.zeckendorf ∧ ¬ IsOddFibSubOneGe 2 n
  | 6 => IsEvenFibSubOneGe 3 n
  | 7 => 2 ≤ n.zeckendorf.length ∧ ¬ IsEvenFibSubOneGe 3 n ∧ ∀ j ∈ n.zeckendorf.getLast?, Odd j
  | _ => 2 ≤ n.zeckendorf.length ∧ 2 ∉ n.zeckendorf ∧ ∀ j ∈ n.zeckendorf.getLast?, Even j

private lemma mem_sub_self_iff_dfa4_acc (n : ℕ) :
    (n = 0 ∨ ((∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊) ∧
      ¬ ∃ j : ℕ, n = fib (2 * j + 1)) ∨ ∃ j : ℕ, 2 ≤ j ∧ n = fib (2 * j + 1) - 1) ↔
      n = 0 ∨ IsOddFibSubOneGe 2 n ∨ IsEvenFibSubOneGe 3 n ∨
        (2 ≤ n.zeckendorf.length ∧ ¬ IsEvenFibSubOneGe 3 n ∧
          ∀ j ∈ n.zeckendorf.getLast?, Odd j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn_pos
  · simp
  · have hup_iff : (∃ k : ℕ, 1 ≤ k ∧ n = ⌊(k : ℝ) * Real.goldenRatio ^ 2⌋₊) ↔
        ∀ j ∈ n.zeckendorf.getLast?, Odd j := by
      rw [← Beatty.mem_natSeq_goldenRatio_sq_pos_iff hn_pos]
      exact ⟨fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [Beatty.natSeq_def]; exact h.symm⟩,
        fun ⟨k, hk, h⟩ ↦ ⟨k, hk, by rw [← Beatty.natSeq_def]; exact h.symm⟩⟩
    have hodd_not_fib : ((∀ j ∈ n.zeckendorf.getLast?, Odd j) ∧ ¬ ∃ j : ℕ, n = fib (2 * j + 1)) ↔
        2 ≤ n.zeckendorf.length ∧ ∀ j ∈ n.zeckendorf.getLast?, Odd j := by
      refine ⟨fun ⟨hodd, hnf⟩ ↦ ⟨?_, hodd⟩, fun ⟨hlen, hodd⟩ ↦ ⟨hodd, ?_⟩⟩
      · by_contra hlt
        have hne_nil : n.zeckendorf ≠ [] := by rw [zeckendorf_of_pos hn_pos]; simp
        obtain ⟨c, hc⟩ := List.length_eq_one_iff.mp
          (by have := List.length_pos_iff.mpr hne_nil; omega : n.zeckendorf.length = 1)
        obtain ⟨j, rfl⟩ := hodd c (by rw [hc]; simp)
        have hs := sum_zeckendorf_fib n; rw [hc] at hs
        exact hnf ⟨j, by simpa using hs.symm⟩
      · rintro ⟨j, rfl⟩
        rcases j with _ | j'
        · rw [Nat.mul_zero, Nat.zero_add, fib_one, zeckendorf_one_eq] at hlen; simp at hlen
        · rw [zeckendorf_fib (by omega)] at hlen; simp at hlen
    simp only [hn_pos.ne', false_or, hup_iff, hodd_not_fib]
    change (2 ≤ n.zeckendorf.length ∧ ∀ j ∈ n.zeckendorf.getLast?, Odd j) ∨ IsOddFibSubOneGe 2 n ↔
      IsOddFibSubOneGe 2 n ∨ IsEvenFibSubOneGe 3 n ∨
        (2 ≤ n.zeckendorf.length ∧ ¬ IsEvenFibSubOneGe 3 n ∧ ∀ j ∈ n.zeckendorf.getLast?, Odd j)
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · rcases h with ⟨hlen, hodd⟩ | ho
      · by_cases he : IsEvenFibSubOneGe 3 n
        · exact Or.inr (Or.inl he)
        · exact Or.inr (Or.inr ⟨hlen, he, hodd⟩)
      · exact Or.inl ho
    · rcases h with ho | ⟨k, hk3, rfl⟩ | ⟨hlen, _, hodd⟩
      · exact Or.inr ho
      · refine Or.inl ⟨?_, getLast_zeckendorf_odd_of_even_fib_sub_one (by omega)⟩
        rw [zeckendorf_fib_two_mul_sub_one (by omega), List.length_reverse, List.length_map,
          List.length_range]; omega
      · exact Or.inl ⟨hlen, hodd⟩

/-- Acceptance characterization for `azAddSelfEqVenkatachalaDFA` on arbitrary binary words: a
word `w : List Bool` is accepted if and only if `w` is a valid Zeckendorf word whose Fibonacci
evaluation `n = w.fibEval` satisfies `azZ n + n = venkatachalaF n`. -/
theorem mem_accepts_azAddSelfEqVenkatachalaDFA_iff (w : List Bool) :
    w ∈ azAddSelfEqVenkatachalaDFA.accepts ↔
      w.IsZeckendorfWord ∧ azZ w.fibEval + w.fibEval = venkatachalaF w.fibEval := by
  let cert : List (Bool × Fin 9) := [(false, 0), (true, 1), (false, 2), (false, 3), (true, 4),
    (true, 5), (false, 6), (false, 7), (false, 8)]
  refine mem_accepts_unary_total_of_inv azAddSelfEqVenkatachalaDFA
    (fun n ↦ azZ n + n = venkatachalaF n) cert (by decide) (by decide)
    azAddSelfEqVenkatachalaInv rfl ?_ ?_ w
  · intro q b q' n hinv hstep hb2
    have hs1 : fibSuccShift 1 = 2 := by
      simpa [fib_two, fib_three_eq] using fibSuccShift_fib (k := 2) (by decide)
    have hs2 : fibSuccShift 2 = 3 := by
      simpa [fib_three_eq, fib_four_eq] using fibSuccShift_fib (k := 3) (by decide)
    fin_cases q <;> cases b <;> dsimp only [azAddSelfEqVenkatachalaDFA] at hstep <;>
      cases hstep <;>
      simp only [azAddSelfEqVenkatachalaInv, Bool.toNat_false, Bool.toNat_true, Nat.add_zero]
        at hinv ⊢
    · subst hinv; simp
    · subst hinv; simp
    · subst hinv; exact hs1
    · subst hinv; exact ⟨4, le_rfl, hs2.trans fib_four_eq.symm⟩
    · subst hinv; rw [hs2]; exact ⟨2, le_rfl, by decide⟩
    · rcases hinv with ⟨k, hk4, rfl⟩; exact ⟨k + 1, by omega, fibSuccShift_fib (by omega)⟩
    · rcases hinv with ⟨k, hk4, rfl⟩
      rw [zeckendorf_fibSuccShift_add_one (hb2 rfl), zeckendorf_fib (by omega)]
      refine ⟨by simp, by simp, ?_⟩
      rw [isOddFibSubOneGe_fibSuccShift_add_one_iff (c := 2) (by omega)
        (fib_four_eq.symm ▸ three_le_fib_of_four_le hk4)]
      rintro ⟨j, hj3, hj⟩; exact fib_sub_one_ne_fib (by omega) k hj.symm
    · exact (isEvenFibSubOneGe_fibSuccShift_iff (c := 2) (by omega)).mpr hinv
    · rcases hinv with ⟨hlen, hn2, hno⟩
      exact ⟨by rwa [length_zeckendorf_fibSuccShift],
        (isEvenFibSubOneGe_fibSuccShift_iff (c := 2) (by omega)).not.mpr hno,
        getLast_fibSuccShift_odd_of_two_mem hn2⟩
    · rcases hinv with ⟨k, hk3, rfl⟩
      have hlen : 2 ≤ (fib (2 * k) - 1).zeckendorf.length := by
        rw [zeckendorf_fib_two_mul_sub_one (by omega), List.length_reverse, List.length_map,
          List.length_range]; omega
      exact ⟨by rwa [length_zeckendorf_fibSuccShift], mem_range_fibSuccShift_iff.mp ⟨_, rfl⟩,
        getLast_fibSuccShift_even_of_odd (getLast_zeckendorf_odd_of_even_fib_sub_one (by omega))⟩
    · rcases hinv with ⟨k, hk3, rfl⟩
      have := five_le_fib_of_five_le (show 5 ≤ 2 * k by omega)
      exact (isOddFibSubOneGe_fibSuccShift_add_one_iff (c := 2) (by omega)
        (by rw [fib_four_eq]; omega)).mpr ⟨k, hk3, rfl⟩
    · rcases hinv with ⟨hlen, _, hodd⟩
      exact ⟨by rwa [length_zeckendorf_fibSuccShift], mem_range_fibSuccShift_iff.mp ⟨_, rfl⟩,
        getLast_fibSuccShift_even_of_odd hodd⟩
    · rcases hinv with ⟨hlen, hne, _⟩
      have hnot2 := hb2 rfl
      exact ⟨by rw [zeckendorf_fibSuccShift_add_one hnot2]; simp; omega,
        by rw [zeckendorf_fibSuccShift_add_one hnot2]; simp,
        (isOddFibSubOneGe_fibSuccShift_add_one_iff (c := 2) (by omega)
          (fib_four_eq.symm ▸ three_le_of_two_le_length_zeckendorf hlen)).not.mpr hne⟩
    · rcases hinv with ⟨hlen, hnot2, hev⟩
      refine ⟨by rwa [length_zeckendorf_fibSuccShift], ?_, getLast_fibSuccShift_odd_of_even hev⟩
      rw [isEvenFibSubOneGe_fibSuccShift_iff (c := 2) (by omega)]
      rintro ⟨k, hk2, rfl⟩; exact hnot2 (two_mem_zeckendorf_fib_two_mul_add_one_sub_one (by omega))
    · rcases hinv with ⟨hlen, hnot2, hev⟩
      refine ⟨by rw [zeckendorf_fibSuccShift_add_one hnot2]; simp; omega,
        by rw [zeckendorf_fibSuccShift_add_one hnot2]; simp, ?_⟩
      rw [isOddFibSubOneGe_fibSuccShift_add_one_iff (c := 2) (by omega)
        (fib_four_eq.symm ▸ three_le_of_two_le_length_zeckendorf hlen)]
      rintro ⟨k, hk3, rfl⟩
      have := five_le_fib_of_five_le (show 5 ≤ 2 * k by omega)
      obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos (x := fib (2 * k) - 1) (by omega)
      exact Nat.not_odd_iff_even.mpr (hev k₀ hk₀)
        (getLast_zeckendorf_odd_of_even_fib_sub_one (by omega) k₀ hk₀)
  · intro q n hinv
    rw [azZ_add_self_eq_venkatachalaF_iff, mem_sub_self_iff_dfa4_acc]
    have hsmall : ∀ {m : ℕ}, 1 ≤ m → m ≤ 2 → ¬ (m = 0 ∨ IsOddFibSubOneGe 2 m ∨
        IsEvenFibSubOneGe 3 m ∨ (2 ≤ m.zeckendorf.length ∧ ¬ IsEvenFibSubOneGe 3 m ∧
          ∀ j ∈ m.zeckendorf.getLast?, Odd j)) := fun hm1 hm2 h ↦ by
      rcases h with rfl | ⟨k, hk2, hk⟩ | ⟨k, hk3, hk⟩ | ⟨hlen, _, _⟩
      · omega
      · have := five_le_fib_of_five_le (show 5 ≤ 2 * k + 1 by omega); omega
      · have := five_le_fib_of_five_le (show 5 ≤ 2 * k by omega); omega
      · have := three_le_of_two_le_length_zeckendorf hlen; omega
    fin_cases q <;> simp only [azAddSelfEqVenkatachalaDFA, azAddSelfEqVenkatachalaInv] at hinv ⊢
    · exact ⟨fun _ ↦ Or.inl hinv, fun _ ↦ by decide⟩
    · exact ⟨fun hc ↦ absurd hc (by decide), fun h ↦ (hsmall (by omega) (by omega) h).elim⟩
    · exact ⟨fun hc ↦ absurd hc (by decide), fun h ↦ (hsmall (by omega) (by omega) h).elim⟩
    · refine ⟨fun hc ↦ absurd hc (by decide), fun h ↦ False.elim ?_⟩
      rcases hinv with ⟨m, hm4, rfl⟩; have := three_le_fib_of_four_le hm4
      rcases h with h0 | ⟨k, hk2, hk⟩ | ⟨k, hk3, hk⟩ | ⟨hlen, _, _⟩ <;>
        first | omega | exact fib_sub_one_ne_fib (by omega) m hk.symm
              | (rw [zeckendorf_fib (by omega)] at hlen; simp at hlen)
    · exact ⟨fun _ ↦ Or.inr (Or.inl hinv), fun _ ↦ by decide⟩
    · refine ⟨fun hc ↦ absurd hc (by decide), fun h ↦ False.elim ?_⟩
      rcases hinv with ⟨_, hn2, hno⟩
      rcases h with rfl | ho | ⟨k, hk3, rfl⟩ | ⟨_, _, hodd⟩
      · simp at hn2
      · exact hno ho
      · exact two_notMem_zeckendorf_fib_two_mul_sub_one (by omega) hn2
      · exact two_notMem_zeckendorf_of_getLast_odd hodd hn2
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inl hinv)), fun _ ↦ by decide⟩
    · exact ⟨fun _ ↦ Or.inr (Or.inr (Or.inr hinv)), fun _ ↦ by decide⟩
    · refine ⟨fun hc ↦ absurd hc (by decide), fun h ↦ False.elim ?_⟩
      rcases hinv with ⟨hlen, hnot2, hev⟩
      have hn3 := three_le_of_two_le_length_zeckendorf hlen
      obtain ⟨k₀, hk₀⟩ := exists_mem_zeckendorf_getLast_of_pos (x := n) (by omega)
      rcases h with rfl | ⟨k, hk2, rfl⟩ | ⟨k, hk3, rfl⟩ | ⟨_, _, hodd⟩
      · omega
      · exact hnot2 (two_mem_zeckendorf_fib_two_mul_add_one_sub_one (by omega))
      · exact Nat.not_odd_iff_even.mpr (hev k₀ hk₀)
          (getLast_zeckendorf_odd_of_even_fib_sub_one (by omega) k₀ hk₀)
      · exact Nat.not_odd_iff_even.mpr (hev k₀ hk₀) (hodd k₀ hk₀)

/-- Canonical Zeckendorf-digit specialization for `azAddSelfEqVenkatachalaDFA`. -/
theorem zeckendorfDigits_mem_accepts_azAddSelfEqVenkatachalaDFA_iff (n : ℕ) :
    zeckendorfDigits n ∈ azAddSelfEqVenkatachalaDFA.accepts ↔ azZ n + n = venkatachalaF n := by
  simpa [fibEval_zeckendorfDigits, isZeckendorfWord_zeckendorfDigits] using
    mem_accepts_azAddSelfEqVenkatachalaDFA_iff (zeckendorfDigits n)

/-- The MSD Zeckendorf language
`{w | w.IsZeckendorfWord ∧ azZ w.fibEval + w.fibEval = venkatachalaF w.fibEval}` accepted by
`azAddSelfEqVenkatachalaDFA` is regular. -/
theorem isRegular_accepts_azAddSelfEqVenkatachalaDFA :
    azAddSelfEqVenkatachalaDFA.accepts.IsRegular := azAddSelfEqVenkatachalaDFA.isRegular_accepts

/-! ### Case 3 Minimal State-Count Lower Bounds (`venkat2.tex`, line 555) -/

private def case3P (i : Fin 7) : List Bool := match i.val with
  | 0 => [] | 1 => [true] | 2 => [true, false] | 3 => [true, false, false]
  | 4 => [true, false, false, false] | 5 => [true, false, false, true]
  | _ => [true, false, false, false, true]

private def case3E (i : Fin 7) : List Bool := match i.val with
  | 0 => [true, false, false, false, true] | 1 => [false, false, false, true]
  | 2 => [false, false, true] | 3 => [false, true] | 4 => [true]
  | 5 => [false, true] | _ => []

private def case3S (j : Fin 5) : List Bool := match j.val with
  | 0 => [] | 1 => [false, true] | 2 => [true, false, true]
  | 3 => [false, false, true] | _ => [false, false, false, true]

private def headTrueOrNil : List Bool → Bool | [] => true | b :: _ => b

private def inCase3Canon (w : List Bool) : Bool :=
  headTrueOrNil w && azEqVenkatachalaAddOneDFA.evalBool w

private lemma headTrueOrNil_zeckendorfDigits (n : ℕ) :
    headTrueOrNil (zeckendorfDigits n) = true := by
  cases n with
  | zero => simp [headTrueOrNil, zeckendorfDigits_zero]
  | succ m =>
    rcases List.head?_eq_some_iff.mp
      (zeckendorfDigits_headOption_of_pos (Nat.succ_pos m)) with ⟨u, hu⟩
    rw [hu]; rfl

private lemma inCase3Canon_iff (w : List Bool) :
    inCase3Canon w = true ↔ ∃ n, w = zeckendorfDigits n ∧ azZ n = venkatachalaF n + 1 := by
  unfold inCase3Canon
  simp only [Bool.and_eq_true, ← PartialFinDFA.mem_accepts_iff,
    mem_accepts_azEqVenkatachalaAddOneDFA_iff]
  refine ⟨fun ⟨hhead, hw, hz⟩ ↦ ⟨w.fibEval, ?_, hz⟩, ?_⟩
  · obtain ⟨r, hr⟩ := eq_replicate_false_append_zeckendorfDigits hw
    cases r with
    | zero => simpa using hr
    | succ r' => rw [hr, List.replicate_succ, List.cons_append] at hhead; cases hhead
  · rintro ⟨n, rfl, hz⟩
    exact ⟨headTrueOrNil_zeckendorfDigits n, isZeckendorfWord_zeckendorfDigits n,
      by simpa [fibEval_zeckendorfDigits] using hz⟩

private lemma case3_sep_all :
    (∀ i : Fin 7, azEqVenkatachalaAddOneDFA.evalBool (case3P i ++ case3E i) = true) ∧
    (∀ i j : Fin 7, i ≠ j → ∃ s : Fin 5,
      azEqVenkatachalaAddOneDFA.evalBool (case3P i ++ case3S s) ≠
      azEqVenkatachalaAddOneDFA.evalBool (case3P j ++ case3S s)) := by decide

private lemma case3_sep_canon :
    (∀ i : Fin 7, inCase3Canon (case3P i ++ case3E i) = true) ∧
    (∀ i j : Fin 7, i ≠ j → ∃ s : Fin 5,
      inCase3Canon (case3P i ++ case3S s) ≠ inCase3Canon (case3P j ++ case3S s)) := by decide

private lemma partialFinDFA_evalBool_congr {α : Type*} (M : PartialFinDFA α)
    {u₁ u₂ : List α} (h : M.eval u₁ = M.eval u₂) (s : List α) :
    M.evalBool (u₁ ++ s) = M.evalBool (u₂ ++ s) := by
  simp only [PartialFinDFA.evalBool_def, PartialFinDFA.eval_def, PartialFinDFA.evalFrom_append]
  rw [← PartialFinDFA.eval_def M u₁, ← PartialFinDFA.eval_def M u₂, h]

private lemma finDFA_evalBool_congr {α : Type*} (M : FinDFA α)
    {u₁ u₂ : List α} (h : M.eval u₁ = M.eval u₂) (s : List α) :
    M.evalBool (u₁ ++ s) = M.evalBool (u₂ ++ s) := by
  simp only [FinDFA.evalBool_def, FinDFA.eval_def, FinDFA.evalFrom_append]
  rw [← FinDFA.eval_def M u₁, ← FinDFA.eval_def M u₂, h]

private lemma partialFinDFA_eval_eq_some_of_evalBool_append {α : Type*} (M : PartialFinDFA α)
    {u v : List α} (h : M.evalBool (u ++ v) = true) : ∃ q, M.eval u = some q := by
  cases hq : M.eval u with
  | none =>
    simp only [PartialFinDFA.evalBool_def, PartialFinDFA.eval_def,
      PartialFinDFA.evalFrom_append] at h
    rw [← PartialFinDFA.eval_def, hq] at h; simp at h
  | some q => exact ⟨q, rfl⟩

private lemma partialFinDFA_lower_bound_of_sep {k : ℕ} (M : PartialFinDFA Bool)
    (P : List Bool → Bool) (hacc : ∀ w, M.evalBool w = P w)
    (p e : Fin k → List Bool) (s : Fin 5 → List Bool)
    (hlive : ∀ i : Fin k, P (p i ++ e i) = true)
    (hsep : ∀ i j : Fin k, i ≠ j → ∃ r : Fin 5, P (p i ++ s r) ≠ P (p j ++ s r)) :
    k ≤ M.stateCount := by
  choose f hf using fun i : Fin k ↦
    partialFinDFA_eval_eq_some_of_evalBool_append M ((hacc (p i ++ e i)).trans (hlive i))
  have hinj : Function.Injective f := fun i j hij ↦ by
    by_contra hne
    obtain ⟨r, hr⟩ := hsep i j hne
    have hc := partialFinDFA_evalBool_congr M
      ((hf i).trans (congrArg some hij) |>.trans (hf j).symm) (s r)
    exact hr ((hacc _).symm.trans (hc.trans (hacc _)))
  simpa using Fintype.card_le_of_injective f hinj

/-- Lower-bound counterexample to Remark 7's `6`-state claim for `azZ n = venkatachalaF n + 1`:
no `PartialFinDFA Bool` accepting `{w | w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF
w.fibEval + 1}` has fewer than `7` live states. -/
theorem no_partialFinDFA_le_six_azEqVenkatachalaAddOne (M : PartialFinDFA Bool)
    (heq : M.accepts =
      {w | w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval + 1}) :
    7 ≤ M.stateCount := by
  have hacc : ∀ w, M.evalBool w = azEqVenkatachalaAddOneDFA.evalBool w := fun w ↦ by
    have hw : M.evalBool w = true ↔ azEqVenkatachalaAddOneDFA.evalBool w = true :=
      (PartialFinDFA.mem_accepts_iff M w).symm.trans <|
        (show w ∈ M.accepts ↔ _ from by rw [heq]; rfl).trans <|
          (mem_accepts_azEqVenkatachalaAddOneDFA_iff w).symm.trans
            (PartialFinDFA.mem_accepts_iff _ w)
    cases h1 : M.evalBool w <;> cases h2 : azEqVenkatachalaAddOneDFA.evalBool w <;> simp_all
  exact partialFinDFA_lower_bound_of_sep M azEqVenkatachalaAddOneDFA.evalBool hacc
    case3P case3E case3S case3_sep_all.1 case3_sep_all.2

/-- Canonical-word lower-bound counterexample to Remark 7's `6`-state claim for
`azZ n = venkatachalaF n + 1`: even when rejecting non-canonical leading zeros, no
`PartialFinDFA Bool` accepting `{w | ∃ n, w = zeckendorfDigits n ∧ azZ n = venkatachalaF n + 1}`
has fewer than `7` live states. -/
theorem no_partialFinDFA_le_six_canon_azEqVenkatachalaAddOne (M : PartialFinDFA Bool)
    (heq : M.accepts = {w | ∃ n, w = zeckendorfDigits n ∧ azZ n = venkatachalaF n + 1}) :
    7 ≤ M.stateCount := by
  have hacc : ∀ w, M.evalBool w = inCase3Canon w := fun w ↦ by
    have hw : M.evalBool w = true ↔ inCase3Canon w = true :=
      (PartialFinDFA.mem_accepts_iff M w).symm.trans <|
        (show w ∈ M.accepts ↔ _ from by rw [heq]; rfl).trans (inCase3Canon_iff w).symm
    cases h1 : M.evalBool w <;> cases h2 : inCase3Canon w <;> simp_all
  exact partialFinDFA_lower_bound_of_sep M inCase3Canon hacc
    case3P case3E case3S case3_sep_canon.1 case3_sep_canon.2

/-- Complete-automaton lower-bound counterexample to Remark 7's `6`-state claim for
`azZ n = venkatachalaF n + 1`: any complete `FinDFA Bool` accepting `{w | w.IsZeckendorfWord ∧
azZ w.fibEval = venkatachalaF w.fibEval + 1}` has at least `8` states (`7` live + `1` sink). -/
theorem no_finDFA_le_seven_azEqVenkatachalaAddOne (M : FinDFA Bool)
    (heq : M.accepts =
      {w | w.IsZeckendorfWord ∧ azZ w.fibEval = venkatachalaF w.fibEval + 1}) :
    8 ≤ M.stateCount := by
  have hacc : ∀ w, M.evalBool w = azEqVenkatachalaAddOneDFA.evalBool w := fun w ↦ by
    have hw : M.evalBool w = true ↔ azEqVenkatachalaAddOneDFA.evalBool w = true :=
      (FinDFA.mem_accepts_iff M w).symm.trans <|
        (show w ∈ M.accepts ↔ _ from by rw [heq]; rfl).trans <|
          (mem_accepts_azEqVenkatachalaAddOneDFA_iff w).symm.trans
            (PartialFinDFA.mem_accepts_iff _ w)
    cases h1 : M.evalBool w <;> cases h2 : azEqVenkatachalaAddOneDFA.evalBool w <;> simp_all
  let p8 : Fin 8 → List Bool := fun i ↦ if h : i.val < 7 then case3P ⟨i.val, h⟩ else [true, true]
  have hdead : ∀ v, azEqVenkatachalaAddOneDFA.evalBool ([true, true] ++ v) = false := fun v ↦ by
    have hnotz : ¬ ([true, true] ++ v).IsZeckendorfWord := fun hzw ↦ by
      rw [List.cons_append, List.cons_append, List.isZeckendorfWord_cons_cons] at hzw; simp at hzw
    have hm := mt (mem_accepts_azEqVenkatachalaAddOneDFA_iff _).mp fun h ↦ hnotz h.1
    rw [PartialFinDFA.mem_accepts_iff] at hm; exact Bool.eq_false_iff.mpr hm
  have hinj : Function.Injective (fun i : Fin 8 ↦ M.eval (p8 i)) := fun i j hij ↦ by
    by_contra hne
    rcases lt_or_ge i.val 7 with hi | hi <;> rcases lt_or_ge j.val 7 with hj | hj
    · obtain ⟨r, hr⟩ := case3_sep_all.2 ⟨i.val, hi⟩ ⟨j.val, hj⟩
        fun h ↦ hne (Fin.ext (by simpa using congrArg Fin.val h))
      have hc := finDFA_evalBool_congr M hij (case3S r)
      simp only [p8, hi, hj, ↓reduceDIte, hacc] at hc; exact hr hc
    · have hi_acc := finDFA_evalBool_congr M hij (case3E ⟨i.val, hi⟩)
      have hnot7 : ¬ j.val < 7 := by omega
      rw [hacc, hacc] at hi_acc; simp only [p8, hi, hnot7, ↓reduceDIte] at hi_acc
      have ht := case3_sep_all.1 ⟨i.val, hi⟩
      rw [hi_acc, hdead _] at ht; exact Bool.false_ne_true ht
    · have hj_acc := finDFA_evalBool_congr M hij.symm (case3E ⟨j.val, hj⟩)
      have hnot7 : ¬ i.val < 7 := by omega
      rw [hacc, hacc] at hj_acc; simp only [p8, hj, hnot7, ↓reduceDIte] at hj_acc
      have ht := case3_sep_all.1 ⟨j.val, hj⟩
      rw [hj_acc, hdead _] at ht; exact Bool.false_ne_true ht
    · exact hne (Fin.ext (by omega))
  simpa using Fintype.card_le_of_injective _ hinj

end Papers.arxiv_2308_06544
