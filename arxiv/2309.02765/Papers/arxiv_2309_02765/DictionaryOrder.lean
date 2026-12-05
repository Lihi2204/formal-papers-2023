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

import Mathlib.Tactic.IntervalCases

/-!
# Maximum Dictionary Order Representation (Section 6: Lemma 7 and Theorem 6)

Formalizes Section 6 (`\label{dicto}`, `main.tex:672-798`):
- Dictionary order on binary strings (`dictLt`) and the maximum dictionary order Fibonacci
  representation `(n)_D` (`dictMaxRep`, Table 2).
- **Lemma 7** (`\label{lem: diffby1}`, `main.tex:713-727`): the lengths of two leading-zero-free
  Fibonacci representations of the same natural number differ by at most `1`.
- Comparator DFA `C_D` (`dictCmpDFA`, `main.tex:730-779`) with the exact 8 non-dead states plus
  dead state described in Section 6.
- **Theorem 6** (`main.tex:702-704`): the set of largest Fibonacci representations in dictionary
  order forms a regular language (both with and without leading zeros) and is perfect.
- Converter DFA `D` (`dictOrderDFA`, `main.tex:781-797`).

## Main definitions

- `Papers.arxiv_2309_02765.dictLt`: dictionary order on `List Bool`.
- `Papers.arxiv_2309_02765.dictMaxRep`: largest leading-zero-free Fibonacci representation
  `(n)_D`.
- `Papers.arxiv_2309_02765.dictMaxLang`, `Papers.arxiv_2309_02765.dictMaxLangNoZero`:
  languages of maximum dictionary order representations (with/without leading zeros).
- `Papers.arxiv_2309_02765.dictCmpDFA`: 9-state comparator DFA `C_D`.
- `Papers.arxiv_2309_02765.dictMaxDFA`, `Papers.arxiv_2309_02765.dictOrderDFA`:
  recognizer DFA for `dictMaxLang` and converter DFA `D`.

## Main results

- `Papers.arxiv_2309_02765.fibRep_length_diff_le_one`: **Lemma 7**.
- `Papers.arxiv_2309_02765.mem_dictCmpDFA_iff`: exactness of `C_D`.
- `Papers.arxiv_2309_02765.dictMaxLang_isRegular`,
  `Papers.arxiv_2309_02765.dictMaxLangNoZero_isRegular`,
  `Papers.arxiv_2309_02765.isPerfectNat_dictMaxLang`: **Theorem 6**.
- `Papers.arxiv_2309_02765.mem_dictOrderDFA_iff`: exactness of converter DFA `D`.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Dictionary order on binary strings -/

/-- Dictionary order on binary strings (`main.tex:676-684`): compare at the first differing
position (`false < true`), and a proper prefix is smaller than a longer extension. -/
@[expose]
def dictLt (s t : List Bool) : Prop :=
  List.Lex (· < ·) s t

/-- Computable Boolean comparison for dictionary order. -/
@[expose]
def dictLtBool : List Bool → List Bool → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | a :: xs, b :: ys =>
      if a = b then dictLtBool xs ys else decide (a < b)

theorem dictLtBool_eq_true_iff : ∀ (s t : List Bool), dictLtBool s t = true ↔ dictLt s t
  | [], [] => by simp [dictLtBool, dictLt]
  | [], b :: ys => ⟨fun _ ↦ List.Lex.nil, fun _ ↦ rfl⟩
  | a :: xs, [] => by
    simp only [dictLtBool, dictLt, Bool.false_eq_true, false_iff]
    intro h; cases h
  | a :: xs, b :: ys => by
    cases a <;> cases b
    · simp only [dictLtBool, ↓reduceIte, dictLtBool_eq_true_iff]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hr => exact False.elim ((lt_irrefl false) hr)
        | cons h' => exact h'
    · simp only [dictLtBool, Bool.false_eq_true, ↓reduceIte, show false < true from by decide,
        decide_true, true_iff]
      exact List.Lex.rel (by decide)
    · simp only [dictLtBool, reduceCtorEq, ↓reduceIte, show ¬(true < false) from by decide,
        decide_false, Bool.false_eq_true, false_iff]
      intro h; cases h with
      | rel hr => exact (show ¬(true < false) from by decide) hr
    · simp only [dictLtBool, ↓reduceIte, dictLtBool_eq_true_iff]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hr => exact False.elim ((lt_irrefl true) hr)
        | cons h' => exact h'

instance instDecidableRelDictLt : DecidableRel dictLt :=
  fun s t ↦ decidable_of_iff (dictLtBool s t = true) (dictLtBool_eq_true_iff s t)

theorem dictLt_irrefl (s : List Bool) : ¬ dictLt s s := by
  induction s with
  | nil => intro h; cases h
  | cons a xs ih =>
    intro h
    cases h with
    | rel hr => exact lt_irrefl a hr
    | cons h' => exact ih h'

theorem dictLt_trans : ∀ {s t u : List Bool}, dictLt s t → dictLt t u → dictLt s u
  | [], _ :: _, _ :: _, _, _ => List.Lex.nil
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h1, List.Lex.rel h2 =>
      List.Lex.rel (lt_trans h1 h2)
  | _ :: _, _ :: _, _ :: _, List.Lex.rel h1, List.Lex.cons _ =>
      List.Lex.rel h1
  | _ :: _, _ :: _, _ :: _, List.Lex.cons _, List.Lex.rel h2 =>
      List.Lex.rel h2
  | _ :: _, _ :: _, _ :: _, List.Lex.cons h1, List.Lex.cons h2 =>
      List.Lex.cons (dictLt_trans h1 h2)

theorem dictLt_trichotomous : ∀ (s t : List Bool), dictLt s t ∨ s = t ∨ dictLt t s
  | [], [] => .inr (.inl rfl)
  | [], _ :: _ => .inl List.Lex.nil
  | _ :: _, [] => .inr (.inr List.Lex.nil)
  | a :: xs, b :: ys => by
    cases a <;> cases b
    · rcases dictLt_trichotomous xs ys with h | rfl | h
      · exact .inl (List.Lex.cons h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (List.Lex.cons h))
    · exact .inl (List.Lex.rel (by decide))
    · exact .inr (.inr (List.Lex.rel (by decide)))
    · rcases dictLt_trichotomous xs ys with h | rfl | h
      · exact .inl (List.Lex.cons h)
      · exact .inr (.inl rfl)
      · exact .inr (.inr (List.Lex.cons h))

theorem dictLt_asymm {s t : List Bool} (h : dictLt s t) : ¬ dictLt t s :=
  fun h' ↦ dictLt_irrefl s (dictLt_trans h h')

/-- Paper dictionary-order examples (`main.tex:680, 683`). -/
theorem dictLt_paper_examples :
    dictLt [true, false, true, true] [true, true, false, false] ∧
    dictLt [true, false, false, true] [true, false, true, true] ∧
    dictLt [true, true, false] [true, true, false, false] := by
  decide

/-! ## Lemma 7: Length difference at most 1 -/

private theorem fibRep_length_le_add_one_aux {s t : List Bool}
    (hs : NoLeadingZero s) (heq : fibVal s = fibVal t) : s.length ≤ t.length + 1 := by
  by_contra hgt
  push Not at hgt
  rcases (noLeadingZero_iff_nil_or_cons_true s).mp hs with rfl | ⟨s', rfl⟩
  · simp at hgt
  · have hs_ge : Nat.fib (s'.length + 2) ≤ fibVal (true :: s') := by simp
    have ht_le : fibVal t + 2 ≤ Nat.fib (t.length + 3) := fibVal_add_two_le t
    have hmono : Nat.fib (t.length + 3) ≤ Nat.fib (s'.length + 2) :=
      Nat.fib_mono (by simp at hgt; omega)
    omega

/-- **Lemma 7 (`\label{lem: diffby1}`, `main.tex:713-727`)**:
The lengths of two leading-zero-free Fibonacci representation strings for the same natural number
differ by at most one. -/
theorem fibRep_length_diff_le_one {s t : List Bool}
    (hs : NoLeadingZero s) (ht : NoLeadingZero t) (heq : fibVal s = fibVal t) :
    s.length ≤ t.length + 1 ∧ t.length ≤ s.length + 1 :=
  ⟨fibRep_length_le_add_one_aux hs heq, fibRep_length_le_add_one_aux ht heq.symm⟩

/-- Every leading-zero-free Fibonacci representation of `n` has length at most
`(zeckendorfWord n).length`. -/
theorem length_le_zeckendorfWord_of_noLeadingZero {s : List Bool}
    (hs : NoLeadingZero s) : s.length ≤ (zeckendorfWord (fibVal s)).length := by
  rcases (noLeadingZero_iff_nil_or_cons_true s).mp hs with rfl | ⟨s', rfl⟩
  · simp
  · have hpos : 0 < fibVal (true :: s') := by
      have hf : 0 < Nat.fib (s'.length + 2) := Nat.fib_pos.mpr (by omega)
      simp only [fibVal_cons_true]
      omega
    rw [length_zeckendorfWord_of_pos hpos]
    have hle : Nat.fib (s'.length + 2) ≤ fibVal (true :: s') := by simp
    have hgf : s'.length + 2 ≤ Nat.greatestFib (fibVal (true :: s')) := Nat.le_greatestFib.mpr hle
    simp only [List.length_cons]
    omega

/-! ## Maximum dictionary order representation `(n)_D` -/

/-- All binary strings of length exactly `k`. -/
@[expose]
def allBitStrings : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 =>
      (allBitStrings k).map (false :: ·) ++ (allBitStrings k).map (true :: ·)

theorem mem_allBitStrings_iff : ∀ {k : ℕ} {s : List Bool},
    s ∈ allBitStrings k ↔ s.length = k
  | 0, [] => by simp [allBitStrings]
  | 0, _ :: _ => by simp [allBitStrings]
  | k + 1, [] => by simp [allBitStrings]
  | k + 1, b :: xs => by
    cases b <;> simp [allBitStrings, mem_allBitStrings_iff]

/-- All binary strings of length at most `k`. -/
@[expose]
def allBitStringsLe (k : ℕ) : List (List Bool) :=
  ((List.range (k + 1)).map allBitStrings).flatten

theorem mem_allBitStringsLe_iff {k : ℕ} {s : List Bool} :
    s ∈ allBitStringsLe k ↔ s.length ≤ k := by
  simp only [allBitStringsLe, List.mem_flatten, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨l, ⟨m, hm, rfl⟩, hs⟩
    rw [mem_allBitStrings_iff] at hs
    omega
  · intro hle
    exact ⟨allBitStrings s.length, ⟨s.length, by omega, rfl⟩, mem_allBitStrings_iff.mpr rfl⟩

/-- Maximum of two binary strings in dictionary order. -/
@[expose]
def dictMax (s t : List Bool) : List Bool :=
  if dictLtBool s t then t else s

theorem dictMax_eq_left_or_right (s t : List Bool) : dictMax s t = s ∨ dictMax s t = t := by
  unfold dictMax
  split_ifs <;> simp

theorem dictLt_or_eq_dictMax_left (s t : List Bool) :
    s = dictMax s t ∨ dictLt s (dictMax s t) := by
  unfold dictMax
  split_ifs with h
  · exact .inr ((dictLtBool_eq_true_iff s t).mp h)
  · exact .inl rfl

theorem dictLt_or_eq_dictMax_right (s t : List Bool) :
    t = dictMax s t ∨ dictLt t (dictMax s t) := by
  unfold dictMax
  split_ifs with h
  · exact .inl rfl
  · rcases dictLt_trichotomous t s with hlt | rfl | hgt
    · exact .inr hlt
    · exact .inl rfl
    · exact False.elim (h ((dictLtBool_eq_true_iff s t).mpr hgt))

/-- Fold maximum in dictionary order over a list of candidates with base element `d`. -/
@[expose]
def listDictMax (d : List Bool) (xs : List (List Bool)) : List Bool :=
  xs.foldl dictMax d

private theorem listDictMax_spec (P : List Bool → Prop) (d : List Bool) (xs : List (List Bool))
    (hd : P d) (hxs : ∀ x ∈ xs, P x) :
    P (listDictMax d xs) ∧
    (d = listDictMax d xs ∨ dictLt d (listDictMax d xs)) ∧
    ∀ x ∈ xs, x = listDictMax d xs ∨ dictLt x (listDictMax d xs) := by
  induction xs generalizing d with
  | nil => exact ⟨hd, .inl rfl, fun x hx ↦ by simp at hx⟩
  | cons a as ih =>
    have ha : P a := hxs a (by simp)
    have has : ∀ x ∈ as, P x := fun x hx ↦ hxs x (by simp [hx])
    have hda : P (dictMax d a) := by
      rcases dictMax_eq_left_or_right d a with h | h <;> rw [h]
      · exact hd
      · exact ha
    obtain ⟨hP, hbase, hrest⟩ := ih (dictMax d a) hda has
    have htrans : ∀ u v w : List Bool, (u = v ∨ dictLt u v) → (v = w ∨ dictLt v w) →
        u = w ∨ dictLt u w := by
      rintro u v w (rfl | h1) (rfl | h2)
      · exact .inl rfl
      · exact .inr h2
      · exact .inr h1
      · exact .inr (dictLt_trans h1 h2)
    refine ⟨hP, htrans d (dictMax d a) _ (dictLt_or_eq_dictMax_left d a) hbase, fun x hx ↦ ?_⟩
    simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact htrans x (dictMax d x) _ (dictLt_or_eq_dictMax_right d x) hbase
    · exact hrest x hx

/-- Largest leading-zero-free Fibonacci representation `(n)_D` of a natural number `n` in
dictionary order (Section 6, `main.tex:685-699`). -/
@[expose]
def dictMaxRep (n : ℕ) : List Bool :=
  let cands := (allBitStringsLe (zeckendorfWord n).length).filter
    (fun s ↦ decide (stripLeadingZeros s = s ∧ fibVal s = n))
  listDictMax (zeckendorfWord n) cands

/-- `dictMaxRep n` has no leading zeros and evaluates to `n`. -/
theorem dictMaxRep_valid (n : ℕ) :
    NoLeadingZero (dictMaxRep n) ∧ fibVal (dictMaxRep n) = n := by
  let P (s : List Bool) : Prop := NoLeadingZero s ∧ fibVal s = n
  have hd : P (zeckendorfWord n) := ⟨noLeadingZero_zeckendorfWord n, fibVal_zeckendorfWord n⟩
  have hxs : ∀ x ∈ (allBitStringsLe (zeckendorfWord n).length).filter
      (fun s ↦ decide (stripLeadingZeros s = s ∧ fibVal s = n)), P x := by
    intro x hx
    rw [List.mem_filter] at hx
    simpa [P, noLeadingZero_iff_strip_eq] using hx.2
  exact (listDictMax_spec P _ _ hd hxs).1

/-- `dictMaxRep n` is maximum in dictionary order among all leading-zero-free Fibonacci
representations of `n`. -/
theorem dictMaxRep_maximal {s : List Bool} (hs : NoLeadingZero s) :
    s = dictMaxRep (fibVal s) ∨ dictLt s (dictMaxRep (fibVal s)) := by
  let n := fibVal s
  let P (x : List Bool) : Prop := NoLeadingZero x ∧ fibVal x = n
  have hd : P (zeckendorfWord n) := ⟨noLeadingZero_zeckendorfWord n, fibVal_zeckendorfWord n⟩
  have hxs : ∀ x ∈ (allBitStringsLe (zeckendorfWord n).length).filter
      (fun t ↦ decide (stripLeadingZeros t = t ∧ fibVal t = n)), P x := by
    intro x hx; rw [List.mem_filter] at hx; simpa [P, noLeadingZero_iff_strip_eq] using hx.2
  have hs_mem : s ∈ (allBitStringsLe (zeckendorfWord n).length).filter
      (fun t ↦ decide (stripLeadingZeros t = t ∧ fibVal t = n)) := by
    rw [List.mem_filter, mem_allBitStringsLe_iff]
    exact ⟨length_le_zeckendorfWord_of_noLeadingZero hs, by
      simp only [decide_eq_true_eq, n, and_true]; exact hs⟩
  exact (listDictMax_spec P _ _ hd hxs).2.2 s hs_mem

/-- Characterization of `dictMaxRep`: a leading-zero-free string `s` equals `dictMaxRep (fibVal s)`
iff no binary string `t` with `[t]_F = [s]_F` satisfies `stripLeadingZeros s < stripLeadingZeros t`
in dictionary order. -/
theorem eq_dictMaxRep_iff {s : List Bool} (hs : NoLeadingZero s) :
    s = dictMaxRep (fibVal s) ↔
      ∀ t : List Bool, fibVal t = fibVal s → ¬ dictLt s (stripLeadingZeros t) := by
  constructor
  · intro heq t ht
    rw [heq]
    have hmax := dictMaxRep_maximal (noLeadingZero_stripLeadingZeros t)
    rw [fibVal_stripLeadingZeros, ht] at hmax
    rcases hmax with h | h
    · rw [h]; exact dictLt_irrefl _
    · exact dictLt_asymm h
  · intro hall
    rcases dictMaxRep_maximal hs with h | hlt
    · exact h
    · exfalso
      have ⟨hno, hfv⟩ := dictMaxRep_valid (fibVal s)
      have hnot := hall (dictMaxRep (fibVal s)) hfv
      rw [hno] at hnot
      exact hnot hlt

/-- Language of maximum dictionary order representations (closed under leading zeros). -/
@[expose]
def dictMaxLang : Language Bool :=
  {s | stripLeadingZeros s = dictMaxRep (fibVal s)}

/-- Language of leading-zero-free maximum dictionary order representations. -/
@[expose]
def dictMaxLangNoZero : Language Bool :=
  {s | NoLeadingZero s ∧ s = dictMaxRep (fibVal s)}

/-- `dictMaxLang` is complete and unambiguous for `ℕ` (`main.tex:686-688`). -/
theorem isPerfectNat_dictMaxLang : IsPerfectNat dictMaxLang := by
  refine ⟨fun n ↦ ⟨dictMaxRep n, ?_, (dictMaxRep_valid n).2⟩, fun x hx y hy hxy ↦ ?_⟩
  · change stripLeadingZeros (dictMaxRep n) = dictMaxRep (fibVal (dictMaxRep n))
    rw [(dictMaxRep_valid n).1, (dictMaxRep_valid n).2]
  · change stripLeadingZeros x = stripLeadingZeros y
    rw [hx, hy, hxy]

/-- `dictMaxLangNoZero` is complete and unambiguous for `ℕ`. -/
theorem isPerfectNat_dictMaxLangNoZero : IsPerfectNat dictMaxLangNoZero := by
  refine ⟨fun n ↦ ⟨dictMaxRep n, ⟨(dictMaxRep_valid n).1, by rw [(dictMaxRep_valid n).2]⟩,
    (dictMaxRep_valid n).2⟩, fun x hx y hy hxy ↦ ?_⟩
  change stripLeadingZeros x = stripLeadingZeros y
  rw [hx.1, hy.1, hx.2, hy.2, hxy]

/-- Verification of Table 2 (`main.tex:694`) for `n = 1, ..., 11`. -/
theorem dictMaxRep_table2 :
    dictMaxRep 1 = [true] ∧
    dictMaxRep 2 = [true, false] ∧
    dictMaxRep 3 = [true, true] ∧
    dictMaxRep 4 = [true, false, true] ∧
    dictMaxRep 5 = [true, true, false] ∧
    dictMaxRep 6 = [true, true, true] ∧
    dictMaxRep 7 = [true, false, true, false] ∧
    dictMaxRep 8 = [true, true, false, false] ∧
    dictMaxRep 9 = [true, true, false, true] ∧
    dictMaxRep 10 = [true, true, true, false] ∧
    dictMaxRep 11 = [true, true, true, true] := by
  have hcheck : ∀ (n K : ℕ) (s : List Bool),
      NoLeadingZero s → fibVal s = n → n < Nat.fib (K + 2) →
      ((allBitStringsLe K).all fun t ↦
        !(decide (stripLeadingZeros t = t ∧ fibVal t = n ∧ dictLt s t))) = true →
      dictMaxRep n = s := by
    intro n K s hno hfv hlt hall
    rw [← hfv]
    refine ((eq_dictMaxRep_iff hno).mpr fun t ht ↦ ?_).symm
    let u := stripLeadingZeros t
    have hu_no : NoLeadingZero u := noLeadingZero_stripLeadingZeros t
    have hu_fv : fibVal u = n := by rw [← hfv, ← ht]; exact fibVal_stripLeadingZeros t
    have hu_len : u.length ≤ K := by
      by_contra hgt
      rcases (noLeadingZero_iff_nil_or_cons_true u).mp hu_no with hnil | ⟨us, hus⟩
      · simp [hnil] at hgt
      · have h1 : Nat.fib (K + 2) ≤ Nat.fib (us.length + 2) := by
          apply Nat.fib_mono
          have := congrArg List.length hus
          simp at this
          omega
        have h2 : Nat.fib (us.length + 2) ≤ fibVal u := by
          rw [hus, fibVal_cons_true]; omega
        omega
    have hu_mem : u ∈ allBitStringsLe K := mem_allBitStringsLe_iff.mpr hu_len
    rw [List.all_eq_true] at hall
    have hfalse := hall u hu_mem
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, not_and] at hfalse
    exact hfalse hu_no hu_fv
  refine ⟨
    hcheck 1 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 2 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 3 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 4 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 5 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 6 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 7 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 8 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 9 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 10 5 _ rfl (by decide) (by decide) (by decide),
    hcheck 11 5 _ rfl (by decide) (by decide) (by decide)⟩

/-! ## Comparator DFA `C_D` (`main.tex:730-779`) -/

/-- Exact 9-state comparator DFA `C_D` (8 non-dead states `0..7` matching `main.tex:742-775`
plus dead state `8`). Accepts `(s', t')` iff `stripLeadingZeros s' > stripLeadingZeros t'` in
dictionary order whenever their stripped lengths differ by at most `1`. -/
@[expose]
def dictCmpDFA : CompDFA (Bool × Bool) where
  numStates := 9
  start := 0
  step q p :=
    match q.val, p.1, p.2 with
    | 0, false, false => 0
    | 0, true, true => 6
    | 0, true, false => 1
    | 0, false, true => 4
    | 1, true, true => 2
    | 1, false, true => 3
    | 1, _, false => 8
    | 2, true, true => 2
    | 2, false, true => 3
    | 2, _, false => 7
    | 3, true, false => 2
    | 3, false, false => 3
    | 3, _, true => 8
    | 4, true, true => 4
    | 4, true, false => 5
    | 4, false, _ => 8
    | 5, false, true => 4
    | 5, false, false => 5
    | 5, true, _ => 7
    | 6, false, false => 6
    | 6, true, true => 6
    | 6, true, false => 7
    | 6, false, true => 8
    | 7, _, _ => 7
    | _, _, _ => 8
  accept q := decide (q.val = 1 ∨ q.val = 2 ∨ q.val = 3 ∨ q.val = 7)

/-- Strict mismatch predicate: `u` and `v` share a prefix `p` followed by `true` in `u` and
`false` in `v`. Once established, appending any symbols preserves `dictLt v u`. -/
private def StrictGtMismatch (u v : List Bool) : Prop :=
  ∃ p us vs, u = p ++ true :: us ∧ v = p ++ false :: vs

private theorem strictGtMismatch_append (a b : Bool) {u v : List Bool}
    (h : StrictGtMismatch u v) : StrictGtMismatch (u ++ [a]) (v ++ [b]) := by
  obtain ⟨p, us, vs, rfl, rfl⟩ := h
  exact ⟨p, us ++ [a], vs ++ [b], by simp [List.append_assoc], by simp [List.append_assoc]⟩

private theorem dictLt_of_strictGtMismatch {u v : List Bool} (h : StrictGtMismatch u v) :
    dictLt v u := by
  obtain ⟨p, us, vs, rfl, rfl⟩ := h
  induction p with
  | nil => exact List.Lex.rel (by decide)
  | cons c ps ih => exact List.Lex.cons ih

private theorem dictLt_append_singleton (u : List Bool) (a : Bool) : dictLt u (u ++ [a]) := by
  induction u with
  | nil => exact List.Lex.nil
  | cons c xs ih => exact List.Lex.cons ih

private theorem stripLeadingZeros_append_singleton (w : List Bool) (b : Bool) :
    stripLeadingZeros (w ++ [b]) =
      if stripLeadingZeros w = [] then (if b then [true] else [])
      else stripLeadingZeros w ++ [b] := by
  induction w with
  | nil => cases b <;> simp
  | cons a xs ih =>
    cases a with
    | false =>
      rw [List.cons_append, stripLeadingZeros_cons_false, stripLeadingZeros_cons_false, ih]
    | true => simp

/-- Full state-invariant characterization of the 9 states of `dictCmpDFA` (`main.tex:742-775`). -/
private theorem dictCmpDFA_invariant (w : List (Bool × Bool)) :
    let u := stripLeadingZeros (w.map Prod.fst)
    let v := stripLeadingZeros (w.map Prod.snd)
    match (dictCmpDFA.toDFA.eval w).val with
    | 0 => u = [] ∧ v = []
    | 1 => u = [true] ∧ v = []
    | 2 => v ≠ [] ∧ u = v ++ [true]
    | 3 => v ≠ [] ∧ u = v ++ [false]
    | 4 => v = u ++ [true]
    | 5 => u ≠ [] ∧ v = u ++ [false]
    | 6 => u ≠ [] ∧ u = v
    | 7 => StrictGtMismatch u v
    | _ => StrictGtMismatch v u ∨ v.length + 2 ≤ u.length ∨ u.length + 2 ≤ v.length := by
  induction w using List.reverseRecOn with
  | nil =>
    exact ⟨rfl, rfl⟩
  | append_singleton ws p ih =>
    rcases p with ⟨a, b⟩
    have hu : stripLeadingZeros ((ws ++ [(a, b)]).map Prod.fst) =
        if stripLeadingZeros (ws.map Prod.fst) = [] then (if a then [true] else [])
        else stripLeadingZeros (ws.map Prod.fst) ++ [a] := by
      rw [List.map_append, List.map_singleton, stripLeadingZeros_append_singleton]
    have hv : stripLeadingZeros ((ws ++ [(a, b)]).map Prod.snd) =
        if stripLeadingZeros (ws.map Prod.snd) = [] then (if b then [true] else [])
        else stripLeadingZeros (ws.map Prod.snd) ++ [b] := by
      rw [List.map_append, List.map_singleton, stripLeadingZeros_append_singleton]
    have heval : dictCmpDFA.toDFA.eval (ws ++ [(a, b)]) =
        dictCmpDFA.step (dictCmpDFA.toDFA.eval ws) (a, b) :=
      DFA.eval_append_singleton dictCmpDFA.toDFA ws (a, b)
    set u0 := stripLeadingZeros (ws.map Prod.fst)
    set v0 := stripLeadingZeros (ws.map Prod.snd)
    change (match (dictCmpDFA.toDFA.eval (ws ++ [(a, b)])).val with
      | 0 => _ | 1 => _ | 2 => _ | 3 => _ | 4 => _ | 5 => _ | 6 => _ | 7 => _ | _ => _)
    rw [heval, hu, hv]
    generalize dictCmpDFA.toDFA.eval ws = q at ih ⊢
    obtain ⟨qv, hqv⟩ := q
    change qv < 9 at hqv
    interval_cases qv <;> cases a <;> cases b <;> simp only [dictCmpDFA, Fin.isValue] at ih ⊢
    · -- q = 0, (false, false) -> 0
      simp [ih.1, ih.2]
    · -- q = 0, (false, true) -> 4
      simp [ih.1, ih.2]
    · -- q = 0, (true, false) -> 1
      simp [ih.1, ih.2]
    · -- q = 0, (true, true) -> 6
      simp [ih.1, ih.2]
    · -- q = 1, (false, false) -> 8
      right; left; simp [ih.1, ih.2]
    · -- q = 1, (false, true) -> 3
      simp [ih.1, ih.2]
    · -- q = 1, (true, false) -> 8
      right; left; simp [ih.1, ih.2]
    · -- q = 1, (true, true) -> 2
      simp [ih.1, ih.2]
    · -- q = 2, (false, false) -> 7
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte]
      exact ⟨v0, [false], [], by simp [ih.2, List.append_assoc], by simp⟩
    · -- q = 2, (false, true) -> 3
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      rw [ih.2, List.append_assoc]; rfl
    · -- q = 2, (true, false) -> 7
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte]
      exact ⟨v0, [true], [], by simp [ih.2, List.append_assoc], by simp⟩
    · -- q = 2, (true, true) -> 2
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      rw [ih.2, List.append_assoc]; rfl
    · -- q = 3, (false, false) -> 3
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      rw [ih.2, List.append_assoc]; rfl
    · -- q = 3, (false, true) -> 8
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte]
      left
      exact ⟨v0, [], [false], by simp, by simp [ih.2, List.append_assoc]⟩
    · -- q = 3, (true, false) -> 2
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      rw [ih.2, List.append_assoc]; rfl
    · -- q = 3, (true, true) -> 8
      have hu0_ne : u0 ≠ [] := by rw [ih.2]; simp
      simp only [hu0_ne, ih.1, ↓reduceIte]
      left
      exact ⟨v0, [], [true], by simp, by simp [ih.2, List.append_assoc]⟩
    · -- q = 4, (false, false) -> 8
      have hv0_ne : v0 ≠ [] := by rw [ih]; simp
      by_cases hu0 : u0 = []
      · right; right; simp [hu0, ih]
      · simp only [hu0, hv0_ne, ↓reduceIte]
        left
        exact ⟨u0, [false], [], by simp [ih, List.append_assoc], by simp⟩
    · -- q = 4, (false, true) -> 8
      have hv0_ne : v0 ≠ [] := by rw [ih]; simp
      by_cases hu0 : u0 = []
      · right; right; simp [hu0, ih]
      · simp only [hu0, hv0_ne, ↓reduceIte]
        left
        exact ⟨u0, [true], [], by simp [ih, List.append_assoc], by simp⟩
    · -- q = 4, (true, false) -> 5
      have hv0_ne : v0 ≠ [] := by rw [ih]; simp
      by_cases hu0 : u0 = []
      · simp [hu0, ih]
      · simp only [hu0, hv0_ne, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
          not_false_eq_true, true_and]
        rw [ih, List.append_assoc]; rfl
    · -- q = 4, (true, true) -> 4
      have hv0_ne : v0 ≠ [] := by rw [ih]; simp
      by_cases hu0 : u0 = []
      · simp [hu0, ih]
      · simp only [hu0, hv0_ne, ↓reduceIte]
        rw [ih, List.append_assoc]; rfl
    · -- q = 5, (false, false) -> 5
      have hv0_ne : v0 ≠ [] := by rw [ih.2]; simp
      simp only [ih.1, hv0_ne, ↓reduceIte, ne_eq, List.append_eq_nil_iff, reduceCtorEq, and_false,
        not_false_eq_true, true_and]
      rw [ih.2, List.append_assoc]; rfl
    · -- q = 5, (false, true) -> 4
      have hv0_ne : v0 ≠ [] := by rw [ih.2]; simp
      simp only [ih.1, hv0_ne, ↓reduceIte]
      rw [ih.2, List.append_assoc]; rfl
    · -- q = 5, (true, false) -> 7
      have hv0_ne : v0 ≠ [] := by rw [ih.2]; simp
      simp only [ih.1, hv0_ne, ↓reduceIte]
      exact ⟨u0, [], [false], by simp, by simp [ih.2, List.append_assoc]⟩
    · -- q = 5, (true, true) -> 7
      have hv0_ne : v0 ≠ [] := by rw [ih.2]; simp
      simp only [ih.1, hv0_ne, ↓reduceIte]
      exact ⟨u0, [], [true], by simp, by simp [ih.2, List.append_assoc]⟩
    · -- q = 6, (false, false) -> 6
      have hv0_ne : v0 ≠ [] := by rw [← ih.2]; exact ih.1
      simp [hv0_ne, ih.2]
    · -- q = 6, (false, true) -> 8
      have hv0_ne : v0 ≠ [] := by rw [← ih.2]; exact ih.1
      simp only [ih.1, hv0_ne, ↓reduceIte]
      left
      exact ⟨u0, [], [], by rw [ih.2], rfl⟩
    · -- q = 6, (true, false) -> 7
      have hv0_ne : v0 ≠ [] := by rw [← ih.2]; exact ih.1
      simp only [ih.1, hv0_ne, ↓reduceIte]
      exact ⟨u0, [], [], rfl, by rw [ih.2]⟩
    · -- q = 6, (true, true) -> 6
      have hv0_ne : v0 ≠ [] := by rw [← ih.2]; exact ih.1
      simp [hv0_ne, ih.2]
    · -- q = 7, (false, false) -> 7
      have hu0_ne : u0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := ih; rw [hp]; simp
      have hv0_ne : v0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := ih; rw [hp]; simp
      simp only [hu0_ne, hv0_ne, ↓reduceIte]
      exact strictGtMismatch_append false false ih
    · -- q = 7, (false, true) -> 7
      have hu0_ne : u0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := ih; rw [hp]; simp
      have hv0_ne : v0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := ih; rw [hp]; simp
      simp only [hu0_ne, hv0_ne, ↓reduceIte]
      exact strictGtMismatch_append false true ih
    · -- q = 7, (true, false) -> 7
      have hu0_ne : u0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := ih; rw [hp]; simp
      have hv0_ne : v0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := ih; rw [hp]; simp
      simp only [hu0_ne, hv0_ne, ↓reduceIte]
      exact strictGtMismatch_append true false ih
    · -- q = 7, (true, true) -> 7
      have hu0_ne : u0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := ih; rw [hp]; simp
      have hv0_ne : v0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := ih; rw [hp]; simp
      simp only [hu0_ne, hv0_ne, ↓reduceIte]
      exact strictGtMismatch_append true true ih
    · -- q = 8, (false, false) -> 8
      rcases ih with hm | hlen | hlen
      · have hu0_ne : u0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := hm; rw [hp]; simp
        have hv0_ne : v0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := hm; rw [hp]; simp
        simp only [hu0_ne, hv0_ne, ↓reduceIte]
        exact .inl (strictGtMismatch_append false false hm)
      · right; left
        (split_ifs <;> simp_all); omega
      · right; right
        (split_ifs <;> simp_all); omega
    · -- q = 8, (false, true) -> 8
      rcases ih with hm | hlen | hlen
      · have hu0_ne : u0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := hm; rw [hp]; simp
        have hv0_ne : v0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := hm; rw [hp]; simp
        simp only [hu0_ne, hv0_ne, ↓reduceIte]
        exact .inl (strictGtMismatch_append true false hm)
      · right; left
        split_ifs <;> simp_all
      · right; right
        (split_ifs <;> simp_all); omega
    · -- q = 8, (true, false) -> 8
      rcases ih with hm | hlen | hlen
      · have hu0_ne : u0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := hm; rw [hp]; simp
        have hv0_ne : v0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := hm; rw [hp]; simp
        simp only [hu0_ne, hv0_ne, ↓reduceIte]
        exact .inl (strictGtMismatch_append false true hm)
      · right; left
        (split_ifs <;> simp_all); omega
      · right; right
        split_ifs <;> simp_all
    · -- q = 8, (true, true) -> 8
      rcases ih with hm | hlen | hlen
      · have hu0_ne : u0 ≠ [] := by obtain ⟨p, _, vs, _, hp⟩ := hm; rw [hp]; simp
        have hv0_ne : v0 ≠ [] := by obtain ⟨p, us, _, hp, _⟩ := hm; rw [hp]; simp
        simp only [hu0_ne, hv0_ne, ↓reduceIte]
        exact .inl (strictGtMismatch_append true true hm)
      · right; left
        split_ifs <;> simp_all
      · right; right
        split_ifs <;> simp_all

/-- **Exactness of comparator DFA `C_D` (`main.tex:730-779`)**:
Whenever the stripped lengths of `s'` and `t'` differ by at most `1`, `dictCmpDFA` accepts
`(s', t')` iff `stripLeadingZeros s' > stripLeadingZeros t'` in dictionary order. -/
theorem mem_dictCmpDFA_iff {w : List (Bool × Bool)}
    (hdiff :
      (stripLeadingZeros (w.map Prod.fst)).length ≤
        (stripLeadingZeros (w.map Prod.snd)).length + 1 ∧
      (stripLeadingZeros (w.map Prod.snd)).length ≤
        (stripLeadingZeros (w.map Prod.fst)).length + 1) :
    w ∈ dictCmpDFA.lang ↔
      dictLt (stripLeadingZeros (w.map Prod.snd)) (stripLeadingZeros (w.map Prod.fst)) := by
  have hinv := dictCmpDFA_invariant w
  set u := stripLeadingZeros (w.map Prod.fst)
  set v := stripLeadingZeros (w.map Prod.snd)
  change (dictCmpDFA.accept (dictCmpDFA.toDFA.eval w) = true) ↔ dictLt v u
  generalize dictCmpDFA.toDFA.eval w = q at hinv ⊢
  obtain ⟨qv, hqv⟩ := q
  change qv < 9 at hqv
  interval_cases qv <;> simp only [dictCmpDFA, decide_eq_true_eq] at hinv ⊢
  · -- q = 0
    have hlhs : ¬ (0 = 1 ∨ 0 = 2 ∨ 0 = 3 ∨ 0 = 7) := by decide
    simp only [hlhs, hinv.1, hinv.2, false_iff]
    exact dictLt_irrefl []
  · -- q = 1
    simp only [hinv.1, hinv.2, true_or, true_iff]
    exact List.Lex.nil
  · -- q = 2
    simp only [hinv.2, true_or, or_true, true_iff]
    exact dictLt_append_singleton v true
  · -- q = 3
    simp only [hinv.2, true_or, or_true, true_iff]
    exact dictLt_append_singleton v false
  · -- q = 4
    have hlhs : ¬ (4 = 1 ∨ 4 = 2 ∨ 4 = 3 ∨ 4 = 7) := by decide
    simp only [hlhs, hinv, false_iff]
    exact dictLt_asymm (dictLt_append_singleton u true)
  · -- q = 5
    have hlhs : ¬ (5 = 1 ∨ 5 = 2 ∨ 5 = 3 ∨ 5 = 7) := by decide
    simp only [hlhs, hinv.2, false_iff]
    exact dictLt_asymm (dictLt_append_singleton u false)
  · -- q = 6
    have hlhs : ¬ (6 = 1 ∨ 6 = 2 ∨ 6 = 3 ∨ 6 = 7) := by decide
    simp only [hlhs, hinv.2, false_iff]
    exact dictLt_irrefl v
  · -- q = 7
    simp only [or_true, true_iff]
    exact dictLt_of_strictGtMismatch hinv
  · -- q = 8
    have hlhs : ¬ (8 = 1 ∨ 8 = 2 ∨ 8 = 3 ∨ 8 = 7) := by decide
    simp only [hlhs, false_iff]
    rcases hinv with hm | hlen | hlen
    · exact dictLt_asymm (dictLt_of_strictGtMismatch hm)
    · omega
    · omega

/-! ## Theorem 6: Regularity of maximum dictionary order representations & DFA `D` -/

/-- Pair DFA accepting `(s, t)` iff `[s]_F = [t]_F` and `stripLeadingZeros s < stripLeadingZeros t`
in dictionary order. -/
@[expose]
def strictlyBetterRepDFA : CompDFA (Bool × Bool) :=
  ((fibZeroSumCompDFA 1).comap boolPairDiff).inter (dictCmpDFA.comap Prod.swap)

theorem mem_strictlyBetterRepDFA_iff (w : List (Bool × Bool)) :
    w ∈ strictlyBetterRepDFA.lang ↔
      fibVal (w.map Prod.fst) = fibVal (w.map Prod.snd) ∧
        dictLt (stripLeadingZeros (w.map Prod.fst)) (stripLeadingZeros (w.map Prod.snd)) := by
  rw [strictlyBetterRepDFA, CompDFA.lang_inter, Language.mem_inf, CompDFA.mem_lang_comap,
    CompDFA.mem_lang_comap]
  have hbd : ∀ d ∈ w.map boolPairDiff, |d| ≤ (1 : ℤ) := by
    intro d hd; rw [List.mem_map] at hd; obtain ⟨⟨a, b⟩, _, rfl⟩ := hd
    cases a <;> cases b <;> decide
  rw [mem_fibZeroSumCompDFA_iff hbd]
  have hsub : fibValℤ (w.map boolPairDiff) =
      (fibVal (w.map Prod.fst) : ℤ) - (fibVal (w.map Prod.snd) : ℤ) := by
    have hmap : ∀ xs : List (Bool × Bool), xs.map boolPairDiff =
        List.zipWith (· - ·)
          ((xs.map Prod.fst).map (fun b ↦ if b then (1 : ℤ) else 0))
          ((xs.map Prod.snd).map (fun b ↦ if b then (1 : ℤ) else 0)) := by
      intro xs; induction xs with
      | nil => rfl
      | cons p ps ih => simp only [List.map_cons, List.zipWith_cons_cons, ih]; rfl
    rw [hmap w, fibValℤ_zipWith_sub (by simp), fibValℤ_map_bool, fibValℤ_map_bool]
  have hfv_iff : fibValℤ (w.map boolPairDiff) = 0 ↔
      fibVal (w.map Prod.fst) = fibVal (w.map Prod.snd) := by
    rw [hsub]; omega
  rw [hfv_iff]
  refine and_congr_right fun hfv ↦ ?_
  have hdiff_orig := fibRep_length_diff_le_one
    (noLeadingZero_stripLeadingZeros (w.map Prod.fst))
    (noLeadingZero_stripLeadingZeros (w.map Prod.snd))
    (by simpa using hfv)
  have hfst : (w.map Prod.swap).map Prod.fst = w.map Prod.snd := by
    rw [List.map_map]; rfl
  have hsnd : (w.map Prod.swap).map Prod.snd = w.map Prod.fst := by
    rw [List.map_map]; rfl
  have hdiff_swap :
      (stripLeadingZeros ((w.map Prod.swap).map Prod.fst)).length ≤
        (stripLeadingZeros ((w.map Prod.swap).map Prod.snd)).length + 1 ∧
      (stripLeadingZeros ((w.map Prod.swap).map Prod.snd)).length ≤
        (stripLeadingZeros ((w.map Prod.swap).map Prod.fst)).length + 1 := by
    rw [hfst, hsnd]
    exact ⟨hdiff_orig.2, hdiff_orig.1⟩
  rw [mem_dictCmpDFA_iff hdiff_swap, hfst, hsnd]

/-- Project out the second component (`t`) of `strictlyBetterRepDFA` into a `CompNFA Bool`. -/
@[expose]
def existsBetterRepShortNFA : CompNFA Bool where
  numStates := strictlyBetterRepDFA.numStates
  start q := decide (q = strictlyBetterRepDFA.start)
  step q a q' :=
    decide (strictlyBetterRepDFA.step q (a, false) = q') ||
    decide (strictlyBetterRepDFA.step q (a, true) = q')
  accept := strictlyBetterRepDFA.accept

private theorem evalFrom_existsBetterRepShortNFA_iff
    (s : Fin existsBetterRepShortNFA.numStates) (w : List Bool)
    (q : Fin existsBetterRepShortNFA.numStates) :
    existsBetterRepShortNFA.evalFrom (fun x ↦ decide (x = s)) w q = true ↔
      ∃ t : List Bool, t.length = w.length ∧
        strictlyBetterRepDFA.toDFA.evalFrom s (List.zip w t) = q := by
  induction w generalizing s with
  | nil =>
    simp only [CompNFA.evalFrom_nil, List.length_nil, List.length_eq_zero_iff]
    constructor
    · intro h
      rw [decide_eq_true_eq] at h
      exact ⟨[], rfl, h.symm⟩
    · rintro ⟨t, rfl, ht⟩
      exact decide_eq_true ht.symm
  | cons a ws ih =>
    simp only [CompNFA.evalFrom_cons]
    rw [CompNFA.evalFrom_iff_exists_start]
    constructor
    · rintro ⟨q1, hq1, hrun⟩
      rw [CompNFA.stepPred_eq_true_iff] at hq1
      obtain ⟨s', hs', hst⟩ := hq1
      simp only [decide_eq_true_eq] at hs'
      subst hs'
      rw [ih q1] at hrun
      obtain ⟨t, htlen, htrun⟩ := hrun
      simp only [existsBetterRepShortNFA, Bool.or_eq_true, decide_eq_true_eq] at hst
      rcases hst with h0 | h1
      · refine ⟨false :: t, by simp [htlen], ?_⟩
        rw [List.zip_cons_cons]
        change strictlyBetterRepDFA.toDFA.evalFrom
          (strictlyBetterRepDFA.step s' (a, false)) (List.zip ws t) = q
        rwa [h0]
      · refine ⟨true :: t, by simp [htlen], ?_⟩
        rw [List.zip_cons_cons]
        change strictlyBetterRepDFA.toDFA.evalFrom
          (strictlyBetterRepDFA.step s' (a, true)) (List.zip ws t) = q
        rwa [h1]
    · rintro ⟨t, htlen, htrun⟩
      cases t with
      | nil => simp at htlen
      | cons b ts =>
        rw [List.zip_cons_cons] at htrun
        let t' : Fin existsBetterRepShortNFA.numStates := strictlyBetterRepDFA.step s (a, b)
        change strictlyBetterRepDFA.toDFA.evalFrom t' (List.zip ws ts) = q at htrun
        refine ⟨t', ?_, ?_⟩
        · rw [CompNFA.stepPred_eq_true_iff]
          refine ⟨s, decide_eq_true rfl, ?_⟩
          cases b <;> simp [existsBetterRepShortNFA, t']
        · rw [ih]
          exact ⟨ts, by simpa using htlen, htrun⟩

/-- Constructive finite DFA recognizing `dictMaxLang` (Theorem 6, `main.tex:702-779`). -/
@[expose]
def dictMaxDFA : CompDFA Bool :=
  ((existsBetterRepShortNFA.padLeftClosure false).toCompDFA).compl

/-- Exactness of `dictMaxDFA`: accepts `s` iff `s ∈ dictMaxLang`. -/
theorem mem_dictMaxDFA_iff (s : List Bool) : s ∈ dictMaxDFA.lang ↔ s ∈ dictMaxLang := by
  simp only [dictMaxDFA, CompDFA.lang_compl, CompNFA.lang_toCompDFA]
  change (¬ s ∈ (existsBetterRepShortNFA.padLeftClosure false).lang) ↔
    stripLeadingZeros s = dictMaxRep (fibVal s)
  rw [CompNFA.mem_lang_padLeftClosure_iff]
  have hshort : ∀ w : List Bool,
      w ∈ existsBetterRepShortNFA.lang ↔
      ∃ t : List Bool, t.length = w.length ∧
        fibVal t = fibVal w ∧ dictLt (stripLeadingZeros w) (stripLeadingZeros t) := by
    intro w
    rw [CompNFA.mem_lang_iff]
    constructor
    · rintro ⟨q, hrun, hacc⟩
      obtain ⟨t, htlen, hq⟩ := (evalFrom_existsBetterRepShortNFA_iff _ w q).mp hrun
      have hmem : List.zip w t ∈ strictlyBetterRepDFA.lang := by
        change strictlyBetterRepDFA.accept
          (strictlyBetterRepDFA.toDFA.evalFrom strictlyBetterRepDFA.start (List.zip w t)) = true
        rw [hq]
        exact hacc
      rw [mem_strictlyBetterRepDFA_iff, List.map_fst_zip (le_of_eq htlen.symm),
        List.map_snd_zip (le_of_eq htlen)] at hmem
      exact ⟨t, htlen, hmem.1.symm, hmem.2⟩
    · rintro ⟨t, htlen, hfv, hlt⟩
      have hmem : List.zip w t ∈ strictlyBetterRepDFA.lang := by
        rw [mem_strictlyBetterRepDFA_iff, List.map_fst_zip (le_of_eq htlen.symm),
          List.map_snd_zip (le_of_eq htlen)]
        exact ⟨hfv.symm, hlt⟩
      refine ⟨strictlyBetterRepDFA.toDFA.eval (List.zip w t), ?_, ?_⟩
      · exact (evalFrom_existsBetterRepShortNFA_iff _ w _).mpr ⟨t, htlen, rfl⟩
      · exact hmem
  simp only [hshort]
  have hchar := eq_dictMaxRep_iff (noLeadingZero_stripLeadingZeros s)
  rw [fibVal_stripLeadingZeros] at hchar
  rw [hchar]
  constructor
  · intro hno t hfv hlt
    apply hno
    let L := max s.length t.length
    refine ⟨L - s.length, List.replicate (L - t.length) false ++ t, ?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate, L]; omega
    · simpa using hfv
    · simpa using hlt
  · rintro hall ⟨m, t, _, hfv, hlt⟩
    simp only [fibVal_replicate_false_append, stripLeadingZeros_replicate_false_append] at hfv hlt
    exact hall t hfv hlt

/-- **Theorem 6 (`main.tex:702-704`)**: The set of largest Fibonacci representations in dictionary
order (allowing leading zeros) forms a regular language. -/
theorem dictMaxLang_isRegular : dictMaxLang.IsRegular := by
  have heq : dictMaxDFA.lang = dictMaxLang := Set.ext mem_dictMaxDFA_iff
  rw [← heq]
  exact dictMaxDFA.isRegular_lang

/-- 3-state DFA recognizing leading-zero-free binary strings (`[]` or starting with `true`). -/
@[expose]
def noLeadingZeroDFA : CompDFA Bool where
  numStates := 3
  start := 0
  step q b :=
    match q.val, b with
    | 0, true => 1
    | 0, false => 2
    | 1, _ => 1
    | _, _ => 2
  accept q := decide (q.val ≠ 2)

theorem mem_noLeadingZeroDFA_iff (w : List Bool) :
    w ∈ noLeadingZeroDFA.lang ↔ NoLeadingZero w := by
  let q1 : Fin noLeadingZeroDFA.numStates := ⟨1, by decide⟩
  let q2 : Fin noLeadingZeroDFA.numStates := ⟨2, by decide⟩
  have h1 : ∀ ws : List Bool, noLeadingZeroDFA.toDFA.evalFrom q1 ws = q1 := by
    intro ws; induction ws with
    | nil => rfl
    | cons _ _ ih => exact ih
  have h2 : ∀ ws : List Bool, noLeadingZeroDFA.toDFA.evalFrom q2 ws = q2 := by
    intro ws; induction ws with
    | nil => rfl
    | cons _ _ ih => exact ih
  cases w with
  | nil =>
    change noLeadingZeroDFA.accept noLeadingZeroDFA.start = true ↔ NoLeadingZero []
    simp [noLeadingZeroDFA, noLeadingZero_nil]
  | cons b bs =>
    cases b with
    | true =>
      change noLeadingZeroDFA.accept (noLeadingZeroDFA.toDFA.evalFrom q1 bs) = true ↔
        NoLeadingZero (true :: bs)
      rw [h1]
      simp [noLeadingZeroDFA, q1, noLeadingZero_cons_true]
    | false =>
      change noLeadingZeroDFA.accept (noLeadingZeroDFA.toDFA.evalFrom q2 bs) = true ↔
        NoLeadingZero (false :: bs)
      rw [h2]
      simp only [noLeadingZeroDFA, q2, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, false_iff]
      rw [noLeadingZero_iff_nil_or_cons_true]
      simp

/-- **Theorem 6 (leading-zero-free version, `main.tex:702-704`)**: The set of largest
leading-zero-free Fibonacci representations in dictionary order forms a regular language. -/
theorem dictMaxLangNoZero_isRegular : dictMaxLangNoZero.IsRegular := by
  have heq : (noLeadingZeroDFA.inter dictMaxDFA).lang = dictMaxLangNoZero := by
    ext s
    rw [CompDFA.lang_inter, Language.mem_inf, mem_noLeadingZeroDFA_iff, mem_dictMaxDFA_iff]
    constructor
    · rintro ⟨hno, hmax⟩
      change stripLeadingZeros s = dictMaxRep (fibVal s) at hmax
      exact ⟨hno, by rwa [hno] at hmax⟩
    · rintro ⟨hno, hmax⟩
      exact ⟨hno, by change stripLeadingZeros s = dictMaxRep (fibVal s); rwa [hno]⟩
  rw [← heq]
  exact (noLeadingZeroDFA.inter dictMaxDFA).isRegular_lang

/-- Converter DFA `D` (`dictOrder`, `main.tex:781-797`): accepts `(s, y)` iff `y` is a Zeckendorf
representation, `[s]_F = [y]_F`, and `s` is the maximum dictionary order representation of
`[y]_F`. -/
@[expose]
def dictOrderDFA : CompDFA (Bool × Bool) :=
  fcanonCompDFA.inter (dictMaxDFA.comap Prod.fst)

/-- Exactness of converter DFA `D` (`main.tex:781-797`). -/
theorem mem_dictOrderDFA_iff (w : List (Bool × Bool)) :
    w ∈ dictOrderDFA.lang ↔
      fibVal (w.map Prod.fst) = fibVal (w.map Prod.snd) ∧
      IsZeckendorfWord (w.map Prod.snd) ∧
      w.map Prod.fst ∈ dictMaxLang := by
  rw [dictOrderDFA, CompDFA.lang_inter, Language.mem_inf, mem_fcanonCompDFA_iff,
    CompDFA.mem_lang_comap, mem_dictMaxDFA_iff]
  tauto

end Papers.arxiv_2309_02765
