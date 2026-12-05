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

public import Papers.arxiv_2309_02765.HajnalSystems
public import Papers.arxiv_2309_02765.Converter
public import Mathlib.Computability.DFA

import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Bunder NegaFibonacci Representation (Section 5)

Formalizes Bunder's negaFibonacci representation for all integers from Section 5
(`\label{allint}`, `main.tex:611-670`):
- Bridge `negaFibValBin_eq_negaFibVal` between `∑ b_j F_{-j}` and alternating-sign `∑ a_j F_j`
  via `Int.fib_neg_natCast`.
- `bunderLang`, perfection for all `ℤ` (`isNegaFibPerfect_bunder`), and exact 6-state total /
  5 non-dead DFA `bunderDFA` (Figure 6, `main.tex:625-637`).
- Right-shift transducer `rshiftFibDFA` (Figure 7, `main.tex:645-652`), `lastBitDFA`
  (`main.tex:656`), and `fcanon3Rel` / `fcanon3NegRel` (`main.tex:657-668`).

## Main definitions

- `Papers.arxiv_2309_02765.binToBunderSigned`, `Papers.arxiv_2309_02765.activeNegaTerms`,
  `Papers.arxiv_2309_02765.IsBunderTerms`, `Papers.arxiv_2309_02765.bunderLang`,
  `Papers.arxiv_2309_02765.bunderDFA`, `Papers.arxiv_2309_02765.rshiftFibDFA`,
  `Papers.arxiv_2309_02765.lastBitDFA`, `Papers.arxiv_2309_02765.fcanon3Rel`,
  `Papers.arxiv_2309_02765.fcanon3NegRel`.

## Main results

- `Papers.arxiv_2309_02765.negaFibValBin_eq_negaFibVal`,
  `Papers.arxiv_2309_02765.bunderLang_isRegular`,
  `Papers.arxiv_2309_02765.mem_rshiftFibDFA_accepts_iff`,
  `Papers.arxiv_2309_02765.mem_lastBitDFA_accepts_iff`,
  `Papers.arxiv_2309_02765.fcanon3Rel_sound`,
  `Papers.arxiv_2309_02765.fcanon3NegRel_sound`,
  `Papers.arxiv_2309_02765.isNegaFibPerfect_bunder`.
-/

public section

namespace Papers.arxiv_2309_02765

private theorem nat_lt_fib_add_two_b (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib]
  | succ k ih =>
    have h : k + 1 + 2 = (k + 1) + 2 := rfl
    rw [h, Nat.fib_add_two]
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2]
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    omega

/-! ## Bunder's NegaFibonacci Representation (`main.tex:611-670`) -/

/-- Convert a binary negaFibonacci string `b_t ... b_1` to the signed string `a_t ... a_1` with
`a_j = (-1)^{j+1} b_j` (`main.tex:613-622`). -/
@[expose]
def binToBunderSigned : List Bool → List SignedDigit
  | [] => []
  | b :: xs =>
      (if b then if (xs.length + 1) % 2 = 1 then .pos else .neg else .zero) ::
        binToBunderSigned xs

private theorem length_binToBunderSigned (w : List Bool) :
    (binToBunderSigned w).length = w.length := by
  induction w with
  | nil => rfl
  | cons b xs ih => simp [binToBunderSigned, ih]

/-- Equivalence of negative-index `Int.fib (-j)` evaluation (`negaFibValBin`) and alternating-sign
positive-index `negaFibVal` via `Int.fib_neg_natCast` (`main.tex:613-617`). -/
theorem negaFibValBin_eq_negaFibVal (w : List Bool) :
    negaFibValBin w = negaFibVal (binToBunderSigned w) := by
  induction w with
  | nil => rfl
  | cons b xs ih =>
    simp only [negaFibValBin_cons, binToBunderSigned, negaFibVal_cons, length_binToBunderSigned, ih]
    cases b with
    | false => simp
    | true =>
      have hneg := Int.fib_neg_natCast (xs.length + 1)
      simp only [↓reduceIte]
      rw [hneg]
      by_cases hodd : (xs.length + 1) % 2 = 1
      · have hpow : (-1 : ℤ) ^ (xs.length + 1 + 1) = 1 := by
          have hev : Even (xs.length + 1 + 1) := ⟨(xs.length + 2) / 2, by omega⟩
          exact Even.neg_one_pow hev
        simp [hodd, hpow]
      · have hpow : (-1 : ℤ) ^ (xs.length + 1 + 1) = -1 := by
          have hod : Odd (xs.length + 1 + 1) := ⟨(xs.length + 1) / 2, by omega⟩
          exact Odd.neg_one_pow hod
        simp [hodd, hpow]

/-- Active signed terms of a negaFibonacci string `a_t ... a_1` in descending index order
(indices `≥ 1`). -/
@[expose]
def activeNegaTerms : List SignedDigit → List (ℕ × Bool)
  | [] => []
  | .zero :: xs => activeNegaTerms xs
  | .pos :: xs => (xs.length + 1, true) :: activeNegaTerms xs
  | .neg :: xs => (xs.length + 1, false) :: activeNegaTerms xs

@[simp]
theorem activeNegaTerms_nil : activeNegaTerms [] = [] := rfl

@[simp]
theorem activeNegaTerms_cons_zero (xs : List SignedDigit) :
    activeNegaTerms (.zero :: xs) = activeNegaTerms xs := rfl

@[simp]
theorem activeNegaTerms_cons_pos (xs : List SignedDigit) :
    activeNegaTerms (.pos :: xs) = (xs.length + 1, true) :: activeNegaTerms xs := rfl

@[simp]
theorem activeNegaTerms_cons_neg (xs : List SignedDigit) :
    activeNegaTerms (.neg :: xs) = (xs.length + 1, false) :: activeNegaTerms xs := rfl

private theorem signedTermsVal_activeNegaTerms (x : List SignedDigit) :
    signedTermsVal (activeNegaTerms x) = negaFibVal x := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

private theorem mem_activeNegaTerms_bounds {x : List SignedDigit} {p : ℕ × Bool}
    (hp : p ∈ activeNegaTerms x) : 1 ≤ p.1 ∧ p.1 ≤ x.length := by
  induction x with
  | nil => simp at hp
  | cons d xs ih =>
    cases d with
    | zero => have ⟨h1, h2⟩ := ih hp; exact ⟨h1, by simp; omega⟩
    | pos =>
      simp only [activeNegaTerms_cons_pos, List.mem_cons] at hp
      rcases hp with rfl | hm
      · exact ⟨by omega, by simp⟩
      · have ⟨h1, h2⟩ := ih hm; exact ⟨h1, by simp; omega⟩
    | neg =>
      simp only [activeNegaTerms_cons_neg, List.mem_cons] at hp
      rcases hp with rfl | hm
      · exact ⟨by omega, by simp⟩
      · have ⟨h1, h2⟩ := ih hm; exact ⟨h1, by simp; omega⟩

private theorem activeNegaTerms_pairwise_gt (x : List SignedDigit) :
    (activeNegaTerms x).Pairwise (fun p q ↦ q.1 < p.1) := by
  induction x with
  | nil => simp
  | cons d xs ih =>
    cases d with
    | zero => exact ih
    | pos =>
      rw [activeNegaTerms_cons_pos, List.pairwise_cons]
      exact ⟨fun q hq ↦ by have := (mem_activeNegaTerms_bounds hq).2; omega, ih⟩
    | neg =>
      rw [activeNegaTerms_cons_neg, List.pairwise_cons]
      exact ⟨fun q hq ↦ by have := (mem_activeNegaTerms_bounds hq).2; omega, ih⟩

private theorem activeNegaTerms_append_zero (x : List SignedDigit) :
    activeNegaTerms (x ++ [.zero]) = (activeNegaTerms x).map (fun p ↦ (p.1 + 1, p.2)) := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

private theorem activeNegaTerms_append_pos (x : List SignedDigit) :
    activeNegaTerms (x ++ [.pos]) =
      (activeNegaTerms x).map (fun p ↦ (p.1 + 1, p.2)) ++ [(1, true)] := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

private theorem activeNegaTerms_append_neg (x : List SignedDigit) :
    activeNegaTerms (x ++ [.neg]) =
      (activeNegaTerms x).map (fun p ↦ (p.1 + 1, p.2)) ++ [(1, false)] := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

private theorem activeNegaTerms_stripLeadingZerosSigned (x : List SignedDigit) :
    activeNegaTerms (stripLeadingZerosSigned x) = activeNegaTerms x := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

private theorem equalUpToLeadingZerosSigned_of_activeNegaTerms_eq {x y : List SignedDigit}
    (h : activeNegaTerms x = activeNegaTerms y) : EqualUpToLeadingZerosSigned x y := by
  have h1 : activeSignedTerms x = activeSignedTerms y := by
    have hbridge : ∀ w : List SignedDigit,
        activeSignedTerms w = (activeNegaTerms w).map (fun p ↦ (p.1 + 1, p.2)) := by
      intro w
      induction w with
      | nil => rfl
      | cons d ws ih => cases d <;> simp [ih]
    rw [hbridge x, hbridge y, h]
  exact equalUpToLeadingZerosSigned_of_activeSignedTerms_eq h1

private def wordOfNegaTermsAux : ℕ → List (ℕ × Bool) → List SignedDigit
  | 0, _ => []
  | k + 1, [] => .zero :: wordOfNegaTermsAux k []
  | k + 1, (i, b) :: ts =>
      if i = k + 1 then
        (if b then .pos else .neg) :: wordOfNegaTermsAux k ts
      else
        .zero :: wordOfNegaTermsAux k ((i, b) :: ts)

private theorem length_wordOfNegaTermsAux (m : ℕ) (ts : List (ℕ × Bool)) :
    (wordOfNegaTermsAux m ts).length = m := by
  induction m generalizing ts with
  | zero => rfl
  | succ k ih =>
    cases ts with
    | nil => simp [wordOfNegaTermsAux, ih]
    | cons p ps =>
      rcases p with ⟨i, b⟩
      by_cases hi : i = k + 1 <;> simp [wordOfNegaTermsAux, hi, ih]

private theorem activeNegaTerms_wordOfNegaTermsAux :
    ∀ (m : ℕ) (ts : List (ℕ × Bool)),
      (∀ p ∈ ts, 1 ≤ p.1 ∧ p.1 ≤ m) →
      ts.Pairwise (fun p q ↦ q.1 < p.1) →
      activeNegaTerms (wordOfNegaTermsAux m ts) = ts
  | 0, [], _, _ => rfl
  | 0, p :: _, hbd, _ => by have := hbd p (by simp); omega
  | k + 1, [], _, _ => by
    simp only [wordOfNegaTermsAux, activeNegaTerms_cons_zero]
    exact activeNegaTerms_wordOfNegaTermsAux k [] (by simp) List.Pairwise.nil
  | k + 1, (i, b) :: ts, hbd, hpw => by
    by_cases hi : i = k + 1
    · subst hi
      rw [List.pairwise_cons] at hpw
      have hbd_ts : ∀ p ∈ ts, 1 ≤ p.1 ∧ p.1 ≤ k := fun p hp ↦
        ⟨(hbd p (by simp [hp])).1, by have := hpw.1 p hp; omega⟩
      cases b <;>
        simp [wordOfNegaTermsAux, length_wordOfNegaTermsAux,
          activeNegaTerms_wordOfNegaTermsAux k ts hbd_ts hpw.2]
    · have hbd' : ∀ p ∈ (i, b) :: ts, 1 ≤ p.1 ∧ p.1 ≤ k := by
        intro p hp
        have ⟨h1, h2⟩ := hbd p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hm
        · exact ⟨h1, by omega⟩
        · have hlt := (List.pairwise_cons.mp hpw).1 p hm
          have hle_i := (hbd (i, b) (by simp)).2
          exact ⟨h1, by omega⟩
      simp only [wordOfNegaTermsAux, hi, ↓reduceIte, activeNegaTerms_cons_zero]
      exact activeNegaTerms_wordOfNegaTermsAux k ((i, b) :: ts) hbd' hpw

/-- Gap `≥ 2` between adjacent terms (no two consecutive Fibonacci numbers used). -/
@[expose]
def HasGapTwo : List (ℕ × Bool) → Prop
  | [] => True
  | [_] => True
  | (a, _) :: (b, sb) :: rest => b + 2 ≤ a ∧ HasGapTwo ((b, sb) :: rest)

private theorem hasGapTwo_pairwise_gt : ∀ ts : List (ℕ × Bool),
    HasGapTwo ts → ts.Pairwise (fun p q ↦ q.1 < p.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | (a, _) :: (b, sb) :: rest, h => by
    simp only [HasGapTwo] at h
    have ih := hasGapTwo_pairwise_gt ((b, sb) :: rest) h.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨fun q hq ↦ ?_, List.pairwise_cons.mpr ih⟩
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hm
    · omega
    · have := ih.1 q hm; omega

/-- Bunder's negaFibonacci conditions on active terms (`main.tex:618-622`):
(a) odd indices positive and even indices negative, and (b) no two consecutive nonzero indices. -/
@[expose]
def IsBunderTerms (ts : List (ℕ × Bool)) : Prop :=
  (∀ p ∈ ts, 1 ≤ p.1 ∧ p.2 = decide (p.1 % 2 = 1)) ∧ HasGapTwo ts

/-- Language of Bunder's negaFibonacci representations (`main.tex:618-637`). -/
@[expose]
def bunderLang : Language SignedDigit :=
  {x | IsBunderTerms (activeNegaTerms x)}

private theorem bunder_range : ∀ (n : ℕ) (ts : List (ℕ × Bool)), ts.length = n →
    IsBunderTerms ts →
    (∀ m rest, ts = (2 * m + 1, true) :: rest →
      (Nat.fib (2 * m) : ℤ) + 1 ≤ signedTermsVal ts ∧
      signedTermsVal ts ≤ (Nat.fib (2 * m + 2) : ℤ)) ∧
    (∀ m rest, 1 ≤ m → ts = (2 * m, false) :: rest →
      -(Nat.fib (2 * m + 1) : ℤ) + 1 ≤ signedTermsVal ts ∧
      signedTermsVal ts ≤ -(Nat.fib (2 * m - 1) : ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ts hlen ⟨hpar, hgap⟩
    have htail_bd : ∀ (k : ℕ) (b : Bool) (rest : List (ℕ × Bool)),
        ts = (k, b) :: rest →
        IsBunderTerms rest ∧ ∀ q ∈ rest, q.1 + 2 ≤ k := by
      intro k b rest heq
      subst heq
      have htr : IsBunderTerms rest := by
        refine ⟨fun q hq ↦ hpar q (by simp [hq]), ?_⟩
        cases rest with | nil => exact trivial | cons _ _ => exact hgap.2
      refine ⟨htr, ?_⟩
      cases rest with
      | nil => simp
      | cons r0 rs =>
        rcases r0 with ⟨r0i, r0b⟩
        intro q hq
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hm
        · exact hgap.1
        · have hpw := hasGapTwo_pairwise_gt ((r0i, r0b) :: rs) hgap.2
          have hlt := (List.pairwise_cons.mp hpw).1 q hm
          have h1 := hgap.1
          omega
    constructor
    · intro m rest heq
      have ⟨htr, hqle⟩ := htail_bd (2 * m + 1) true rest heq
      subst heq
      have hf_hi : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) :=
        Nat.fib_add_two
      cases rest with
      | nil =>
        have hfm : Nat.fib (2 * m) + 1 ≤ Nat.fib (2 * m + 1) ∨ m = 0 := by
          cases m with
          | zero => right; rfl
          | succ m' =>
            left
            have h1 : 2 * (m' + 1) + 1 = (2 * m' + 1) + 2 := by omega
            have h2 : 2 * (m' + 1) = (2 * m' + 1) + 1 := by omega
            rw [h1, Nat.fib_add_two, ← h2]
            have : 1 ≤ Nat.fib (2 * m' + 1) := Nat.fib_pos.mpr (by omega)
            omega
        simp only [signedTermsVal_cons_true, signedTermsVal_nil, add_zero]
        rcases hfm with h1 | rfl
        · omega
        · simp [Nat.fib]
      | cons q r' =>
        rcases q with ⟨j, sj⟩
        have hj_le : j + 2 ≤ 2 * m + 1 := hqle (j, sj) (by simp)
        have ⟨hj1, hj_sign⟩ := htr.1 (j, sj) (by simp)
        have hm1 : 1 ≤ m := by omega
        have hf_lo : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
          have h1 : 2 * m + 1 = (2 * m - 1) + 2 := by omega
          have h2 : 2 * m = (2 * m - 1) + 1 := by omega
          rw [h1, Nat.fib_add_two, ← h2]
        have hih := ih ((j, sj) :: r').length (by simp only [List.length_cons] at hlen ⊢; omega)
          ((j, sj) :: r') rfl htr
        cases sj with
        | true =>
          have hj_odd : j % 2 = 1 := by simpa using hj_sign.symm
          let m' := j / 2
          have hj_eq : j = 2 * m' + 1 := by omega
          have ⟨hlo, hhi⟩ := hih.1 m' r' (by rw [hj_eq])
          have hmono : Nat.fib (2 * m' + 2) ≤ Nat.fib (2 * m) := Nat.fib_mono (by omega)
          rw [signedTermsVal_cons_true]; omega
        | false =>
          have hj_ev : j % 2 = 0 := by
            have : decide (j % 2 = 1) = false := hj_sign.symm
            simp only [decide_eq_false_iff_not] at this; omega
          let m' := j / 2
          have hj_eq : j = 2 * m' := by omega
          have ⟨hlo, hhi⟩ := hih.2 m' r' (by omega) (by rw [hj_eq])
          have hmono : Nat.fib (2 * m' + 1) ≤ Nat.fib (2 * m - 1) := Nat.fib_mono (by omega)
          rw [signedTermsVal_cons_true]; omega
    · intro m rest hm1 heq
      have ⟨htr, hqle⟩ := htail_bd (2 * m) false rest heq
      subst heq
      have hf_hi : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
        have h1 : 2 * m + 1 = (2 * m - 1) + 2 := by omega
        have h2 : 2 * m = (2 * m - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.fib_add_two, ← h2]
      have hf_lo : Nat.fib (2 * m) = Nat.fib (2 * m - 2) + Nat.fib (2 * m - 1) := by
        have h1 : 2 * m = (2 * m - 2) + 2 := by omega
        have h2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.fib_add_two, ← h2]
      cases rest with
      | nil =>
        have h1 : Nat.fib (2 * m - 1) ≤ Nat.fib (2 * m) := Nat.fib_mono (by omega)
        have h2 : 1 ≤ Nat.fib (2 * m - 1) := Nat.fib_pos.mpr (by omega)
        simp only [signedTermsVal_cons_false, signedTermsVal_nil, add_zero]
        omega
      | cons q r' =>
        rcases q with ⟨j, sj⟩
        have hj_le : j + 2 ≤ 2 * m := hqle (j, sj) (by simp)
        have ⟨hj1, hj_sign⟩ := htr.1 (j, sj) (by simp)
        have hih := ih ((j, sj) :: r').length (by simp only [List.length_cons] at hlen ⊢; omega)
          ((j, sj) :: r') rfl htr
        cases sj with
        | true =>
          have hj_odd : j % 2 = 1 := by simpa using hj_sign.symm
          let m' := j / 2
          have hj_eq : j = 2 * m' + 1 := by omega
          have ⟨hlo, hhi⟩ := hih.1 m' r' (by rw [hj_eq])
          have hmono : Nat.fib (2 * m' + 2) ≤ Nat.fib (2 * m - 2) := Nat.fib_mono (by omega)
          rw [signedTermsVal_cons_false]; omega
        | false =>
          have hj_ev : j % 2 = 0 := by
            have : decide (j % 2 = 1) = false := hj_sign.symm
            simp only [decide_eq_false_iff_not] at this; omega
          let m' := j / 2
          have hj_eq : j = 2 * m' := by omega
          have ⟨hlo, hhi⟩ := hih.2 m' r' (by omega) (by rw [hj_eq])
          have hmono : Nat.fib (2 * m' + 1) ≤ Nat.fib (2 * m - 1) := Nat.fib_mono (by omega)
          rw [signedTermsVal_cons_false]; omega

private theorem bunderTerms_unique : ∀ (n : ℕ) (t1 t2 : List (ℕ × Bool)),
    t1.length + t2.length = n →
    IsBunderTerms t1 → IsBunderTerms t2 →
    signedTermsVal t1 = signedTermsVal t2 → t1 = t2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t1 t2 hlen h1 h2 hval
    have hsign : ∀ t, IsBunderTerms t →
        (∀ k r, t = (k, true) :: r → 0 < signedTermsVal t) ∧
        (∀ k r, t = (k, false) :: r → signedTermsVal t < 0) := by
      intro t ht
      have hrg := bunder_range _ t rfl ht
      refine ⟨fun k r heq ↦ ?_, fun k r heq ↦ ?_⟩
      · have ⟨_, hpar⟩ := ht.1 (k, true) (by rw [heq]; simp)
        have hodd : k % 2 = 1 := by simpa using hpar.symm
        have := (hrg.1 (k / 2) r (by rw [heq]; congr 2; omega)).1
        omega
      · have ⟨hk1, hpar⟩ := ht.1 (k, false) (by rw [heq]; simp)
        have hev : k % 2 = 0 := by
          have : decide (k % 2 = 1) = false := hpar.symm
          simp only [decide_eq_false_iff_not] at this; omega
        have hhi := (hrg.2 (k / 2) r (by omega) (by rw [heq]; congr 2; omega)).2
        have hpos : 1 ≤ Nat.fib (2 * (k / 2) - 1) := Nat.fib_pos.mpr (by omega)
        omega
    have htail : ∀ p r, IsBunderTerms (p :: r) → IsBunderTerms r := by
      intro p r h
      refine ⟨fun q hq ↦ h.1 q (by simp [hq]), ?_⟩
      cases r with | nil => exact trivial | cons _ _ => exact h.2.2
    cases t1 with
    | nil =>
      cases t2 with
      | nil => rfl
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        cases s2
        · have := (hsign _ h2).2 k2 r2 rfl; simp only [signedTermsVal_nil] at hval; omega
        · have := (hsign _ h2).1 k2 r2 rfl; simp only [signedTermsVal_nil] at hval; omega
    | cons p1 r1 =>
      rcases p1 with ⟨k1, s1⟩
      cases t2 with
      | nil =>
        cases s1
        · have := (hsign _ h1).2 k1 r1 rfl; simp only [signedTermsVal_nil] at hval; omega
        · have := (hsign _ h1).1 k1 r1 rfl; simp only [signedTermsVal_nil] at hval; omega
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        cases s1 <;> cases s2
        · have ⟨hk1_1, hp1⟩ := h1.1 (k1, false) (by simp)
          have ⟨hk2_1, hp2⟩ := h2.1 (k2, false) (by simp)
          have he1 : k1 % 2 = 0 := by
            have : decide (k1 % 2 = 1) = false := hp1.symm
            simp only [decide_eq_false_iff_not] at this; omega
          have he2 : k2 % 2 = 0 := by
            have : decide (k2 % 2 = 1) = false := hp2.symm
            simp only [decide_eq_false_iff_not] at this; omega
          have hk_eq : k1 = k2 := by
            let m1 := k1 / 2
            let m2 := k2 / 2
            have r1b := (bunder_range _ _ rfl h1).2 m1 r1 (by omega) (by congr 2; omega)
            have r2b := (bunder_range _ _ rfl h2).2 m2 r2 (by omega) (by congr 2; omega)
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hmono : Nat.fib (2 * m1 + 1) ≤ Nat.fib (2 * m2 - 1) := Nat.fib_mono (by omega)
              omega
            · have hmono : Nat.fib (2 * m2 + 1) ≤ Nat.fib (2 * m1 - 1) := Nat.fib_mono (by omega)
              omega
          subst hk_eq
          have hr_eq := ih (r1.length + r2.length) (by simp at hlen; omega) r1 r2 rfl
            (htail _ _ h1) (htail _ _ h2)
            (by rw [signedTermsVal_cons_false, signedTermsVal_cons_false] at hval; omega)
          rw [hr_eq]
        · have := (hsign _ h1).2 k1 r1 rfl; have := (hsign _ h2).1 k2 r2 rfl; omega
        · have := (hsign _ h1).1 k1 r1 rfl; have := (hsign _ h2).2 k2 r2 rfl; omega
        · have ⟨_, hp1⟩ := h1.1 (k1, true) (by simp)
          have ⟨_, hp2⟩ := h2.1 (k2, true) (by simp)
          have ho1 : k1 % 2 = 1 := by simpa using hp1.symm
          have ho2 : k2 % 2 = 1 := by simpa using hp2.symm
          have hk_eq : k1 = k2 := by
            let m1 := k1 / 2
            let m2 := k2 / 2
            have r1b := (bunder_range _ _ rfl h1).1 m1 r1 (by congr 2; omega)
            have r2b := (bunder_range _ _ rfl h2).1 m2 r2 (by congr 2; omega)
            by_contra hne
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · have hmono : Nat.fib (2 * m1 + 2) ≤ Nat.fib (2 * m2) := Nat.fib_mono (by omega)
              omega
            · have hmono : Nat.fib (2 * m2 + 2) ≤ Nat.fib (2 * m1) := Nat.fib_mono (by omega)
              omega
          subst hk_eq
          have hr_eq := ih (r1.length + r2.length) (by simp at hlen; omega) r1 r2 rfl
            (htail _ _ h1) (htail _ _ h2)
            (by rw [signedTermsVal_cons_true, signedTermsVal_cons_true] at hval; omega)
          rw [hr_eq]

private theorem bunderTerms_exists : ∀ n : ℕ, ∀ z : ℤ, z.natAbs = n →
    ∃ ts : List (ℕ × Bool), IsBunderTerms ts ∧ signedTermsVal ts = z := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hna
    by_cases hz0 : z = 0
    · exact ⟨[], ⟨by simp, trivial⟩, by simp [hz0]⟩
    by_cases hz : 0 < z
    · lift z to ℕ using (by omega)
      have hex : ∃ m : ℕ, z ≤ Nat.fib (2 * m + 2) :=
        ⟨z, le_of_lt (lt_of_lt_of_le (nat_lt_fib_add_two_b z) (Nat.fib_mono (by omega)))⟩
      classical
      let m := Nat.find hex
      have hm_le : z ≤ Nat.fib (2 * m + 2) := Nat.find_spec hex
      have hm_lo : Nat.fib (2 * m) < z := by
        cases hm : m with
        | zero => simp [Nat.fib]; omega
        | succ m' =>
          have hmin := Nat.find_min hex (show m' < m by omega)
          have heq : 2 * m' + 2 = 2 * (m' + 1) := by omega
          rw [heq] at hmin; omega
      let k := 2 * m + 1
      let d : ℤ := (z : ℤ) - (Nat.fib k : ℤ)
      have hf_hi : Nat.fib (2 * m + 2) = Nat.fib (2 * m) + Nat.fib k := Nat.fib_add_two
      have hd_lt : d.natAbs < n := by
        by_cases hdp : 0 ≤ d
        · have : 1 ≤ Nat.fib k := Nat.fib_pos.mpr (by omega)
          omega
        · have hm1 : 1 ≤ m := by
            by_contra h0
            have hm0 : m = 0 := by omega
            have hle1 : z ≤ 1 := by
              have := hm_le; rw [hm0] at this; simpa [Nat.fib] using this
            have hfk1 : Nat.fib k = 1 := by simp [k, hm0, Nat.fib]
            omega
          have hf_lo : Nat.fib k = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
            have h1 : k = (2 * m - 1) + 2 := by omega
            have h2 : 2 * m = (2 * m - 1) + 1 := by omega
            conv_lhs => rw [h1, Nat.fib_add_two, ← h2]
          have hmono : Nat.fib (2 * m - 1) ≤ Nat.fib (2 * m) := Nat.fib_mono (by omega)
          omega
      obtain ⟨ts, hts, hts_val⟩ := ih d.natAbs hd_lt d rfl
      refine ⟨(k, true) :: ts, ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hm'
        · exact ⟨by omega, by simp [k]⟩
        · exact hts.1 p hm'
      · cases ts with
        | nil => exact trivial
        | cons q r' =>
          rcases q with ⟨j, sj⟩
          refine ⟨?_, hts.2⟩
          have ⟨hj1, hjp⟩ := hts.1 (j, sj) (by simp)
          cases sj with
          | true =>
            have ho : j % 2 = 1 := by simpa using hjp.symm
            have hlo_j := ((bunder_range _ _ rfl hts).1 (j / 2) r' (by congr 2; omega)).1
            have : j / 2 < m := by
              by_contra hge
              have hmono : Nat.fib (2 * m) ≤ Nat.fib (2 * (j / 2)) := Nat.fib_mono (by omega)
              omega
            omega
          | false =>
            have he : j % 2 = 0 := by
              have : decide (j % 2 = 1) = false := hjp.symm
              simp only [decide_eq_false_iff_not] at this; omega
            have hm1 : 1 ≤ m := by
              by_contra h0
              have hm0 : m = 0 := by omega
              have hhi_j := ((bunder_range _ _ rfl hts).2 (j / 2) r' (by omega)
                (by congr 2; omega)).2
              have hpos : 1 ≤ Nat.fib (2 * (j / 2) - 1) := Nat.fib_pos.mpr (by omega)
              have hle1 : z ≤ 1 := by
                have := hm_le; rw [hm0] at this; simpa [Nat.fib] using this
              have hfk1 : Nat.fib k = 1 := by simp [k, hm0, Nat.fib]
              omega
            have hf_lo : Nat.fib k = Nat.fib (2 * m - 1) + Nat.fib (2 * m) := by
              have h1 : k = (2 * m - 1) + 2 := by omega
              have h2 : 2 * m = (2 * m - 1) + 1 := by omega
              conv_lhs => rw [h1, Nat.fib_add_two, ← h2]
            have hhi_j := ((bunder_range _ _ rfl hts).2 (j / 2) r' (by omega) (by congr 2; omega)).2
            have : j / 2 < m := by
              by_contra hge
              have hmono : Nat.fib (2 * m - 1) ≤ Nat.fib (2 * (j / 2) - 1) :=
                Nat.fib_mono (by omega)
              omega
            omega
      · rw [signedTermsVal_cons_true, hts_val]; omega
    · have hpos : 0 < -z := by omega
      lift (-z) to ℕ using (by omega) with a ha
      have hex : ∃ t : ℕ, a < Nat.fib (2 * t + 3) :=
        ⟨a, lt_of_lt_of_le (nat_lt_fib_add_two_b a) (Nat.fib_mono (by omega))⟩
      classical
      let t := Nat.find hex
      let m := t + 1
      have hm_lt : a < Nat.fib (2 * m + 1) := by
        have hspec := Nat.find_spec hex
        have heq : 2 * t + 3 = 2 * m + 1 := by omega
        rwa [← heq]
      have hm_lo : Nat.fib (2 * m - 1) ≤ a := by
        cases ht : t with
        | zero =>
          have : Nat.fib (2 * m - 1) = 1 := by simp [m, ht, Nat.fib]
          omega
        | succ t' =>
          have hmin := Nat.find_min hex (show t' < t by omega)
          have heq : 2 * t' + 3 = 2 * m - 1 := by omega
          rw [heq] at hmin; omega
      let k := 2 * m
      let d : ℤ := (Nat.fib k : ℤ) - (a : ℤ)
      have hf_hi : Nat.fib (2 * m + 1) = Nat.fib (2 * m - 1) + Nat.fib k := by
        have h1 : 2 * m + 1 = (2 * m - 1) + 2 := by omega
        have h2 : k = (2 * m - 1) + 1 := by omega
        conv_lhs => rw [h1, Nat.fib_add_two, ← h2]
      have hf_lo : Nat.fib k = Nat.fib (2 * m - 2) + Nat.fib (2 * m - 1) := by
        have h1 : k = (2 * m - 2) + 2 := by omega
        have h2 : 2 * m - 1 = (2 * m - 2) + 1 := by omega
        conv_lhs => rw [h1, Nat.fib_add_two, ← h2]
      have hd_lt : d.natAbs < n := by
        by_cases hdp : 0 ≤ d
        · cases ht : t with
          | zero =>
            have ha_lt2 : a < 2 := by simpa [m, ht, Nat.fib] using hm_lt
            have hfk1 : Nat.fib k = 1 := by simp [k, m, ht, Nat.fib]
            omega
          | succ t' =>
            have hlt : Nat.fib (2 * m - 2) < Nat.fib (2 * m - 1) := by
              have h1 : 2 * m - 1 = (2 * m - 3) + 2 := by omega
              have h2 : 2 * m - 2 = (2 * m - 3) + 1 := by omega
              conv_rhs => rw [h1, Nat.fib_add_two, ← h2]
              have : 1 ≤ Nat.fib (2 * m - 3) := Nat.fib_pos.mpr (by omega)
              omega
            omega
        · have : 1 ≤ Nat.fib k := Nat.fib_pos.mpr (by omega)
          omega
      obtain ⟨ts, hts, hts_val⟩ := ih d.natAbs hd_lt d rfl
      refine ⟨(k, false) :: ts, ⟨?_, ?_⟩, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hm'
        · exact ⟨by omega, by simp [k]⟩
        · exact hts.1 p hm'
      · cases ts with
        | nil => exact trivial
        | cons q r' =>
          rcases q with ⟨j, sj⟩
          refine ⟨?_, hts.2⟩
          have ⟨hj1, hjp⟩ := hts.1 (j, sj) (by simp)
          cases sj with
          | true =>
            have ho : j % 2 = 1 := by simpa using hjp.symm
            have hlo_j := ((bunder_range _ _ rfl hts).1 (j / 2) r' (by congr 2; omega)).1
            have : j / 2 + 1 < m := by
              by_contra hge
              have hmono : Nat.fib (2 * m - 2) ≤ Nat.fib (2 * (j / 2)) := Nat.fib_mono (by omega)
              omega
            omega
          | false =>
            have he : j % 2 = 0 := by
              have : decide (j % 2 = 1) = false := hjp.symm
              simp only [decide_eq_false_iff_not] at this; omega
            have hhi_j := ((bunder_range _ _ rfl hts).2 (j / 2) r' (by omega) (by congr 2; omega)).2
            have : j / 2 < m := by
              by_contra hge
              have hmono : Nat.fib (2 * m - 1) ≤ Nat.fib (2 * (j / 2) - 1) :=
                Nat.fib_mono (by omega)
              omega
            omega
      · rw [signedTermsVal_cons_false, hts_val]; omega

/-- Bunder's negaFibonacci representation is perfect (complete and unambiguous) for all `ℤ`
(`main.tex:611-670`). -/
theorem isNegaFibPerfect_bunder : IsNegaFibPerfect bunderLang := by
  constructor
  · intro z
    obtain ⟨ts, hts, hval⟩ := bunderTerms_exists z.natAbs z rfl
    have hpw := hasGapTwo_pairwise_gt ts hts.2
    cases ts with
    | nil => exact ⟨[], ⟨by simp, trivial⟩, by simpa using hval⟩
    | cons p ps =>
      rcases p with ⟨k, b⟩
      have hbd : ∀ q ∈ (k, b) :: ps, 1 ≤ q.1 ∧ q.1 ≤ k := by
        intro q hq
        have h1 := (hts.1 q hq).1
        simp only [List.mem_cons] at hq
        rcases hq with rfl | hm
        · exact ⟨h1, le_rfl⟩
        · have hlt := (List.pairwise_cons.mp hpw).1 q hm
          exact ⟨h1, by omega⟩
      refine ⟨wordOfNegaTermsAux k ((k, b) :: ps), ?_, ?_⟩
      · change IsBunderTerms (activeNegaTerms (wordOfNegaTermsAux k ((k, b) :: ps)))
        rw [activeNegaTerms_wordOfNegaTermsAux k ((k, b) :: ps) hbd hpw]
        exact hts
      · rw [← signedTermsVal_activeNegaTerms,
          activeNegaTerms_wordOfNegaTermsAux k ((k, b) :: ps) hbd hpw]
        exact hval
  · intro x hx y hy hval
    apply equalUpToLeadingZerosSigned_of_activeNegaTerms_eq
    exact bunderTerms_unique _ _ _ rfl hx hy
      (by rw [signedTermsVal_activeNegaTerms, signedTermsVal_activeNegaTerms]; exact hval)

/-! ### Exact 6-state (5 non-dead) DFA for Bunder's condition (`main.tex:625-637`) -/

private theorem hasGapTwo_map_succ (ts : List (ℕ × Bool)) :
    HasGapTwo (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔ HasGapTwo ts := by
  match ts with
  | [] => simp [HasGapTwo]
  | [_] => simp [HasGapTwo]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.map_cons, HasGapTwo]
    have ih := hasGapTwo_map_succ ((b, sb) :: rest)
    simp only [List.map_cons] at ih
    rw [ih]
    exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨by omega, h2⟩⟩

private theorem hasGapTwo_append_singleton (ts : List (ℕ × Bool)) (q : ℕ × Bool) :
    HasGapTwo (ts ++ [q]) ↔ HasGapTwo ts ∧ ∀ p, ts.getLast? = some p → q.1 + 2 ≤ p.1 := by
  match ts with
  | [] => simp [HasGapTwo]
  | [(a, sa)] => simp [HasGapTwo]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.cons_append, HasGapTwo, List.getLast?_cons_cons]
    have ih := hasGapTwo_append_singleton ((b, sb) :: rest) q
    simp only [List.cons_append] at ih
    rw [ih]
    tauto

/-- Exact 6-state total DFA (5 non-dead states `0..4` + 1 dead state `5`) recognizing Bunder's
negaFibonacci language (Figure 6, `main.tex:625-637`):
- `0`: `0*` (accept)
- `1`: nonempty, all active terms have right parity (`odd ↔ +1`), last char nonzero (`+1`) (accept)
- `2`: nonempty, all active terms have flipped parity (`odd ↔ -1`), last char nonzero (`-1`)
- `3`: nonempty, all active terms have flipped parity, last char `0`
- `4`: nonempty, all active terms have right parity, last char `0` (accept)
- `5`: dead state. -/
@[expose]
def bunderDFA : DFA SignedDigit (Fin 6) where
  step q d :=
    match q.val, d with
    | 0, .zero => 0
    | 0, .pos => 1
    | 0, .neg => 2
    | 1, .zero => 3
    | 1, _ => 5
    | 2, .zero => 4
    | 2, _ => 5
    | 3, .zero => 4
    | 3, .pos => 1
    | 3, .neg => 5
    | 4, .zero => 3
    | 4, .neg => 2
    | 4, .pos => 5
    | _, _ => 5
  start := 0
  accept := {q | q = 0 ∨ q = 1 ∨ q = 4}

/-- Parity-shifted Bunder validity (`r = 1` = standard Bunder; `r = 0` = flipped parity). -/
private def IsBunderParity (r : ℕ) (ts : List (ℕ × Bool)) : Prop :=
  (∀ p ∈ ts, p.2 = decide (p.1 % 2 = r)) ∧ HasGapTwo ts

private theorem isBunderParity_map_succ (r : ℕ) (hr : r = 0 ∨ r = 1) (ts : List (ℕ × Bool)) :
    IsBunderParity (1 - r) (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔ IsBunderParity r ts := by
  simp only [IsBunderParity, List.mem_map, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, hasGapTwo_map_succ]
  constructor
  · intro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ ?_, h2⟩
    have hpar := h1 p hp
    have hiff : ((p.1 + 1) % 2 = 1 - r) ↔ (p.1 % 2 = r) := by omega
    rw [hpar]; exact decide_eq_decide.mpr hiff
  · intro ⟨h1, h2⟩
    refine ⟨fun p hp ↦ ?_, h2⟩
    have hpar := h1 p hp
    have hiff : (p.1 % 2 = r) ↔ ((p.1 + 1) % 2 = 1 - r) := by omega
    rw [hpar]; exact decide_eq_decide.mpr hiff

private theorem bunderDFA_eval_spec (x : List SignedDigit) :
    (activeNegaTerms x = [] → bunderDFA.eval x = 0) ∧
    (activeNegaTerms x ≠ [] → IsBunderParity 1 (activeNegaTerms x) →
      (activeNegaTerms x).getLast? = some (1, true) → bunderDFA.eval x = 1) ∧
    (activeNegaTerms x ≠ [] → IsBunderParity 0 (activeNegaTerms x) →
      (activeNegaTerms x).getLast? = some (1, false) → bunderDFA.eval x = 2) ∧
    (activeNegaTerms x ≠ [] → IsBunderParity 0 (activeNegaTerms x) →
      (∀ s, (activeNegaTerms x).getLast? ≠ some (1, s)) → bunderDFA.eval x = 3) ∧
    (activeNegaTerms x ≠ [] → IsBunderParity 1 (activeNegaTerms x) →
      (∀ s, (activeNegaTerms x).getLast? ≠ some (1, s)) → bunderDFA.eval x = 4) ∧
    (¬ IsBunderParity 1 (activeNegaTerms x) → ¬ IsBunderParity 0 (activeNegaTerms x) →
      bunderDFA.eval x = 5) := by
  induction x using List.reverseRecOn with
  | nil => simp [bunderDFA, IsBunderParity, HasGapTwo]
  | append_singleton xs d ih =>
    have hstep : bunderDFA.eval (xs ++ [d]) = bunderDFA.step (bunderDFA.eval xs) d := by
      simp [DFA.eval]
    rw [hstep]
    have h10 := isBunderParity_map_succ 0 (.inl rfl) (activeNegaTerms xs)
    have h01 := isBunderParity_map_succ 1 (.inr rfl) (activeNegaTerms xs)
    simp only [Nat.sub_zero, Nat.sub_self] at h10 h01
    have hlast_shift : ∀ (i : ℕ) (s : Bool),
        ((activeNegaTerms xs).map (fun p ↦ (p.1 + 1, p.2))).getLast? ≠ some (1, s) := by
      intro i s h
      rw [List.getLast?_map, Option.map_eq_some_iff] at h
      obtain ⟨⟨i0, s0⟩, hl0, hp⟩ := h
      have hi0 : 1 ≤ i0 := (mem_activeNegaTerms_bounds (List.mem_of_getLast? hl0)).1
      simp only [Prod.mk.injEq] at hp; omega
    cases d with
    | zero =>
      rw [activeNegaTerms_append_zero]
      refine ⟨fun h ↦ ?_,
        fun _ _ hl ↦ (hlast_shift 0 true hl).elim,
        fun _ _ hl ↦ (hlast_shift 0 false hl).elim,
        fun hne hv _ ↦ ?_, fun hne hv _ ↦ ?_, fun hn1 hn0 ↦ ?_⟩
      · rw [ih.1 (List.map_eq_nil_iff.mp h)]; rfl
      · have hxs_ne : activeNegaTerms xs ≠ [] := fun h ↦ hne (by simp [h])
        have hv1 : IsBunderParity 1 (activeNegaTerms xs) := h01.mp hv
        obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs_ne)
        by_cases hi1 : i0 = 1
        · subst hi1
          have hs0 : s0 = true := by
            have := hv1.1 (1, s0) (List.mem_of_getLast? hl0); simpa using this
          subst hs0
          rw [ih.2.1 hxs_ne hv1 hl0]; rfl
        · rw [ih.2.2.2.2.1 hxs_ne hv1 (fun s h ↦ by rw [hl0] at h; simp [hi1] at h)]; rfl
      · have hxs_ne : activeNegaTerms xs ≠ [] := fun h ↦ hne (by simp [h])
        have hv0 : IsBunderParity 0 (activeNegaTerms xs) := h10.mp hv
        obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs_ne)
        by_cases hi1 : i0 = 1
        · subst hi1
          have hs0 : s0 = false := by
            have := hv0.1 (1, s0) (List.mem_of_getLast? hl0); simpa using this
          subst hs0
          rw [ih.2.2.1 hxs_ne hv0 hl0]; rfl
        · rw [ih.2.2.2.1 hxs_ne hv0 (fun s h ↦ by rw [hl0] at h; simp [hi1] at h)]; rfl
      · rw [ih.2.2.2.2.2 (fun h ↦ hn0 (h01.mpr h)) (fun h ↦ hn1 (h10.mpr h))]; rfl
    | pos =>
      rw [activeNegaTerms_append_pos]
      have hlast1 : ((activeNegaTerms xs).map (fun (p : ℕ × Bool) ↦ (p.1 + 1, p.2)) ++
          [(1, true)]).getLast? = some (1, true) := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hnot0 : ¬ IsBunderParity 0
          ((activeNegaTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ++ [(1, true)]) := by
        intro hv; have := hv.1 (1, true) (by simp); simp at this
      refine ⟨fun h ↦ by simp at h, fun _ hv _ ↦ ?_,
        fun _ hv _ ↦ (hnot0 hv).elim, fun _ hv _ ↦ (hnot0 hv).elim,
        fun _ _ hno ↦ (hno true hlast1).elim, fun hn1 _ ↦ ?_⟩
      · by_cases hxs : activeNegaTerms xs = []
        · rw [ih.1 hxs]; rfl
        · have hv0 : IsBunderParity 0 (activeNegaTerms xs) := by
            refine h10.mp ⟨fun p hp ↦ hv.1 p (List.mem_append_left _ hp),
              ((hasGapTwo_append_singleton _ _).mp hv.2).1⟩
          have hno1 : ∀ s, (activeNegaTerms xs).getLast? ≠ some (1, s) := by
            intro s hl
            have hgap := ((hasGapTwo_append_singleton _ _).mp hv.2).2 (2, s)
              (by rw [List.getLast?_map, hl]; rfl)
            omega
          rw [ih.2.2.2.1 hxs hv0 hno1]; rfl
      · by_cases hxs : activeNegaTerms xs = []
        · exfalso; apply hn1; rw [hxs]; simp [IsBunderParity, HasGapTwo]
        · by_cases hv0 : IsBunderParity 0 (activeNegaTerms xs)
          · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
            by_cases hi1 : i0 = 1
            · subst hi1
              have hs0 : s0 = false := by
                have := hv0.1 (1, s0) (List.mem_of_getLast? hl0); simpa using this
              subst hs0
              rw [ih.2.2.1 hxs hv0 hl0]; rfl
            · exfalso; apply hn1
              have h10' := h10.mpr hv0
              refine ⟨fun p hp ↦ ?_, (hasGapTwo_append_singleton _ _).mpr ⟨h10'.2, ?_⟩⟩
              · simp only [List.mem_append, List.mem_singleton] at hp
                rcases hp with hm | rfl
                · exact h10'.1 p hm
                · rfl
              · intro p hp
                rw [List.getLast?_map, hl0] at hp
                simp only [Option.map_some, Option.some.injEq] at hp
                subst hp
                have hi0 : 1 ≤ i0 := (mem_activeNegaTerms_bounds (List.mem_of_getLast? hl0)).1
                omega
          · by_cases hv1 : IsBunderParity 1 (activeNegaTerms xs)
            · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
              by_cases hi1 : i0 = 1
              · subst hi1
                have hs0 : s0 = true := by
                  have := hv1.1 (1, s0) (List.mem_of_getLast? hl0); simpa using this
                subst hs0
                rw [ih.2.1 hxs hv1 hl0]; rfl
              · rw [ih.2.2.2.2.1 hxs hv1 (fun s h ↦ by rw [hl0] at h; simp [hi1] at h)]; rfl
            · rw [ih.2.2.2.2.2 hv1 hv0]; rfl
    | neg =>
      rw [activeNegaTerms_append_neg]
      have hlast1 : ((activeNegaTerms xs).map (fun (p : ℕ × Bool) ↦ (p.1 + 1, p.2)) ++
          [(1, false)]).getLast? = some (1, false) := by
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)]; rfl
      have hnot1 : ¬ IsBunderParity 1
          ((activeNegaTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ++ [(1, false)]) := by
        intro hv; have := hv.1 (1, false) (by simp); simp at this
      refine ⟨fun h ↦ by simp at h, fun _ hv _ ↦ (hnot1 hv).elim,
        fun _ hv _ ↦ ?_, fun _ _ hno ↦ (hno false hlast1).elim,
        fun _ hv _ ↦ (hnot1 hv).elim, fun _ hn0 ↦ ?_⟩
      · by_cases hxs : activeNegaTerms xs = []
        · rw [ih.1 hxs]; rfl
        · have hv1 : IsBunderParity 1 (activeNegaTerms xs) := by
            refine h01.mp ⟨fun p hp ↦ hv.1 p (List.mem_append_left _ hp),
              ((hasGapTwo_append_singleton _ _).mp hv.2).1⟩
          have hno1 : ∀ s, (activeNegaTerms xs).getLast? ≠ some (1, s) := by
            intro s hl
            have hgap := ((hasGapTwo_append_singleton _ _).mp hv.2).2 (2, s)
              (by rw [List.getLast?_map, hl]; rfl)
            omega
          rw [ih.2.2.2.2.1 hxs hv1 hno1]; rfl
      · by_cases hxs : activeNegaTerms xs = []
        · exfalso; apply hn0; rw [hxs]; simp [IsBunderParity, HasGapTwo]
        · by_cases hv1 : IsBunderParity 1 (activeNegaTerms xs)
          · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
            by_cases hi1 : i0 = 1
            · subst hi1
              have hs0 : s0 = true := by
                have := hv1.1 (1, s0) (List.mem_of_getLast? hl0); simpa using this
              subst hs0
              rw [ih.2.1 hxs hv1 hl0]; rfl
            · exfalso; apply hn0
              have h01' := h01.mpr hv1
              refine ⟨fun p hp ↦ ?_, (hasGapTwo_append_singleton _ _).mpr ⟨h01'.2, ?_⟩⟩
              · simp only [List.mem_append, List.mem_singleton] at hp
                rcases hp with hm | rfl
                · exact h01'.1 p hm
                · rfl
              · intro p hp
                rw [List.getLast?_map, hl0] at hp
                simp only [Option.map_some, Option.some.injEq] at hp
                subst hp
                have hi0 : 1 ≤ i0 := (mem_activeNegaTerms_bounds (List.mem_of_getLast? hl0)).1
                omega
          · by_cases hv0 : IsBunderParity 0 (activeNegaTerms xs)
            · obtain ⟨⟨i0, s0⟩, hl0⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hxs)
              by_cases hi1 : i0 = 1
              · subst hi1
                have hs0 : s0 = false := by
                  have := hv0.1 (1, s0) (List.mem_of_getLast? hl0); simpa using this
                subst hs0
                rw [ih.2.2.1 hxs hv0 hl0]; rfl
              · rw [ih.2.2.2.1 hxs hv0 (fun s h ↦ by rw [hl0] at h; simp [hi1] at h)]; rfl
            · rw [ih.2.2.2.2.2 hv1 hv0]; rfl

/-- `bunderDFA` accepts precisely `bunderLang`. -/
theorem bunderDFA_accepts : bunderDFA.accepts = bunderLang := by
  ext x
  change (bunderDFA.eval x = 0 ∨ bunderDFA.eval x = 1 ∨ bunderDFA.eval x = 4) ↔
    IsBunderTerms (activeNegaTerms x)
  have hiff : IsBunderTerms (activeNegaTerms x) ↔ IsBunderParity 1 (activeNegaTerms x) := by
    constructor
    · intro ⟨h1, h2⟩; exact ⟨fun p hp ↦ (h1 p hp).2, h2⟩
    · intro ⟨h1, h2⟩; exact ⟨fun p hp ↦ ⟨(mem_activeNegaTerms_bounds hp).1, h1 p hp⟩, h2⟩
  rw [hiff]
  have hspec := bunderDFA_eval_spec x
  by_cases hnil : activeNegaTerms x = []
  · rw [hspec.1 hnil, hnil]; simp [IsBunderParity, HasGapTwo]
  · by_cases hv1 : IsBunderParity 1 (activeNegaTerms x)
    · obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil)
      by_cases hi1 : i = 1
      · subst hi1
        have hs : s = true := by have := hv1.1 (1, s) (List.mem_of_getLast? hl); simpa using this
        subst hs
        rw [hspec.2.1 hnil hv1 hl]; simp [hv1]
      · rw [hspec.2.2.2.2.1 hnil hv1 (fun s' h ↦ by rw [hl] at h; simp [hi1] at h)]; simp [hv1]
    · by_cases hv0 : IsBunderParity 0 (activeNegaTerms x)
      · obtain ⟨⟨i, s⟩, hl⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil)
        by_cases hi1 : i = 1
        · subst hi1
          have hs : s = false := by have := hv0.1 (1, s) (List.mem_of_getLast? hl); simpa using this
          subst hs
          rw [hspec.2.2.1 hnil hv0 hl]; simp [hv1]
        · rw [hspec.2.2.2.1 hnil hv0 (fun s' h ↦ by rw [hl] at h; simp [hi1] at h)]; simp [hv1]
      · rw [hspec.2.2.2.2.2 hv1 hv0]; simp [hv1]

/-- Bunder's negaFibonacci language is regular (`main.tex:625-637`). -/
theorem bunderLang_isRegular : bunderLang.IsRegular :=
  ⟨Fin 6, inferInstance, bunderDFA, bunderDFA_accepts⟩

/-! ### Shifter `rshiftFibDFA`, `lastBitDFA`, and `fcanon3` (`main.tex:642-669`) -/

/-- Exact 4-state right-shift transducer `rshiftfib` (Figure 7, `main.tex:645-652`), accepting
pairs `(x, y)` of equal length such that `y` is `x` shifted right by one position (with leading
`0`, dropping the last digit of `x`). -/
@[expose]
def rshiftFibDFA : DFA (SignedDigit × SignedDigit) (Option SignedDigit) where
  step q p :=
    match q with
    | none => none
    | some expectedY => if p.2 = expectedY then some p.1 else none
  start := some .zero
  accept := {q | q.isSome}

/-- Exactness of `rshiftFibDFA`: accepts `w` iff
`w.map Prod.snd = (.zero :: w.map Prod.fst).dropLast`. -/
theorem mem_rshiftFibDFA_accepts_iff (w : List (SignedDigit × SignedDigit)) :
    w ∈ rshiftFibDFA.accepts ↔
      w.map Prod.snd = (.zero :: w.map Prod.fst).dropLast := by
  have heval : ∀ (w : List (SignedDigit × SignedDigit)) (e : SignedDigit),
      (rshiftFibDFA.evalFrom (some e) w).isSome ↔
        w.map Prod.snd = (e :: w.map Prod.fst).dropLast := by
    intro w
    induction w with
    | nil => intro e; simp [rshiftFibDFA]
    | cons p ps ih =>
      intro e
      rw [DFA.evalFrom_cons]
      change (rshiftFibDFA.evalFrom (if p.2 = e then some p.1 else none) ps).isSome ↔ _
      by_cases hp : p.2 = e
      · subst hp
        simp only [↓reduceIte, List.map_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.cons.injEq, true_and]
        exact ih p.1
      · simp only [hp, ↓reduceIte, List.map_cons,
          List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _), List.cons.injEq, false_and,
          iff_false]
        have hnone : ∀ u : List (SignedDigit × SignedDigit),
            rshiftFibDFA.evalFrom none u = none := by
          intro u; induction u with | nil => rfl | cons _ _ ihu => exact ihu
        rw [hnone ps]; decide
  exact heval w .zero

/-- Exact 4-state total DFA `lastbit` (`main.tex:656`: `([0,0]|[1,0]|[-1,0])*([1,1]|[0,0])`):
- `0`: all pairs so far have `p.2 = false`, empty or last pair ≠ `(.zero, false)`
- `1`: all pairs so far have `p.2 = false`, last pair = `(.zero, false)` (accept)
- `2`: prefix pairs all have `p.2 = false`, last pair = `(.pos, true)` (accept; any next → `3`)
- `3`: dead state. -/
@[expose]
def lastBitDFA : DFA (SignedDigit × Bool) (Fin 4) where
  step q p :=
    match q.val, p with
    | 2, _ => 3
    | 3, _ => 3
    | _, (.pos, true) => 2
    | _, (.zero, false) => 1
    | _, (_, false) => 0
    | _, (_, true) => 3
  start := 0
  accept := {q | q = 1 ∨ q = 2}

/-- Exactness of `lastBitDFA` (`main.tex:656`). -/
theorem mem_lastBitDFA_accepts_iff (w : List (SignedDigit × Bool)) :
    w ∈ lastBitDFA.accepts ↔
      ∃ pref last, w = pref ++ [last] ∧
        (∀ p ∈ pref, p.2 = false) ∧ (last = (.pos, true) ∨ last = (.zero, false)) := by
  have heval : ∀ (u : List (SignedDigit × Bool)),
      (lastBitDFA.eval u = 0 ↔
        (∀ p ∈ u, p.2 = false) ∧ (u = [] ∨ ∃ pref d, u = pref ++ [(d, false)] ∧ d ≠ .zero)) ∧
      (lastBitDFA.eval u = 1 ↔
        ∃ pref, u = pref ++ [(.zero, false)] ∧ ∀ p ∈ pref, p.2 = false) ∧
      (lastBitDFA.eval u = 2 ↔
        ∃ pref, u = pref ++ [(.pos, true)] ∧ ∀ p ∈ pref, p.2 = false) := by
    intro u
    induction u using List.reverseRecOn with
    | nil => simp [lastBitDFA]
    | append_singleton xs p ih =>
      have hstep : lastBitDFA.eval (xs ++ [p]) = lastBitDFA.step (lastBitDFA.eval xs) p := by
        simp [DFA.eval]
      rw [hstep]
      have hall_xs : (lastBitDFA.eval xs = 0 ∨ lastBitDFA.eval xs = 1) ↔
          (∀ q ∈ xs, q.2 = false) := by
        rw [ih.1, ih.2.1]
        constructor
        · rintro (⟨h, _⟩ | ⟨pref, rfl, hp⟩)
          · exact h
          · intro q hq
            simp only [List.mem_append, List.mem_singleton] at hq
            rcases hq with hm | rfl
            · exact hp q hm
            · rfl
        · intro hall
          cases xs using List.reverseRecOn with
          | nil => exact .inl ⟨hall, .inl rfl⟩
          | append_singleton ys last =>
            rcases last with ⟨d, b⟩
            have hb : b = false := hall (d, b) (by simp)
            subst hb
            by_cases hd : d = .zero
            · subst hd
              exact .inr ⟨ys, rfl, fun q hq ↦ hall q (by simp [hq])⟩
            · exact .inl ⟨hall, .inr ⟨ys, d, rfl, hd⟩⟩
      have happ_inj : ∀ (pref : List (SignedDigit × Bool)) (a : SignedDigit × Bool),
          xs ++ [p] = pref ++ [a] ↔ xs = pref ∧ p = a := by
        intro pref a
        constructor
        · intro heq
          have hlen : xs.length = pref.length := by simpa using congrArg List.length heq
          have ⟨h1, h2⟩ := List.append_inj heq hlen
          simp only [List.cons.injEq, and_true] at h2
          exact ⟨h1, h2⟩
        · rintro ⟨rfl, rfl⟩; rfl
      rcases p with ⟨d, b⟩
      refine ⟨?_, ?_, ?_⟩
      · have hlhs : lastBitDFA.step (lastBitDFA.eval xs) (d, b) = 0 ↔
            (lastBitDFA.eval xs = 0 ∨ lastBitDFA.eval xs = 1) ∧ b = false ∧ d ≠ .zero := by
          generalize lastBitDFA.eval xs = q
          fin_cases q <;> cases d <;> cases b <;> decide
        rw [hlhs, hall_xs]
        constructor
        · rintro ⟨hxs, rfl, hd⟩
          refine ⟨fun q hq ↦ ?_, .inr ⟨xs, d, rfl, hd⟩⟩
          simp only [List.mem_append, List.mem_singleton] at hq
          rcases hq with hm | rfl
          · exact hxs q hm
          · rfl
        · rintro ⟨hall, hnil | ⟨pref, d', heq, hd'⟩⟩
          · simp at hnil
          · rw [happ_inj] at heq
            rcases heq with ⟨rfl, hpair⟩
            simp only [Prod.mk.injEq] at hpair
            rcases hpair with ⟨rfl, rfl⟩
            exact ⟨fun q hq ↦ hall q (by simp [hq]), rfl, hd'⟩
      · have hlhs : lastBitDFA.step (lastBitDFA.eval xs) (d, b) = 1 ↔
            (lastBitDFA.eval xs = 0 ∨ lastBitDFA.eval xs = 1) ∧ d = .zero ∧ b = false := by
          generalize lastBitDFA.eval xs = q
          fin_cases q <;> cases d <;> cases b <;> decide
        rw [hlhs, hall_xs]
        constructor
        · rintro ⟨hxs, rfl, rfl⟩; exact ⟨xs, rfl, hxs⟩
        · rintro ⟨pref, heq, hp⟩
          rw [happ_inj] at heq
          rcases heq with ⟨rfl, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          exact ⟨hp, rfl, rfl⟩
      · have hlhs : lastBitDFA.step (lastBitDFA.eval xs) (d, b) = 2 ↔
            (lastBitDFA.eval xs = 0 ∨ lastBitDFA.eval xs = 1) ∧ d = .pos ∧ b = true := by
          generalize lastBitDFA.eval xs = q
          fin_cases q <;> cases d <;> cases b <;> decide
        rw [hlhs, hall_xs]
        constructor
        · rintro ⟨hxs, rfl, rfl⟩; exact ⟨xs, rfl, hxs⟩
        · rintro ⟨pref, heq, hp⟩
          rw [happ_inj] at heq
          rcases heq with ⟨rfl, hpair⟩
          simp only [Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          exact ⟨hp, rfl, rfl⟩
  change (lastBitDFA.eval w = 1 ∨ lastBitDFA.eval w = 2) ↔ _
  rw [(heval w).2.1, (heval w).2.2]
  constructor
  · rintro (⟨pref, rfl, hp⟩ | ⟨pref, rfl, hp⟩)
    · exact ⟨pref, (.zero, false), rfl, hp, .inr rfl⟩
    · exact ⟨pref, (.pos, true), rfl, hp, .inl rfl⟩
  · rintro ⟨pref, last, rfl, hp, rfl | rfl⟩
    · exact .inr ⟨pref, rfl, hp⟩
    · exact .inl ⟨pref, rfl, hp⟩

/-- Walnut `fcanon3` relation (`main.tex:657-658`): relates a signed-digit word `x` (whose last
digit is `0` or `1`, as in every non-empty Bunder word) to a natural number `n` via
`rshiftFibDFA`, `lastBitDFA`, and `fcanon2DFA`. -/
@[expose]
def fcanon3Rel (x : List SignedDigit) (n : ℕ) : Prop :=
  ∃ (t : List SignedDigit) (u : List Bool) (m : ℕ),
    t.length = x.length ∧ u.length = x.length ∧
    List.zip x t ∈ rshiftFibDFA.accepts ∧
    List.zip x u ∈ lastBitDFA.accepts ∧
    (∃ z : List Bool, z.length = t.length ∧ List.zip t z ∈ fcanon2DFA.accepts ∧ fibVal z = m) ∧
    n = m + fibVal u

/-- Walnut `fcanon3_neg` relation (`main.tex:659-660`): relates `x` to `-n` via `rshiftFibDFA`,
`lastBitDFA`, and `fcanon2NegDFA`. -/
@[expose]
def fcanon3NegRel (x : List SignedDigit) (n : ℕ) : Prop :=
  ∃ (t : List SignedDigit) (u : List Bool) (m : ℕ),
    t.length = x.length ∧ u.length = x.length ∧
    List.zip x t ∈ rshiftFibDFA.accepts ∧
    List.zip x u ∈ lastBitDFA.accepts ∧
    (∃ z : List Bool, z.length = t.length ∧ List.zip t z ∈ fcanon2NegDFA.accepts ∧ fibVal z = m) ∧
    (n : ℤ) = (m : ℤ) - (fibVal u : ℤ)

private theorem fibVal_lastBit {x : List SignedDigit} {u : List Bool}
    (hlen : u.length = x.length) (hacc : List.zip x u ∈ lastBitDFA.accepts) :
    ∃ x0 last, x = x0 ++ [last] ∧ (last = .pos ∨ last = .zero) ∧
      (fibVal u : ℤ) = last.toInt := by
  rw [mem_lastBitDFA_accepts_iff] at hacc
  obtain ⟨pref, lastp, hzip, hpref, hlast⟩ := hacc
  have h1 : x = (pref.map Prod.fst) ++ [lastp.1] := by
    have := congrArg (List.map Prod.fst) hzip
    rw [List.map_fst_zip (by omega), List.map_append, List.map_singleton] at this
    exact this
  have h2 : u = (pref.map Prod.snd) ++ [lastp.2] := by
    have := congrArg (List.map Prod.snd) hzip
    rw [List.map_snd_zip (by omega), List.map_append, List.map_singleton] at this
    exact this
  have hpref_false : pref.map Prod.snd = List.replicate pref.length false := by
    apply List.ext_getElem
    · simp
    · intro i hi1 hi2
      simp only [List.getElem_map, List.getElem_replicate]
      exact hpref _ (List.getElem_mem _)
  refine ⟨pref.map Prod.fst, lastp.1, h1, ?_, ?_⟩
  · rcases hlast with rfl | rfl
    · exact .inl rfl
    · exact .inr rfl
  · rw [h2, hpref_false, fibVal_replicate_false_append]
    rcases hlast with rfl | rfl <;> simp [fibVal, Nat.fib]

/-- Soundness of `fcanon3Rel` (`main.tex:657-658`): `fcanon3Rel x n` implies `negaFibVal x = n`. -/
theorem fcanon3Rel_sound {x : List SignedDigit} {n : ℕ} (h : fcanon3Rel x n) :
    negaFibVal x = (n : ℤ) := by
  obtain ⟨t, u, m, hlt, hlu, hrsh, hlb, ⟨z, hlz, hfc, hzm⟩, hn⟩ := h
  rw [mem_rshiftFibDFA_accepts_iff] at hrsh
  rw [List.map_snd_zip (by omega), List.map_fst_zip (by omega)] at hrsh
  rw [mem_fcanon2DFA_accepts_iff] at hfc
  rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at hfc
  obtain ⟨x0, last, hx, _, hu_val⟩ := fibVal_lastBit hlu hlb
  have ht_eq : t = .zero :: x0 := by
    rw [hrsh, hx, ← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    simp
  rw [hx, negaFibVal_append_singleton]
  have htx0 : fibValSigned t = fibValSigned x0 := by rw [ht_eq, fibValSigned_cons_zero]
  omega

/-- Soundness of `fcanon3NegRel` (`main.tex:659-660`): `fcanon3NegRel x n` implies
`negaFibVal x = -n`. -/
theorem fcanon3NegRel_sound {x : List SignedDigit} {n : ℕ} (h : fcanon3NegRel x n) :
    negaFibVal x = -(n : ℤ) := by
  obtain ⟨t, u, m, hlt, hlu, hrsh, hlb, ⟨z, hlz, hfc, hzm⟩, hn⟩ := h
  rw [mem_rshiftFibDFA_accepts_iff] at hrsh
  rw [List.map_snd_zip (by omega), List.map_fst_zip (by omega)] at hrsh
  rw [mem_fcanon2NegDFA_accepts_iff] at hfc
  rw [List.map_fst_zip (by omega), List.map_snd_zip (by omega)] at hfc
  obtain ⟨x0, last, hx, _, hu_val⟩ := fibVal_lastBit hlu hlb
  have ht_eq : t = .zero :: x0 := by
    rw [hrsh, hx, ← List.cons_append, List.dropLast_append_of_ne_nil (List.cons_ne_nil _ _)]
    simp
  rw [hx, negaFibVal_append_singleton]
  have htx0 : fibValSigned t = fibValSigned x0 := by rw [ht_eq, fibValSigned_cons_zero]
  omega

end Papers.arxiv_2309_02765

