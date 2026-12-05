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

public import Papers.arxiv_2309_02765.Defs
public import Mathlib.Computability.DFA

import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Hajnal's Signed-Digit Framework and Alternating Representation (Section 4)

Formalizes the active signed-term bridge and Hajnal's alternating representation from Section 4
(`\label{repneg}`, `main.tex:375-426, 503-511, 564`):
- Active signed-term representation `activeSignedTerms` and its bijection with leading-zero-free
  `SignedDigit` words.
- **Hajnal's alternating representation** (`hajnalAltLang`, exact 13-state total / 12 non-dead DFA
  `hajnalAltDFA`, regularity, completeness, unambiguity, example `[9]_A = 10\bar{1}001`, and the
  signed-integer extension `hajnalAltIntLang` from the `main.tex:564` footnote).

Hajnal's even and odd representations (including Remark 6 and the relaxed-odd ambiguity
counterexample) live in `Papers.arxiv_2309_02765.HajnalEvenOdd`.

## Main definitions

- `Papers.arxiv_2309_02765.activeSignedTerms`, `Papers.arxiv_2309_02765.signedTermsVal`,
  `Papers.arxiv_2309_02765.wordOfSignedTerms`.
- `Papers.arxiv_2309_02765.hajnalAltLang`, `Papers.arxiv_2309_02765.hajnalAltIntLang`,
  `Papers.arxiv_2309_02765.hajnalAltDFA`.

## Main results

- `Papers.arxiv_2309_02765.hajnalAltLang_isRegular`,
  `Papers.arxiv_2309_02765.isSignedPerfectNat_hajnalAlt`,
  `Papers.arxiv_2309_02765.isSignedPerfectInt_hajnalAltInt`.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Active signed terms bridge -/

/-- List of nonzero terms `(index, isPos)` of a `SignedDigit` word in descending index order
(indices `≥ 2`, where `true` denotes `+1` and `false` denotes `-1`). -/
@[expose]
def activeSignedTerms : List SignedDigit → List (ℕ × Bool)
  | [] => []
  | .zero :: xs => activeSignedTerms xs
  | .pos :: xs => (xs.length + 2, true) :: activeSignedTerms xs
  | .neg :: xs => (xs.length + 2, false) :: activeSignedTerms xs

@[simp]
theorem activeSignedTerms_nil : activeSignedTerms [] = [] := rfl

@[simp]
theorem activeSignedTerms_cons_zero (xs : List SignedDigit) :
    activeSignedTerms (.zero :: xs) = activeSignedTerms xs := rfl

@[simp]
theorem activeSignedTerms_cons_pos (xs : List SignedDigit) :
    activeSignedTerms (.pos :: xs) = (xs.length + 2, true) :: activeSignedTerms xs := rfl

@[simp]
theorem activeSignedTerms_cons_neg (xs : List SignedDigit) :
    activeSignedTerms (.neg :: xs) = (xs.length + 2, false) :: activeSignedTerms xs := rfl

/-- Evaluate a list of signed Fibonacci terms `(i, isPos)` as `∑ ± F_i`. -/
@[expose]
def signedTermsVal : List (ℕ × Bool) → ℤ
  | [] => 0
  | (i, true) :: ts => (Nat.fib i : ℤ) + signedTermsVal ts
  | (i, false) :: ts => -(Nat.fib i : ℤ) + signedTermsVal ts

@[simp]
theorem signedTermsVal_nil : signedTermsVal [] = 0 := rfl

@[simp]
theorem signedTermsVal_cons_true (i : ℕ) (ts : List (ℕ × Bool)) :
    signedTermsVal ((i, true) :: ts) = (Nat.fib i : ℤ) + signedTermsVal ts := rfl

@[simp]
theorem signedTermsVal_cons_false (i : ℕ) (ts : List (ℕ × Bool)) :
    signedTermsVal ((i, false) :: ts) = -(Nat.fib i : ℤ) + signedTermsVal ts := rfl

/-- Negate all signs in a list of signed terms. -/
@[expose]
def negateTerms (ts : List (ℕ × Bool)) : List (ℕ × Bool) :=
  ts.map (fun p ↦ (p.1, !p.2))

@[simp]
theorem negateTerms_nil : negateTerms [] = [] := rfl

@[simp]
theorem negateTerms_cons (p : ℕ × Bool) (ps : List (ℕ × Bool)) :
    negateTerms (p :: ps) = (p.1, !p.2) :: negateTerms ps := rfl

theorem mem_negateTerms {p : ℕ × Bool} {ts : List (ℕ × Bool)} :
    p ∈ negateTerms ts ↔ ∃ y ∈ ts, (y.1, !y.2) = p :=
  List.mem_map

@[simp]
theorem signedTermsVal_negateTerms (ts : List (ℕ × Bool)) :
    signedTermsVal (negateTerms ts) = -signedTermsVal ts := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, b⟩
    change signedTermsVal ((i, !b) :: negateTerms ps) = -signedTermsVal ((i, b) :: ps)
    cases b <;> simp [ih] <;> ring

/-- `signedTermsVal (activeSignedTerms x) = fibValSigned x`. -/
theorem signedTermsVal_activeSignedTerms (x : List SignedDigit) :
    signedTermsVal (activeSignedTerms x) = fibValSigned x := by
  induction x with
  | nil => rfl
  | cons d xs ih =>
    cases d <;> simp [ih]

/-- Stripping leading zeros preserves `activeSignedTerms`. -/
@[simp]
theorem activeSignedTerms_stripLeadingZerosSigned (x : List SignedDigit) :
    activeSignedTerms (stripLeadingZerosSigned x) = activeSignedTerms x := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

/-- Negating every digit negates `activeSignedTerms`. -/
theorem activeSignedTerms_map_negate (x : List SignedDigit) :
    activeSignedTerms (x.map SignedDigit.negate) = negateTerms (activeSignedTerms x) := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

/-- Every term `(i, b)` in `activeSignedTerms x` satisfies `2 ≤ i ≤ x.length + 1`. -/
theorem mem_activeSignedTerms_bounds {x : List SignedDigit} {p : ℕ × Bool}
    (hp : p ∈ activeSignedTerms x) : 2 ≤ p.1 ∧ p.1 ≤ x.length + 1 := by
  induction x with
  | nil => simp at hp
  | cons d xs ih =>
    cases d with
    | zero =>
      have ⟨h1, h2⟩ := ih hp
      exact ⟨h1, by simp; omega⟩
    | pos =>
      simp only [activeSignedTerms_cons_pos, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact ⟨by omega, by simp⟩
      · have ⟨h1, h2⟩ := ih hmem
        exact ⟨h1, by simp; omega⟩
    | neg =>
      simp only [activeSignedTerms_cons_neg, List.mem_cons] at hp
      rcases hp with rfl | hmem
      · exact ⟨by omega, by simp⟩
      · have ⟨h1, h2⟩ := ih hmem
        exact ⟨h1, by simp; omega⟩

/-- Indices in `activeSignedTerms x` are strictly decreasing. -/
theorem activeSignedTerms_pairwise_gt (x : List SignedDigit) :
    (activeSignedTerms x).Pairwise (fun p q ↦ q.1 < p.1) := by
  induction x with
  | nil => simp
  | cons d xs ih =>
    cases d with
    | zero => exact ih
    | pos =>
      rw [activeSignedTerms_cons_pos, List.pairwise_cons]
      exact ⟨fun q hq ↦ by have := (mem_activeSignedTerms_bounds hq).2; omega, ih⟩
    | neg =>
      rw [activeSignedTerms_cons_neg, List.pairwise_cons]
      exact ⟨fun q hq ↦ by have := (mem_activeSignedTerms_bounds hq).2; omega, ih⟩

/-- Two signed-digit words with equal `activeSignedTerms` are equal up to leading zeros. -/
theorem equalUpToLeadingZerosSigned_of_activeSignedTerms_eq {x y : List SignedDigit}
    (h : activeSignedTerms x = activeSignedTerms y) : EqualUpToLeadingZerosSigned x y := by
  rw [equalUpToLeadingZerosSigned_iff_strip_eq]
  have h' : activeSignedTerms (stripLeadingZerosSigned x) =
      activeSignedTerms (stripLeadingZerosSigned y) := by
    rw [activeSignedTerms_stripLeadingZerosSigned, activeSignedTerms_stripLeadingZerosSigned, h]
  have hhead : ∀ w : List SignedDigit,
      stripLeadingZerosSigned w = [] ∨
      ∃ d ws, stripLeadingZerosSigned w = d :: ws ∧ d ≠ .zero := by
    intro w
    induction w with
    | nil => exact .inl rfl
    | cons d ws ih =>
      cases d with
      | zero => exact ih
      | pos => exact .inr ⟨.pos, ws, rfl, by decide⟩
      | neg => exact .inr ⟨.neg, ws, rfl, by decide⟩
  have hhx := hhead x
  have hhy := hhead y
  generalize stripLeadingZerosSigned x = u at h' hhx
  generalize stripLeadingZerosSigned y = v at h' hhy
  have hlen : u.length = v.length := by
    rcases hhx with rfl | ⟨dx, ux, rfl, hdx⟩ <;> rcases hhy with rfl | ⟨dy, vy, rfl, hdy⟩
    · rfl
    · cases dy <;> simp at hdy h'
    · cases dx <;> simp at hdx h'
    · cases dx <;> cases dy <;> simp at hdx hdy h' ⊢ <;> omega
  clear hhx hhy
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons a us ih =>
    cases v with
    | nil => simp at hlen
    | cons b vs =>
      have hlen' : us.length = vs.length := Nat.succ.inj hlen
      cases a <;> cases b
      · simp only [activeSignedTerms_cons_neg, List.cons.injEq] at h'
        congr 1; exact ih (v := vs) h'.2 hlen'
      · exfalso
        have hmem : (us.length + 2, false) ∈ activeSignedTerms vs := by
          rw [activeSignedTerms_cons_neg, activeSignedTerms_cons_zero] at h'
          rw [← h']; simp
        have := (mem_activeSignedTerms_bounds hmem).2; omega
      · simp at h'
      · exfalso
        have hmem : (vs.length + 2, false) ∈ activeSignedTerms us := by
          rw [activeSignedTerms_cons_zero, activeSignedTerms_cons_neg] at h'
          rw [h']; simp
        have := (mem_activeSignedTerms_bounds hmem).2; omega
      · congr 1; exact ih (v := vs) h' hlen'
      · exfalso
        have hmem : (vs.length + 2, true) ∈ activeSignedTerms us := by
          rw [activeSignedTerms_cons_zero, activeSignedTerms_cons_pos] at h'
          rw [h']; simp
        have := (mem_activeSignedTerms_bounds hmem).2; omega
      · simp at h'
      · exfalso
        have hmem : (us.length + 2, true) ∈ activeSignedTerms vs := by
          rw [activeSignedTerms_cons_pos, activeSignedTerms_cons_zero] at h'
          rw [← h']; simp
        have := (mem_activeSignedTerms_bounds hmem).2; omega
      · simp only [activeSignedTerms_cons_pos, List.cons.injEq] at h'
        congr 1; exact ih (v := vs) h'.2 hlen'

/-- Construct a `SignedDigit` word of length `m` having active signed terms `ts` (assuming
`ts` is strictly decreasing with indices in `[2, m + 1]`). -/
@[expose]
def wordOfSignedTermsAux : ℕ → List (ℕ × Bool) → List SignedDigit
  | 0, _ => []
  | k + 1, [] => .zero :: wordOfSignedTermsAux k []
  | k + 1, (i, b) :: ts =>
      if i = k + 2 then
        (if b then .pos else .neg) :: wordOfSignedTermsAux k ts
      else
        .zero :: wordOfSignedTermsAux k ((i, b) :: ts)

theorem length_wordOfSignedTermsAux (m : ℕ) (ts : List (ℕ × Bool)) :
    (wordOfSignedTermsAux m ts).length = m := by
  induction m generalizing ts with
  | zero => rfl
  | succ k ih =>
    cases ts with
    | nil => simp [wordOfSignedTermsAux, ih]
    | cons p ps =>
      rcases p with ⟨i, b⟩
      by_cases hi : i = k + 2 <;> simp [wordOfSignedTermsAux, hi, ih]

theorem activeSignedTerms_wordOfSignedTermsAux :
    ∀ (m : ℕ) (ts : List (ℕ × Bool)),
      (∀ p ∈ ts, 2 ≤ p.1 ∧ p.1 ≤ m + 1) →
      ts.Pairwise (fun p q ↦ q.1 < p.1) →
      activeSignedTerms (wordOfSignedTermsAux m ts) = ts
  | 0, [], _, _ => rfl
  | 0, p :: _, hbd, _ => by have := hbd p (by simp); omega
  | k + 1, [], _, _ => by
    simp only [wordOfSignedTermsAux, activeSignedTerms_cons_zero]
    exact activeSignedTerms_wordOfSignedTermsAux k [] (by simp) List.Pairwise.nil
  | k + 1, (i, b) :: ts, hbd, hpw => by
    by_cases hi : i = k + 2
    · subst hi
      rw [List.pairwise_cons] at hpw
      have hbd_ts : ∀ p ∈ ts, 2 ≤ p.1 ∧ p.1 ≤ k + 1 := by
        intro p hp
        have h1 := (hbd p (by simp [hp])).1
        have h2 := hpw.1 p hp
        exact ⟨h1, by omega⟩
      cases b <;>
        simp [wordOfSignedTermsAux, length_wordOfSignedTermsAux,
          activeSignedTerms_wordOfSignedTermsAux k ts hbd_ts hpw.2]
    · have hbd' : ∀ p ∈ (i, b) :: ts, 2 ≤ p.1 ∧ p.1 ≤ k + 1 := by
        intro p hp
        have ⟨h1, h2⟩ := hbd p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hmem
        · exact ⟨h1, by omega⟩
        · have hlt := (List.pairwise_cons.mp hpw).1 p hmem
          have hle_i := (hbd (i, b) (by simp)).2
          exact ⟨h1, by omega⟩
      simp only [wordOfSignedTermsAux, hi, ↓reduceIte, activeSignedTerms_cons_zero]
      exact activeSignedTerms_wordOfSignedTermsAux k ((i, b) :: ts) hbd' hpw

/-- Canonical leading-zero-free `SignedDigit` word for a strictly decreasing list of signed
terms with indices `≥ 2`. -/
@[expose]
def wordOfSignedTerms : List (ℕ × Bool) → List SignedDigit
  | [] => []
  | (i, b) :: ts => wordOfSignedTermsAux (i - 1) ((i, b) :: ts)

theorem activeSignedTerms_wordOfSignedTerms {ts : List (ℕ × Bool)}
    (hge : ∀ p ∈ ts, 2 ≤ p.1) (hpw : ts.Pairwise (fun p q ↦ q.1 < p.1)) :
    activeSignedTerms (wordOfSignedTerms ts) = ts := by
  cases ts with
  | nil => rfl
  | cons p ps =>
    rcases p with ⟨i, b⟩
    have hi : 2 ≤ i := hge (i, b) (by simp)
    apply activeSignedTerms_wordOfSignedTermsAux (i - 1) ((i, b) :: ps)
    · intro q hq
      have h1 := hge q hq
      simp only [List.mem_cons] at hq
      rcases hq with rfl | hmem
      · exact ⟨h1, by omega⟩
      · have hlt := (List.pairwise_cons.mp hpw).1 q hmem
        exact ⟨h1, by omega⟩
    · exact hpw

/-! ## Hajnal's Alternating Representation (`main.tex:391-426, 503-511`) -/

/-- Alternating chain condition on nonzero terms: adjacent nonzero terms have opposite signs and
gap `≥ 2`, and the last two nonzero terms (if `≥ 2`) have gap `≥ 3`. -/
@[expose]
def IsHajnalAltChain : List (ℕ × Bool) → Prop
  | [] => True
  | [_] => True
  | [(a, sa), (b, sb)] => sa ≠ sb ∧ b + 3 ≤ a
  | (a, sa) :: (b, sb) :: c :: rest =>
      sa ≠ sb ∧ b + 2 ≤ a ∧ IsHajnalAltChain ((b, sb) :: c :: rest)

/-- Hajnal's alternating condition on a list of active signed terms (conditions 1–4 of
`main.tex:391-405`). -/
@[expose]
def IsHajnalAltTerms : List (ℕ × Bool) → Prop
  | [] => True
  | (a, sa) :: rest => sa = true ∧ IsHajnalAltChain ((a, sa) :: rest)

/-- Language of Hajnal's alternating representations (`main.tex:391-419`). -/
@[expose]
def hajnalAltLang : Language SignedDigit :=
  {x | IsHajnalAltTerms (activeSignedTerms x)}

private theorem isHajnalAltChain_negateTerms (ts : List (ℕ × Bool)) :
    IsHajnalAltChain (negateTerms ts) ↔ IsHajnalAltChain ts := by
  match ts with
  | [] => simp [negateTerms, IsHajnalAltChain]
  | [_] => simp [negateTerms, IsHajnalAltChain]
  | [(_, sa), (_, sb)] =>
    cases sa <;> cases sb <;> simp [negateTerms, IsHajnalAltChain]
  | (a, sa) :: (b, sb) :: c :: rest =>
    simp only [negateTerms, List.map_cons, IsHajnalAltChain]
    have ih := isHajnalAltChain_negateTerms ((b, sb) :: c :: rest)
    simp only [negateTerms, List.map_cons] at ih
    cases sa <;> cases sb <;> simp only [Bool.not_true, Bool.not_false] at ih ⊢ <;> simp [ih]

private theorem fib_sub_add_fib (k : ℕ) (hk : 2 ≤ k) :
    Nat.fib (k - 2) + Nat.fib (k - 1) = Nat.fib k := by
  have h1 : k = (k - 2) + 2 := by omega
  have h2 : k - 1 = (k - 2) + 1 := by omega
  conv_rhs => rw [h1, Nat.fib_add_two]
  rw [h2]

private theorem fib_lt_fib_succ (k : ℕ) (hk : 2 ≤ k) : Nat.fib k < Nat.fib (k + 1) := by
  have h1 : k + 1 = (k - 1) + 2 := by omega
  have h2 : k = (k - 1) + 1 := by omega
  rw [h1, Nat.fib_add_two, ← h2]
  have hpos : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
  omega

private theorem fib_lt_fib_of_lt {a b : ℕ} (ha : 2 ≤ a) (hab : a < b) :
    Nat.fib a < Nat.fib b := by
  induction b with
  | zero => omega
  | succ m ih =>
    by_cases hm : a = m
    · subst hm; exact fib_lt_fib_succ a ha
    · have h1 : Nat.fib a < Nat.fib m := ih (by omega)
      have h2 : Nat.fib m ≤ Nat.fib (m + 1) := Nat.fib_mono (by omega)
      omega

private theorem nat_lt_fib_add_two (n : ℕ) : n < Nat.fib (n + 2) := by
  induction n with
  | zero => simp [Nat.fib]
  | succ k ih =>
    have h : k + 1 + 2 = (k + 1) + 2 := rfl
    rw [h, Nat.fib_add_two]
    have h2 : k + 1 + 1 = k + 2 := rfl
    rw [h2]
    have hpos : 0 < Nat.fib (k + 1) := Nat.fib_pos.mpr (by omega)
    omega

private theorem negateTerms_negateTerms (ts : List (ℕ × Bool)) :
    negateTerms (negateTerms ts) = ts := by
  induction ts with
  | nil => rfl
  | cons p ps ih =>
    rcases p with ⟨i, b⟩
    change (i, !!b) :: negateTerms (negateTerms ps) = (i, b) :: ps
    simp [ih]

private theorem length_negateTerms (ts : List (ℕ × Bool)) :
    (negateTerms ts).length = ts.length := by
  simp [negateTerms]

private theorem isHajnalAltChain_pairwise_gt : ∀ ts : List (ℕ × Bool),
    IsHajnalAltChain ts → ts.Pairwise (fun p q ↦ q.1 < p.1)
  | [], _ => List.Pairwise.nil
  | [_], _ => by simp
  | [(a, sa), (b, sb)], h => by
    simp only [IsHajnalAltChain] at h
    rw [List.pairwise_cons]
    refine ⟨fun q hq ↦ ?_, by simp⟩
    simp only [List.mem_singleton] at hq
    subst hq; omega
  | (a, sa) :: (b, sb) :: c :: rest, h => by
    simp only [IsHajnalAltChain] at h
    have ih := isHajnalAltChain_pairwise_gt ((b, sb) :: c :: rest) h.2.2
    rw [List.pairwise_cons] at ih ⊢
    refine ⟨?_, List.pairwise_cons.mpr ih⟩
    intro q hq
    simp only [List.mem_cons] at hq
    rcases hq with rfl | hmem
    · omega
    · have := ih.1 q (List.mem_cons.mpr hmem); omega

/-- Range theorem for Hajnal's alternating chains: any valid alternating chain starting with
`(k, true)` and all indices `≥ 2` satisfies `F_{k-1} < val ≤ F_k` (for `k ≥ 3`, or `val = 1`
for `k = 2`), with `val = F_k` iff it is a singleton. -/
private theorem hajnalAlt_range : ∀ (n : ℕ) (ts : List (ℕ × Bool)), ts.length = n → ∀ k : ℕ,
    ts.head? = some (k, true) → (∀ p ∈ ts, 2 ≤ p.1) → IsHajnalAltChain ts →
    (k = 2 → ts = [(2, true)] ∧ signedTermsVal ts = 1) ∧
    (3 ≤ k → (Nat.fib (k - 1) : ℤ) < signedTermsVal ts ∧
      signedTermsVal ts ≤ (Nat.fib k : ℤ) ∧
      (signedTermsVal ts = (Nat.fib k : ℤ) ↔ ts = [(k, true)])) := by
  intro n
  induction n with
  | zero =>
    intro ts hlen k hhead
    cases ts with
    | nil => simp at hhead
    | cons _ _ => simp at hlen
  | succ m ih =>
    intro ts hlen k hhead hge hchain
    cases ts with
    | nil => simp at hhead
    | cons p rest =>
      rcases p with ⟨a, sa⟩
      simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at hhead
      rcases hhead with ⟨ha, hsa⟩
      subst a; subst hsa
      cases rest with
      | nil =>
        refine ⟨fun hk2 ↦ ⟨by rw [hk2], by rw [hk2]; simp [Nat.fib]⟩, fun hk3 ↦ ?_⟩
        have hlt : Nat.fib (k - 1) < Nat.fib k := by
          have hk1 : k = (k - 1) + 1 := by omega
          rw [hk1]
          exact fib_lt_fib_succ (k - 1) (by omega)
        refine ⟨by simp; omega, by simp, by simp⟩
      | cons q qs =>
        rcases q with ⟨j, sj⟩
        have hj_ge : 2 ≤ j := hge (j, sj) (by simp)
        have hsj : sj = false := by
          cases qs with
          | nil => cases sj <;> simp [IsHajnalAltChain] at hchain ⊢
          | cons _ _ => cases sj <;> simp [IsHajnalAltChain] at hchain ⊢
        subst hsj
        have hgap : (qs = [] ∧ j + 3 ≤ k) ∨ (qs ≠ [] ∧ j + 2 ≤ k) := by
          cases qs with
          | nil => exact .inl ⟨rfl, hchain.2⟩
          | cons _ _ => exact .inr ⟨List.cons_ne_nil _ _, hchain.2.1⟩
        have hk_ge4 : 4 ≤ k := by rcases hgap with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        let ts' := negateTerms ((j, false) :: qs)
        have hlen' : ts'.length = m := by
          simp [ts', length_negateTerms]; simp at hlen; omega
        have hge' : ∀ x ∈ ts', 2 ≤ x.1 := by
          intro x hx
          simp only [ts', negateTerms, List.mem_map] at hx
          obtain ⟨y, hy, rfl⟩ := hx
          exact hge y (by simp [hy])
        have hchain' : IsHajnalAltChain ts' := by
          rw [isHajnalAltChain_negateTerms]
          cases qs with
          | nil => exact trivial
          | cons _ _ => exact hchain.2.2
        have hih := ih ts' hlen' j (by simp [ts', negateTerms]) hge' hchain'
        have hval : signedTermsVal ((k, true) :: (j, false) :: qs) =
            (Nat.fib k : ℤ) - signedTermsVal ts' := by
          have hneg : signedTermsVal ts' = -signedTermsVal ((j, false) :: qs) :=
            signedTermsVal_negateTerms _
          simp only [signedTermsVal_cons_true]
          linarith
        have hsub : Nat.fib (k - 2) + Nat.fib (k - 1) = Nat.fib k :=
          fib_sub_add_fib k (by omega)
        have hts'_bounds : 0 < signedTermsVal ts' ∧ signedTermsVal ts' < (Nat.fib (k - 2) : ℤ) := by
          rcases hgap with ⟨rfl, hjk⟩ | ⟨hqs_ne, hjk⟩
          · have hval' : signedTermsVal ts' = (Nat.fib j : ℤ) := by simp [ts', negateTerms]
            rw [hval']
            have hpos : 0 < Nat.fib j := Nat.fib_pos.mpr (by omega)
            have hlt : Nat.fib j < Nat.fib (k - 2) := fib_lt_fib_of_lt hj_ge (by omega)
            exact ⟨by omega, by omega⟩
          · have hj3 : 3 ≤ j := by
              by_contra hlt
              have hj2 : j = 2 := by omega
              have h1 := (hih.1 hj2).1
              have h2 : qs = [] := by simpa [ts', negateTerms] using congrArg List.length h1
              exact hqs_ne h2
            have ⟨hlo, hhi, heq⟩ := hih.2 hj3
            have hne : ts' ≠ [(j, true)] := by
              intro heq'
              have h2 : qs = [] := by simpa [ts', negateTerms] using congrArg List.length heq'
              exact hqs_ne h2
            have hlt_j : signedTermsVal ts' < (Nat.fib j : ℤ) :=
              lt_of_le_of_ne hhi (fun h ↦ hne (heq.mp h))
            have hmono : Nat.fib j ≤ Nat.fib (k - 2) := Nat.fib_mono (by omega)
            have hpos : 0 < Nat.fib (j - 1) := Nat.fib_pos.mpr (by omega)
            exact ⟨by omega, by omega⟩
        refine ⟨fun hk2 ↦ by omega, fun _ ↦ ?_⟩
        rw [hval]
        refine ⟨by omega, by omega, ?_⟩
        constructor
        · intro heq; omega
        · intro heq; simp at heq

private theorem hajnalAltTerms_unique : ∀ (n : ℕ) (t1 t2 : List (ℕ × Bool)),
    t1.length + t2.length = n →
    IsHajnalAltTerms t1 → IsHajnalAltTerms t2 →
    (∀ p ∈ t1, 2 ≤ p.1) → (∀ p ∈ t2, 2 ≤ p.1) →
    signedTermsVal t1 = signedTermsVal t2 → t1 = t2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro t1 t2 hlen h1 h2 hge1 hge2 hval
    cases t1 with
    | nil =>
      cases t2 with
      | nil => rfl
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        obtain ⟨rfl, hc2⟩ := h2
        have hr := hajnalAlt_range _ _ rfl k2 rfl hge2 hc2
        have hpos : 0 < signedTermsVal ((k2, true) :: r2) := by
          by_cases hk : k2 = 2
          · rw [(hr.1 hk).2]; omega
          · have hk3 : 3 ≤ k2 := by have := hge2 (k2, true) (by simp); omega
            have := (hr.2 hk3).1
            have : 0 < Nat.fib (k2 - 1) := Nat.fib_pos.mpr (by omega)
            omega
        simp only [signedTermsVal_nil] at hval; omega
    | cons p1 r1 =>
      rcases p1 with ⟨k1, s1⟩
      obtain ⟨rfl, hc1⟩ := h1
      cases t2 with
      | nil =>
        have hr := hajnalAlt_range _ _ rfl k1 rfl hge1 hc1
        have hpos : 0 < signedTermsVal ((k1, true) :: r1) := by
          by_cases hk : k1 = 2
          · rw [(hr.1 hk).2]; omega
          · have hk3 : 3 ≤ k1 := by have := hge1 (k1, true) (by simp); omega
            have := (hr.2 hk3).1
            have : 0 < Nat.fib (k1 - 1) := Nat.fib_pos.mpr (by omega)
            omega
        simp only [signedTermsVal_nil] at hval; omega
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        obtain ⟨rfl, hc2⟩ := h2
        have hr1 := hajnalAlt_range _ _ rfl k1 rfl hge1 hc1
        have hr2 := hajnalAlt_range _ _ rfl k2 rfl hge2 hc2
        have hk1_ge : 2 ≤ k1 := hge1 (k1, true) (by simp)
        have hk2_ge : 2 ≤ k2 := hge2 (k2, true) (by simp)
        have hk_eq : k1 = k2 := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hle1 : signedTermsVal ((k1, true) :: r1) ≤ (Nat.fib k1 : ℤ) := by
              by_cases h : k1 = 2
              · rw [(hr1.1 h).2, h]; simp [Nat.fib]
              · exact (hr1.2 (by omega)).2.1
            have hgt2 : (Nat.fib (k2 - 1) : ℤ) < signedTermsVal ((k2, true) :: r2) :=
              (hr2.2 (by omega)).1
            have hmono : Nat.fib k1 ≤ Nat.fib (k2 - 1) := Nat.fib_mono (by omega)
            omega
          · have hle2 : signedTermsVal ((k2, true) :: r2) ≤ (Nat.fib k2 : ℤ) := by
              by_cases h : k2 = 2
              · rw [(hr2.1 h).2, h]; simp [Nat.fib]
              · exact (hr2.2 (by omega)).2.1
            have hgt1 : (Nat.fib (k1 - 1) : ℤ) < signedTermsVal ((k1, true) :: r1) :=
              (hr1.2 (by omega)).1
            have hmono : Nat.fib k2 ≤ Nat.fib (k1 - 1) := Nat.fib_mono (by omega)
            omega
        subst hk_eq
        have htail_val : signedTermsVal (negateTerms r1) = signedTermsVal (negateTerms r2) := by
          simp only [signedTermsVal_negateTerms]
          simp only [signedTermsVal_cons_true] at hval
          linarith
        have htail_alt : ∀ (r : List (ℕ × Bool)),
            IsHajnalAltChain ((k1, true) :: r) → IsHajnalAltTerms (negateTerms r) := by
          intro r hc
          cases r with
          | nil => exact trivial
          | cons q qs =>
            rcases q with ⟨j, sj⟩
            have hsj : sj = false := by
              cases qs with
              | nil => cases sj <;> simp [IsHajnalAltChain] at hc ⊢
              | cons _ _ => cases sj <;> simp [IsHajnalAltChain] at hc ⊢
            subst hsj
            refine ⟨by simp, ?_⟩
            have h1' : IsHajnalAltChain ((j, false) :: qs) := by
              cases qs with
              | nil => exact trivial
              | cons _ _ => exact hc.2.2
            exact (isHajnalAltChain_negateTerms _).mpr h1'
        have hge_neg : ∀ (r : List (ℕ × Bool)), (∀ p ∈ (k1, true) :: r, 2 ≤ p.1) →
            ∀ p ∈ negateTerms r, 2 ≤ p.1 := by
          intro r hg p hp
          rw [negateTerms, List.mem_map] at hp
          obtain ⟨y, hy, rfl⟩ := hp
          exact hg y (by simp [hy])
        have hneg_eq : negateTerms r1 = negateTerms r2 :=
          ih ((negateTerms r1).length + (negateTerms r2).length)
            (by simp [length_negateTerms]; simp at hlen; omega)
            (negateTerms r1) (negateTerms r2) rfl
            (htail_alt r1 hc1) (htail_alt r2 hc2)
            (hge_neg r1 hge1) (hge_neg r2 hge2) htail_val
        have hr_eq : r1 = r2 := by
          rw [← negateTerms_negateTerms r1, ← negateTerms_negateTerms r2, hneg_eq]
        rw [hr_eq]

private theorem hajnalAltTerms_exists : ∀ n : ℕ, ∃ ts : List (ℕ × Bool),
    IsHajnalAltTerms ts ∧ (∀ p ∈ ts, 2 ≤ p.1) ∧ signedTermsVal ts = (n : ℤ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases hn0 : n = 0
    · exact ⟨[], trivial, by simp, by simp [hn0]⟩
    by_cases hn1 : n = 1
    · exact ⟨[(2, true)], ⟨rfl, trivial⟩, by simp, by simp [hn1, Nat.fib]⟩
    have hn2 : 2 ≤ n := by omega
    have hex : ∃ k : ℕ, n ≤ Nat.fib k := ⟨n + 2, le_of_lt (nat_lt_fib_add_two n)⟩
    classical
    let k := Nat.find hex
    have hk_le : n ≤ Nat.fib k := Nat.find_spec hex
    have hk3 : 3 ≤ k := by
      by_contra hlt
      have hk2 : k ≤ 2 := by omega
      have hfm : Nat.fib k ≤ Nat.fib 2 := Nat.fib_mono hk2
      have hf2 : Nat.fib 2 = 1 := rfl
      omega
    have hk_min : Nat.fib (k - 1) < n := by
      have hnot := Nat.find_min hex (show k - 1 < k by omega)
      omega
    by_cases heq : n = Nat.fib k
    · exact ⟨[(k, true)], ⟨rfl, trivial⟩,
        by intro p hp; simp only [List.mem_singleton] at hp; rw [hp]; omega, by simp [heq]⟩
    · let m := Nat.fib k - n
      have hsub : Nat.fib (k - 2) + Nat.fib (k - 1) = Nat.fib k := fib_sub_add_fib k (by omega)
      have hm_pos : 0 < m := by omega
      have hm_lt_fib : m < Nat.fib (k - 2) := by omega
      have hm_lt_n : m < n := by
        have : Nat.fib (k - 2) ≤ Nat.fib (k - 1) := Nat.fib_mono (by omega)
        omega
      obtain ⟨ts, hts_alt, hts_ge, hts_val⟩ := ih m hm_lt_n
      cases ts with
      | nil => simp at hts_val; omega
      | cons p qs =>
        rcases p with ⟨j, sj⟩
        obtain ⟨rfl, hts_chain⟩ := hts_alt
        have hj_ge : 2 ≤ j := hts_ge (j, true) (by simp)
        refine ⟨(k, true) :: negateTerms ((j, true) :: qs), ?_, ?_, ?_⟩
        · refine ⟨rfl, ?_⟩
          cases qs with
          | nil =>
            simp only [negateTerms, List.map_cons, List.map_nil, Bool.not_true, IsHajnalAltChain]
            refine ⟨by decide, ?_⟩
            have hfj : Nat.fib j = m := by simp at hts_val; omega
            have hj_lt : j < k - 2 := by
              by_contra hge'
              have : Nat.fib (k - 2) ≤ Nat.fib j := Nat.fib_mono (by omega)
              omega
            omega
          | cons q' qs' =>
            simp only [negateTerms, List.map_cons, Bool.not_true, IsHajnalAltChain]
            have hr := hajnalAlt_range _ _ rfl j rfl hts_ge hts_chain
            have hj3 : 3 ≤ j := by
              by_contra hlt
              have hj2 : j = 2 := by omega
              have := (hr.1 hj2).1
              simp at this
            have hgt := (hr.2 hj3).1
            have hj_lt : j - 1 < k - 2 := by
              by_contra hge'
              have : Nat.fib (k - 2) ≤ Nat.fib (j - 1) := Nat.fib_mono (by omega)
              omega
            refine ⟨by decide, by omega, ?_⟩
            have hne := (isHajnalAltChain_negateTerms ((j, true) :: q' :: qs')).mpr hts_chain
            simpa [negateTerms] using hne
        · intro x hx
          simp only [List.mem_cons] at hx
          rcases hx with rfl | hmem
          · omega
          · rw [negateTerms, List.mem_map] at hmem
            obtain ⟨y, hy, rfl⟩ := hmem
            exact hts_ge y hy
        · simp only [signedTermsVal_cons_true, signedTermsVal_negateTerms, hts_val]
          omega

/-- Hajnal's alternating representation is perfect (complete and unambiguous) for `ℕ`
(`main.tex:384-385, 503-511`). -/
theorem isSignedPerfectNat_hajnalAlt : IsSignedPerfectNat hajnalAltLang := by
  constructor
  · intro n
    obtain ⟨ts, hts_alt, hts_ge, hts_val⟩ := hajnalAltTerms_exists n
    have hpw : ts.Pairwise (fun p q ↦ q.1 < p.1) := by
      cases ts with
      | nil => exact List.Pairwise.nil
      | cons _ _ => exact isHajnalAltChain_pairwise_gt _ hts_alt.2
    refine ⟨wordOfSignedTerms ts, ?_, ?_⟩
    · change IsHajnalAltTerms (activeSignedTerms (wordOfSignedTerms ts))
      rw [activeSignedTerms_wordOfSignedTerms hts_ge hpw]
      exact hts_alt
    · rw [← signedTermsVal_activeSignedTerms, activeSignedTerms_wordOfSignedTerms hts_ge hpw]
      exact hts_val
  · intro x hx y hy hval
    apply equalUpToLeadingZerosSigned_of_activeSignedTerms_eq
    apply hajnalAltTerms_unique _ _ _ rfl hx hy
      (fun p hp ↦ (mem_activeSignedTerms_bounds hp).1)
      (fun p hp ↦ (mem_activeSignedTerms_bounds hp).1)
    rw [signedTermsVal_activeSignedTerms, signedTermsVal_activeSignedTerms]
    exact hval

/-- Paper example `[9]_A = 10\bar{1}001` (`main.tex:407`). -/
theorem hajnalAlt_example_9 :
    [.pos, .zero, .neg, .zero, .zero, .pos] ∈ hajnalAltLang ∧
    fibValSigned [.pos, .zero, .neg, .zero, .zero, .pos] = 9 := by
  refine ⟨?_, by decide⟩
  change IsHajnalAltTerms (activeSignedTerms [.pos, .zero, .neg, .zero, .zero, .pos])
  simp [activeSignedTerms, IsHajnalAltTerms, IsHajnalAltChain]

/-- Hajnal's alternating language for all integers `ℤ`, obtained by dropping condition 1
("most significant nonzero term is positive"; `main.tex:564` footnote). -/
@[expose]
def hajnalAltIntLang : Language SignedDigit :=
  {x | IsHajnalAltChain (activeSignedTerms x)}

/-- Negating every digit preserves `hajnalAltIntLang` (`main.tex:564` footnote). -/
theorem hajnalAltIntLang_neg_mem {x : List SignedDigit} (hx : x ∈ hajnalAltIntLang) :
    x.map SignedDigit.negate ∈ hajnalAltIntLang := by
  change IsHajnalAltChain (activeSignedTerms (x.map SignedDigit.negate))
  rw [activeSignedTerms_map_negate, isHajnalAltChain_negateTerms]
  exact hx

/-- Dropping the positive-MSB condition makes Hajnal's alternating system perfect for all `ℤ`
(`main.tex:564` footnote). -/
theorem isSignedPerfectInt_hajnalAltInt : IsSignedPerfectInt hajnalAltIntLang := by
  constructor
  · intro z
    by_cases hz : 0 ≤ z
    · lift z to ℕ using hz
      obtain ⟨x, hx, hxv⟩ := isSignedPerfectNat_hajnalAlt.1 z
      refine ⟨x, ?_, hxv⟩
      change IsHajnalAltChain (activeSignedTerms x)
      change IsHajnalAltTerms (activeSignedTerms x) at hx
      cases h : activeSignedTerms x with
      | nil => exact trivial
      | cons _ _ => rw [h] at hx; exact hx.2
    · have hpos : 0 ≤ -z := by omega
      lift (-z) to ℕ using hpos with n hn
      obtain ⟨x, hx, hxv⟩ := isSignedPerfectNat_hajnalAlt.1 n
      have hx' : x ∈ hajnalAltIntLang := by
        change IsHajnalAltChain (activeSignedTerms x)
        change IsHajnalAltTerms (activeSignedTerms x) at hx
        cases h : activeSignedTerms x with
        | nil => exact trivial
        | cons _ _ => rw [h] at hx; exact hx.2
      refine ⟨x.map SignedDigit.negate, hajnalAltIntLang_neg_mem hx', ?_⟩
      rw [fibValSigned_map_negate, hxv]; omega
  · intro x hx y hy hval
    have hsign : ∀ w : List SignedDigit, w ∈ hajnalAltIntLang →
        (activeSignedTerms w = [] → fibValSigned w = 0) ∧
        (∀ k r, activeSignedTerms w = (k, true) :: r → 0 < fibValSigned w) ∧
        (∀ k r, activeSignedTerms w = (k, false) :: r → fibValSigned w < 0) := by
      intro w hw
      refine ⟨fun h ↦ by rw [← signedTermsVal_activeSignedTerms, h]; rfl, ?_, ?_⟩
      · intro k r h
        rw [← signedTermsVal_activeSignedTerms, h]
        have hge : ∀ p ∈ (k, true) :: r, 2 ≤ p.1 := by
          intro p hp; rw [← h] at hp; exact (mem_activeSignedTerms_bounds hp).1
        have hc : IsHajnalAltChain ((k, true) :: r) := by rw [← h]; exact hw
        have hr := hajnalAlt_range _ _ rfl k rfl hge hc
        by_cases hk : k = 2
        · rw [(hr.1 hk).2]; omega
        · have hk3 : 3 ≤ k := by have := hge (k, true) (by simp); omega
          have := (hr.2 hk3).1
          have : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
          omega
      · intro k r h
        have hw' := hajnalAltIntLang_neg_mem hw
        have h' : activeSignedTerms (w.map SignedDigit.negate) = (k, true) :: negateTerms r := by
          rw [activeSignedTerms_map_negate, h]; simp [negateTerms]
        have hge : ∀ p ∈ (k, true) :: negateTerms r, 2 ≤ p.1 := by
          intro p hp; rw [← h'] at hp; exact (mem_activeSignedTerms_bounds hp).1
        have hc : IsHajnalAltChain ((k, true) :: negateTerms r) := by rw [← h']; exact hw'
        have hr := hajnalAlt_range _ _ rfl k rfl hge hc
        have hpos : 0 < fibValSigned (w.map SignedDigit.negate) := by
          rw [← signedTermsVal_activeSignedTerms, h']
          by_cases hk : k = 2
          · rw [(hr.1 hk).2]; omega
          · have hk3 : 3 ≤ k := by have := hge (k, true) (by simp); omega
            have := (hr.2 hk3).1
            have : 0 < Nat.fib (k - 1) := Nat.fib_pos.mpr (by omega)
            omega
        rw [fibValSigned_map_negate] at hpos; omega
    have hsx := hsign x hx
    have hsy := hsign y hy
    apply equalUpToLeadingZerosSigned_of_activeSignedTerms_eq
    cases hax : activeSignedTerms x with
    | nil =>
      cases hay : activeSignedTerms y with
      | nil => rfl
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        have hx0 := hsx.1 hax
        cases s2
        · have := hsy.2.2 k2 r2 hay; omega
        · have := hsy.2.1 k2 r2 hay; omega
    | cons p1 r1 =>
      rcases p1 with ⟨k1, s1⟩
      cases hay : activeSignedTerms y with
      | nil =>
        have hy0 := hsy.1 hay
        cases s1
        · have := hsx.2.2 k1 r1 hax; omega
        · have := hsx.2.1 k1 r1 hax; omega
      | cons p2 r2 =>
        rcases p2 with ⟨k2, s2⟩
        cases s1 <;> cases s2
        · have hneg := hajnalAltTerms_unique _ _ _ rfl
            (show IsHajnalAltTerms (activeSignedTerms (x.map SignedDigit.negate)) by
              rw [activeSignedTerms_map_negate, hax]
              refine ⟨rfl, ?_⟩
              have := (isHajnalAltChain_negateTerms ((k1, false) :: r1)).mpr (hax ▸ hx)
              simpa [negateTerms] using this)
            (show IsHajnalAltTerms (activeSignedTerms (y.map SignedDigit.negate)) by
              rw [activeSignedTerms_map_negate, hay]
              refine ⟨rfl, ?_⟩
              have := (isHajnalAltChain_negateTerms ((k2, false) :: r2)).mpr (hay ▸ hy)
              simpa [negateTerms] using this)
            (fun p hp ↦ (mem_activeSignedTerms_bounds hp).1)
            (fun p hp ↦ (mem_activeSignedTerms_bounds hp).1)
            (by rw [signedTermsVal_activeSignedTerms, signedTermsVal_activeSignedTerms,
                    fibValSigned_map_negate, fibValSigned_map_negate, hval])
          rw [activeSignedTerms_map_negate, activeSignedTerms_map_negate, hax, hay] at hneg
          have := congrArg negateTerms hneg
          simpa [negateTerms_negateTerms] using this
        · have := hsx.2.2 k1 r1 hax; have := hsy.2.1 k2 r2 hay; omega
        · have := hsx.2.1 k1 r1 hax; have := hsy.2.2 k2 r2 hay; omega
        · exact hajnalAltTerms_unique _ _ _ rfl
            (show IsHajnalAltTerms ((k1, true) :: r1) from ⟨rfl, hax ▸ hx⟩)
            (show IsHajnalAltTerms ((k2, true) :: r2) from ⟨rfl, hay ▸ hy⟩)
            (fun p hp ↦ (mem_activeSignedTerms_bounds (hax.symm ▸ hp)).1)
            (fun p hp ↦ (mem_activeSignedTerms_bounds (hay.symm ▸ hp)).1)
            (by rw [← hax, ← hay, signedTermsVal_activeSignedTerms,
                    signedTermsVal_activeSignedTerms, hval])

/-! ### Exact 13-state (12 non-dead) DFA for Hajnal's alternating representation -/

/-- Appending `.zero` shifts every active signed term index up by `1`. -/
theorem activeSignedTerms_append_zero (x : List SignedDigit) :
    activeSignedTerms (x ++ [.zero]) = (activeSignedTerms x).map (fun p ↦ (p.1 + 1, p.2)) := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

/-- Appending `.pos` shifts existing active signed term indices by `1` and appends `(2, true)`. -/
theorem activeSignedTerms_append_pos (x : List SignedDigit) :
    activeSignedTerms (x ++ [.pos]) =
      (activeSignedTerms x).map (fun p ↦ (p.1 + 1, p.2)) ++ [(2, true)] := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

/-- Appending `.neg` shifts existing active signed term indices by `1` and appends `(2, false)`. -/
theorem activeSignedTerms_append_neg (x : List SignedDigit) :
    activeSignedTerms (x ++ [.neg]) =
      (activeSignedTerms x).map (fun p ↦ (p.1 + 1, p.2)) ++ [(2, false)] := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

/-- Prefix condition for Hajnal's alternating representation: conditions 1–3 only (MSB positive,
alternating signs, adjacent gap `≥ 2`). -/
private def IsHajnalAltPrefix : List (ℕ × Bool) → Prop
  | [] => True
  | [(_, sa)] => sa = true
  | (a, sa) :: (b, sb) :: rest => sa = true ∧ sa ≠ sb ∧ b + 2 ≤ a ∧
      IsHajnalAltPrefixTail ((b, sb) :: rest)
where
  IsHajnalAltPrefixTail : List (ℕ × Bool) → Prop
    | [] => True
    | [_] => True
    | (a, sa) :: (b, sb) :: rest => sa ≠ sb ∧ b + 2 ≤ a ∧ IsHajnalAltPrefixTail ((b, sb) :: rest)

private theorem isHajnalAltPrefixTail_map_succ (ts : List (ℕ × Bool)) :
    IsHajnalAltPrefix.IsHajnalAltPrefixTail (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔
      IsHajnalAltPrefix.IsHajnalAltPrefixTail ts := by
  match ts with
  | [] => simp [IsHajnalAltPrefix.IsHajnalAltPrefixTail]
  | [_] => simp [IsHajnalAltPrefix.IsHajnalAltPrefixTail]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.map_cons, IsHajnalAltPrefix.IsHajnalAltPrefixTail]
    have ih := isHajnalAltPrefixTail_map_succ ((b, sb) :: rest)
    simp only [List.map_cons] at ih
    rw [ih]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩

private theorem isHajnalAltPrefix_map_succ (ts : List (ℕ × Bool)) :
    IsHajnalAltPrefix (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔ IsHajnalAltPrefix ts := by
  match ts with
  | [] => simp [IsHajnalAltPrefix]
  | [_] => simp [IsHajnalAltPrefix]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.map_cons, IsHajnalAltPrefix]
    have ih := isHajnalAltPrefixTail_map_succ ((b, sb) :: rest)
    simp only [List.map_cons] at ih
    rw [ih]
    exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, by omega, h3⟩,
      fun ⟨h0, h1, h2, h3⟩ ↦ ⟨h0, h1, by omega, h3⟩⟩

private theorem isHajnalAltChain_map_succ (ts : List (ℕ × Bool)) :
    IsHajnalAltChain (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔ IsHajnalAltChain ts := by
  match ts with
  | [] => simp [IsHajnalAltChain]
  | [_] => simp [IsHajnalAltChain]
  | [(_, _), (_, _)] => simp [IsHajnalAltChain]
  | (a, sa) :: (b, sb) :: c :: rest =>
    simp only [List.map_cons, IsHajnalAltChain]
    have ih := isHajnalAltChain_map_succ ((b, sb) :: c :: rest)
    simp only [List.map_cons] at ih
    rw [ih]
    exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, by omega, h3⟩⟩

private theorem isHajnalAltTerms_map_succ (ts : List (ℕ × Bool)) :
    IsHajnalAltTerms (ts.map (fun p ↦ (p.1 + 1, p.2))) ↔ IsHajnalAltTerms ts := by
  cases ts with
  | nil => simp [IsHajnalAltTerms]
  | cons p rest =>
    simp only [List.map_cons, IsHajnalAltTerms]
    have ih := isHajnalAltChain_map_succ (p :: rest)
    simp only [List.map_cons] at ih
    rw [ih]

private theorem isHajnalAltPrefixTail_append_singleton (ts : List (ℕ × Bool)) (q : ℕ × Bool) :
    IsHajnalAltPrefix.IsHajnalAltPrefixTail (ts ++ [q]) ↔
      IsHajnalAltPrefix.IsHajnalAltPrefixTail ts ∧
      ∀ p, ts.getLast? = some p → p.2 ≠ q.2 ∧ q.1 + 2 ≤ p.1 := by
  match ts with
  | [] => simp [IsHajnalAltPrefix.IsHajnalAltPrefixTail]
  | [(a, sa)] => simp [IsHajnalAltPrefix.IsHajnalAltPrefixTail]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.cons_append, IsHajnalAltPrefix.IsHajnalAltPrefixTail, List.getLast?_cons_cons]
    have ih := isHajnalAltPrefixTail_append_singleton ((b, sb) :: rest) q
    simp only [List.cons_append] at ih
    rw [ih]
    tauto

private theorem isHajnalAltPrefix_append_singleton (ts : List (ℕ × Bool)) (q : ℕ × Bool) :
    IsHajnalAltPrefix (ts ++ [q]) ↔
      (ts = [] ∧ q.2 = true) ∨
      (ts ≠ [] ∧ IsHajnalAltPrefix ts ∧
        ∀ p, ts.getLast? = some p → p.2 ≠ q.2 ∧ q.1 + 2 ≤ p.1) := by
  match ts with
  | [] => simp [IsHajnalAltPrefix]
  | [(a, sa)] =>
    simp only [List.singleton_append, IsHajnalAltPrefix,
      IsHajnalAltPrefix.IsHajnalAltPrefixTail, List.getLast?_singleton, Option.some.injEq,
      forall_eq', reduceCtorEq, false_and, false_or, ne_eq, not_false_eq_true, true_and]
    tauto
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.cons_append, IsHajnalAltPrefix, List.getLast?_cons_cons, reduceCtorEq,
      false_and, false_or, ne_eq, not_false_eq_true, true_and]
    have ih := isHajnalAltPrefixTail_append_singleton ((b, sb) :: rest) q
    simp only [List.cons_append] at ih
    rw [ih]
    tauto

private theorem isHajnalAltChain_append_singleton (ts : List (ℕ × Bool)) (q : ℕ × Bool) :
    IsHajnalAltChain (ts ++ [q]) ↔
      IsHajnalAltPrefix.IsHajnalAltPrefixTail ts ∧
      ∀ p, ts.getLast? = some p → p.2 ≠ q.2 ∧ q.1 + 3 ≤ p.1 := by
  match ts with
  | [] => simp [IsHajnalAltChain, IsHajnalAltPrefix.IsHajnalAltPrefixTail]
  | [(a, sa)] => simp [IsHajnalAltChain, IsHajnalAltPrefix.IsHajnalAltPrefixTail]
  | (a, sa) :: (b, sb) :: rest =>
    cases rest with
    | nil =>
      simp only [List.cons_append, List.nil_append, IsHajnalAltChain,
        IsHajnalAltPrefix.IsHajnalAltPrefixTail, List.getLast?_cons_cons, List.getLast?_singleton,
        Option.some.injEq, forall_eq']
      tauto
    | cons d ds =>
      simp only [List.cons_append, IsHajnalAltChain, IsHajnalAltPrefix.IsHajnalAltPrefixTail,
        List.getLast?_cons_cons]
      have ih := isHajnalAltChain_append_singleton ((b, sb) :: d :: ds) q
      simp only [List.cons_append, IsHajnalAltPrefix.IsHajnalAltPrefixTail,
        List.getLast?_cons_cons] at ih
      rw [ih]
      tauto

private theorem isHajnalAltTerms_append_singleton (ts : List (ℕ × Bool)) (q : ℕ × Bool) :
    IsHajnalAltTerms (ts ++ [q]) ↔
      (ts = [] ∧ q.2 = true) ∨
      (ts ≠ [] ∧ IsHajnalAltPrefix ts ∧
        ∀ p, ts.getLast? = some p → p.2 ≠ q.2 ∧ q.1 + 3 ≤ p.1) := by
  match ts with
  | [] => simp [IsHajnalAltTerms, IsHajnalAltChain]
  | [(a, sa)] =>
    simp only [List.singleton_append, IsHajnalAltTerms, IsHajnalAltChain, IsHajnalAltPrefix,
      List.getLast?_singleton, Option.some.injEq, forall_eq', reduceCtorEq, false_and, false_or,
      ne_eq, not_false_eq_true, true_and]
  | (a, sa) :: (b, sb) :: rest =>
    simp only [List.cons_append, IsHajnalAltTerms, IsHajnalAltPrefix, reduceCtorEq, false_and,
      false_or, ne_eq, not_false_eq_true, true_and]
    have hch := isHajnalAltChain_append_singleton ((a, sa) :: (b, sb) :: rest) q
    simp only [List.cons_append, IsHajnalAltPrefix.IsHajnalAltPrefixTail,
      List.getLast?_cons_cons] at hch
    rw [hch]
    tauto

/-- Exact 13-state total DFA (12 non-dead states + 1 dead `none`) for Hajnal's alternating
representation (`main.tex:418-425`, Figure 2). Non-dead state `some (lastSign, lastGapOk, z)`
tracks the sign of the last nonzero digit (`false` initially for `0*`), whether the last gap is
`≥ 2` zeros (accepting), and `min (trailingZeros) 2`. -/
@[expose]
def hajnalAltDFA : DFA SignedDigit (Option (Bool × Bool × Fin 3)) where
  step q d :=
    match q, d with
    | none, _ => none
    | some (s, ok, z), .zero =>
        some (s, ok, if z.val = 0 then ⟨1, by omega⟩ else ⟨2, by omega⟩)
    | some (s, _, z), .pos =>
        if !s ∧ 1 ≤ z.val then some (true, decide (z.val = 2), ⟨0, by omega⟩) else none
    | some (s, _, z), .neg =>
        if s ∧ 1 ≤ z.val then some (false, decide (z.val = 2), ⟨0, by omega⟩) else none
  start := some (false, true, ⟨2, by omega⟩)
  accept := {q | match q with | none => False | some (_, ok, _) => ok = true}

private theorem decide_iff_eq {P Q : Prop} [dp : Decidable P] [dq : Decidable Q] (h : P ↔ Q) :
    @decide P dp = @decide Q dq := by
  by_cases hp : P
  · simp [hp, h.mp hp]
  · simp [hp, show ¬ Q from fun hq ↦ hp (h.mpr hq)]

private theorem isHajnalAltPrefixTail_of_chain : ∀ l : List (ℕ × Bool),
    IsHajnalAltChain l → IsHajnalAltPrefix.IsHajnalAltPrefixTail l
  | [], _ => trivial
  | [_], _ => trivial
  | [(_, _), (_, _)], ⟨h1, h2⟩ => ⟨h1, by omega, trivial⟩
  | (_, _) :: (v, sv) :: w :: ws, ⟨h1, h2, h3⟩ =>
    ⟨h1, h2, isHajnalAltPrefixTail_of_chain ((v, sv) :: w :: ws) h3⟩

private theorem hajnalAltDFA_eval_spec (x : List SignedDigit) :
    (activeSignedTerms x = [] → hajnalAltDFA.eval x = some (false, true, ⟨2, by omega⟩)) ∧
    (∀ i s, IsHajnalAltPrefix (activeSignedTerms x) →
      (activeSignedTerms x).getLast? = some (i, s) →
      hajnalAltDFA.eval x = some (s,
        @decide (IsHajnalAltTerms (activeSignedTerms x)) (Classical.propDecidable _),
        ⟨min (i - 2) 2, by omega⟩)) ∧
    (¬ IsHajnalAltPrefix (activeSignedTerms x) → hajnalAltDFA.eval x = none) := by
  induction x using List.reverseRecOn with
  | nil => simp [hajnalAltDFA, IsHajnalAltPrefix]
  | append_singleton xs d ih =>
    have hstep : hajnalAltDFA.eval (xs ++ [d]) = hajnalAltDFA.step (hajnalAltDFA.eval xs) d := by
      simp [DFA.eval]
    rw [hstep]
    cases d with
    | zero =>
      rw [activeSignedTerms_append_zero]
      refine ⟨?_, ?_, ?_⟩
      · intro h
        have hxs : activeSignedTerms xs = [] := List.map_eq_nil_iff.mp h
        rw [ih.1 hxs]; rfl
      · intro i s hpref hlast
        have hpref_xs : IsHajnalAltPrefix (activeSignedTerms xs) :=
          (isHajnalAltPrefix_map_succ _).mp hpref
        rw [List.getLast?_map, Option.map_eq_some_iff] at hlast
        obtain ⟨⟨i0, s0⟩, hlast0, hpair⟩ := hlast
        simp only [Prod.mk.injEq] at hpair
        obtain ⟨rfl, rfl⟩ := hpair
        have hi0_ge : 2 ≤ i0 := by
          have hmem : (i0, s0) ∈ activeSignedTerms xs := List.mem_of_getLast? hlast0
          exact (mem_activeSignedTerms_bounds hmem).1
        rw [ih.2.1 i0 s0 hpref_xs hlast0]
        simp only [hajnalAltDFA, Option.some.injEq, Prod.mk.injEq]
        refine ⟨trivial, ?_, ?_⟩
        · exact @decide_iff_eq _ _ (Classical.propDecidable _) (Classical.propDecidable _)
            (isHajnalAltTerms_map_succ _).symm
        · apply Fin.ext; split_ifs <;> dsimp only <;> omega
      · intro hnp
        have hnp_xs : ¬ IsHajnalAltPrefix (activeSignedTerms xs) :=
          fun h ↦ hnp ((isHajnalAltPrefix_map_succ _).mpr h)
        rw [ih.2.2 hnp_xs]; rfl
    | pos =>
      rw [activeSignedTerms_append_pos]
      refine ⟨fun h ↦ by simp at h, ?_, ?_⟩
      · intro i s hpref hlast
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
        obtain ⟨rfl, rfl⟩ := hlast
        rw [isHajnalAltPrefix_append_singleton] at hpref
        rcases hpref with ⟨hmap_nil, _⟩ | ⟨hmap_ne, hpref_map, hlast_cond⟩
        · have hxs : activeSignedTerms xs = [] := List.map_eq_nil_iff.mp hmap_nil
          rw [ih.1 hxs]
          have hterms : IsHajnalAltTerms ((activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ++
              [(2, true)]) := by
            rw [hxs]; simp [IsHajnalAltTerms, IsHajnalAltChain]
          simp [hajnalAltDFA, hterms]
        · have hxs_ne : activeSignedTerms xs ≠ [] := fun h ↦ hmap_ne (by simp [h])
          obtain ⟨⟨i0, s0⟩, hlast0⟩ := Option.isSome_iff_exists.mp
            (List.getLast?_isSome.mpr hxs_ne)
          have hpref_xs : IsHajnalAltPrefix (activeSignedTerms xs) :=
            (isHajnalAltPrefix_map_succ _).mp hpref_map
          have hcond := hlast_cond (i0 + 1, s0) (by rw [List.getLast?_map, hlast0]; rfl)
          have hs0 : s0 = false := by cases s0 <;> simp_all
          subst hs0
          have hi0_ge : 2 ≤ i0 :=
            (mem_activeSignedTerms_bounds (List.mem_of_getLast? hlast0)).1
          rw [ih.2.1 i0 false hpref_xs hlast0]
          have hmin1 : 1 ≤ min (i0 - 2) 2 := by omega
          have hterms_iff : min (i0 - 2) 2 = 2 ↔
              IsHajnalAltTerms ((activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ++
                [(2, true)]) := by
            rw [isHajnalAltTerms_append_singleton]
            simp only [hmap_ne, false_and, false_or, ne_eq, not_false_eq_true, hpref_map,
              true_and, List.getLast?_map, hlast0, Option.map_some, Option.some.injEq, forall_eq']
            constructor
            · intro h2; exact ⟨by decide, by omega⟩
            · intro ⟨_, h3⟩; omega
          simp only [hajnalAltDFA, Bool.not_false, true_and, hmin1, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq, true_and]
          refine ⟨@decide_iff_eq _ _ _ (Classical.propDecidable _) hterms_iff, Fin.ext (by simp)⟩
      · intro hnp
        by_cases hxs_pref : IsHajnalAltPrefix (activeSignedTerms xs)
        · by_cases hxs_nil : activeSignedTerms xs = []
          · exfalso; apply hnp; rw [hxs_nil]; simp [IsHajnalAltPrefix]
          · obtain ⟨⟨i0, s0⟩, hlast0⟩ := Option.isSome_iff_exists.mp
              (List.getLast?_isSome.mpr hxs_nil)
            rw [ih.2.1 i0 s0 hxs_pref hlast0]
            have hfail : ¬ (!s0 ∧ 1 ≤ min (i0 - 2) 2) := by
              intro ⟨hs0, hmin1⟩
              apply hnp
              rw [isHajnalAltPrefix_append_singleton]
              right
              refine ⟨by simp [hxs_nil], (isHajnalAltPrefix_map_succ _).mpr hxs_pref, ?_⟩
              intro p hp
              rw [List.getLast?_map, hlast0] at hp
              simp only [Option.map_some, Option.some.injEq] at hp
              subst hp
              cases s0 <;> simp_all
              omega
            simp only [hajnalAltDFA, hfail, ↓reduceIte]
        · rw [ih.2.2 hxs_pref]; rfl
    | neg =>
      rw [activeSignedTerms_append_neg]
      refine ⟨fun h ↦ by simp at h, ?_, ?_⟩
      · intro i s hpref hlast
        rw [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil _ _)] at hlast
        simp only [List.getLast?_singleton, Option.some.injEq, Prod.mk.injEq] at hlast
        obtain ⟨rfl, rfl⟩ := hlast
        rw [isHajnalAltPrefix_append_singleton] at hpref
        rcases hpref with ⟨_, hfalse⟩ | ⟨hmap_ne, hpref_map, hlast_cond⟩
        · cases hfalse
        · have hxs_ne : activeSignedTerms xs ≠ [] := fun h ↦ hmap_ne (by simp [h])
          obtain ⟨⟨i0, s0⟩, hlast0⟩ := Option.isSome_iff_exists.mp
            (List.getLast?_isSome.mpr hxs_ne)
          have hpref_xs : IsHajnalAltPrefix (activeSignedTerms xs) :=
            (isHajnalAltPrefix_map_succ _).mp hpref_map
          have hcond := hlast_cond (i0 + 1, s0) (by rw [List.getLast?_map, hlast0]; rfl)
          have hs0 : s0 = true := by cases s0 <;> simp_all
          subst hs0
          have hi0_ge : 2 ≤ i0 :=
            (mem_activeSignedTerms_bounds (List.mem_of_getLast? hlast0)).1
          rw [ih.2.1 i0 true hpref_xs hlast0]
          have hmin1 : 1 ≤ min (i0 - 2) 2 := by omega
          have hterms_iff : min (i0 - 2) 2 = 2 ↔
              IsHajnalAltTerms ((activeSignedTerms xs).map (fun p ↦ (p.1 + 1, p.2)) ++
                [(2, false)]) := by
            rw [isHajnalAltTerms_append_singleton]
            simp only [hmap_ne, false_and, false_or, ne_eq, not_false_eq_true, hpref_map,
              true_and, List.getLast?_map, hlast0, Option.map_some, Option.some.injEq, forall_eq']
            constructor
            · intro h2; exact ⟨by decide, by omega⟩
            · intro ⟨_, h3⟩; omega
          simp only [hajnalAltDFA, true_and, hmin1, ↓reduceIte,
            Option.some.injEq, Prod.mk.injEq, true_and]
          refine ⟨@decide_iff_eq _ _ _ (Classical.propDecidable _) hterms_iff, Fin.ext (by simp)⟩
      · intro hnp
        by_cases hxs_pref : IsHajnalAltPrefix (activeSignedTerms xs)
        · by_cases hxs_nil : activeSignedTerms xs = []
          · rw [ih.1 hxs_nil]; rfl
          · obtain ⟨⟨i0, s0⟩, hlast0⟩ := Option.isSome_iff_exists.mp
              (List.getLast?_isSome.mpr hxs_nil)
            rw [ih.2.1 i0 s0 hxs_pref hlast0]
            have hfail : ¬ (s0 = true ∧ 1 ≤ min (i0 - 2) 2) := by
              intro ⟨hs0, hmin1⟩
              apply hnp
              rw [isHajnalAltPrefix_append_singleton]
              right
              refine ⟨by simp [hxs_nil], (isHajnalAltPrefix_map_succ _).mpr hxs_pref, ?_⟩
              intro p hp
              rw [List.getLast?_map, hlast0] at hp
              simp only [Option.map_some, Option.some.injEq] at hp
              subst hp
              cases s0 <;> simp_all
              omega
            simp only [hajnalAltDFA, hfail, ↓reduceIte]
        · rw [ih.2.2 hxs_pref]; rfl

/-- `hajnalAltDFA` accepts precisely `hajnalAltLang`. -/
theorem hajnalAltDFA_accepts : hajnalAltDFA.accepts = hajnalAltLang := by
  ext x
  change hajnalAltDFA.eval x ∈ hajnalAltDFA.accept ↔ IsHajnalAltTerms (activeSignedTerms x)
  have hspec := hajnalAltDFA_eval_spec x
  by_cases hnil : activeSignedTerms x = []
  · rw [hspec.1 hnil, hnil]; simp [hajnalAltDFA, IsHajnalAltTerms]
  · by_cases hpref : IsHajnalAltPrefix (activeSignedTerms x)
    · obtain ⟨⟨i, s⟩, hlast⟩ := Option.isSome_iff_exists.mp (List.getLast?_isSome.mpr hnil)
      rw [hspec.2.1 i s hpref hlast]
      change (@decide (IsHajnalAltTerms (activeSignedTerms x)) (Classical.propDecidable _) = true) ↔
        IsHajnalAltTerms (activeSignedTerms x)
      exact @decide_eq_true_iff _ (Classical.propDecidable _)
    · rw [hspec.2.2 hpref]
      constructor
      · intro h; exact h.elim
      · intro hterms
        exfalso; apply hpref
        cases hts : activeSignedTerms x with
        | nil => exact trivial
        | cons p rest =>
          rw [hts] at hterms
          cases rest with
          | nil => exact hterms.1
          | cons q qs =>
            have h1 := isHajnalAltPrefixTail_of_chain (p :: q :: qs) hterms.2
            exact ⟨hterms.1, h1.1, h1.2.1, h1.2.2⟩

/-- Hajnal's alternating language is regular (`main.tex:389, 418`). -/
theorem hajnalAltLang_isRegular : hajnalAltLang.IsRegular :=
  ⟨Option (Bool × Bool × Fin 3), inferInstance, hajnalAltDFA, hajnalAltDFA_accepts⟩

end Papers.arxiv_2309_02765
