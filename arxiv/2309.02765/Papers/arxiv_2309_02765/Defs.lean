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

public import Mathlib.Computability.Language
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.Data.Nat.Fib.Zeckendorf
public import Mathlib.Data.Fintype.Basic

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Fibonacci Numeration Definitions

Foundational definitions for the formalization of Shallit and Shan, *A General Approach to Proving
Properties of Fibonacci Representations via Automata Theory* (`arXiv:2309.02765`), Section 1
(`main.tex`, lines 94–200).

## Main definitions

- `Papers.arxiv_2309_02765.SignedDigit`: the signed digit alphabet `{-1, 0, 1}`.
- `Papers.arxiv_2309_02765.fibVal`: Fibonacci value `[x]_F` of a binary string (Equation 1).
- `Papers.arxiv_2309_02765.fibValℤ`, `Papers.arxiv_2309_02765.fibValSigned`: integer-valued
  Fibonacci sum `[x]_F` for integer and signed-digit strings.
- `Papers.arxiv_2309_02765.negaFibVal`: negaFibonacci value using `Int.fib (-j)`.
- `Papers.arxiv_2309_02765.stripLeadingZeros`, `Papers.arxiv_2309_02765.EqualUpToLeadingZeros`:
  equality up to leading zeros (`equal` in the paper).
- `Papers.arxiv_2309_02765.IsZeckendorfWord`, `Papers.arxiv_2309_02765.zeckendorfWord`:
  valid Zeckendorf strings and canonical Zeckendorf encoding `(n)_F`, bridged to
  `Mathlib.Data.Nat.Fib.Zeckendorf`.
- `Papers.arxiv_2309_02765.IsCompleteNat`, `Papers.arxiv_2309_02765.IsUnambiguousNat`,
  `Papers.arxiv_2309_02765.IsPerfectNat` (and signed `ℕ` / `ℤ` / negaFibonacci counterparts).

## Main results

- `Papers.arxiv_2309_02765.fibVal_zeckendorfWord`,
  `Papers.arxiv_2309_02765.isZeckendorfWord_zeckendorfWord`,
  `Papers.arxiv_2309_02765.isPerfectNat_zeckendorf`: Zeckendorf's theorem for binary strings,
  derived from `Nat.zeckendorfEquiv`.
- `Papers.arxiv_2309_02765.sum_fib_range`, `Papers.arxiv_2309_02765.fibVal_le_fib_sub_two`:
  Fibonacci sum identities and upper bounds.
-/

public section

namespace Papers.arxiv_2309_02765

/-! ## Signed digit alphabet -/

/-- The signed digit alphabet `{-1, 0, 1}` used in Sections 4 and 5. -/
inductive SignedDigit : Type
  /-- The digit `-1`. -/
  | neg
  /-- The digit `0`. -/
  | zero
  /-- The digit `1`. -/
  | pos
  deriving DecidableEq, Repr, Inhabited

/-- Finite-type enumeration of `SignedDigit`. -/
instance SignedDigit.instFintype : Fintype SignedDigit where
  elems := {.neg, .zero, .pos}
  complete := fun d ↦ by cases d <;> simp

/-- Integer value of a `SignedDigit`. -/
@[expose]
def SignedDigit.toInt : SignedDigit → ℤ
  | .neg => -1
  | .zero => 0
  | .pos => 1

/-- Sign negation on `SignedDigit`. -/
@[expose]
def SignedDigit.negate : SignedDigit → SignedDigit
  | .neg => .pos
  | .zero => .zero
  | .pos => .neg

@[simp]
theorem SignedDigit.toInt_neg : SignedDigit.neg.toInt = -1 := rfl

@[simp]
theorem SignedDigit.toInt_zero : SignedDigit.zero.toInt = 0 := rfl

@[simp]
theorem SignedDigit.toInt_pos : SignedDigit.pos.toInt = 1 := rfl

@[simp]
theorem SignedDigit.negate_neg : SignedDigit.neg.negate = .pos := rfl

@[simp]
theorem SignedDigit.negate_zero : SignedDigit.zero.negate = .zero := rfl

@[simp]
theorem SignedDigit.negate_pos : SignedDigit.pos.negate = .neg := rfl

@[simp]
theorem SignedDigit.negate_negate (d : SignedDigit) : d.negate.negate = d := by
  cases d <;> rfl

@[simp]
theorem SignedDigit.toInt_negate (d : SignedDigit) : d.negate.toInt = -d.toInt := by
  cases d <;> rfl

theorem SignedDigit.toInt_injective : Function.Injective SignedDigit.toInt := by
  intro a b h
  cases a <;> cases b <;> simp_all [SignedDigit.toInt]

/-! ## Fibonacci sum identities -/

/-- Classic Fibonacci sum identity `∑_{j=0}^{n} F_j = F_{n+2} - 1`. -/
theorem sum_fib_range_succ (n : ℕ) :
    ((List.range (n + 1)).map Nat.fib).sum + 1 = Nat.fib (n + 2) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfib : Nat.fib (k + 1 + 2) = Nat.fib (k + 1) + Nat.fib (k + 2) := by
      simpa only [Nat.add_assoc] using Nat.fib_add_two (n := k + 1)
    omega

/-- Sum of `F_2, ..., F_{k+1}` equals `F_{k+3} - 2`. -/
theorem sum_fib_from_two (k : ℕ) :
    ((List.range k).map (fun i ↦ Nat.fib (i + 2))).sum + 2 = Nat.fib (k + 3) := by
  induction k with
  | zero => simp [Nat.fib]
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfib : Nat.fib (m + 1 + 3) = Nat.fib (m + 2) + Nat.fib (m + 3) := by
      have heq : m + 1 + 3 = (m + 2) + 2 := by omega
      rw [heq, Nat.fib_add_two]
    omega

/-- Sum of even-indexed Fibonacci numbers `F_2 + F_4 + ... + F_{2k} = F_{2k+1} - 1`. -/
theorem sum_fib_even (k : ℕ) :
    ((List.range k).map (fun i ↦ Nat.fib (2 * i + 2))).sum + 1 = Nat.fib (2 * k + 1) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfib : Nat.fib (2 * (m + 1) + 1) = Nat.fib (2 * m + 1) + Nat.fib (2 * m + 2) := by
      have : 2 * (m + 1) + 1 = (2 * m + 1) + 2 := by omega
      rw [this, Nat.fib_add_two]
    omega

/-- Sum of odd-indexed Fibonacci numbers `F_1 + F_3 + ... + F_{2k-1} = F_{2k}`. -/
theorem sum_fib_odd (k : ℕ) :
    ((List.range k).map (fun i ↦ Nat.fib (2 * i + 1))).sum = Nat.fib (2 * k) := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hfib : Nat.fib (2 * (m + 1)) = Nat.fib (2 * m) + Nat.fib (2 * m + 1) := by
      have : 2 * (m + 1) = (2 * m) + 2 := by omega
      rw [this, Nat.fib_add_two]
    omega

/-! ## Fibonacci representation values (Equation 1) -/

/-- Fibonacci value `[x]_F` of a binary string `x = a_1 ... a_t` in most-significant-digit-first
order: `[x]_F = ∑_{1 ≤ i ≤ t} a_i F_{t + 2 - i}` (Equation 1, `main.tex:134`). -/
@[expose]
def fibVal : List Bool → ℕ
  | [] => 0
  | b :: xs => (if b then Nat.fib (xs.length + 2) else 0) + fibVal xs

@[simp]
theorem fibVal_nil : fibVal [] = 0 := rfl

@[simp]
theorem fibVal_cons_false (xs : List Bool) : fibVal (false :: xs) = fibVal xs := by
  simp [fibVal]

@[simp]
theorem fibVal_cons_true (xs : List Bool) :
    fibVal (true :: xs) = Nat.fib (xs.length + 2) + fibVal xs := rfl

@[simp]
theorem fibVal_replicate_false (k : ℕ) : fibVal (List.replicate k false) = 0 := by
  induction k with
  | zero => rfl
  | succ m ih => simp [List.replicate_succ, ih]

@[simp]
theorem fibVal_replicate_false_append (k : ℕ) (xs : List Bool) :
    fibVal (List.replicate k false ++ xs) = fibVal xs := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Upper bound: `[x]_F ≤ F_{|x|+3} - 2`, equivalently `[x]_F + 2 ≤ F_{|x|+3}`. -/
theorem fibVal_add_two_le (x : List Bool) : fibVal x + 2 ≤ Nat.fib (x.length + 3) := by
  induction x with
  | nil => simp [Nat.fib]
  | cons b xs ih =>
    have hfib :
        Nat.fib (xs.length + 1 + 3) = Nat.fib (xs.length + 2) + Nat.fib (xs.length + 3) := by
      have heq : xs.length + 1 + 3 = (xs.length + 2) + 2 := by omega
      rw [heq, Nat.fib_add_two]
    cases b <;> simp only [fibVal_cons_false, fibVal_cons_true, List.length_cons] <;> omega

/-- Every binary string of length `t` satisfies `[x]_F < F_{t+3}`. -/
theorem fibVal_lt_fib_add_three (x : List Bool) : fibVal x < Nat.fib (x.length + 3) := by
  have := fibVal_add_two_le x
  omega

/-- Fibonacci value `[x]_F` for a string of arbitrary integer digits
(Equation 1, `main.tex:134`). -/
@[expose]
def fibValℤ : List ℤ → ℤ
  | [] => 0
  | a :: xs => a * (Nat.fib (xs.length + 2) : ℤ) + fibValℤ xs

@[simp]
theorem fibValℤ_nil : fibValℤ [] = 0 := rfl

@[simp]
theorem fibValℤ_cons (a : ℤ) (xs : List ℤ) :
    fibValℤ (a :: xs) = a * (Nat.fib (xs.length + 2) : ℤ) + fibValℤ xs := rfl

@[simp]
theorem fibValℤ_replicate_zero_append (k : ℕ) (xs : List ℤ) :
    fibValℤ (List.replicate k 0 ++ xs) = fibValℤ xs := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Compatibility between `fibVal` on `Bool` and `fibValℤ` on `ℤ`. -/
theorem fibValℤ_map_bool (x : List Bool) :
    fibValℤ (x.map (fun b ↦ if b then (1 : ℤ) else 0)) = (fibVal x : ℤ) := by
  induction x with
  | nil => simp
  | cons b xs ih =>
    cases b <;> simp [fibVal, ih]

/-- Negating every integer digit negates `[x]_F`. -/
theorem fibValℤ_map_neg (x : List ℤ) : fibValℤ (x.map (-·)) = -fibValℤ x := by
  induction x with
  | nil => simp
  | cons a xs ih =>
    simp only [List.map_cons, fibValℤ_cons, List.length_map, ih]
    ring

/-- Pointwise addition of equal-length digit lists adds `[x]_F`. -/
theorem fibValℤ_zipWith_add : ∀ {x y : List ℤ}, x.length = y.length →
    fibValℤ (List.zipWith (· + ·) x y) = fibValℤ x + fibValℤ y
  | [], [], _ => by simp
  | a :: xs, b :: ys, h => by
    have hlen : xs.length = ys.length := Nat.succ.inj h
    have hzl : (List.zipWith (· + ·) xs ys).length = xs.length := by simp [hlen]
    simp only [List.zipWith_cons_cons, fibValℤ_cons, hzl, hlen, fibValℤ_zipWith_add hlen]
    ring

/-- Pointwise subtraction of equal-length digit lists subtracts `[x]_F`. -/
theorem fibValℤ_zipWith_sub : ∀ {x y : List ℤ}, x.length = y.length →
    fibValℤ (List.zipWith (· - ·) x y) = fibValℤ x - fibValℤ y
  | [], [], _ => by simp
  | a :: xs, b :: ys, h => by
    have hlen : xs.length = ys.length := Nat.succ.inj h
    have hzl : (List.zipWith (· - ·) xs ys).length = xs.length := by simp [hlen]
    simp only [List.zipWith_cons_cons, fibValℤ_cons, hzl, hlen, fibValℤ_zipWith_sub hlen]
    ring

/-- Shifted prefix companion `Q(u) = ∑_{1 ≤ i ≤ k} c_i F_{k + 1 - i}` used for two-register
Fibonacci automata transitions. -/
@[expose]
def fibShiftℤ : List ℤ → ℤ
  | [] => 0
  | a :: xs => a * (Nat.fib (xs.length + 1) : ℤ) + fibShiftℤ xs

@[simp]
theorem fibShiftℤ_nil : fibShiftℤ [] = 0 := rfl

@[simp]
theorem fibShiftℤ_cons (a : ℤ) (xs : List ℤ) :
    fibShiftℤ (a :: xs) = a * (Nat.fib (xs.length + 1) : ℤ) + fibShiftℤ xs := rfl

/-- Appending a single digit `d` updates `(fibValℤ, fibShiftℤ)` via `(p + q + d, p + d)`. -/
theorem fibValℤ_append_singleton (u : List ℤ) (d : ℤ) :
    fibValℤ (u ++ [d]) = fibValℤ u + fibShiftℤ u + d := by
  induction u with
  | nil => simp [Nat.fib]
  | cons a xs ih =>
    simp only [List.cons_append, fibValℤ_cons, fibShiftℤ_cons, List.length_append,
      List.length_singleton, ih]
    have hfib : (Nat.fib (xs.length + 1 + 2) : ℤ) =
        (Nat.fib (xs.length + 1) : ℤ) + (Nat.fib (xs.length + 2) : ℤ) := by
      have : xs.length + 1 + 2 = (xs.length + 1) + 2 := by omega
      rw [this, Nat.fib_add_two]
      push_cast
      ring
    rw [hfib]
    ring

/-- Appending a single digit `d` updates `fibShiftℤ` to `fibValℤ u + d`. -/
theorem fibShiftℤ_append_singleton (u : List ℤ) (d : ℤ) :
    fibShiftℤ (u ++ [d]) = fibValℤ u + d := by
  induction u with
  | nil => simp [Nat.fib]
  | cons a xs ih =>
    simp only [List.cons_append, fibShiftℤ_cons, fibValℤ_cons, List.length_append,
      List.length_singleton, ih]
    ring

/-- Fibonacci value `[x]_F` for a string of signed digits `{-1, 0, 1}`. -/
@[expose]
def fibValSigned (x : List SignedDigit) : ℤ :=
  fibValℤ (x.map SignedDigit.toInt)

@[simp]
theorem fibValSigned_nil : fibValSigned [] = 0 := rfl

@[simp]
theorem fibValSigned_cons (d : SignedDigit) (xs : List SignedDigit) :
    fibValSigned (d :: xs) = d.toInt * (Nat.fib (xs.length + 2) : ℤ) + fibValSigned xs := by
  simp [fibValSigned]

theorem fibValSigned_cons_zero (xs : List SignedDigit) :
    fibValSigned (.zero :: xs) = fibValSigned xs := by
  simp [fibValSigned]

@[simp]
theorem fibValSigned_replicate_zero_append (k : ℕ) (xs : List SignedDigit) :
    fibValSigned (List.replicate k .zero ++ xs) = fibValSigned xs := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- Negating every digit in a signed-digit string negates its Fibonacci value. -/
theorem fibValSigned_map_negate (x : List SignedDigit) :
    fibValSigned (x.map SignedDigit.negate) = -fibValSigned x := by
  unfold fibValSigned
  rw [List.map_map]
  have h : x.map (SignedDigit.toInt ∘ SignedDigit.negate) =
      (x.map SignedDigit.toInt).map (-·) := by
    rw [List.map_map]
    congr 1
    ext d
    simp
  rw [h, fibValℤ_map_neg]

/-- NegaFibonacci value `a_t F_t + ... + a_2 F_2 + a_1 F_1` of a signed-digit string
(Section 5, Bunder's representation, `main.tex:617`), which equals `∑ b_j F_{-j}` when
`a_j = (-1)^{j+1} b_j` by `Int.fib_neg_natCast`. -/
@[expose]
def negaFibVal : List SignedDigit → ℤ
  | [] => 0
  | d :: xs => d.toInt * (Nat.fib (xs.length + 1) : ℤ) + negaFibVal xs

@[simp]
theorem negaFibVal_nil : negaFibVal [] = 0 := rfl

@[simp]
theorem negaFibVal_cons (d : SignedDigit) (xs : List SignedDigit) :
    negaFibVal (d :: xs) = d.toInt * (Nat.fib (xs.length + 1) : ℤ) + negaFibVal xs := rfl

theorem negaFibVal_cons_zero (xs : List SignedDigit) :
    negaFibVal (.zero :: xs) = negaFibVal xs := by
  simp [negaFibVal]

@[simp]
theorem negaFibVal_replicate_zero_append (k : ℕ) (xs : List SignedDigit) :
    negaFibVal (List.replicate k .zero ++ xs) = negaFibVal xs := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

/-- NegaFibonacci sum expressed directly via negative-index Fibonacci numbers `Int.fib (-j)`
for a binary string `b_t ... b_1` (Section 5, `main.tex:613`). -/
@[expose]
def negaFibValBin : List Bool → ℤ
  | [] => 0
  | b :: xs => (if b then Int.fib (-((xs.length + 1 : ℕ) : ℤ)) else 0) + negaFibValBin xs

@[simp]
theorem negaFibValBin_nil : negaFibValBin [] = 0 := rfl

@[simp]
theorem negaFibValBin_cons (b : Bool) (xs : List Bool) :
    negaFibValBin (b :: xs) =
      (if b then Int.fib (-((xs.length + 1 : ℕ) : ℤ)) else 0) + negaFibValBin xs := rfl

/-- Right-shift decomposition of `negaFibVal`: for a non-empty word `u ++ [last]`,
`negaFibVal (u ++ [last]) = fibValSigned u + last.toInt` (`main.tex:657-660`). -/
theorem negaFibVal_append_singleton (u : List SignedDigit) (last : SignedDigit) :
    negaFibVal (u ++ [last]) = fibValSigned u + last.toInt := by
  induction u with
  | nil => simp [negaFibVal, fibValSigned, Nat.fib]
  | cons d xs ih =>
    simp only [List.cons_append, negaFibVal_cons, fibValSigned_cons, List.length_append,
      List.length_singleton, ih]
    ring

/-! ## Leading zeros and equivalence up to leading zeros -/

/-- Strip all leading `false` (`0`) digits from a binary string. -/
@[expose]
def stripLeadingZeros : List Bool → List Bool
  | [] => []
  | false :: xs => stripLeadingZeros xs
  | true :: xs => true :: xs

@[simp]
theorem stripLeadingZeros_nil : stripLeadingZeros [] = [] := rfl

@[simp]
theorem stripLeadingZeros_cons_false (xs : List Bool) :
    stripLeadingZeros (false :: xs) = stripLeadingZeros xs := rfl

@[simp]
theorem stripLeadingZeros_cons_true (xs : List Bool) :
    stripLeadingZeros (true :: xs) = true :: xs := rfl

@[simp]
theorem stripLeadingZeros_replicate_false_append (k : ℕ) (xs : List Bool) :
    stripLeadingZeros (List.replicate k false ++ xs) = stripLeadingZeros xs := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [List.replicate_succ, List.cons_append, stripLeadingZeros_cons_false, ih]

@[simp]
theorem stripLeadingZeros_idem (x : List Bool) :
    stripLeadingZeros (stripLeadingZeros x) = stripLeadingZeros x := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih]

/-- Stripping leading zeros preserves `fibVal`. -/
@[simp]
theorem fibVal_stripLeadingZeros (x : List Bool) : fibVal (stripLeadingZeros x) = fibVal x := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih]

/-- Every string is a prefix of leading zeros followed by `stripLeadingZeros x`. -/
theorem exists_replicate_false_append_strip (x : List Bool) :
    ∃ k : ℕ, x = List.replicate k false ++ stripLeadingZeros x := by
  induction x with
  | nil => exact ⟨0, rfl⟩
  | cons b xs ih =>
    cases b with
    | false =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, by
        rw [List.replicate_succ, List.cons_append, stripLeadingZeros_cons_false, ← hk]⟩
    | true => exact ⟨0, rfl⟩

/-- `stripLeadingZeros x` has length at most `x.length`. -/
theorem length_stripLeadingZeros_le (x : List Bool) :
    (stripLeadingZeros x).length ≤ x.length := by
  obtain ⟨k, hk⟩ := exists_replicate_false_append_strip x
  conv_rhs => rw [hk]
  simp

/-- `stripLeadingZeros x` either is empty or begins with `true`. -/
theorem stripLeadingZeros_head (x : List Bool) :
    stripLeadingZeros x = [] ∨ ∃ t, stripLeadingZeros x = true :: t := by
  induction x with
  | nil => exact .inl rfl
  | cons b xs ih =>
    cases b with
    | false => exact ih
    | true => exact .inr ⟨xs, rfl⟩

/-- Predicate asserting a binary string has no leading `false` (`0`). -/
@[expose]
def NoLeadingZero (x : List Bool) : Prop :=
  stripLeadingZeros x = x

theorem noLeadingZero_nil : NoLeadingZero [] := rfl

theorem noLeadingZero_cons_true (xs : List Bool) : NoLeadingZero (true :: xs) := rfl

theorem noLeadingZero_iff_strip_eq (x : List Bool) :
    NoLeadingZero x ↔ stripLeadingZeros x = x := Iff.rfl

theorem noLeadingZero_stripLeadingZeros (x : List Bool) :
    NoLeadingZero (stripLeadingZeros x) :=
  stripLeadingZeros_idem x

theorem noLeadingZero_iff_nil_or_cons_true (x : List Bool) :
    NoLeadingZero x ↔ x = [] ∨ ∃ t, x = true :: t := by
  cases x with
  | nil => simp [NoLeadingZero]
  | cons b xs =>
    cases b with
    | true => simp [NoLeadingZero]
    | false =>
      simp only [NoLeadingZero, stripLeadingZeros_cons_false, reduceCtorEq, false_or]
      constructor
      · intro h
        have hlen := length_stripLeadingZeros_le xs
        rw [h] at hlen
        simp at hlen
      · rintro ⟨t, ht⟩
        simp at ht

/-- Two binary strings are equivalent up to leading zeros (`equal(x, y)` in `main.tex:151,322`). -/
@[expose]
def EqualUpToLeadingZeros (x y : List Bool) : Prop :=
  stripLeadingZeros x = stripLeadingZeros y

instance instDecidableRelEqualUpToLeadingZeros : DecidableRel EqualUpToLeadingZeros :=
  fun x y ↦ inferInstanceAs (Decidable (stripLeadingZeros x = stripLeadingZeros y))

theorem equalUpToLeadingZeros_refl (x : List Bool) : EqualUpToLeadingZeros x x := rfl

theorem equalUpToLeadingZeros_iff_strip_eq (x y : List Bool) :
    EqualUpToLeadingZeros x y ↔ stripLeadingZeros x = stripLeadingZeros y := Iff.rfl

theorem fibVal_eq_of_equalUpToLeadingZeros {x y : List Bool} (h : EqualUpToLeadingZeros x y) :
    fibVal x = fibVal y := by
  rw [← fibVal_stripLeadingZeros x, ← fibVal_stripLeadingZeros y, h]

theorem equalUpToLeadingZeros_symm {x y : List Bool} (h : EqualUpToLeadingZeros x y) :
    EqualUpToLeadingZeros y x := h.symm

theorem equalUpToLeadingZeros_trans {x y z : List Bool}
    (h1 : EqualUpToLeadingZeros x y) (h2 : EqualUpToLeadingZeros y z) :
    EqualUpToLeadingZeros x z := h1.trans h2

/-- Equal-length binary strings are equal up to leading zeros iff they are literally equal. -/
theorem equalUpToLeadingZeros_iff_eq_of_length_eq {x y : List Bool} (h : x.length = y.length) :
    EqualUpToLeadingZeros x y ↔ x = y := by
  constructor
  · intro heq
    obtain ⟨kx, hkx⟩ := exists_replicate_false_append_strip x
    obtain ⟨ky, hky⟩ := exists_replicate_false_append_strip y
    have hlen : kx + (stripLeadingZeros x).length = ky + (stripLeadingZeros y).length := by
      have hx' := congrArg List.length hkx
      have hy' := congrArg List.length hky
      simp only [List.length_append, List.length_replicate] at hx' hy'
      omega
    have hk : kx = ky := by
      rw [heq] at hlen
      omega
    rw [hkx, hky, hk, heq]
  · rintro rfl; rfl

/-- Strip all leading `SignedDigit.zero` digits from a signed-digit string. -/
@[expose]
def stripLeadingZerosSigned : List SignedDigit → List SignedDigit
  | [] => []
  | .zero :: xs => stripLeadingZerosSigned xs
  | .neg :: xs => .neg :: xs
  | .pos :: xs => .pos :: xs

@[simp]
theorem stripLeadingZerosSigned_nil : stripLeadingZerosSigned [] = [] := rfl

@[simp]
theorem stripLeadingZerosSigned_cons_zero (xs : List SignedDigit) :
    stripLeadingZerosSigned (.zero :: xs) = stripLeadingZerosSigned xs := rfl

@[simp]
theorem stripLeadingZerosSigned_cons_pos (xs : List SignedDigit) :
    stripLeadingZerosSigned (.pos :: xs) = .pos :: xs := rfl

@[simp]
theorem stripLeadingZerosSigned_cons_neg (xs : List SignedDigit) :
    stripLeadingZerosSigned (.neg :: xs) = .neg :: xs := rfl

@[simp]
theorem stripLeadingZerosSigned_idem (x : List SignedDigit) :
    stripLeadingZerosSigned (stripLeadingZerosSigned x) = stripLeadingZerosSigned x := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

@[simp]
theorem fibValSigned_stripLeadingZerosSigned (x : List SignedDigit) :
    fibValSigned (stripLeadingZerosSigned x) = fibValSigned x := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

@[simp]
theorem negaFibVal_stripLeadingZerosSigned (x : List SignedDigit) :
    negaFibVal (stripLeadingZerosSigned x) = negaFibVal x := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [ih]

/-- Stripping leading zeros commutes with digitwise negation. -/
theorem stripLeadingZerosSigned_map_negate (x : List SignedDigit) :
    stripLeadingZerosSigned (x.map SignedDigit.negate) =
      (stripLeadingZerosSigned x).map SignedDigit.negate := by
  induction x with
  | nil => rfl
  | cons d xs ih => cases d <;> simp [SignedDigit.negate, ih]

/-- Two signed-digit strings are equivalent up to leading zeros (`same(s, t)` in `main.tex:505`). -/
@[expose]
def EqualUpToLeadingZerosSigned (x y : List SignedDigit) : Prop :=
  stripLeadingZerosSigned x = stripLeadingZerosSigned y

instance instDecidableRelEqualUpToLeadingZerosSigned :
    DecidableRel EqualUpToLeadingZerosSigned :=
  fun x y ↦ inferInstanceAs (Decidable (stripLeadingZerosSigned x = stripLeadingZerosSigned y))

theorem equalUpToLeadingZerosSigned_iff_strip_eq (x y : List SignedDigit) :
    EqualUpToLeadingZerosSigned x y ↔
      stripLeadingZerosSigned x = stripLeadingZerosSigned y := Iff.rfl

/-! ## Completeness, unambiguity, and perfection predicates -/

/-- Completeness of a binary Fibonacci numeration system for `ℕ` (`main.tex:148-150`). -/
@[expose]
def IsCompleteNat (L : Language Bool) : Prop :=
  ∀ n : ℕ, ∃ x ∈ L, fibVal x = n

/-- Unambiguity of a binary Fibonacci numeration system for `ℕ` (`main.tex:150-153`). -/
@[expose]
def IsUnambiguousNat (L : Language Bool) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, fibVal x = fibVal y → EqualUpToLeadingZeros x y

/-- A binary Fibonacci numeration system is *perfect* if it is complete and unambiguous
(`main.tex:114`). -/
@[expose]
def IsPerfectNat (L : Language Bool) : Prop :=
  IsCompleteNat L ∧ IsUnambiguousNat L

theorem isPerfectNat_iff (L : Language Bool) :
    IsPerfectNat L ↔ IsCompleteNat L ∧ IsUnambiguousNat L := Iff.rfl

/-- Completeness of a `{-1, 0, 1}` Fibonacci numeration system for `ℕ` (Section 4). -/
@[expose]
def IsSignedCompleteNat (L : Language SignedDigit) : Prop :=
  ∀ n : ℕ, ∃ x ∈ L, fibValSigned x = (n : ℤ)

/-- Unambiguity of a `{-1, 0, 1}` Fibonacci numeration system (Sections 4–5). -/
@[expose]
def IsSignedUnambiguous (L : Language SignedDigit) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, fibValSigned x = fibValSigned y → EqualUpToLeadingZerosSigned x y

/-- Perfection of a `{-1, 0, 1}` Fibonacci numeration system for `ℕ`. -/
@[expose]
def IsSignedPerfectNat (L : Language SignedDigit) : Prop :=
  IsSignedCompleteNat L ∧ IsSignedUnambiguous L

/-- Completeness of a `{-1, 0, 1}` Fibonacci numeration system for all integers `ℤ` (Section 5). -/
@[expose]
def IsSignedCompleteInt (L : Language SignedDigit) : Prop :=
  ∀ n : ℤ, ∃ x ∈ L, fibValSigned x = n

/-- Perfection of a `{-1, 0, 1}` Fibonacci numeration system for all integers `ℤ`. -/
@[expose]
def IsSignedPerfectInt (L : Language SignedDigit) : Prop :=
  IsSignedCompleteInt L ∧ IsSignedUnambiguous L

/-- Completeness of a negaFibonacci signed-digit numeration system for all integers `ℤ`. -/
@[expose]
def IsNegaFibComplete (L : Language SignedDigit) : Prop :=
  ∀ n : ℤ, ∃ x ∈ L, negaFibVal x = n

/-- Unambiguity of a negaFibonacci signed-digit numeration system for all integers `ℤ`. -/
@[expose]
def IsNegaFibUnambiguous (L : Language SignedDigit) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, negaFibVal x = negaFibVal y → EqualUpToLeadingZerosSigned x y

/-- Perfection of a negaFibonacci signed-digit numeration system for all integers `ℤ`. -/
@[expose]
def IsNegaFibPerfect (L : Language SignedDigit) : Prop :=
  IsNegaFibComplete L ∧ IsNegaFibUnambiguous L

/-! ## Zeckendorf binary words and bridge to `Mathlib.Data.Nat.Fib.Zeckendorf` -/

/-- A binary string is a valid Zeckendorf representation (allowing leading zeros) iff it contains
no occurrence of two consecutive `true` (`1`) digits (`main.tex:142-145`). -/
@[expose]
def IsZeckendorfWord : List Bool → Prop
  | [] => True
  | [_] => True
  | true :: true :: _ => False
  | true :: false :: xs => IsZeckendorfWord (false :: xs)
  | false :: xs => IsZeckendorfWord xs

instance instDecidablePredIsZeckendorfWord : DecidablePred IsZeckendorfWord := fun w ↦ by
  induction w with
  | nil => exact isTrue trivial
  | cons a xs ih =>
    cases xs with
    | nil => exact isTrue trivial
    | cons b ys =>
      cases a <;> cases b
      · exact ih
      · exact ih
      · exact ih
      · exact isFalse id

@[simp]
theorem isZeckendorfWord_nil : IsZeckendorfWord [] := trivial

@[simp]
theorem isZeckendorfWord_singleton (b : Bool) : IsZeckendorfWord [b] := trivial

@[simp]
theorem isZeckendorfWord_cons_false (xs : List Bool) :
    IsZeckendorfWord (false :: xs) ↔ IsZeckendorfWord xs := by
  cases xs <;> simp [IsZeckendorfWord]

@[simp]
theorem isZeckendorfWord_cons_true_false (xs : List Bool) :
    IsZeckendorfWord (true :: false :: xs) ↔ IsZeckendorfWord xs := by
  simp [IsZeckendorfWord]

@[simp]
theorem isZeckendorfWord_cons_true_true (xs : List Bool) :
    ¬ IsZeckendorfWord (true :: true :: xs) := by
  simp [IsZeckendorfWord]

@[simp]
theorem isZeckendorfWord_replicate_false_append (k : ℕ) (xs : List Bool) :
    IsZeckendorfWord (List.replicate k false ++ xs) ↔ IsZeckendorfWord xs := by
  induction k with
  | zero => simp
  | succ m ih => simp [List.replicate_succ, ih]

@[simp]
theorem isZeckendorfWord_stripLeadingZeros (x : List Bool) :
    IsZeckendorfWord (stripLeadingZeros x) ↔ IsZeckendorfWord x := by
  obtain ⟨k, hk⟩ := exists_replicate_false_append_strip x
  conv_rhs => rw [hk]
  simp

/-- The list of Fibonacci indices (in descending order, all `≥ 2`) where `x` has digit `1`. -/
@[expose]
def activeFibIndices : List Bool → List ℕ
  | [] => []
  | true :: xs => (xs.length + 2) :: activeFibIndices xs
  | false :: xs => activeFibIndices xs

@[simp]
theorem activeFibIndices_nil : activeFibIndices [] = [] := rfl

@[simp]
theorem activeFibIndices_cons_false (xs : List Bool) :
    activeFibIndices (false :: xs) = activeFibIndices xs := rfl

@[simp]
theorem activeFibIndices_cons_true (xs : List Bool) :
    activeFibIndices (true :: xs) = (xs.length + 2) :: activeFibIndices xs := rfl

/-- The sum of `Nat.fib` over `activeFibIndices x` equals `fibVal x`. -/
theorem sum_map_fib_activeFibIndices (x : List Bool) :
    ((activeFibIndices x).map Nat.fib).sum = fibVal x := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp [ih]

/-- Every element in `activeFibIndices x` is bounded above by `x.length + 1` and below by `2`. -/
theorem mem_activeFibIndices_bounds {x : List Bool} {i : ℕ} (hi : i ∈ activeFibIndices x) :
    2 ≤ i ∧ i ≤ x.length + 1 := by
  induction x with
  | nil => simp at hi
  | cons b xs ih =>
    cases b with
    | false =>
      have ⟨h1, h2⟩ := ih hi
      exact ⟨h1, by simp; omega⟩
    | true =>
      simp only [activeFibIndices_cons_true, List.mem_cons] at hi
      rcases hi with rfl | hmem
      · exact ⟨by omega, by simp⟩
      · have ⟨h1, h2⟩ := ih hmem
        exact ⟨h1, by simp; omega⟩

/-- Every element in `activeFibIndices x` is at most `x.length + 1` (head version). -/
theorem head?_activeFibIndices_le {x : List Bool} {a : ℕ}
    (ha : a ∈ (activeFibIndices x).head?) : a ≤ x.length + 1 :=
  (mem_activeFibIndices_bounds (List.mem_of_mem_head? ha)).2

/-- `IsZeckendorfWord x` implies `(activeFibIndices x).IsZeckendorfRep` in Mathlib's sense. -/
theorem isZeckendorfRep_activeFibIndices {x : List Bool} (hx : IsZeckendorfWord x) :
    (activeFibIndices x).IsZeckendorfRep := by
  induction x with
  | nil => exact List.IsZeckendorfRep_nil
  | cons a xs ih =>
    cases a with
    | false =>
      exact ih ((isZeckendorfWord_cons_false xs).mp hx)
    | true =>
      cases xs with
      | nil =>
        simp [activeFibIndices, List.IsZeckendorfRep]
      | cons b ys =>
        cases b with
        | true => exact False.elim hx
        | false =>
          have hys : IsZeckendorfWord ys := (isZeckendorfWord_cons_true_false ys).mp hx
          have hrep : (activeFibIndices ys).IsZeckendorfRep :=
            ih ((isZeckendorfWord_cons_false ys).mpr hys)
          simp only [activeFibIndices_cons_true, activeFibIndices_cons_false, List.length_cons,
            List.IsZeckendorfRep, List.cons_append]
          refine hrep.cons (fun c hc ↦ ?_)
          cases hact : activeFibIndices ys with
          | nil =>
            rw [hact] at hc
            simp only [List.nil_append, List.head?_cons, Option.mem_some_iff] at hc
            subst hc
            omega
          | cons d ds =>
            rw [hact] at hc
            simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at hc
            subst hc
            have hle : d ≤ ys.length + 1 := by
              have hmem : d ∈ activeFibIndices ys := by rw [hact]; simp
              exact (mem_activeFibIndices_bounds hmem).2
            omega

/-- Any binary string with `activeFibIndices x = activeFibIndices y` is equal up to leading
zeros. -/
theorem equalUpToLeadingZeros_of_activeFibIndices_eq {x y : List Bool}
    (h : activeFibIndices x = activeFibIndices y) : EqualUpToLeadingZeros x y := by
  have hstrip : ∀ w : List Bool, activeFibIndices (stripLeadingZeros w) = activeFibIndices w := by
    intro w
    induction w with
    | nil => rfl
    | cons b ws ih => cases b <;> simp [ih]
  unfold EqualUpToLeadingZeros
  have h' : activeFibIndices (stripLeadingZeros x) = activeFibIndices (stripLeadingZeros y) := by
    rw [hstrip, hstrip, h]
  have hnx := noLeadingZero_stripLeadingZeros x
  have hny := noLeadingZero_stripLeadingZeros y
  generalize stripLeadingZeros x = u at h' hnx
  generalize stripLeadingZeros y = v at h' hny
  have hlen : u.length = v.length := by
    rcases (noLeadingZero_iff_nil_or_cons_true u).mp hnx with rfl | ⟨u', rfl⟩ <;>
      rcases (noLeadingZero_iff_nil_or_cons_true v).mp hny with rfl | ⟨v', rfl⟩
    · rfl
    · simp at h'
    · simp at h'
    · simp only [activeFibIndices_cons_true, List.cons.injEq] at h'
      simp only [List.length_cons]
      omega
  clear hnx hny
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
      · congr 1
        exact ih (v := vs) h' hlen'
      · exfalso
        have hmem : vs.length + 2 ∈ activeFibIndices us := by
          rw [activeFibIndices_cons_false, activeFibIndices_cons_true] at h'
          rw [h']
          simp
        have hle := (mem_activeFibIndices_bounds hmem).2
        omega
      · exfalso
        have hmem : us.length + 2 ∈ activeFibIndices vs := by
          rw [activeFibIndices_cons_true, activeFibIndices_cons_false] at h'
          rw [← h']
          simp
        have hle := (mem_activeFibIndices_bounds hmem).2
        omega
      · simp only [activeFibIndices_cons_true, List.cons.injEq] at h'
        congr 1
        exact ih (v := vs) h'.2 hlen'

local instance instIsTransGap : IsTrans ℕ (fun a b ↦ b + 2 ≤ a) where
  trans _ _ _ hba hcb := by omega

/-- Canonical leading-zero-free binary Zeckendorf word `(n)_F` of a natural number `n`,
constructed directly from Mathlib's `Nat.zeckendorf n`. -/
@[expose]
def zeckendorfWord (n : ℕ) : List Bool :=
  match Nat.zeckendorf n with
  | [] => []
  | a :: l => (List.range (a - 1)).map (fun i ↦ decide ((a - i) ∈ a :: l))

@[simp]
theorem zeckendorfWord_zero : zeckendorfWord 0 = [] := by
  simp [zeckendorfWord]

private theorem activeFibIndices_range_aux (l : List ℕ) :
    ∀ (m : ℕ), (∀ x ∈ l, 2 ≤ x ∧ x ≤ m + 1) → l.Pairwise (· > ·) →
      activeFibIndices ((List.range m).map (fun i ↦ decide ((m + 1 - i) ∈ l))) = l := by
  intro m
  induction m generalizing l with
  | zero =>
    intro hbd _
    cases l with
    | nil => rfl
    | cons a as =>
      have ⟨h1, h2⟩ := hbd a (by simp)
      omega
  | succ k ih =>
    intro hbd hpw
    have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
      rw [List.range_succ_eq_map]
    rw [hrange, List.map_cons, List.map_map]
    simp only [Nat.sub_zero]
    have hsimp :
        (List.range k).map ((fun i ↦ decide (k + 1 + 1 - i ∈ l)) ∘ (· + 1)) =
        (List.range k).map (fun i ↦ decide (k + 1 - i ∈ l)) := by
      congr 1
      ext i
      simp only [Function.comp_apply]
      have : k + 1 + 1 - (i + 1) = k + 1 - i := by omega
      rw [this]
    rw [hsimp]
    by_cases hmem : k + 2 ∈ l
    · cases l with
      | nil => simp at hmem
      | cons a as =>
        have ha_eq : a = k + 2 := by
          simp only [List.mem_cons] at hmem
          rcases hmem with h | h
          · exact h.symm
          · have hgt : a > k + 2 := (List.pairwise_cons.mp hpw).1 (k + 2) h
            have hle := (hbd a (by simp)).2
            omega
        subst ha_eq
        have htail_eq :
            (List.range k).map (fun i ↦ decide (k + 1 - i ∈ (k + 2) :: as)) =
            (List.range k).map (fun i ↦ decide (k + 1 - i ∈ as)) := by
          congr 1
          ext i
          simp only [List.mem_cons]
          have hne : k + 1 - i ≠ k + 2 := by omega
          simp [hne]
        have hcond : decide (k + 1 + 1 ∈ (k + 2) :: as) = true := by simp
        rw [hcond, htail_eq, activeFibIndices_cons_true, List.length_map, List.length_range]
        congr 1
        refine ih as (fun x hx ↦ ?_) (List.pairwise_cons.mp hpw).2
        have hgt : k + 2 > x := (List.pairwise_cons.mp hpw).1 x hx
        have hge := (hbd x (by simp [hx])).1
        exact ⟨hge, by omega⟩
    · have hcond : decide (k + 1 + 1 ∈ l) = false := by
        simp [hmem]
      rw [hcond, activeFibIndices_cons_false]
      refine ih l (fun x hx ↦ ?_) hpw
      have ⟨h1, h2⟩ := hbd x hx
      have hne : x ≠ k + 2 := fun heq ↦ hmem (heq ▸ hx)
      exact ⟨h1, by omega⟩

private theorem isZeckendorfWord_of_rep_aux :
    ∀ (m : ℕ) (l : List ℕ), l.IsZeckendorfRep → (∀ x ∈ l, x ≤ m + 1) →
      IsZeckendorfWord ((List.range m).map (fun i ↦ decide ((m + 1 - i) ∈ l))) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro l hrep hle
    cases m with
    | zero => simp
    | succ k =>
      have hrange : List.range (k + 1) = 0 :: (List.range k).map (· + 1) := by
        rw [List.range_succ_eq_map]
      rw [hrange, List.map_cons, List.map_map]
      simp only [Nat.sub_zero]
      have hsimp :
          (List.range k).map ((fun i ↦ decide (k + 1 + 1 - i ∈ l)) ∘ (· + 1)) =
          (List.range k).map (fun i ↦ decide (k + 1 - i ∈ l)) := by
        congr 1; ext i; simp only [Function.comp_apply]
        have : k + 1 + 1 - (i + 1) = k + 1 - i := by omega
        rw [this]
      rw [hsimp]
      by_cases hmem : k + 2 ∈ l
      · have hcond : decide (k + 1 + 1 ∈ l) = true := by simp [hmem]
        rw [hcond]
        cases k with
        | zero => simp
        | succ k' =>
          have hrange' : List.range (k' + 1) = 0 :: (List.range k').map (· + 1) := by
            rw [List.range_succ_eq_map]
          rw [hrange', List.map_cons, List.map_map]
          simp only [Nat.sub_zero]
          have hsimp' :
              (List.range k').map ((fun i ↦ decide (k' + 1 + 1 - i ∈ l)) ∘ (· + 1)) =
              (List.range k').map (fun i ↦ decide (k' + 1 - i ∈ l)) := by
            congr 1; ext i; simp only [Function.comp_apply]
            have : k' + 1 + 1 - (i + 1) = k' + 1 - i := by omega
            rw [this]
          rw [hsimp']
          have hnotmem2 : k' + 2 ∉ l := by
            intro hmem2
            have hpw : (l ++ [0]).Pairwise (fun a b ↦ b + 2 ≤ a) :=
              List.isChain_iff_pairwise.mp hrep
            have hpwl : l.Pairwise (fun a b ↦ b + 2 ≤ a) :=
              (List.pairwise_append.mp hpw).1
            have hdiff : ∀ {xs : List ℕ}, xs.Pairwise (fun a b ↦ b + 2 ≤ a) →
                ∀ u ∈ xs, ∀ v ∈ xs, u = v ∨ v + 2 ≤ u ∨ u + 2 ≤ v := by
              intro xs hpx
              induction xs with
              | nil => intro u hu; simp at hu
              | cons z zs ihz =>
                rw [List.pairwise_cons] at hpx
                intro u hu v hv
                simp only [List.mem_cons] at hu hv
                rcases hu with rfl | hu <;> rcases hv with rfl | hv
                · exact .inl rfl
                · exact .inr (.inl (hpx.1 v hv))
                · exact .inr (.inr (hpx.1 u hu))
                · exact ihz hpx.2 u hu v hv
            rcases hdiff hpwl (k' + 3) hmem (k' + 2) hmem2 with h | h | h <;> omega
          have hcond2 : decide (k' + 1 + 1 ∈ l) = false := by simp [hnotmem2]
          rw [hcond2, isZeckendorfWord_cons_true_false]
          cases l with
          | nil => simp at hmem
          | cons a as =>
            have hpw : ((a :: as) ++ [0]).Pairwise (fun x y ↦ y + 2 ≤ x) :=
              List.isChain_iff_pairwise.mp hrep
            have hpw' := List.pairwise_cons.mp (by simpa only [List.cons_append] using hpw)
            have ha_eq : a = k' + 3 := by
              simp only [List.mem_cons] at hmem
              rcases hmem with h | h
              · exact h.symm
              · have hge := hpw'.1 (k' + 3) (by simp [h])
                have hlea := hle a (by simp)
                omega
            subst ha_eq
            have htail_eq :
                (List.range k').map (fun i ↦ decide (k' + 1 - i ∈ (k' + 3) :: as)) =
                (List.range k').map (fun i ↦ decide (k' + 1 - i ∈ as)) := by
              congr 1; ext i; simp only [List.mem_cons]
              have hne : k' + 1 - i ≠ k' + 3 := by omega
              simp [hne]
            rw [htail_eq]
            have hrep_as : as.IsZeckendorfRep :=
              List.isChain_iff_pairwise.mpr hpw'.2
            refine ih k' (by omega) as hrep_as (fun x hx ↦ ?_)
            have hge := hpw'.1 x (by simp [hx])
            omega
      · have hcond : decide (k + 1 + 1 ∈ l) = false := by simp [hmem]
        rw [hcond, isZeckendorfWord_cons_false]
        refine ih k (by omega) l hrep (fun x hx ↦ ?_)
        have hxle := hle x hx
        have hne : x ≠ k + 2 := fun heq ↦ hmem (heq ▸ hx)
        omega

private theorem zeckendorf_cons_props {n a : ℕ} {l : List ℕ} (h : Nat.zeckendorf n = a :: l) :
    2 ≤ a ∧ (a :: l).IsZeckendorfRep ∧ (a :: l).Pairwise (· > ·) ∧
      ∀ x ∈ a :: l, 2 ≤ x ∧ x ≤ a := by
  have hrep : (a :: l).IsZeckendorfRep := h ▸ Nat.isZeckendorfRep_zeckendorf n
  have hpw : ((a :: l) ++ [0]).Pairwise (fun x y ↦ y + 2 ≤ x) :=
    List.isChain_iff_pairwise.mp hrep
  have ha_ge2 : 2 ≤ a := by
    have := (List.pairwise_cons.mp (by simpa only [List.cons_append] using hpw)).1 0 (by simp)
    omega
  have hpw_gt : (a :: l).Pairwise (· > ·) :=
    ((List.pairwise_append.mp hpw).1).imp (fun hxy ↦ by omega)
  refine ⟨ha_ge2, hrep, hpw_gt, fun x hx ↦ ⟨?_, ?_⟩⟩
  · have h0 := (List.pairwise_append.mp hpw).2.2 x hx 0 (by simp)
    omega
  · simp only [List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have := (List.pairwise_cons.mp hpw_gt).1 x hx
      omega

/-- The active Fibonacci indices of `zeckendorfWord n` are precisely `Nat.zeckendorf n`. -/
theorem activeFibIndices_zeckendorfWord (n : ℕ) :
    activeFibIndices (zeckendorfWord n) = Nat.zeckendorf n := by
  unfold zeckendorfWord
  cases h : Nat.zeckendorf n with
  | nil => rfl
  | cons a l =>
    obtain ⟨ha_ge2, _, hpw_gt, hbd⟩ := zeckendorf_cons_props h
    have hbd' : ∀ x ∈ a :: l, 2 ≤ x ∧ x ≤ (a - 1) + 1 := fun x hx ↦ by
      have ⟨h1, h2⟩ := hbd x hx; exact ⟨h1, by omega⟩
    have hsub : ∀ i, a - 1 + 1 - i = a - i := fun i ↦ by omega
    simpa only [hsub] using activeFibIndices_range_aux (a :: l) (a - 1) hbd' hpw_gt

/-- The Fibonacci value of `zeckendorfWord n` is `n`. -/
@[simp]
theorem fibVal_zeckendorfWord (n : ℕ) : fibVal (zeckendorfWord n) = n := by
  rw [← sum_map_fib_activeFibIndices, activeFibIndices_zeckendorfWord, Nat.sum_zeckendorf_fib]

/-- `zeckendorfWord n` is always a valid Zeckendorf word (contains no `11`). -/
theorem isZeckendorfWord_zeckendorfWord (n : ℕ) : IsZeckendorfWord (zeckendorfWord n) := by
  unfold zeckendorfWord
  cases h : Nat.zeckendorf n with
  | nil => exact isZeckendorfWord_nil
  | cons a l =>
    obtain ⟨ha_ge2, hrep, _, hbd⟩ := zeckendorf_cons_props h
    have hle : ∀ x ∈ a :: l, x ≤ (a - 1) + 1 := fun x hx ↦ by
      have h2 := (hbd x hx).2; omega
    have hsub : ∀ i, a - 1 + 1 - i = a - i := fun i ↦ by omega
    simpa only [hsub] using isZeckendorfWord_of_rep_aux (a - 1) (a :: l) hrep hle

/-- `zeckendorfWord n` has no leading zeros. -/
theorem noLeadingZero_zeckendorfWord (n : ℕ) : NoLeadingZero (zeckendorfWord n) := by
  unfold zeckendorfWord
  cases h : Nat.zeckendorf n with
  | nil => exact noLeadingZero_nil
  | cons a l =>
    obtain ⟨ha_ge2, _, _, _⟩ := zeckendorf_cons_props h
    obtain ⟨k, hk⟩ : ∃ k, a - 1 = k + 1 := ⟨a - 2, by omega⟩
    dsimp only
    rw [hk, List.range_succ_eq_map, List.map_cons]
    simp [NoLeadingZero]

/-- Any valid Zeckendorf word representing `n` is equal up to leading zeros to
`zeckendorfWord n`. -/
theorem equalUpToLeadingZeros_zeckendorfWord {w : List Bool} (hw : IsZeckendorfWord w) :
    EqualUpToLeadingZeros w (zeckendorfWord (fibVal w)) := by
  apply equalUpToLeadingZeros_of_activeFibIndices_eq
  rw [activeFibIndices_zeckendorfWord, ← sum_map_fib_activeFibIndices]
  exact (Nat.zeckendorf_sum_fib (isZeckendorfRep_activeFibIndices hw)).symm

/-- Zeckendorf words form a complete and unambiguous (perfect) Fibonacci numeration system
for `ℕ` (`main.tex:116-145`). -/
theorem isPerfectNat_zeckendorf : IsPerfectNat {w : List Bool | IsZeckendorfWord w} := by
  refine ⟨fun n ↦ ⟨zeckendorfWord n, isZeckendorfWord_zeckendorfWord n, fibVal_zeckendorfWord n⟩,
    fun x hx y hy hxy ↦ ?_⟩
  have h1 := equalUpToLeadingZeros_zeckendorfWord hx
  have h2 := equalUpToLeadingZeros_zeckendorfWord hy
  rw [hxy] at h1
  exact equalUpToLeadingZeros_trans h1 (equalUpToLeadingZeros_symm h2)

/-- Strict upper bound for any Zeckendorf word of length `t`: `[w]_F < F_{t+2}`. -/
theorem fibVal_lt_fib_of_isZeckendorfWord {w : List Bool} (hw : IsZeckendorfWord w) :
    fibVal w < Nat.fib (w.length + 2) := by
  rw [← sum_map_fib_activeFibIndices]
  apply List.IsZeckendorfRep.sum_fib_lt (isZeckendorfRep_activeFibIndices hw)
  intro a ha
  cases hact : activeFibIndices w with
  | nil =>
    rw [hact] at ha
    simp only [List.nil_append, List.head?_cons, Option.mem_some_iff] at ha
    omega
  | cons d ds =>
    rw [hact] at ha
    simp only [List.cons_append, List.head?_cons, Option.mem_some_iff] at ha
    subst ha
    have hle : d ≤ w.length + 1 := (mem_activeFibIndices_bounds (by rw [hact]; simp)).2
    omega

/-- Length of `zeckendorfWord n` for `n > 0` equals `Nat.greatestFib n - 1`. -/
theorem length_zeckendorfWord_of_pos {n : ℕ} (hn : 0 < n) :
    (zeckendorfWord n).length = Nat.greatestFib n - 1 := by
  unfold zeckendorfWord
  rw [Nat.zeckendorf_of_pos hn]
  simp

/-- Equal-length valid Zeckendorf words are ordered by `fibVal` exactly as by lexicographic
order `List.Lex (· < ·)`. -/
theorem fibVal_lt_iff_lex_of_isZeckendorfWord :
    ∀ {u v : List Bool}, u.length = v.length → IsZeckendorfWord u → IsZeckendorfWord v →
      (fibVal u < fibVal v ↔ List.Lex (· < ·) u v)
  | [], [], _, _, _ => by simp
  | a :: us, b :: vs, hlen, hu, hv => by
    have hlen' : us.length = vs.length := Nat.succ.inj hlen
    have hus : IsZeckendorfWord us := by
      cases a with
      | false => exact (isZeckendorfWord_cons_false us).mp hu
      | true =>
        cases us with
        | nil => trivial
        | cons c cs =>
          cases c with
          | true => exact False.elim hu
          | false =>
            exact (isZeckendorfWord_cons_false cs).mpr
              ((isZeckendorfWord_cons_true_false cs).mp hu)
    have hvs : IsZeckendorfWord vs := by
      cases b with
      | false => exact (isZeckendorfWord_cons_false vs).mp hv
      | true =>
        cases vs with
        | nil => trivial
        | cons c cs =>
          cases c with
          | true => exact False.elim hv
          | false =>
            exact (isZeckendorfWord_cons_false cs).mpr
              ((isZeckendorfWord_cons_true_false cs).mp hv)
    cases a <;> cases b
    · simp only [fibVal_cons_false]
      rw [fibVal_lt_iff_lex_of_isZeckendorfWord hlen' hus hvs]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hr => exact False.elim ((lt_irrefl false) hr)
        | cons h' => exact h'
    · simp only [fibVal_cons_false, fibVal_cons_true]
      have hlt : fibVal us < Nat.fib (us.length + 2) := fibVal_lt_fib_of_isZeckendorfWord hus
      rw [hlen'] at hlt
      exact ⟨fun _ ↦ List.Lex.rel (by decide), fun _ ↦ by omega⟩
    · simp only [fibVal_cons_true, fibVal_cons_false]
      have hlt : fibVal vs < Nat.fib (vs.length + 2) := fibVal_lt_fib_of_isZeckendorfWord hvs
      rw [← hlen'] at hlt
      constructor
      · intro h; omega
      · intro h; cases h with
        | rel hr => exact False.elim ((show ¬(true < false) from by decide) hr)
    · simp only [fibVal_cons_true, hlen', Nat.add_lt_add_iff_left]
      rw [fibVal_lt_iff_lex_of_isZeckendorfWord hlen' hus hvs]
      constructor
      · exact List.Lex.cons
      · intro h; cases h with
        | rel hr => exact False.elim ((lt_irrefl true) hr)
        | cons h' => exact h'

end Papers.arxiv_2309_02765
