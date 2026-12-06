module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis H. Gallardo, Olivier Rahavandrainy,
   "On Collatz Conjecture for binary polynomials", arXiv:2308.01181,
   https://arxiv.org/abs/2308.01181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.Ring.Equiv
public import Mathlib.Algebra.Ring.Parity

import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Ring

/-!
# Collatz Transformations for Binary Polynomials: Foundations

This module formalizes the foundational objects and basic properties from Gallardo and
Rahavandrainy's paper *On Collatz Conjecture for binary polynomials* (`arXiv:2308.01181`),
under standard Lean axioms.

## Main declarations

* `M`: the binary polynomial `X ^ 2 + X + 1` in `(ZMod 2)[X]`, together with basic characteristic-2
  arithmetic helpers (`zmod_two_eq_zero_or_one`, `zmod_two_ne_zero_iff`, `char_two_add_self`,
  `neg_eq_self`, `sub_eq_add`, `add_pow_two_pow`, `add_pow_two`, `one_add_pow_two_pow`,
  `geom_mul_one_add`, `one_add_mul_geom`, `monic_X_add_one`, `natDegree_X_add_one`).
* `IsOddPoly`, `IsEvenPoly`: parity predicates on `(ZMod 2)[X]` defined by evaluations at `0` and
  `1`, proved equivalent to non-divisibility by `X` and `X + 1`, coprimality with `X * (X + 1)`,
  unit gcd with `X * (X + 1)`, and absence of degree-`1` divisors.
* `valX`, `valXAddOne`, `oddPart`: the valuations at `X` and `X + 1` and the odd part of a binary
  polynomial, with unique factorization `S = X ^ valX S * (X + 1) ^ valXAddOne S * oddPart S`
  and the degree identity `natDegree_eq_valX_add_valXAddOne_add_natDegree_oddPart`.
* `collatzOddStep`, `collatzOddSeq`, `collatzEvenSeq`, `collatzSeq`, `collatzValX`,
  `collatzValXAddOne`, `collatzDeg`: the Collatz sequences for binary polynomials, positivity of
  subsequent valuations, and monotonicity/degree relations.
* `shiftOne`, `shiftOneRingEquiv`: the shift automorphism `S ↦ S(X + 1)` and its equivariance
  with valuations, `oddPart`, and the Collatz sequences.

## Source correspondence

* Section 1 (`main.tex`, lines 62--77): odd/even polynomials,
  `M = x^2 + x + 1`, valuations `val_x`, `val_{x+1}`, and sequences `A_n`, `a_{2k}`, `b_{2k}`.
* Section 2, Lemma `lesakbk` (`main.tex`, lines 119--123): `collatzValX_succ_pos` and
  `collatzValXAddOne_succ_pos`.
* Section 2, Lemma `lesdkellk` (`main.tex`, lines 124--125): `collatzDeg_odd_antitone`,
  `collatzDeg_odd_le_natDegree`, `collatzDeg_even_eq_add_two`, and `collatzDeg_even_eq_add_vals`.
* Section 3.11, Remark `remarques` part 1 (`main.tex`, lines 534--538): `shiftOne` and
  `collatzSeq_shiftOne`.
-/

public section

namespace Papers.arxiv_2308_01181

open Polynomial

/-- Prime fact instance for `2` over `ℕ`, used throughout `(ZMod 2)[X]` computations. -/
scoped instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

section CharTwoAndM

/-! ### Characteristic-2 helpers and the polynomial `M = X ^ 2 + X + 1` -/

/-- Every element of `ZMod 2` equals `0` or `1`. -/
theorem zmod_two_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 :=
  match x with
  | ⟨0, _⟩ => Or.inl rfl
  | ⟨1, _⟩ => Or.inr rfl

/-- An element of `ZMod 2` is nonzero if and only if it equals `1`. -/
theorem zmod_two_ne_zero_iff (x : ZMod 2) : x ≠ 0 ↔ x = 1 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> simp

private theorem zmod_two_ne_one_iff (x : ZMod 2) : x ≠ 1 ↔ x = 0 := by
  rcases zmod_two_eq_zero_or_one x with rfl | rfl <;> simp

private theorem zmod_two_mul_eq_one_iff (a b : ZMod 2) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases zmod_two_eq_zero_or_one a with rfl | rfl <;>
    rcases zmod_two_eq_zero_or_one b with rfl | rfl <;> simp

private theorem zmod_two_one_add_one : (1 : ZMod 2) + 1 = 0 := by decide

/-- A binary polynomial adds to `0` with itself in `(ZMod 2)[X]`. -/
theorem char_two_add_self (S : (ZMod 2)[X]) : S + S = 0 :=
  CharTwo.add_self_eq_zero S

/-- Negation is the identity on `(ZMod 2)[X]`. -/
theorem neg_eq_self (S : (ZMod 2)[X]) : -S = S :=
  CharTwo.neg_eq S

/-- Subtraction agrees with addition on `(ZMod 2)[X]`. -/
theorem sub_eq_add (S T : (ZMod 2)[X]) : S - T = S + T :=
  CharTwo.sub_eq_add S T

/-- The Frobenius identity `(S + T) ^ 2 ^ n = S ^ 2 ^ n + T ^ 2 ^ n` in `(ZMod 2)[X]`. -/
theorem add_pow_two_pow (S T : (ZMod 2)[X]) (n : ℕ) :
    (S + T) ^ 2 ^ n = S ^ 2 ^ n + T ^ 2 ^ n :=
  add_pow_char_pow S T 2 n

/-- Squaring distributes over addition in `(ZMod 2)[X]`. -/
theorem add_pow_two (S T : (ZMod 2)[X]) : (S + T) ^ 2 = S ^ 2 + T ^ 2 := by
  simpa using add_pow_two_pow S T 1

/-- Special case of Frobenius: `(1 + S) ^ 2 ^ n = 1 + S ^ 2 ^ n` in `(ZMod 2)[X]`. -/
theorem one_add_pow_two_pow (S : (ZMod 2)[X]) (n : ℕ) : (1 + S) ^ 2 ^ n = 1 + S ^ 2 ^ n := by
  rw [add_pow_two_pow, one_pow]

/-- Geometric sum identity in `(ZMod 2)[X]`: `(∑ i < n, S ^ i) * (1 + S) = 1 + S ^ n`. -/
theorem geom_mul_one_add (S : (ZMod 2)[X]) (n : ℕ) :
    (∑ i ∈ Finset.range n, S ^ i) * (1 + S) = 1 + S ^ n := by
  have h := geom_sum_mul_neg S n
  rwa [sub_eq_add, sub_eq_add] at h

/-- Left-multiplied geometric sum identity in `(ZMod 2)[X]`. -/
theorem one_add_mul_geom (S : (ZMod 2)[X]) (n : ℕ) :
    (1 + S) * ∑ i ∈ Finset.range n, S ^ i = 1 + S ^ n := by
  rw [mul_comm, geom_mul_one_add]

private theorem X_sub_one : (X - 1 : (ZMod 2)[X]) = X + 1 :=
  sub_eq_add X 1

private theorem isUnit_iff_eq_one (S : (ZMod 2)[X]) : IsUnit S ↔ S = 1 := by
  refine ⟨fun h => ?_, ?_⟩
  · obtain ⟨a, ha, rfl⟩ := Polynomial.isUnit_iff.mp h
    rcases zmod_two_eq_zero_or_one a with rfl | rfl
    · exact absurd ha not_isUnit_zero
    · simp
  · rintro rfl
    exact isUnit_one

/-- The polynomial `X + 1` in `(ZMod 2)[X]` is monic. -/
theorem monic_X_add_one : (X + 1 : (ZMod 2)[X]).Monic := by
  simpa only [C_1] using monic_X_add_C (1 : ZMod 2)

private theorem X_add_one_ne_zero : (X + 1 : (ZMod 2)[X]) ≠ 0 :=
  monic_X_add_one.ne_zero

/-- The degree of `X + 1` in `(ZMod 2)[X]` is `1`. -/
theorem natDegree_X_add_one : (X + 1 : (ZMod 2)[X]).natDegree = 1 := by
  simpa only [C_1] using natDegree_X_add_C (1 : ZMod 2)

private theorem isCoprime_X_X_add_one : IsCoprime (X : (ZMod 2)[X]) (X + 1) :=
  ⟨1, 1, by
    rw [one_mul, one_mul, ← add_assoc, char_two_add_self, zero_add]⟩

/-- The distinguished irreducible quadratic binary polynomial `M = X ^ 2 + X + 1`. -/
noncomputable def M : (ZMod 2)[X] :=
  X ^ 2 + X + 1

/-- Definitional unfolding lemma for `M`. -/
theorem M_def : M = X ^ 2 + X + 1 := by
  rfl

private theorem degree_X_add_one_lt_X_sq :
    (X + 1 : (ZMod 2)[X]).degree < (X ^ 2 : (ZMod 2)[X]).degree := by
  have h1 : (X + 1 : (ZMod 2)[X]).degree = 1 := by
    simpa only [C_1] using degree_X_add_C (1 : ZMod 2)
  have h2 : (X ^ 2 : (ZMod 2)[X]).degree = 2 := by simp
  rw [h1, h2]
  decide

/-- `M` is monic. -/
theorem monic_M : M.Monic := by
  rw [M_def, add_assoc]
  exact (monic_X_pow 2).add_of_left degree_X_add_one_lt_X_sq

/-- `M` is nonzero. -/
theorem M_ne_zero : M ≠ 0 :=
  monic_M.ne_zero

/-- The degree of `M` as a `WithBot ℕ` is `2`. -/
theorem degree_M : M.degree = 2 := by
  rw [M_def, add_assoc, degree_add_eq_left_of_degree_lt degree_X_add_one_lt_X_sq]
  simp

/-- The natural degree of `M` is `2`. -/
theorem natDegree_M : M.natDegree = 2 :=
  natDegree_eq_of_degree_eq_some degree_M

/-- Evaluating `M` at `0` gives `1`. -/
@[simp, grind =]
theorem eval_zero_M : M.eval 0 = 1 := by
  simp [M_def]

/-- Evaluating `M` at `1` gives `1`. -/
@[simp, grind =]
theorem eval_one_M : M.eval 1 = 1 := by
  simp only [M_def, eval_add, eval_pow, eval_X, eval_one]
  decide

/-- Identity `1 + M = X * (X + 1)` in `(ZMod 2)[X]`. -/
theorem one_add_M : 1 + M = X * (X + 1) := by
  rw [M_def]
  have h2 : (1 : (ZMod 2)[X]) + 1 = 0 := char_two_add_self 1
  calc
    1 + (X ^ 2 + X + 1) = X ^ 2 + X + (1 + 1) := by ring
    _ = X ^ 2 + X := by rw [h2, add_zero]
    _ = X * (X + 1) := by ring

/-- Identity `M + 1 = X * (X + 1)` in `(ZMod 2)[X]`. -/
theorem M_add_one : M + 1 = X * (X + 1) := by
  rw [add_comm, one_add_M]

/-- Identity `M + 1 = X ^ 2 + X` in `(ZMod 2)[X]`. -/
theorem M_add_one_eq_X_sq_add_X : M + 1 = X ^ 2 + X := by
  rw [M_add_one]
  ring

/-- Identity `1 + M = X ^ 2 + X` in `(ZMod 2)[X]`. -/
theorem one_add_M_eq_X_sq_add_X : 1 + M = X ^ 2 + X := by
  rw [add_comm, M_add_one_eq_X_sq_add_X]

/-- `1 + M` is monic. -/
theorem monic_one_add_M : (1 + M).Monic := by
  rw [one_add_M]
  exact monic_X.mul monic_X_add_one

/-- `1 + M` is nonzero. -/
theorem one_add_M_ne_zero : 1 + M ≠ 0 :=
  monic_one_add_M.ne_zero

/-- `M + 1` is nonzero. -/
theorem M_add_one_ne_zero : M + 1 ≠ 0 := by
  rw [add_comm]
  exact one_add_M_ne_zero

/-- The natural degree of `1 + M` is `2`. -/
theorem natDegree_one_add_M : (1 + M).natDegree = 2 := by
  rw [one_add_M, monic_X.natDegree_mul' X_add_one_ne_zero, natDegree_X, natDegree_X_add_one]

end CharTwoAndM

section Parity

/-! ### Odd and even binary polynomials -/

/-- A binary polynomial `S` is odd if `S(0) = 1` and `S(1) = 1`. -/
def IsOddPoly (S : (ZMod 2)[X]) : Prop :=
  S.eval 0 = 1 ∧ S.eval 1 = 1

/-- A binary polynomial `S` is even if it is not odd. -/
def IsEvenPoly (S : (ZMod 2)[X]) : Prop :=
  ¬IsOddPoly S

/-- Definitional characterization of `IsOddPoly`. -/
theorem isOddPoly_def (S : (ZMod 2)[X]) : IsOddPoly S ↔ S.eval 0 = 1 ∧ S.eval 1 = 1 :=
  Iff.rfl

/-- Definitional characterization of `IsEvenPoly`. -/
theorem isEvenPoly_def (S : (ZMod 2)[X]) : IsEvenPoly S ↔ ¬IsOddPoly S :=
  Iff.rfl

/-- Negation of `IsOddPoly` is `IsEvenPoly`. -/
@[simp, grind =]
theorem not_isOddPoly_iff (S : (ZMod 2)[X]) : ¬IsOddPoly S ↔ IsEvenPoly S :=
  Iff.rfl

/-- Negation of `IsEvenPoly` is `IsOddPoly`. -/
@[simp, grind =]
theorem not_isEvenPoly_iff (S : (ZMod 2)[X]) : ¬IsEvenPoly S ↔ IsOddPoly S :=
  not_not

/-- An odd binary polynomial is nonzero. -/
theorem IsOddPoly.ne_zero {S : (ZMod 2)[X]} (h : IsOddPoly S) : S ≠ 0 := by
  rintro rfl
  have h0 : (0 : ZMod 2) = 1 := by simpa using h.1
  exact zero_ne_one h0

/-- An odd binary polynomial evaluates to `1` at `0`. -/
theorem IsOddPoly.eval_zero {S : (ZMod 2)[X]} (h : IsOddPoly S) : S.eval 0 = 1 :=
  h.1

/-- An odd binary polynomial evaluates to `1` at `1`. -/
theorem IsOddPoly.eval_one {S : (ZMod 2)[X]} (h : IsOddPoly S) : S.eval 1 = 1 :=
  h.2

/-- A binary polynomial is even if and only if it vanishes at `0` or `1`. -/
theorem isEvenPoly_iff (S : (ZMod 2)[X]) : IsEvenPoly S ↔ S.eval 0 = 0 ∨ S.eval 1 = 0 := by
  rw [isEvenPoly_def, isOddPoly_def, not_and_or, ← zmod_two_ne_one_iff, ← zmod_two_ne_one_iff]

/-- `S` is odd if and only if neither `0` nor `1` is a root of `S`. -/
theorem isOddPoly_iff_eval_ne_zero (S : (ZMod 2)[X]) :
    IsOddPoly S ↔ S.eval 0 ≠ 0 ∧ S.eval 1 ≠ 0 := by
  simp only [isOddPoly_def, zmod_two_ne_zero_iff]

/-- `S` is odd if and only if neither `X` nor `X + 1` divides `S`. -/
theorem isOddPoly_iff_not_dvd (S : (ZMod 2)[X]) : IsOddPoly S ↔ ¬X ∣ S ∧ ¬(X + 1) ∣ S := by
  rw [isOddPoly_iff_eval_ne_zero]
  have hx : X ∣ S ↔ S.eval 0 = 0 := by
    simpa using (dvd_iff_isRoot (p := S) (a := (0 : ZMod 2)))
  have hx1 : X + 1 ∣ S ↔ S.eval 1 = 0 := by
    rw [← X_sub_one, ← C_1]
    exact dvd_iff_isRoot
  rw [hx, hx1]

/-- `S` is odd if and only if `S` is coprime to `X * (X + 1)`. -/
theorem isOddPoly_iff_isCoprime (S : (ZMod 2)[X]) :
    IsOddPoly S ↔ IsCoprime S (X * (X + 1)) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [isOddPoly_iff_not_dvd] at h
    have hxIrr : Irreducible (X : (ZMod 2)[X]) :=
      irreducible_of_degree_eq_one degree_X
    have hx1Irr : Irreducible (X + 1 : (ZMod 2)[X]) :=
      irreducible_of_degree_eq_one (by simpa [C_1] using degree_X_add_C (1 : ZMod 2))
    have hcx : IsCoprime S X :=
      (EuclideanDomain.dvd_or_coprime X S hxIrr).resolve_left h.1 |>.symm
    have hcx1 : IsCoprime S (X + 1) :=
      (EuclideanDomain.dvd_or_coprime (X + 1) S hx1Irr).resolve_left h.2 |>.symm
    exact hcx.mul_right hcx1
  · obtain ⟨a, b, hab⟩ := h
    rw [isOddPoly_iff_eval_ne_zero]
    constructor
    · intro h0
      have hev := congr_arg (Polynomial.eval (0 : ZMod 2)) hab
      simp [h0] at hev
    · intro h1
      have hev := congr_arg (Polynomial.eval (1 : ZMod 2)) hab
      simp [h1, zmod_two_one_add_one] at hev

/-- `S` is odd if and only if `EuclideanDomain.gcd S (X * (X + 1)) = 1`. -/
theorem isOddPoly_iff_gcd_eq_one (S : (ZMod 2)[X]) :
    IsOddPoly S ↔ EuclideanDomain.gcd S (X * (X + 1)) = 1 := by
  rw [isOddPoly_iff_isCoprime, ← EuclideanDomain.gcd_isUnit_iff, isUnit_iff_eq_one]

/-- `S` is odd if and only if `S` has no divisor of degree `1`. -/
theorem isOddPoly_iff_no_linear_dvd (S : (ZMod 2)[X]) :
    IsOddPoly S ↔ ∀ L : (ZMod 2)[X], L.natDegree = 1 → ¬L ∣ S := by
  rw [isOddPoly_iff_not_dvd]
  refine ⟨fun h L hL hd => ?_, fun h => ?_⟩
  · obtain ⟨a, ha, b, rfl⟩ := Polynomial.natDegree_eq_one.mp hL
    have ha1 : a = 1 := (zmod_two_ne_zero_iff a).mp ha
    subst ha1
    rcases zmod_two_eq_zero_or_one b with rfl | rfl
    · apply h.1
      simpa using hd
    · apply h.2
      simpa using hd
  · exact ⟨h X natDegree_X, h (X + 1) natDegree_X_add_one⟩

/-- `1` is odd. -/
@[simp]
theorem isOddPoly_one : IsOddPoly 1 := by
  simp [isOddPoly_def]

/-- `M` is odd. -/
@[simp]
theorem isOddPoly_M : IsOddPoly M := by
  simp [isOddPoly_def]

/-- `0` is even. -/
@[simp]
theorem isEvenPoly_zero : IsEvenPoly 0 := by
  simp [isEvenPoly_def, isOddPoly_def]

/-- `X` is even. -/
@[simp]
theorem isEvenPoly_X : IsEvenPoly X := by
  simp [isEvenPoly_def, isOddPoly_def]

/-- `X + 1` is even. -/
@[simp]
theorem isEvenPoly_X_add_one : IsEvenPoly (X + 1) := by
  simp [isEvenPoly_def, isOddPoly_def, zmod_two_one_add_one]

/-- `1 + M` is even. -/
@[simp]
theorem isEvenPoly_one_add_M : IsEvenPoly (1 + M) := by
  simp [isEvenPoly_def, isOddPoly_def, zmod_two_one_add_one]

/-- `M + 1` is even. -/
theorem isEvenPoly_M_add_one : IsEvenPoly (M + 1) := by
  rw [add_comm]
  exact isEvenPoly_one_add_M

/-- The product of two odd binary polynomials is odd. -/
theorem IsOddPoly.mul {S T : (ZMod 2)[X]} (hS : IsOddPoly S) (hT : IsOddPoly T) :
    IsOddPoly (S * T) := by
  simp [isOddPoly_def, hS.eval_zero, hT.eval_zero, hS.eval_one, hT.eval_one]

/-- A product of binary polynomials is odd if and only if both factors are odd. -/
theorem isOddPoly_mul_iff {S T : (ZMod 2)[X]} :
    IsOddPoly (S * T) ↔ IsOddPoly S ∧ IsOddPoly T := by
  simp only [isOddPoly_def, eval_mul, zmod_two_mul_eq_one_iff]
  tauto

/-- Any power of an odd binary polynomial is odd. -/
theorem IsOddPoly.pow {S : (ZMod 2)[X]} (hS : IsOddPoly S) (n : ℕ) : IsOddPoly (S ^ n) := by
  simp [isOddPoly_def, hS.eval_zero, hS.eval_one]

/-- If `E(0) = 0` and `E(1) = 0`, then `1 + E` is odd. -/
theorem isOddPoly_one_add_of_even_eval {E : (ZMod 2)[X]} (hE : E.eval 0 = 0 ∧ E.eval 1 = 0) :
    IsOddPoly (1 + E) := by
  simp [isOddPoly_def, hE.1, hE.2]

/-- If `1 + M ∣ B`, then `1 + A * B` is odd for any `A`. -/
theorem isOddPoly_one_add_mul_of_dvd_one_add_M {A B : (ZMod 2)[X]} (hB : 1 + M ∣ B) :
    IsOddPoly (1 + A * B) := by
  obtain ⟨Q, rfl⟩ := hB
  apply isOddPoly_one_add_of_even_eval
  have h0 : (1 + M).eval 0 = 0 := by simp [zmod_two_one_add_one]
  have h1 : (1 + M).eval 1 = 0 := by simp [zmod_two_one_add_one]
  simp [h0, h1]

/-- If `1 + M ∣ E`, then `1 + E` is odd. -/
theorem isOddPoly_one_add_of_one_add_M_dvd {E : (ZMod 2)[X]} (hE : 1 + M ∣ E) :
    IsOddPoly (1 + E) := by
  simpa using isOddPoly_one_add_mul_of_dvd_one_add_M (A := 1) hE

/-- For `1 ≤ b`, the polynomial `1 + M ^ a * (1 + M) ^ b` is odd. -/
theorem isOddPoly_one_add_M_pow_mul_one_add_M_pow {a b : ℕ} (hb : 1 ≤ b) :
    IsOddPoly (1 + M ^ a * (1 + M) ^ b) :=
  isOddPoly_one_add_mul_of_dvd_one_add_M (dvd_pow_self (1 + M) (by omega))

/-- For any odd `S`, the polynomial `1 + M * S` is even. -/
theorem isEvenPoly_one_add_M_mul {S : (ZMod 2)[X]} (hS : IsOddPoly S) :
    IsEvenPoly (1 + M * S) := by
  rw [isEvenPoly_iff]
  left
  simp [hS.eval_zero, zmod_two_one_add_one]

end Parity

section ValuationsAndOddPart

/-! ### Valuations at `X` and `X + 1`, and the odd part -/

/-- The valuation of `S` at `X`, i.e. the root multiplicity of `0` in `S`. -/
noncomputable def valX (S : (ZMod 2)[X]) : ℕ :=
  S.rootMultiplicity 0

/-- The valuation of `S` at `X + 1`, i.e. the root multiplicity of `1` in `S`. -/
noncomputable def valXAddOne (S : (ZMod 2)[X]) : ℕ :=
  S.rootMultiplicity 1

/-- The odd part of `S`, obtained by dividing `S` by `X ^ valX S * (X + 1) ^ valXAddOne S`. -/
noncomputable def oddPart (S : (ZMod 2)[X]) : (ZMod 2)[X] :=
  S /ₘ (X ^ valX S * (X + 1) ^ valXAddOne S)

/-- Definitional unfolding lemma for `valX`. -/
theorem valX_def (S : (ZMod 2)[X]) : valX S = S.rootMultiplicity 0 := by
  rfl

/-- Definitional unfolding lemma for `valXAddOne`. -/
theorem valXAddOne_def (S : (ZMod 2)[X]) : valXAddOne S = S.rootMultiplicity 1 := by
  rfl

/-- Definitional unfolding lemma for `oddPart`. -/
theorem oddPart_def (S : (ZMod 2)[X]) :
    oddPart S = S /ₘ (X ^ valX S * (X + 1) ^ valXAddOne S) := by
  rfl

/-- `valX 0 = 0`. -/
@[simp, grind =]
theorem valX_zero : valX 0 = 0 := by
  simp [valX_def]

/-- `valXAddOne 0 = 0`. -/
@[simp, grind =]
theorem valXAddOne_zero : valXAddOne 0 = 0 := by
  simp [valXAddOne_def]

/-- `oddPart 0 = 0`. -/
@[simp, grind =]
theorem oddPart_zero : oddPart 0 = 0 := by
  simp [oddPart_def]

/-- `X ^ a * (X + 1) ^ b` is monic in `(ZMod 2)[X]`. -/
theorem X_pow_mul_X_add_one_pow_monic (a b : ℕ) :
    (X ^ a * (X + 1) ^ b : (ZMod 2)[X]).Monic :=
  (monic_X.pow a).mul (monic_X_add_one.pow b)

/-- `valX S = 0` if and only if `S = 0` or `S(0) = 1`. -/
theorem valX_eq_zero_iff (S : (ZMod 2)[X]) : valX S = 0 ↔ S = 0 ∨ S.eval 0 = 1 := by
  rw [valX_def, rootMultiplicity_eq_zero_iff, IsRoot]
  by_cases hS : S = 0
  · simp [hS]
  · simp [hS, imp_false, zmod_two_ne_zero_iff]

/-- `valXAddOne S = 0` if and only if `S = 0` or `S(1) = 1`. -/
theorem valXAddOne_eq_zero_iff (S : (ZMod 2)[X]) :
    valXAddOne S = 0 ↔ S = 0 ∨ S.eval 1 = 1 := by
  rw [valXAddOne_def, rootMultiplicity_eq_zero_iff, IsRoot]
  by_cases hS : S = 0
  · simp [hS]
  · simp [hS, imp_false, zmod_two_ne_zero_iff]

/-- `0 < valX S` if and only if `S ≠ 0` and `S(0) = 0`. -/
theorem valX_pos_iff (S : (ZMod 2)[X]) : 0 < valX S ↔ S ≠ 0 ∧ S.eval 0 = 0 := by
  rw [valX_def, rootMultiplicity_pos', IsRoot]

/-- `0 < valXAddOne S` if and only if `S ≠ 0` and `S(1) = 0`. -/
theorem valXAddOne_pos_iff (S : (ZMod 2)[X]) : 0 < valXAddOne S ↔ S ≠ 0 ∧ S.eval 1 = 0 := by
  rw [valXAddOne_def, rootMultiplicity_pos', IsRoot]

/-- For `S ≠ 0`, `a ≤ valX S` if and only if `X ^ a ∣ S`. -/
theorem le_valX_iff {S : (ZMod 2)[X]} (hS : S ≠ 0) (a : ℕ) : a ≤ valX S ↔ X ^ a ∣ S := by
  simpa [valX_def] using (le_rootMultiplicity_iff hS (a := (0 : ZMod 2)) (n := a))

/-- For `S ≠ 0`, `b ≤ valXAddOne S` if and only if `(X + 1) ^ b ∣ S`. -/
theorem le_valXAddOne_iff {S : (ZMod 2)[X]} (hS : S ≠ 0) (b : ℕ) :
    b ≤ valXAddOne S ↔ (X + 1) ^ b ∣ S := by
  simpa [valXAddOne_def, X_sub_one] using
    (le_rootMultiplicity_iff hS (a := (1 : ZMod 2)) (n := b))

/-- `X ^ valX S` divides `S`. -/
theorem X_pow_valX_dvd (S : (ZMod 2)[X]) : X ^ valX S ∣ S := by
  simpa [valX_def] using pow_rootMultiplicity_dvd S 0

/-- `(X + 1) ^ valXAddOne S` divides `S`. -/
theorem X_add_one_pow_valXAddOne_dvd (S : (ZMod 2)[X]) :
    (X + 1) ^ valXAddOne S ∣ S := by
  simpa [valXAddOne_def, X_sub_one] using pow_rootMultiplicity_dvd S 1

/-- `X ^ valX S * (X + 1) ^ valXAddOne S` divides `S`. -/
theorem X_pow_mul_X_add_one_pow_dvd (S : (ZMod 2)[X]) :
    X ^ valX S * (X + 1) ^ valXAddOne S ∣ S :=
  (isCoprime_X_X_add_one.pow).mul_dvd (X_pow_valX_dvd S) (X_add_one_pow_valXAddOne_dvd S)

/-- Canonical factorization `S = X ^ valX S * (X + 1) ^ valXAddOne S * oddPart S`. -/
theorem eq_X_pow_mul_X_add_one_pow_mul_oddPart (S : (ZMod 2)[X]) :
    S = X ^ valX S * (X + 1) ^ valXAddOne S * oddPart S := by
  have hm := X_pow_mul_X_add_one_pow_monic (valX S) (valXAddOne S)
  have hmod : S %ₘ (X ^ valX S * (X + 1) ^ valXAddOne S) = 0 :=
    (modByMonic_eq_zero_iff_dvd hm).mpr (X_pow_mul_X_add_one_pow_dvd S)
  have hdiv := modByMonic_add_div S (X ^ valX S * (X + 1) ^ valXAddOne S)
  rw [hmod, zero_add] at hdiv
  exact hdiv.symm

/-- If `S ≠ 0`, then `oddPart S ≠ 0`. -/
theorem oddPart_ne_zero {S : (ZMod 2)[X]} (hS : S ≠ 0) : oddPart S ≠ 0 := by
  intro h0
  apply hS
  rw [eq_X_pow_mul_X_add_one_pow_mul_oddPart S, h0, mul_zero]

/-- If `S ≠ 0`, then `oddPart S` is odd. -/
theorem isOddPoly_oddPart {S : (ZMod 2)[X]} (hS : S ≠ 0) : IsOddPoly (oddPart S) := by
  rw [isOddPoly_iff_not_dvd]
  have hfac := eq_X_pow_mul_X_add_one_pow_mul_oddPart S
  constructor
  · rintro ⟨Q, hQ⟩
    have hdvd : X ^ (valX S + 1) ∣ S := by
      refine ⟨(X + 1) ^ valXAddOne S * Q, ?_⟩
      calc
        S = X ^ valX S * (X + 1) ^ valXAddOne S * oddPart S := hfac
        _ = X ^ valX S * (X + 1) ^ valXAddOne S * (X * Q) := by rw [hQ]
        _ = X ^ (valX S + 1) * ((X + 1) ^ valXAddOne S * Q) := by ring
    exact (pow_rootMultiplicity_not_dvd hS 0) (by simpa [valX_def] using hdvd)
  · rintro ⟨Q, hQ⟩
    have hdvd : (X + 1) ^ (valXAddOne S + 1) ∣ S := by
      refine ⟨X ^ valX S * Q, ?_⟩
      calc
        S = X ^ valX S * (X + 1) ^ valXAddOne S * oddPart S := hfac
        _ = X ^ valX S * (X + 1) ^ valXAddOne S * ((X + 1) * Q) := by rw [hQ]
        _ = (X + 1) ^ (valXAddOne S + 1) * (X ^ valX S * Q) := by ring
    exact (pow_rootMultiplicity_not_dvd hS 1)
      (by simpa [valXAddOne_def, X_sub_one] using hdvd)

/-- Uniqueness of the factorization `S = X ^ a * (X + 1) ^ b * S₁` with `S₁` odd. -/
theorem valX_valXAddOne_oddPart_unique {S S₁ : (ZMod 2)[X]} {a b : ℕ}
    (hS₁ : IsOddPoly S₁) (h : S = X ^ a * (X + 1) ^ b * S₁) :
    valX S = a ∧ valXAddOne S = b ∧ oddPart S = S₁ := by
  have hxne : (X ^ a : (ZMod 2)[X]) ≠ 0 := pow_ne_zero a X_ne_zero
  have hx1ne : ((X + 1) ^ b : (ZMod 2)[X]) ≠ 0 := pow_ne_zero b X_add_one_ne_zero
  have hS : S ≠ 0 := by
    rw [h]
    exact mul_ne_zero (mul_ne_zero hxne hx1ne) hS₁.ne_zero
  have hva : valX S = a := by
    rw [valX_def, h, rootMultiplicity_mul (h ▸ hS),
      rootMultiplicity_mul (mul_ne_zero hxne hx1ne)]
    have h1 : (X ^ a : (ZMod 2)[X]).rootMultiplicity 0 = a := by
      simpa using rootMultiplicity_X_sub_C_pow (0 : ZMod 2) a
    have h2 : ((X + 1) ^ b : (ZMod 2)[X]).rootMultiplicity 0 = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot])
    have h3 : S₁.rootMultiplicity 0 = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot, hS₁.eval_zero])
    rw [h1, h2, h3, add_zero, add_zero]
  have hvb : valXAddOne S = b := by
    rw [valXAddOne_def, h, rootMultiplicity_mul (h ▸ hS),
      rootMultiplicity_mul (mul_ne_zero hxne hx1ne)]
    have h1 : (X ^ a : (ZMod 2)[X]).rootMultiplicity 1 = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot])
    have h2 : ((X + 1) ^ b : (ZMod 2)[X]).rootMultiplicity 1 = b := by
      simpa [X_sub_one] using rootMultiplicity_X_sub_C_pow (1 : ZMod 2) b
    have h3 : S₁.rootMultiplicity 1 = 0 :=
      rootMultiplicity_eq_zero (by simp [IsRoot, hS₁.eval_one])
    rw [h1, h2, h3, zero_add, add_zero]
  have hodd : oddPart S = S₁ := by
    rw [oddPart_def, hva, hvb, h]
    exact mul_divByMonic_cancel_left S₁ (X_pow_mul_X_add_one_pow_monic a b)
  exact ⟨hva, hvb, hodd⟩

/-- Uniqueness of the factorization `S = (1 + M) ^ a * S₁` with `S₁` odd. -/
theorem valX_valXAddOne_oddPart_of_one_add_M_pow {S S₁ : (ZMod 2)[X]} {a : ℕ}
    (hS₁ : IsOddPoly S₁) (h : S = (1 + M) ^ a * S₁) :
    valX S = a ∧ valXAddOne S = a ∧ oddPart S = S₁ := by
  apply valX_valXAddOne_oddPart_unique hS₁
  rwa [one_add_M, mul_pow] at h

/-- If `S` is odd, then `valX S = 0`. -/
theorem valX_of_isOddPoly {S : (ZMod 2)[X]} (hS : IsOddPoly S) : valX S = 0 :=
  (valX_valXAddOne_oddPart_unique hS (a := 0) (b := 0) (by simp)).1

/-- If `S` is odd, then `valXAddOne S = 0`. -/
theorem valXAddOne_of_isOddPoly {S : (ZMod 2)[X]} (hS : IsOddPoly S) : valXAddOne S = 0 :=
  (valX_valXAddOne_oddPart_unique hS (a := 0) (b := 0) (by simp)).2.1

/-- If `S` is odd, then `oddPart S = S`. -/
theorem oddPart_of_isOddPoly {S : (ZMod 2)[X]} (hS : IsOddPoly S) : oddPart S = S :=
  (valX_valXAddOne_oddPart_unique hS (a := 0) (b := 0) (by simp)).2.2

/-- `oddPart` is idempotent. -/
@[simp, grind =]
theorem oddPart_idem (S : (ZMod 2)[X]) : oddPart (oddPart S) = oddPart S := by
  by_cases hS : S = 0
  · simp [hS]
  · exact oddPart_of_isOddPoly (isOddPoly_oddPart hS)

/-- `valX` is additive on products of nonzero binary polynomials. -/
theorem valX_mul {S T : (ZMod 2)[X]} (hST : S * T ≠ 0) : valX (S * T) = valX S + valX T :=
  rootMultiplicity_mul hST

/-- `valXAddOne` is additive on products of nonzero binary polynomials. -/
theorem valXAddOne_mul {S T : (ZMod 2)[X]} (hST : S * T ≠ 0) :
    valXAddOne (S * T) = valXAddOne S + valXAddOne T :=
  rootMultiplicity_mul hST

/-- `oddPart` is multiplicative on binary polynomials. -/
theorem oddPart_mul (S T : (ZMod 2)[X]) : oddPart (S * T) = oddPart S * oddPart T := by
  by_cases hS : S = 0
  · simp [hS]
  by_cases hT : T = 0
  · simp [hT]
  have hfacS := eq_X_pow_mul_X_add_one_pow_mul_oddPart S
  have hfacT := eq_X_pow_mul_X_add_one_pow_mul_oddPart T
  have hprod : S * T = X ^ (valX S + valX T) * (X + 1) ^ (valXAddOne S + valXAddOne T) *
      (oddPart S * oddPart T) := by
    conv_lhs => rw [hfacS, hfacT]
    simp only [pow_add]
    ring
  exact (valX_valXAddOne_oddPart_unique
    ((isOddPoly_oddPart hS).mul (isOddPoly_oddPart hT)) hprod).2.2

/-- `oddPart` commutes with powers. -/
theorem oddPart_pow (S : (ZMod 2)[X]) (n : ℕ) : oddPart (S ^ n) = oddPart S ^ n := by
  induction n with
  | zero =>
    simpa [pow_zero] using
      (valX_valXAddOne_oddPart_unique isOddPoly_one (a := 0) (b := 0) (by simp)).2.2
  | succ n ih =>
    rw [pow_succ, pow_succ, oddPart_mul, ih]

/-- `S.natDegree = valX S + valXAddOne S + (oddPart S).natDegree`. -/
theorem natDegree_eq_valX_add_valXAddOne_add_natDegree_oddPart (S : (ZMod 2)[X]) :
    S.natDegree = valX S + valXAddOne S + (oddPart S).natDegree := by
  by_cases hS : S = 0
  · simp [hS]
  have hne : oddPart S ≠ 0 := oddPart_ne_zero hS
  have hm := X_pow_mul_X_add_one_pow_monic (valX S) (valXAddOne S)
  conv_lhs => rw [eq_X_pow_mul_X_add_one_pow_mul_oddPart S]
  rw [hm.natDegree_mul' hne,
    (monic_X.pow (valX S)).natDegree_mul' (pow_ne_zero _ X_add_one_ne_zero),
    monic_X.natDegree_pow, natDegree_X, mul_one,
    monic_X_add_one.natDegree_pow, natDegree_X_add_one, mul_one]

/-- The degree of `oddPart S` is at most the degree of `S`. -/
theorem natDegree_oddPart_le (S : (ZMod 2)[X]) : (oddPart S).natDegree ≤ S.natDegree := by
  rw [natDegree_eq_valX_add_valXAddOne_add_natDegree_oddPart S]
  exact Nat.le_add_left _ _

/-- `valX 1 = 0`. -/
@[simp, grind =]
theorem valX_one : valX 1 = 0 :=
  valX_of_isOddPoly isOddPoly_one

/-- `valXAddOne 1 = 0`. -/
@[simp, grind =]
theorem valXAddOne_one : valXAddOne 1 = 0 :=
  valXAddOne_of_isOddPoly isOddPoly_one

/-- `oddPart 1 = 1`. -/
@[simp, grind =]
theorem oddPart_one : oddPart 1 = 1 :=
  oddPart_of_isOddPoly isOddPoly_one

/-- `valX M = 0`. -/
@[simp, grind =]
theorem valX_M : valX M = 0 :=
  valX_of_isOddPoly isOddPoly_M

/-- `valXAddOne M = 0`. -/
@[simp, grind =]
theorem valXAddOne_M : valXAddOne M = 0 :=
  valXAddOne_of_isOddPoly isOddPoly_M

/-- `oddPart M = M`. -/
@[simp, grind =]
theorem oddPart_M : oddPart M = M :=
  oddPart_of_isOddPoly isOddPoly_M

/-- `valX (X ^ a * (X + 1) ^ b) = a`. -/
@[simp, grind =]
theorem valX_X_pow_mul_X_add_one_pow (a b : ℕ) :
    valX (X ^ a * (X + 1) ^ b) = a :=
  (valX_valXAddOne_oddPart_unique isOddPoly_one (a := a) (b := b) (by simp)).1

/-- `valXAddOne (X ^ a * (X + 1) ^ b) = b`. -/
@[simp, grind =]
theorem valXAddOne_X_pow_mul_X_add_one_pow (a b : ℕ) :
    valXAddOne (X ^ a * (X + 1) ^ b) = b :=
  (valX_valXAddOne_oddPart_unique isOddPoly_one (a := a) (b := b) (by simp)).2.1

/-- `oddPart (X ^ a * (X + 1) ^ b) = 1`. -/
@[simp, grind =]
theorem oddPart_X_pow_mul_X_add_one_pow (a b : ℕ) :
    oddPart (X ^ a * (X + 1) ^ b) = 1 :=
  (valX_valXAddOne_oddPart_unique isOddPoly_one (a := a) (b := b) (by simp)).2.2

/-- `valX ((1 + M) ^ a) = a`. -/
@[simp, grind =]
theorem valX_one_add_M_pow (a : ℕ) : valX ((1 + M) ^ a) = a :=
  (valX_valXAddOne_oddPart_of_one_add_M_pow isOddPoly_one (a := a) (by simp)).1

/-- `valXAddOne ((1 + M) ^ a) = a`. -/
@[simp, grind =]
theorem valXAddOne_one_add_M_pow (a : ℕ) : valXAddOne ((1 + M) ^ a) = a :=
  (valX_valXAddOne_oddPart_of_one_add_M_pow isOddPoly_one (a := a) (by simp)).2.1

/-- `oddPart ((1 + M) ^ a) = 1`. -/
@[simp, grind =]
theorem oddPart_one_add_M_pow (a : ℕ) : oddPart ((1 + M) ^ a) = 1 :=
  (valX_valXAddOne_oddPart_of_one_add_M_pow isOddPoly_one (a := a) (by simp)).2.2

end ValuationsAndOddPart

section CollatzSequences

/-! ### Collatz transformations and sequences -/

/-- One odd-to-odd Collatz step: `S ↦ oddPart (1 + M * S)`. -/
noncomputable def collatzOddStep (S : (ZMod 2)[X]) : (ZMod 2)[X] :=
  oddPart (1 + M * S)

/-- The sequence of odd Collatz iterates `A_{2k+1}` starting from `A_1 = oddPart A`. -/
noncomputable def collatzOddSeq (A : (ZMod 2)[X]) (k : ℕ) : (ZMod 2)[X] :=
  collatzOddStep^[k] (oddPart A)

/-- The sequence of even Collatz iterates `A_{2k}` starting from `A_0 = A`. -/
noncomputable def collatzEvenSeq (A : (ZMod 2)[X]) (k : ℕ) : (ZMod 2)[X] :=
  if k = 0 then A else 1 + M * collatzOddSeq A (k - 1)

/-- The combined Collatz sequence `A_n`, interleaving even (`n = 2k`) and odd (`n = 2k + 1`)
terms. -/
noncomputable def collatzSeq (A : (ZMod 2)[X]) (n : ℕ) : (ZMod 2)[X] :=
  if Even n then collatzEvenSeq A (n / 2) else collatzOddSeq A (n / 2)

/-- The `X`-valuation `a_{2k} = valX A_{2k}` along the Collatz sequence. -/
noncomputable def collatzValX (A : (ZMod 2)[X]) (k : ℕ) : ℕ :=
  valX (collatzEvenSeq A k)

/-- The `(X + 1)`-valuation `b_{2k} = valXAddOne A_{2k}` along the Collatz sequence. -/
noncomputable def collatzValXAddOne (A : (ZMod 2)[X]) (k : ℕ) : ℕ :=
  valXAddOne (collatzEvenSeq A k)

/-- The degree sequence `d_n = (collatzSeq A n).natDegree`. -/
noncomputable def collatzDeg (A : (ZMod 2)[X]) (n : ℕ) : ℕ :=
  (collatzSeq A n).natDegree

/-- Definitional unfolding lemma for `collatzOddStep`. -/
theorem collatzOddStep_def (S : (ZMod 2)[X]) : collatzOddStep S = oddPart (1 + M * S) := by
  rfl

/-- Definitional unfolding lemma for `collatzOddSeq`. -/
theorem collatzOddSeq_def (A : (ZMod 2)[X]) (k : ℕ) :
    collatzOddSeq A k = collatzOddStep^[k] (oddPart A) := by
  rfl

/-- Definitional unfolding lemma for `collatzEvenSeq`. -/
theorem collatzEvenSeq_def (A : (ZMod 2)[X]) (k : ℕ) :
    collatzEvenSeq A k = if k = 0 then A else 1 + M * collatzOddSeq A (k - 1) := by
  rfl

/-- Definitional unfolding lemma for `collatzSeq`. -/
theorem collatzSeq_def (A : (ZMod 2)[X]) (n : ℕ) :
    collatzSeq A n = if Even n then collatzEvenSeq A (n / 2) else collatzOddSeq A (n / 2) := by
  rfl

/-- Definitional unfolding lemma for `collatzValX`. -/
theorem collatzValX_def (A : (ZMod 2)[X]) (k : ℕ) :
    collatzValX A k = valX (collatzEvenSeq A k) := by
  rfl

/-- Definitional unfolding lemma for `collatzValXAddOne`. -/
theorem collatzValXAddOne_def (A : (ZMod 2)[X]) (k : ℕ) :
    collatzValXAddOne A k = valXAddOne (collatzEvenSeq A k) := by
  rfl

/-- Definitional unfolding lemma for `collatzDeg`. -/
theorem collatzDeg_def (A : (ZMod 2)[X]) (n : ℕ) :
    collatzDeg A n = (collatzSeq A n).natDegree := by
  rfl

/-- Even-indexed terms of `collatzSeq` equal `collatzEvenSeq`. -/
@[simp, grind =]
theorem collatzSeq_two_mul (A : (ZMod 2)[X]) (k : ℕ) :
    collatzSeq A (2 * k) = collatzEvenSeq A k := by
  simp [collatzSeq_def]

/-- Odd-indexed terms of `collatzSeq` equal `collatzOddSeq`. -/
@[simp, grind =]
theorem collatzSeq_two_mul_add_one (A : (ZMod 2)[X]) (k : ℕ) :
    collatzSeq A (2 * k + 1) = collatzOddSeq A k := by
  have hodd : ¬Even (2 * k + 1) := Nat.not_even_two_mul_add_one k
  have hdiv : (2 * k + 1) / 2 = k := by omega
  rw [collatzSeq_def, ite_eq_right hodd, hdiv]

/-- `collatzEvenSeq A 0 = A`. -/
@[simp, grind =]
theorem collatzEvenSeq_zero (A : (ZMod 2)[X]) : collatzEvenSeq A 0 = A :=
  ite_eq_left rfl

/-- `collatzEvenSeq A (k + 1) = 1 + M * collatzOddSeq A k`. -/
@[simp, grind =]
theorem collatzEvenSeq_succ (A : (ZMod 2)[X]) (k : ℕ) :
    collatzEvenSeq A (k + 1) = 1 + M * collatzOddSeq A k := by
  simp [collatzEvenSeq_def]

/-- `collatzSeq A 0 = A`. -/
@[simp, grind =]
theorem collatzSeq_zero (A : (ZMod 2)[X]) : collatzSeq A 0 = A := by
  simpa using collatzSeq_two_mul A 0

/-- `collatzOddSeq A 0 = oddPart A`. -/
@[simp, grind =]
theorem collatzOddSeq_zero (A : (ZMod 2)[X]) : collatzOddSeq A 0 = oddPart A := by
  rfl

/-- `collatzSeq A 1 = oddPart A`. -/
@[simp, grind =]
theorem collatzSeq_one (A : (ZMod 2)[X]) : collatzSeq A 1 = oddPart A := by
  simpa using collatzSeq_two_mul_add_one A 0

/-- `collatzOddSeq A (k + 1) = collatzOddStep (collatzOddSeq A k)`. -/
@[simp, grind =]
theorem collatzOddSeq_succ (A : (ZMod 2)[X]) (k : ℕ) :
    collatzOddSeq A (k + 1) = collatzOddStep (collatzOddSeq A k) :=
  Function.iterate_succ_apply' collatzOddStep k (oddPart A)

/-- Additive index property for `collatzOddSeq`. -/
theorem collatzOddSeq_add (A : (ZMod 2)[X]) (j k : ℕ) :
    collatzOddSeq A (j + k) = collatzOddStep^[k] (collatzOddSeq A j) := by
  rw [collatzOddSeq_def, add_comm, Function.iterate_add_apply, ← collatzOddSeq_def]

/-- When `A` is odd, `collatzOddSeq A k` iterates `collatzOddStep` directly on `A`. -/
theorem collatzOddSeq_of_isOddPoly {A : (ZMod 2)[X]} (hA : IsOddPoly A) (k : ℕ) :
    collatzOddSeq A k = collatzOddStep^[k] A := by
  rw [collatzOddSeq_def, oddPart_of_isOddPoly hA]

/-- `1` is a fixed point of `collatzOddStep`. -/
@[simp, grind =]
theorem collatzOddStep_one : collatzOddStep 1 = 1 := by
  rw [collatzOddStep_def, mul_one]
  simpa using oddPart_one_add_M_pow 1

/-- `collatzOddSeq 1 k = 1` for all `k`. -/
@[simp, grind =]
theorem collatzOddSeq_one (k : ℕ) : collatzOddSeq 1 k = 1 := by
  rw [collatzOddSeq_def, oddPart_one]
  exact Function.iterate_fixed collatzOddStep_one k

/-- `collatzEvenSeq 1 (k + 1) = 1 + M` for all `k`. -/
@[grind =]
theorem collatzEvenSeq_one_succ (k : ℕ) : collatzEvenSeq 1 (k + 1) = 1 + M := by
  simp

/-- Computing `collatzOddStep S` from a factorization `1 + M * S = (1 + M) ^ a * S₁` with `S₁`
odd. -/
theorem collatzOddStep_of_eq_one_add_M_pow_mul {S S₁ : (ZMod 2)[X]} {a : ℕ}
    (hS₁ : IsOddPoly S₁) (h : 1 + M * S = (1 + M) ^ a * S₁) : collatzOddStep S = S₁ := by
  rw [collatzOddStep_def]
  exact (valX_valXAddOne_oddPart_of_one_add_M_pow hS₁ h).2.2

/-- Every odd sequence term is the odd part of the corresponding even sequence term. -/
theorem collatzOddSeq_eq_oddPart_evenSeq (A : (ZMod 2)[X]) (k : ℕ) :
    collatzOddSeq A k = oddPart (collatzEvenSeq A k) := by
  cases k with
  | zero => simp
  | succ k => rw [collatzOddSeq_succ, collatzEvenSeq_succ, collatzOddStep_def]

/-- `collatzDeg A (2 * k) = (collatzEvenSeq A k).natDegree`. -/
@[simp, grind =]
theorem collatzDeg_two_mul (A : (ZMod 2)[X]) (k : ℕ) :
    collatzDeg A (2 * k) = (collatzEvenSeq A k).natDegree := by
  simp [collatzDeg_def]

/-- `collatzDeg A (2 * k + 1) = (collatzOddSeq A k).natDegree`. -/
@[simp, grind =]
theorem collatzDeg_two_mul_add_one (A : (ZMod 2)[X]) (k : ℕ) :
    collatzDeg A (2 * k + 1) = (collatzOddSeq A k).natDegree := by
  simp [collatzDeg_def]

/-- `collatzDeg A 0 = A.natDegree`. -/
@[simp, grind =]
theorem collatzDeg_zero (A : (ZMod 2)[X]) : collatzDeg A 0 = A.natDegree := by
  simp [collatzDeg_def]

/-- `collatzDeg A 1 = (oddPart A).natDegree`. -/
@[simp, grind =]
theorem collatzDeg_one (A : (ZMod 2)[X]) : collatzDeg A 1 = (oddPart A).natDegree := by
  simp [collatzDeg_def]

/-- For `S ≠ 0`, `(1 + M * S).natDegree = S.natDegree + 2`. -/
theorem natDegree_one_add_M_mul {S : (ZMod 2)[X]} (hS : S ≠ 0) :
    (1 + M * S).natDegree = S.natDegree + 2 := by
  have hlt : (1 : (ZMod 2)[X]).degree < (M * S).degree := by
    have hms : (M * S).degree = (M.natDegree + S.natDegree : ℕ) := by
      rw [degree_eq_natDegree (mul_ne_zero M_ne_zero hS), monic_M.natDegree_mul' hS]
    rw [hms, natDegree_M, degree_one]
    norm_cast
    omega
  rw [degree_add_eq_right_of_degree_lt hlt |> natDegree_eq_of_degree_eq]
  · rw [monic_M.natDegree_mul' hS, natDegree_M, add_comm]

/-- For `S ≠ 0`, `1 + M * S ≠ 0`. -/
theorem one_add_M_mul_ne_zero {S : (ZMod 2)[X]} (hS : S ≠ 0) : 1 + M * S ≠ 0 := by
  intro h0
  have hdeg := natDegree_one_add_M_mul hS
  rw [h0, natDegree_zero] at hdeg
  omega

/-- For `S ≠ 0`, `collatzOddStep S` is odd. -/
theorem isOddPoly_collatzOddStep {S : (ZMod 2)[X]} (hS : S ≠ 0) :
    IsOddPoly (collatzOddStep S) :=
  isOddPoly_oddPart (one_add_M_mul_ne_zero hS)

/-- For `S ≠ 0`, `collatzOddStep S ≠ 0`. -/
theorem collatzOddStep_ne_zero {S : (ZMod 2)[X]} (hS : S ≠ 0) : collatzOddStep S ≠ 0 :=
  (isOddPoly_collatzOddStep hS).ne_zero

/-- For `A ≠ 0`, every term `collatzOddSeq A k` is odd. -/
theorem isOddPoly_collatzOddSeq {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) :
    IsOddPoly (collatzOddSeq A k) := by
  induction k with
  | zero => exact isOddPoly_oddPart hA
  | succ k ih =>
    rw [collatzOddSeq_succ]
    exact isOddPoly_collatzOddStep ih.ne_zero

/-- For `A ≠ 0`, every term `collatzOddSeq A k` is nonzero. -/
theorem collatzOddSeq_ne_zero {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) :
    collatzOddSeq A k ≠ 0 :=
  (isOddPoly_collatzOddSeq hA k).ne_zero

/-- For `A ≠ 0`, every term `collatzEvenSeq A k` is nonzero. -/
theorem collatzEvenSeq_ne_zero {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) :
    collatzEvenSeq A k ≠ 0 := by
  cases k with
  | zero => simpa using hA
  | succ k =>
    rw [collatzEvenSeq_succ]
    exact one_add_M_mul_ne_zero (collatzOddSeq_ne_zero hA k)

/-- For `A ≠ 0`, `collatzEvenSeq A (k + 1)` is even. -/
theorem isEvenPoly_collatzEvenSeq_succ {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) :
    IsEvenPoly (collatzEvenSeq A (k + 1)) := by
  rw [collatzEvenSeq_succ]
  exact isEvenPoly_one_add_M_mul (isOddPoly_collatzOddSeq hA k)

/-- Once `collatzOddSeq A m = 1`, all subsequent odd terms equal `1`. -/
theorem collatzOddSeq_eq_one_of_le {A : (ZMod 2)[X]} {m k : ℕ}
    (hm : collatzOddSeq A m = 1) (hk : m ≤ k) : collatzOddSeq A k = 1 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [collatzOddSeq_add, hm]
  exact Function.iterate_fixed collatzOddStep_one d

/-- Once `collatzOddSeq A m = 1`, all strictly later even terms equal `1 + M`. -/
theorem collatzEvenSeq_eq_one_add_M_of_lt {A : (ZMod 2)[X]} {m k : ℕ}
    (hm : collatzOddSeq A m = 1) (hk : m < k) : collatzEvenSeq A k = 1 + M := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [collatzEvenSeq_succ, collatzOddSeq_eq_one_of_le hm (by omega), mul_one]

/-- Shift property for `collatzOddSeq`: starting at `j` and running `k` more steps gives `j + k`. -/
theorem collatzOddSeq_shift {A : (ZMod 2)[X]} (hA : A ≠ 0) (j k : ℕ) :
    collatzOddSeq A (j + k) = collatzOddSeq (collatzOddSeq A j) k := by
  rw [collatzOddSeq_add, collatzOddSeq_of_isOddPoly (isOddPoly_collatzOddSeq hA j) k]

/-- Shift property for `collatzEvenSeq` when `k ≥ 1`. -/
theorem collatzEvenSeq_shift {A : (ZMod 2)[X]} (hA : A ≠ 0) (j : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    collatzEvenSeq A (j + k) = collatzEvenSeq (collatzOddSeq A j) k := by
  have hk0 : k ≠ 0 := by omega
  have hjk0 : j + k ≠ 0 := by omega
  rw [collatzEvenSeq_def, collatzEvenSeq_def, ite_eq_right hjk0, ite_eq_right hk0,
    show j + k - 1 = j + (k - 1) by omega, collatzOddSeq_shift hA]

/-- Factorization of each even iterate `A_{2k}` into powers of `X`, `X + 1`, and `A_{2k+1}`. -/
theorem collatzEvenSeq_eq_X_pow_mul (A : (ZMod 2)[X]) (k : ℕ) :
    collatzEvenSeq A k =
      X ^ collatzValX A k * (X + 1) ^ collatzValXAddOne A k * collatzOddSeq A k := by
  rw [collatzValX_def, collatzValXAddOne_def, collatzOddSeq_eq_oddPart_evenSeq]
  exact eq_X_pow_mul_X_add_one_pow_mul_oddPart (collatzEvenSeq A k)

/-- For `A ≠ 0` and any `k`, `1 ≤ collatzValX A (k + 1)`. -/
theorem collatzValX_succ_pos {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) :
    1 ≤ collatzValX A (k + 1) := by
  rw [collatzValX_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, valX_pos_iff]
  refine ⟨collatzEvenSeq_ne_zero hA (k + 1), ?_⟩
  rw [collatzEvenSeq_succ]
  simp [(isOddPoly_collatzOddSeq hA k).eval_zero, zmod_two_one_add_one]

/-- For `A ≠ 0` and any `k`, `1 ≤ collatzValXAddOne A (k + 1)`. -/
theorem collatzValXAddOne_succ_pos {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) :
    1 ≤ collatzValXAddOne A (k + 1) := by
  rw [collatzValXAddOne_def, Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, valXAddOne_pos_iff]
  refine ⟨collatzEvenSeq_ne_zero hA (k + 1), ?_⟩
  rw [collatzEvenSeq_succ]
  simp [(isOddPoly_collatzOddSeq hA k).eval_one, zmod_two_one_add_one]

/-- Variant of `collatzValX_succ_pos` indexed by `k ≥ 1`. -/
theorem collatzValX_pos_of_one_le {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ collatzValX A k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact collatzValX_succ_pos hA k'

/-- Variant of `collatzValXAddOne_succ_pos` indexed by `k ≥ 1`. -/
theorem collatzValXAddOne_pos_of_one_le {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    1 ≤ collatzValXAddOne A k := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact collatzValXAddOne_succ_pos hA k'

/-- For `A ≠ 0` and `k ≥ 1`, `d_{2k} = d_{2k-1} + 2`. -/
theorem collatzDeg_even_eq_add_two {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    collatzDeg A (2 * k) = collatzDeg A (2 * k - 1) + 2 := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hodd : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  rw [hodd, collatzDeg_two_mul, collatzDeg_two_mul_add_one, collatzEvenSeq_succ]
  exact natDegree_one_add_M_mul (collatzOddSeq_ne_zero hA k')

/-- Degree decomposition of `collatzDeg A (2 * k)`:
`d_{2k} = d_{2k+1} + a_{2k} + b_{2k}` (for any `A` and `k`). -/
theorem collatzDeg_even_eq_add_vals (A : (ZMod 2)[X]) (k : ℕ) :
    collatzDeg A (2 * k) =
      collatzDeg A (2 * k + 1) + collatzValX A k + collatzValXAddOne A k := by
  rw [collatzDeg_two_mul, collatzDeg_two_mul_add_one, collatzValX_def, collatzValXAddOne_def,
    collatzOddSeq_eq_oddPart_evenSeq,
    natDegree_eq_valX_add_valXAddOne_add_natDegree_oddPart (collatzEvenSeq A k)]
  omega

/-- For `A ≠ 0` and `k ≥ 1`, the odd degree sequence is non-increasing: `d_{2k+1} ≤ d_{2k-1}`. -/
theorem collatzDeg_odd_antitone {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    collatzDeg A (2 * k + 1) ≤ collatzDeg A (2 * k - 1) := by
  have h1 := collatzDeg_even_eq_add_two hA hk
  have h2 := collatzDeg_even_eq_add_vals A k
  have hx := collatzValX_pos_of_one_le hA hk
  have hx1 := collatzValXAddOne_pos_of_one_le hA hk
  omega

/-- Monotonicity of `k ↦ collatzDeg A (2 * k + 1)` for `A ≠ 0`. -/
theorem collatzDeg_odd_antitone_le {A : (ZMod 2)[X]} (hA : A ≠ 0) {j k : ℕ} (hjk : j ≤ k) :
    collatzDeg A (2 * k + 1) ≤ collatzDeg A (2 * j + 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hjk
  induction d with
  | zero => simp
  | succ d ih =>
    have hk : 1 ≤ j + d + 1 := by omega
    have hstep := collatzDeg_odd_antitone hA hk
    have heq : 2 * (j + d + 1) - 1 = 2 * (j + d) + 1 := by omega
    rw [heq] at hstep
    exact hstep.trans (ih (by omega))

/-- For `A ≠ 0` and any `k`, `d_{2k+1} ≤ A.natDegree`. -/
theorem collatzDeg_odd_le_natDegree' {A : (ZMod 2)[X]} (hA : A ≠ 0) (k : ℕ) :
    collatzDeg A (2 * k + 1) ≤ A.natDegree := by
  have hle := collatzDeg_odd_antitone_le hA (Nat.zero_le k)
  rw [mul_zero, zero_add, collatzDeg_one] at hle
  exact hle.trans (natDegree_oddPart_le A)

/-- For `A ≠ 0` and `k ≥ 1`, `d_{2k-1} ≤ A.natDegree`. -/
theorem collatzDeg_odd_le_natDegree {A : (ZMod 2)[X]} (hA : A ≠ 0) {k : ℕ} (hk : 1 ≤ k) :
    collatzDeg A (2 * k - 1) ≤ A.natDegree := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hodd : 2 * (k' + 1) - 1 = 2 * k' + 1 := by omega
  rw [hodd]
  exact collatzDeg_odd_le_natDegree' hA k'

end CollatzSequences

section ShiftOne

/-! ### The involution `S ↦ S(X + 1)` and equivariance of Collatz sequences -/

/-- The shift operation `S ↦ S(X + 1)` on `(ZMod 2)[X]`. -/
noncomputable def shiftOne (S : (ZMod 2)[X]) : (ZMod 2)[X] :=
  S.comp (X + 1)

/-- Definitional unfolding lemma for `shiftOne`. -/
theorem shiftOne_def (S : (ZMod 2)[X]) : shiftOne S = S.comp (X + 1) := by
  rfl

/-- `shiftOne` is an involution: `shiftOne (shiftOne S) = S`. -/
@[simp, grind =]
theorem shiftOne_shiftOne (S : (ZMod 2)[X]) : shiftOne (shiftOne S) = S := by
  rw [shiftOne_def, shiftOne_def, comp_assoc]
  have h : ((X + 1 : (ZMod 2)[X]).comp (X + 1)) = X := by
    simp only [add_comp, X_comp, one_comp, add_assoc, char_two_add_self, add_zero]
  rw [h, comp_X]

/-- `shiftOne` as a ring automorphism of `(ZMod 2)[X]`. -/
noncomputable def shiftOneRingEquiv : (ZMod 2)[X] ≃+* (ZMod 2)[X] where
  toFun := shiftOne
  invFun := shiftOne
  left_inv := shiftOne_shiftOne
  right_inv := shiftOne_shiftOne
  map_mul' S T := by simp only [shiftOne_def, mul_comp]
  map_add' S T := by simp only [shiftOne_def, add_comp]

/-- Application of `shiftOneRingEquiv` is `shiftOne`. -/
@[simp, grind =]
theorem shiftOneRingEquiv_apply (S : (ZMod 2)[X]) : shiftOneRingEquiv S = shiftOne S := by
  rfl

/-- Application of `shiftOneRingEquiv.symm` is `shiftOne`. -/
@[simp, grind =]
theorem shiftOneRingEquiv_symm_apply (S : (ZMod 2)[X]) :
    shiftOneRingEquiv.symm S = shiftOne S := by
  rfl

/-- `shiftOne 0 = 0`. -/
@[simp, grind =]
theorem shiftOne_zero : shiftOne 0 = 0 :=
  shiftOneRingEquiv.map_zero

/-- `shiftOne 1 = 1`. -/
@[simp, grind =]
theorem shiftOne_one : shiftOne 1 = 1 :=
  shiftOneRingEquiv.map_one

/-- `shiftOne` fixes constants. -/
theorem shiftOne_C (a : ZMod 2) : shiftOne (C a) = C a := by
  simp [shiftOne_def]

/-- `shiftOne` preserves addition. -/
theorem shiftOne_add (S T : (ZMod 2)[X]) : shiftOne (S + T) = shiftOne S + shiftOne T :=
  shiftOneRingEquiv.map_add S T

/-- `shiftOne` preserves multiplication. -/
theorem shiftOne_mul (S T : (ZMod 2)[X]) : shiftOne (S * T) = shiftOne S * shiftOne T :=
  shiftOneRingEquiv.map_mul S T

/-- `shiftOne` preserves powers. -/
theorem shiftOne_pow (S : (ZMod 2)[X]) (n : ℕ) : shiftOne (S ^ n) = shiftOne S ^ n :=
  shiftOneRingEquiv.map_pow S n

/-- `shiftOne S = 0` if and only if `S = 0`. -/
@[simp, grind =]
theorem shiftOne_eq_zero_iff (S : (ZMod 2)[X]) : shiftOne S = 0 ↔ S = 0 :=
  shiftOneRingEquiv.map_eq_zero_iff

/-- `shiftOne S ≠ 0` if and only if `S ≠ 0`. -/
theorem shiftOne_ne_zero_iff (S : (ZMod 2)[X]) : shiftOne S ≠ 0 ↔ S ≠ 0 :=
  shiftOne_eq_zero_iff S |>.not

/-- `shiftOne X = X + 1`. -/
@[simp, grind =]
theorem shiftOne_X : shiftOne (X : (ZMod 2)[X]) = X + 1 := by
  simp [shiftOne_def]

/-- `shiftOne (X + 1) = X`. -/
@[simp, grind =]
theorem shiftOne_X_add_one : shiftOne (X + 1 : (ZMod 2)[X]) = X := by
  rw [shiftOne_add, shiftOne_X, shiftOne_one, add_assoc, char_two_add_self, add_zero]

/-- `M` is invariant under `shiftOne`. -/
@[simp, grind =]
theorem shiftOne_M : shiftOne M = M := by
  rw [M_def, shiftOne_add, shiftOne_add, shiftOne_pow, shiftOne_X, shiftOne_one]
  have h2 : (1 : (ZMod 2)[X]) + 1 = 0 := char_two_add_self 1
  calc
    (X + 1) ^ 2 + (X + 1) + 1 = (X ^ 2 + 1 ^ 2) + (X + 1) + 1 := by
      rw [add_pow_two]
    _ = X ^ 2 + X + (1 + 1) + 1 := by ring
    _ = X ^ 2 + X + 1 := by rw [h2, add_zero]

/-- Evaluation of `shiftOne S` at `a` equals `S.eval (a + 1)`. -/
theorem eval_shiftOne (S : (ZMod 2)[X]) (a : ZMod 2) : (shiftOne S).eval a = S.eval (a + 1) := by
  simp [shiftOne_def, eval_comp]

/-- `shiftOne` preserves degree. -/
@[simp, grind =]
theorem natDegree_shiftOne (S : (ZMod 2)[X]) : (shiftOne S).natDegree = S.natDegree := by
  rw [shiftOne_def, natDegree_comp, natDegree_X_add_one, mul_one]

/-- `shiftOne S` is odd if and only if `S` is odd. -/
@[simp, grind =]
theorem isOddPoly_shiftOne_iff (S : (ZMod 2)[X]) : IsOddPoly (shiftOne S) ↔ IsOddPoly S := by
  simp only [isOddPoly_def, eval_shiftOne, zero_add, zmod_two_one_add_one]
  exact and_comm

/-- `shiftOne S` is even if and only if `S` is even. -/
@[simp, grind =]
theorem isEvenPoly_shiftOne_iff (S : (ZMod 2)[X]) : IsEvenPoly (shiftOne S) ↔ IsEvenPoly S := by
  simp only [isEvenPoly_def, isOddPoly_shiftOne_iff]

/-- `shiftOne` swaps `valX` and `valXAddOne`: `valX (shiftOne S) = valXAddOne S`. -/
@[simp, grind =]
theorem valX_shiftOne (S : (ZMod 2)[X]) : valX (shiftOne S) = valXAddOne S := by
  rw [valX_def, valXAddOne_def, shiftOne_def]
  have h : (X + 1 : (ZMod 2)[X]) = C 1 * X + C 1 := by simp
  rw [h, rootMultiplicity_comp_C_mul_X_add_C S 1 1 0 isUnit_one, mul_zero, zero_add]

/-- `shiftOne` swaps `valXAddOne` and `valX`: `valXAddOne (shiftOne S) = valX S`. -/
@[simp, grind =]
theorem valXAddOne_shiftOne (S : (ZMod 2)[X]) : valXAddOne (shiftOne S) = valX S := by
  have h := valX_shiftOne (shiftOne S)
  rwa [shiftOne_shiftOne, eq_comm] at h

/-- `shiftOne` commutes with `oddPart`. -/
@[simp, grind =]
theorem oddPart_shiftOne (S : (ZMod 2)[X]) : oddPart (shiftOne S) = shiftOne (oddPart S) := by
  by_cases hS : S = 0
  · simp [hS]
  have hfac : shiftOne S =
      X ^ valXAddOne S * (X + 1) ^ valX S * shiftOne (oddPart S) := by
    calc
      shiftOne S = shiftOne (X ^ valX S * (X + 1) ^ valXAddOne S * oddPart S) := by
        rw [← eq_X_pow_mul_X_add_one_pow_mul_oddPart S]
      _ = (X + 1) ^ valX S * X ^ valXAddOne S * shiftOne (oddPart S) := by
        rw [shiftOne_mul, shiftOne_mul, shiftOne_pow, shiftOne_pow, shiftOne_X,
          shiftOne_X_add_one]
      _ = X ^ valXAddOne S * (X + 1) ^ valX S * shiftOne (oddPart S) := by ring
  have hodd : IsOddPoly (shiftOne (oddPart S)) :=
    (isOddPoly_shiftOne_iff _).mpr (isOddPoly_oddPart hS)
  exact (valX_valXAddOne_oddPart_unique hodd hfac).2.2

/-- `shiftOne` commutes with `collatzOddStep`. -/
@[simp, grind =]
theorem collatzOddStep_shiftOne (S : (ZMod 2)[X]) :
    collatzOddStep (shiftOne S) = shiftOne (collatzOddStep S) := by
  rw [collatzOddStep_def, collatzOddStep_def, ← oddPart_shiftOne, shiftOne_add, shiftOne_one,
    shiftOne_mul, shiftOne_M]

/-- `shiftOne` commutes with `collatzOddSeq`. -/
@[simp, grind =]
theorem collatzOddSeq_shiftOne (A : (ZMod 2)[X]) (k : ℕ) :
    collatzOddSeq (shiftOne A) k = shiftOne (collatzOddSeq A k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [collatzOddSeq_succ, collatzOddSeq_succ, ih, collatzOddStep_shiftOne]

/-- `shiftOne` commutes with `collatzEvenSeq`. -/
@[simp, grind =]
theorem collatzEvenSeq_shiftOne (A : (ZMod 2)[X]) (k : ℕ) :
    collatzEvenSeq (shiftOne A) k = shiftOne (collatzEvenSeq A k) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [collatzEvenSeq_succ, collatzEvenSeq_succ, collatzOddSeq_shiftOne, shiftOne_add,
      shiftOne_one, shiftOne_mul, shiftOne_M]

/-- `shiftOne` commutes with `collatzSeq`. -/
@[simp, grind =]
theorem collatzSeq_shiftOne (A : (ZMod 2)[X]) (n : ℕ) :
    collatzSeq (shiftOne A) n = shiftOne (collatzSeq A n) := by
  by_cases hn : Even n
  · simp [collatzSeq_def, hn]
  · simp [collatzSeq_def, hn]

/-- `shiftOne` swaps `collatzValX` and `collatzValXAddOne`. -/
@[simp, grind =]
theorem collatzValX_shiftOne (A : (ZMod 2)[X]) (k : ℕ) :
    collatzValX (shiftOne A) k = collatzValXAddOne A k := by
  simp [collatzValX_def, collatzValXAddOne_def]

/-- `shiftOne` swaps `collatzValXAddOne` and `collatzValX`. -/
@[simp, grind =]
theorem collatzValXAddOne_shiftOne (A : (ZMod 2)[X]) (k : ℕ) :
    collatzValXAddOne (shiftOne A) k = collatzValX A k := by
  simp [collatzValX_def, collatzValXAddOne_def]

/-- `shiftOne` preserves `collatzDeg`. -/
@[simp, grind =]
theorem collatzDeg_shiftOne (A : (ZMod 2)[X]) (n : ℕ) :
    collatzDeg (shiftOne A) n = collatzDeg A n := by
  simp [collatzDeg_def]

end ShiftOne

end Papers.arxiv_2308_01181
