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

public import Papers.arxiv_2308_01181.Families
public import Mathlib.Algebra.Polynomial.Reverse

import Mathlib.Tactic.Ring

/-!
# Concrete Degree Tables, Open Conjectures, and Reciprocal Examples

This module formalizes the concrete degree-sequence tables in Sections 3.5--3.10, the open
conjectures and unconditional base cases of Sections 3.9--3.10, and the shift/reciprocal remarks
of Section 3.11 from Gallardo and Rahavandrainy's paper *On Collatz Conjecture for binary
polynomials* (`arXiv:2308.01181`), under standard Lean axioms.

## Main declarations

* `collatzOddDegList`: the finite list of odd Collatz degrees `[deg A_1, deg A_3, ..., 0]`
  displayed in Section 3 tables, together with telescoping and family degree-list identities.
* Tables for Sections 3.5--3.8 (`table35_*`, `table36_*`, `table37_*`, `table38_*`): exact odd
  degree sequences and stopping lengths for `{M ^ n + 1}`, `{M ^ n}`, `{(1 + M) ^ n + 1}`,
  and `{1 + M ^ a * (M + 1) ^ b}` over all tabulated parameters.
* `Family9Conjecture`, `family9_two_pow_collatzLength`, `family9_two_pow_collatzOddDegList`,
  `table39_*`: the open conjecture for `{(M ^ 2 + M + 1) ^ n : n ≥ 2}`, the unconditional
  `n = 2 ^ u` family (including `n = 16`), and verified tables for `n ∈ {9..16}`.
* `TrinomialBlockConjectureLiteral`, `TrinomialBlockConjecture`, `TrinomialLengthConjecture`,
  `trinomialLengthConjecture_of_trinomialBlockConjecture`,
  `trinomialBlockConjectureLiteral_of_trinomialBlockConjecture`, `trinomial_two_*`,
  `trinomial_three_*`, `trinomial_four_*`, `table310_*`: the conjectures for
  `{X ^ n + X + 1 : n ≥ 2}`, the implications between them, unconditional small cases, and
  verified degree tables for `n ∈ {7, 8, 14, 15, 16, 17, 18}`.
* `reciprocalPoly`, `reciprocalPoly_eq_sum`, `eval₂_reciprocalPoly_inv`,
  `reciprocal_not_collatz_commute`, `exists_reciprocal_collatz_mismatch`: the reciprocal
  polynomial `S*(X) = X ^ deg(S) * S(1 / X)` and the explicit Section 3.11 counterexample
  `A = X ^ 8 + X ^ 3 + 1` with `A* = X ^ 8 + X ^ 5 + 1`.

## Source correspondence

* Section 3.5--3.8 tables (`main.tex`, lines 348--362, 379--393,
  418--431, 467--483): `table35_*` through `table38_*`.
* Section 3.9, Conjecture `theofam3` and table (`main.tex`, lines 484--503):
  `Family9Conjecture`, `family9_two_pow_collatzLength`, `table39_*`.
* Section 3.10, Conjectures `proppartcase` and `theorempartcase` and table (`main.tex`, lines
  504--533): `TrinomialBlockConjectureLiteral`, `TrinomialBlockConjecture`,
  `TrinomialLengthConjecture`, `trinomialLengthConjecture_of_trinomialBlockConjecture`,
  `trinomialBlockConjectureLiteral_of_trinomialBlockConjecture`, `table310_*`.
* Section 3.11, Remark `remarques` (`main.tex`, lines 534--538): `collatzOddDegList_shiftOne`,
  `reciprocalPoly`, and `reciprocal_not_collatz_commute`.

## Formalization notes

No source discrepancies occur in the compiled statements or tables of Sections 3.5--3.9 or 3.11.
In Section 3.10:
1. The defining condition `n - 2 ^ (s + 1) ≥ 1` for `s ∈ ℕ` restricts `proppartcase` and
   `theorempartcase` to `n ≥ 3` (at `n = 2`, no `s : ℕ` satisfies `2 ^ (s + 1) < 2`, and over `ℤ`
   the maximal `s = -1` gives `2 ^ (-1) + 1 = 3 / 2 ≠ 2 = ℓ_{X^2+X+1}`); `n = 2` is proved
   unconditionally in `trinomial_two_collatzLength` and documented in `Errata.lean`
   (`erratum_theorempartcase_two`).
2. `TrinomialBlockConjectureLiteral` captures the literal wording of Conjecture `proppartcase`
   (`main.tex`, lines 507--510), whereas `TrinomialBlockConjecture` makes explicit the partition
   and termination clauses (`A_{2^{s+1}+1} = 1`, `A_1 ≠ 1`, `A_3 ≠ 1` for `s ≥ 1`, positive block
   degrees `1 ≤ d`, and exact block ranges `2 ^ t ≤ k < 2 ^ (t + 1)`) implicitly assumed at
   `main.tex`, lines 516--519 to deduce Conjecture `theorempartcase`
   (`trinomialLengthConjecture_of_trinomialBlockConjecture`), and implies
   `TrinomialBlockConjectureLiteral`
   (`trinomialBlockConjectureLiteral_of_trinomialBlockConjecture`).
-/

public section

namespace Papers.arxiv_2308_01181

open Polynomial

section DegreeLists

/-! ### Odd Collatz degree lists and algebraic telescoping lemmas -/

/-- The list of degrees `[deg A_1, deg A_3, ..., 0]` of the odd Collatz iterates of `A`. -/
noncomputable def collatzOddDegList (A : (ZMod 2)[X]) : List ℕ :=
  (collatzOddPrefix A).map Polynomial.natDegree

/-- Definitional unfolding lemma for `collatzOddDegList`. -/
theorem collatzOddDegList_def (A : (ZMod 2)[X]) :
    collatzOddDegList A = (collatzOddPrefix A).map Polynomial.natDegree := by rfl

/-- `collatzOddDegList 0 = []`. -/
@[simp, grind =]
theorem collatzOddDegList_zero : collatzOddDegList 0 = [] := by
  simp [collatzOddDegList_def, collatzOddPrefix_def]

/-- `collatzOddDegList 1 = [0]`. -/
@[simp, grind =]
theorem collatzOddDegList_one : collatzOddDegList 1 = [0] := by
  simp [collatzOddDegList_def, collatzOddPrefix_def]

/-- The length of `collatzOddDegList A` equals `collatzLength A`. -/
@[simp, grind =]
theorem length_collatzOddDegList (A : (ZMod 2)[X]) :
    (collatzOddDegList A).length = collatzLength A := by
  simp [collatzOddDegList_def]

/-- `collatzOddDegList A` as `List.ofFn` over `Fin (collatzLength A)`. -/
theorem collatzOddDegList_eq_ofFn (A : (ZMod 2)[X]) :
    collatzOddDegList A = List.ofFn fun i : Fin (collatzLength A) =>
      (collatzOddSeq A i).natDegree := by
  rw [collatzOddDegList_def, collatzOddPrefix_def, List.map_ofFn]; rfl

/-- Accessing the `i`-th entry of `collatzOddDegList A`. -/
theorem collatzOddDegList_getElem (A : (ZMod 2)[X]) {i : ℕ} (hi : i < collatzLength A) :
    (collatzOddDegList A)[i]'(by simpa [length_collatzOddDegList] using hi) =
      (collatzOddSeq A i).natDegree := by
  simp only [collatzOddDegList_def, collatzOddPrefix_def, List.getElem_map, List.getElem_ofFn]

/-- `collatzOddDegList` is invariant under taking `oddPart`. -/
@[simp, grind =]
theorem collatzOddDegList_oddPart (A : (ZMod 2)[X]) :
    collatzOddDegList (oddPart A) = collatzOddDegList A := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < collatzLength A := by simpa [length_collatzOddDegList] using hi₁
    rw [collatzOddDegList_getElem (oddPart A) (by simpa using hi),
      collatzOddDegList_getElem A hi, collatzOddSeq_def, oddPart_idem, ← collatzOddSeq_def]

/-- `collatzOddDegList` is invariant under `shiftOne`. -/
@[simp, grind =]
theorem collatzOddDegList_shiftOne (A : (ZMod 2)[X]) :
    collatzOddDegList (shiftOne A) = collatzOddDegList A := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < collatzLength A := by simpa [length_collatzOddDegList] using hi₁
    rw [collatzOddDegList_getElem (shiftOne A) (by simpa using hi),
      collatzOddDegList_getElem A hi, collatzOddSeq_shiftOne, natDegree_shiftOne]

/-- Telescoping formula for `collatzOddDegList` when `collatzOddSeq A k = B` and earlier odd
iterates differ from `1`. -/
theorem collatzOddDegList_eq_append_of_collatzOddSeq_eq {A B : (ZMod 2)[X]} (hA : A ≠ 0)
    {k : ℕ} (hk : ∀ j < k, collatzOddSeq A j ≠ 1) (heq : collatzOddSeq A k = B) :
    collatzOddDegList A =
      (List.ofFn fun i : Fin k => (collatzOddSeq A i).natDegree) ++ collatzOddDegList B := by
  have hlen : collatzLength A = k + collatzLength B :=
    collatzLength_eq_add_of_collatzOddSeq_eq hA hk heq
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi₁ _
    have hi : i < collatzLength A := by simpa [length_collatzOddDegList] using hi₁
    rw [collatzOddDegList_getElem A hi]
    rcases Nat.lt_or_ge i k with hik | hki
    · rw [List.getElem_append_left (by simp [hik])]; simp
    · rw [List.getElem_append_right (by simp [hki])]
      have hiB : i - k < collatzLength B := by rw [hlen] at hi; omega
      simp only [List.length_ofFn]
      rw [collatzOddDegList_getElem B hiB, ← heq, ← collatzOddSeq_shift hA k (i - k),
        Nat.add_sub_of_le hki]

/-- Single-step cons decomposition of `collatzOddDegList` when `oddPart A ≠ 1`. -/
theorem collatzOddDegList_eq_cons_of_ne_one {A : (ZMod 2)[X]} (hA : A ≠ 0)
    (hodd : oddPart A ≠ 1) :
    collatzOddDegList A =
      (oddPart A).natDegree :: collatzOddDegList (collatzOddStep (oddPart A)) := by
  have hk : ∀ j < 1, collatzOddSeq A j ≠ 1 := fun j hj => by
    have hj0 : j = 0 := by omega
    subst hj0
    simpa using hodd
  have heq : collatzOddSeq A 1 = collatzOddStep (oddPart A) := by
    rw [collatzOddSeq_succ, collatzOddSeq_zero]
  simpa using collatzOddDegList_eq_append_of_collatzOddSeq_eq hA hk heq

/-- Master degree-list telescoping for a `(1 + M)`-chain `1 + M ^ a * (1 + M) ^ b * S`. -/
theorem collatzOddDegList_one_add_M_pow_mul_one_add_M_pow_mul (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {S : (ZMod 2)[X]} (hS : S ≠ 0) :
    collatzOddDegList (1 + M ^ a * (1 + M) ^ b * S) =
      List.replicate b (2 * (a + b) + S.natDegree) ++
        collatzOddDegList (1 + M ^ (a + b) * S) := by
  have hA : 1 + M ^ a * (1 + M) ^ b * S ≠ 0 :=
    (isOddPoly_one_add_M_pow_mul_one_add_M_pow_mul a hb S).ne_zero
  have happ := collatzOddDegList_eq_append_of_collatzOddSeq_eq hA
    (fun _ hk => collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_ne_one a hb hS hk)
    (collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_stop a hb S)
  rw [happ, collatzOddDegList_oddPart]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < b := by simpa using hi₁
    simp only [List.getElem_ofFn, List.getElem_replicate]
    exact collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_natDegree a hb hS hi

/-- Special case `S = 1` of degree-list telescoping for `(1 + M)`-chains. -/
theorem collatzOddDegList_one_add_M_pow_mul_one_add_M_pow (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    collatzOddDegList (1 + M ^ a * (1 + M) ^ b) =
      List.replicate b (2 * (a + b)) ++ collatzOddDegList (M ^ (a + b) + 1) := by
  have h := collatzOddDegList_one_add_M_pow_mul_one_add_M_pow_mul a hb (S := 1) one_ne_zero
  simpa [add_comm 1 (M ^ (a + b))] using h

/-- Section 3.1 degree list for `mGeomSum (2 ^ r)` (`r ≥ 1`). -/
theorem family1_collatzOddDegList {r : ℕ} (hr : 1 ≤ r) :
    collatzOddDegList (mGeomSum (2 ^ r)) = List.replicate (2 ^ r - 1) (2 * 2 ^ r) ++ [0] := by
  have h2r : 2 ≤ 2 ^ r := by
    calc 2 = 2 ^ 1 := by simp
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hne : ∀ j < 2 ^ r - 1, collatzOddSeq (mGeomSum (2 ^ r)) j ≠ 1 := by
    intro j hj h1
    have hdeg := family1_collatzOddSeq_natDegree hr (by omega : j ≤ 2 ^ r - 2)
    rw [h1, natDegree_one, natDegree_mGeomSum] at hdeg; omega
  rw [collatzOddDegList_eq_append_of_collatzOddSeq_eq (mGeomSum_ne_zero _) hne
    (family1_collatzOddSeq_term hr), collatzOddDegList_one]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < 2 ^ r - 1 := by simpa using hi₁
    simp only [List.getElem_ofFn, List.getElem_replicate]
    rw [family1_collatzOddSeq_natDegree hr (by omega), natDegree_mGeomSum]

/-- Section 3.6 degree list reduction for `M ^ n` (`1 ≤ n`). -/
theorem collatzOddDegList_M_pow_of_pos {n : ℕ} (hn : 1 ≤ n) :
    collatzOddDegList (M ^ n) = (2 * n) :: collatzOddDegList (M ^ (n + 1) + 1) := by
  have hodd : IsOddPoly (M ^ n) := isOddPoly_M.pow n
  have hne : oddPart (M ^ n) ≠ 1 := by
    rw [oddPart_of_isOddPoly hodd]
    intro h1; have hdeg := congr_arg Polynomial.natDegree h1
    rw [monic_M.natDegree_pow, natDegree_M, natDegree_one] at hdeg; omega
  rw [collatzOddDegList_eq_cons_of_ne_one hodd.ne_zero hne, oddPart_of_isOddPoly hodd,
    monic_M.natDegree_pow, natDegree_M, mul_comm n 2, collatzOddStep_def, ← pow_succ',
    add_comm 1 (M ^ (n + 1)), collatzOddDegList_oddPart]

/-- Section 3.7 degree list reduction for `(1 + M) ^ n + 1` (`1 ≤ n`). -/
theorem collatzOddDegList_one_add_M_pow_add_one {n : ℕ} (hn : 1 ≤ n) :
    collatzOddDegList ((1 + M) ^ n + 1) =
      List.replicate n (2 * n) ++ collatzOddDegList (M ^ n + 1) := by
  have heq : (1 + M) ^ n + 1 = 1 + M ^ 0 * (1 + M) ^ n := by ring
  rw [heq, collatzOddDegList_one_add_M_pow_mul_one_add_M_pow 0 hn, zero_add]

/-- Section 3.8 degree list reduction for `1 + M ^ a * (M + 1) ^ b` (`1 ≤ b`). -/
theorem collatzOddDegList_family8_eq (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    collatzOddDegList (1 + M ^ a * (M + 1) ^ b) =
      List.replicate b (2 * (a + b)) ++ collatzOddDegList (M ^ (a + b) + 1) := by
  rw [add_comm M 1]; exact collatzOddDegList_one_add_M_pow_mul_one_add_M_pow a hb

/-- For any `r : ℕ`, `collatzOddDegList (M ^ (2 ^ r) + 1) = [0]`. -/
theorem collatzOddDegList_M_pow_two_pow_add_one (r : ℕ) :
    collatzOddDegList (M ^ (2 ^ r) + 1) = [0] := by
  rw [add_comm (M ^ (2 ^ r)) 1, ← one_add_pow_two_pow, ← collatzOddDegList_oddPart,
    oddPart_one_add_M_pow, collatzOddDegList_one]

/-- For `2 ≤ r`, `collatzOddDegList (M ^ (2 ^ r - 1) + 1) = [2 * (2 ^ r - 2), 0]`. -/
theorem collatzOddDegList_M_pow_two_pow_sub_one_add_one {r : ℕ} (hr : 2 ≤ r) :
    collatzOddDegList (M ^ (2 ^ r - 1) + 1) = [2 * (2 ^ r - 2), 0] := by
  have h2r : 4 ≤ 2 ^ r := by
    calc 4 = 2 ^ 2 := by simp
    _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have h2r_eq : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have heven : Even (2 ^ r - 2) := ⟨2 ^ (r - 1) - 1, by omega⟩
  have hodd_m : IsOddPoly (mGeomSum (2 ^ r - 2)) := isOddPoly_mGeomSum_of_even heven
  have heq : M ^ (2 ^ r - 1) + 1 = (1 + M) * mGeomSum (2 ^ r - 2) := by
    rw [one_add_M_mul_mGeomSum, show 2 ^ r - 2 + 1 = 2 ^ r - 1 by omega, add_comm]
  have hodd : oddPart (M ^ (2 ^ r - 1) + 1) = mGeomSum (2 ^ r - 2) := by
    rw [heq, oddPart_mul, show oddPart (1 + M) = 1 by simpa using oddPart_one_add_M_pow 1,
      one_mul, oddPart_of_isOddPoly hodd_m]
  have hne : ∀ j < 1, collatzOddSeq (mGeomSum (2 ^ r - 2)) j ≠ 1 := fun j hj h1 => by
    have hj0 : j = 0 := by omega
    subst hj0
    rw [collatzOddSeq_zero, oddPart_of_isOddPoly hodd_m] at h1
    have hdeg := congr_arg Polynomial.natDegree h1
    rw [natDegree_mGeomSum, natDegree_one] at hdeg; omega
  have hstep : collatzOddSeq (mGeomSum (2 ^ r - 2)) 1 = 1 := by
    rw [collatzOddSeq_succ, collatzOddSeq_zero, oddPart_of_isOddPoly hodd_m, collatzOddStep_def,
      ← mGeomSum_succ_shift, show 2 ^ r - 2 + 1 = 2 ^ r - 1 by omega, mGeomSum_two_pow_sub_one,
      oddPart_one_add_M_pow]
  rw [← collatzOddDegList_oddPart, hodd,
    collatzOddDegList_eq_append_of_collatzOddSeq_eq (mGeomSum_ne_zero _) hne hstep,
    collatzOddDegList_one]
  simp [collatzOddSeq_zero, oddPart_of_isOddPoly hodd_m, natDegree_mGeomSum]

private theorem length_and_degList_of_degList {A : (ZMod 2)[X]} (d : List ℕ)
    (h : collatzOddDegList A = d) : collatzLength A = d.length ∧ collatzOddDegList A = d :=
  ⟨by rw [← length_collatzOddDegList, h], h⟩

end DegreeLists

section NibbleVerifier

/-! ### Private nibble-packed binary polynomial certificate verifier -/

private abbrev B4 := Bool × Bool × Bool × Bool
private def x0 : B4 := (false, false, false, false)
private def x1 : B4 := (true, false, false, false)
private def x2 : B4 := (false, true, false, false)
private def x3 : B4 := (true, true, false, false)
private def x4 : B4 := (false, false, true, false)
private def x5 : B4 := (true, false, true, false)
private def x6 : B4 := (false, true, true, false)
private def x7 : B4 := (true, true, true, false)
private def x8 : B4 := (false, false, false, true)
private def x9 : B4 := (true, false, false, true)
private def xa : B4 := (false, true, false, true)
private def xb : B4 := (true, true, false, true)
private def xc : B4 := (false, false, true, true)
private def xd : B4 := (true, false, true, true)
private def xe : B4 := (false, true, true, true)
private def xf : B4 := (true, true, true, true)
private noncomputable def toPolyB4 (a : B4) : (ZMod 2)[X] :=
  cond a.1 1 0 + cond a.2.1 X 0 + cond a.2.2.1 (X ^ 2) 0 + cond a.2.2.2 (X ^ 3) 0
private noncomputable def toPoly4 : List B4 → (ZMod 2)[X]
  | [] => 0
  | a :: as => toPolyB4 a + X ^ 4 * toPoly4 as
private def add4 (a b : B4) : B4 :=
  (xor a.1 b.1, xor a.2.1 b.2.1, xor a.2.2.1 b.2.2.1, xor a.2.2.2 b.2.2.2)
private def bAdd4 : List B4 → List B4 → List B4
  | [], ys => ys
  | x :: xs, ys =>
    match ys with
    | [] => x :: xs
    | y :: ys => add4 x y :: bAdd4 xs ys
private def shift1Aux : Bool → List B4 → List B4
  | c, [] => if c then [(c, false, false, false)] else []
  | c, a :: as => (c, a.1, a.2.1, a.2.2.1) :: shift1Aux a.2.2.2 as
private def bMulX4 (xs : List B4) : List B4 := shift1Aux false xs
private def bMulM4 (xs : List B4) : List B4 := let s1 := bMulX4 xs; bAdd4 xs (bAdd4 s1 (bMulX4 s1))
private def bMulM24 (xs : List B4) : List B4 := bAdd4 xs (bAdd4 (bMulX4 xs) (x0 :: xs))
private def bPowM4 : ℕ → List B4
  | 0 => [x1]
  | n + 1 => bMulM4 (bPowM4 n)
private def bPowM24 : ℕ → List B4
  | 0 => [x1]
  | n + 1 => bMulM24 (bPowM24 n)
private def bPowX4 : ℕ → List B4
  | 0 => [x1]
  | n + 1 => bMulX4 (bPowX4 n)
private def bMulX1_4 (xs : List B4) : List B4 := bAdd4 xs (bMulX4 xs)
private def bMulPowX4 : ℕ → List B4 → List B4
  | 0, xs => xs
  | a + 1, xs => bMulPowX4 a (bMulX4 xs)
private def bMulPowX1_4 : ℕ → List B4 → List B4
  | 0, xs => xs
  | b + 1, xs => bMulPowX1_4 b (bMulX1_4 xs)
private def bEval0_4 : List B4 → Bool | [] => false | a :: _ => a.1
private def parity4 (a : B4) : Bool := xor (xor a.1 a.2.1) (xor a.2.2.1 a.2.2.2)
private def bEval1Acc4 (acc : Bool) : List B4 → Bool
  | [] => acc
  | a :: as => bEval1Acc4 (xor acc (parity4 a)) as
private def bIsOdd4 (xs : List B4) : Bool := bEval0_4 xs && bEval1Acc4 false xs
private def eq4 (a b : B4) : Bool :=
  !(xor a.1 b.1) && !(xor a.2.1 b.2.1) && !(xor a.2.2.1 b.2.2.1) && !(xor a.2.2.2 b.2.2.2)
private def bEqZero4 : List B4 → Bool
  | [] => true
  | x :: xs => eq4 x x0 && bEqZero4 xs
private def bEq4 : List B4 → List B4 → Bool
  | [], ys => bEqZero4 ys
  | x :: xs, ys =>
    match ys with
    | [] => bEqZero4 (x :: xs)
    | y :: ys => eq4 x y && bEq4 xs ys
private def deg4 (a : B4) : ℕ :=
  if a.2.2.2 then 3 else if a.2.2.1 then 2 else if a.2.1 then 1 else 0
private def bDegOpt4 : List B4 → Option ℕ
  | [] => none
  | a :: as =>
    match bDegOpt4 as with
    | some d => some (d + 4)
    | none => if eq4 a x0 then none else some (deg4 a)
private def checkStep4 (s : List B4) (a b : ℕ) (s' : List B4) : Bool :=
  bIsOdd4 s' && bEq4 (bAdd4 [x1] (bMulM4 s)) (bMulPowX4 a (bMulPowX1_4 b s'))
private def checkSteps4 : List B4 → List (ℕ × ℕ × List B4) → List ℕ → Bool
  | s, [], degs => bEq4 s [x1] && (degs == [0])
  | s, (a, b, s') :: rest, ds =>
    match ds with
    | [] => false
    | d :: ds =>
      (d != 0) && (bDegOpt4 s == some d) && checkStep4 s a b s' && checkSteps4 s' rest ds
private def checkCert4 (init : List B4) (a0 b0 : ℕ) (s0 : List B4)
    (steps : List (ℕ × ℕ × List B4)) (degs : List ℕ) : Bool :=
  bIsOdd4 s0 && bEq4 init (bMulPowX4 a0 (bMulPowX1_4 b0 s0)) && checkSteps4 s0 steps degs

private theorem poly_cond_xor (a b : Bool) (P : (ZMod 2)[X]) :
    cond (xor a b) P 0 = cond a P 0 + cond b P 0 := by
  cases a <;> cases b <;> simp [char_two_add_self]
private theorem toPolyB4_add4 (a b : B4) : toPolyB4 (add4 a b) = toPolyB4 a + toPolyB4 b := by
  simp only [add4, toPolyB4, poly_cond_xor]; ring
private theorem toPoly4_x1 : toPoly4 [x1] = 1 := by simp [toPoly4, toPolyB4, x1]
private theorem toPoly4_x3 : toPoly4 [x3] = X + 1 := by simp [toPoly4, toPolyB4, x3]; ring
private theorem toPoly4_x9 : toPoly4 [x9] = X ^ 3 + 1 := by simp [toPoly4, toPolyB4, x9]; ring
private theorem toPoly4_x1_x2 : toPoly4 [x1, x2] = X ^ 5 + 1 := by
  simp [toPoly4, toPolyB4, x1, x2]; ring
private theorem toPoly4_bAdd4 (xs ys : List B4) :
    toPoly4 (bAdd4 xs ys) = toPoly4 xs + toPoly4 ys := by
  induction xs generalizing ys with
  | nil => simp [bAdd4, toPoly4]
  | cons x xs ih =>
    cases ys with
    | nil => simp [bAdd4, toPoly4]
    | cons y ys => simp only [bAdd4, toPoly4, toPolyB4_add4, ih]; ring
private theorem toPoly4_shift1Aux (c : Bool) (xs : List B4) :
    toPoly4 (shift1Aux c xs) = cond c 1 0 + X * toPoly4 xs := by
  induction xs generalizing c with
  | nil => cases c <;> simp [shift1Aux, toPoly4, toPolyB4]
  | cons a as ih =>
    rcases a with ⟨a0, a1, a2, a3⟩
    cases a0 <;> cases a1 <;> cases a2 <;> cases a3 <;>
      simp [shift1Aux, toPoly4, ih, toPolyB4] <;> ring
private theorem toPoly4_bMulX4 (xs : List B4) : toPoly4 (bMulX4 xs) = X * toPoly4 xs := by
  simpa [bMulX4] using toPoly4_shift1Aux false xs
private theorem toPoly4_bMulM4 (xs : List B4) : toPoly4 (bMulM4 xs) = M * toPoly4 xs := by
  simp only [bMulM4, toPoly4_bAdd4, toPoly4_bMulX4, M_def]; ring
private theorem M_sq_add_M_add_one_eq : M ^ 2 + M + 1 = X ^ 4 + X + 1 := by
  have hm : M = X ^ 2 + (X + 1) := by rw [M_def, add_assoc]
  rw [hm, add_pow_two, add_pow_two, one_pow]
  calc (X ^ 2) ^ 2 + (X ^ 2 + 1) + (X ^ 2 + (X + 1)) + 1
      = X ^ 4 + X + (X ^ 2 + X ^ 2) + ((1 : (ZMod 2)[X]) + 1 + 1) := by ring
    _ = X ^ 4 + X + 1 := by
      rw [char_two_add_self (X ^ 2), add_zero, char_two_add_self (1 : (ZMod 2)[X]), zero_add]
private theorem toPoly4_bMulM24 (xs : List B4) :
    toPoly4 (bMulM24 xs) = (M ^ 2 + M + 1) * toPoly4 xs := by
  simp [bMulM24, toPoly4_bAdd4, toPoly4_bMulX4, toPoly4, toPolyB4, x0, M_sq_add_M_add_one_eq]
  ring
private theorem toPoly4_bPowM4 (n : ℕ) : toPoly4 (bPowM4 n) = M ^ n := by
  induction n with
  | zero => exact toPoly4_x1
  | succ n ih => rw [bPowM4, toPoly4_bMulM4, ih, pow_succ']
private theorem toPoly4_bPowM24 (n : ℕ) : toPoly4 (bPowM24 n) = (M ^ 2 + M + 1) ^ n := by
  induction n with
  | zero => exact toPoly4_x1
  | succ n ih => rw [bPowM24, toPoly4_bMulM24, ih, pow_succ' _ n]
private theorem toPoly4_bPowX4 (n : ℕ) : toPoly4 (bPowX4 n) = X ^ n := by
  induction n with
  | zero => exact toPoly4_x1
  | succ n ih => rw [bPowX4, toPoly4_bMulX4, ih, pow_succ']
private theorem toPoly4_bMulX1_4 (xs : List B4) :
    toPoly4 (bMulX1_4 xs) = (X + 1) * toPoly4 xs := by
  simp only [bMulX1_4, toPoly4_bAdd4, toPoly4_bMulX4]; ring
private theorem toPoly4_bMulPowX4 (a : ℕ) (xs : List B4) :
    toPoly4 (bMulPowX4 a xs) = X ^ a * toPoly4 xs := by
  induction a generalizing xs with
  | zero => simp [bMulPowX4]
  | succ a ih => rw [bMulPowX4, ih, toPoly4_bMulX4, pow_succ]; ring
private theorem toPoly4_bMulPowX1_4 (b : ℕ) (xs : List B4) :
    toPoly4 (bMulPowX1_4 b xs) = (X + 1) ^ b * toPoly4 xs := by
  induction b generalizing xs with
  | zero => simp [bMulPowX1_4]
  | succ b ih => rw [bMulPowX1_4, ih, toPoly4_bMulX1_4, pow_succ]; ring
private theorem eval_zero_cond_zero (c : Bool) {p : (ZMod 2)[X]} (hp : p.eval 0 = 0) :
    (cond c p 0).eval 0 = 0 := by cases c <;> simp [hp]
private theorem eval_zero_toPolyB4 (a : B4) :
    (toPolyB4 a).eval 0 = cond a.1 1 0 := by
  rcases a with ⟨a0, a1, a2, a3⟩
  rw [toPolyB4, eval_add, eval_add, eval_add,
    eval_zero_cond_zero a1 (by simp), eval_zero_cond_zero a2 (by simp),
    eval_zero_cond_zero a3 (by simp)]
  cases a0 <;> simp
private theorem eval_zero_toPoly4 (xs : List B4) :
    (toPoly4 xs).eval 0 = cond (bEval0_4 xs) 1 0 := by
  cases xs with
  | nil => simp [bEval0_4, toPoly4]
  | cons a as =>
    rcases a with ⟨a0, a1, a2, a3⟩; cases a0 <;> simp [bEval0_4, toPoly4, eval_zero_toPolyB4]
private theorem zmod_cond_xor (a b : Bool) :
    cond (xor a b) (1 : ZMod 2) 0 = cond a 1 0 + cond b 1 0 := by cases a <;> cases b <;> decide
private theorem eval_one_cond (c : Bool) {p : (ZMod 2)[X]} (hp : p.eval 1 = 1) :
    (cond c p 0).eval 1 = cond c 1 0 := by cases c <;> simp [hp]
private theorem eval_one_toPolyB4 (a : B4) :
    (toPolyB4 a).eval 1 = cond (parity4 a) 1 0 := by
  rw [toPolyB4, eval_add, eval_add, eval_add,
    eval_one_cond a.1 (by simp), eval_one_cond a.2.1 (by simp),
    eval_one_cond a.2.2.1 (by simp), eval_one_cond a.2.2.2 (by simp),
    parity4, zmod_cond_xor, zmod_cond_xor, zmod_cond_xor, add_assoc]
private theorem bEval1Acc4_eq (acc : Bool) (xs : List B4) :
    bEval1Acc4 acc xs = xor acc (bEval1Acc4 false xs) := by
  induction xs generalizing acc with
  | nil => cases acc <;> simp [bEval1Acc4]
  | cons a as ih =>
    simp only [bEval1Acc4]
    rw [ih (xor acc (parity4 a)), ih (xor false (parity4 a)), Bool.false_xor, Bool.xor_assoc]
private theorem eval_one_toPoly4 (xs : List B4) :
    (toPoly4 xs).eval 1 = cond (bEval1Acc4 false xs) 1 0 := by
  induction xs with
  | nil => simp [toPoly4, bEval1Acc4]
  | cons a as ih =>
    rw [toPoly4, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, eval_one_toPolyB4, ih,
      bEval1Acc4, bEval1Acc4_eq (xor false (parity4 a)) as, Bool.false_xor]
    exact (zmod_cond_xor (parity4 a) (bEval1Acc4 false as)).symm
private theorem isOddPoly_of_bIsOdd4 {xs : List B4} (h : bIsOdd4 xs = true) :
    IsOddPoly (toPoly4 xs) := by
  simp only [bIsOdd4, Bool.and_eq_true] at h
  rw [isOddPoly_def, eval_zero_toPoly4, eval_one_toPoly4, h.1, h.2]
  exact ⟨rfl, rfl⟩
private theorem eq_of_not_xor {a b : Bool} (h : !(xor a b) = true) : a = b := by
  cases a <;> cases b <;> simp_all
private theorem eq4_eq {a b : B4} (h : eq4 a b = true) : a = b := by
  rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
  simp only [eq4, Bool.and_eq_true] at h
  obtain ⟨⟨⟨h0, h1⟩, h2⟩, h3⟩ := h
  simp only [eq_of_not_xor h0, eq_of_not_xor h1, eq_of_not_xor h2, eq_of_not_xor h3]
private theorem toPoly4_eq_zero_of_bEqZero4 {xs : List B4} (h : bEqZero4 xs = true) :
    toPoly4 xs = 0 := by
  induction xs with
  | nil => simp [toPoly4]
  | cons a as ih =>
    simp only [bEqZero4, Bool.and_eq_true] at h
    rw [toPoly4, eq4_eq h.1, ih h.2]; simp [toPolyB4, x0]
private theorem toPoly4_eq_of_bEq4 {xs ys : List B4} (h : bEq4 xs ys = true) :
    toPoly4 xs = toPoly4 ys := by
  induction xs generalizing ys with
  | nil => rw [bEq4] at h; rw [toPoly4, toPoly4_eq_zero_of_bEqZero4 h]
  | cons x xs ih =>
    cases ys with
    | nil => rw [bEq4] at h; rw [toPoly4_eq_zero_of_bEqZero4 h, toPoly4]
    | cons y ys =>
      simp only [bEq4, Bool.and_eq_true] at h; rw [toPoly4, toPoly4, eq4_eq h.1, ih h.2]
private theorem deg_add_lt {p q : (ZMod 2)[X]} {d : WithBot ℕ}
    (hp : p.degree < d) (hq : q.degree < d) : (p + q).degree < d :=
  (degree_add_le p q).trans_lt (max_lt hp hq)
private theorem deg_cond_lt {c : Bool} {p : (ZMod 2)[X]} {d : WithBot ℕ} (hp : p.degree < d) :
    (cond c p 0).degree < d := by cases c <;> [exact bot_le.trans_lt hp; exact hp]

private theorem toPolyB4_degree_lt_four (a : B4) : (toPolyB4 a).degree < (4 : ℕ) := by
  rw [toPolyB4]
  refine deg_add_lt (deg_add_lt (deg_add_lt ?_ ?_) ?_) ?_
  · exact deg_cond_lt (by rw [degree_one]; exact_mod_cast (by omega : 0 < 4))
  · exact deg_cond_lt (by rw [degree_X]; exact_mod_cast (by omega : 1 < 4))
  · exact deg_cond_lt (by rw [degree_X_pow]; exact_mod_cast (by omega : 2 < 4))
  · exact deg_cond_lt (by rw [degree_X_pow]; exact_mod_cast (by omega : 3 < 4))

private theorem ne_zero_of_degree_add_lt {p q : (ZMod 2)[X]} {k : ℕ}
    (hq : q.degree = (k : WithBot ℕ)) (hlt : p.degree < q.degree) : p + q ≠ 0 := by
  intro h0
  have hd := degree_add_eq_right_of_degree_lt hlt
  rw [h0, degree_zero, hq] at hd
  exact WithBot.bot_ne_coe hd

private theorem toPolyB4_spec (a : B4) :
    if eq4 a x0 then toPolyB4 a = 0 else toPolyB4 a ≠ 0 ∧ (toPolyB4 a).natDegree = deg4 a := by
  rcases a with ⟨a0, a1, a2, a3⟩
  have d0 : ∀ c : Bool, (cond c (1 : (ZMod 2)[X]) 0).degree < (1 : WithBot ℕ) :=
    fun c => deg_cond_lt (by rw [degree_one]; exact_mod_cast (by omega : 0 < 1))
  have d1 : ∀ c : Bool, (cond c (X : (ZMod 2)[X]) 0).degree < (2 : WithBot ℕ) :=
    fun c => deg_cond_lt (by rw [degree_X]; exact_mod_cast (by omega : 1 < 2))
  have d2 : ∀ c : Bool, (cond c (X ^ 2 : (ZMod 2)[X]) 0).degree < (3 : WithBot ℕ) :=
    fun c => deg_cond_lt (by rw [degree_X_pow]; exact_mod_cast (by omega : 2 < 3))
  cases a3
  · cases a2
    · cases a1
      · cases a0 <;> simp [eq4, x0, toPolyB4, deg4]
      · have hlt : (cond a0 (1 : (ZMod 2)[X]) 0).degree < (X : (ZMod 2)[X]).degree := by
          rw [degree_X]; exact d0 a0
        have hne := ne_zero_of_degree_add_lt degree_X hlt
        have hdeg : (cond a0 (1 : (ZMod 2)[X]) 0 + X).natDegree = 1 :=
          (natDegree_add_eq_right_of_degree_lt hlt).trans natDegree_X
        rw [ite_eq_right (by cases a0 <;> decide)]
        simp only [toPolyB4, deg4, Bool.cond_false, add_zero]
        exact ⟨hne, hdeg⟩
    · have hlt : (cond a0 (1 : (ZMod 2)[X]) 0 + cond a1 X 0).degree <
          (X ^ 2 : (ZMod 2)[X]).degree := by
        rw [degree_X_pow]
        exact deg_add_lt ((d0 a0).trans (by exact_mod_cast (by omega : 1 < 2))) (d1 a1)
      have hne := ne_zero_of_degree_add_lt (degree_X_pow 2) hlt
      have hdeg : (cond a0 (1 : (ZMod 2)[X]) 0 + cond a1 X 0 + X ^ 2).natDegree = 2 :=
        (natDegree_add_eq_right_of_degree_lt hlt).trans (natDegree_X_pow 2)
      rw [ite_eq_right (by cases a0 <;> cases a1 <;> decide)]
      simp only [toPolyB4, deg4, Bool.cond_false, add_zero]
      exact ⟨hne, hdeg⟩
  · have hlt : (cond a0 (1 : (ZMod 2)[X]) 0 + cond a1 X 0 + cond a2 (X ^ 2) 0).degree <
        (X ^ 3 : (ZMod 2)[X]).degree := by
      rw [degree_X_pow]
      exact deg_add_lt (deg_add_lt
        ((d0 a0).trans (by exact_mod_cast (by omega : 1 < 3)))
        ((d1 a1).trans (by exact_mod_cast (by omega : 2 < 3)))) (d2 a2)
    have hne := ne_zero_of_degree_add_lt (degree_X_pow 3) hlt
    have hdeg : (cond a0 (1 : (ZMod 2)[X]) 0 + cond a1 X 0 + cond a2 (X ^ 2) 0 +
        X ^ 3).natDegree = 3 :=
      (natDegree_add_eq_right_of_degree_lt hlt).trans (natDegree_X_pow 3)
    rw [ite_eq_right (by cases a0 <;> cases a1 <;> cases a2 <;> decide)]
    simp only [toPolyB4, deg4, Bool.cond_true]
    exact ⟨hne, hdeg⟩

private theorem bDegOpt4_sound (xs : List B4) :
    match bDegOpt4 xs with
    | none => toPoly4 xs = 0
    | some d => toPoly4 xs ≠ 0 ∧ (toPoly4 xs).natDegree = d := by
  induction xs with
  | nil => simp [bDegOpt4, toPoly4]
  | cons a as ih =>
    rw [bDegOpt4]
    cases h : bDegOpt4 as with
    | none =>
      rw [h] at ih
      have hspec := toPolyB4_spec a
      by_cases ha : eq4 a x0 = true
      · rw [ite_eq_left ha] at hspec; simp [ha, toPoly4, ih, hspec]
      · have hfa : eq4 a x0 = false := Bool.eq_false_iff.mpr ha
        rw [ite_eq_right ha] at hspec; simp [hfa, toPoly4, ih, hspec]
    | some d =>
      rw [h] at ih
      obtain ⟨hne, hdeg⟩ := ih
      have hxd : (X ^ 4 * toPoly4 as).degree = ((d + 4 : ℕ) : WithBot ℕ) := by
        rw [degree_eq_natDegree (mul_ne_zero (pow_ne_zero 4 X_ne_zero) hne),
          (monic_X.pow 4).natDegree_mul' hne, monic_X.natDegree_pow, natDegree_X, mul_one, hdeg,
          add_comm]
      have hlt : (toPolyB4 a).degree < (X ^ 4 * toPoly4 as).degree := by
        refine (toPolyB4_degree_lt_four a).trans_le ?_
        rw [hxd]; exact WithBot.coe_le_coe.mpr (Nat.le_add_left 4 d)
      refine ⟨ne_zero_of_degree_add_lt hxd hlt, ?_⟩
      rw [toPoly4, natDegree_add_eq_right_of_degree_lt hlt, (monic_X.pow 4).natDegree_mul' hne,
        monic_X.natDegree_pow, natDegree_X, mul_one, hdeg, add_comm]

private theorem checkStep4_sound {s : List B4} {a b : ℕ} {s' : List B4}
    (h : checkStep4 s a b s' = true) :
    IsOddPoly (toPoly4 s') ∧ collatzOddStep (toPoly4 s) = toPoly4 s' := by
  simp only [checkStep4, Bool.and_eq_true] at h
  have hs' : IsOddPoly (toPoly4 s') := isOddPoly_of_bIsOdd4 h.1
  have heq : 1 + M * toPoly4 s = X ^ a * (X + 1) ^ b * toPoly4 s' := by
    have hpoly := toPoly4_eq_of_bEq4 h.2
    rwa [toPoly4_bAdd4, toPoly4_x1, toPoly4_bMulM4, toPoly4_bMulPowX4, toPoly4_bMulPowX1_4,
      ← mul_assoc] at hpoly
  refine ⟨hs', ?_⟩
  rw [collatzOddStep_def]; exact (valX_valXAddOne_oddPart_unique hs' heq).2.2

private theorem checkSteps4_sound :
    ∀ (steps : List (ℕ × ℕ × List B4)) (s : List B4) (degs : List ℕ),
      IsOddPoly (toPoly4 s) →
      checkSteps4 s steps degs = true →
      collatzLength (toPoly4 s) = degs.length ∧ collatzOddDegList (toPoly4 s) = degs
  | [], s, degs, _, h => by
    simp only [checkSteps4, Bool.and_eq_true, beq_iff_eq] at h
    have hs1 : toPoly4 s = 1 := (toPoly4_eq_of_bEq4 h.1).trans toPoly4_x1
    rw [hs1, h.2]; simp
  | _ :: _, _, [], _, h => by simp [checkSteps4] at h
  | (_, _, s') :: rest, s, d :: ds, hs_odd, h => by
    simp only [checkSteps4, Bool.and_eq_true, bne_iff_ne, ne_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨hd0, hdeg⟩, hstep⟩, hrest⟩ := h
    have hspec := bDegOpt4_sound s
    rw [hdeg] at hspec
    obtain ⟨_, hsdeg⟩ := hspec
    have hs_ne_one : toPoly4 s ≠ 1 := by
      intro h1; rw [h1, natDegree_one] at hsdeg; exact hd0 hsdeg.symm
    obtain ⟨hs'_odd, hnext⟩ := checkStep4_sound hstep
    obtain ⟨ih_len, ih_degs⟩ := checkSteps4_sound rest s' ds hs'_odd hrest
    refine ⟨?_, ?_⟩
    · rw [collatzLength_eq_succ_collatzOddStep_of_isOddPoly hs_odd hs_ne_one, hnext, ih_len]; simp
    · rw [collatzOddDegList_eq_cons_of_ne_one hs_odd.ne_zero
          (by rwa [oddPart_of_isOddPoly hs_odd]),
        oddPart_of_isOddPoly hs_odd, hnext, hsdeg, ih_degs]

private theorem checkCert4_sound {init s0 : List B4} {a0 b0 : ℕ}
    {steps : List (ℕ × ℕ × List B4)} {degs : List ℕ}
    (h : checkCert4 init a0 b0 s0 steps degs = true) :
    collatzLength (toPoly4 init) = degs.length ∧ collatzOddDegList (toPoly4 init) = degs := by
  simp only [checkCert4, Bool.and_eq_true] at h
  obtain ⟨⟨hs0_odd_b, hinit_b⟩, hsteps⟩ := h
  have hs0_odd : IsOddPoly (toPoly4 s0) := isOddPoly_of_bIsOdd4 hs0_odd_b
  have hinit : toPoly4 init = X ^ a0 * (X + 1) ^ b0 * toPoly4 s0 := by
    have hpoly := toPoly4_eq_of_bEq4 hinit_b
    rwa [toPoly4_bMulPowX4, toPoly4_bMulPowX1_4, ← mul_assoc] at hpoly
  have hodd : oddPart (toPoly4 init) = toPoly4 s0 :=
    (valX_valXAddOne_oddPart_unique hs0_odd hinit).2.2
  have hres := checkSteps4_sound steps s0 degs hs0_odd hsteps
  rw [← collatzLength_oddPart (toPoly4 init), ← collatzOddDegList_oddPart (toPoly4 init), hodd]
  exact hres

private theorem checkCert4_M_pow_add_one {n a0 b0 : ℕ} {s0 : List B4}
    {steps : List (ℕ × ℕ × List B4)} {degs : List ℕ}
    (h : checkCert4 (bAdd4 [x1] (bPowM4 n)) a0 b0 s0 steps degs = true) :
    collatzLength (M ^ n + 1) = degs.length ∧ collatzOddDegList (M ^ n + 1) = degs := by
  have hres := checkCert4_sound h
  rwa [toPoly4_bAdd4, toPoly4_x1, toPoly4_bPowM4, add_comm 1 (M ^ n)] at hres

private theorem checkCert4_M2_pow {n : ℕ} {s0 : List B4}
    {steps : List (ℕ × ℕ × List B4)} {degs : List ℕ}
    (h : checkCert4 (bPowM24 n) 0 0 s0 steps degs = true) :
    collatzLength ((M ^ 2 + M + 1) ^ n) = degs.length ∧
      collatzOddDegList ((M ^ 2 + M + 1) ^ n) = degs := by
  have hres := checkCert4_sound h; rwa [toPoly4_bPowM24] at hres

private theorem checkCert4_trinomial {n : ℕ} {s0 : List B4}
    {steps : List (ℕ × ℕ × List B4)} {degs : List ℕ}
    (h : checkCert4 (bAdd4 (bPowX4 n) [x3]) 0 0 s0 steps degs = true) :
    collatzLength (X ^ n + X + 1) = degs.length ∧
      collatzOddDegList (X ^ n + X + 1) = degs := by
  have hres := checkCert4_sound h
  rwa [toPoly4_bAdd4, toPoly4_bPowX4, toPoly4_x3, ← add_assoc] at hres

end NibbleVerifier

section Tables35To38

/-! ### Verified degree-sequence tables for Sections 3.5--3.8 -/

private theorem degList_M_pow_4_add_one : collatzOddDegList (M ^ 4 + 1) = [0] := by
  simpa using collatzOddDegList_M_pow_two_pow_add_one 2
private theorem degList_M_pow_5_add_one : collatzOddDegList (M ^ 5 + 1) = [8, 8, 8, 0] :=
  (checkCert4_M_pow_add_one (rfl : checkCert4 (bAdd4 [x1] (bPowM4 5)) 1 1 [x9,x6,x1]
    [(1,1,[x5,x0,x1]),(1,1,[xb,x7,x1]),(5,5,[x1])] [8,8,8,0] = true)).2
private theorem degList_M_pow_6_add_one : collatzOddDegList (M ^ 6 + 1) = [8, 8, 0] :=
  (checkCert4_M_pow_add_one (rfl : checkCert4 (bAdd4 [x1] (bPowM4 6)) 2 2 [x5,x0,x1]
    [(1,1,[xb,x7,x1]),(5,5,[x1])] [8,8,0] = true)).2
private theorem degList_M_pow_7_add_one : collatzOddDegList (M ^ 7 + 1) = [12, 0] := by
  simpa using collatzOddDegList_M_pow_two_pow_sub_one_add_one (r := 3) (by omega)
private theorem degList_M_pow_8_add_one : collatzOddDegList (M ^ 8 + 1) = [0] := by
  simpa using collatzOddDegList_M_pow_two_pow_add_one 3

/-- Section 3.5 table (`n = 9`): stopping length and odd degree list for `M ^ 9 + 1`. -/
theorem table35_n9 : collatzLength (M ^ 9 + 1) = 8 ∧
    collatzOddDegList (M ^ 9 + 1) = [16, 16, 16, 16, 16, 16, 16, 0] :=
  checkCert4_M_pow_add_one (rfl : checkCert4 (bAdd4 [x1] (bPowM4 9)) 1 1 [x1,x8,xe,x7,x1]
    [(1,1,[x1,x4,x4,x1,x1]),(1,1,[x1,xa,xd,x6,x1]),(1,1,[x1,x1,x0,x0,x1]),
     (1,1,[x9,xe,xf,x7,x1]),(1,1,[x5,x4,x5,x1,x1]),(1,1,[xb,xd,xc,x6,x1]),(9,9,[x1])]
    [16,16,16,16,16,16,16,0] = true)
/-- Section 3.5 table (`n = 10`): stopping length and odd degree list for `M ^ 10 + 1`. -/
theorem table35_n10 : collatzLength (M ^ 10 + 1) = 7 ∧
    collatzOddDegList (M ^ 10 + 1) = [16, 16, 16, 16, 16, 16, 0] :=
  checkCert4_M_pow_add_one (rfl : checkCert4 (bAdd4 [x1] (bPowM4 10)) 2 2 [x1,x4,x4,x1,x1]
    [(1,1,[x1,xa,xd,x6,x1]),(1,1,[x1,x1,x0,x0,x1]),(1,1,[x9,xe,xf,x7,x1]),
     (1,1,[x5,x4,x5,x1,x1]),(1,1,[xb,xd,xc,x6,x1]),(9,9,[x1])] [16,16,16,16,16,16,0] = true)
/-- Section 3.5 table (`n = 11`): stopping length and odd degree list for `M ^ 11 + 1`. -/
theorem table35_n11 : collatzLength (M ^ 11 + 1) = 6 ∧
    collatzOddDegList (M ^ 11 + 1) = [20, 16, 16, 16, 16, 0] :=
  checkCert4_M_pow_add_one (rfl : checkCert4 (bAdd4 [x1] (bPowM4 11)) 1 1 [x3,x9,xc,x6,x3,x1]
    [(3,3,[x1,x1,x0,x0,x1]),(1,1,[x9,xe,xf,x7,x1]),(1,1,[x5,x4,x5,x1,x1]),
     (1,1,[xb,xd,xc,x6,x1]),(9,9,[x1])] [20,16,16,16,16,0] = true)
/-- Section 3.5 table (`n = 12`): stopping length and odd degree list for `M ^ 12 + 1`. -/
theorem table35_n12 :
    collatzLength (M ^ 12 + 1) = 5 ∧ collatzOddDegList (M ^ 12 + 1) = [16, 16, 16, 16, 0] := by
  refine length_and_degList_of_degList [16, 16, 16, 16, 0] ?_
  have hodd : oddPart (M ^ 12 + 1) = 1 + M ^ 4 * (1 + M) ^ 4 := by
    have h := oddPart_M_pow_add_one (n := 12) (a := 2) (w := 3) (by decide) rfl
    rw [h, show 3 - 1 = 2 by rfl, mGeomSum_def, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one]
    have hm : 1 + M + M ^ 2 = 1 + M * (1 + M) := by ring
    rw [hm, one_add_pow_two_pow, mul_pow, show (2 ^ 2 : ℕ) = 4 by rfl]
  rw [← collatzOddDegList_oddPart, hodd,
    show 1 + M ^ 4 * (1 + M) ^ 4 = 1 + M ^ 4 * (1 + M) ^ 4 * 1 by ring,
    collatzOddDegList_one_add_M_pow_mul_one_add_M_pow_mul 4 (by omega) one_ne_zero,
    mul_one, add_comm 1 (M ^ 8), degList_M_pow_8_add_one, natDegree_one]
  rfl

/-- Section 3.5 table (`n = 13`): stopping length and odd degree list for `M ^ 13 + 1`. -/
theorem table35_n13 :
    collatzLength (M ^ 13 + 1) = 4 ∧ collatzOddDegList (M ^ 13 + 1) = [24, 24, 24, 0] :=
  checkCert4_M_pow_add_one (rfl : checkCert4 (bAdd4 [x1] (bPowM4 13)) 1 1 [x9,xe,x7,x1,x8,x6,x1]
    [(1,1,[x5,x4,x1,x1,x4,x0,x1]),(1,1,[xb,xd,x6,x1,xa,x7,x1]),(13,13,[x1])]
    [24,24,24,0] = true)

/-- Section 3.5 table (`n = 14`): stopping length and odd degree list for `M ^ 14 + 1`. -/
theorem table35_n14 :
    collatzLength (M ^ 14 + 1) = 3 ∧ collatzOddDegList (M ^ 14 + 1) = [24, 24, 0] :=
  checkCert4_M_pow_add_one (rfl : checkCert4 (bAdd4 [x1] (bPowM4 14)) 2 2 [x5,x4,x1,x1,x4,x0,x1]
    [(1,1,[xb,xd,x6,x1,xa,x7,x1]),(13,13,[x1])] [24,24,0] = true)

/-- Section 3.5 table (`n = 15`): stopping length and odd degree list for `M ^ 15 + 1`. -/
theorem table35_n15 :
    collatzLength (M ^ 15 + 1) = 2 ∧ collatzOddDegList (M ^ 15 + 1) = [28, 0] :=
  length_and_degList_of_degList [28, 0]
    (by simpa using collatzOddDegList_M_pow_two_pow_sub_one_add_one (r := 4) (by omega))

/-- Section 3.5 table (`n = 16`): stopping length and odd degree list for `M ^ 16 + 1`. -/
theorem table35_n16 : collatzLength (M ^ 16 + 1) = 1 ∧ collatzOddDegList (M ^ 16 + 1) = [0] :=
  length_and_degList_of_degList [0] (by simpa using collatzOddDegList_M_pow_two_pow_add_one 4)

private theorem table36_row (n : ℕ) (hn : 1 ≤ n) (d : List ℕ)
    (h : collatzOddDegList (M ^ (n + 1) + 1) = d) :
    collatzLength (M ^ n) = (2 * n :: d).length ∧ collatzOddDegList (M ^ n) = 2 * n :: d :=
  length_and_degList_of_degList (2 * n :: d) (by rw [collatzOddDegList_M_pow_of_pos hn, h])

/-- Section 3.6 table (`n = 9`): stopping length and odd degree list for `M ^ 9`. -/
theorem table36_n9 : collatzLength (M ^ 9) = 8 ∧
    collatzOddDegList (M ^ 9) = [18, 16, 16, 16, 16, 16, 16, 0] :=
  table36_row 9 (by omega) _ table35_n10.2
/-- Section 3.6 table (`n = 10`): stopping length and odd degree list for `M ^ 10`. -/
theorem table36_n10 : collatzLength (M ^ 10) = 7 ∧
    collatzOddDegList (M ^ 10) = [20, 20, 16, 16, 16, 16, 0] :=
  table36_row 10 (by omega) _ table35_n11.2
/-- Section 3.6 table (`n = 11`): stopping length and odd degree list for `M ^ 11`. -/
theorem table36_n11 : collatzLength (M ^ 11) = 6 ∧
    collatzOddDegList (M ^ 11) = [22, 16, 16, 16, 16, 0] :=
  table36_row 11 (by omega) _ table35_n12.2
/-- Section 3.6 table (`n = 12`): stopping length and odd degree list for `M ^ 12`. -/
theorem table36_n12 : collatzLength (M ^ 12) = 5 ∧
    collatzOddDegList (M ^ 12) = [24, 24, 24, 24, 0] :=
  table36_row 12 (by omega) _ table35_n13.2
/-- Section 3.6 table (`n = 13`): stopping length and odd degree list for `M ^ 13`. -/
theorem table36_n13 : collatzLength (M ^ 13) = 4 ∧
    collatzOddDegList (M ^ 13) = [26, 24, 24, 0] :=
  table36_row 13 (by omega) _ table35_n14.2
/-- Section 3.6 table (`n = 14`): stopping length and odd degree list for `M ^ 14`. -/
theorem table36_n14 : collatzLength (M ^ 14) = 3 ∧ collatzOddDegList (M ^ 14) = [28, 28, 0] :=
  table36_row 14 (by omega) _ table35_n15.2
/-- Section 3.6 table (`n = 15`): stopping length and odd degree list for `M ^ 15`. -/
theorem table36_n15 : collatzLength (M ^ 15) = 2 ∧ collatzOddDegList (M ^ 15) = [30, 0] :=
  table36_row 15 (by omega) _ table35_n16.2
/-- Section 3.6 table (`n = 16`): stopping length and odd degree list for `M ^ 16`. -/
theorem table36_n16 :
    collatzLength (M ^ 16) = 17 ∧ collatzOddDegList (M ^ 16) = List.replicate 16 32 ++ [0] := by
  refine length_and_degList_of_degList (List.replicate 16 32 ++ [0]) ?_
  have heq : M ^ 17 + 1 = (1 + M) * mGeomSum 16 := by rw [one_add_M_mul_mGeomSum, add_comm]
  have hodd : oddPart (M ^ 17 + 1) = mGeomSum 16 := by
    rw [heq, oddPart_mul, show oddPart (1 + M) = 1 by simpa using oddPart_one_add_M_pow 1,
      one_mul, oddPart_of_isOddPoly (isOddPoly_mGeomSum_of_even (by decide))]
  rw [collatzOddDegList_M_pow_of_pos (by omega), ← collatzOddDegList_oddPart (M ^ 17 + 1),
    hodd, show (16 : ℕ) = 2 ^ 4 by rfl, family1_collatzOddDegList (r := 4) (by omega)]; rfl

private theorem table37_row (n : ℕ) (hn : 1 ≤ n) (d : List ℕ)
    (h : collatzOddDegList (M ^ n + 1) = d) :
    collatzLength ((1 + M) ^ n + 1) = (List.replicate n (2 * n) ++ d).length ∧
      collatzOddDegList ((1 + M) ^ n + 1) = List.replicate n (2 * n) ++ d :=
  length_and_degList_of_degList (List.replicate n (2 * n) ++ d)
    (by rw [collatzOddDegList_one_add_M_pow_add_one hn, h])

/-- Section 3.7 table (`n = 9`): stopping length and odd degree list for `(1 + M) ^ 9 + 1`. -/
theorem table37_n9 : collatzLength ((1 + M) ^ 9 + 1) = 17 ∧
    collatzOddDegList ((1 + M) ^ 9 + 1) = List.replicate 9 18 ++ [16,16,16,16,16,16,16,0] :=
  table37_row 9 (by omega) _ table35_n9.2
/-- Section 3.7 table (`n = 10`): stopping length and odd degree list for `(1 + M) ^ 10 + 1`. -/
theorem table37_n10 : collatzLength ((1 + M) ^ 10 + 1) = 17 ∧
    collatzOddDegList ((1 + M) ^ 10 + 1) = List.replicate 10 20 ++ [16,16,16,16,16,16,0] :=
  table37_row 10 (by omega) _ table35_n10.2
/-- Section 3.7 table (`n = 11`): stopping length and odd degree list for `(1 + M) ^ 11 + 1`. -/
theorem table37_n11 : collatzLength ((1 + M) ^ 11 + 1) = 17 ∧
    collatzOddDegList ((1 + M) ^ 11 + 1) = List.replicate 11 22 ++ [20,16,16,16,16,0] :=
  table37_row 11 (by omega) _ table35_n11.2
/-- Section 3.7 table (`n = 12`): stopping length and odd degree list for `(1 + M) ^ 12 + 1`. -/
theorem table37_n12 : collatzLength ((1 + M) ^ 12 + 1) = 17 ∧
    collatzOddDegList ((1 + M) ^ 12 + 1) = List.replicate 12 24 ++ [16,16,16,16,0] :=
  table37_row 12 (by omega) _ table35_n12.2
/-- Section 3.7 table (`n = 13`): stopping length and odd degree list for `(1 + M) ^ 13 + 1`. -/
theorem table37_n13 : collatzLength ((1 + M) ^ 13 + 1) = 17 ∧
    collatzOddDegList ((1 + M) ^ 13 + 1) = List.replicate 13 26 ++ [24,24,24,0] :=
  table37_row 13 (by omega) _ table35_n13.2
/-- Section 3.7 table (`n = 14`): stopping length and odd degree list for `(1 + M) ^ 14 + 1`. -/
theorem table37_n14 : collatzLength ((1 + M) ^ 14 + 1) = 17 ∧
    collatzOddDegList ((1 + M) ^ 14 + 1) = List.replicate 14 28 ++ [24,24,0] :=
  table37_row 14 (by omega) _ table35_n14.2
/-- Section 3.7 table (`n = 15`): stopping length and odd degree list for `(1 + M) ^ 15 + 1`. -/
theorem table37_n15 : collatzLength ((1 + M) ^ 15 + 1) = 17 ∧
    collatzOddDegList ((1 + M) ^ 15 + 1) = List.replicate 15 30 ++ [28,0] :=
  table37_row 15 (by omega) _ table35_n15.2

private theorem table38_row (a b : ℕ) (hb : 1 ≤ b) (d : List ℕ)
    (h : collatzOddDegList (M ^ (a + b) + 1) = d) :
    collatzLength (1 + M ^ a * (M + 1) ^ b) = (List.replicate b (2 * (a + b)) ++ d).length ∧
      collatzOddDegList (1 + M ^ a * (M + 1) ^ b) = List.replicate b (2 * (a + b)) ++ d :=
  length_and_degList_of_degList (List.replicate b (2 * (a + b)) ++ d)
    (by rw [collatzOddDegList_family8_eq a hb, h])

/-- Section 3.8 table (`(2, 2)`): stopping length and degree list. -/
theorem table38_a2_b2 : collatzLength (1 + M ^ 2 * (M + 1) ^ 2) = 3 ∧
    collatzOddDegList (1 + M ^ 2 * (M + 1) ^ 2) = [8,8,0] :=
  table38_row 2 2 (by omega) _ degList_M_pow_4_add_one
/-- Section 3.8 table (`(2, 3)`): stopping length and degree list. -/
theorem table38_a2_b3 : collatzLength (1 + M ^ 2 * (M + 1) ^ 3) = 7 ∧
    collatzOddDegList (1 + M ^ 2 * (M + 1) ^ 3) = [10,10,10,8,8,8,0] :=
  table38_row 2 3 (by omega) _ degList_M_pow_5_add_one
/-- Section 3.8 table (`(2, 4)`): stopping length and degree list. -/
theorem table38_a2_b4 : collatzLength (1 + M ^ 2 * (M + 1) ^ 4) = 7 ∧
    collatzOddDegList (1 + M ^ 2 * (M + 1) ^ 4) = [12,12,12,12,8,8,0] :=
  table38_row 2 4 (by omega) _ degList_M_pow_6_add_one
/-- Section 3.8 table (`(2, 5)`): stopping length and degree list. -/
theorem table38_a2_b5 : collatzLength (1 + M ^ 2 * (M + 1) ^ 5) = 7 ∧
    collatzOddDegList (1 + M ^ 2 * (M + 1) ^ 5) = [14,14,14,14,14,12,0] :=
  table38_row 2 5 (by omega) _ degList_M_pow_7_add_one
/-- Section 3.8 table (`(3, 3)`): stopping length and degree list. -/
theorem table38_a3_b3 : collatzLength (1 + M ^ 3 * (M + 1) ^ 3) = 6 ∧
    collatzOddDegList (1 + M ^ 3 * (M + 1) ^ 3) = [12,12,12,8,8,0] :=
  table38_row 3 3 (by omega) _ degList_M_pow_6_add_one
/-- Section 3.8 table (`(3, 4)`): stopping length and degree list. -/
theorem table38_a3_b4 : collatzLength (1 + M ^ 3 * (M + 1) ^ 4) = 6 ∧
    collatzOddDegList (1 + M ^ 3 * (M + 1) ^ 4) = [14,14,14,14,12,0] :=
  table38_row 3 4 (by omega) _ degList_M_pow_7_add_one
/-- Section 3.8 table (`(3, 5)`): stopping length and degree list. -/
theorem table38_a3_b5 : collatzLength (1 + M ^ 3 * (M + 1) ^ 5) = 6 ∧
    collatzOddDegList (1 + M ^ 3 * (M + 1) ^ 5) = [16,16,16,16,16,0] :=
  table38_row 3 5 (by omega) _ degList_M_pow_8_add_one
/-- Section 3.8 table (`(4, 4)`): stopping length and degree list. -/
theorem table38_a4_b4 : collatzLength (1 + M ^ 4 * (M + 1) ^ 4) = 5 ∧
    collatzOddDegList (1 + M ^ 4 * (M + 1) ^ 4) = [16,16,16,16,0] :=
  table38_row 4 4 (by omega) _ degList_M_pow_8_add_one
/-- Section 3.8 table (`(4, 5)`): stopping length and degree list. -/
theorem table38_a4_b5 : collatzLength (1 + M ^ 4 * (M + 1) ^ 5) = 13 ∧
    collatzOddDegList (1 + M ^ 4 * (M + 1) ^ 5) = [18,18,18,18,18,16,16,16,16,16,16,16,0] :=
  table38_row 4 5 (by omega) _ table35_n9.2
/-- Section 3.8 table (`(5, 5)`): stopping length and degree list. -/
theorem table38_a5_b5 : collatzLength (1 + M ^ 5 * (M + 1) ^ 5) = 12 ∧
    collatzOddDegList (1 + M ^ 5 * (M + 1) ^ 5) = [20,20,20,20,20,16,16,16,16,16,16,0] :=
  table38_row 5 5 (by omega) _ table35_n10.2

end Tables35To38

section Section39_Family9

/-! ### Section 3.9: Family `{(M ^ 2 + M + 1) ^ n : n ≥ 2}`, Conjecture, and Table -/

/-- `M ^ 2 + M + 1 = X ^ 4 + X + 1` in `(ZMod 2)[X]`. -/
theorem M_sq_add_M_add_one : M ^ 2 + M + 1 = X ^ 4 + X + 1 := M_sq_add_M_add_one_eq

/-- `mGeomSum 2 = M ^ 2 + M + 1`. -/
theorem mGeomSum_two : mGeomSum 2 = M ^ 2 + M + 1 := by
  rw [mGeomSum_def, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    pow_zero, pow_one]; ring

/-- Open conjecture for Section 3.9 (`theofam3`): for every `n ≥ 2`,
`collatzLength ((M ^ 2 + M + 1) ^ n) = n + 1`. -/
def Family9Conjecture : Prop :=
  ∀ n : ℕ, 2 ≤ n → collatzLength ((M ^ 2 + M + 1) ^ n) = n + 1

/-- Definitional unfolding lemma for `Family9Conjecture`. -/
theorem family9Conjecture_def :
    Family9Conjecture ↔ ∀ n : ℕ, 2 ≤ n → collatzLength ((M ^ 2 + M + 1) ^ n) = n + 1 := Iff.rfl

/-- Unconditional Section 3.9 case `n = 2 ^ u`:
`collatzLength ((M ^ 2 + M + 1) ^ (2 ^ u)) = 2 ^ u + 1`. -/
theorem family9_two_pow_collatzLength (u : ℕ) :
    collatzLength ((M ^ 2 + M + 1) ^ (2 ^ u)) = 2 ^ u + 1 := by
  simpa [mGeomSum_two] using family3_two_collatzLength (r := 2) (u := u) le_rfl

/-- Exact odd degree list for the unconditional `n = 2 ^ u` case of Section 3.9. -/
theorem family9_two_pow_collatzOddDegList (u : ℕ) :
    collatzOddDegList ((M ^ 2 + M + 1) ^ (2 ^ u)) = List.replicate (2 ^ u) (4 * 2 ^ u) ++ [0] := by
  have hbase : M ^ 2 + M + 1 = 1 + M * (1 + M) := by ring
  have hpow : (M ^ 2 + M + 1) ^ (2 ^ u) = 1 + M ^ (2 ^ u) * (1 + M) ^ (2 ^ u) := by
    rw [hbase, one_add_pow_two_pow, mul_pow]
  have h2u : 1 ≤ 2 ^ u := Nat.one_le_pow u 2 (by omega)
  rw [hpow, collatzOddDegList_one_add_M_pow_mul_one_add_M_pow (2 ^ u) h2u,
    show 2 ^ u + 2 ^ u = 2 ^ (u + 1) by rw [pow_succ]; ring,
    collatzOddDegList_M_pow_two_pow_add_one]
  ring_nf

/-- Section 3.9 table (`n = 9`): stopping length and odd degree list. -/
theorem table39_n9 : collatzLength ((M ^ 2 + M + 1) ^ 9) = 10 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 9) = [36,32,32,32,32,32,30,30,4,0] :=
  checkCert4_M2_pow (rfl : checkCert4 (bPowM24 9) 0 0 [x3,x1,x3,x1,x0,x0,x0,x0,x3,x1]
    [(3,3,[x1,x6,x7,x6,x6,x6,x6,x0,x1]),(1,1,[x1,xf,x9,x8,x8,x8,x8,x7,x1]),
     (1,1,[x9,x5,xa,x4,xb,x4,x3,x1,x1]),(1,1,[xd,xb,x6,xd,x7,xd,xb,x6,x1]),
     (1,1,[x7,x7,x0,x7,x1,x7,x7,x0,x1]),(2,2,[x5,x4,x1,xd,xe,xa,xb,x6]),
     (1,1,[xb,xd,x6,xf,x3,xe,x8,x7]),(14,14,[x3,x1]),(3,3,[x1])]
    [36,32,32,32,32,32,30,30,4,0] = true)
/-- Section 3.9 table (`n = 10`): stopping length and odd degree list. -/
theorem table39_n10 : collatzLength ((M ^ 2 + M + 1) ^ 10) = 11 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 10) = [40,40,32,32,28,28,28,28,8,8,0] :=
  checkCert4_M2_pow (rfl : checkCert4 (bPowM24 10) 0 0 [x5,x0,x4,x0,x1,x0,x0,x0,x5,x0,x1]
    [(1,1,[xb,xf,x5,x8,xe,xf,xf,x7,xb,x7,x1]),(5,5,[x5,x1,x5,x1,x4,x1,x0,x0,x1]),
     (1,1,[x3,x9,xc,xe,xd,xe,xf,x7,x1]),(3,3,[x1,x1,x0,x5,x5,x4,x4,x1]),
     (1,1,[x9,xe,x7,x3,xb,x5,x2,x1]),(1,1,[x5,x4,x1,x4,x0,x4,x5,x1]),
     (1,1,[xb,xd,xe,x5,x0,x2,x3,x1]),(11,11,[x5,x0,x1]),(1,1,[xb,x7,x1]),(5,5,[x1])]
    [40,40,32,32,28,28,28,28,8,8,0] = true)
/-- Section 3.9 table (`n = 11`): stopping length and odd degree list. -/
theorem table39_n11 : collatzLength ((M ^ 2 + M + 1) ^ 11) = 12 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 11) = [44,42,36,34,32,28,26,26,12,10,4,0] :=
  checkCert4_M2_pow (rfl : checkCert4 (bPowM24 11) 0 0 [xf,x5,xc,x4,x3,x1,x0,x0,xf,x5,x3,x1]
    [(2,2,[xb,x4,x8,x5,x3,x5,x5,x1,xb,x0,x6]),(4,4,[xf,x6,xe,x6,xd,x7,x1,x0,x3,x1]),
     (2,2,[xf,x3,xa,x2,xc,x2,x5,x1,x6]),(2,2,[x3,x2,x1,xf,xa,x9,x8,x7,x1]),
     (3,3,[x7,x7,x8,x2,xb,x3,x4,x1]),(2,2,[x5,x4,xb,x1,x8,x0,x7]),(1,1,[xb,xd,xf,x1,x4,x7,x6]),
     (8,8,[xf,x5,x3,x1]),(2,2,[xb,x0,x6]),(4,4,[x3,x1]),(3,3,[x1])]
    [44,42,36,34,32,28,26,26,12,10,4,0] = true)
/-- Section 3.9 table (`n = 12`): stopping length and odd degree list. -/
theorem table39_n12 : collatzLength ((M ^ 2 + M + 1) ^ 12) = 13 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 12) = [48,48,48,48,40,40,40,40,16,16,16,16,0] :=
  checkCert4_M2_pow (rfl : checkCert4 (bPowM24 12) 0 0
    [x1,x1,x1,x1,x1,x0,x1,x0,x1,x1,x0,x0,x1]
    [(1,1,[x9,x6,x9,x6,x1,x8,xe,x7,x9,xe,xf,x7,x1]),
     (1,1,[x5,x0,x5,x0,x1,x4,x4,x1,x5,x4,x5,x1,x1]),
     (1,1,[xb,x7,xb,x7,x1,xa,xd,x6,xb,xd,xc,x6,x1]),(5,5,[x1,x1,x0,x1,x0,x0,x0,x0,x0,x1,x1]),
     (1,1,[x9,xe,x7,x1,x0,x0,x0,x0,x8,x6,x1]),(1,1,[x5,x4,x1,x1,x0,x0,x0,x0,x4,x0,x1]),
     (1,1,[xb,xd,x6,x1,x0,x0,x0,x0,xa,x7,x1]),(13,13,[x1,x1,x0,x0,x1]),
     (1,1,[x9,xe,xf,x7,x1]),(1,1,[x5,x4,x5,x1,x1]),(1,1,[xb,xd,xc,x6,x1]),(9,9,[x1])]
    [48,48,48,48,40,40,40,40,16,16,16,16,0] = true)
/-- Section 3.9 table (`n = 13`): stopping length and odd degree list. -/
theorem table39_n13 : collatzLength ((M ^ 2 + M + 1) ^ 13) = 14 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 13) = [52,48,46,46,44,40,38,38,20,16,14,14,4,0] :=
  checkCert4_M2_pow (rfl : checkCert4 (bPowM24 13) 0 0
    [x3,x2,x2,x2,x2,x1,x3,x1,x3,x2,x1,x0,x3,x1]
    [(3,3,[x7,x1,x7,x1,x1,x6,x7,x0,x7,x7,x6,x0,x1]),(2,2,[xd,xe,x2,x9,x7,x5,x4,x1,x5,xc,xb,x6]),
     (1,1,[xf,x3,xa,x2,x1,xb,xd,x6,xb,x9,x8,x7]),(2,2,[x3,x2,x1,x3,x1,x0,x0,x0,x0,x3,x2,x1]),
     (3,3,[x7,x7,x0,x1,x0,x0,x0,x0,x6,x1,x1]),(2,2,[x5,x4,x9,xf,xf,xf,xf,x7,xd,x6]),
     (1,1,[xb,xd,x2,x5,x5,x5,x5,x1,xf,x7]),(10,10,[x3,x2,x1,x0,x3,x1]),(3,3,[x7,x7,x6,x0,x1]),
     (2,2,[x5,xc,xb,x6]),(1,1,[xb,x9,x8,x7]),(6,6,[x3,x1]),(3,3,[x1])]
    [52,48,46,46,44,40,38,38,20,16,14,14,4,0] = true)
/-- Section 3.9 table (`n = 14`): stopping length and odd degree list. -/
theorem table39_n14 : collatzLength ((M ^ 2 + M + 1) ^ 14) = 15 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 14) = [56,56,52,52,48,48,44,44,24,24,20,20,8,8,0] :=
  checkCert4_M2_pow (rfl : checkCert4 (bPowM24 14) 0 0
    [x5,x5,x4,x4,x4,x1,x4,x0,x4,x5,x1,x1,x5,x0,x1]
    [(1,1,[x3,xb,x5,xa,xd,xe,x5,x0,x2,x3,x9,x6,xb,x7,x1]),
     (3,3,[x5,x5,x4,x5,x5,x0,x5,x1,x5,x4,x0,x0,x4,x1]),
     (1,1,[x3,xb,xd,xc,x4,x8,xc,x6,xb,x5,x0,x0,x2,x1]),
     (3,3,[x5,x5,x1,x4,x0,x1,x0,x0,x0,x5,x5,x1,x1]),
     (1,1,[x3,x3,x1,xa,x7,x1,x0,x0,x8,xc,xc,x6,x1]),(3,3,[x5,x4,x1,x4,x1,x0,x0,x0,x1,x4,x5,x1]),
     (1,1,[xb,xd,xe,xd,xe,xf,xf,x7,x1,x2,x3,x1]),(11,11,[x5,x5,x1,x1,x5,x0,x1]),
     (1,1,[x3,x3,x9,x6,xb,x7,x1]),(3,3,[x5,x4,x0,x0,x4,x1]),(1,1,[xb,x5,x0,x0,x2,x1]),
     (7,7,[x5,x0,x1]),(1,1,[xb,x7,x1]),(5,5,[x1])]
    [56,56,52,52,48,48,44,44,24,24,20,20,8,8,0] = true)
/-- Section 3.9 table (`n = 15`): stopping length and odd degree list. -/
theorem table39_n15 : collatzLength ((M ^ 2 + M + 1) ^ 15) = 16 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 15) = [60,58,56,54,52,50,48,46,28,26,24,22,12,10,4,0] :=
  checkCert4_M2_pow (rfl : checkCert4 (bPowM24 15) 0 0
    [xf,xa,x9,x8,x8,x7,xd,x4,xc,xb,x6,x2,xe,x5,x3,x1]
    [(2,2,[xf,xa,x9,xc,xd,x2,x8,x1,x9,xe,x3,x7,xb,x0,x6]),
     (2,2,[xf,xa,x9,xb,xa,x5,xf,x6,xe,x9,x4,x0,xc,x7,x1]),
     (2,2,[xf,xa,xd,xb,xf,x5,xa,x6,xb,x9,x1,x0,x9,x7]),
     (2,2,[xf,xa,x6,xd,x4,x3,x1,x0,x0,xf,xa,x6,x2,x1]),
     (2,2,[xf,xe,x7,xd,x0,x6,x0,x0,x4,xa,xb,x6,x6]),
     (2,2,[xf,x9,x7,xd,x7,x1,x0,x0,x3,xd,xb,x6,x1]),
     (2,2,[xb,xd,x2,xc,x2,x5,x5,x1,x6,x9,xe,x7]),(10,10,[xf,xa,x6,x2,xe,x5,x3,x1]),
     (2,2,[xf,xe,x3,x7,xb,x0,x6]),(2,2,[xf,x9,x4,x0,xc,x7,x1]),(2,2,[xb,x9,x1,x0,x9,x7]),
     (6,6,[xf,x5,x3,x1]),(2,2,[xb,x0,x6]),(4,4,[x3,x1]),(3,3,[x1])]
    [60,58,56,54,52,50,48,46,28,26,24,22,12,10,4,0] = true)
/-- Section 3.9 table (`n = 16`): stopping length and odd degree list. -/
theorem table39_n16 : collatzLength ((M ^ 2 + M + 1) ^ 16) = 17 ∧
    collatzOddDegList ((M ^ 2 + M + 1) ^ 16) = List.replicate 16 64 ++ [0] :=
  ⟨by simpa using family9_two_pow_collatzLength 4,
   by simpa using family9_two_pow_collatzOddDegList 4⟩

end Section39_Family9

section Section310_Trinomials

/-! ### Section 3.10: Family `{X ^ n + X + 1 : n ≥ 2}`, Conjectures, and Table -/

/-- Every trinomial `X ^ n + X + 1` with `1 ≤ n` is odd in `(ZMod 2)[X]`. -/
theorem X_pow_add_X_add_one_isOddPoly {n : ℕ} (hn : 1 ≤ n) : IsOddPoly (X ^ n + X + 1) := by
  rw [isOddPoly_def]
  have hn0 : n ≠ 0 := by omega
  constructor
  · simp [hn0]
  · simp only [eval_add, eval_pow, eval_X, eval_one, one_pow]; decide

/-- `X ^ 2 + X + 1 = M`. -/
theorem X_sq_add_X_add_one_eq_M : (X ^ 2 + X + 1 : (ZMod 2)[X]) = M := M_def.symm

/-- `X ^ 4 + X + 1 = M ^ 2 + M + 1`. -/
theorem X_pow_four_add_X_add_one_eq : (X ^ 4 + X + 1 : (ZMod 2)[X]) = M ^ 2 + M + 1 :=
  M_sq_add_M_add_one.symm

/-- Unconditional `n = 2` odd degree list: `[2, 0]`. -/
theorem trinomial_two_collatzOddDegList : collatzOddDegList (X ^ 2 + X + 1) = [2, 0] := by
  rw [X_sq_add_X_add_one_eq_M]
  have hne : oddPart M ≠ 1 := by
    rw [oddPart_M]; intro h1
    have hd := congr_arg Polynomial.natDegree h1; rw [natDegree_M, natDegree_one] at hd; omega
  rw [collatzOddDegList_eq_cons_of_ne_one M_ne_zero hne, oddPart_M, natDegree_M,
    collatzOddStep_def, show 1 + M * M = (1 + M) ^ 2 by rw [add_pow_two, one_pow]; ring,
    oddPart_one_add_M_pow, collatzOddDegList_one]

/-- Unconditional `n = 2` case of Section 3.10: `collatzLength (X ^ 2 + X + 1) = 2`. -/
theorem trinomial_two_collatzLength : collatzLength (X ^ 2 + X + 1) = 2 := by
  rw [← length_collatzOddDegList, trinomial_two_collatzOddDegList]; rfl

/-- Unconditional `n = 3` odd degree list: `[3, 0]`. -/
theorem trinomial_three_collatzOddDegList : collatzOddDegList (X ^ 3 + X + 1) = [3, 0] := by
  have hodd := X_pow_add_X_add_one_isOddPoly (n := 3) (by omega)
  have hdeg3 : (X ^ 3 + X + 1 : (ZMod 2)[X]).natDegree = 3 := by
    have hlt : (X + 1 : (ZMod 2)[X]).degree < (X ^ 3 : (ZMod 2)[X]).degree := by
      have h1 : (X + 1 : (ZMod 2)[X]).degree = 1 := by
        simpa only [C_1] using degree_X_add_C (1 : ZMod 2)
      rw [h1, degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
    rw [add_assoc, natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hne : oddPart (X ^ 3 + X + 1) ≠ 1 := by
    rw [oddPart_of_isOddPoly hodd]; intro h1
    have hd := congr_arg Polynomial.natDegree h1; rw [hdeg3, natDegree_one] at hd; omega
  have h2 : (2 : (ZMod 2)[X]) = 0 := by
    calc (2 : (ZMod 2)[X]) = 1 + 1 := by ring
    _ = 0 := char_two_add_self 1
  have hfac : 1 + M * (X ^ 3 + X + 1) = X ^ 4 * (X + 1) ^ 1 * 1 := by
    rw [M_def, pow_one, mul_one]
    calc 1 + (X ^ 2 + X + 1) * (X ^ 3 + X + 1)
        = X ^ 5 + X ^ 4 + 2 * X ^ 3 + 2 * X ^ 2 + 2 * X + 2 := by ring
      _ = X ^ 5 + X ^ 4 := by rw [h2]; ring
      _ = X ^ 4 * (X + 1) := by ring
  rw [collatzOddDegList_eq_cons_of_ne_one hodd.ne_zero hne, oddPart_of_isOddPoly hodd, hdeg3,
    collatzOddStep_def, (valX_valXAddOne_oddPart_unique isOddPoly_one hfac).2.2,
    collatzOddDegList_one]

/-- Unconditional `n = 3` case of Section 3.10 (`s = 0`): `collatzLength (X ^ 3 + X + 1) = 2`. -/
theorem trinomial_three_collatzLength : collatzLength (X ^ 3 + X + 1) = 2 := by
  rw [← length_collatzOddDegList, trinomial_three_collatzOddDegList]; rfl

/-- Unconditional `n = 4` case of Section 3.10 (`s = 0`): `collatzLength (X ^ 4 + X + 1) = 2`. -/
theorem trinomial_four_collatzLength : collatzLength (X ^ 4 + X + 1) = 2 := by
  rw [X_pow_four_add_X_add_one_eq]; simpa using family9_two_pow_collatzLength 0

/-- Unconditional `n = 4` odd degree list: `[4, 0]`. -/
theorem trinomial_four_collatzOddDegList : collatzOddDegList (X ^ 4 + X + 1) = [4, 0] := by
  rw [X_pow_four_add_X_add_one_eq]; simpa using family9_two_pow_collatzOddDegList 0

/-- Literal wording of Section 3.10 Conjecture `proppartcase` (`main.tex`, lines 507--510)
restricted to `n ≥ 3` (`s : ℕ` maximal with `2 ^ (s + 1) < n`): for each `1 ≤ t ≤ s - 1`,
`collatzOddPrefix (X ^ n + X + 1)` contains `2 ^ t` terms of equal degree `d`, with the
`t = 1` and `t = 2` blocks beginning at `A_5, A_7` and `A_9, A_{11}, A_{13}, A_{15}`.
Note: this literal wording is vacuous for `s ∈ {0, 1}` and does not alone upper-bound
`collatzLength`; see `TrinomialBlockConjecture` for the full block-partition structure
implicitly assumed at `main.tex`, lines 516--519. -/
def TrinomialBlockConjectureLiteral : Prop :=
  ∀ n s : ℕ, 2 ^ (s + 1) < n → (∀ s' : ℕ, 2 ^ (s' + 1) < n → s' ≤ s) →
    let A : (ZMod 2)[X] := X ^ n + X + 1
    (∀ t : ℕ, 1 ≤ t → t ≤ s - 1 →
      ∃ d : ℕ, ∃ S : Finset ℕ, S.card = 2 ^ t ∧
        (∀ k ∈ S, k < collatzLength A ∧ (collatzOddSeq A k).natDegree = d)) ∧
    (2 ≤ s →
      3 < collatzLength A ∧
      (collatzOddSeq A 2).natDegree = (collatzOddSeq A 3).natDegree) ∧
    (3 ≤ s →
      7 < collatzLength A ∧
      (collatzOddSeq A 4).natDegree = (collatzOddSeq A 5).natDegree ∧
      (collatzOddSeq A 4).natDegree = (collatzOddSeq A 6).natDegree ∧
      (collatzOddSeq A 4).natDegree = (collatzOddSeq A 7).natDegree)

/-- Definitional unfolding lemma for `TrinomialBlockConjectureLiteral`. -/
theorem trinomialBlockConjectureLiteral_def :
    TrinomialBlockConjectureLiteral ↔
      ∀ n s : ℕ, 2 ^ (s + 1) < n → (∀ s' : ℕ, 2 ^ (s' + 1) < n → s' ≤ s) →
        let A : (ZMod 2)[X] := X ^ n + X + 1
        (∀ t : ℕ, 1 ≤ t → t ≤ s - 1 →
          ∃ d : ℕ, ∃ S : Finset ℕ, S.card = 2 ^ t ∧
            (∀ k ∈ S, k < collatzLength A ∧ (collatzOddSeq A k).natDegree = d)) ∧
        (2 ≤ s →
          3 < collatzLength A ∧
          (collatzOddSeq A 2).natDegree = (collatzOddSeq A 3).natDegree) ∧
        (3 ≤ s →
          7 < collatzLength A ∧
          (collatzOddSeq A 4).natDegree = (collatzOddSeq A 5).natDegree ∧
          (collatzOddSeq A 4).natDegree = (collatzOddSeq A 6).natDegree ∧
          (collatzOddSeq A 4).natDegree = (collatzOddSeq A 7).natDegree) :=
  Iff.rfl

/-- Section 3.10 block-degree conjecture (`proppartcase` together with the partition and
termination structure implicitly assumed at `main.tex`, lines 516--519): for `n, s` with `s`
maximal such that `2 ^ (s + 1) < n` (equivalently `n - 2 ^ (s + 1) ≥ 1`, hence `n ≥ 3`), the odd
Collatz sequence of `A = X ^ n + X + 1` reaches `1` at `k = 2 ^ s`, after `A_1` (`k = 0`),
`A_3` (`k = 1` if `s ≥ 1`), and for each `1 ≤ t ≤ s - 1` a block of `2 ^ t` consecutive terms
(`2 ^ t ≤ k < 2 ^ (t + 1)`) having a common positive degree `d_t`. -/
def TrinomialBlockConjecture : Prop :=
  ∀ n s : ℕ, 2 ^ (s + 1) < n → (∀ s' : ℕ, 2 ^ (s' + 1) < n → s' ≤ s) →
    let A : (ZMod 2)[X] := X ^ n + X + 1
    collatzOddSeq A (2 ^ s) = 1 ∧
      collatzOddSeq A 0 ≠ 1 ∧
      (1 ≤ s → collatzOddSeq A 1 ≠ 1) ∧
      ∀ t : ℕ, 1 ≤ t → t ≤ s - 1 →
        ∃ d : ℕ, 1 ≤ d ∧
          ∀ k : ℕ, 2 ^ t ≤ k → k < 2 ^ (t + 1) → (collatzOddSeq A k).natDegree = d

/-- Definitional unfolding lemma for `TrinomialBlockConjecture`. -/
theorem trinomialBlockConjecture_def :
    TrinomialBlockConjecture ↔
      ∀ n s : ℕ, 2 ^ (s + 1) < n → (∀ s' : ℕ, 2 ^ (s' + 1) < n → s' ≤ s) →
        let A : (ZMod 2)[X] := X ^ n + X + 1
        collatzOddSeq A (2 ^ s) = 1 ∧
          collatzOddSeq A 0 ≠ 1 ∧
          (1 ≤ s → collatzOddSeq A 1 ≠ 1) ∧
          ∀ t : ℕ, 1 ≤ t → t ≤ s - 1 →
            ∃ d : ℕ, 1 ≤ d ∧
              ∀ k : ℕ, 2 ^ t ≤ k → k < 2 ^ (t + 1) → (collatzOddSeq A k).natDegree = d :=
  Iff.rfl

/-- Section 3.10 length conjecture (`theorempartcase`, restricted to `n ≥ 3` by `s : ℕ`):
for `n, s` with `s` maximal such that `2 ^ (s + 1) < n`,
`collatzLength (X ^ n + X + 1) = 2 ^ s + 1`. -/
def TrinomialLengthConjecture : Prop :=
  ∀ n s : ℕ, 2 ^ (s + 1) < n → (∀ s' : ℕ, 2 ^ (s' + 1) < n → s' ≤ s) →
    collatzLength (X ^ n + X + 1) = 2 ^ s + 1

/-- Definitional unfolding lemma for `TrinomialLengthConjecture`. -/
theorem trinomialLengthConjecture_def :
    TrinomialLengthConjecture ↔
      ∀ n s : ℕ, 2 ^ (s + 1) < n → (∀ s' : ℕ, 2 ^ (s' + 1) < n → s' ≤ s) →
        collatzLength (X ^ n + X + 1) = 2 ^ s + 1 := Iff.rfl

/-- Arithmetic block-size identity `1 + 1 + ∑_{t=1}^{s-1} 2 ^ t + 1 = 2 ^ s + 1` for `s ≥ 1`. -/
theorem trinomial_block_count_sum {s : ℕ} (hs : 1 ≤ s) :
    1 + 1 + (∑ t ∈ Finset.Icc 1 (s - 1), 2 ^ t) + 1 = 2 ^ s + 1 := by
  induction s with
  | zero => omega
  | succ s ih =>
    rcases Nat.eq_or_lt_of_le (by omega : 0 ≤ s) with rfl | hs_pos
    · simp
    · have ihs := ih hs_pos
      rw [Nat.add_sub_cancel]
      have hsplit : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
        ext t; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotin : s ∉ Finset.Icc 1 (s - 1) := by simp only [Finset.mem_Icc]; omega
      rw [hsplit, Finset.sum_insert hnotin, pow_succ]; omega

/-- Particular degree equalities `deg A_5 = deg A_7` and
`deg A_9 = deg A_{11} = deg A_{13} = deg A_{15}` extracted from `TrinomialBlockConjecture`. -/
theorem trinomialBlockConjecture_particular_blocks (h : TrinomialBlockConjecture)
    {n s : ℕ} (hs : 2 ^ (s + 1) < n) (hmax : ∀ s' : ℕ, 2 ^ (s' + 1) < n → s' ≤ s) :
    (2 ≤ s →
      (collatzOddSeq (X ^ n + X + 1) 2).natDegree =
        (collatzOddSeq (X ^ n + X + 1) 3).natDegree) ∧
    (3 ≤ s →
      (collatzOddSeq (X ^ n + X + 1) 4).natDegree =
        (collatzOddSeq (X ^ n + X + 1) 5).natDegree ∧
      (collatzOddSeq (X ^ n + X + 1) 4).natDegree =
        (collatzOddSeq (X ^ n + X + 1) 6).natDegree ∧
      (collatzOddSeq (X ^ n + X + 1) 4).natDegree =
        (collatzOddSeq (X ^ n + X + 1) 7).natDegree) := by
  obtain ⟨_, _, _, hblk⟩ := h n s hs hmax
  refine ⟨fun hs2 => ?_, fun hs3 => ?_⟩
  · obtain ⟨d, _, hd⟩ := hblk 1 le_rfl (by omega)
    rw [hd 2 (by norm_num) (by norm_num), hd 3 (by norm_num) (by norm_num)]
  · obtain ⟨d, _, hd⟩ := hblk 2 (by omega) (by omega)
    rw [hd 4 (by norm_num) (by norm_num), hd 5 (by norm_num) (by norm_num),
      hd 6 (by norm_num) (by norm_num), hd 7 (by norm_num) (by norm_num)]
    exact ⟨rfl, rfl, rfl⟩

/-- Conjecture `theorempartcase` follows from `TrinomialBlockConjecture`. -/
theorem trinomialLengthConjecture_of_trinomialBlockConjecture :
    TrinomialBlockConjecture → TrinomialLengthConjecture := by
  intro h n s hs hmax
  classical
  have h2pos : 2 ≤ 2 ^ (s + 1) := Nat.le_self_pow (by omega) 2
  have hAne : (X ^ n + X + 1 : (ZMod 2)[X]) ≠ 0 :=
    (X_pow_add_X_add_one_isOddPoly (by omega)).ne_zero
  obtain ⟨hterm, h0, h1, hblk⟩ := h n s hs hmax
  refine collatzLength_eq_of_eq_one hAne hterm fun k hk => ?_
  rcases eq_or_ne k 0 with rfl | hk0
  · exact h0
  rcases eq_or_ne k 1 with rfl | hk1
  · exact h1 (by rcases Nat.eq_zero_or_pos s with rfl | hs_pos <;> [simp at hk; exact hs_pos])
  have hs2 : 2 ≤ s := by
    by_contra hlt
    have hpow : 2 ^ s ≤ 2 ^ 1 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hex : ∃ t : ℕ, k < 2 ^ (t + 1) := ⟨s - 1, by rwa [Nat.sub_add_cancel (by omega)]⟩
  let t : ℕ := Nat.find hex
  have ht_lt : k < 2 ^ (t + 1) := Nat.find_spec hex
  have ht_le : t ≤ s - 1 := Nat.find_min' hex (by rwa [Nat.sub_add_cancel (by omega)])
  have ht1 : 1 ≤ t := by
    by_contra h0t
    have ht0 : t = 0 := by omega
    rw [ht0, zero_add, pow_one] at ht_lt; omega
  have hkt : 2 ^ t ≤ k := by
    by_contra hlt
    have hmin := Nat.find_min hex (by omega : t - 1 < t)
    rw [Nat.sub_add_cancel ht1] at hmin; exact hmin (by omega)
  obtain ⟨d, hd1, hd⟩ := hblk t ht1 ht_le
  have hdeg := hd k hkt ht_lt
  intro hk_one
  rw [hk_one, natDegree_one] at hdeg; omega

/-- `TrinomialBlockConjecture` implies the literal wording `TrinomialBlockConjectureLiteral`. -/
theorem trinomialBlockConjectureLiteral_of_trinomialBlockConjecture :
    TrinomialBlockConjecture → TrinomialBlockConjectureLiteral := by
  intro h n s hs hmax
  have hlen : collatzLength (X ^ n + X + 1) = 2 ^ s + 1 :=
    trinomialLengthConjecture_of_trinomialBlockConjecture h n s hs hmax
  have hblk := (h n s hs hmax).2.2.2
  have hpart := trinomialBlockConjecture_particular_blocks h hs hmax
  refine ⟨fun t ht1 hts => ?_, fun hs2 => ?_, fun hs3 => ?_⟩
  · obtain ⟨d, _, hd⟩ := hblk t ht1 hts
    refine ⟨d, Finset.Ico (2 ^ t) (2 ^ (t + 1)), ?_, fun k hk => ?_⟩
    · rw [Nat.card_Ico, pow_succ]; omega
    · rw [Finset.mem_Ico] at hk
      have hpow : 2 ^ (t + 1) ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) (by omega)
      exact ⟨by omega, hd k hk.1 hk.2⟩
  · have hpow : 2 ^ 2 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs2
    exact ⟨by omega, hpart.1 hs2⟩
  · have hpow : 2 ^ 3 ≤ 2 ^ s := Nat.pow_le_pow_right (by omega) hs3
    exact ⟨by omega, hpart.2 hs3⟩

/-- Section 3.10 table (`n = 7`): stopping length and degree list `[7, 5, 0]`. -/
theorem table310_n7 : collatzLength (X ^ 7 + X + 1) = 3 ∧
    collatzOddDegList (X ^ 7 + X + 1) = [7, 5, 0] :=
  checkCert4_trinomial (rfl : checkCert4 (bAdd4 (bPowX4 7) [x3]) 0 0 [x3,x8]
    [(3,1,[xf,x2]),(2,5,[x1])] [7,5,0] = true)
/-- Section 3.10 table (`n = 8`): stopping length and degree list `[8, 4, 0]`. -/
theorem table310_n8 : collatzLength (X ^ 8 + X + 1) = 3 ∧
    collatzOddDegList (X ^ 8 + X + 1) = [8, 4, 0] :=
  checkCert4_trinomial (rfl : checkCert4 (bAdd4 (bPowX4 8) [x3]) 0 0 [x3,x0,x1]
    [(3,3,[x3,x1]),(3,3,[x1])] [8,4,0] = true)
/-- Section 3.10 table (`n = 14`): stopping length and degree list `[14, 11, 8, 8, 0]`. -/
theorem table310_n14 : collatzLength (X ^ 14 + X + 1) = 5 ∧
    collatzOddDegList (X ^ 14 + X + 1) = [14, 11, 8, 8, 0] :=
  checkCert4_trinomial (rfl : checkCert4 (bAdd4 (bPowX4 14) [x3]) 0 0 [x3,x0,x0,x4]
    [(3,2,[x5,x5,xd]),(1,4,[x5,x0,x1]),(1,1,[xb,x7,x1]),(5,5,[x1])] [14,11,8,8,0] = true)
/-- Section 3.10 table (`n = 15`): stopping length and degree list `[15, 13, 8, 8, 0]`. -/
theorem table310_n15 : collatzLength (X ^ 15 + X + 1) = 5 ∧
    collatzOddDegList (X ^ 15 + X + 1) = [15, 13, 8, 8, 0] :=
  checkCert4_trinomial (rfl : checkCert4 (bAdd4 (bPowX4 15) [x3]) 0 0 [x3,x0,x0,x8]
    [(3,1,[xf,xf,xf,x2]),(2,5,[x5,x0,x1]),(1,1,[xb,x7,x1]),(5,5,[x1])] [15,13,8,8,0] = true)
/-- Section 3.10 table (`n = 16`): stopping length and degree list `[16, 12, 8, 8, 0]`. -/
theorem table310_n16 : collatzLength (X ^ 16 + X + 1) = 5 ∧
    collatzOddDegList (X ^ 16 + X + 1) = [16, 12, 8, 8, 0] :=
  checkCert4_trinomial (rfl : checkCert4 (bAdd4 (bPowX4 16) [x3]) 0 0 [x3,x0,x0,x0,x1]
    [(3,3,[x3,x3,x3,x1]),(3,3,[x5,x0,x1]),(1,1,[xb,x7,x1]),(5,5,[x1])] [16,12,8,8,0] = true)
/-- Section 3.10 table (`n = 17`): stopping length `9` and degree list. -/
theorem table310_n17 : collatzLength (X ^ 17 + X + 1) = 9 ∧
    collatzOddDegList (X ^ 17 + X + 1) = [17, 15, 14, 14, 12, 12, 12, 12, 0] :=
  checkCert4_trinomial (rfl : checkCert4 (bAdd4 (bPowX4 17) [x3]) 0 0 [x3,x0,x0,x0,x2]
    [(3,1,[xf,xf,xf,xb]),(2,1,[x5,x5,x5,x4]),(1,1,[x3,x3,xb,x5]),(3,1,[x1,x1,x0,x1]),
     (1,1,[x9,xe,x7,x1]),(1,1,[x5,x4,x1,x1]),(1,1,[xb,xd,x6,x1]),(13,1,[x1])]
    [17,15,14,14,12,12,12,12,0] = true)
/-- Section 3.10 table (`n = 18`): stopping length `9` and degree list. -/
theorem table310_n18 : collatzLength (X ^ 18 + X + 1) = 9 ∧
    collatzOddDegList (X ^ 18 + X + 1) = [18, 15, 14, 14, 12, 12, 12, 12, 0] :=
  checkCert4_trinomial (rfl : checkCert4 (bAdd4 (bPowX4 18) [x3]) 0 0 [x3,x0,x0,x0,x4]
    [(3,2,[x5,x5,x5,xd]),(1,2,[x1,x1,x1,x5]),(1,1,[x9,x6,x9,x4]),(1,3,[x1,x0,x1,x1]),
     (1,1,[x1,x8,x6,x1]),(1,1,[x1,x4,x0,x1]),(1,1,[x1,xa,x7,x1]),(1,13,[x1])]
    [18,15,14,14,12,12,12,12,0] = true)

private theorem trinomial_block_degrees_aux {A : (ZMod 2)[X]} {a b : ℕ}
    (h : collatzLength A = 9 ∧ collatzOddDegList A = [a, b, 14, 14, 12, 12, 12, 12, 0]) :
    (collatzOddSeq A 2).natDegree = 14 ∧ (collatzOddSeq A 3).natDegree = 14 ∧
    (collatzOddSeq A 4).natDegree = 12 ∧ (collatzOddSeq A 5).natDegree = 12 ∧
    (collatzOddSeq A 6).natDegree = 12 ∧ (collatzOddSeq A 7).natDegree = 12 := by
  have hget := fun (i : ℕ) (hi : i < 9) =>
    collatzOddDegList_getElem A (i := i) (by rw [h.1]; exact hi)
  simp only [h.2] at hget
  exact ⟨(hget 2 (by omega)).symm, (hget 3 (by omega)).symm, (hget 4 (by omega)).symm,
    (hget 5 (by omega)).symm, (hget 6 (by omega)).symm, (hget 7 (by omega)).symm⟩

/-- Block-degree verification for `n = 17`: `deg A_5 = deg A_7 = 14` and
`deg A_9 = deg A_{11} = deg A_{13} = deg A_{15} = 12`. -/
theorem table310_n17_block_degrees :
    (collatzOddSeq (X ^ 17 + X + 1) 2).natDegree = 14 ∧
    (collatzOddSeq (X ^ 17 + X + 1) 3).natDegree = 14 ∧
    (collatzOddSeq (X ^ 17 + X + 1) 4).natDegree = 12 ∧
    (collatzOddSeq (X ^ 17 + X + 1) 5).natDegree = 12 ∧
    (collatzOddSeq (X ^ 17 + X + 1) 6).natDegree = 12 ∧
    (collatzOddSeq (X ^ 17 + X + 1) 7).natDegree = 12 :=
  trinomial_block_degrees_aux table310_n17

/-- Block-degree verification for `n = 18`: `deg A_5 = deg A_7 = 14` and
`deg A_9 = deg A_{11} = deg A_{13} = deg A_{15} = 12`. -/
theorem table310_n18_block_degrees :
    (collatzOddSeq (X ^ 18 + X + 1) 2).natDegree = 14 ∧
    (collatzOddSeq (X ^ 18 + X + 1) 3).natDegree = 14 ∧
    (collatzOddSeq (X ^ 18 + X + 1) 4).natDegree = 12 ∧
    (collatzOddSeq (X ^ 18 + X + 1) 5).natDegree = 12 ∧
    (collatzOddSeq (X ^ 18 + X + 1) 6).natDegree = 12 ∧
    (collatzOddSeq (X ^ 18 + X + 1) 7).natDegree = 12 :=
  trinomial_block_degrees_aux table310_n18

end Section310_Trinomials

section Section311_Reciprocal

/-! ### Section 3.11: Shift equivariance and the reciprocal polynomial counterexample -/

/-- `collatzOddPrefix` commutes with `shiftOne`. -/
theorem collatzOddPrefix_shiftOne (A : (ZMod 2)[X]) :
    collatzOddPrefix (shiftOne A) = (collatzOddPrefix A).map shiftOne := by
  apply List.ext_getElem
  · simp
  · intro i hi₁ _
    have hi : i < collatzLength A := by simpa using hi₁
    simp only [collatzOddPrefix_def, List.getElem_map, List.getElem_ofFn, collatzOddSeq_shiftOne]

/-- The reciprocal polynomial `S*(X) = X ^ deg(S) * S(1 / X)` of `S : (ZMod 2)[X]`. -/
noncomputable def reciprocalPoly (S : (ZMod 2)[X]) : (ZMod 2)[X] := S.reverse

/-- Definitional unfolding lemma for `reciprocalPoly`. -/
theorem reciprocalPoly_def (S : (ZMod 2)[X]) : reciprocalPoly S = S.reverse := by rfl

/-- `reciprocalPoly 0 = 0`. -/
@[simp, grind =]
theorem reciprocalPoly_zero : reciprocalPoly 0 = 0 := by simp [reciprocalPoly_def]
/-- `reciprocalPoly 1 = 1`. -/
@[simp, grind =]
theorem reciprocalPoly_one : reciprocalPoly 1 = 1 := by
  rw [reciprocalPoly_def, ← C_1, reverse_C, C_1]
/-- `reciprocalPoly S = 0` if and only if `S = 0`. -/
@[simp, grind =]
theorem reciprocalPoly_eq_zero_iff (S : (ZMod 2)[X]) : reciprocalPoly S = 0 ↔ S = 0 := by
  simp [reciprocalPoly_def]
/-- Coefficient formula for `reciprocalPoly S`. -/
theorem coeff_reciprocalPoly (S : (ZMod 2)[X]) (i : ℕ) :
    (reciprocalPoly S).coeff i = S.coeff (revAt S.natDegree i) := coeff_reverse S i
/-- Coefficient formula for `reciprocalPoly S` at `i ≤ S.natDegree`. -/
theorem coeff_reciprocalPoly_of_le (S : (ZMod 2)[X]) {i : ℕ} (hi : i ≤ S.natDegree) :
    (reciprocalPoly S).coeff i = S.coeff (S.natDegree - i) := by
  rw [coeff_reciprocalPoly, revAt_le hi]

/-- Sum expansion `reciprocalPoly S = ∑ i ≤ S.natDegree, C (S.coeff (S.natDegree - i)) * X ^ i`.
-/
theorem reciprocalPoly_eq_sum (S : (ZMod 2)[X]) :
    reciprocalPoly S =
      ∑ i ∈ Finset.range (S.natDegree + 1), C (S.coeff (S.natDegree - i)) * X ^ i := by
  have hlt : (reciprocalPoly S).natDegree < S.natDegree + 1 :=
    Nat.lt_succ_of_le (reverse_natDegree_le S)
  rw [as_sum_range_C_mul_X_pow' (reciprocalPoly S) hlt]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi; rw [coeff_reciprocalPoly_of_le S (by omega)]

/-- Evaluation identity `eval₂ i x (reciprocalPoly S) = x ^ S.natDegree * eval₂ i (⅟x) S` for any
invertible `x` in a commutative semiring `R`. -/
theorem eval₂_reciprocalPoly_inv {R : Type*} [CommSemiring R] (i : ZMod 2 →+* R) (x : R)
    [Invertible x] (S : (ZMod 2)[X]) :
    eval₂ i x (reciprocalPoly S) = x ^ S.natDegree * eval₂ i (⅟x) S := by
  have h := eval₂_reverse_mul_pow i (⅟x) S
  have hinv : ⅟(⅟x) = x := invOf_invOf x
  rw [hinv] at h
  calc eval₂ i x (reciprocalPoly S) = eval₂ i x S.reverse * 1 := by rw [reciprocalPoly_def, mul_one]
    _ = eval₂ i x S.reverse * ((⅟x) ^ S.natDegree * x ^ S.natDegree) := by
      rw [← mul_pow, invOf_mul_self, one_pow]
    _ = (eval₂ i x S.reverse * (⅟x) ^ S.natDegree) * x ^ S.natDegree := by ring
    _ = eval₂ i (⅟x) S * x ^ S.natDegree := by rw [h]
    _ = x ^ S.natDegree * eval₂ i (⅟x) S := mul_comm _ _

/-- For an odd polynomial `S`, `reciprocalPoly S` has the same degree as `S`. -/
theorem natDegree_reciprocalPoly_of_isOddPoly {S : (ZMod 2)[X]} (hS : IsOddPoly S) :
    (reciprocalPoly S).natDegree = S.natDegree := by
  have h0 : S.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero, hS.eval_zero]; exact one_ne_zero
  have htr : S.natTrailingDegree = 0 := natTrailingDegree_eq_zero.mpr (Or.inr h0)
  rw [reciprocalPoly_def, reverse_natDegree, htr, Nat.sub_zero]

/-- Explicit reciprocal calculation from Section 3.11:
`reciprocalPoly (X ^ 8 + X ^ 3 + 1) = X ^ 8 + X ^ 5 + 1`. -/
theorem reciprocal_counterexample_eq :
    reciprocalPoly (X ^ 8 + X ^ 3 + 1) = X ^ 8 + X ^ 5 + 1 := by
  have hrev1 : (X ^ 8 + X ^ 3 : (ZMod 2)[X]).natDegree = 8 := by
    have hlt : (X ^ 3 : (ZMod 2)[X]).degree < (X ^ 8 : (ZMod 2)[X]).degree := by
      rw [degree_X_pow, degree_X_pow]; exact WithBot.coe_lt_coe.mpr (by omega)
    rw [natDegree_add_eq_left_of_degree_lt hlt, natDegree_X_pow]
  have hfac : (X ^ 8 + X ^ 3 : (ZMod 2)[X]) = X ^ 3 * (X ^ 5 + 1) := by ring
  have hrev5 : (X ^ 5 : (ZMod 2)[X]).natDegree = 5 := natDegree_X_pow 5
  have hrev_one : (1 : (ZMod 2)[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : ZMod 2)
  rw [reciprocalPoly_def, ← C_1, reverse_add_C, hrev1, hfac, reverse_X_pow_mul,
    ← C_1, reverse_add_C, hrev5, ← one_mul (X ^ 5 : (ZMod 2)[X]), reverse_mul_X_pow,
    hrev_one, C_1, one_mul]
  ring

/-- Section 3.11 counterexample (`A = X ^ 8 + X ^ 3 + 1`): length `7` and odd degree list. -/
theorem reciprocal_counterexample_A :
    collatzLength (X ^ 8 + X ^ 3 + 1) = 7 ∧
      collatzOddDegList (X ^ 8 + X ^ 3 + 1) = [8, 7, 5, 5, 4, 3, 0] := by
  have hres := checkCert4_sound (rfl : checkCert4 (bAdd4 (bPowX4 8) [x9]) 0 0 [x9,x0,x1]
    [(1,2,[x3,xd]),(3,1,[xd,x3]),(1,1,[x7,x3]),(2,1,[xf,x1]),(2,1,[xd]),(1,4,[x1])]
    [8,7,5,5,4,3,0] = true)
  rwa [toPoly4_bAdd4, toPoly4_bPowX4, toPoly4_x9, ← add_assoc] at hres

/-- Section 3.11 counterexample (`A* = X ^ 8 + X ^ 5 + 1`): length `4` and odd degree list. -/
theorem reciprocal_counterexample_A_star :
    collatzLength (reciprocalPoly (X ^ 8 + X ^ 3 + 1)) = 4 ∧
      collatzOddDegList (reciprocalPoly (X ^ 8 + X ^ 3 + 1)) = [8, 6, 6, 0] := by
  rw [reciprocal_counterexample_eq]
  have hres := checkCert4_sound (rfl : checkCert4 (bAdd4 (bPowX4 8) [x1,x2]) 0 0 [x1,x2,x1]
    [(1,3,[x5,x4]),(1,1,[xb,x5]),(7,1,[x1])] [8,6,6,0] = true)
  rwa [toPoly4_bAdd4, toPoly4_bPowX4, toPoly4_x1_x2, ← add_assoc] at hres

/-- The Collatz step does not commute with taking the reciprocal polynomial in general. -/
theorem reciprocal_not_collatz_commute :
    collatzOddSeq (reciprocalPoly (X ^ 8 + X ^ 3 + 1)) 1 ≠
      reciprocalPoly (collatzOddSeq (X ^ 8 + X ^ 3 + 1) 1) := by
  have hAne : (X ^ 8 + X ^ 3 + 1 : (ZMod 2)[X]) ≠ 0 := by
    intro h0
    have hd := congr_arg collatzOddDegList h0
    rw [reciprocal_counterexample_A.2, collatzOddDegList_zero] at hd
    simp at hd
  have hodd1 : IsOddPoly (collatzOddSeq (X ^ 8 + X ^ 3 + 1) 1) :=
    isOddPoly_collatzOddSeq hAne 1
  have hdegA1 : (collatzOddSeq (X ^ 8 + X ^ 3 + 1) 1).natDegree = 7 := by
    have hget := collatzOddDegList_getElem (X ^ 8 + X ^ 3 + 1) (i := 1)
      (by rw [reciprocal_counterexample_A.1]; omega)
    simp only [reciprocal_counterexample_A.2] at hget
    exact hget.symm
  have hdegR : (reciprocalPoly (collatzOddSeq (X ^ 8 + X ^ 3 + 1) 1)).natDegree = 7 := by
    rw [natDegree_reciprocalPoly_of_isOddPoly hodd1, hdegA1]
  have hdegL : (collatzOddSeq (reciprocalPoly (X ^ 8 + X ^ 3 + 1)) 1).natDegree = 6 := by
    have hget := collatzOddDegList_getElem (reciprocalPoly (X ^ 8 + X ^ 3 + 1)) (i := 1)
      (by rw [reciprocal_counterexample_A_star.1]; omega)
    simp only [reciprocal_counterexample_A_star.2] at hget
    exact hget.symm
  intro heq
  have hd := congr_arg Polynomial.natDegree heq
  rw [hdegL, hdegR] at hd; omega

/-- Combined Section 3.11 non-invariance witness for `reciprocalPoly`. -/
theorem exists_reciprocal_collatz_mismatch :
    ∃ A : (ZMod 2)[X], A ≠ 0 ∧
      collatzOddDegList (reciprocalPoly A) ≠ collatzOddDegList A ∧
      collatzLength (reciprocalPoly A) ≠ collatzLength A := by
  refine ⟨X ^ 8 + X ^ 3 + 1, ?_, ?_, ?_⟩
  · intro h0
    have hd := congr_arg collatzOddDegList h0
    rw [reciprocal_counterexample_A.2, collatzOddDegList_zero] at hd
    simp at hd
  · rw [reciprocal_counterexample_A_star.2, reciprocal_counterexample_A.2]; decide
  · rw [reciprocal_counterexample_A_star.1, reciprocal_counterexample_A.1]; decide

end Section311_Reciprocal

end Papers.arxiv_2308_01181
