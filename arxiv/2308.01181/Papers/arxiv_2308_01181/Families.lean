module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luis H. Gallardo, Olivier Rahavandrainy,
   "On Collatz Conjecture for binary polynomials", arXiv:2308.01181,
   https://arxiv.org/abs/2308.01181. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2308.01181/README.md.
-/

public import Papers.arxiv_2308_01181.CountingAndTermination

import Mathlib.Tactic.Ring

/-!
# Explicit Collatz Lengths for Binary Polynomial Families

This module formalizes Sections 3.1--3.8 of Gallardo and Rahavandrainy's paper *On Collatz
Conjecture for binary polynomials* (`arXiv:2308.01181`), under standard Lean axioms.

## Main declarations

* `mGeomSum`: the geometric sum `1 + M + ... + M ^ n` in `(ZMod 2)[X]`, together with its
  degree, parity, odd-part, and Frobenius-power identities (`mGeomSum_two_pow_sub_one`,
  `mGeomSum_mul_two_pow_sub_one`, `mGeomSum_two_pow_mul`, `one_add_M_pow_mul_two_pow`,
  `oddPart_one_add_M_pow_mul_two_pow`, `oddPart_mGeomSum_of_odd`).
* `collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul`,
  `collatzLength_one_add_M_pow_mul_one_add_M_pow_mul`: master `(1 + M)`-chain telescoping lemma
  for polynomials of the form `1 + M ^ a * (1 + M) ^ b * S`.
* `collatzLength_mGeomSum_pow_two_pow`: unified formula for
  `collatzLength ((mGeomSum n) ^ (2 ^ u))` for all `n ≥ 1` and `u : ℕ`.
* `family1_collatzLength` through `family8_collatzLength`: explicit odd sequences and stopping
  lengths for the eight polynomial families in Sections 3.1--3.8.

## Source correspondence

* Section 3.1, Lemma `lemmecas1j=0` (`main.tex`, lines
  184--192): `family1_collatzOddSeq` through `family1_collatzLength`.
* Section 3.2, Lemma `lemmecasM2r` (`main.tex`, lines 193--201): `family2_collatzOddSeq`,
  `family2_collatzOddSeq_natDegree`, `family2_collatzLength`.
* Section 3.3, Lemma `lemmecasM2r-2`, Proposition `lemmecasM2r-2v`, and Corollary `corollM2v`
  (`main.tex`, lines 202--310): `collatzLength_mGeomSum_pow_two_pow`,
  `family3_two_collatzLength`, `family3_even_collatzLength`,
  `family3_even_collatzLength_general`, `family3_corollM2v`.
* Section 3.4, Lemma `cas2rmoinsj` (`main.tex`, lines 311--330): `family4_j_one_oddPart`,
  `family4_j_one_collatzLength`, `family4_even_collatzLength_of_le`,
  `family4_even_collatzLength`, `family4_odd_collatzLength_of_le`, `family4_odd_collatzLength`.
* Section 3.5, Proposition `partcase1` (`main.tex`, lines 331--347): `oddPart_M_pow_add_one`,
  `family5_collatzLength`.
* Section 3.6, Proposition `theofam2` (`main.tex`, lines 364--378): `family6_collatzLength_zero`,
  `family6_collatzLength_pos`, `family6_collatzLength`.
* Section 3.7, Proposition `theofam3` (`main.tex`, lines 395--417): `family7_collatzOddSeq`,
  `family7_collatzLength`.
* Section 3.8, Proposition `theofam5` (`main.tex`, lines 433--466): `family8_collatzOddSeq`,
  `family8_collatzLength_two_pow`, `family8_collatzLength_two_pow_mul_odd`,
  `family8_collatzLength_two_pow_add_one`, `family8_collatzLength_odd`,
  `family8_collatzLength`.

## Formalization notes

* In Proposition `lemmecasM2r-2v` (`main.tex`, lines 225--304), the stated formula
  `ℓ_A = 2 ^ u * (2 * v - 1) + 1` requires the bound `2 * v ≤ 2 ^ (r - 1)`: the source proof
  applies the `r' ≥ 2` base case to `r' = r - t₁ - t₂`, which need not hold when
  `2 * v > 2 ^ (r - 1)` (for instance, `r = 4`, `v = 5`, `u = 1` gives `2 ^ 4 - 10 = 6`, where
  `ℓ_A = 3` rather than `19`). We formalize the sharp statement under `2 * v ≤ 2 ^ (r - 1)` in
  `family3_even_collatzLength` and the general formula for all `1 ≤ 2 * v < 2 ^ r` in
  `family3_even_collatzLength_general`.
-/

@[expose] public section

namespace Papers.arxiv_2308_01181

open Polynomial

section ArithmeticHelpers

private theorem exists_two_pow_mul_odd {n : ℕ} (hn : 1 ≤ n) :
    ∃ t K : ℕ, Odd K ∧ n = 2 ^ t * K := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | hodd
    · have hm_pos : 1 ≤ m := by omega
      obtain ⟨t, K, hK, hKm⟩ := ih m (by omega) hm_pos
      refine ⟨t + 1, K, hK, ?_⟩
      rw [hm, hKm, pow_succ']
      ring
    · exact ⟨0, n, hodd, by simp⟩

private theorem le_two_pow_pred {n : ℕ} (hn : 1 ≤ n) : n ≤ 2 ^ (n - 1) := by
  induction n with
  | zero => omega
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · have ihk := ih hk
      rw [Nat.add_sub_cancel]
      have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      omega

end ArithmeticHelpers

section GeomSumM

/-! ### Geometric sums in `M` and powers of `1 + M ^ n` -/

/-- The geometric sum `1 + M + ... + M ^ n` in `(ZMod 2)[X]`. -/
noncomputable def mGeomSum (n : ℕ) : (ZMod 2)[X] :=
  ∑ i ∈ Finset.range (n + 1), M ^ i

/-- Definitional unfolding lemma for `mGeomSum`. -/
theorem mGeomSum_def (n : ℕ) : mGeomSum n = ∑ i ∈ Finset.range (n + 1), M ^ i :=
  rfl

/-- `mGeomSum 0 = 1`. -/
@[simp, grind =]
theorem mGeomSum_zero : mGeomSum 0 = 1 := by
  simp [mGeomSum_def]

/-- Inductive step for `mGeomSum`: `mGeomSum (n + 1) = mGeomSum n + M ^ (n + 1)`. -/
theorem mGeomSum_succ (n : ℕ) : mGeomSum (n + 1) = mGeomSum n + M ^ (n + 1) := by
  rw [mGeomSum_def, mGeomSum_def, Finset.sum_range_succ]

/-- Shifted recurrence for `mGeomSum`: `mGeomSum (n + 1) = 1 + M * mGeomSum n`. -/
theorem mGeomSum_succ_shift (n : ℕ) : mGeomSum (n + 1) = 1 + M * mGeomSum n := by
  rw [mGeomSum_def, mGeomSum_def, Finset.sum_range_succ', pow_zero, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

/-- Key identity `(1 + M) * mGeomSum n = 1 + M ^ (n + 1)`. -/
theorem one_add_M_mul_mGeomSum (n : ℕ) : (1 + M) * mGeomSum n = 1 + M ^ (n + 1) := by
  rw [mGeomSum_def]
  exact one_add_mul_geom M (n + 1)

/-- Variant of `one_add_M_mul_mGeomSum` with `M + 1`. -/
theorem M_add_one_mul_mGeomSum (n : ℕ) : (M + 1) * mGeomSum n = 1 + M ^ (n + 1) := by
  rw [add_comm M 1, one_add_M_mul_mGeomSum]

/-- For `1 ≤ n`, `1 + M ^ n` has degree `2 * n`. -/
theorem natDegree_one_add_M_pow {n : ℕ} (hn : 1 ≤ n) : (1 + M ^ n).natDegree = 2 * n := by
  have hlt : (1 : (ZMod 2)[X]).degree < (M ^ n).degree := by
    have hmn : (M ^ n).degree = (2 * n : ℕ) := by
      rw [degree_eq_natDegree (pow_ne_zero n M_ne_zero), monic_M.natDegree_pow, natDegree_M,
        mul_comm]
    rw [hmn, degree_one]
    norm_cast
    omega
  rw [degree_add_eq_right_of_degree_lt hlt |> natDegree_eq_of_degree_eq,
    monic_M.natDegree_pow, natDegree_M, mul_comm]

/-- For `1 ≤ n`, `1 + M ^ n ≠ 0`. -/
theorem one_add_M_pow_ne_zero {n : ℕ} (hn : 1 ≤ n) : 1 + M ^ n ≠ 0 := by
  intro h0
  have hdeg := natDegree_one_add_M_pow hn
  rw [h0, natDegree_zero] at hdeg
  omega

/-- Every `mGeomSum n` is nonzero. -/
theorem mGeomSum_ne_zero (n : ℕ) : mGeomSum n ≠ 0 := by
  intro h0
  have h := one_add_M_mul_mGeomSum n
  rw [h0, mul_zero] at h
  exact one_add_M_pow_ne_zero (by omega : 1 ≤ n + 1) h.symm

/-- The degree of `mGeomSum n` is `2 * n`. -/
theorem natDegree_mGeomSum (n : ℕ) : (mGeomSum n).natDegree = 2 * n := by
  have h := congr_arg Polynomial.natDegree (one_add_M_mul_mGeomSum n)
  rw [natDegree_mul one_add_M_ne_zero (mGeomSum_ne_zero n), natDegree_one_add_M,
    natDegree_one_add_M_pow (by omega : 1 ≤ n + 1)] at h
  omega

/-- Evaluating `mGeomSum n` at `0` yields `((n + 1 : ℕ) : ZMod 2)`. -/
@[simp, grind =]
theorem eval_zero_mGeomSum (n : ℕ) : (mGeomSum n).eval 0 = ((n + 1 : ℕ) : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mGeomSum_succ, eval_add, eval_pow, eval_zero_M, one_pow, ih]
    push_cast
    ring

/-- Evaluating `mGeomSum n` at `1` yields `((n + 1 : ℕ) : ZMod 2)`. -/
@[simp, grind =]
theorem eval_one_mGeomSum (n : ℕ) : (mGeomSum n).eval 1 = ((n + 1 : ℕ) : ZMod 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [mGeomSum_succ, eval_add, eval_pow, eval_one_M, one_pow, ih]
    push_cast
    ring

private theorem zmod_two_natCast_succ_eq_one_iff (n : ℕ) :
    ((n + 1 : ℕ) : ZMod 2) = 1 ↔ Even n := by
  rw [Nat.even_iff]
  have hmod : ((n + 1 : ℕ) : ZMod 2) = (((n + 1) % 2 : ℕ) : ZMod 2) := by
    rw [ZMod.natCast_eq_natCast_iff]
    exact (Nat.mod_modEq (n + 1) 2).symm
  rw [hmod]
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · have hm : (n + 1) % 2 = 1 := by omega
    simp [h, hm]
  · have hm : (n + 1) % 2 = 0 := by omega
    simp [h, hm]

/-- `mGeomSum n` is odd if and only if `n` is even. -/
theorem isOddPoly_mGeomSum_iff (n : ℕ) : IsOddPoly (mGeomSum n) ↔ Even n := by
  simp only [isOddPoly_def, eval_zero_mGeomSum, eval_one_mGeomSum, and_self,
    zmod_two_natCast_succ_eq_one_iff]

/-- If `n` is even, `mGeomSum n` is odd. -/
theorem isOddPoly_mGeomSum_of_even {n : ℕ} (hn : Even n) : IsOddPoly (mGeomSum n) :=
  (isOddPoly_mGeomSum_iff n).mpr hn

/-- If `n` is odd, `mGeomSum n` is even. -/
theorem isEvenPoly_mGeomSum_of_odd {n : ℕ} (hn : Odd n) : IsEvenPoly (mGeomSum n) := by
  rw [isEvenPoly_def, isOddPoly_mGeomSum_iff, Nat.not_even_iff_odd]
  exact hn

/-- `mGeomSum (2 ^ r - 1) = (1 + M) ^ (2 ^ r - 1)` for all `r : ℕ`. -/
theorem mGeomSum_two_pow_sub_one (r : ℕ) : mGeomSum (2 ^ r - 1) = (1 + M) ^ (2 ^ r - 1) := by
  have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by omega)
  apply mul_left_cancel₀ one_add_M_ne_zero
  rw [one_add_M_mul_mGeomSum, Nat.sub_add_cancel hpos, ← one_add_pow_two_pow,
    ← Nat.sub_add_cancel hpos, pow_succ', Nat.sub_add_cancel hpos]

/-- For `1 ≤ K`,
`mGeomSum (2 ^ t * K - 1) = (1 + M) ^ (2 ^ t - 1) * (mGeomSum (K - 1)) ^ (2 ^ t)`. -/
theorem mGeomSum_mul_two_pow_sub_one (t K : ℕ) (hK : 1 ≤ K) :
    mGeomSum (2 ^ t * K - 1) = (1 + M) ^ (2 ^ t - 1) * (mGeomSum (K - 1)) ^ (2 ^ t) := by
  have h2t : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by omega)
  have hprod : 1 ≤ 2 ^ t * K := Nat.mul_pos (Nat.pow_pos (by omega)) hK
  apply mul_left_cancel₀ one_add_M_ne_zero
  calc
    (1 + M) * mGeomSum (2 ^ t * K - 1) = 1 + M ^ (2 ^ t * K) := by
      rw [one_add_M_mul_mGeomSum, Nat.sub_add_cancel hprod]
    _ = (1 + M ^ K) ^ (2 ^ t) := by
      rw [one_add_pow_two_pow, mul_comm (2 ^ t) K, pow_mul]
    _ = ((1 + M) * mGeomSum (K - 1)) ^ (2 ^ t) := by
      rw [one_add_M_mul_mGeomSum, Nat.sub_add_cancel hK]
    _ = (1 + M) ^ (2 ^ t) * (mGeomSum (K - 1)) ^ (2 ^ t) := by
      rw [mul_pow]
    _ = (1 + M) * ((1 + M) ^ (2 ^ t - 1) * (mGeomSum (K - 1)) ^ (2 ^ t)) := by
      rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel h2t]

/-- For `1 ≤ K`,
`mGeomSum (2 ^ t * K) = 1 + M * (1 + M) ^ (2 ^ t - 1) * (mGeomSum (K - 1)) ^ (2 ^ t)`. -/
theorem mGeomSum_two_pow_mul (t K : ℕ) (hK : 1 ≤ K) :
    mGeomSum (2 ^ t * K) = 1 + M * (1 + M) ^ (2 ^ t - 1) * (mGeomSum (K - 1)) ^ (2 ^ t) := by
  have hprod : 1 ≤ 2 ^ t * K := Nat.mul_pos (Nat.pow_pos (by omega)) hK
  conv_lhs => rw [← Nat.sub_add_cancel hprod]
  rw [mGeomSum_succ_shift, mGeomSum_mul_two_pow_sub_one t K hK]
  ring

/-- For `1 ≤ b`, `1 + M ^ (2 ^ a * b) = (1 + M) ^ (2 ^ a) * (mGeomSum (b - 1)) ^ (2 ^ a)`. -/
theorem one_add_M_pow_mul_two_pow (a b : ℕ) (hb : 1 ≤ b) :
    1 + M ^ (2 ^ a * b) = (1 + M) ^ (2 ^ a) * (mGeomSum (b - 1)) ^ (2 ^ a) := by
  calc
    1 + M ^ (2 ^ a * b) = (1 + M ^ b) ^ (2 ^ a) := by
      rw [one_add_pow_two_pow, mul_comm (2 ^ a) b, pow_mul]
    _ = ((1 + M) * mGeomSum (b - 1)) ^ (2 ^ a) := by
      rw [one_add_M_mul_mGeomSum, Nat.sub_add_cancel hb]
    _ = (1 + M) ^ (2 ^ a) * (mGeomSum (b - 1)) ^ (2 ^ a) := mul_pow _ _ _

/-- For `b` odd, `oddPart (1 + M ^ (2 ^ a * b)) = (mGeomSum (b - 1)) ^ (2 ^ a)`. -/
theorem oddPart_one_add_M_pow_mul_two_pow (a b : ℕ) (hb : Odd b) :
    oddPart (1 + M ^ (2 ^ a * b)) = (mGeomSum (b - 1)) ^ (2 ^ a) := by
  have hb_pos : 1 ≤ b := hb.pos
  have heven : Even (b - 1) := by
    obtain ⟨m, rfl⟩ := hb
    exact ⟨m, by omega⟩
  have hodd : IsOddPoly ((mGeomSum (b - 1)) ^ (2 ^ a)) :=
    (isOddPoly_mGeomSum_of_even heven).pow (2 ^ a)
  exact (valX_valXAddOne_oddPart_of_one_add_M_pow hodd
    (one_add_M_pow_mul_two_pow a b hb_pos)).2.2

/-- If `n + 1 = 2 ^ a * b` with `Odd b`, then
`oddPart (mGeomSum n) = (mGeomSum (b - 1)) ^ (2 ^ a)`. -/
theorem oddPart_mGeomSum_of_odd {n a b : ℕ} (hb : Odd b) (hn : n + 1 = 2 ^ a * b) :
    oddPart (mGeomSum n) = (mGeomSum (b - 1)) ^ (2 ^ a) := by
  have hprod : 1 ≤ 2 ^ a * b := Nat.mul_pos (Nat.pow_pos (by omega)) hb.pos
  have hn' : n = 2 ^ a * b - 1 := by omega
  have heven : Even (b - 1) := by
    obtain ⟨m, rfl⟩ := hb
    exact ⟨m, by omega⟩
  have hodd : IsOddPoly ((mGeomSum (b - 1)) ^ (2 ^ a)) :=
    (isOddPoly_mGeomSum_of_even heven).pow (2 ^ a)
  rw [hn']
  exact (valX_valXAddOne_oddPart_of_one_add_M_pow hodd
    (mGeomSum_mul_two_pow_sub_one a b hb.pos)).2.2

end GeomSumM

section LinearChain

/-! ### Master `(1 + M)`-chain telescoping lemma -/

/-- Any polynomial `1 + M ^ a * (1 + M) ^ b * S` with `1 ≤ b` is odd. -/
theorem isOddPoly_one_add_M_pow_mul_one_add_M_pow_mul (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (S : (ZMod 2)[X]) : IsOddPoly (1 + M ^ a * (1 + M) ^ b * S) := by
  have heq : 1 + M ^ a * (1 + M) ^ b * S = 1 + (M ^ a * S) * (1 + M) ^ b := by ring
  rw [heq]
  exact isOddPoly_one_add_mul_of_dvd_one_add_M (dvd_pow_self (1 + M) (by omega))

/-- For `1 ≤ b` and `S ≠ 0`,
`(1 + M ^ a * (1 + M) ^ b * S).natDegree = 2 * (a + b) + S.natDegree`. -/
theorem natDegree_one_add_M_pow_mul_one_add_M_pow_mul (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {S : (ZMod 2)[X]} (hS : S ≠ 0) :
    (1 + M ^ a * (1 + M) ^ b * S).natDegree = 2 * (a + b) + S.natDegree := by
  have hP1 : M ^ a * (1 + M) ^ b ≠ 0 :=
    mul_ne_zero (pow_ne_zero a M_ne_zero) (pow_ne_zero b one_add_M_ne_zero)
  have hP : M ^ a * (1 + M) ^ b * S ≠ 0 := mul_ne_zero hP1 hS
  have hdegP : (M ^ a * (1 + M) ^ b * S).natDegree = 2 * (a + b) + S.natDegree := by
    rw [natDegree_mul hP1 hS, natDegree_mul (pow_ne_zero a M_ne_zero)
        (pow_ne_zero b one_add_M_ne_zero),
      monic_M.natDegree_pow, natDegree_M, monic_one_add_M.natDegree_pow, natDegree_one_add_M]
    omega
  have hlt : (1 : (ZMod 2)[X]).degree < (M ^ a * (1 + M) ^ b * S).degree := by
    rw [degree_eq_natDegree hP, hdegP, degree_one]
    norm_cast
    omega
  rw [degree_add_eq_right_of_degree_lt hlt |> natDegree_eq_of_degree_eq, hdegP]

/-- Exact formula for the `k`-th odd iterate along a `(1 + M)`-chain for `k < b`. -/
theorem collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (S : (ZMod 2)[X]) {k : ℕ} (hk : k < b) :
    collatzOddSeq (1 + M ^ a * (1 + M) ^ b * S) k =
      1 + M ^ (a + k) * (1 + M) ^ (b - k) * S := by
  induction k with
  | zero =>
    rw [collatzOddSeq_zero, add_zero, Nat.sub_zero]
    exact oddPart_of_isOddPoly (isOddPoly_one_add_M_pow_mul_one_add_M_pow_mul a hb S)
  | succ k ih =>
    have ihk := ih (by omega)
    rw [collatzOddSeq_succ, ihk]
    have hbk : b - k = (b - (k + 1)) + 1 := by omega
    have hstep : 1 + M * (1 + M ^ (a + k) * (1 + M) ^ (b - k) * S) =
        (1 + M) ^ 1 * (1 + M ^ (a + (k + 1)) * (1 + M) ^ (b - (k + 1)) * S) := by
      rw [hbk, pow_succ (1 + M) (b - (k + 1)), pow_one,
        show a + (k + 1) = (a + k) + 1 by omega, pow_succ M (a + k)]
      ring
    have hodd : IsOddPoly (1 + M ^ (a + (k + 1)) * (1 + M) ^ (b - (k + 1)) * S) :=
      isOddPoly_one_add_M_pow_mul_one_add_M_pow_mul (a + (k + 1)) (by omega) S
    exact collatzOddStep_of_eq_one_add_M_pow_mul hodd hstep

/-- Degree constancy along a `(1 + M)`-chain for `k < b`. -/
theorem collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_natDegree (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {S : (ZMod 2)[X]} (hS : S ≠ 0) {k : ℕ} (hk : k < b) :
    (collatzOddSeq (1 + M ^ a * (1 + M) ^ b * S) k).natDegree = 2 * (a + b) + S.natDegree := by
  rw [collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul a hb S hk,
    natDegree_one_add_M_pow_mul_one_add_M_pow_mul (a + k) (by omega) hS,
    show a + k + (b - k) = a + b by omega]

/-- Non-termination of the first `b` odd terms along a `(1 + M)`-chain when `S ≠ 0`. -/
theorem collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_ne_one (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {S : (ZMod 2)[X]} (hS : S ≠ 0) {k : ℕ} (hk : k < b) :
    collatzOddSeq (1 + M ^ a * (1 + M) ^ b * S) k ≠ 1 := by
  intro h1
  have hdeg := collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_natDegree a hb hS hk
  rw [h1, natDegree_one] at hdeg
  omega

/-- Value of the `b`-th odd iterate at the end of a `(1 + M)`-chain. -/
theorem collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_stop (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    (S : (ZMod 2)[X]) :
    collatzOddSeq (1 + M ^ a * (1 + M) ^ b * S) b = oddPart (1 + M ^ (a + b) * S) := by
  obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  rw [collatzOddSeq_succ, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul a hb S (by omega),
    collatzOddStep_def]
  have hbk : b' + 1 - b' = 1 := by omega
  have hab : a + b' + 1 = a + (b' + 1) := by omega
  have hfac : 1 + M * (1 + M ^ (a + b') * (1 + M) ^ (b' + 1 - b') * S) =
      (1 + M) * (1 + M ^ (a + (b' + 1)) * S) := by
    rw [hbk, pow_one, ← hab, pow_succ M (a + b')]
    ring
  rw [hfac, oddPart_mul]
  simpa using congr_arg (· * oddPart (1 + M ^ (a + (b' + 1)) * S)) (oddPart_one_add_M_pow 1)

/-- Master telescoping theorem for `1 + M ^ a * (1 + M) ^ b * S` when `1 ≤ b` and `S ≠ 0`. -/
theorem collatzLength_one_add_M_pow_mul_one_add_M_pow_mul (a : ℕ) {b : ℕ} (hb : 1 ≤ b)
    {S : (ZMod 2)[X]} (hS : S ≠ 0) :
    collatzLength (1 + M ^ a * (1 + M) ^ b * S) = b + collatzLength (1 + M ^ (a + b) * S) := by
  have hA : 1 + M ^ a * (1 + M) ^ b * S ≠ 0 :=
    (isOddPoly_one_add_M_pow_mul_one_add_M_pow_mul a hb S).ne_zero
  rw [collatzLength_eq_add_of_collatzOddSeq_eq hA
      (fun _ hk => collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_ne_one a hb hS hk)
      (collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_stop a hb S),
    collatzLength_oddPart]

/-- Special case `S = 1` of the master telescoping theorem. -/
theorem collatzLength_one_add_M_pow_mul_one_add_M_pow (a : ℕ) {b : ℕ} (hb : 1 ≤ b) :
    collatzLength (1 + M ^ a * (1 + M) ^ b) = b + collatzLength (1 + M ^ (a + b)) := by
  simpa using collatzLength_one_add_M_pow_mul_one_add_M_pow_mul a hb (S := 1) one_ne_zero

end LinearChain

section Section31_Family1

/-! ### Section 3.1: Family `{M ^ (2 ^ r) + ... + M + 1 : r ≥ 1}` -/

private theorem family1_eq (r : ℕ) :
    mGeomSum (2 ^ r) = 1 + M ^ 1 * (1 + M) ^ (2 ^ r - 1) * 1 := by
  rw [show (2 ^ r : ℕ) = 2 ^ r * 1 by ring, mGeomSum_two_pow_mul r 1 le_rfl]
  simp

/-- Section 3.1 (`lemmecas1j=0`), odd sequence terms for `0 ≤ k ≤ 2 ^ r - 2`. -/
theorem family1_collatzOddSeq {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ 2 ^ r - 2) :
    collatzOddSeq (mGeomSum (2 ^ r)) k = 1 + M ^ (k + 1) * (M + 1) ^ (2 ^ r - k - 1) := by
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hb : 1 ≤ 2 ^ r - 1 := by omega
  rw [family1_eq, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul 1 hb 1 (by omega)]
  rw [add_comm M 1, show 1 + k = k + 1 by omega, show 2 ^ r - 1 - k = 2 ^ r - k - 1 by omega,
    mul_one]

/-- Section 3.1 (`lemmecas1j=0`), degree preservation for `0 ≤ k ≤ 2 ^ r - 2`. -/
theorem family1_collatzOddSeq_natDegree {r k : ℕ} (hr : 1 ≤ r) (hk : k ≤ 2 ^ r - 2) :
    (collatzOddSeq (mGeomSum (2 ^ r)) k).natDegree = (mGeomSum (2 ^ r)).natDegree := by
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hb : 1 ≤ 2 ^ r - 1 := by omega
  rw [family1_eq, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_natDegree 1 hb one_ne_zero
      (by omega),
    natDegree_one, add_zero, ← family1_eq, natDegree_mGeomSum]
  omega

/-- Section 3.1 (`lemmecas1j=0`), termination at index `2 ^ r - 1`. -/
theorem family1_collatzOddSeq_term {r : ℕ} (hr : 1 ≤ r) :
    collatzOddSeq (mGeomSum (2 ^ r)) (2 ^ r - 1) = 1 := by
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hb : 1 ≤ 2 ^ r - 1 := by omega
  rw [family1_eq, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_stop 1 hb 1,
    Nat.add_sub_cancel' (by omega : 1 ≤ 2 ^ r), mul_one, ← one_add_pow_two_pow,
    oddPart_one_add_M_pow]

/-- Section 3.1 (`lemmecas1j=0`), stopping length `ℓ_{mGeomSum (2 ^ r)} = 2 ^ r`. -/
theorem family1_collatzLength {r : ℕ} (hr : 1 ≤ r) :
    collatzLength (mGeomSum (2 ^ r)) = 2 ^ r := by
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hb : 1 ≤ 2 ^ r - 1 := by omega
  rw [family1_eq, collatzLength_one_add_M_pow_mul_one_add_M_pow_mul 1 hb one_ne_zero,
    Nat.add_sub_cancel' (by omega : 1 ≤ 2 ^ r), mul_one, ← one_add_pow_two_pow,
    ← collatzLength_oddPart, oddPart_one_add_M_pow, collatzLength_one]
  omega

end Section31_Family1

section Section32_Family2

/-! ### Section 3.2: Family `{(M ^ (2 ^ r) + ... + M + 1) ^ (2 ^ u) : r ≥ 1, u ≥ 1}` -/

private theorem family2_eq (r u : ℕ) :
    (mGeomSum (2 ^ r)) ^ (2 ^ u) =
      1 + M ^ (2 ^ u) * (1 + M) ^ (2 ^ u * (2 ^ r - 1)) * 1 := by
  calc
    (mGeomSum (2 ^ r)) ^ (2 ^ u) = (1 + M * (1 + M) ^ (2 ^ r - 1)) ^ (2 ^ u) := by
      have h := family1_eq r
      rw [pow_one, mul_one] at h
      rw [h]
    _ = 1 + M ^ (2 ^ u) * (1 + M) ^ (2 ^ u * (2 ^ r - 1)) * 1 := by
      rw [one_add_pow_two_pow, mul_pow, ← pow_mul, mul_comm (2 ^ r - 1) (2 ^ u), mul_one]

/-- Section 3.2 (`lemmecasM2r`), odd sequence terms for `k < 2 ^ u * (2 ^ r - 1)`. -/
theorem family2_collatzOddSeq {r u k : ℕ} (hk : k < 2 ^ u * (2 ^ r - 1)) :
    collatzOddSeq ((mGeomSum (2 ^ r)) ^ (2 ^ u)) k =
      1 + M ^ (2 ^ u + k) * (1 + M) ^ (2 ^ u * (2 ^ r - 1) - k) := by
  have hb : 1 ≤ 2 ^ u * (2 ^ r - 1) := by omega
  rw [family2_eq, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul (2 ^ u) hb 1 hk, mul_one]

/-- Section 3.2 (`lemmecasM2r`), degree preservation for `k < 2 ^ u * (2 ^ r - 1)`. -/
theorem family2_collatzOddSeq_natDegree {r u k : ℕ} (hk : k < 2 ^ u * (2 ^ r - 1)) :
    (collatzOddSeq ((mGeomSum (2 ^ r)) ^ (2 ^ u)) k).natDegree =
      ((mGeomSum (2 ^ r)) ^ (2 ^ u)).natDegree := by
  have hb : 1 ≤ 2 ^ u * (2 ^ r - 1) := by omega
  rw [family2_eq, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul_natDegree (2 ^ u) hb
      one_ne_zero hk,
    ← natDegree_one_add_M_pow_mul_one_add_M_pow_mul (2 ^ u) hb one_ne_zero]

/-- Section 3.2 (`lemmecasM2r`), stopping length `ℓ_{(mGeomSum (2 ^ r)) ^ (2 ^ u)}`. -/
theorem family2_collatzLength {r : ℕ} (hr : 1 ≤ r) (u : ℕ) :
    collatzLength ((mGeomSum (2 ^ r)) ^ (2 ^ u)) = 2 ^ u * (2 ^ r - 1) + 1 := by
  have h2r : 2 ≤ 2 ^ r := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
  have hb : 1 ≤ 2 ^ u * (2 ^ r - 1) :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
  have hexp : 2 ^ u + 2 ^ u * (2 ^ r - 1) = 2 ^ (u + r) := by
    calc
      2 ^ u + 2 ^ u * (2 ^ r - 1) = 2 ^ u * (1 + (2 ^ r - 1)) := by ring
      _ = 2 ^ u * 2 ^ r := by rw [Nat.add_sub_of_le (by omega : 1 ≤ 2 ^ r)]
      _ = 2 ^ (u + r) := (pow_add 2 u r).symm
  rw [family2_eq, collatzLength_one_add_M_pow_mul_one_add_M_pow_mul (2 ^ u) hb one_ne_zero,
    hexp, mul_one, ← one_add_pow_two_pow, ← collatzLength_oddPart, oddPart_one_add_M_pow,
    collatzLength_one]

end Section32_Family2

section Section33_Family3

/-! ### Section 3.3: Family `{(M ^ (2 ^ r - 2v) + ... + M + 1) ^ (2 ^ u)}` -/

/-- Unified stopping-length formula for `(mGeomSum n) ^ (2 ^ u)` for all `n ≥ 1` and `u : ℕ`,
where `r ≥ 1` is the unique exponent satisfying `2 ^ (r - 1) ≤ n < 2 ^ r`. -/
theorem collatzLength_mGeomSum_pow_two_pow {n u r : ℕ} (hn : 1 ≤ n) (hr : 1 ≤ r)
    (hlo : 2 ^ (r - 1) ≤ n) (hhi : n < 2 ^ r) :
    collatzLength ((mGeomSum n) ^ (2 ^ u)) = 2 ^ u * (2 ^ r - n - 1) + 1 := by
  induction n using Nat.strong_induction_on generalizing u r with
  | ind n ih =>
    rcases Nat.even_or_odd n with heven | hodd
    · obtain ⟨m, hm⟩ := heven
      have hm_pos : 1 ≤ m := by omega
      obtain ⟨t, K, hK, hm_eq⟩ := exists_two_pow_mul_odd hm_pos
      have hn_eq : n = 2 ^ (t + 1) * K := by
        rw [hm, hm_eq, pow_succ']
        ring
      have h2t_ge : 2 ≤ 2 ^ (t + 1) := by
        calc
          2 = 2 ^ 1 := by simp
          _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      have hK_lt : K < n := by
        have h2K : 2 * K ≤ 2 ^ (t + 1) * K := Nat.mul_le_mul_right K h2t_ge
        have hK_pos : 1 ≤ K := hK.pos
        omega
      have ht1 : t + 1 < r := by
        by_contra hge
        have hpow : 2 ^ r ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        have hle : 2 ^ r ≤ n := by
          rw [hn_eq]
          exact hpow.trans (Nat.le_mul_of_pos_right _ hK.pos)
        omega
      have hr' : 1 ≤ r - (t + 1) := by omega
      have hlo' : 2 ^ (r - (t + 1) - 1) ≤ K := by
        by_contra hlt
        have hKlt : K < 2 ^ (r - (t + 1) - 1) := by omega
        have hmul : 2 ^ (t + 1) * K < 2 ^ (t + 1) * 2 ^ (r - (t + 1) - 1) :=
          Nat.mul_lt_mul_of_pos_left hKlt (Nat.pow_pos (by omega))
        have hpow : 2 ^ (t + 1) * 2 ^ (r - (t + 1) - 1) = 2 ^ (r - 1) := by
          rw [← pow_add, show t + 1 + (r - (t + 1) - 1) = r - 1 by omega]
        omega
      have hhi' : K < 2 ^ (r - (t + 1)) := by
        by_contra hge
        have hKle : 2 ^ (r - (t + 1)) ≤ K := by omega
        have hmul : 2 ^ (t + 1) * 2 ^ (r - (t + 1)) ≤ 2 ^ (t + 1) * K :=
          Nat.mul_le_mul_left _ hKle
        have hpow : 2 ^ (t + 1) * 2 ^ (r - (t + 1)) = 2 ^ r := by
          rw [← pow_add, show t + 1 + (r - (t + 1)) = r by omega]
        omega
      have hstep : (mGeomSum n) ^ (2 ^ u) =
          1 + M ^ (2 ^ u) * (1 + M) ^ (2 ^ u * (2 ^ (t + 1) - 1)) *
            (mGeomSum (K - 1)) ^ (2 ^ (u + (t + 1))) := by
        rw [hn_eq, mGeomSum_two_pow_mul (t + 1) K hK.pos, one_add_pow_two_pow, mul_pow,
          mul_pow, ← pow_mul, ← pow_mul, pow_add 2 u (t + 1)]
        ring
      have hb_pos : 1 ≤ 2 ^ u * (2 ^ (t + 1) - 1) :=
        Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)
      have hS : (mGeomSum (K - 1)) ^ (2 ^ (u + (t + 1))) ≠ 0 :=
        pow_ne_zero _ (mGeomSum_ne_zero _)
      have hlen := collatzLength_one_add_M_pow_mul_one_add_M_pow_mul (2 ^ u) hb_pos hS
      rw [← hstep] at hlen
      have hsum_exp : 2 ^ u + 2 ^ u * (2 ^ (t + 1) - 1) = 2 ^ (u + (t + 1)) := by
        calc
          2 ^ u + 2 ^ u * (2 ^ (t + 1) - 1) = 2 ^ u * (1 + (2 ^ (t + 1) - 1)) := by ring
          _ = 2 ^ u * 2 ^ (t + 1) := by rw [Nat.add_sub_of_le (by omega : 1 ≤ 2 ^ (t + 1))]
          _ = 2 ^ (u + (t + 1)) := (pow_add 2 u (t + 1)).symm
      have hnext : 1 + M ^ (2 ^ (u + (t + 1))) * (mGeomSum (K - 1)) ^ (2 ^ (u + (t + 1))) =
          (mGeomSum K) ^ (2 ^ (u + (t + 1))) := by
        rw [← mul_pow, ← one_add_pow_two_pow]
        congr 1
        conv_rhs => rw [← Nat.sub_add_cancel hK.pos, mGeomSum_succ_shift]
      rw [hsum_exp, hnext] at hlen
      have hih := ih K hK_lt hK.pos hr' hlo' hhi' (u := u + (t + 1))
      rw [hlen, hih]
      have hpow_r : 2 ^ (t + 1) * 2 ^ (r - (t + 1)) = 2 ^ r := by
        rw [← pow_add, show t + 1 + (r - (t + 1)) = r by omega]
      have hle_sum : n + 2 ^ (t + 1) ≤ 2 ^ r := by
        calc
          n + 2 ^ (t + 1) = 2 ^ (t + 1) * (K + 1) := by rw [hn_eq]; ring
          _ ≤ 2 ^ (t + 1) * 2 ^ (r - (t + 1)) := Nat.mul_le_mul_left _ hhi'
          _ = 2 ^ r := hpow_r
      have hcalc : (2 ^ (t + 1) - 1) + 2 ^ (t + 1) * (2 ^ (r - (t + 1)) - K - 1) =
          2 ^ r - n - 1 := by
        rw [Nat.mul_sub, Nat.mul_sub, hpow_r, mul_one, ← hn_eq]
        omega
      rw [pow_add 2 u (t + 1), mul_assoc, ← add_assoc, ← mul_add, hcalc]
    · obtain ⟨c, w, hw, hnw⟩ := exists_two_pow_mul_odd (by omega : 1 ≤ n + 1)
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with rfl | hcpos
        · exfalso
          simp only [pow_zero, one_mul] at hnw
          obtain ⟨k, hk⟩ := hodd
          obtain ⟨m, hm⟩ := hw
          omega
        · exact hcpos
      have hred : collatzLength ((mGeomSum n) ^ (2 ^ u)) =
          collatzLength ((mGeomSum (w - 1)) ^ (2 ^ (u + c))) := by
        rw [← collatzLength_oddPart ((mGeomSum n) ^ (2 ^ u)), oddPart_pow,
          oddPart_mGeomSum_of_odd hw hnw, ← pow_mul, ← pow_add, add_comm c u]
      rw [hred]
      by_cases hw1 : w = 1
      · rw [hw1, Nat.sub_self, mGeomSum_zero, one_pow, collatzLength_one]
        rw [hw1, mul_one] at hnw
        have hrc : r = c := by
          have h1 : r ≤ c := by
            by_contra hgt
            have hle : 2 ^ c ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
            omega
          have h2 : c ≤ r := by
            by_contra hgt
            have hlt : 2 ^ r < 2 ^ c := Nat.pow_lt_pow_right (by omega) (by omega)
            omega
          omega
        rw [hrc, show 2 ^ c - n - 1 = 0 by omega, mul_zero, zero_add]
      · have hw3 : 3 ≤ w := by
          obtain ⟨m, hm⟩ := hw
          omega
        have hw1_pos : 1 ≤ w - 1 := by omega
        have h2c : 2 ≤ 2 ^ c := by
          calc
            2 = 2 ^ 1 := by simp
            _ ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) hc1
        have hw1_lt : w - 1 < n := by
          have hmul : 2 * w ≤ 2 ^ c * w := Nat.mul_le_mul_right w h2c
          omega
        have hcr : c < r := by
          by_contra hge
          have hpow : 2 ^ r ≤ 2 ^ c := Nat.pow_le_pow_right (by omega) (by omega)
          have hmul : 2 ^ r * 3 ≤ 2 ^ c * w := Nat.mul_le_mul hpow hw3
          omega
        have hr' : 1 ≤ r - c := by omega
        have hlo' : 2 ^ (r - c - 1) ≤ w - 1 := by
          by_contra hlt
          have hle : w ≤ 2 ^ (r - c - 1) := by omega
          have hmul : 2 ^ c * w ≤ 2 ^ c * 2 ^ (r - c - 1) := Nat.mul_le_mul_left _ hle
          have hpow : 2 ^ c * 2 ^ (r - c - 1) = 2 ^ (r - 1) := by
            rw [← pow_add, show c + (r - c - 1) = r - 1 by omega]
          omega
        have hhi' : w - 1 < 2 ^ (r - c) := by
          by_contra hge
          have hle : 2 ^ (r - c) + 1 ≤ w := by omega
          have hmul : 2 ^ c * (2 ^ (r - c) + 1) ≤ 2 ^ c * w := Nat.mul_le_mul_left _ hle
          have hpow : 2 ^ c * 2 ^ (r - c) = 2 ^ r := by
            rw [← pow_add, show c + (r - c) = r by omega]
          rw [mul_add, hpow, mul_one, ← hnw] at hmul
          have h2c_pos : 1 ≤ 2 ^ c := Nat.one_le_pow c 2 (by omega)
          omega
        have hih := ih (w - 1) hw1_lt hw1_pos hr' hlo' hhi' (u := u + c)
        rw [hih]
        have hpow_r : 2 ^ c * 2 ^ (r - c) = 2 ^ r := by
          rw [← pow_add, show c + (r - c) = r by omega]
        have hcalc : 2 ^ c * (2 ^ (r - c) - (w - 1) - 1) = 2 ^ r - n - 1 := by
          have hcw_le : 2 ^ c * w ≤ 2 ^ r := by omega
          have hcw_ge : 2 ^ c ≤ 2 ^ c * w := Nat.le_mul_of_pos_right _ hw.pos
          rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, hpow_r, mul_one, ← hnw]
          omega
        rw [pow_add 2 u c, mul_assoc, hcalc]

/-- Section 3.3 (`lemmecasM2r-2`), stopping length for `(mGeomSum (2 ^ r - 2)) ^ (2 ^ u)`. -/
theorem family3_two_collatzLength {r u : ℕ} (hr : 2 ≤ r) :
    collatzLength ((mGeomSum (2 ^ r - 2)) ^ (2 ^ u)) = 2 ^ u + 1 := by
  have h2r_prev : 2 ≤ 2 ^ (r - 1) := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hlen := collatzLength_mGeomSum_pow_two_pow (n := 2 ^ r - 2) (u := u) (r := r)
    (by omega) (by omega) (by omega) (by omega)
  rw [hlen, show 2 ^ r - (2 ^ r - 2) - 1 = 1 by omega, mul_one]

/-- Section 3.3 (`lemmecasM2r-2v`), sharp repaired formula under `2 * v ≤ 2 ^ (r - 1)`. -/
theorem family3_even_collatzLength {r u v : ℕ} (hv : 1 ≤ v) (hr : 2 ≤ r)
    (hbound : 2 * v ≤ 2 ^ (r - 1)) :
    collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)) = 2 ^ u * (2 * v - 1) + 1 := by
  have h2r_prev : 2 ≤ 2 ^ (r - 1) := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have hlen := collatzLength_mGeomSum_pow_two_pow (n := 2 ^ r - 2 * v) (u := u) (r := r)
    (by omega) (by omega) (by omega) (by omega)
  rw [hlen, show 2 ^ r - (2 ^ r - 2 * v) - 1 = 2 * v - 1 by omega]

/-- Section 3.3 (`lemmecasM2r-2v`), general formula for all `1 ≤ 2 * v < 2 ^ r`. -/
theorem family3_even_collatzLength_general {r u v s : ℕ} (hlt : 2 * v < 2 ^ r) (hs : 1 ≤ s)
    (hlo : 2 ^ (s - 1) ≤ 2 ^ r - 2 * v) (hhi : 2 ^ r - 2 * v < 2 ^ s) :
    collatzLength ((mGeomSum (2 ^ r - 2 * v)) ^ (2 ^ u)) =
      2 ^ u * (2 ^ s - (2 ^ r - 2 * v) - 1) + 1 :=
  collatzLength_mGeomSum_pow_two_pow (by omega) hs hlo hhi

/-- Section 3.3 (`corollM2v`), stopping length for `(mGeomSum (2 * v)) ^ (2 ^ u)` where `r` is the
least exponent with `2 * v < 2 ^ r`. -/
theorem family3_corollM2v {v u r : ℕ} (hv : 1 ≤ v) (hlt : 2 * v < 2 ^ r)
    (hmin : ∀ r' < r, ¬ 2 * v < 2 ^ r') :
    collatzLength ((mGeomSum (2 * v)) ^ (2 ^ u)) = 2 ^ u * (2 ^ r - 2 * v - 1) + 1 := by
  have hr1 : 1 ≤ r := by
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · simp at hlt
      omega
    · exact hrpos
  have hlo : 2 ^ (r - 1) ≤ 2 * v := by
    by_contra hlt'
    exact hmin (r - 1) (by omega) (by omega)
  exact collatzLength_mGeomSum_pow_two_pow (by omega) hr1 hlo hlt

end Section33_Family3

section Section34_Family4

/-! ### Section 3.4: Family `{M ^ (2 ^ r - j) + ... + M + 1 : r ≥ 1, 1 ≤ j ≤ 2 ^ (r - 1) - 1}` -/

/-- Section 3.4 (`cas2rmoinsj` i), `oddPart (mGeomSum (2 ^ r - 1)) = 1`. -/
theorem family4_j_one_oddPart (r : ℕ) : oddPart (mGeomSum (2 ^ r - 1)) = 1 := by
  rw [mGeomSum_two_pow_sub_one, oddPart_one_add_M_pow]

/-- Section 3.4 (`cas2rmoinsj` i), `collatzLength (mGeomSum (2 ^ r - 1)) = 1`. -/
theorem family4_j_one_collatzLength (r : ℕ) : collatzLength (mGeomSum (2 ^ r - 1)) = 1 := by
  rw [← collatzLength_oddPart, family4_j_one_oddPart r, collatzLength_one]

/-- Section 3.4 (`cas2rmoinsj` ii), extended range `2 * k ≤ 2 ^ (r - 1)`. -/
theorem family4_even_collatzLength_of_le {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hle : 2 * k ≤ 2 ^ (r - 1)) :
    collatzLength (mGeomSum (2 ^ r - 2 * k)) = 2 * k := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h := collatzLength_mGeomSum_pow_two_pow (n := 2 ^ r - 2 * k) (u := 0) (r := r)
    (by omega) (by omega) (by omega) (by omega)
  simp only [pow_zero, pow_one, one_mul] at h
  rw [h]
  omega

/-- Section 3.4 (`cas2rmoinsj` ii), `collatzLength (mGeomSum (2 ^ r - 2 * k)) = 2 * k` for
`r > k ≥ 1`. -/
theorem family4_even_collatzLength {r k : ℕ} (hk : 1 ≤ k) (hkr : k < r) :
    collatzLength (mGeomSum (2 ^ r - 2 * k)) = 2 * k := by
  have hle : k ≤ 2 ^ (r - 2) := (by omega : k ≤ r - 1).trans (le_two_pow_pred (by omega))
  have h2le : 2 * k ≤ 2 ^ (r - 1) := by
    calc
      2 * k ≤ 2 * 2 ^ (r - 2) := Nat.mul_le_mul_left 2 hle
      _ = 2 ^ ((r - 2) + 1) := (pow_succ' 2 (r - 2)).symm
      _ = 2 ^ (r - 1) := by rw [show r - 2 + 1 = r - 1 by omega]
  exact family4_even_collatzLength_of_le (by omega) hk h2le

/-- Section 3.4 (`cas2rmoinsj` iii), extended range `2 * k + 1 ≤ 2 ^ (r - 1)`. -/
theorem family4_odd_collatzLength_of_le {r k : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (hle : 2 * k + 1 ≤ 2 ^ (r - 1)) :
    collatzLength (mGeomSum (2 ^ r - 2 * k - 1)) = 2 * k + 1 := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h := collatzLength_mGeomSum_pow_two_pow (n := 2 ^ r - 2 * k - 1) (u := 0) (r := r)
    (by omega) (by omega) (by omega) (by omega)
  simp only [pow_zero, pow_one, one_mul] at h
  rw [h]
  omega

/-- Section 3.4 (`cas2rmoinsj` iii), `collatzLength (mGeomSum (2 ^ r - 2 * k - 1)) = 2 * k + 1`
for `r > 2 * k + 1 ≥ 3`. -/
theorem family4_odd_collatzLength {r k : ℕ} (hk : 1 ≤ k) (hkr : 2 * k + 1 < r) :
    collatzLength (mGeomSum (2 ^ r - 2 * k - 1)) = 2 * k + 1 := by
  have h1 : 2 * k + 1 ≤ r - 1 := by omega
  have h2 : r - 1 ≤ 2 ^ (r - 2) := le_two_pow_pred (by omega)
  have h3 : 2 ^ (r - 2) ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  exact family4_odd_collatzLength_of_le (by omega) hk (h1.trans (h2.trans h3))

end Section34_Family4

section Section35_Family5

/-! ### Section 3.5: Family `{M ^ n + 1 : n ≥ 2}` -/

/-- Odd part of `M ^ n + 1` when `n = 2 ^ a * w` with `w` odd. -/
theorem oddPart_M_pow_add_one {n a w : ℕ} (hw : Odd w) (hn : n = 2 ^ a * w) :
    oddPart (M ^ n + 1) = (mGeomSum (w - 1)) ^ (2 ^ a) := by
  rw [add_comm (M ^ n) 1, hn]
  exact oddPart_one_add_M_pow_mul_two_pow a w hw

/-- Section 3.5 (`partcase1`), `collatzLength (M ^ (2 ^ r - j) + 1) = j + 1`. -/
theorem family5_collatzLength {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ 2 ^ (r - 1) - 1) :
    collatzLength (M ^ (2 ^ r - j) + 1) = j + 1 := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2r_prev : 1 ≤ 2 ^ (r - 1) := Nat.one_le_pow (r - 1) 2 (by omega)
  have hn_pos : 1 ≤ 2 ^ r - j := by omega
  obtain ⟨a, w, hw, hnw⟩ := exists_two_pow_mul_odd hn_pos
  rw [← collatzLength_oddPart, oddPart_M_pow_add_one hw hnw]
  by_cases hw1 : w = 1
  · rw [hw1, mul_one] at hnw
    rw [hw1, Nat.sub_self, mGeomSum_zero, one_pow, collatzLength_one]
    have ha_eq : a = r := by
      have h1 : a ≤ r := by
        by_contra hgt
        have hle : 2 ^ r < 2 ^ a := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have h2 : r ≤ a := by
        by_contra hgt
        have hle : 2 ^ a ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      omega
    rw [ha_eq] at hnw
    omega
  · have hw3 : 3 ≤ w := by
      obtain ⟨m, hm⟩ := hw
      omega
    have har : a < r := by
      by_contra hge
      have hpow : 2 ^ r ≤ 2 ^ a := Nat.pow_le_pow_right (by omega) (by omega)
      have hmul : 2 ^ r * 3 ≤ 2 ^ a * w := Nat.mul_le_mul hpow hw3
      omega
    have hlo : 2 ^ (r - a - 1) ≤ w - 1 := by
      by_contra hlt
      have hle : w ≤ 2 ^ (r - a - 1) := by omega
      have hmul : 2 ^ a * w ≤ 2 ^ a * 2 ^ (r - a - 1) := Nat.mul_le_mul_left _ hle
      have hpow : 2 ^ a * 2 ^ (r - a - 1) = 2 ^ (r - 1) := by
        rw [← pow_add, show a + (r - a - 1) = r - 1 by omega]
      omega
    have hhi : w - 1 < 2 ^ (r - a) := by
      by_contra hge
      have hle : 2 ^ (r - a) + 1 ≤ w := by omega
      have hmul : 2 ^ a * (2 ^ (r - a) + 1) ≤ 2 ^ a * w := Nat.mul_le_mul_left _ hle
      have hpow : 2 ^ a * 2 ^ (r - a) = 2 ^ r := by
        rw [← pow_add, show a + (r - a) = r by omega]
      rw [mul_add, hpow, mul_one, ← hnw] at hmul
      have h2a_pos : 1 ≤ 2 ^ a := Nat.one_le_pow a 2 (by omega)
      omega
    rw [collatzLength_mGeomSum_pow_two_pow (by omega) (by omega) hlo hhi]
    have hpow_r : 2 ^ a * 2 ^ (r - a) = 2 ^ r := by
      rw [← pow_add, show a + (r - a) = r by omega]
    have h2a_le : 2 ^ a ≤ 2 ^ a * w := Nat.le_mul_of_pos_right _ hw.pos
    rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_sub, hpow_r, mul_one, ← hnw]
    omega

end Section35_Family5

section Section36_Family6

/-! ### Section 3.6: Family `{M ^ n : n ≥ 2}` -/

/-- Section 3.6 (`theofam2`), case `j = 0`: `collatzLength (M ^ (2 ^ r)) = 2 ^ r + 1`. -/
theorem family6_collatzLength_zero {r : ℕ} (hr : 1 ≤ r) :
    collatzLength (M ^ (2 ^ r)) = 2 ^ r + 1 := by
  have hodd : IsOddPoly (M ^ (2 ^ r)) := isOddPoly_M.pow (2 ^ r)
  have hne : M ^ (2 ^ r) ≠ 1 := by
    intro h1
    have hdeg := congr_arg Polynomial.natDegree h1
    rw [monic_M.natDegree_pow, natDegree_M, natDegree_one] at hdeg
    have h2r : 2 ≤ 2 ^ r := by
      calc
        2 = 2 ^ 1 := by simp
        _ ≤ 2 ^ r := Nat.pow_le_pow_right (by omega) hr
    omega
  rw [collatzLength_eq_succ_collatzOddStep_of_isOddPoly hodd hne, collatzOddStep_def,
    collatzLength_oddPart, ← pow_succ', ← one_add_M_mul_mGeomSum, ← collatzLength_oddPart,
    oddPart_mul, show oddPart (1 + M) = 1 by simpa using oddPart_one_add_M_pow 1, one_mul,
    collatzLength_oddPart, family1_collatzLength hr]

/-- Section 3.6 (`theofam2`), case `j ≠ 0`: `collatzLength (M ^ (2 ^ r - j)) = j + 1`. -/
theorem family6_collatzLength_pos {r j : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j)
    (hj2 : j ≤ 2 ^ (r - 1) - 1) :
    collatzLength (M ^ (2 ^ r - j)) = j + 1 := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2r_prev : 2 ≤ 2 ^ (r - 1) := by omega
  have hodd : IsOddPoly (M ^ (2 ^ r - j)) := isOddPoly_M.pow _
  have hne : M ^ (2 ^ r - j) ≠ 1 := by
    intro h1
    have hdeg := congr_arg Polynomial.natDegree h1
    rw [monic_M.natDegree_pow, natDegree_M, natDegree_one] at hdeg
    omega
  rw [collatzLength_eq_succ_collatzOddStep_of_isOddPoly hodd hne, collatzOddStep_def,
    collatzLength_oddPart, ← pow_succ', show (2 ^ r - j) + 1 = 2 ^ r - (j - 1) by omega,
    add_comm 1 (M ^ (2 ^ r - (j - 1))), family5_collatzLength hr (by omega)]
  omega

/-- Section 3.6 (`theofam2`), unified statement. -/
theorem family6_collatzLength {r j : ℕ} (hr : 1 ≤ r) (hj : j ≤ 2 ^ (r - 1) - 1) :
    collatzLength (M ^ (2 ^ r - j)) = if j = 0 then 2 ^ r + 1 else j + 1 := by
  split_ifs with h0
  · subst h0
    rw [Nat.sub_zero]
    exact family6_collatzLength_zero hr
  · exact family6_collatzLength_pos hr (Nat.pos_of_ne_zero h0) hj

end Section36_Family6

section Section37_Family7

/-! ### Section 3.7: Family `{(1 + M) ^ n + 1 : n ≥ 2}` -/

/-- Section 3.7 (`theofam3`), intermediate odd iterates for `0 ≤ k ≤ 2 ^ r - j - 1`. -/
theorem family7_collatzOddSeq {r j k : ℕ} (hr : 2 ≤ r) (hj : j ≤ 2 ^ (r - 1) - 1)
    (hk : k ≤ 2 ^ r - j - 1) :
    collatzOddSeq ((1 + M) ^ (2 ^ r - j) + 1) k = 1 + M ^ k * (1 + M) ^ (2 ^ r - j - k) := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2r_prev : 2 ≤ 2 ^ (r - 1) := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : 1 ≤ 2 ^ r - j := by omega
  have heq : (1 + M) ^ (2 ^ r - j) + 1 = 1 + M ^ 0 * (1 + M) ^ (2 ^ r - j) * 1 := by ring
  rw [heq, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul 0 hb 1 (by omega), zero_add, mul_one]

/-- Section 3.7 (`theofam3`), `collatzLength ((1 + M) ^ (2 ^ r - j) + 1) = 2 ^ r + 1`. -/
theorem family7_collatzLength {r j : ℕ} (hr : 2 ≤ r) (hj : j ≤ 2 ^ (r - 1) - 1) :
    collatzLength ((1 + M) ^ (2 ^ r - j) + 1) = 2 ^ r + 1 := by
  have h2r : 2 ^ r = 2 * 2 ^ (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, pow_succ']
  have h2r_prev : 2 ≤ 2 ^ (r - 1) := by
    calc
      2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
  have hb : 1 ≤ 2 ^ r - j := by omega
  have heq : (1 + M) ^ (2 ^ r - j) + 1 = 1 + M ^ 0 * (1 + M) ^ (2 ^ r - j) * 1 := by ring
  rw [heq, collatzLength_one_add_M_pow_mul_one_add_M_pow_mul 0 hb one_ne_zero, zero_add, mul_one,
    add_comm 1 (M ^ (2 ^ r - j)), family5_collatzLength (by omega) hj]
  omega

end Section37_Family7

section Section38_Family8

/-! ### Section 3.8: Family `{1 + M ^ a * (M + 1) ^ b : a, b ≥ 2}` -/

/-- Section 3.8 (`theofam5`), intermediate odd iterates for `k ≤ b - 1`. -/
theorem family8_collatzOddSeq {a b k : ℕ} (hb : 1 ≤ b) (hk : k ≤ b - 1) :
    collatzOddSeq (1 + M ^ a * (M + 1) ^ b) k = 1 + M ^ (a + k) * (1 + M) ^ (b - k) := by
  have heq : 1 + M ^ a * (M + 1) ^ b = 1 + M ^ a * (1 + M) ^ b * 1 := by
    rw [add_comm M 1, mul_one]
  rw [heq, collatzOddSeq_one_add_M_pow_mul_one_add_M_pow_mul a hb 1 (by omega), mul_one]

/-- Section 3.8 (`theofam5`), reduction `collatzLength (1 + M ^ a * (M + 1) ^ b) =
b + collatzLength (1 + M ^ (a + b))`. -/
theorem family8_collatzLength_step {a b : ℕ} (hb : 1 ≤ b) :
    collatzLength (1 + M ^ a * (M + 1) ^ b) = b + collatzLength (1 + M ^ (a + b)) := by
  rw [add_comm M 1]
  exact collatzLength_one_add_M_pow_mul_one_add_M_pow a hb

/-- Section 3.8 (`theofam5`), case 1: `a + b = 2 ^ r`. -/
theorem family8_collatzLength_two_pow {a b r : ℕ} (hb : 1 ≤ b) (hab : a + b = 2 ^ r) :
    collatzLength (1 + M ^ a * (M + 1) ^ b) = b + 1 := by
  rw [family8_collatzLength_step hb, hab, ← one_add_pow_two_pow, ← collatzLength_oddPart,
    oddPart_one_add_M_pow, collatzLength_one]

/-- Section 3.8 (`theofam5`), case 2: `a + b = 2 ^ r * u` with `u ≥ 3` odd and `w` minimal with
`u - 1 < 2 ^ w`. -/
theorem family8_collatzLength_two_pow_mul_odd {a b r u w : ℕ} (hb : 1 ≤ b) (hu3 : 3 ≤ u)
    (hu : Odd u) (hw1 : 1 ≤ w) (hw_lt : u - 1 < 2 ^ w)
    (hw_min : ∀ w' < w, 1 ≤ w' → ¬ u - 1 < 2 ^ w') (hab : a + b = 2 ^ r * u) :
    collatzLength (1 + M ^ a * (M + 1) ^ b) = b + 2 ^ r * (2 ^ w - u) + 1 := by
  have hlo : 2 ^ (w - 1) ≤ u - 1 := by
    rcases Nat.eq_or_lt_of_le hw1 with h1 | hgt
    · rw [← h1, Nat.sub_self, pow_zero]
      omega
    · by_contra hlt
      exact hw_min (w - 1) (by omega) (by omega) (by omega)
  rw [family8_collatzLength_step hb, hab, ← collatzLength_oddPart (1 + M ^ (2 ^ r * u)),
    oddPart_one_add_M_pow_mul_two_pow r u hu,
    collatzLength_mGeomSum_pow_two_pow (by omega) hw1 hlo hw_lt]
  have hu_le : u ≤ 2 ^ w := by omega
  rw [show 2 ^ w - (u - 1) - 1 = 2 ^ w - u by omega]
  ring

/-- Section 3.8 (`theofam5`), case 3: `a + b = 2 ^ t + 1` with `1 ≤ t`. -/
theorem family8_collatzLength_two_pow_add_one {a b t : ℕ} (hb : 1 ≤ b) (ht : 1 ≤ t)
    (hab : a + b = 2 ^ t + 1) :
    collatzLength (1 + M ^ a * (M + 1) ^ b) = a + 2 * b - 1 := by
  have hlen : collatzLength (1 + M ^ (2 ^ t + 1)) = 2 ^ t := by
    rw [← one_add_M_mul_mGeomSum, ← collatzLength_oddPart, oddPart_mul,
      show oddPart (1 + M) = 1 by simpa using oddPart_one_add_M_pow 1, one_mul,
      collatzLength_oddPart, family1_collatzLength ht]
  rw [family8_collatzLength_step hb, hab, hlen]
  omega

/-- Section 3.8 (`theofam5`), case 4 (also valid without excluding powers of `2`):
`a + b = 2 * v + 1` with `1 ≤ v` and `r ≥ 1` minimal with `2 * v < 2 ^ r`. -/
theorem family8_collatzLength_odd {a b v r : ℕ} (hb : 1 ≤ b) (hv : 1 ≤ v) (hr : 1 ≤ r)
    (hr_lt : 2 * v < 2 ^ r) (hr_min : ∀ r' < r, 1 ≤ r' → ¬ 2 * v < 2 ^ r')
    (hab : a + b = 2 * v + 1) :
    collatzLength (1 + M ^ a * (M + 1) ^ b) = b + 2 ^ r - 2 * v := by
  have hr2 : 2 ≤ r := by
    by_contra hlt
    have hr1 : r = 1 := by omega
    rw [hr1, pow_one] at hr_lt
    omega
  have hlo : 2 ^ (r - 1) ≤ 2 * v := by
    by_contra hlt
    exact hr_min (r - 1) (by omega) (by omega) (by omega)
  have hlen : collatzLength (1 + M ^ (2 * v + 1)) = 2 ^ r - 2 * v := by
    rw [← one_add_M_mul_mGeomSum, ← collatzLength_oddPart, oddPart_mul,
      show oddPart (1 + M) = 1 by simpa using oddPart_one_add_M_pow 1, one_mul,
      collatzLength_oddPart]
    have hpow0 := collatzLength_mGeomSum_pow_two_pow (n := 2 * v) (u := 0) (r := r)
      (by omega) hr hlo hr_lt
    simp only [pow_zero, pow_one, one_mul] at hpow0
    rw [hpow0]
    omega
  rw [family8_collatzLength_step hb, hab, hlen]
  omega

/-- Section 3.8 (`theofam5`), combined four-branch statement for `2 ≤ a` and `2 ≤ b`. -/
theorem family8_collatzLength {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) :
    (∀ r : ℕ, 1 ≤ r → a + b = 2 ^ r →
      collatzLength (1 + M ^ a * (M + 1) ^ b) = b + 1) ∧
    (∀ r u w : ℕ, 1 ≤ r → 3 ≤ u → Odd u → 1 ≤ w → u - 1 < 2 ^ w →
      (∀ w' < w, 1 ≤ w' → ¬ u - 1 < 2 ^ w') → a + b = 2 ^ r * u →
      collatzLength (1 + M ^ a * (M + 1) ^ b) = b + 2 ^ r * (2 ^ w - u) + 1) ∧
    (∀ t : ℕ, 1 ≤ t → a + b = 2 ^ t + 1 →
      collatzLength (1 + M ^ a * (M + 1) ^ b) = a + 2 * b - 1) ∧
    (∀ v r : ℕ, (∀ t : ℕ, v ≠ 2 ^ t) → 1 ≤ r → 2 * v < 2 ^ r →
      (∀ r' < r, 1 ≤ r' → ¬ 2 * v < 2 ^ r') → a + b = 2 * v + 1 →
      collatzLength (1 + M ^ a * (M + 1) ^ b) = b + 2 ^ r - 2 * v) := by
  have hb1 : 1 ≤ b := by omega
  refine ⟨fun r _ hab => family8_collatzLength_two_pow hb1 hab,
    fun r u w _ hu3 hu hw1 hlt hmin hab =>
      family8_collatzLength_two_pow_mul_odd hb1 hu3 hu hw1 hlt hmin hab,
    fun t ht hab => family8_collatzLength_two_pow_add_one hb1 ht hab,
    fun v r _ hr hlt hmin hab =>
      family8_collatzLength_odd hb1 (by omega) hr hlt hmin hab⟩

end Section38_Family8

end Papers.arxiv_2308_01181
