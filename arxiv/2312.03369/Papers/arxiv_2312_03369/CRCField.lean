module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Bansal, Pramod Subramanyan, Satyadev
   Nandakumar, "Analysis of Linux-PRNG (Pseudo Random Number Generator)", arXiv:2312.03369,
   https://arxiv.org/abs/2312.03369. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_03369.Defs
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Group.Irreducible.Defs
public import Mathlib.Data.ZMod.Defs
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Defs
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Finite.Polynomial
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Ethernet CRC-32 Polynomial Field and Twist-Table Algebra

Formalizes the finite-field structure underlying `twist_table` in Section 3.1 of:

* Ayush Bansal, Pramod Subramanyan, Satyadev Nandakumar,
  *Analysis of Linux-PRNG (Pseudo Random Number Generator)*, `arXiv:2312.03369`
  (`main.tex`, §3.1, lines 293–295).

In `main.tex:295`, the 8 entries of `twist_table` are described as monomials in the field
`GF(2)[x] / (Q(x))`, where
`Q(x) = x^32 + x^26 + x^23 + x^22 + x^16 + x^12 + x^11 + x^10 + x^8 + x^7 + x^5 + x^4 + x^2 + x + 1`
is the Ethernet CRC-32 polynomial.

## Main definitions

* `Papers.arxiv_2312_03369.crc32Poly`: the Ethernet CRC-32 polynomial `Q(x) ∈ (ZMod 2)[X]`.
* `Papers.arxiv_2312_03369.wordToPoly`: reflected `GF(2)`-linear encoding of a 32-bit word into
  `(ZMod 2)[X]` sending bit `j` to `X^(31 - j)`.

## Main results

* `Papers.arxiv_2312_03369.wordToPoly_twistStep1_eq`,
  `Papers.arxiv_2312_03369.quotient_wordToPoly_twistStep1`,
  `Papers.arxiv_2312_03369.quotient_wordToPoly_twistStep`,
  `Papers.arxiv_2312_03369.quotient_wordToPoly_twistTable`: proves that `twistStep1` is
  multiplication by `X` modulo `crc32Poly`, `twistStep` is multiplication by `X^3` modulo
  `crc32Poly`, and each `twistTable k` represents `X^3 * wordToPoly k` in
  `(ZMod 2)[X] / (crc32Poly)`.
* `Papers.arxiv_2312_03369.irreducible_crc32Poly`: proves `Irreducible crc32Poly` over `ZMod 2`
  via Rabin's irreducibility criterion (`Q | X^(2^32) - X` and `IsCoprime Q (X^(2^16) - X)`).
* `Papers.arxiv_2312_03369.isMaximal_span_crc32Poly`: confirms that `(ZMod 2)[X] / (crc32Poly)`
  is a field (`main.tex:295`).
-/

public section

namespace Papers.arxiv_2312_03369

open Polynomial

/-- The Ethernet CRC-32 polynomial over `GF(2)` (`main.tex:295`):
`x^32 + x^26 + x^23 + x^22 + x^16 + x^12 + x^11 + x^10 + x^8 + x^7 + x^5 + x^4 + x^2 + x + 1`. -/
noncomputable def crc32Poly : (ZMod 2)[X] :=
  X ^ 32 + X ^ 26 + X ^ 23 + X ^ 22 + X ^ 16 + X ^ 12 + X ^ 11 + X ^ 10 +
    X ^ 8 + X ^ 7 + X ^ 5 + X ^ 4 + X ^ 2 + X + 1

/-- Reflected polynomial representation of a 32-bit word: bit `j` (`0 ≤ j < 32`) is the
coefficient of `X^(31 - j)` in `(ZMod 2)[X]`. -/
noncomputable def wordToPoly (w : BitVec 32) : (ZMod 2)[X] :=
  ∑ j : Fin 32, if w.getLsbD j.val then X ^ (31 - j.val) else 0

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → (ZMod 2)[X]) (n : Nat) :
    (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, coeff_add, ih, Finset.sum_insert ha]

private lemma coeff_wordToPoly (w : BitVec 32) (n : Nat) :
    (wordToPoly w).coeff n = if n < 32 then (if w.getLsbD (31 - n) then 1 else 0) else 0 := by
  classical
  rw [wordToPoly, coeff_finset_sum]
  by_cases hn : n < 32
  · simp only [hn, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨31 - n, by omega⟩]
    · by_cases hb : w.getLsbD (31 - n) = true
      · simp [hb, show 31 - (31 - n) = n by omega]
      · have hbf : w.getLsbD (31 - n) = false := Bool.eq_false_iff.mpr hb
        simp [hbf]
    · intro j _ hj
      have hne : 31 - j.val ≠ n := by
        intro heq
        exact hj (Fin.ext (by dsimp; omega))
      cases w.getLsbD j.val
      · simp
      · simp [coeff_X_pow, hne.symm]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hn, ↓reduceIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hne : 31 - j.val ≠ n := by omega
    cases w.getLsbD j.val
    · simp
    · simp [coeff_X_pow, hne.symm]

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  fin_cases a <;> decide

private lemma poly_zmod2_add_self (p : (ZMod 2)[X]) : p + p = 0 := by
  ext n
  simp [zmod2_add_self]

/-- `wordToPoly` maps `0#32` to `0`. -/
@[simp] theorem wordToPoly_zero : wordToPoly 0#32 = 0 := by
  ext n
  by_cases hn : n < 32 <;> simp [coeff_wordToPoly, hn]

/-- `wordToPoly` is `GF(2)`-linear: XOR of 32-bit words corresponds to addition in `(ZMod 2)[X]`. -/
theorem wordToPoly_xor (x y : BitVec 32) :
    wordToPoly (x ^^^ y) = wordToPoly x + wordToPoly y := by
  ext n
  rw [coeff_add, coeff_wordToPoly, coeff_wordToPoly, coeff_wordToPoly]
  by_cases hn : n < 32
  · simp only [hn, ↓reduceIte, BitVec.getLsbD_xor]
    cases x.getLsbD (31 - n) <;> cases y.getLsbD (31 - n) <;> decide
  · simp [hn]

/-- `wordToPoly` is injective on `BitVec 32`. -/
theorem wordToPoly_injective : Function.Injective wordToPoly := by
  intro x y h
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hc := congrArg (fun p : (ZMod 2)[X] ↦ p.coeff (31 - i)) h
  rw [coeff_wordToPoly, coeff_wordToPoly] at hc
  have hlt : 31 - i < 32 := by omega
  simp only [hlt, ↓reduceIte, show 31 - (31 - i) = i by omega] at hc
  cases hx : x.getLsbD i <;> cases hy : y.getLsbD i
  · rfl
  · simp [hx, hy] at hc
  · simp [hx, hy] at hc
  · rfl

private lemma coeff_crc32Poly (n : Nat) :
    crc32Poly.coeff n =
      if n ∈ ({32, 26, 23, 22, 16, 12, 11, 10, 8, 7, 5, 4, 2, 1, 0} : Finset Nat) then 1
      else 0 := by
  simp only [crc32Poly, coeff_add, coeff_X_pow, coeff_X, coeff_one]
  by_cases hn : n ≤ 32
  · interval_cases n <;> decide
  · have hmem :
        n ∉ ({32, 26, 23, 22, 16, 12, 11, 10, 8, 7, 5, 4, 2, 1, 0} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp [hmem, show n ≠ 32 by omega, show n ≠ 26 by omega, show n ≠ 23 by omega,
      show n ≠ 22 by omega, show n ≠ 16 by omega, show n ≠ 12 by omega, show n ≠ 11 by omega,
      show n ≠ 10 by omega, show n ≠ 8 by omega, show n ≠ 7 by omega, show n ≠ 5 by omega,
      show n ≠ 4 by omega, show n ≠ 2 by omega, show 1 ≠ n by omega, show n ≠ 0 by omega]

/-- The reflected constant `0xedb88320` encodes the low 32 terms of `crc32Poly`:
`X^32 + wordToPoly crc32ReflectedPoly = crc32Poly`. -/
theorem X_pow_32_add_wordToPoly_crc32ReflectedPoly :
    X ^ 32 + wordToPoly crc32ReflectedPoly = crc32Poly := by
  ext n
  rw [coeff_add, coeff_X_pow, coeff_wordToPoly, coeff_crc32Poly]
  by_cases hn : n ≤ 32
  · interval_cases n <;> decide
  · have hlt : ¬ n < 32 := by omega
    have hne : n ≠ 32 := by omega
    have hmem :
        n ∉ ({32, 26, 23, 22, 16, 12, 11, 10, 8, 7, 5, 4, 2, 1, 0} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp [hlt, hne, hmem]

/-- Degree of the Ethernet CRC-32 polynomial is `32`. -/
theorem natDegree_crc32Poly : crc32Poly.natDegree = 32 := by
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ ?_
    rw [coeff_crc32Poly]
    have hmem :
        n ∉ ({32, 26, 23, 22, 16, 12, 11, 10, 8, 7, 5, 4, 2, 1, 0} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    simp [hmem]
  · rw [coeff_crc32Poly]
    decide

/-- `crc32Poly` is monic. -/
theorem monic_crc32Poly : crc32Poly.Monic := by
  rw [Polynomial.Monic, Polynomial.leadingCoeff, natDegree_crc32Poly, coeff_crc32Poly]
  decide

private lemma wordToPoly_ushiftRight_one (w : BitVec 32) :
    wordToPoly (w >>> 1) = X * wordToPoly w + if w.getLsbD 0 then X ^ 32 else 0 := by
  ext n
  rw [coeff_wordToPoly, coeff_add]
  by_cases hn : n < 32
  · simp only [hn, ↓reduceIte, BitVec.getLsbD_ushiftRight]
    have hne32 : n ≠ 32 := by omega
    have h32zero : (if w.getLsbD 0 = true then (X ^ 32 : (ZMod 2)[X]) else 0).coeff n = 0 := by
      cases hb : w.getLsbD 0
      · simp
      · simp [coeff_X_pow, hne32]
    rw [h32zero, add_zero]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero]
      simp
    | succ m =>
      rw [coeff_X_mul, coeff_wordToPoly]
      have hm : m < 32 := by omega
      rw [show 1 + (31 - (m + 1)) = 31 - m by omega]
      simp [hm]
  · simp only [hn, ↓reduceIte]
    by_cases h32 : n = 32
    · subst h32
      rw [coeff_X_mul, coeff_wordToPoly]
      have h31 : 31 < 32 := by omega
      simp only [h31, ↓reduceIte, show 31 - 31 = 0 by omega]
      cases w.getLsbD 0
      · simp
      · simp [coeff_X_pow, zmod2_add_self]
    · cases n with
      | zero => omega
      | succ m =>
        rw [coeff_X_mul, coeff_wordToPoly]
        have hm : ¬ m < 32 := by omega
        cases hb : w.getLsbD 0
        · simp [hm]
        · simp [hm, coeff_X_pow, h32]

/-- **`twistStep1` is multiplication by `X` in `(ZMod 2)[X] / (crc32Poly)`**:
`wordToPoly (twistStep1 w) + X * wordToPoly w = (if w.getLsbD 0 then crc32Poly else 0)`. -/
theorem wordToPoly_twistStep1_eq (w : BitVec 32) :
    wordToPoly (twistStep1 w) =
      X * wordToPoly w + (if w.getLsbD 0 then crc32Poly else 0) := by
  by_cases hw : w.getLsbD 0 = true
  · rw [twistStep1_eq, ite_eq_left hw, wordToPoly_xor, wordToPoly_ushiftRight_one,
      ite_eq_left hw, ite_eq_left hw, add_assoc, X_pow_32_add_wordToPoly_crc32ReflectedPoly]
  · rw [twistStep1_eq, ite_eq_right hw, BitVec.xor_zero, wordToPoly_ushiftRight_one,
      ite_eq_right hw, ite_eq_right hw]

/-- In the quotient ring `(ZMod 2)[X] / (crc32Poly)`, `twistStep1` acts as multiplication by `X`. -/
theorem quotient_wordToPoly_twistStep1 (w : BitVec 32) :
    Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) (wordToPoly (twistStep1 w)) =
      Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) X *
        Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) (wordToPoly w) := by
  rw [wordToPoly_twistStep1_eq, map_add, map_mul]
  have hzero : Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) crc32Poly = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  cases w.getLsbD 0
  · simp
  · simp [hzero]

/-- In `(ZMod 2)[X] / (crc32Poly)`, `twistStep` acts as multiplication by `X^3`
(`main.tex:293–295`). -/
theorem quotient_wordToPoly_twistStep (w : BitVec 32) :
    Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) (wordToPoly (twistStep w)) =
      (Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) X) ^ 3 *
        Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) (wordToPoly w) := by
  rw [twistStep_eq_iter_twistStep1, quotient_wordToPoly_twistStep1,
    quotient_wordToPoly_twistStep1, quotient_wordToPoly_twistStep1]
  ring

/-- Every entry `twistTable k` (`k : Fin 8`) represents `X^3 * wordToPoly k` in
`(ZMod 2)[X] / (crc32Poly)` (`main.tex:295`). -/
theorem quotient_wordToPoly_twistTable (k : Fin 8) :
    Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) (wordToPoly (twistTable k)) =
      (Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) X) ^ 3 *
        Ideal.Quotient.mk (Ideal.span ({crc32Poly} : Set (ZMod 2)[X]))
          (wordToPoly (BitVec.ofNat 32 k.val)) := by
  rw [twistTable_eq_iter_twistStep1, ← twistStep_eq_iter_twistStep1]
  exact quotient_wordToPoly_twistStep _

/-! ### Irreducibility of `crc32Poly` over `GF(2)` via Rabin's criterion (`main.tex:295`) -/

/-- Interpret the binary expansion of `n : Nat` as a polynomial in `(ZMod 2)[X]`. -/
private noncomputable def natToPoly : Nat → (ZMod 2)[X]
  | 0 => 0
  | n + 1 =>
    let q := (n + 1) / 2
    C (if (n + 1) % 2 = 1 then 1 else 0) + X * natToPoly q
termination_by n => n

private lemma natToPoly_eq_div (n : Nat) (hn : n ≠ 0) :
    natToPoly n = C (if n % 2 = 1 then 1 else 0) + X * natToPoly (n / 2) := by
  cases n with
  | zero => exact absurd rfl hn
  | succ m =>
    rw [natToPoly]

private lemma coeff_natToPoly (n k : Nat) :
    (natToPoly n).coeff k = if n.testBit k then 1 else 0 := by
  induction k generalizing n with
  | zero =>
    by_cases hn : n = 0
    · subst hn; simp [natToPoly]
    · rw [natToPoly_eq_div n hn, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero,
        Nat.testBit_zero]
      by_cases hmod : n % 2 = 1 <;> simp [hmod]
  | succ k ih =>
    by_cases hn : n = 0
    · subst hn; simp [natToPoly]
    · rw [natToPoly_eq_div n hn, coeff_add, coeff_C_succ, zero_add, coeff_X_mul, ih,
        Nat.testBit_succ]

private lemma nat_xor_eq (a b : Nat) : Nat.xor a b = a ^^^ b := rfl
private lemma nat_shiftLeft_eq (a s : Nat) : Nat.shiftLeft a s = a <<< s := rfl
private lemma nat_shiftRight_eq (a s : Nat) : Nat.shiftRight a s = a >>> s := rfl

private lemma natToPoly_zero : natToPoly 0 = 0 := by
  rw [natToPoly]

private lemma natToPoly_one : natToPoly 1 = 1 := by
  ext k
  rw [coeff_natToPoly, coeff_one]
  cases k with
  | zero => decide
  | succ m => simp [Nat.testBit_one_eq_true_iff_self_eq_zero]

private lemma natToPoly_two : natToPoly 2 = X := by
  ext k
  rw [coeff_natToPoly, coeff_X]
  match k with
  | 0 => decide
  | 1 => decide
  | m + 2 =>
    have hlt : 2 < 2 ^ (m + 2) := by
      have : 4 ≤ 2 ^ (m + 2) := Nat.pow_le_pow_right (by omega : 1 ≤ 2) (by omega : 2 ≤ m + 2)
      omega
    simp [Nat.testBit_lt_two_pow hlt]

private lemma natToPoly_xor (a b : Nat) :
    natToPoly (Nat.xor a b) = natToPoly a + natToPoly b := by
  ext k
  rw [coeff_add, coeff_natToPoly, coeff_natToPoly, coeff_natToPoly, nat_xor_eq, Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> decide

private lemma natToPoly_shiftLeft (a s : Nat) :
    natToPoly (Nat.shiftLeft a s) = X ^ s * natToPoly a := by
  ext k
  rw [coeff_natToPoly, coeff_X_pow_mul', nat_shiftLeft_eq, Nat.testBit_shiftLeft]
  by_cases h : s ≤ k
  · simp [h, coeff_natToPoly]
  · simp [h]

private lemma natToPoly_crc32 : natToPoly 0x104c11db7 = crc32Poly := by
  ext k
  rw [coeff_natToPoly, coeff_crc32Poly]
  by_cases hk : k ≤ 32
  · interval_cases k <;> decide
  · have hmem :
        k ∉ ({32, 26, 23, 22, 16, 12, 11, 10, 8, 7, 5, 4, 2, 1, 0} : Finset Nat) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hlt : 0x104c11db7 < 2 ^ k := by
      have h33 : 2 ^ 33 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    simp [hmem, Nat.testBit_lt_two_pow hlt]

/-- Carry-less multiplication of binary polynomials over `GF(2)` for `d` bit steps. -/
private def polyMulNatGo (a : Nat) : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, acc => acc
  | d + 1, b, shift, acc =>
    let acc' := if b % 2 == 1 then Nat.xor acc (Nat.shiftLeft a shift) else acc
    polyMulNatGo a d (b / 2) (shift + 1) acc'

private def polyMulNat (a b : Nat) : Nat := polyMulNatGo a 33 b 0 0

private lemma natToPoly_polyMulNatGo (a d b shift acc : Nat) (hb : b < 2 ^ d) :
    natToPoly (polyMulNatGo a d b shift acc) =
      natToPoly acc + X ^ shift * (natToPoly a * natToPoly b) := by
  induction d generalizing b shift acc with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [polyMulNatGo, natToPoly_zero]
  | succ d ih =>
    simp only [polyMulNatGo]
    have hq : b / 2 < 2 ^ d := by
      rw [Nat.pow_succ] at hb
      omega
    rw [ih (b / 2) (shift + 1) _ hq]
    by_cases hodd : b % 2 = 1
    · have hb_ne : b ≠ 0 := by omega
      have hbt : (b % 2 == 1) = true := by simp [hodd]
      rw [ite_eq_left hbt, natToPoly_xor, natToPoly_shiftLeft, natToPoly_eq_div b hb_ne]
      simp only [hodd, ↓reduceIte, map_one, pow_succ]
      ring
    · have hbe : (b % 2 == 1) = false := by simp [hodd]
      rw [ite_eq_right (by simp [hbe] : ¬ (b % 2 == 1) = true)]
      by_cases hb0 : b = 0
      · subst hb0; simp [natToPoly_zero]
      · rw [natToPoly_eq_div b hb0]
        simp only [hodd, ↓reduceIte, map_zero, zero_add, pow_succ]
        ring

private lemma natToPoly_polyMulNat (a b : Nat) (hb : b < 2 ^ 33) :
    natToPoly (polyMulNat a b) = natToPoly a * natToPoly b := by
  simpa [polyMulNat, natToPoly_zero] using natToPoly_polyMulNatGo a 33 b 0 0 hb

/-- Multiply two `< 2^32` binary polynomials modulo `0x104c11db7`. -/
private def polyMulModStep (a : Nat) : Nat → Nat → Nat → Nat
  | 0, _, acc => acc
  | d + 1, b, acc =>
    let acc' := if b % 2 == 1 then Nat.xor acc a else acc
    let a1 := Nat.shiftLeft a 1
    let a' := if Nat.shiftRight a1 32 % 2 == 1 then Nat.xor a1 0x104c11db7 else a1
    polyMulModStep a' d (b / 2) acc'

private def polyMulModNat (a b : Nat) : Nat := polyMulModStep a 32 b 0

private def sqIterNat : Nat → Nat → Nat
  | 0, a => a
  | k + 1, a => sqIterNat k (polyMulModNat a a)

private noncomputable abbrev crcIdeal : Ideal (ZMod 2)[X] :=
  Ideal.span ({crc32Poly} : Set (ZMod 2)[X])

private lemma mk_natToPoly_polyMulModStep (a d b acc : Nat) (hb : b < 2 ^ d) :
    Ideal.Quotient.mk crcIdeal (natToPoly (polyMulModStep a d b acc)) =
      Ideal.Quotient.mk crcIdeal (natToPoly acc) +
        Ideal.Quotient.mk crcIdeal (natToPoly a) *
          Ideal.Quotient.mk crcIdeal (natToPoly b) := by
  have hQ0 : Ideal.Quotient.mk crcIdeal (natToPoly 0x104c11db7) = 0 := by
    rw [natToPoly_crc32]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span rfl)
  induction d generalizing a b acc with
  | zero =>
    have hb0 : b = 0 := by omega
    subst hb0
    simp [polyMulModStep, natToPoly_zero]
  | succ d ih =>
    simp only [polyMulModStep]
    have hq : b / 2 < 2 ^ d := by
      rw [Nat.pow_succ] at hb
      omega
    set a1 := Nat.shiftLeft a 1
    set a' := if Nat.shiftRight a1 32 % 2 == 1 then Nat.xor a1 0x104c11db7 else a1
    have ha' : Ideal.Quotient.mk crcIdeal (natToPoly a') =
        Ideal.Quotient.mk crcIdeal X * Ideal.Quotient.mk crcIdeal (natToPoly a) := by
      dsimp only [a', a1]
      split_ifs
      · rw [natToPoly_xor, map_add, hQ0, add_zero, natToPoly_shiftLeft, pow_one, map_mul]
      · rw [natToPoly_shiftLeft, pow_one, map_mul]
    rw [ih a' (b / 2) _ hq, ha']
    by_cases hodd : b % 2 = 1
    · have hb_ne : b ≠ 0 := by omega
      have hbt : (b % 2 == 1) = true := by simp [hodd]
      rw [ite_eq_left hbt, natToPoly_xor, map_add, natToPoly_eq_div b hb_ne]
      simp only [hodd, ↓reduceIte, map_one, map_add, map_mul]
      ring
    · have hbe : (b % 2 == 1) = false := by simp [hodd]
      rw [ite_eq_right (by simp [hbe] : ¬ (b % 2 == 1) = true)]
      by_cases hb0 : b = 0
      · subst hb0; simp [natToPoly_zero]
      · rw [natToPoly_eq_div b hb0]
        simp only [hodd, ↓reduceIte, map_zero, zero_add, map_mul]
        ring

private lemma polyMulModStep_lt (a d b acc : Nat) (ha : a < 2 ^ 32) (hacc : acc < 2 ^ 32) :
    polyMulModStep a d b acc < 2 ^ 32 := by
  induction d generalizing a b acc with
  | zero => exact hacc
  | succ d ih =>
    simp only [polyMulModStep]
    have hacc' : (if b % 2 == 1 then Nat.xor acc a else acc) < 2 ^ 32 := by
      split_ifs
      · rw [nat_xor_eq]; exact Nat.xor_lt_two_pow hacc ha
      · exact hacc
    have ha1_lt : Nat.shiftLeft a 1 < 2 ^ 33 := by
      rw [nat_shiftLeft_eq, Nat.shiftLeft_eq]; omega
    have ha'_lt : (if Nat.shiftRight (Nat.shiftLeft a 1) 32 % 2 == 1
        then Nat.xor (Nat.shiftLeft a 1) 0x104c11db7
        else Nat.shiftLeft a 1) < 2 ^ 32 := by
      have hbit32 : Nat.shiftRight (Nat.shiftLeft a 1) 32 = (Nat.shiftLeft a 1) / 2 ^ 32 := by
        rw [nat_shiftRight_eq, Nat.shiftRight_eq_div_pow]
      split_ifs with h
      · have hdiv : (Nat.shiftLeft a 1) / 2 ^ 32 = 1 := by
          rw [hbit32] at h
          have : (Nat.shiftLeft a 1) / 2 ^ 32 < 2 := by omega
          simp only [beq_iff_eq] at h
          omega
        set r := (Nat.shiftLeft a 1) % 2 ^ 32
        have hr_lt : r < 2 ^ 32 := Nat.mod_lt _ (by omega)
        have ha1_eq : Nat.shiftLeft a 1 = 2 ^ 32 ^^^ r := by
          apply Nat.eq_of_testBit_eq
          intro k
          rw [Nat.testBit_xor, Nat.testBit_two_pow]
          by_cases hk : k < 32
          · simp only [show 32 ≠ k by omega, decide_false, Bool.false_xor, r,
              Nat.testBit_mod_two_pow, decide_eq_true hk, Bool.true_and]
          · by_cases hk32 : k = 32
            · subst hk32
              have h1 : (Nat.shiftLeft a 1).testBit 32 = true := by
                rw [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]; decide
              have h2 : r.testBit 32 = false := Nat.testBit_lt_two_pow hr_lt
              rw [h1, h2]; decide
            · have hk33 : 33 ≤ k := by omega
              have h1 : (Nat.shiftLeft a 1).testBit k = false :=
                Nat.testBit_lt_two_pow
                  (Nat.lt_of_lt_of_le ha1_lt (Nat.pow_le_pow_right (by omega) hk33))
              have h2 : r.testBit k = false :=
                Nat.testBit_lt_two_pow
                  (Nat.lt_of_lt_of_le hr_lt (Nat.pow_le_pow_right (by omega) (by omega)))
              rw [h1, h2, decide_eq_false (show 32 ≠ k by omega), Bool.false_xor]
        have hpoly_eq : (0x104c11db7 : Nat) = 2 ^ 32 ^^^ 0x04c11db7 := by decide
        have hxor_eq : Nat.xor (Nat.shiftLeft a 1) 0x104c11db7 = r ^^^ 0x04c11db7 := by
          rw [nat_xor_eq, ha1_eq, hpoly_eq]
          apply Nat.eq_of_testBit_eq
          intro k
          simp only [Nat.testBit_xor]
          cases (2 ^ 32 : Nat).testBit k <;> cases r.testBit k <;>
            cases (0x04c11db7 : Nat).testBit k <;> rfl
        rw [hxor_eq]
        exact Nat.xor_lt_two_pow hr_lt (by omega)
      · rw [hbit32] at h
        have hlt2 : (Nat.shiftLeft a 1) / 2 ^ 32 < 2 := by omega
        simp only [beq_iff_eq] at h
        omega
    exact ih _ (b / 2) _ ha'_lt hacc'

private lemma sqIterNat_lt (k a : Nat) (ha : a < 2 ^ 32) : sqIterNat k a < 2 ^ 32 := by
  induction k generalizing a with
  | zero => exact ha
  | succ k ih => exact ih _ (polyMulModStep_lt a 32 a 0 ha (by omega))

private lemma sqIterNat_add (m n a : Nat) :
    sqIterNat (m + n) a = sqIterNat n (sqIterNat m a) := by
  induction m generalizing a with
  | zero => simp [sqIterNat]
  | succ m ih =>
    rw [Nat.succ_add, sqIterNat, sqIterNat, ih]

private lemma mk_natToPoly_sqIterNat (k a : Nat) (ha : a < 2 ^ 32) :
    Ideal.Quotient.mk crcIdeal (natToPoly (sqIterNat k a)) =
      (Ideal.Quotient.mk crcIdeal (natToPoly a)) ^ (2 ^ k) := by
  induction k generalizing a with
  | zero => simp [sqIterNat]
  | succ k ih =>
    simp only [sqIterNat]
    have hlt : polyMulModNat a a < 2 ^ 32 := polyMulModStep_lt a 32 a 0 ha (by omega)
    rw [ih _ hlt]
    have hmul : Ideal.Quotient.mk crcIdeal (natToPoly (polyMulModNat a a)) =
        Ideal.Quotient.mk crcIdeal (natToPoly a) * Ideal.Quotient.mk crcIdeal (natToPoly a) := by
      simpa [polyMulModNat, natToPoly_zero] using mk_natToPoly_polyMulModStep a 32 a 0 ha
    rw [hmul, ← sq, ← pow_mul, Nat.pow_succ']

private lemma sq1_0 : polyMulModNat 0x2 0x2 = 0x4 := by decide
private lemma sq1_1 : polyMulModNat 0x4 0x4 = 0x10 := by decide
private lemma sq1_2 : polyMulModNat 0x10 0x10 = 0x100 := by decide
private lemma sq1_3 : polyMulModNat 0x100 0x100 = 0x10000 := by decide
private lemma sq1_4 : polyMulModNat 0x10000 0x10000 = 0x4c11db7 := by decide
private lemma sq1_5 : polyMulModNat 0x4c11db7 0x4c11db7 = 0x490d678d := by decide
private lemma sq1_6 : polyMulModNat 0x490d678d 0x490d678d = 0xe8a45605 := by decide
private lemma sq1_7 : polyMulModNat 0xe8a45605 0xe8a45605 = 0x75be46b7 := by decide
private lemma sq1_8 : polyMulModNat 0x75be46b7 0x75be46b7 = 0xe6228b11 := by decide
private lemma sq1_9 : polyMulModNat 0xe6228b11 0xe6228b11 = 0x567fddeb := by decide
private lemma sq1_10 : polyMulModNat 0x567fddeb 0x567fddeb = 0x88fe2237 := by decide
private lemma sq1_11 : polyMulModNat 0x88fe2237 0x88fe2237 = 0xe857e71 := by decide
private lemma sq1_12 : polyMulModNat 0xe857e71 0xe857e71 = 0x7001e426 := by decide
private lemma sq1_13 : polyMulModNat 0x7001e426 0x7001e426 = 0x75de2b2 := by decide
private lemma sq1_14 : polyMulModNat 0x75de2b2 0x75de2b2 = 0xf12a7f90 := by decide
private lemma sq1_15 : polyMulModNat 0xf12a7f90 0xf12a7f90 = 0xf0b4a1c1 := by decide
private lemma sq1_16 : polyMulModNat 0xf0b4a1c1 0xf0b4a1c1 = 0x58f46c0c := by decide
private lemma sq1_17 : polyMulModNat 0x58f46c0c 0x58f46c0c = 0xc3395ade := by decide
private lemma sq1_18 : polyMulModNat 0xc3395ade 0xc3395ade = 0x96837f8c := by decide
private lemma sq1_19 : polyMulModNat 0x96837f8c 0x96837f8c = 0x544037f9 := by decide
private lemma sq1_20 : polyMulModNat 0x544037f9 0x544037f9 = 0x23b7b136 := by decide
private lemma sq1_21 : polyMulModNat 0x23b7b136 0x23b7b136 = 0xb2e16ba8 := by decide
private lemma sq1_22 : polyMulModNat 0xb2e16ba8 0xb2e16ba8 = 0x725e7bfa := by decide
private lemma sq1_23 : polyMulModNat 0x725e7bfa 0x725e7bfa = 0xec709b5d := by decide
private lemma sq1_24 : polyMulModNat 0xec709b5d 0xec709b5d = 0xf77a7274 := by decide
private lemma sq1_25 : polyMulModNat 0xf77a7274 0xf77a7274 = 0x2845d572 := by decide
private lemma sq1_26 : polyMulModNat 0x2845d572 0x2845d572 = 0x34e2515 := by decide
private lemma sq1_27 : polyMulModNat 0x34e2515 0x34e2515 = 0x79695942 := by decide
private lemma sq1_28 : polyMulModNat 0x79695942 0x79695942 = 0x540cb128 := by decide
private lemma sq1_29 : polyMulModNat 0x540cb128 0x540cb128 = 0xb65d023 := by decide
private lemma sq1_30 : polyMulModNat 0xb65d023 0xb65d023 = 0x3c344723 := by decide
private lemma sq1_31 : polyMulModNat 0x3c344723 0x3c344723 = 0x2 := by decide

private lemma sqIterNat_16_two : sqIterNat 16 2 = 0xf0b4a1c1 := by
  rw [sqIterNat, sq1_0, sqIterNat, sq1_1, sqIterNat, sq1_2, sqIterNat, sq1_3,
    sqIterNat, sq1_4, sqIterNat, sq1_5, sqIterNat, sq1_6, sqIterNat, sq1_7,
    sqIterNat, sq1_8, sqIterNat, sq1_9, sqIterNat, sq1_10, sqIterNat, sq1_11,
    sqIterNat, sq1_12, sqIterNat, sq1_13, sqIterNat, sq1_14, sqIterNat, sq1_15, sqIterNat]

private lemma sqIterNat_32_two : sqIterNat 32 2 = 2 := by
  rw [show (32 : Nat) = 16 + 16 by rfl, sqIterNat_add, sqIterNat_16_two,
    sqIterNat, sq1_16, sqIterNat, sq1_17, sqIterNat, sq1_18, sqIterNat, sq1_19,
    sqIterNat, sq1_20, sqIterNat, sq1_21, sqIterNat, sq1_22, sqIterNat, sq1_23,
    sqIterNat, sq1_24, sqIterNat, sq1_25, sqIterNat, sq1_26, sqIterNat, sq1_27,
    sqIterNat, sq1_28, sqIterNat, sq1_29, sqIterNat, sq1_30, sqIterNat, sq1_31, sqIterNat]

private lemma bezout_crc32_check :
    Nat.xor (polyMulNat 0x6129a08d 0x104c11db7) (polyMulNat 0xabe93d4e 0xf0b4a1c3) = 1 := by
  decide

private lemma crc32Poly_dvd_X_pow_two_pow_32_sub_X :
    crc32Poly ∣ (X ^ (2 ^ 32) - X : (ZMod 2)[X]) := by
  have h := mk_natToPoly_sqIterNat 32 2 (by omega)
  rw [sqIterNat_32_two, natToPoly_two] at h
  have hsub : Ideal.Quotient.mk crcIdeal (X ^ (2 ^ 32) - X : (ZMod 2)[X]) = 0 := by
    rw [map_sub, map_pow, ← h, sub_self]
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hsub)

private lemma isCoprime_crc32Poly_X_pow_two_pow_16_sub_X :
    IsCoprime crc32Poly (X ^ (2 ^ 16) - X : (ZMod 2)[X]) := by
  have h16 := mk_natToPoly_sqIterNat 16 2 (by omega)
  rw [sqIterNat_16_two, natToPoly_two] at h16
  have hdiff : crc32Poly ∣ (X ^ (2 ^ 16) - X - natToPoly 0xf0b4a1c3 : (ZMod 2)[X]) := by
    have hmk : Ideal.Quotient.mk crcIdeal (X ^ (2 ^ 16) - X - natToPoly 0xf0b4a1c3) = 0 := by
      have hxor : natToPoly 0xf0b4a1c3 = natToPoly 0xf0b4a1c1 + X := by
        simpa [natToPoly_two] using natToPoly_xor 0xf0b4a1c1 2
      rw [hxor, map_sub, map_sub, map_pow, map_add, ← h16]
      have hchar : Ideal.Quotient.mk crcIdeal X + Ideal.Quotient.mk crcIdeal X = 0 := by
        rw [← map_add, poly_zmod2_add_self, map_zero]
      linear_combination -hchar
    exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hmk)
  rcases hdiff with ⟨r, hr⟩
  have hbez := congrArg natToPoly bezout_crc32_check
  rw [natToPoly_xor, natToPoly_one,
    natToPoly_polyMulNat _ _ (by omega), natToPoly_polyMulNat _ _ (by omega),
    natToPoly_crc32] at hbez
  refine ⟨natToPoly 0x6129a08d - natToPoly 0xabe93d4e * r, natToPoly 0xabe93d4e, ?_⟩
  have hrel : natToPoly 0xf0b4a1c3 = X ^ (2 ^ 16) - X - crc32Poly * r := by
    linear_combination -hr
  rw [hrel] at hbez
  linear_combination hbez

private lemma dvd_of_two_pow_sub_one_dvd {a b : Nat} (ha : 0 < a)
    (h : 2 ^ a - 1 ∣ 2 ^ b - 1) : a ∣ b := by
  by_contra hndvd
  have hmod_pos : 0 < b % a := Nat.pos_of_ne_zero fun h0 ↦ hndvd (Nat.dvd_of_mod_eq_zero h0)
  have hmod_lt : b % a < a := Nat.mod_lt b ha
  have hdiv_step : ∀ q : Nat, 2 ^ a - 1 ∣ 2 ^ (a * q + b % a) - 2 ^ (b % a) := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : 2 ^ (a * (q + 1) + b % a) - 2 ^ (b % a) =
          (2 ^ a - 1) * 2 ^ (a * q + b % a) + (2 ^ (a * q + b % a) - 2 ^ (b % a)) := by
        have h1 : 2 ^ (a * (q + 1) + b % a) = 2 ^ a * 2 ^ (a * q + b % a) := by
          rw [← pow_add]
          congr 1
          ring
        have h2 : 1 ≤ 2 ^ a := Nat.one_le_pow _ _ (by omega)
        have h3 : 2 ^ (b % a) ≤ 2 ^ (a * q + b % a) :=
          Nat.pow_le_pow_right (by omega) (Nat.le_add_left _ _)
        rw [h1, Nat.sub_mul, Nat.one_mul]
        have h4 : 2 ^ (a * q + b % a) ≤ 2 ^ a * 2 ^ (a * q + b % a) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      rw [hsplit]
      exact dvd_add (dvd_mul_right _ _) ih
  have hb_eq : b = a * (b / a) + b % a := (Nat.div_add_mod b a).symm
  have hd1 := hdiv_step (b / a)
  rw [← hb_eq] at hd1
  have hd2 : 2 ^ a - 1 ∣ 2 ^ (b % a) - 1 := by
    have hge1 : 1 ≤ 2 ^ (b % a) := Nat.one_le_pow _ _ (by omega)
    have hge2 : 2 ^ (b % a) ≤ 2 ^ b := Nat.pow_le_pow_right (by omega) (Nat.mod_le b a)
    have hsum : (2 ^ b - 2 ^ (b % a)) + (2 ^ (b % a) - 1) = 2 ^ b - 1 := by omega
    exact (Nat.dvd_add_right hd1).mp (hsum.symm ▸ h)
  have hpos : 0 < 2 ^ (b % a) - 1 := by
    have : 2 ≤ 2 ^ (b % a) := by
      calc 2 = 2 ^ 1 := by rfl
        _ ≤ 2 ^ (b % a) := Nat.pow_le_pow_right (by omega) hmod_pos
    omega
  have hle : 2 ^ a - 1 ≤ 2 ^ (b % a) - 1 := Nat.le_of_dvd hpos hd2
  have hlt : 2 ^ (b % a) < 2 ^ a := Nat.pow_lt_pow_right (by omega) hmod_lt
  omega

/-- **Irreducibility of the Ethernet CRC-32 polynomial over `GF(2)` (`main.tex:295`)**:
`Q(x) = x^32 + x^26 + x^23 + x^22 + x^16 + x^12 + x^11 + x^10 + x^8 + x^7 + x^5 + x^4 + x^2 + x + 1`
is irreducible in `(ZMod 2)[X]`. -/
theorem irreducible_crc32Poly : Irreducible crc32Poly := by
  have hne0 : crc32Poly ≠ 0 := monic_crc32Poly.ne_zero
  have hnotunit : ¬ IsUnit crc32Poly := by
    intro hu
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [natDegree_crc32Poly] at hdeg0
    omega
  obtain ⟨p, hp_irred, hp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hnotunit hne0
  have hp_pos : 0 < p.natDegree := Polynomial.natDegree_pos_iff_degree_pos.mpr
    (Polynomial.degree_pos_of_irreducible hp_irred)
  have hp_le : p.natDegree ≤ 32 := by
    rw [← natDegree_crc32Poly]
    exact Polynomial.natDegree_le_of_dvd hp_dvd hne0
  by_cases hlt : p.natDegree < 32
  · exfalso
    have : Fact (Irreducible p) := ⟨hp_irred⟩
    let pb := AdjoinRoot.powerBasis hp_irred.ne_zero
    let _ : Fintype (AdjoinRoot p) :=
      Fintype.ofEquiv (Fin pb.dim → ZMod 2) pb.basis.equivFun.symm.toEquiv
    have hcard : Fintype.card (AdjoinRoot p) = 2 ^ p.natDegree := by
      rw [Fintype.card_congr pb.basis.equivFun.toEquiv, Fintype.card_fun, ZMod.card,
        Fintype.card_fin, AdjoinRoot.powerBasis_dim]
    have hcard_units : Fintype.card (AdjoinRoot p)ˣ = 2 ^ p.natDegree - 1 := by
      rw [Fintype.card_units, hcard]
    have hroot32 : aeval (AdjoinRoot.root p) (X ^ (2 ^ 32) - X : (ZMod 2)[X]) = 0 := by
      rcases dvd_trans hp_dvd crc32Poly_dvd_X_pow_two_pow_32_sub_X with ⟨q, hq⟩
      rw [hq, map_mul, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, zero_mul]
    have hα32 : (AdjoinRoot.root p) ^ (2 ^ 32) = AdjoinRoot.root p := by
      have : (AdjoinRoot.root p) ^ (2 ^ 32) - AdjoinRoot.root p = 0 := by
        simpa using hroot32
      exact sub_eq_zero.mp this
    have htwo : (2 : AdjoinRoot p) = 0 := by
      calc
        (2 : AdjoinRoot p) = algebraMap (ZMod 2) (AdjoinRoot p) 2 := (map_ofNat _ 2).symm
        _ = algebraMap (ZMod 2) (AdjoinRoot p) 0 := by rw [show (2 : ZMod 2) = 0 by decide]
        _ = 0 := map_zero _
    have hadd_pow : ∀ (k : Nat) (x y : AdjoinRoot p),
        (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
      intro k
      induction k with
      | zero => intro x y; simp
      | succ k ih =>
        intro x y
        rw [Nat.pow_succ, pow_mul, pow_mul, pow_mul, ih]
        have hsq : ∀ a b : AdjoinRoot p, (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
          intro a b
          calc
            (a + b) ^ 2 = a ^ 2 + 2 * (a * b) + b ^ 2 := by ring
            _ = a ^ 2 + b ^ 2 := by rw [htwo, zero_mul, add_zero]
        exact hsq _ _
    have hall32 : ∀ x : AdjoinRoot p, x ^ (2 ^ 32) = x := by
      intro x
      obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective x
      rw [← AdjoinRoot.aeval_eq]
      induction f using Polynomial.induction_on' with
      | add f₁ f₂ ih₁ ih₂ =>
        rw [map_add, hadd_pow, ih₁, ih₂]
      | monomial n c =>
        rw [aeval_monomial, mul_pow, ← pow_mul, mul_comm n, pow_mul, hα32]
        have hc : (algebraMap (ZMod 2) (AdjoinRoot p) c) ^ (2 ^ 32) =
            algebraMap (ZMod 2) (AdjoinRoot p) c := by
          have hzmod_pow : ∀ (a : ZMod 2) (m : Nat), m ≠ 0 → a ^ m = a := by
            intro a m hm
            have ha01 : a = 0 ∨ a = 1 := by
              fin_cases a
              · left; rfl
              · right; rfl
            rcases ha01 with rfl | rfl
            · exact zero_pow hm
            · exact one_pow m
          rw [← map_pow, hzmod_pow c (2 ^ 32) (pow_ne_zero 32 (by decide))]
        rw [hc]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (AdjoinRoot p)ˣ)
    have hg_ord : orderOf g = 2 ^ p.natDegree - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard_units]
    have hg_pow : g ^ (2 ^ 32 - 1) = 1 := by
      ext
      have h1 := hall32 (g : AdjoinRoot p)
      have h2 : (g : AdjoinRoot p) ^ (2 ^ 32) =
          (g : AdjoinRoot p) ^ (2 ^ 32 - 1) * (g : AdjoinRoot p) := by
        rw [← pow_succ, Nat.sub_add_cancel (Nat.one_le_pow 32 2 (by decide))]
      have h3 : (g : AdjoinRoot p) ^ (2 ^ 32 - 1) * (g : AdjoinRoot p) =
          1 * (g : AdjoinRoot p) := by
        rw [← h2, h1, one_mul]
      exact mul_right_cancel₀ g.ne_zero h3
    have hdvd_pow : 2 ^ p.natDegree - 1 ∣ 2 ^ 32 - 1 := by
      rw [← hg_ord]
      exact orderOf_dvd_of_pow_eq_one hg_pow
    have hdvd_32 : p.natDegree ∣ 32 := dvd_of_two_pow_sub_one_dvd hp_pos hdvd_pow
    have hdvd_16 : p.natDegree ∣ 16 := by
      have : p.natDegree = 1 ∨ p.natDegree = 2 ∨ p.natDegree = 4 ∨ p.natDegree = 8 ∨
          p.natDegree = 16 := by
        rcases hdvd_32 with ⟨m, hm⟩
        have hm_le : m ≤ 32 := Nat.le_of_dvd (by omega) ⟨p.natDegree, by rw [mul_comm]; exact hm⟩
        interval_cases m <;> omega
      rcases this with h | h | h | h | h <;> rw [h] <;> decide
    have hα16 : (AdjoinRoot.root p) ^ (2 ^ 16) = AdjoinRoot.root p := by
      by_cases hα0 : AdjoinRoot.root p = 0
      · simp [hα0]
      · let u : (AdjoinRoot p)ˣ := Units.mk0 (AdjoinRoot.root p) hα0
        have hu1 : u ^ (2 ^ p.natDegree - 1) = 1 := by
          rw [← hcard_units]
          exact pow_card_eq_one
        rcases hdvd_16 with ⟨m, hm⟩
        have hdvd_16_pow : 2 ^ p.natDegree - 1 ∣ 2 ^ 16 - 1 := by
          have hpow : ∀ t : Nat, 2 ^ p.natDegree - 1 ∣ 2 ^ (p.natDegree * t) - 1 := by
            intro t
            induction t with
            | zero => simp
            | succ t iht =>
              have hsplit : 2 ^ (p.natDegree * (t + 1)) - 1 =
                  (2 ^ p.natDegree - 1) * 2 ^ (p.natDegree * t) +
                    (2 ^ (p.natDegree * t) - 1) := by
                have h1 : 2 ^ (p.natDegree * (t + 1)) =
                    2 ^ p.natDegree * 2 ^ (p.natDegree * t) := by
                  rw [← pow_add]; congr 1; ring
                have h2 : 1 ≤ 2 ^ p.natDegree := Nat.one_le_pow _ _ (by omega)
                have h3 : 1 ≤ 2 ^ (p.natDegree * t) := Nat.one_le_pow _ _ (by omega)
                rw [h1, Nat.sub_mul, Nat.one_mul]
                have h4 : 2 ^ (p.natDegree * t) ≤ 2 ^ p.natDegree * 2 ^ (p.natDegree * t) :=
                  Nat.le_mul_of_pos_left _ (by omega)
                omega
              rw [hsplit]
              exact dvd_add (dvd_mul_right _ _) iht
          rw [hm]
          exact hpow m
        rcases hdvd_16_pow with ⟨c, hc⟩
        have hu16 : u ^ (2 ^ 16 - 1) = 1 := by
          rw [hc, pow_mul, hu1, one_pow]
        have hval : (AdjoinRoot.root p) ^ (2 ^ 16 - 1) = 1 := by
          simpa [u] using congrArg Units.val hu16
        calc
          (AdjoinRoot.root p) ^ (2 ^ 16) =
              (AdjoinRoot.root p) ^ (2 ^ 16 - 1) * AdjoinRoot.root p := by
            rw [← pow_succ, Nat.sub_add_cancel (by omega)]
          _ = AdjoinRoot.root p := by rw [hval, one_mul]
    have hp_dvd16 : p ∣ (X ^ (2 ^ 16) - X : (ZMod 2)[X]) := by
      rw [← AdjoinRoot.mk_eq_zero, ← AdjoinRoot.aeval_eq, map_sub, map_pow, aeval_X, hα16,
        sub_self]
    have hunit : IsUnit p :=
      isCoprime_crc32Poly_X_pow_two_pow_16_sub_X.isUnit_of_dvd' hp_dvd hp_dvd16
    exact hp_irred.not_isUnit hunit
  · have hdeg_eq : p.natDegree = crc32Poly.natDegree := by
      rw [natDegree_crc32Poly]; omega
    rcases hp_dvd with ⟨q, hq⟩
    have hq_ne0 : q ≠ 0 := right_ne_zero_of_mul (hq ▸ hne0)
    have hq_deg : q.natDegree = 0 := by
      have hmul := Polynomial.natDegree_mul hp_irred.ne_zero hq_ne0
      rw [← hq, hdeg_eq] at hmul
      omega
    have hq_unit : IsUnit q := by
      rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
      have hcoeff : q.coeff 0 ≠ 0 := by
        intro hc
        apply hq_ne0
        rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg, hc, map_zero]
      exact Polynomial.isUnit_C.mpr (isUnit_iff_ne_zero.mpr hcoeff)
    exact Associated.irreducible ⟨hq_unit.unit, by simp [hq]⟩ hp_irred

/-- The ideal generated by `crc32Poly` in `(ZMod 2)[X]` is maximal, so `(ZMod 2)[X] / (crc32Poly)`
is a finite field (`GF(2^32)`), validating the claim in `main.tex:295`. -/
theorem isMaximal_span_crc32Poly :
    Ideal.IsMaximal (Ideal.span ({crc32Poly} : Set (ZMod 2)[X])) :=
  PrincipalIdealRing.isMaximal_of_irreducible irreducible_crc32Poly

end Papers.arxiv_2312_03369
