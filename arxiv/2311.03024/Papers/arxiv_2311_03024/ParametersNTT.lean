module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Mishra, Kanaka Raju Pandiri, Anupama
   Arjun Pandit, Lucy Sharma, "Non Deterministic Pseudorandom Generator for Quantum Key
   Distribution", arXiv:2311.03024, https://arxiv.org/abs/2311.03024. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204NTT
public import CslibFrontier.Crypto.Computational.MLDSA.FIPS204Roots
public import CslibFrontier.Crypto.Computational.SIS.Module
public import CslibFrontier.Crypto.Computational.SIS.Polynomial
public import CslibFrontier.Foundations.Algebra.Negacyclic
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Mathlib.Data.ZMod.Basic
import CslibFrontier.Foundations.Data.BitString.Binary
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Concrete Parameters, Negacyclic Ring, NTT Convolution, and Key Space (`arXiv:2311.03024`)

This module formalizes Section 3.2.2 (*Parameters and Implementation of LWE-Hiding*,
`main.tex:209-230`), the bit-budget accounting of Section 3.3 (`main.tex:233-235, 315`), and
Section 3.4 (*Key Space Analysis*, `main.tex:333-337`) of `arXiv:2311.03024`:

* Concrete parameters: modulus `qParam = 8380417`, matrix dimensions `mParam = 4` and
  `nParam = 4` (`16` ring elements), polynomial degree `polyDegree = 256`, coefficient bit width
  `coeffBitWidth = 32`, total hidden-seed size `8192` bits, LFSR state `1024` bits, remaining
  XOR mask `7168` bits, and SHAKE-256 key space `2 ^ 256`.
* **Formalization Note 3 (`main.tex:227`)**: Section 3.2.2 writes that `q = 8380417` is "neither
  a power of 2 nor a large prime". We verify that `q = 8380417` is indeed not a power of `2`
  (`qParam_not_pow_two`) and satisfies `q = 32736 * 256 + 1` (`qParam_eq_k_mul_256_add_one`),
  while disproving the non-primality remark (`qParam_prime : Nat.Prime 8380417`, matching the
  standard Dilithium / FIPS 204 modulus and Definition 3's prime-modulus setting).
* **NTT Pointwise Multiplication (`main.tex:226`)**: Using `CslibFrontier`'s canonical
  negacyclic quotient ring `Negacyclic (ZMod 8380417) 256 ≃ₐ AdjoinRoot (X^256 + 1)` and
  FIPS 204 transforms `toNTT` / `fromNTT`, we prove the NTT convolution theorem
  `toNTT_negacyclicMul` and its `4 × 4` module matrix-vector form `toNTT_moduleMulVec`,
  confirming that polynomial multiplication in `ℤ_q[X]/(X^256 + 1)` reduces to pointwise
  multiplication in NTT coordinates.

## Main definitions

* `Papers.arxiv_2311_03024.qParam`, `mParam`, `nParam`, `polyDegree`, `coeffBitWidth`,
  `hiddenSeedBits`, `lfsrTotalBits`, `remainingMaskBits`, `shake256KeyBits`
* `Papers.arxiv_2311_03024.PRNGRing`, `prngRingEquiv`, `prngToNTT`, `prngFromNTT`

## Main results

* `Papers.arxiv_2311_03024.qParam_prime`, `qParam_not_pow_two`, `qParam_eq_k_mul_256_add_one`
* `Papers.arxiv_2311_03024.toNTT_negacyclicMul`, `toNTT_moduleMulVec`
* `Papers.arxiv_2311_03024.keySpace_card`
-/

public section

namespace Papers.arxiv_2311_03024

open Cslib Cslib.Crypto Cslib.Crypto.MLDSA.FIPS204 Polynomial

/-! ### Section 3.2.2 & 3.4: Concrete Parameters (`main.tex:209-235, 315, 333-337`) -/

/-- The recommended LWE-Hiding modulus `q = 8380417` (`main.tex:212, 227`). -/
@[expose]
public def qParam : ℕ := 8380417

/-- The recommended number of rows `m = 4` of the polynomial matrix `A` (`main.tex:212`). -/
@[expose]
public def mParam : ℕ := 4

/-- The recommended number of columns `n = 4` of the polynomial matrix `A` (`main.tex:212`). -/
@[expose]
public def nParam : ℕ := 4

/-- Polynomial degree `256` in `ℤ_q[X]/(X^256 + 1)` (`main.tex:220, 226`). -/
@[expose]
public def polyDegree : ℕ := 256

/-- Bit width `32` used to represent each polynomial coefficient (`main.tex:220, 233`). -/
@[expose]
public def coeffBitWidth : ℕ := 32

/-- Total bit length `256 * 32 = 8192` of one hidden-seed polynomial `b` (`main.tex:233`). -/
@[expose]
public def hiddenSeedBits : ℕ := polyDegree * coeffBitWidth

/-- Total bit length `4 * 256 = 1024` loaded into the four 256-bit LFSRs (`main.tex:234`). -/
@[expose]
public def lfsrTotalBits : ℕ := 4 * 256

/-- Remaining `8192 - 1024 = 7168` bits of `b` XORed with the LFSR stream (`main.tex:315`). -/
@[expose]
public def remainingMaskBits : ℕ := hiddenSeedBits - lfsrTotalBits

/-- SHAKE-256 input seed bit length `256` (`main.tex:334`). -/
@[expose]
public def shake256KeyBits : ℕ := 256

/-- The matrix `A` contains `4 * 4 = 16` polynomials (`main.tex:212, 226`). -/
public theorem matrix_entry_count : mParam * nParam = 16 := rfl

/-- Each polynomial `b` occupies `8192` bits (`main.tex:233`). -/
public theorem hiddenSeedBits_eq : hiddenSeedBits = 8192 := rfl

/-- The four LFSRs hold `1024` bits in total (`main.tex:234`). -/
public theorem lfsrTotalBits_eq : lfsrTotalBits = 1024 := rfl

/-- Excluding the `1024` LFSR bits leaves `7168` bits of `b` for final XOR (`main.tex:315`). -/
public theorem remainingMaskBits_eq : remainingMaskBits = 7168 := rfl

/-- Key space cardinality of the `256`-bit SHAKE-256 input is `2 ^ 256` (`main.tex:334`). -/
public theorem keySpace_card : Fintype.card (BitString shake256KeyBits) = 2 ^ 256 := by
  change Fintype.card (Fin 256 → Bool) = 2 ^ 256
  rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]

/-- `q = 8380417` satisfies `q = k * 256 + 1` with `k = 32736 ≥ 1` (`main.tex:228`). -/
public theorem qParam_eq_k_mul_256_add_one : qParam = 32736 * 256 + 1 := rfl

/-- In fact `q = 8380417 = 16368 * 512 + 1`, so `512 ∣ q - 1` (supporting negacyclic NTT of
degree `256`). -/
public theorem qParam_eq_mul_512_add_one : qParam = 16368 * 512 + 1 := rfl

/-- Verification of the first claim of `main.tex:227`: `q = 8380417` is not a power of `2`. -/
public theorem qParam_not_pow_two : ¬ ∃ k : ℕ, qParam = 2 ^ k := by
  rintro ⟨k, hk⟩
  cases k with
  | zero =>
    simp [qParam] at hk
  | succ k =>
    have heven : 2 ∣ qParam := by
      rw [hk, pow_succ']
      exact dvd_mul_right 2 (2 ^ k)
    norm_num [qParam] at heven

/-- **Formalization Note 3 (`main.tex:227`)**: Section 3.2.2 claims `q = 8380417` is not a large
prime, whereas `8380417 = 2^23 - 2^13 + 1` is prime (matching Definition 3 at `main.tex:154`
and the standard FIPS 204 / Dilithium prime modulus). -/
public theorem qParam_prime : Nat.Prime qParam := by
  norm_num [qParam]

/-- SHAKE-128 and SHAKE-256 XOFs used to expand `A` and draw the `256`-bit key
(`main.tex:223, 334`), recalling `Cslib.Crypto.MLDSA.FIPS204.Xofs.shake`. -/
public abbrev prngXofs : Xofs := Xofs.shake

/-! ### Section 3.2.2: Negacyclic Ring `ℤ_q[X]/(X^256 + 1)` and NTT (`main.tex:226`) -/

/-- The negacyclic polynomial ring `ℤ_{8380417}[X]/(X^256 + 1)` (`main.tex:226`). -/
public abbrev PRNGRing : Type := Negacyclic (ZMod 8380417) 256

/-- Canonical algebra isomorphism `PRNGRing ≃ₐ ℤ_q[X]/(X^256 + 1)` (`main.tex:226`). -/
public noncomputable def prngRingEquiv :
    PRNGRing ≃ₐ[ZMod 8380417] AdjoinRoot ((X : (ZMod 8380417)[X]) ^ 256 + 1) := by
  have : Fact (1 < 8380417) := ⟨by decide⟩
  exact negacyclicEquiv (R := ZMod 8380417) (n := 256) (by decide)

/-- Forward Number Theoretic Transform on `Fin 256 → ZMod 8380417` (`main.tex:226`). -/
public abbrev prngToNTT (coeffs : Fin 256 → ZMod 8380417) : Fin 256 → ZMod 8380417 :=
  toNTT coeffs

/-- Inverse Number Theoretic Transform on `Fin 256 → ZMod 8380417` (`main.tex:226`). -/
public abbrev prngFromNTT (values : Fin 256 → ZMod 8380417) : Fin 256 → ZMod 8380417 :=
  (fromNTT values).get

/-- Left inverse identity `fromNTT (toNTT a) = a` (`main.tex:226`). -/
public theorem prngFromNTT_prngToNTT (a : Fin 256 → ZMod 8380417) :
    prngFromNTT (prngToNTT a) = a :=
  fromNTT_toNTT a

/-- Right inverse identity `toNTT (fromNTT v) = v` (`main.tex:226`). -/
public theorem prngToNTT_prngFromNTT (v : Fin 256 → ZMod 8380417) :
    prngToNTT (prngFromNTT v) = v :=
  toNTT_fromNTT v

/-- Polynomial evaluation at the bit-reversed odd powers `nttNode (bitRev8 i)` of `1753`. -/
private def evalNTT (a : Fin 256 → ZMod 8380417) (i : Fin 256) : ZMod 8380417 :=
  ∑ j : Fin 256, a j * (nttNode (bitRev8 i)) ^ (j : ℕ)

private theorem bitRev8_invol (i : Fin 256) : bitRev8 (bitRev8 i) = i := by
  apply Fin.ext
  have h := BitString.lowBits_lsbValue (BitString.lowBits 8 i.val).reverse
  simp only [List.length_reverse, BitString.length_lowBits] at h
  change BitString.lsbValue (BitString.lowBits 8
    (BitString.lsbValue (BitString.lowBits 8 i.val).reverse)).reverse = i.val
  rw [h, List.reverse_reverse]
  exact BitString.lsbValue_lowBits i.isLt

private theorem evalNTT_eq_dft (a : Fin 256 → ZMod 8380417) (i : Fin 256) :
    evalNTT a (bitRev8 i) =
      dft ((1753 : ZMod 8380417) ^ 2) (fun j ↦ a j * (1753 : ZMod 8380417) ^ j.val) i := by
  simp only [evalNTT, bitRev8_invol, dft, nttNode]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_assoc]
  congr 1
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  ring

/-- The upstream `toNTT` coincides pointwise with polynomial evaluation `evalNTT` at the
roots `nttNode (bitRev8 i)` of `X^256 + 1`. -/
public theorem prngToNTT_eq_eval (a : Fin 256 → ZMod 8380417) (i : Fin 256) :
    prngToNTT a i = ∑ j : Fin 256, a j * (nttNode (bitRev8 i)) ^ (j : ℕ) := by
  have h1753 : (1753 : ZMod 8380417) ≠ 0 := by decide
  have hlen : (8347681 : ZMod 8380417) * 256 = 1 := by decide
  have : Fact (Nat.Prime 8380417) := ⟨qParam_prime⟩
  have hsq : IsPrimitiveRoot ((1753 : ZMod 8380417) ^ 2) 256 :=
    (IsPrimitiveRoot.iff_orderOf.mpr orderOf_zeta).pow_of_dvd (by decide : 2 ≠ 0) (by decide)
  have hfrom : (fromNTT (evalNTT a)).get = a := by
    funext j
    rw [fromNTT_eq_dft]
    have hfun : (fun k : Fin 256 ↦ evalNTT a (bitRev8 k)) =
        dft ((1753 : ZMod 8380417) ^ 2) (fun m ↦ a m * (1753 : ZMod 8380417) ^ m.val) := by
      funext k
      exact evalNTT_eq_dft a k
    rw [hfun, dft_dft_neg hsq.isPrincipalRoot]
    have hζ : ((1753 : ZMod 8380417) ^ j.val) ≠ 0 := pow_ne_zero _ h1753
    push_cast
    field_simp [hζ]
    linear_combination a j * hlen
  have hto := congrFun (toNTT_fromNTT (evalNTT a)) i
  dsimp only at hto
  rw [hfrom] at hto
  exact hto

/-- NTT is additive on coefficient vectors (`main.tex:226`). -/
public theorem toNTT_add (a b : Fin 256 → ZMod 8380417) (i : Fin 256) :
    prngToNTT (a + b) i = prngToNTT a i + prngToNTT b i := by
  simp only [prngToNTT_eq_eval, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Column evaluation identity for the negacyclic rotation matrix at any root `ζ` of `X^256 + 1`. -/
private theorem sum_rotMatrix_mul_root_pow {ζ : ZMod 8380417} (hζ : ζ ^ 256 = -1)
    (a : Fin 256 → ZMod 8380417) (j : Fin 256) :
    (∑ k : Fin 256, rotMatrix a k j * ζ ^ k.val) =
      (∑ k : Fin 256, a k * ζ ^ k.val) * ζ ^ j.val := by
  rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight j)]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  change rotMatrix a (k + j) j * ζ ^ (k + j).val = a k * ζ ^ k.val * ζ ^ j.val
  by_cases h : 256 ≤ k.val + j.val
  · have hv : (k + j).val = k.val + j.val - 256 := by
      simp only [Fin.val_add_eq_ite, ite_eq_left h]
    have hk : (⟨256 + (k + j).val - j.val, by omega⟩ : Fin 256) = k := by
      apply Fin.ext; dsimp; omega
    have hnot : ¬ j.val ≤ (k + j).val := by omega
    simp only [rotMatrix, Matrix.of_apply, dite_eq_right hnot, hk]
    have hpow : ζ ^ (k.val + j.val) = -ζ ^ (k + j).val := by
      rw [show k.val + j.val = 256 + (k + j).val by omega, pow_add, hζ]
      ring
    rw [mul_assoc, ← pow_add, hpow]
    ring
  · have hv : (k + j).val = k.val + j.val := by
      simp only [Fin.val_add_eq_ite, ite_eq_right h]
    have hk : (⟨(k + j).val - j.val, by omega⟩ : Fin 256) = k := by
      apply Fin.ext; dsimp; omega
    have hle : j.val ≤ (k + j).val := by omega
    simp only [rotMatrix, Matrix.of_apply, dite_eq_left hle, hk]
    rw [mul_assoc, ← pow_add, hv]

/-- **NTT Convolution Theorem (`main.tex:226`)**: Over `ℤ_{8380417}[X]/(X^256 + 1)`, the Number
Theoretic Transform converts negacyclic polynomial multiplication into pointwise multiplication. -/
public theorem toNTT_negacyclicMul (a b : Fin 256 → ZMod 8380417) (i : Fin 256) :
    prngToNTT (negacyclicMul a b) i = prngToNTT a i * prngToNTT b i := by
  set ζ := nttNode (bitRev8 i)
  have hζ : ζ ^ 256 = -1 := nttNode_pow (bitRev8 i)
  rw [prngToNTT_eq_eval, prngToNTT_eq_eval, prngToNTT_eq_eval]
  have hmul : ∀ k : Fin 256, negacyclicMul a b k = ∑ j : Fin 256, rotMatrix a k j * b j := fun _ ↦
    rfl
  calc
    ∑ k : Fin 256, negacyclicMul a b k * ζ ^ k.val
        = ∑ k : Fin 256, ∑ j : Fin 256, rotMatrix a k j * b j * ζ ^ k.val := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hmul k, Finset.sum_mul]
    _ = ∑ j : Fin 256, ∑ k : Fin 256, rotMatrix a k j * b j * ζ ^ k.val := Finset.sum_comm
    _ = ∑ j : Fin 256, (∑ k : Fin 256, a k * ζ ^ k.val) * (b j * ζ ^ j.val) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          calc
            ∑ k : Fin 256, rotMatrix a k j * b j * ζ ^ k.val
                = (∑ k : Fin 256, rotMatrix a k j * ζ ^ k.val) * b j := by
                  rw [Finset.sum_mul]
                  exact Finset.sum_congr rfl fun k _ ↦ by ring
            _ = ((∑ k : Fin 256, a k * ζ ^ k.val) * ζ ^ j.val) * b j := by
                  rw [sum_rotMatrix_mul_root_pow hζ a j]
            _ = (∑ k : Fin 256, a k * ζ ^ k.val) * (b j * ζ ^ j.val) := by ring
    _ = (∑ k : Fin 256, a k * ζ ^ k.val) * (∑ j : Fin 256, b j * ζ ^ j.val) :=
          (Finset.mul_sum _ _ _).symm

/-- **Module Matrix-Vector NTT Identity (`main.tex:212, 226`)**: Under NTT, multiplying a
`4 × 4` matrix `A` of polynomials in `ℤ_{8380417}[X]/(X^256 + 1)` by a secret vector `s`
reduces at each NTT coordinate `i : Fin 256` to scalar `4 × 4` matrix-vector multiplication. -/
public theorem toNTT_moduleMulVec
    (A : Matrix (Fin mParam) (Fin nParam) (Fin 256 → ZMod 8380417))
    (s : Fin nParam → Fin 256 → ZMod 8380417) (row : Fin mParam) (i : Fin 256) :
    prngToNTT (moduleSISMap A s row) i =
      ∑ col : Fin nParam, prngToNTT (A row col) i * prngToNTT (s col) i := by
  have hsum : ∀ (S : Finset (Fin nParam)) (f : Fin nParam → Fin 256 → ZMod 8380417),
      prngToNTT (∑ col ∈ S, f col) i = ∑ col ∈ S, prngToNTT (f col) i := by
    intro S f
    classical
    induction S using Finset.induction_on with
    | empty =>
      simp [prngToNTT_eq_eval]
    | insert x S hx ih =>
      rw [Finset.sum_insert hx, Finset.sum_insert hx, toNTT_add, ih]
  change prngToNTT (∑ col : Fin nParam, negacyclicMul (A row col) (s col)) i = _
  rw [hsum]
  exact Finset.sum_congr rfl fun col _ ↦ toNTT_negacyclicMul (A row col) (s col) i

end Papers.arxiv_2311_03024
