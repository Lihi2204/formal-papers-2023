module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: D. Selvaraj, S. M. Udhaya Sankar, D.
   Dhinakaran, T. P. Anish, "Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy
   Protection", arXiv:2304.10833, https://arxiv.org/abs/2304.10833, DOI:
   https://doi.org/10.14445/23488379/IJEEE-V10I1P105. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.Paillier
public import CslibFrontier.Crypto.Computational.Paillier.Finite
public import CslibFrontier.Crypto.Computational.Paillier.Malleability
public import CslibFrontier.Crypto.Computational.Paillier.Security
public import Mathlib.Data.Matrix.Mul
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.WordsRoundTrip
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Pair.Projections
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-!
# Additive Homomorphic Encryption (ASHE) and Pseudo-Homomorphic Linear Algebra

Formalizes Section 3.1 of *Outsourced Analysis of Encrypted Graphs in the Cloud with Privacy
Protection* (`arXiv:2304.10833`), covering:

* Equations (1) and (2): abstract additive homomorphism and repeated-addition scalar multiplication.
* Concrete Paillier additive homomorphism, ciphertext support closure, and scalar multiplication
  `E_n(xy) = E_n(x)^y mod P_k^2` on both the algebraic unit-group model
  (`CslibFrontier.Crypto.Computational.Paillier.Finite`) and the natural-number / bitstring model
  (`CslibFrontier.Crypto.Computational.Paillier`).
* Deduced pseudo-homomorphic dot product, matrix-vector multiplication (MVM), matrix-matrix
  multiplication (MMM) with one plaintext operand, and exact ciphertext rerandomization.
* Recall of upstream IND-CPA security under Decisional Composite Residuosity (DCR) and
  non-IND-CCA2 malleability.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `Papers.arxiv_2304_10833.paillierScaleCiphertext`: bitstring Paillier scalar multiplication
  modulo `N ^ 2`.
* `Papers.arxiv_2304_10833.paillierDotProduct`: pseudo-homomorphic dot product of an encrypted
  vector with a plaintext integer vector.
* `Papers.arxiv_2304_10833.paillierMulVecLeft`,
  `Papers.arxiv_2304_10833.paillierMulVecRight`: pseudo-homomorphic matrix-vector multiplication.
* `Papers.arxiv_2304_10833.paillierMatMulLeft`,
  `Papers.arxiv_2304_10833.paillierMatMulRight`: pseudo-homomorphic matrix-matrix multiplication.
* `Papers.arxiv_2304_10833.paillierRerandomize`: rerandomization of an evaluated Paillier
  ciphertext by multiplying with a fresh encryption of `0`.

## Main results

* `Papers.arxiv_2304_10833.ashe_add_eq`, `ashe_mul_eq_sum_left`, `ashe_mul_eq_sum_right`,
  `ashe_mul_sum_symm`, `ashe_int_mul_eq_zsmul`: Section 3.1, Equations (1)–(2).
* `Papers.arxiv_2304_10833.paillier_decrypt_pow`, `paillier_decrypt_zpow`,
  `paillier_decrypt_pow_symm`, `paillier_decryptNat_pow_mod`, `paillier_decrypt_scaleCiphertext`:
  Paillier scalar multiplication `E_n(xy) = E_n(x)^y mod P_k^2`.
* `Papers.arxiv_2304_10833.paillierDecrypt_dotProduct`, `paillierDecrypt_mulVecLeft`,
  `paillierDecrypt_mulVecRight`, `paillierDecrypt_matMulLeft`, `paillierDecrypt_matMulRight`:
  correctness of pseudo-homomorphic dot product, MVM, and MMM.
* `Papers.arxiv_2304_10833.eval_paillierRerandomize`: rerandomized ciphertexts follow the exact
  fresh `paillierEncrypt` distribution.
* `Papers.arxiv_2304_10833.paillier_cpa_advantage_le_dcr`, `paillier_indcpa_of_dcr`,
  `paillier_not_indcca2`: cryptographic privacy bounds recalled from `CslibFrontier`.
-/

public section

namespace Papers.arxiv_2304_10833

open Cslib Turing.MultiTapeTM Cslib.Crypto Cslib.Crypto.Paillier
  Cslib.Crypto.Encryption Cslib.Crypto.BalancedModulus
open scoped Matrix NNReal

/-! ### Section 3.1, Equations (1)–(2): Abstract Additive Homomorphism -/

/-- Equation (1) (`paper.md:72`): an additive homomorphic map satisfies
`E (x + y) = E x + E y`. -/
theorem ashe_add_eq {M C : Type*} [AddZeroClass M] [AddZeroClass C]
    (E : M →+ C) (x y : M) : E (x + y) = E x + E y :=
  map_add E x y

/-- Equation (2), left identity (`paper.md:79`): for any additive homomorphism `E : ℕ →+ C`,
multiplication by a plaintext factor `y` equals the `y`-fold sum `∑ i ∈ Finset.range y, E x`. -/
theorem ashe_mul_eq_sum_left {C : Type*} [AddCommMonoid C] (E : ℕ →+ C) (x y : ℕ) :
    E (x * y) = ∑ _i ∈ Finset.range y, E x := by
  rw [Finset.sum_const, Finset.card_range, ← map_nsmul, smul_eq_mul, mul_comm]

/-- Equation (2), right identity (`paper.md:79`): `E (x * y) = ∑ i ∈ Finset.range x, E y`. -/
theorem ashe_mul_eq_sum_right {C : Type*} [AddCommMonoid C] (E : ℕ →+ C) (x y : ℕ) :
    E (x * y) = ∑ _i ∈ Finset.range x, E y := by
  rw [mul_comm, ashe_mul_eq_sum_left]

/-- Equation (2), symmetry (`paper.md:79`):
`∑ i ∈ Finset.range y, E x = ∑ i ∈ Finset.range x, E y`. -/
theorem ashe_mul_sum_symm {C : Type*} [AddCommMonoid C] (E : ℕ →+ C) (x y : ℕ) :
    ∑ _i ∈ Finset.range y, E x = ∑ _i ∈ Finset.range x, E y := by
  rw [← ashe_mul_eq_sum_left, ashe_mul_eq_sum_right]

/-- Integer analogue of Equation (2) (`paper.md:79`): an additive homomorphism `E : ℤ →+ C` into
an additive commutative group satisfies `E (x * y) = y • E x`. -/
theorem ashe_int_mul_eq_zsmul {C : Type*} [AddCommGroup C] (E : ℤ →+ C) (x y : ℤ) :
    E (x * y) = y • E x := by
  rw [← map_zsmul, zsmul_eq_mul, Int.cast_id, mul_comm]

/-! ### Section 3.1: Paillier Additive Homomorphism and Scalar Multiplication -/

section PaillierFinite

variable {N : ℕ} [NeZero N]

/-- The identity ciphertext `1 ∈ (ZMod (N ^ 2))ˣ` lies in the encryption support of `0`. -/
theorem paillier_one_mem_support :
    (1 : (ZMod (N ^ 2))ˣ) ∈ (ProbComp.eval (paillierEncrypt N 0)).support := by
  rw [mem_support_paillierEncrypt]
  refine ⟨1, ?_⟩
  simp only [ofAdd_zero, map_one, mul_one]

/-- Support closure under ciphertext multiplication (Section 3.1, Eq. (1), `paper.md:72`): the
product of valid Paillier encryptions of `m₁` and `m₂` is a valid encryption of `m₁ + m₂`. -/
theorem paillier_additive_hom_mem_support {m₁ m₂ : ZMod N} {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    c₁ * c₂ ∈ (ProbComp.eval (paillierEncrypt N (m₁ + m₂))).support := by
  obtain ⟨r₁, rfl⟩ := mem_support_paillierEncrypt.1 hc₁
  obtain ⟨r₂, rfl⟩ := mem_support_paillierEncrypt.1 hc₂
  rw [mem_support_paillierEncrypt]
  refine ⟨r₁ * r₂, ?_⟩
  rw [mul_mul_mul_comm, ← map_mul (oneAddPowHom N), ← map_mul (powSelfHom N)]
  rfl

/-- Paillier additive homomorphism under decryption (Section 3.1, Eq. (1), `paper.md:72`), directly
recalling `Cslib.Crypto.paillierDecrypt_mul`. -/
theorem paillier_additive_hom_decrypt (hcop : N.Coprime N.totient) {m₁ m₂ : ZMod N}
    {c₁ c₂ : (ZMod (N ^ 2))ˣ}
    (hc₁ : c₁ ∈ (ProbComp.eval (paillierEncrypt N m₁)).support)
    (hc₂ : c₂ ∈ (ProbComp.eval (paillierEncrypt N m₂)).support) :
    paillierDecrypt N N.totient (c₁ * c₂) = m₁ + m₂ :=
  paillierDecrypt_mul hcop hc₁ hc₂

/-- Distributional Paillier additive homomorphism (Section 3.1, Eq. (1), `paper.md:72`), directly
recalling `Cslib.Crypto.eval_paillierEncrypt_mul_paillierEncrypt`. -/
theorem paillier_additive_hom_dist (m₁ m₂ : ZMod N) :
    ProbComp.eval (do
        let c₁ ← paillierEncrypt N m₁
        let c₂ ← paillierEncrypt N m₂
        return c₁ * c₂) =
      ProbComp.eval (paillierEncrypt N (m₁ + m₂)) :=
  eval_paillierEncrypt_mul_paillierEncrypt m₁ m₂

/-- Support closure under natural-number exponentiation (Section 3.1, `paper.md:82`): raising a
Paillier encryption of `m` to the power `y : ℕ` yields a valid encryption of `y * m`. -/
theorem paillier_pow_mem_support {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (y : ℕ) :
    c ^ y ∈ (ProbComp.eval (paillierEncrypt N ((y : ZMod N) * m))).support := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.1 hc
  rw [mem_support_paillierEncrypt]
  refine ⟨r ^ y, ?_⟩
  rw [mul_pow, ← map_pow (oneAddPowHom N), ← map_pow (powSelfHom N)]
  congr 2
  rw [← ofAdd_nsmul, nsmul_eq_mul]

/-- Support closure under integer exponentiation (Section 3.1, `paper.md:82`): raising a Paillier
encryption of `m` to an integer power `y : ℤ` yields a valid encryption of `y * m`. -/
theorem paillier_zpow_mem_support {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (y : ℤ) :
    c ^ y ∈ (ProbComp.eval (paillierEncrypt N ((y : ZMod N) * m))).support := by
  obtain ⟨r, rfl⟩ := mem_support_paillierEncrypt.1 hc
  rw [mem_support_paillierEncrypt]
  refine ⟨r ^ y, ?_⟩
  rw [mul_zpow, ← map_zpow (oneAddPowHom N), ← map_zpow (powSelfHom N)]
  congr 2
  rw [← ofAdd_zsmul, zsmul_eq_mul]

/-- Paillier pseudo-homomorphic scalar multiplication for natural exponents (Section 3.1,
`paper.md:82`, `E_n(xy) = E_n(x)^y mod P_k^2`). -/
theorem paillier_decrypt_pow (hcop : N.Coprime N.totient) {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (y : ℕ) :
    paillierDecrypt N N.totient (c ^ y) = (y : ZMod N) * m :=
  paillierDecrypt_of_mem_support hcop (paillier_pow_mem_support hc y)

/-- Paillier pseudo-homomorphic scalar multiplication for integer exponents (Section 3.1,
`paper.md:82`). -/
theorem paillier_decrypt_zpow (hcop : N.Coprime N.totient) {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) (y : ℤ) :
    paillierDecrypt N N.totient (c ^ y) = (y : ZMod N) * m :=
  paillierDecrypt_of_mem_support hcop (paillier_zpow_mem_support hc y)

/-- Symmetry of Paillier pseudo-homomorphic scalar multiplication (Section 3.1, Eq. (2) and
`paper.md:82`): scaling an encryption of `x` by `y` and scaling an encryption of `y` by `x`
decrypt to the same product `x * y` in `ZMod N`. -/
theorem paillier_decrypt_pow_symm (hcop : N.Coprime N.totient) {x y : ℕ}
    {cx cy : (ZMod (N ^ 2))ˣ}
    (hcx : cx ∈ (ProbComp.eval (paillierEncrypt N (x : ZMod N))).support)
    (hcy : cy ∈ (ProbComp.eval (paillierEncrypt N (y : ZMod N))).support) :
    paillierDecrypt N N.totient (cx ^ y) = paillierDecrypt N N.totient (cy ^ x) := by
  rw [paillier_decrypt_pow hcop hcx y, paillier_decrypt_pow hcop hcy x, mul_comm]

/-- Finite product support closure: multiplying a finite family of Paillier ciphertexts produces a
valid encryption of the sum of their plaintexts. -/
theorem paillier_prod_mem_support {ι : Type*} (s : Finset ι) {m : ι → ZMod N}
    {c : ι → (ZMod (N ^ 2))ˣ}
    (hc : ∀ i ∈ s, c i ∈ (ProbComp.eval (paillierEncrypt N (m i))).support) :
    ∏ i ∈ s, c i ∈ (ProbComp.eval (paillierEncrypt N (∑ i ∈ s, m i))).support := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simpa only [Finset.prod_empty, Finset.sum_empty] using paillier_one_mem_support (N := N)
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact paillier_additive_hom_mem_support
      (hc a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hc i (Finset.mem_insert_of_mem hi))

/-- Finite homomorphic summation under Paillier decryption. -/
theorem paillier_decrypt_prod (hcop : N.Coprime N.totient) {ι : Type*} (s : Finset ι)
    {m : ι → ZMod N} {c : ι → (ZMod (N ^ 2))ˣ}
    (hc : ∀ i ∈ s, c i ∈ (ProbComp.eval (paillierEncrypt N (m i))).support) :
    paillierDecrypt N N.totient (∏ i ∈ s, c i) = ∑ i ∈ s, m i :=
  paillierDecrypt_of_mem_support hcop (paillier_prod_mem_support s hc)

end PaillierFinite

/-! ### Section 3.1: Concrete Modular-Exponentiation Paillier (`E_n(xy) = E_n(x)^y mod P_k^2`) -/

/-- Natural-number modular-exponentiation identity (Section 3.1, `paper.md:82`): raising a Paillier
ciphertext `ciphertext N x r` to the power `y` modulo `N ^ 2` decrypts to `(x * y) % N`. -/
theorem paillier_decryptNat_pow_mod {N x r : ℕ} (hN : 1 < N) (hcop : N.Coprime N.totient)
    (hr : r.Coprime N) (y : ℕ) :
    decryptNat N N.totient (ciphertext N x r ^ y % N ^ 2) = (x * y) % N := by
  have hN0 : N ≠ 0 := Nat.ne_of_gt (lt_trans Nat.zero_lt_one hN)
  refine decryptNat_eq hN hcop (hr.pow_left y) ?_
  rw [ZMod.natCast_mod, Nat.cast_pow, natCast_ciphertext hN0]
  push_cast
  ring

/-- Bitstring Paillier pseudo-homomorphic scalar multiplication `ct ^ y mod pk ^ 2`
(Section 3.1, `paper.md:82`), complementing `Cslib.Crypto.Paillier.addCiphertexts`. -/
@[expose] def paillierScaleCiphertext (pk ct : List Bool) (y : ℕ) : List Bool :=
  encNat (ofBits ct ^ y % ofBits pk ^ 2)

/-- Correctness of bitstring Paillier additive homomorphism (Section 3.1, Eq. (1), `paper.md:72`),
directly recalling `Cslib.Crypto.Paillier.decrypt_addCiphertexts`. -/
theorem paillier_decrypt_addCiphertexts {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m₁ m₂ : ℕ} {ct₁ ct₂ : List Bool}
    (hct₁ : ct₁ ∈ (ProbComp.eval (encrypt n keys.1 m₁)).support)
    (hct₂ : ct₂ ∈ (ProbComp.eval (encrypt n keys.1 m₂)).support) :
    decrypt keys.2 (addCiphertexts keys.1 ct₁ ct₂) =
      encNat ((m₁ + m₂) % ofBits keys.1) :=
  decrypt_addCiphertexts hkeys hct₁ hct₂

/-- Correctness of bitstring Paillier scalar multiplication `E_n(xy) = E_n(x)^y mod P_k^2`
(Section 3.1, `paper.md:82`). -/
theorem paillier_decrypt_scaleCiphertext {gen : ℕ → ProbComp Desc} {n : ℕ}
    {keys : List Bool × List Bool}
    (hkeys : keys ∈ (ProbComp.eval (keyGen gen n)).support) {m : ℕ} {ct : List Bool}
    (hct : ct ∈ (ProbComp.eval (encrypt n keys.1 m)).support) (y : ℕ) :
    decrypt keys.2 (paillierScaleCiphertext keys.1 ct y) =
      encNat ((m * y) % ofBits keys.1) := by
  obtain ⟨d, hk⟩ := exists_of_mem_support_keyGen hkeys
  simp only [hk, ofBits_encNat] at hct ⊢
  obtain ⟨r, hr, hct_eq⟩ := exists_of_mem_support_encrypt hct
  rw [hct_eq, paillierScaleCiphertext, ofBits_encNat, ofBits_encNat, decrypt,
    unframe_encPair, dropFrame_encPair, ofBits_encNat, ofBits_encNat, ofBits_encNat,
    d.totient_eq, paillier_decryptNat_pow_mod d.one_lt_modulus d.coprime_totient hr y]

/-! ### Section 3.1: Pseudo-Homomorphic Dot Product, MVM, MMM, and Rerandomization -/

section LinearAlgebra

variable {N : ℕ} [NeZero N]

/-- Pseudo-homomorphic dot product (Section 3.1, `paper.md:82`) of a Paillier-encrypted vector `c`
with a plaintext integer vector `v`. -/
@[expose] def paillierDotProduct {ι : Type*} [Fintype ι] (c : ι → (ZMod (N ^ 2))ˣ)
    (v : ι → ℤ) : (ZMod (N ^ 2))ˣ :=
  ∏ i, c i ^ v i

/-- Support closure of `paillierDotProduct`. -/
theorem paillierDotProduct_mem_support {ι : Type*} [Fintype ι] {m : ι → ZMod N}
    {c : ι → (ZMod (N ^ 2))ˣ}
    (hc : ∀ i, c i ∈ (ProbComp.eval (paillierEncrypt N (m i))).support) (v : ι → ℤ) :
    paillierDotProduct c v ∈
      (ProbComp.eval (paillierEncrypt N (dotProduct m fun i ↦ (v i : ZMod N)))).support := by
  have h : dotProduct m (fun i ↦ (v i : ZMod N)) = ∑ i, (v i : ZMod N) * m i := by
    simp only [dotProduct, mul_comm]
  rw [h, paillierDotProduct]
  exact paillier_prod_mem_support Finset.univ fun i _ ↦ paillier_zpow_mem_support (hc i) (v i)

/-- Correctness of the pseudo-homomorphic dot product (Section 3.1, `paper.md:82`). -/
theorem paillierDecrypt_dotProduct (hcop : N.Coprime N.totient) {ι : Type*} [Fintype ι]
    {m : ι → ZMod N} {c : ι → (ZMod (N ^ 2))ˣ}
    (hc : ∀ i, c i ∈ (ProbComp.eval (paillierEncrypt N (m i))).support) (v : ι → ℤ) :
    paillierDecrypt N N.totient (paillierDotProduct c v) =
      dotProduct m (fun i ↦ (v i : ZMod N)) :=
  paillierDecrypt_of_mem_support hcop (paillierDotProduct_mem_support hc v)

/-- Pseudo-homomorphic matrix-vector multiplication (Section 3.1, `paper.md:82`) of an encrypted
matrix `C` with a plaintext integer vector `v`. -/
@[expose] def paillierMulVecLeft {m n : Type*} [Fintype n] (C : Matrix m n (ZMod (N ^ 2))ˣ)
    (v : n → ℤ) : m → (ZMod (N ^ 2))ˣ :=
  fun i ↦ paillierDotProduct (C i) v

/-- Support closure of `paillierMulVecLeft`. -/
theorem paillierMulVecLeft_mem_support {m n : Type*} [Fintype n] {A : Matrix m n (ZMod N)}
    {C : Matrix m n (ZMod (N ^ 2))ˣ}
    (hC : ∀ i j, C i j ∈ (ProbComp.eval (paillierEncrypt N (A i j))).support)
    (v : n → ℤ) (i : m) :
    paillierMulVecLeft C v i ∈
      (ProbComp.eval (paillierEncrypt N ((A *ᵥ fun j ↦ (v j : ZMod N)) i))).support :=
  paillierDotProduct_mem_support (fun j ↦ hC i j) v

/-- Correctness of encrypted-matrix times plaintext-vector multiplication (Section 3.1,
`paper.md:82`). -/
theorem paillierDecrypt_mulVecLeft (hcop : N.Coprime N.totient) {m n : Type*} [Fintype n]
    {A : Matrix m n (ZMod N)} {C : Matrix m n (ZMod (N ^ 2))ˣ}
    (hC : ∀ i j, C i j ∈ (ProbComp.eval (paillierEncrypt N (A i j))).support) (v : n → ℤ) :
    (fun i ↦ paillierDecrypt N N.totient (paillierMulVecLeft C v i)) =
      A *ᵥ (fun j ↦ (v j : ZMod N)) := by
  funext i
  exact paillierDecrypt_of_mem_support hcop (paillierMulVecLeft_mem_support hC v i)

/-- Pseudo-homomorphic matrix-vector multiplication (Section 3.1, `paper.md:82`) of a plaintext
integer matrix `A` with an encrypted vector `c`. -/
@[expose] def paillierMulVecRight {m n : Type*} [Fintype n] (A : Matrix m n ℤ)
    (c : n → (ZMod (N ^ 2))ˣ) : m → (ZMod (N ^ 2))ˣ :=
  fun i ↦ paillierDotProduct c (A i)

/-- Support closure of `paillierMulVecRight`. -/
theorem paillierMulVecRight_mem_support {m n : Type*} [Fintype n] (A : Matrix m n ℤ)
    {x : n → ZMod N} {c : n → (ZMod (N ^ 2))ˣ}
    (hc : ∀ j, c j ∈ (ProbComp.eval (paillierEncrypt N (x j))).support) (i : m) :
    paillierMulVecRight A c i ∈
      (ProbComp.eval (paillierEncrypt N ((A.map Int.cast *ᵥ x) i))).support := by
  have h : (A.map (Int.cast : ℤ → ZMod N) *ᵥ x) i =
      dotProduct x (fun j ↦ (A i j : ZMod N)) := by
    simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, mul_comm]
  rw [h, paillierMulVecRight]
  exact paillierDotProduct_mem_support hc (A i)

/-- Correctness of plaintext-matrix times encrypted-vector multiplication (Section 3.1,
`paper.md:82`). -/
theorem paillierDecrypt_mulVecRight (hcop : N.Coprime N.totient) {m n : Type*} [Fintype n]
    (A : Matrix m n ℤ) {x : n → ZMod N} {c : n → (ZMod (N ^ 2))ˣ}
    (hc : ∀ j, c j ∈ (ProbComp.eval (paillierEncrypt N (x j))).support) :
    (fun i ↦ paillierDecrypt N N.totient (paillierMulVecRight A c i)) =
      A.map Int.cast *ᵥ x := by
  funext i
  exact paillierDecrypt_of_mem_support hcop (paillierMulVecRight_mem_support A hc i)

/-- Pseudo-homomorphic matrix-matrix multiplication (Section 3.1, `paper.md:82`) of an encrypted
matrix `C` on the left with a plaintext integer matrix `B` on the right. -/
@[expose] def paillierMatMulLeft {m n p : Type*} [Fintype n] (C : Matrix m n (ZMod (N ^ 2))ˣ)
    (B : Matrix n p ℤ) : Matrix m p (ZMod (N ^ 2))ˣ :=
  fun i k ↦ paillierDotProduct (C i) (fun j ↦ B j k)

/-- Support closure of `paillierMatMulLeft`. -/
theorem paillierMatMulLeft_mem_support {m n p : Type*} [Fintype n] {A : Matrix m n (ZMod N)}
    {C : Matrix m n (ZMod (N ^ 2))ˣ}
    (hC : ∀ i j, C i j ∈ (ProbComp.eval (paillierEncrypt N (A i j))).support)
    (B : Matrix n p ℤ) (i : m) (k : p) :
    paillierMatMulLeft C B i k ∈
      (ProbComp.eval (paillierEncrypt N ((A * B.map (Int.cast : ℤ → ZMod N)) i k))).support := by
  simpa only [paillierMatMulLeft, Matrix.mul_apply, Matrix.map_apply, dotProduct] using
    paillierDotProduct_mem_support (fun j ↦ hC i j) (fun j ↦ B j k)

/-- Correctness of encrypted-matrix times plaintext-matrix multiplication (Section 3.1,
`paper.md:82`). -/
theorem paillierDecrypt_matMulLeft (hcop : N.Coprime N.totient) {m n p : Type*} [Fintype n]
    {A : Matrix m n (ZMod N)} {C : Matrix m n (ZMod (N ^ 2))ˣ}
    (hC : ∀ i j, C i j ∈ (ProbComp.eval (paillierEncrypt N (A i j))).support)
    (B : Matrix n p ℤ) :
    (paillierMatMulLeft C B).map (paillierDecrypt N N.totient) =
      A * B.map (Int.cast : ℤ → ZMod N) := by
  ext i k
  exact paillierDecrypt_of_mem_support hcop (paillierMatMulLeft_mem_support hC B i k)

/-- Pseudo-homomorphic matrix-matrix multiplication (Section 3.1, `paper.md:82`) of a plaintext
integer matrix `A` on the left with an encrypted matrix `C` on the right. -/
@[expose] def paillierMatMulRight {m n p : Type*} [Fintype n] (A : Matrix m n ℤ)
    (C : Matrix n p (ZMod (N ^ 2))ˣ) : Matrix m p (ZMod (N ^ 2))ˣ :=
  fun i k ↦ paillierDotProduct (fun j ↦ C j k) (A i)

/-- Support closure of `paillierMatMulRight`. -/
theorem paillierMatMulRight_mem_support {m n p : Type*} [Fintype n] (A : Matrix m n ℤ)
    {B : Matrix n p (ZMod N)} {C : Matrix n p (ZMod (N ^ 2))ˣ}
    (hC : ∀ j k, C j k ∈ (ProbComp.eval (paillierEncrypt N (B j k))).support)
    (i : m) (k : p) :
    paillierMatMulRight A C i k ∈
      (ProbComp.eval (paillierEncrypt N ((A.map (Int.cast : ℤ → ZMod N) * B) i k))).support := by
  have h : (A.map (Int.cast : ℤ → ZMod N) * B) i k =
      dotProduct (fun j ↦ B j k) (fun j ↦ (A i j : ZMod N)) := by
    simp only [Matrix.mul_apply, Matrix.map_apply, dotProduct, mul_comm]
  rw [h, paillierMatMulRight]
  exact paillierDotProduct_mem_support (fun j ↦ hC j k) (A i)

/-- Correctness of plaintext-matrix times encrypted-matrix multiplication (Section 3.1,
`paper.md:82`). -/
theorem paillierDecrypt_matMulRight (hcop : N.Coprime N.totient) {m n p : Type*} [Fintype n]
    (A : Matrix m n ℤ) {B : Matrix n p (ZMod N)} {C : Matrix n p (ZMod (N ^ 2))ˣ}
    (hC : ∀ j k, C j k ∈ (ProbComp.eval (paillierEncrypt N (B j k))).support) :
    (paillierMatMulRight A C).map (paillierDecrypt N N.totient) =
      A.map (Int.cast : ℤ → ZMod N) * B := by
  ext i k
  exact paillierDecrypt_of_mem_support hcop (paillierMatMulRight_mem_support A hC i k)

end LinearAlgebra

/-- Rerandomization of a Paillier ciphertext by multiplying with a fresh encryption of `0`. -/
@[expose] noncomputable def paillierRerandomize (N : ℕ) [NeZero N]
    (c : (ZMod (N ^ 2))ˣ) : ProbComp (ZMod (N ^ 2))ˣ := do
  let z ← paillierEncrypt N 0
  return c * z

/-- Multiplying any evaluated Paillier ciphertext `c` of `m` by a fresh encryption of `0` yields
the exact distribution of a fresh `paillierEncrypt N m`, hiding the homomorphic evaluation trace. -/
theorem eval_paillierRerandomize {N : ℕ} [NeZero N] {m : ZMod N} {c : (ZMod (N ^ 2))ˣ}
    (hc : c ∈ (ProbComp.eval (paillierEncrypt N m)).support) :
    ProbComp.eval (paillierRerandomize N c) = ProbComp.eval (paillierEncrypt N m) := by
  rw [paillierRerandomize, ProbComp.eval_bind]
  have hmap : (ProbComp.eval (paillierEncrypt N 0)).bind (fun z ↦ ProbComp.eval (pure (c * z))) =
      (ProbComp.eval (paillierEncrypt N 0)).map (c * ·) := by
    simpa only [ProbComp.eval_pure, Function.comp_def] using
      PMF.bind_pure_comp (c * ·) (ProbComp.eval (paillierEncrypt N 0))
  rw [hmap, eval_mul_paillierEncrypt hc 0, add_zero]

/-! ### Cryptographic Privacy Bounds (Recalled from `CslibFrontier`) -/

/-- Concrete IND-CPA reduction to Decisional Composite Residuosity (DCR) at modulus `N`, directly
recalling `Cslib.Crypto.paillierCPAAdvantage_le_dcrAdvantage`. -/
theorem paillier_cpa_advantage_le_dcr {N : ℕ} [NeZero N] {σ : Type}
    (A : TwoStage ℕ (MessagePair (ZMod N)) (ZMod (N ^ 2))ˣ Bool σ) :
    paillierCPAAdvantage N A ≤
      dcrAdvantage N (paillierToDCR N A false) + dcrAdvantage N (paillierToDCR N A true) :=
  paillierCPAAdvantage_le_dcrAdvantage A

/-- Asymptotic IND-CPA security of Paillier encryption under DCR, directly recalling
`Cslib.Crypto.Paillier.DCR.indcpaOn_paillier`. -/
theorem paillier_indcpa_of_dcr {gen : ℕ → ProbComp Desc}
    (hsize : ∀ n, ∀ d ∈ (ProbComp.eval (gen n)).support, n ≤ d.p.size ∧ n ≤ d.q.size)
    (hDCR : DCR fun n ↦ ProbComp.eval (gen n)) :
    INDCPAOn validMessages encNat (keyGen gen) encrypt :=
  DCR.indcpaOn_paillier hsize hDCR

/-- Paillier encryption is malleable and therefore not IND-CCA2 secure (consistent with the
honest-but-curious / CPA threat model of Section 3, `paper.md:57`), directly recalling
`Cslib.Crypto.Paillier.not_indcca2On_paillier`. -/
theorem paillier_not_indcca2 (gen : ℕ → ProbComp Desc) :
    ¬ INDCCA2On validMessages encNat encBits (keyGen gen) encrypt decryptOpt :=
  not_indcca2On_paillier gen

end Papers.arxiv_2304_10833
