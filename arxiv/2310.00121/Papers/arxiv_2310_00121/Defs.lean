module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Arseniev, Dmitry Guskov, Richik
   Sengupta, Jacob Biamonte, Igor Zacharov, "Tridiagonal matrix decomposition for Hamiltonian
   simulation on a quantum computer", arXiv:2310.00121, https://arxiv.org/abs/2310.00121, DOI:
   https://doi.org/10.1103/PhysRevA.109.052629. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.Basic
public import CslibFrontier.Foundations.Data.BitString.Sign
public import CslibFrontier.Foundations.Quantum.Clifford
public import CslibFrontier.Foundations.Quantum.Measurement
public import CslibFrontier.Foundations.Quantum.Pauli
public import CslibFrontier.Foundations.Quantum.PauliTwirl
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

import CslibFrontier.Foundations.BooleanAnalysis.HadamardRectangles
import CslibFrontier.Foundations.Data.BitString.Binary
import CslibFrontier.Foundations.Data.BitString.Sign.BigOperators
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Bit-String Arithmetic, Walsh–Pauli Operators, and Pauli Basis Decomposition

This module formalizes Section 2 and the Pauli trace-orthogonality
framework of Appendix A.1 of `arXiv:2310.00121`
(*Tridiagonal matrix decomposition for Hamiltonian simulation on a quantum computer* by
Boris Arseniev, Dmitry Guskov, Richik Sengupta, Jacob Biamonte, and Igor Zacharov).

## Main definitions

- `bitPow`, `bitStringPow`, `natDot`, `binEncode`: bit-string exponentiation `x^p = x ⊕ p̄`,
  integer inner product `x · y = ∑ l, x_l y_l`, and least-significant-bit-first binary encoding
  `BIN : Fin (2 ^ n) ≃ BitString n` (via `Cslib.BitString.equivFin`).
- `singlePauli`: single-qubit Pauli operators `I, X, Y, Z` indexed by `(x, z) ∈ Bool × Bool`,
  reusing `Cslib.Quantum.pauliX`, `Cslib.Quantum.pauliY`, and `Cslib.Quantum.pauliZ`.
- `walshOp`, `walshMatrix`: the extended Pauli string (Walsh) operator
  `Ŵ(x, z) = i^(x · z) X^x Z^z` on `BitString n` and its reindexing to `Fin (2 ^ n)`.
- `pauliCoeff`: the Pauli decomposition coefficient `β_{x, z}(B) = Tr(B Ŵ(x, z))`.

## Main results

- `pauliZPow_mulVec_ket`, `pauliXPow_mulVec_ket`: computational-basis ket actions
  `\label{eq:action_Z_on_ket}` and `\label{eq:action_X_on_ket}`.
- `walshOp_apply_eq_prod`, `walshOp_injective`, `walshMatrix_injective`: tensor-product
  factorization and bijectivity of `Ŵ` onto `n`-qubit Pauli strings.
- `walshOp_isHermitian`, `walshOp_mul_self`, `walshOp_transpose`, `walshOp_conj`:
  Hermitian, involutive, transpose, and complex-conjugation laws for `Ŵ(x, z)`.
- `trace_walshMatrix_mul`, `pauli_decomposition`, `pauliCoeff_eq_sum`, `pauliCoeff_unique`:
  orthogonality, Pauli basis expansion `\label{eq: decomposition}`, and trace coefficient
  formula `\label{eq: decomp_coef}`.
- `pauliCoeff_transpose`, `pauliCoeff_real_conj`, `pauliCoeff_eq_zero_of_isSymm_of_odd`:
  transpose, reality, and symmetry
  constraints on Pauli coefficients.
-/

public section

namespace Papers.arxiv_2310_00121

open Cslib Cslib.BitString Cslib.Quantum Finset Matrix

/-! ### Bit arithmetic and binary encoding (Section 2, Table 1) -/

/-- Single-bit power `x^p = x ⊕ p̄ = x ⊕ p ⊕ 1` (`main.tex:105`). -/
@[expose] def bitPow (x p : Bool) : Bool :=
  x ^^ !p

/-- Coordinatewise bit-string exponentiation `x^y` (`main.tex:118`, Table 1). -/
@[expose] def bitStringPow {n : ℕ} (x y : BitString n) : BitString n :=
  fun i ↦ bitPow (x i) (y i)

/-- Integer inner product `x · y = ∑ l, x_l y_l` of two `n`-bit strings (`main.tex:120`,
Table 1). Note that this is an integer (natural number) sum rather than a modulo-2 sum,
since `i^(x · z)` depends on `x · z` modulo `4`. -/
def natDot {n : ℕ} (x y : BitString n) : ℕ :=
  ∑ i : Fin n, (x i && y i).toNat

/-- Least-significant-bit-first binary encoding `BIN : Fin (2 ^ n) ≃ BitString n`
(`main.tex:137-139`), defined as the inverse of `Cslib.BitString.equivFin n`. -/
@[expose] def binEncode (n : ℕ) : Fin (2 ^ n) ≃ BitString n :=
  (BitString.equivFin n).symm

theorem bitPow_not_eq_xor (p x : Bool) : bitPow (!p) x = (p ^^ x) := by
  cases p <;> cases x <;> rfl

theorem bitStringPow_not_eq_add {n : ℕ} (p x : BitString n) :
    bitStringPow (fun i ↦ !p i) x = p + x := by
  ext i
  exact bitPow_not_eq_xor (p i) (x i)

theorem natDot_comm {n : ℕ} (x y : BitString n) : natDot x y = natDot y x := by
  unfold natDot
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Bool.and_comm]

@[simp]
theorem natDot_zero_left {n : ℕ} (y : BitString n) : natDot (0 : BitString n) y = 0 := by
  simp [natDot]

@[simp]
theorem natDot_zero_right {n : ℕ} (x : BitString n) : natDot x (0 : BitString n) = 0 := by
  rw [natDot_comm, natDot_zero_left]

theorem natDot_eq_sum_mul {n : ℕ} (x y : BitString n) :
    natDot x y = ∑ i : Fin n, (x i).toNat * (y i).toNat := by
  unfold natDot
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  cases x i <;> cases y i <;> rfl

theorem neg_one_pow_natDot_eq_signVal {n : ℕ} (x y : BitString n) :
    ((-1 : ℂ) ^ natDot x y) = (signVal (x ⬝ᵥ y) : ℂ) := by
  have hreal : ((-1 : ℝ) ^ natDot x y) = signVal (x ⬝ᵥ y) := by
    rw [natDot, ← Finset.prod_pow_eq_pow_sum, dotProduct, signVal_sum]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [signVal_eq_neg_one_pow]
    rfl
  exact_mod_cast hreal

theorem natDot_mod_two_eq_toNat_dotProduct {n : ℕ} (x y : BitString n) :
    natDot x y % 2 = (x ⬝ᵥ y).toNat := by
  have h := neg_one_pow_natDot_eq_signVal x y
  rcases Nat.even_or_odd' (natDot x y) with ⟨k, hk | hk⟩
  · have hpow : (-1 : ℂ) ^ natDot x y = 1 := by
      rw [hk, pow_mul]
      norm_num
    rw [hpow] at h
    cases hb : x ⬝ᵥ y
    · simp [hk]
    · rw [hb, signVal_true] at h
      norm_num at h
  · have hpow : (-1 : ℂ) ^ natDot x y = -1 := by
      rw [hk, pow_add, pow_mul]
      norm_num
    rw [hpow] at h
    cases hb : x ⬝ᵥ y
    · rw [hb, signVal_false] at h
      norm_num at h
    · simp [hk]

theorem binEncode_apply {n : ℕ} (k : Fin (2 ^ n)) (i : Fin n) :
    binEncode n k i = (k : ℕ).testBit i :=
  BitString.equivFin_symm_apply k i

theorem equivFin_binEncode {n : ℕ} (k : Fin (2 ^ n)) :
    BitString.equivFin n (binEncode n k) = k :=
  (BitString.equivFin n).apply_symm_apply k

theorem binEncode_equivFin {n : ℕ} (x : BitString n) :
    binEncode n (BitString.equivFin n x) = x :=
  (BitString.equivFin n).symm_apply_apply x

/-! ### Single-qubit Pauli operators and ket actions -/

/-- Single-qubit Pauli operator indexed by `(x, z) ∈ Bool × Bool`:
`(false, false) ↦ I`, `(true, false) ↦ X`, `(false, true) ↦ Z`, `(true, true) ↦ Y`. -/
noncomputable def singlePauli (x z : Bool) : Matrix Bool Bool ℂ :=
  match x, z with
  | false, false => 1
  | true, false => pauliX
  | false, true => pauliZ
  | true, true => pauliY

@[simp]
theorem singlePauli_false_false : singlePauli false false = 1 := by rfl

@[simp]
theorem singlePauli_true_false : singlePauli true false = pauliX := by rfl

@[simp]
theorem singlePauli_false_true : singlePauli false true = pauliZ := by rfl

@[simp]
theorem singlePauli_true_true : singlePauli true true = pauliY := by rfl

theorem pauliY_eq_I_smul_pauliX_mul_pauliZ :
    pauliY = Complex.I • (pauliX * pauliZ) := by
  ext b c
  cases b <;> cases c <;>
    simp [Matrix.mul_apply, pauliX_apply, pauliZ_apply, pauliY_apply]

theorem singlePauli_eq_pow_mul (x z : Bool) :
    singlePauli x z =
      Complex.I ^ (x && z).toNat • (pauliX ^ x.toNat * pauliZ ^ z.toNat) := by
  cases x <;> cases z
  · simp
  · simp
  · simp
  · simpa [singlePauli] using pauliY_eq_I_smul_pauliX_mul_pauliZ

theorem singlePauli_apply (x z p q : Bool) :
    singlePauli x z p q =
      if q = (p ^^ x) then
        Complex.I ^ (x && z).toNat * (signVal (z && q) : ℂ)
      else 0 := by
  cases x <;> cases z <;> cases p <;> cases q <;>
    simp [singlePauli, pauliX_apply, pauliZ_apply, pauliY_apply, signVal_false, signVal_true]

/-- Action of `Z^z` on computational basis ket `|p⟩`:
`Z^z |p⟩ = (-1)^(z · p) |p⟩` (`\label{eq:action_Z_on_ket}`, `main.tex:143`). -/
theorem pauliZPow_mulVec_ket {n : ℕ} (z p : BitString n) :
    pauliZPow z *ᵥ (ket p).ofLp = ((-1 : ℂ) ^ natDot z p) • (ket p).ofLp := by
  ext q
  rw [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_eq_single p
      (fun w _ hw ↦ by simp [ket_apply, hw])
      (by simp)]
  simp only [pauliZPow_apply, ket_apply, ite_true, mul_one,
    neg_one_pow_natDot_eq_signVal]
  split_ifs <;> simp

/-- Action of `X^x` on computational basis ket `|p⟩`:
`X^x |p⟩ = |p̄^x⟩ = |p ⊕ x⟩` (`\label{eq:action_X_on_ket}`, `main.tex:144`). -/
theorem pauliXPow_mulVec_ket {n : ℕ} (x p : BitString n) :
    pauliXPow x *ᵥ (ket p).ofLp =
      (ket (bitStringPow (fun i ↦ !p i) x)).ofLp := by
  ext q
  rw [bitStringPow_not_eq_add, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single p
      (fun w _ hw ↦ by simp [ket_apply, hw])
      (by simp)]
  simp only [pauliXPow_apply, ket_apply, ite_true, mul_one]
  have hiff : (p = q + x) ↔ (q = p + x) := by
    constructor <;> rintro rfl <;> simp
  exact if_congr hiff rfl rfl

/-! ### Extended Pauli string (Walsh) operator `Ŵ(x, z)` -/

/-- Extended Pauli string (Walsh) operator `Ŵ(x, z) = i^(x · z) X^x Z^z` on `BitString n`
(`main.tex:150`). -/
noncomputable def walshOp {n : ℕ} (x z : BitString n) :
    Matrix (BitString n) (BitString n) ℂ :=
  Complex.I ^ natDot x z • pauliString x z

/-- The `2^n × 2^n` integer-indexed matrix of `Ŵ(x, z)` via the least-significant-bit-first
encoding `BIN` (`main.tex:150-154`). -/
noncomputable def walshMatrix {n : ℕ} (x z : BitString n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.reindex (BitString.equivFin n) (BitString.equivFin n) (walshOp x z)

theorem walshOp_eq_smul_pauliString {n : ℕ} (x z : BitString n) :
    walshOp x z = Complex.I ^ natDot x z • pauliString x z := by
  rfl

theorem walshMatrix_eq_reindex {n : ℕ} (x z : BitString n) :
    walshMatrix x z =
      Matrix.reindex (BitString.equivFin n) (BitString.equivFin n) (walshOp x z) := by
  rfl

theorem walshOp_apply {n : ℕ} (x z p q : BitString n) :
    walshOp x z p q =
      if q = p + x then Complex.I ^ natDot x z * (signVal (z ⬝ᵥ q) : ℂ) else 0 := by
  rw [walshOp, Matrix.smul_apply, smul_eq_mul, pauliString_apply]
  split_ifs <;> simp

theorem walshMatrix_apply {n : ℕ} (x z : BitString n) (i j : Fin (2 ^ n)) :
    walshMatrix x z i j = walshOp x z (binEncode n i) (binEncode n j) := by
  rfl

/-- Tensor-product factorization of `Ŵ(x, z)`:
`⟨p| Ŵ(x, z) |q⟩ = ∏ j, ⟨p_j| i^(x_j z_j) X^(x_j) Z^(z_j) |q_j⟩` (`main.tex:150`). -/
theorem walshOp_apply_eq_prod {n : ℕ} (x z p q : BitString n) :
    walshOp x z p q = ∏ j : Fin n, singlePauli (x j) (z j) (p j) (q j) := by
  rw [walshOp_apply]
  by_cases hq : q = p + x
  · subst hq
    rw [ite_eq_left rfl]
    have hprod :
        ∏ j : Fin n, singlePauli (x j) (z j) (p j) ((p + x) j) =
          ∏ j : Fin n,
            (Complex.I ^ (x j && z j).toNat * (signVal (z j && (p + x) j) : ℂ)) := by
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [singlePauli_apply]
      have hj : (p + x) j = (p j ^^ x j) := rfl
      rw [ite_eq_left hj]
    rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    rw [dotProduct, signVal_sum]
    push_cast
    rfl
  · rw [ite_eq_right hq]
    have hex : ∃ j : Fin n, q j ≠ (p j ^^ x j) := by
      by_contra hall
      push Not at hall
      exact hq (funext hall)
    rcases hex with ⟨j, hj⟩
    symm
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    rw [singlePauli_apply, ite_eq_right hj]

theorem walshOp_isHermitian {n : ℕ} (x z : BitString n) :
    (walshOp x z).IsHermitian := by
  rw [Matrix.IsHermitian, walshOp, conjTranspose_smul, pauliString,
    conjTranspose_mul, (pauliZPow_isHermitian z).eq, (pauliXPow_isHermitian x).eq,
    pauliZPow_mul_pauliXPow, smul_smul]
  congr 1
  rw [← neg_one_pow_natDot_eq_signVal, star_pow, Complex.star_def, Complex.conj_I,
    ← mul_pow]
  norm_num

theorem walshMatrix_isHermitian {n : ℕ} (x z : BitString n) :
    (walshMatrix x z).IsHermitian := by
  rw [Matrix.IsHermitian, walshMatrix, Matrix.conjTranspose_reindex,
    (walshOp_isHermitian x z).eq]

theorem walshOp_mul_self {n : ℕ} (x z : BitString n) :
    walshOp x z * walshOp x z = 1 := by
  rw [walshOp, smul_mul_smul_comm, pauliString, Matrix.mul_assoc,
    ← Matrix.mul_assoc (pauliZPow z) (pauliXPow x), pauliZPow_mul_pauliXPow,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc (pauliXPow x) (pauliZPow z),
    ← Matrix.mul_assoc (pauliXPow x) (pauliXPow x), pauliXPow_mul_self, Matrix.one_mul,
    pauliZPow_mul_self, smul_smul]
  have hcoeff :
      Complex.I ^ natDot x z * Complex.I ^ natDot x z * (signVal (x ⬝ᵥ z) : ℂ) = 1 := by
    rw [← neg_one_pow_natDot_eq_signVal, ← pow_add, ← two_mul, pow_mul,
      Complex.I_sq, ← mul_pow]
    norm_num
  rw [hcoeff, one_smul]

theorem walshMatrix_mul_self {n : ℕ} (x z : BitString n) :
    walshMatrix x z * walshMatrix x z = 1 := by
  rw [walshMatrix, Matrix.reindex_apply, Matrix.submatrix_mul_equiv, walshOp_mul_self,
    Matrix.submatrix_one_equiv]

theorem walshOp_mem_unitaryGroup {n : ℕ} (x z : BitString n) :
    walshOp x z ∈ Matrix.unitaryGroup (BitString n) ℂ :=
  (walshOp_isHermitian x z).mem_unitaryGroup_of_mul_self (walshOp_mul_self x z)

theorem walshMatrix_mem_unitaryGroup {n : ℕ} (x z : BitString n) :
    walshMatrix x z ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
  (walshMatrix_isHermitian x z).mem_unitaryGroup_of_mul_self (walshMatrix_mul_self x z)

theorem walshOp_ne_zero {n : ℕ} (x z : BitString n) : walshOp x z ≠ 0 := by
  intro h
  have h1 := walshOp_mul_self x z
  rw [h, Matrix.zero_mul] at h1
  have h00 := congr_fun (congr_fun h1 0) 0
  simp at h00

theorem walshMatrix_ne_zero {n : ℕ} (x z : BitString n) : walshMatrix x z ≠ 0 := by
  intro h
  have h1 := walshMatrix_mul_self x z
  rw [h, Matrix.zero_mul] at h1
  have h00 := congr_fun (congr_fun h1 ⟨0, Nat.two_pow_pos n⟩) ⟨0, Nat.two_pow_pos n⟩
  simp at h00

/-- Transpose law `Ŵ(x, z)^T = (-1)^(x · z) Ŵ(x, z)` (`main.tex:748-749`). -/
theorem walshOp_transpose {n : ℕ} (x z : BitString n) :
    (walshOp x z)ᵀ = (-1 : ℂ) ^ natDot x z • walshOp x z := by
  have hX : (pauliXPow x)ᵀ = pauliXPow x := by
    ext p q
    simp only [transpose_apply, pauliXPow_apply]
    have hiff : (p = q + x) ↔ (q = p + x) := by
      constructor <;> rintro rfl <;> simp
    exact if_congr hiff rfl rfl
  have hZ : (pauliZPow z)ᵀ = pauliZPow z := by
    ext p q
    simp only [transpose_apply, pauliZPow_apply]
    split_ifs with h1 h2 <;> simp_all
  rw [walshOp, transpose_smul, pauliString, transpose_mul, hX, hZ,
    pauliZPow_mul_pauliXPow, smul_smul, smul_smul, ← neg_one_pow_natDot_eq_signVal,
    mul_comm]

theorem walshMatrix_transpose {n : ℕ} (x z : BitString n) :
    (walshMatrix x z)ᵀ = (-1 : ℂ) ^ natDot x z • walshMatrix x z := by
  rw [walshMatrix, Matrix.transpose_reindex, walshOp_transpose]
  rfl

/-- Complex conjugation law `Ŵ(x, z)* = (-1)^(x · z) Ŵ(x, z)` (`main.tex:719-722`). -/
theorem walshOp_conj {n : ℕ} (x z : BitString n) :
    (walshOp x z).map star = (-1 : ℂ) ^ natDot x z • walshOp x z := by
  have h := (walshOp_isHermitian x z).eq
  have hconj : (walshOp x z).map star = ((walshOp x z)ᴴ)ᵀ := by
    ext p q
    simp [conjTranspose_apply]
  rw [hconj, h, walshOp_transpose]

theorem walshMatrix_conj {n : ℕ} (x z : BitString n) :
    (walshMatrix x z).map star = (-1 : ℂ) ^ natDot x z • walshMatrix x z := by
  have h := (walshMatrix_isHermitian x z).eq
  have hconj : (walshMatrix x z).map star = ((walshMatrix x z)ᴴ)ᵀ := by
    ext i j
    simp [conjTranspose_apply]
  rw [hconj, h, walshMatrix_transpose]

/-! ### Trace orthogonality, injectivity, and Pauli basis decomposition -/

theorem trace_walshOp_mul {n : ℕ} (x z x' z' : BitString n) :
    (walshOp x z * walshOp x' z').trace =
      if (x, z) = (x', z') then (2 ^ n : ℂ) else 0 := by
  by_cases h : (x, z) = (x', z')
  · cases h
    rw [ite_eq_left rfl, walshOp_mul_self, Matrix.trace_one, BitString.card]
    simp
  · rw [ite_eq_right h]
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, walshOp_apply]
    have hterm :
        ∀ p : BitString n,
          ∑ q : BitString n,
              (if q = p + x then Complex.I ^ natDot x z * (signVal (z ⬝ᵥ q) : ℂ) else 0) *
              (if p = q + x' then Complex.I ^ natDot x' z' * (signVal (z' ⬝ᵥ p) : ℂ) else 0) =
            if x = x' then
              Complex.I ^ natDot x z * Complex.I ^ natDot x' z' *
                (signVal (z ⬝ᵥ x) : ℂ) * ((signVal (z ⬝ᵥ p) * signVal (z' ⬝ᵥ p) : ℝ) : ℂ)
            else 0 := by
      intro p
      rw [Finset.sum_eq_single (p + x)
        (fun q _ hq ↦ by rw [ite_eq_right hq, zero_mul])
        (by simp)]
      rw [ite_eq_left rfl]
      by_cases hx : x = x'
      · subst hx
        have hp : p = p + x + x := by simp
        rw [ite_eq_left hp, ite_eq_left rfl]
        have hdot : (signVal (z ⬝ᵥ (p + x)) : ℂ) =
            (signVal (z ⬝ᵥ p) : ℂ) * (signVal (z ⬝ᵥ x) : ℂ) := by
          rw [dotProduct_add]
          exact_mod_cast signVal_xor _ _
        rw [hdot]
        push_cast
        ring
      · have hne : p ≠ p + x + x' := by
          intro heq
          apply hx
          have h1 := congr_arg (fun w ↦ p + w) heq
          simp only [BitString.add_self, ← add_assoc] at h1
          have h2 := congr_arg (fun w ↦ w + x') h1
          simpa [add_assoc, BitString.add_self] using h2.symm
        rw [ite_eq_right hne, ite_eq_right hx, mul_zero]
    simp_rw [hterm]
    by_cases hx : x = x'
    · subst hx
      have hz : z ≠ z' := fun hz' ↦ h (Prod.ext rfl hz')
      simp only [↓reduceIte, ← Finset.mul_sum]
      have hsum :
          ∑ p : BitString n, ((signVal (z ⬝ᵥ p) * signVal (z' ⬝ᵥ p) : ℝ) : ℂ) = 0 := by
        have hreal := sum_signVal_dotProduct_mul_signVal_dotProduct z z'
        rw [ite_eq_right hz] at hreal
        exact_mod_cast hreal
      rw [hsum, mul_zero]
    · simp [hx]

theorem trace_walshMatrix_mul {n : ℕ} (x z x' z' : BitString n) :
    (walshMatrix x z * walshMatrix x' z').trace =
      if (x, z) = (x', z') then (2 ^ n : ℂ) else 0 := by
  rw [walshMatrix, walshMatrix, Matrix.reindex_apply, Matrix.reindex_apply,
    Matrix.submatrix_mul_equiv, Matrix.trace, ← Equiv.sum_comp (BitString.equivFin n)]
  simpa [Matrix.trace, Matrix.diag_apply, Matrix.submatrix_apply] using
    trace_walshOp_mul x z x' z'

/-- The Walsh map `(x, z) ↦ Ŵ(x, z)` is injective (`main.tex:152`). -/
theorem walshOp_injective {n : ℕ} :
    Function.Injective (fun p : BitString n × BitString n ↦ walshOp p.1 p.2) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ heq
  dsimp only at heq
  by_contra hne
  have h1 := trace_walshOp_mul x z x' z'
  rw [ite_eq_right hne, ← heq, walshOp_mul_self, Matrix.trace_one, BitString.card] at h1
  norm_cast at h1
  exact (Nat.two_pow_pos n).ne' h1

/-- The `2^n × 2^n` matrix Walsh map `(x, z) ↦ Ŵ(x, z)` is injective (`main.tex:152`). -/
theorem walshMatrix_injective {n : ℕ} :
    Function.Injective (fun p : BitString n × BitString n ↦ walshMatrix p.1 p.2) := by
  rintro ⟨x, z⟩ ⟨x', z'⟩ heq
  apply walshOp_injective
  exact (Matrix.reindex (BitString.equivFin n) (BitString.equivFin n)).injective heq

/-- Componentwise injectivity of `walshMatrix`: `Ŵ(x, z) = Ŵ(x', z')` implies `x = x'`
and `z = z'`. -/
theorem walshMatrix_inj {n : ℕ} {x z x' z' : BitString n}
    (heq : walshMatrix x z = walshMatrix x' z') : x = x' ∧ z = z' := by
  have h := @walshMatrix_injective n (x, z) (x', z') heq
  exact Prod.mk.inj h

/-- Pauli decomposition coefficient `β_{x, z}(B) = Tr(B Ŵ(x, z))` (`\label{eq: decomp_coef}`,
`main.tex:579`). -/
noncomputable def pauliCoeff {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x z : BitString n) : ℂ :=
  (B * walshMatrix x z).trace

/-- Explicit bit-string sum formula for `β_{x, z}(B)` (`\label{eq: decomp_coef}`,
`main.tex:591`):
`β_{x, z}(B) = ∑ p ∈ 𝔹^n, i^(x · z) (-1)^(z · p) B_{p, p ⊕ x}`. -/
theorem pauliCoeff_eq_sum {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x z : BitString n) :
    pauliCoeff B x z =
      ∑ p : BitString n,
        Complex.I ^ natDot x z * (-1 : ℂ) ^ natDot z p *
          B (BitString.equivFin n p) (BitString.equivFin n (p + x)) := by
  rw [pauliCoeff, Matrix.trace]
  rw [← Equiv.sum_comp (BitString.equivFin n)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, ← Equiv.sum_comp (BitString.equivFin n)]
  have hsingle :
      ∑ q : BitString n,
          B (BitString.equivFin n p) (BitString.equivFin n q) *
            walshMatrix x z (BitString.equivFin n q) (BitString.equivFin n p) =
        B (BitString.equivFin n p) (BitString.equivFin n (p + x)) *
          walshMatrix x z (BitString.equivFin n (p + x)) (BitString.equivFin n p) := by
    refine Finset.sum_eq_single (p + x) (fun q _ hq ↦ ?_) (by simp)
    rw [walshMatrix_apply, binEncode_equivFin, binEncode_equivFin, walshOp_apply]
    have hne : p ≠ q + x := by
      intro heq
      apply hq
      have h1 := congr_arg (fun w ↦ w + x) heq
      simpa [add_assoc, BitString.add_self] using h1.symm
    rw [ite_eq_right hne, mul_zero]
  rw [hsingle, walshMatrix_apply, binEncode_equivFin, binEncode_equivFin, walshOp_apply]
  have hp : p = p + x + x := by simp
  rw [ite_eq_left hp, ← neg_one_pow_natDot_eq_signVal]
  ring

/-- Pauli basis decomposition of an arbitrary `2^n × 2^n` complex matrix
(`\label{eq: decomposition}`, `main.tex:154`):
`B = (1 / 2^n) ∑_{x, z} β_{x, z}(B) Ŵ(x, z)`. -/
theorem pauli_decomposition {n : ℕ} (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    B = ((2 ^ n : ℂ)⁻¹) •
      ∑ x : BitString n, ∑ z : BitString n, pauliCoeff B x z • walshMatrix x z := by
  ext i j
  set a : BitString n := binEncode n i
  set b : BitString n := binEncode n j
  have hi : BitString.equivFin n a = i := equivFin_binEncode i
  have hj : BitString.equivFin n b = j := equivFin_binEncode j
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  simp_rw [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, walshMatrix_apply,
    pauliCoeff_eq_sum]
  change B i j = ((2 ^ n : ℂ)⁻¹) *
    ∑ x : BitString n, ∑ z : BitString n,
      (∑ p : BitString n,
        Complex.I ^ natDot x z * (-1 : ℂ) ^ natDot z p *
          B (BitString.equivFin n p) (BitString.equivFin n (p + x))) *
        walshOp x z a b
  have hinner :
      ∀ x : BitString n,
        ∑ z : BitString n,
          (∑ p : BitString n,
            Complex.I ^ natDot x z * (-1 : ℂ) ^ natDot z p *
              B (BitString.equivFin n p) (BitString.equivFin n (p + x))) *
            walshOp x z a b =
        if x = a + b then (2 ^ n : ℂ) * B i j else 0 := by
    intro x
    by_cases hx : x = a + b
    · subst hx
      rw [ite_eq_left rfl]
      have hb : b = a + (a + b) := by simp
      simp_rw [walshOp_apply, ite_eq_left hb, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hp_term :
          ∀ p : BitString n,
            ∑ z : BitString n,
              Complex.I ^ natDot (a + b) z * (-1 : ℂ) ^ natDot z p *
                B (BitString.equivFin n p) (BitString.equivFin n (p + (a + b))) *
                (Complex.I ^ natDot (a + b) z * (signVal (z ⬝ᵥ b) : ℂ)) =
              if p = a then (2 ^ n : ℂ) * B i j else 0 := by
        intro p
        have hfact :
            ∀ z : BitString n,
              Complex.I ^ natDot (a + b) z * (-1 : ℂ) ^ natDot z p *
                B (BitString.equivFin n p) (BitString.equivFin n (p + (a + b))) *
                (Complex.I ^ natDot (a + b) z * (signVal (z ⬝ᵥ b) : ℂ)) =
              B (BitString.equivFin n p) (BitString.equivFin n (p + (a + b))) *
                ((signVal (p ⬝ᵥ z) * signVal (a ⬝ᵥ z) : ℝ) : ℂ) := by
          intro z
          have hI2 :
              Complex.I ^ natDot (a + b) z * Complex.I ^ natDot (a + b) z =
                (signVal ((a + b) ⬝ᵥ z) : ℂ) := by
            rw [← pow_add, ← two_mul, pow_mul, Complex.I_sq,
              neg_one_pow_natDot_eq_signVal]
          have hsign :
              (signVal ((a + b) ⬝ᵥ z) : ℂ) * (signVal (z ⬝ᵥ b) : ℂ) =
                (signVal (a ⬝ᵥ z) : ℂ) := by
            rw [add_dotProduct, dotProduct_comm z b]
            have hreal : signVal (a ⬝ᵥ z ^^ b ⬝ᵥ z) * signVal (b ⬝ᵥ z) =
                signVal (a ⬝ᵥ z) := by
              rw [signVal_xor, mul_assoc, signVal_mul_self, mul_one]
            exact_mod_cast hreal
          have hneg : (-1 : ℂ) ^ natDot z p = (signVal (p ⬝ᵥ z) : ℂ) := by
            rw [neg_one_pow_natDot_eq_signVal, dotProduct_comm]
          calc
            Complex.I ^ natDot (a + b) z * (-1 : ℂ) ^ natDot z p *
                B (BitString.equivFin n p) (BitString.equivFin n (p + (a + b))) *
                (Complex.I ^ natDot (a + b) z * (signVal (z ⬝ᵥ b) : ℂ))
              = B (BitString.equivFin n p) (BitString.equivFin n (p + (a + b))) *
                  ((-1 : ℂ) ^ natDot z p *
                    ((Complex.I ^ natDot (a + b) z * Complex.I ^ natDot (a + b) z) *
                      (signVal (z ⬝ᵥ b) : ℂ))) := by ring
            _ = B (BitString.equivFin n p) (BitString.equivFin n (p + (a + b))) *
                  ((signVal (p ⬝ᵥ z) : ℂ) * (signVal (a ⬝ᵥ z) : ℂ)) := by
                rw [hneg, hI2, hsign]
            _ = B (BitString.equivFin n p) (BitString.equivFin n (p + (a + b))) *
                  ((signVal (p ⬝ᵥ z) * signVal (a ⬝ᵥ z) : ℝ) : ℂ) := by
                push_cast; rfl
        simp_rw [hfact, ← Finset.mul_sum]
        have horth :
            ∑ z : BitString n, ((signVal (p ⬝ᵥ z) * signVal (a ⬝ᵥ z) : ℝ) : ℂ) =
              if p = a then (2 ^ n : ℂ) else 0 := by
          have hreal := sum_signVal_dotProduct_mul_signVal_dotProduct p a
          simp only [Fintype.card_fin] at hreal
          split_ifs with hpa
          · rw [ite_eq_left hpa] at hreal
            exact_mod_cast hreal
          · rw [ite_eq_right hpa] at hreal
            exact_mod_cast hreal
        rw [horth]
        split_ifs with hpa
        · subst hpa
          have hab : a + (a + b) = b := by simp
          rw [hab, hi, hj, mul_comm]
        · rw [mul_zero]
      simp_rw [hp_term]
      simp
    · rw [ite_eq_right hx]
      have hne : b ≠ a + x := by
        intro heq
        apply hx
        have h1 := congr_arg (fun w ↦ a + w) heq
        simpa [← add_assoc, BitString.add_self] using h1.symm
      simp [walshOp_apply, hne]
  simp_rw [hinner]
  rw [Finset.sum_ite_eq' Finset.univ (a + b), ite_eq_left (Finset.mem_univ _)]
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Uniqueness of Pauli decomposition coefficients (`main.tex:154-156`). -/
theorem pauliCoeff_unique {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (β : BitString n → BitString n → ℂ)
    (hB : B = ((2 ^ n : ℂ)⁻¹) •
      ∑ x : BitString n, ∑ z : BitString n, β x z • walshMatrix x z)
    (x₀ z₀ : BitString n) :
    β x₀ z₀ = pauliCoeff B x₀ z₀ := by
  rw [pauliCoeff, hB, Matrix.smul_mul, Matrix.trace_smul, Matrix.sum_mul,
    Matrix.trace_sum]
  simp_rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    trace_walshMatrix_mul, smul_eq_mul]
  have hsum :
      ∑ x : BitString n, ∑ z : BitString n,
          β x z * (if (x, z) = (x₀, z₀) then (2 ^ n : ℂ) else 0) =
        β x₀ z₀ * (2 ^ n : ℂ) := by
    rw [Finset.sum_eq_single x₀
      (fun x _ hx ↦ Finset.sum_eq_zero fun z _ ↦ by
        have hne : (x, z) ≠ (x₀, z₀) := fun h ↦ hx (congr_arg Prod.fst h)
        rw [ite_eq_right hne, mul_zero])
      (by simp)]
    rw [Finset.sum_eq_single z₀
      (fun z _ hz ↦ by
        have hne : (x₀, z) ≠ (x₀, z₀) := fun h ↦ hz (congr_arg Prod.snd h)
        rw [ite_eq_right hne, mul_zero])
      (by simp)]
    rw [ite_eq_left rfl]
  rw [hsum]
  have h2 : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
  rw [mul_left_comm, inv_mul_cancel₀ h2, mul_one]

/-! ### Linearity, transpose, reality, and symmetry of Pauli coefficients -/

theorem pauliCoeff_add {n : ℕ}
    (A B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x z : BitString n) :
    pauliCoeff (A + B) x z = pauliCoeff A x z + pauliCoeff B x z := by
  simp [pauliCoeff, Matrix.add_mul, Matrix.trace_add]

theorem pauliCoeff_smul {n : ℕ}
    (c : ℂ) (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x z : BitString n) :
    pauliCoeff (c • B) x z = c * pauliCoeff B x z := by
  simp [pauliCoeff, Matrix.trace_smul]

theorem pauliCoeff_zero {n : ℕ} (x z : BitString n) :
    pauliCoeff (0 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) x z = 0 := by
  simp [pauliCoeff]

/-- Transpose rule `β_{x, z}(B^T) = (-1)^(x · z) β_{x, z}(B)` (`main.tex:555`, `755-762`). -/
theorem pauliCoeff_transpose {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x z : BitString n) :
    pauliCoeff Bᵀ x z = (-1 : ℂ) ^ natDot x z * pauliCoeff B x z := by
  calc
    pauliCoeff Bᵀ x z = (Bᵀ * walshMatrix x z).trace := rfl
    _ = ((Bᵀ * walshMatrix x z)ᵀ).trace := (Matrix.trace_transpose _).symm
    _ = ((walshMatrix x z)ᵀ * B).trace := by rw [Matrix.transpose_mul, Matrix.transpose_transpose]
    _ = (B * (walshMatrix x z)ᵀ).trace := Matrix.trace_mul_comm _ _
    _ = (B * ((-1 : ℂ) ^ natDot x z • walshMatrix x z)).trace := by rw [walshMatrix_transpose]
    _ = (-1 : ℂ) ^ natDot x z * pauliCoeff B x z := by
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, pauliCoeff]

/-- Conjugate-transpose rule `β_{x, z}(B†) = (β_{x, z}(B))*` (`main.tex:802-805`). -/
theorem pauliCoeff_conjTranspose {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (x z : BitString n) :
    pauliCoeff Bᴴ x z = star (pauliCoeff B x z) := by
  calc
    pauliCoeff Bᴴ x z = (Bᴴ * walshMatrix x z).trace := rfl
    _ = (Bᴴ * (walshMatrix x z)ᴴ).trace := by rw [(walshMatrix_isHermitian x z).eq]
    _ = ((walshMatrix x z * B)ᴴ).trace := by rw [Matrix.conjTranspose_mul]
    _ = star ((walshMatrix x z * B).trace) := Matrix.trace_conjTranspose _
    _ = star ((B * walshMatrix x z).trace) := by rw [Matrix.trace_mul_comm]

/-- Reality condition (`\label{eq: real_condition}`, `main.tex:728`):
for a real matrix `B` (embedded into `ℂ`), `β_{x, z}(B) = (β_{x, z}(B))* (-1)^(x · z)`. -/
theorem pauliCoeff_real_conj {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) (x z : BitString n) :
    pauliCoeff (B.map Complex.ofReal) x z =
      star (pauliCoeff (B.map Complex.ofReal) x z) * (-1 : ℂ) ^ natDot x z := by
  have hreal : (B.map Complex.ofReal)ᴴ = (B.map Complex.ofReal)ᵀ := by
    ext i j
    simp [conjTranspose_apply, transpose_apply]
  have h1 := pauliCoeff_conjTranspose (B.map Complex.ofReal) x z
  rw [hreal, pauliCoeff_transpose] at h1
  have hsq : (-1 : ℂ) ^ natDot x z * (-1 : ℂ) ^ natDot x z = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    pauliCoeff (B.map Complex.ofReal) x z
      = (1 : ℂ) * pauliCoeff (B.map Complex.ofReal) x z := (one_mul _).symm
    _ = ((-1 : ℂ) ^ natDot x z * (-1 : ℂ) ^ natDot x z) *
          pauliCoeff (B.map Complex.ofReal) x z := by rw [hsq]
    _ = ((-1 : ℂ) ^ natDot x z * pauliCoeff (B.map Complex.ofReal) x z) *
          (-1 : ℂ) ^ natDot x z := by ring
    _ = star (pauliCoeff (B.map Complex.ofReal) x z) * (-1 : ℂ) ^ natDot x z := by rw [h1]

/-- For a real matrix, `Im(β_{x, z}) = 0` when `x · z` is even (`main.tex:731`, `815`). -/
theorem pauliCoeff_real_im_eq_zero_of_even {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) {x z : BitString n}
    (heven : Even (natDot x z)) :
    (pauliCoeff (B.map Complex.ofReal) x z).im = 0 := by
  have h := pauliCoeff_real_conj B x z
  rw [Even.neg_one_pow heven, mul_one, Complex.star_def] at h
  have him := congr_arg Complex.im h
  simp only [Complex.conj_im] at him
  linarith

/-- For a real matrix, `Re(β_{x, z}) = 0` when `x · z` is odd (`main.tex:731`, `816`). -/
theorem pauliCoeff_real_re_eq_zero_of_odd {n : ℕ}
    (B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℝ) {x z : BitString n}
    (hodd : Odd (natDot x z)) :
    (pauliCoeff (B.map Complex.ofReal) x z).re = 0 := by
  have h := pauliCoeff_real_conj B x z
  rw [Odd.neg_one_pow hodd, mul_neg_one, Complex.star_def] at h
  have hre := congr_arg Complex.re h
  simp only [Complex.neg_re, Complex.conj_re] at hre
  linarith

/-- For any symmetric matrix `B = B^T`, `β_{x, z}(B) = 0` whenever `x · z` is odd
(`\label{eq: dag_condition}`, `main.tex:759-766`). -/
theorem pauliCoeff_eq_zero_of_isSymm_of_odd {n : ℕ}
    {B : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ} (hsymm : B.IsSymm)
    {x z : BitString n} (hodd : Odd (natDot x z)) :
    pauliCoeff B x z = 0 := by
  have h := pauliCoeff_transpose B x z
  rw [hsymm.eq, Odd.neg_one_pow hodd, neg_one_mul] at h
  have h2 : (2 : ℂ) * pauliCoeff B x z = 0 := by linear_combination h
  exact (mul_eq_zero.mp h2).resolve_left (by norm_num)

end Papers.arxiv_2310_00121
