module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. V. Razumov, "On Poincar\'e-Birkhoff-Witt
   basis of quantum general linear superalgebra", arXiv:2301.08574 (v1),
   https://arxiv.org/abs/2301.08574. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LieSuperalgebra.Basic
public import Mathlib.Analysis.Complex.Exponential
public import TauCeti.Algebra.Lie.GeneralLinear.DiagonalCartan
public import TauCeti.QuantumGroups.QuantumInteger.Basic

import Mathlib.Tactic

/-!
# Deformation Parameter, Superspace `ℂ_{M|N}`, and Lie Superalgebra `gl_{M|N}`

This module formalizes Section 1 and the first part of Section 2 of A. V. Razumov,
*"On Poincaré-Birkhoff-Witt basis of quantum general linear superalgebra"* (`arXiv:2301.08574v1`):
complex powers `q^ν`, symmetric `q`-numbers `[ν]_q`, index parities `[i]` and signs `d_i`, the
`ZMod 2`-graded superspace `ℂ_{M|N}`, the matrix Lie superalgebra `gl_{M|N}`, and its diagonal
Cartan subalgebra `k` with dual basis `(Ξ_i)` and roots `Ξ_i - Ξ_j`.

## Main declarations

- `qPow`, `qNum`, `qParam`: complex deformation parameter `q = exp(ħ)`, `q`-numbers `[ν]_q`, and
  graded parameters `q_i = q^{d_i}`.
- `parityIdx`, `dIdx`: `ZMod 2`-parity `[i]` and sign `d_i = (-1)^{[i]}` on `Fin (M + N)`
  (0-based indices `0, ..., M + N - 1` corresponding to 1-based `1, ..., M + N`).
- `superspaceGrading`, `glMNGrading`, `glMN`: the superspace `ℂ_{M|N}` and matrix Lie
  superalgebra `gl_{M|N}` built on `Superalgebra.prodGrading` and `LieSuperalgebra.ofGradedAlgebra`.
- `Cartan`, `cartanUnit`, `dualBasis`, `rootVec`: diagonal Cartan subalgebra
  `k = TauCeti.diagonalCartan ℂ (Fin (M + N))`, dual basis `(Ξ_i)`, and root vectors `Ξ_i - Ξ_j`.

## Source correspondence

- `arXiv.tex`, Section 1 (lines 83–91) and Section 2 (`\label{s:2}`,
  lines 92–119).

## Formalization Notes

- None in this module.
-/

@[expose] public section

namespace Papers.arxiv_2301_08574

/-! ### Section 1: Deformation parameter and symmetric `q`-numbers -/

/-- Complex power `q^ν = exp(ħ * ν)` associated to `ħ : ℂ` (`q = exp ħ`). -/
noncomputable def qPow (ħ ν : ℂ) : ℂ := Complex.exp (ħ * ν)

/-- Definitional unfolding of `qPow`. -/
theorem qPow_def (ħ ν : ℂ) : qPow ħ ν = Complex.exp (ħ * ν) := rfl

/-- `q^0 = 1`. -/
@[simp] theorem qPow_zero (ħ : ℂ) : qPow ħ 0 = 1 := by simp [qPow]

/-- `q^1 = exp ħ`. -/
@[simp] theorem qPow_one (ħ : ℂ) : qPow ħ 1 = Complex.exp ħ := by simp [qPow]

/-- `q^(-1) = (exp ħ)⁻¹`. -/
theorem qPow_neg_one (ħ : ℂ) : qPow ħ (-1) = (Complex.exp ħ)⁻¹ := by
  simp [qPow, Complex.exp_neg]

/-- Every power `q^ν` is nonzero. -/
theorem qPow_ne_zero (ħ ν : ℂ) : qPow ħ ν ≠ 0 := Complex.exp_ne_zero _

/-- Additive exponent law `q^(μ + ν) = q^μ * q^ν`. -/
theorem qPow_add (ħ μ ν : ℂ) : qPow ħ (μ + ν) = qPow ħ μ * qPow ħ ν := by
  simp only [qPow, mul_add, Complex.exp_add]

/-- Negated exponent law `q^(-ν) = (q^ν)⁻¹`. -/
@[simp] theorem qPow_neg (ħ ν : ℂ) : qPow ħ (-ν) = (qPow ħ ν)⁻¹ := by
  simp [qPow, Complex.exp_neg]

/-- Subtractive exponent law `q^(μ - ν) = q^μ * (q^ν)⁻¹`. -/
theorem qPow_sub (ħ μ ν : ℂ) : qPow ħ (μ - ν) = qPow ħ μ * (qPow ħ ν)⁻¹ := by
  rw [sub_eq_add_neg, qPow_add, qPow_neg]

/-- Integer exponents agree with integer powers of `exp ħ`. -/
@[simp] theorem qPow_intCast (ħ : ℂ) (r : ℤ) : qPow ħ (r : ℤ) = (Complex.exp ħ) ^ r := by
  simpa [qPow, mul_comm] using (Complex.exp_int_mul ħ r)

/-- Natural exponents agree with natural powers of `exp ħ`. -/
@[simp] theorem qPow_natCast (ħ : ℂ) (n : ℕ) : qPow ħ (n : ℕ) = (Complex.exp ħ) ^ n := by
  simpa using qPow_intCast ħ n

/-- A parameter `q = exp ħ` is generic iff no positive natural power equals `1`. -/
theorem isGenericQuantumParameter_exp_iff (ħ : ℂ) :
    TauCeti.IsGenericQuantumParameter (Complex.exp ħ) ↔
      ∀ n : ℕ, 0 < n → Complex.exp ħ ^ n ≠ 1 :=
  TauCeti.isGenericQuantumParameter_iff.trans (and_iff_right (Complex.exp_ne_zero ħ))

/-- Symmetric `q`-number `[ν]_q = (q^ν - q^{-ν}) / (q - q^{-1})`. -/
noncomputable def qNum (ħ ν : ℂ) : ℂ :=
  (qPow ħ ν - qPow ħ (-ν)) / (qPow ħ 1 - qPow ħ (-1))

/-- Definitional unfolding of `qNum`. -/
theorem qNum_def (ħ ν : ℂ) :
    qNum ħ ν = (qPow ħ ν - qPow ħ (-ν)) / (qPow ħ 1 - qPow ħ (-1)) := rfl

/-- `[0]_q = 0`. -/
@[simp] theorem qNum_zero (ħ : ℂ) : qNum ħ 0 = 0 := by simp [qNum]

/-- For integer arguments `r : ℤ`, `qNum ħ r` coincides with `TauCeti.quantumInteger`. -/
theorem qNum_intCast (ħ : ℂ) (r : ℤ) :
    qNum ħ (r : ℤ) = TauCeti.quantumInteger (Complex.exp ħ) r := by
  simp [qNum, TauCeti.quantumInteger_def]

/-- Denominator `q - q⁻¹` is nonzero whenever `q = exp ħ` is not a root of unity. -/
theorem qPow_sub_inv_ne_zero {ħ : ℂ}
    (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) :
    qPow ħ 1 - qPow ħ (-1) ≠ 0 := by
  simpa using hq.sub_inv_ne_zero

/-- `[1]_q = 1` when `q = exp ħ` is generic. -/
@[simp] theorem qNum_one {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) :
    qNum ħ 1 = 1 := by
  simpa using (qNum_intCast ħ 1).trans (TauCeti.quantumInteger_one hq.sub_inv_ne_zero)

/-- `[2]_q = q + q⁻¹` when `q = exp ħ` is generic. -/
theorem qNum_two {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) :
    qNum ħ 2 = qPow ħ 1 + qPow ħ (-1) := by
  rw [qNum, show (2 : ℂ) = ((2 : ℤ) : ℂ) by norm_num, qPow_intCast,
    show (-((2 : ℤ) : ℂ)) = ((-2 : ℤ) : ℂ) by norm_num, qPow_intCast, qPow_one, qPow_neg_one]
  have hden := hq.sub_inv_ne_zero
  rw [div_eq_iff hden]
  have h2 : (Complex.exp ħ) ^ (2 : ℤ) = Complex.exp ħ * Complex.exp ħ := by
    rw [zpow_two]
  have hn2 : (Complex.exp ħ) ^ (-2 : ℤ) = (Complex.exp ħ)⁻¹ * (Complex.exp ħ)⁻¹ := by
    rw [zpow_neg, zpow_two, mul_inv]
  rw [h2, hn2]
  ring

/-- `[2]_q ≠ 0` when `q = exp ħ` is generic. -/
theorem qNum_two_ne_zero {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ)) :
    qNum ħ 2 ≠ 0 := by
  rw [qNum_two hq, qPow_one, qPow_neg_one]
  intro h
  have hne : Complex.exp ħ ≠ 0 := Complex.exp_ne_zero ħ
  have hsq : Complex.exp ħ ^ 2 = -1 := by
    have hmul := congrArg (· * Complex.exp ħ) h
    rw [add_mul, inv_mul_cancel₀ hne, zero_mul] at hmul
    linear_combination hmul
  have h4 : Complex.exp ħ ^ 4 = 1 := by
    calc
      Complex.exp ħ ^ 4 = (Complex.exp ħ ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hsq]
      _ = 1 := by norm_num
  exact hq.pow_ne_one (n := 4) (by norm_num) h4

/-! ### Section 2: Superspace `ℂ_{M|N}` and Lie superalgebra `gl_{M|N}` -/

/-- Parity `[i] ∈ ZMod 2` of index `i : Fin (M + N)`: `0` for `i < M` and `1` for `M ≤ i`. -/
def parityIdx (M : ℕ) {N : ℕ} (i : Fin (M + N)) : ZMod 2 :=
  if i.val < M then 0 else 1

/-- Definitional unfolding of `parityIdx`. -/
theorem parityIdx_def (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    parityIdx M i = if i.val < M then 0 else 1 := rfl

@[simp] theorem parityIdx_of_lt {M N : ℕ} {i : Fin (M + N)} (h : i.val < M) :
    parityIdx M i = 0 := by simp [parityIdx, h]

@[simp] theorem parityIdx_of_le {M N : ℕ} {i : Fin (M + N)} (h : M ≤ i.val) :
    parityIdx M i = 1 := by simp [parityIdx, Nat.not_lt.mpr h]

@[simp] theorem parityIdx_add_self (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    parityIdx M i + parityIdx M i = 0 := by
  by_cases h : i.val < M
  · rw [parityIdx_of_lt h, add_zero]
  · rw [parityIdx_of_le (Nat.not_lt.mp h)]
    decide

/-- Sign `d_i = (-1)^{[i]} ∈ ℤ` on `Fin (M + N)`. -/
def dIdx (M : ℕ) {N : ℕ} (i : Fin (M + N)) : ℤ :=
  if i.val < M then 1 else -1

/-- Definitional unfolding of `dIdx`. -/
theorem dIdx_def (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    dIdx M i = if i.val < M then 1 else -1 := rfl

@[simp] theorem dIdx_of_lt {M N : ℕ} {i : Fin (M + N)} (h : i.val < M) :
    dIdx M i = 1 := by simp [dIdx, h]

@[simp] theorem dIdx_of_le {M N : ℕ} {i : Fin (M + N)} (h : M ≤ i.val) :
    dIdx M i = -1 := by simp [dIdx, Nat.not_lt.mpr h]

/-- `d_i ≠ 0`. -/
theorem dIdx_ne_zero (M : ℕ) {N : ℕ} (i : Fin (M + N)) : dIdx M i ≠ 0 := by
  by_cases h : i.val < M <;> simp [dIdx, h]

/-- `(d_i : ℂ) ≠ 0`. -/
theorem dIdx_cast_ne_zero (M : ℕ) {N : ℕ} (i : Fin (M + N)) : (dIdx M i : ℂ) ≠ 0 :=
  Int.cast_ne_zero.mpr (dIdx_ne_zero M i)

/-- `d_i^2 = 1`. -/
@[simp] theorem dIdx_mul_self (M : ℕ) {N : ℕ} (i : Fin (M + N)) : dIdx M i * dIdx M i = 1 := by
  by_cases h : i.val < M <;> simp [dIdx, h]

/-- `d_i` equals `((-1)^[i] : ℤ)`. -/
theorem dIdx_eq_koszulSign (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    dIdx M i = (Superalgebra.koszulSign 1 (parityIdx M i) : ℤ) := by
  by_cases h : i.val < M <;> simp [dIdx, parityIdx, h]

/-- Product `d_i * d_j = (-1)^{[i] + [j]}`. -/
theorem dIdx_mul_dIdx (M : ℕ) {N : ℕ} (i j : Fin (M + N)) :
    dIdx M i * dIdx M j = (Superalgebra.koszulSign 1 (parityIdx M i + parityIdx M j) : ℤ) := by
  by_cases hi : i.val < M <;> by_cases hj : j.val < M <;>
    simp [dIdx, parityIdx, hi, hj, Superalgebra.koszulSign_add_right]

/-- Graded parameter `q_i = q^{d_i}`. -/
noncomputable def qParam (ħ : ℂ) (M : ℕ) {N : ℕ} (i : Fin (M + N)) : ℂ :=
  qPow ħ (dIdx M i)

/-- Definitional unfolding of `qParam`. -/
theorem qParam_def (ħ : ℂ) (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    qParam ħ M i = qPow ħ (dIdx M i) := rfl

theorem qParam_of_lt {ħ : ℂ} {M N : ℕ} {i : Fin (M + N)} (h : i.val < M) :
    qParam ħ M i = qPow ħ 1 := by
  simp [qParam, h]

theorem qParam_of_le {ħ : ℂ} {M N : ℕ} {i : Fin (M + N)} (h : M ≤ i.val) :
    qParam ħ M i = qPow ħ (-1) := by
  simp [qParam, h]

theorem qParam_ne_zero (ħ : ℂ) (M : ℕ) {N : ℕ} (i : Fin (M + N)) : qParam ħ M i ≠ 0 :=
  qPow_ne_zero _ _

@[simp] theorem qParam_inv (ħ : ℂ) (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    (qParam ħ M i)⁻¹ = qPow ħ (-(dIdx M i : ℂ)) := by
  rw [qParam, qPow_neg]

/-- Equation `(\ref{kappaqi})`: `(q_i - q_i⁻¹) = d_i * (q - q⁻¹)`. -/
theorem qParam_sub_inv (ħ : ℂ) (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    qParam ħ M i - (qParam ħ M i)⁻¹ = (dIdx M i : ℂ) * (qPow ħ 1 - qPow ħ (-1)) := by
  by_cases h : i.val < M <;> simp [qParam, dIdx, h]

/-- Nonvanishing of `q_i - q_i⁻¹` at a generic parameter. -/
theorem qParam_sub_inv_ne_zero {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    qParam ħ M i - (qParam ħ M i)⁻¹ ≠ 0 := by
  rw [qParam_sub_inv]
  exact mul_ne_zero (dIdx_cast_ne_zero M i) (qPow_sub_inv_ne_zero hq)

/-- `q_i + q_i⁻¹ = [2]_q` when `q` is generic. -/
theorem qParam_add_inv {ħ : ℂ} (hq : TauCeti.IsGenericQuantumParameter (Complex.exp ħ))
    (M : ℕ) {N : ℕ} (i : Fin (M + N)) :
    qParam ħ M i + (qParam ħ M i)⁻¹ = qNum ħ 2 := by
  rw [qNum_two hq]
  by_cases h : i.val < M <;> simp [qParam, dIdx, h, add_comm]

/-- Canonical `ℂ`-linear equivalence splitting `ℂ_{M|N} = Fin (M + N) → ℂ` into even and odd
blocks `(Fin M → ℂ) × (Fin N → ℂ)`. -/
def splitSuperspaceEquiv (M N : ℕ) :
    (Fin (M + N) → ℂ) ≃ₗ[ℂ] (Fin M → ℂ) × (Fin N → ℂ) where
  toFun v := (fun i ↦ v (Fin.castAdd N i), fun j ↦ v (Fin.natAdd M j))
  invFun p k :=
    if h : k.val < M then p.1 ⟨k.val, h⟩
    else p.2 ⟨k.val - M, by omega⟩
  map_add' u v := by ext i <;> rfl
  map_smul' c v := by ext i <;> rfl
  left_inv v := by
    ext k
    by_cases h : k.val < M
    · simp [h, Fin.castAdd]
    · have hk : M + (k.val - M) = k.val := by omega
      simp [h, Fin.natAdd, hk]
  right_inv p := by
    ext i
    · simp [Fin.castAdd]
    · simp [Fin.natAdd]

@[simp] theorem splitSuperspaceEquiv_apply_fst (M N : ℕ) (v : Fin (M + N) → ℂ) (i : Fin M) :
    (splitSuperspaceEquiv M N v).1 i = v (Fin.castAdd N i) := rfl

@[simp] theorem splitSuperspaceEquiv_apply_snd (M N : ℕ) (v : Fin (M + N) → ℂ) (j : Fin N) :
    (splitSuperspaceEquiv M N v).2 j = v (Fin.natAdd M j) := rfl

@[simp] theorem splitSuperspaceEquiv_symm_apply (M N : ℕ)
    (p : (Fin M → ℂ) × (Fin N → ℂ)) (k : Fin (M + N)) :
    (splitSuperspaceEquiv M N).symm p k =
      if h : k.val < M then p.1 ⟨k.val, h⟩ else p.2 ⟨k.val - M, by omega⟩ := rfl

/-- Canonical `ZMod 2`-grading on `ℂ_{M|N} = Fin (M + N) → ℂ`. -/
def superspaceGrading (M N : ℕ) : ZMod 2 → Submodule ℂ (Fin (M + N) → ℂ) :=
  Superalgebra.comapGrading (Superalgebra.prodGrading ℂ (Fin M → ℂ) (Fin N → ℂ))
    (splitSuperspaceEquiv M N)

theorem superspaceGrading_def (M N : ℕ) (p : ZMod 2) :
    superspaceGrading M N p =
      Superalgebra.comapGrading (Superalgebra.prodGrading ℂ (Fin M → ℂ) (Fin N → ℂ))
        (splitSuperspaceEquiv M N) p := rfl

/-- Internal decomposition of `ℂ_{M|N}` into even and odd subspaces. -/
scoped instance instDecompositionSuperspaceGrading (M N : ℕ) :
    DirectSum.Decomposition (superspaceGrading M N) :=
  Superalgebra.instDecompositionComapGrading _ (splitSuperspaceEquiv M N)

/-- Standard basis vector `v_i` of `ℂ_{M|N}`. -/
def stdBasisVec (M N : ℕ) (i : Fin (M + N)) : Fin (M + N) → ℂ := Pi.single i 1

theorem stdBasisVec_def (M N : ℕ) (i : Fin (M + N)) : stdBasisVec M N i = Pi.single i 1 := rfl

/-- An element of `ℂ_{M|N}` is even iff its last `N` components vanish. -/
theorem mem_superspaceGrading_zero_iff (M N : ℕ) {v : Fin (M + N) → ℂ} :
    v ∈ superspaceGrading M N 0 ↔ ∀ j : Fin N, v (Fin.natAdd M j) = 0 := by
  simp [superspaceGrading, funext_iff]

/-- An element of `ℂ_{M|N}` is odd iff its first `M` components vanish. -/
theorem mem_superspaceGrading_one_iff (M N : ℕ) {v : Fin (M + N) → ℂ} :
    v ∈ superspaceGrading M N 1 ↔ ∀ i : Fin M, v (Fin.castAdd N i) = 0 := by
  simp [superspaceGrading, funext_iff]

/-- Standard basis vector `v_i` lies in parity `[i]`. -/
theorem stdBasisVec_mem_parityIdx (M N : ℕ) (i : Fin (M + N)) :
    stdBasisVec M N i ∈ superspaceGrading M N (parityIdx M i) := by
  by_cases h : i.val < M
  · rw [parityIdx_of_lt h, mem_superspaceGrading_zero_iff]
    intro j
    rw [stdBasisVec, Pi.single_apply]
    split_ifs with hEq
    · have hv := congrArg Fin.val hEq
      simp only [Fin.val_natAdd] at hv
      omega
    · rfl
  · rw [parityIdx_of_le (Nat.not_lt.mp h), mem_superspaceGrading_one_iff]
    intro j
    rw [stdBasisVec, Pi.single_apply]
    split_ifs with hEq
    · have hv := congrArg Fin.val hEq
      simp only [Fin.val_castAdd] at hv
      have hj := j.isLt
      omega
    · rfl

/-- Matrix unit `E_{ij}` in `gl_{M|N} = Matrix (Fin (M + N)) (Fin (M + N)) ℂ`. -/
def matUnit (M N : ℕ) (i j : Fin (M + N)) :
    Matrix (Fin (M + N)) (Fin (M + N)) ℂ :=
  Matrix.single i j 1

theorem matUnit_def (M N : ℕ) (i j : Fin (M + N)) :
    matUnit M N i j = Matrix.single i j 1 := rfl

@[simp] theorem matUnit_apply (M N : ℕ) (i j a b : Fin (M + N)) :
    matUnit M N i j a b = if i = a ∧ j = b then 1 else 0 := by
  simp [matUnit, Matrix.single_apply]

/-- Action of `E_{ij}` on `v_k`: `E_{ij} v_k = δ_{jk} v_i`. -/
theorem matUnit_mulVec_stdBasisVec (M N : ℕ) (i j k : Fin (M + N)) :
    Matrix.mulVec (matUnit M N i j) (stdBasisVec M N k) =
      if j = k then stdBasisVec M N i else 0 := by
  ext r
  simp only [matUnit, stdBasisVec, Matrix.mulVec, dotProduct, Matrix.single_apply,
    Pi.single_apply]
  split_ifs with hjk
  · subst hjk
    simp [Finset.sum_ite_eq, eq_comm, Pi.single_apply]
  · simp [hjk]

/-- Product law `E_{ij} E_{kl} = δ_{jk} E_{il}`. -/
theorem matUnit_mul (M N : ℕ) (i j k l : Fin (M + N)) :
    matUnit M N i j * matUnit M N k l =
      if j = k then matUnit M N i l else 0 := by
  split_ifs with h
  · subst h
    simp [matUnit, Matrix.single_mul_single_same]
  · ext a b
    simp only [matUnit, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    split_ifs with h1 h2
    · exact absurd (h1.2.trans h2.1.symm) h
    all_goals simp

/-- The matrix Lie superalgebra `gl_{M|N} = End_ℂ(ℂ_{M|N}) ≃ M_{M+N}(ℂ)`. -/
abbrev glMN (M N : ℕ) : Type :=
  Matrix (Fin (M + N)) (Fin (M + N)) ℂ

/-- Standard matrix-unit `ℂ`-basis `(E_{ij})` of `gl_{M|N}`. -/
noncomputable def matUnitBasis (M N : ℕ) :
    Module.Basis (Fin (M + N) × Fin (M + N)) ℂ (glMN M N) :=
  Matrix.stdBasis ℂ (Fin (M + N)) (Fin (M + N))

@[simp] theorem matUnitBasis_apply (M N : ℕ) (p : Fin (M + N) × Fin (M + N)) :
    matUnitBasis M N p = matUnit M N p.1 p.2 :=
  Matrix.stdBasis_eq_single (R := ℂ) p.1 p.2

/-- Canonical `ZMod 2`-grading on `Matrix (Fin (M + N)) (Fin (M + N)) ℂ` transported from
`Module.End ℂ (Fin (M + N) → ℂ)` via `Matrix.toLinAlgEquiv'`. -/
noncomputable def glMNGrading (M N : ℕ) :
    ZMod 2 → Submodule ℂ (Matrix (Fin (M + N)) (Fin (M + N)) ℂ) :=
  Superalgebra.comapGrading
    (TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
      (superspaceGrading M N) (superspaceGrading M N))
    Matrix.toLinAlgEquiv'.toLinearEquiv

theorem glMNGrading_def (M N : ℕ) (p : ZMod 2) :
    glMNGrading M N p =
      Superalgebra.comapGrading
        (TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
          (superspaceGrading M N) (superspaceGrading M N))
        Matrix.toLinAlgEquiv'.toLinearEquiv p := rfl

/-- Internal direct-sum decomposition of `gl_{M|N}`. -/
noncomputable scoped instance instDecompositionGlMNGrading (M N : ℕ) :
    DirectSum.Decomposition (glMNGrading M N) :=
  Superalgebra.instDecompositionComapGrading _ Matrix.toLinAlgEquiv'.toLinearEquiv

/-- Internal `ZMod 2`-graded `ℂ`-algebra structure on `gl_{M|N}`. -/
noncomputable scoped instance instGradedAlgebraGlMNGrading (M N : ℕ) :
    GradedAlgebra (glMNGrading M N) :=
  { instDecompositionGlMNGrading M N with
    one_mem := by
      change Matrix.toLinAlgEquiv' (1 : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ∈
        TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
          (superspaceGrading M N) (superspaceGrading M N) 0
      rw [map_one]
      exact SetLike.one_mem_graded _
    mul_mem := fun {p q A B} hA hB ↦ by
      change Matrix.toLinAlgEquiv' (A * B) ∈
        TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
          (superspaceGrading M N) (superspaceGrading M N) (p + q)
      rw [map_mul]
      exact SetLike.mul_mem_graded hA hB }

/-- Lie superalgebra structure on `gl_{M|N}` induced by `glMNGrading`. -/
noncomputable scoped instance instLieSuperalgebraGlMN (M N : ℕ) :
    LieSuperalgebra ℂ (glMNGrading M N) :=
  LieSuperalgebra.ofGradedAlgebra (glMNGrading M N)

/-- Membership in `glMNGrading M N p` in terms of basis parities. -/
theorem mem_glMNGrading_iff (M N : ℕ) {p : ZMod 2}
    {A : Matrix (Fin (M + N)) (Fin (M + N)) ℂ} :
    A ∈ glMNGrading M N p ↔
      ∀ i j, parityIdx M i + parityIdx M j ≠ p → A i j = 0 := by
  classical
  have hl : (A ∈ glMNGrading M N p) ↔
      TauCeti.LinearMap.IsHomogeneous (Matrix.toLinAlgEquiv' A)
        (superspaceGrading M N) (superspaceGrading M N) p := by
    change Matrix.toLinAlgEquiv' A ∈
      TauCeti.LinearMap.homogeneousSubmodule (R := ℂ) (S := ℂ)
        (superspaceGrading M N) (superspaceGrading M N) p ↔ _
    exact TauCeti.LinearMap.mem_homogeneousSubmodule
  rw [hl, TauCeti.LinearMap.isHomogeneous_def]
  constructor
  · intro hA i j hij
    have hv := hA (parityIdx M j) (stdBasisVec M N j) (stdBasisVec_mem_parityIdx M N j)
    have hmul : Matrix.toLinAlgEquiv' A (stdBasisVec M N j) = fun r ↦ A r j := by
      ext r
      simp [Matrix.toLinAlgEquiv'_apply, stdBasisVec, Matrix.mulVec, dotProduct, Pi.single_apply]
    rw [hmul] at hv
    have hne : parityIdx M i ≠ parityIdx M j + p := fun heq ↦ hij <| by
      rw [heq, add_comm (parityIdx M j) p, add_assoc, parityIdx_add_self, add_zero]
    rcases Superalgebra.eq_zero_or_eq_one (parityIdx M j + p) with hq | hq
    · rw [hq, mem_superspaceGrading_zero_iff] at hv
      have hiM : M ≤ i.val := Nat.not_lt.mp fun hlt ↦ hne (hq ▸ parityIdx_of_lt hlt)
      have hii : i = Fin.natAdd M ⟨i.val - M, by have := i.isLt; omega⟩ :=
        Fin.ext (by dsimp [Fin.natAdd]; omega)
      rw [hii]
      exact hv ⟨i.val - M, by have := i.isLt; omega⟩
    · rw [hq, mem_superspaceGrading_one_iff] at hv
      have hiM : i.val < M := by
        by_contra hlt
        exact hne (hq ▸ parityIdx_of_le (Nat.not_lt.mp hlt))
      have hii : i = Fin.castAdd N ⟨i.val, hiM⟩ := Fin.ext rfl
      rw [hii]
      exact hv ⟨i.val, hiM⟩
  · intro hA q v hv
    have hv' : ∀ r, parityIdx M r ≠ q → v r = 0 := fun r hr ↦ by
      rcases Superalgebra.eq_zero_or_eq_one q with hq | hq
      · subst hq
        have hrM : M ≤ r.val := Nat.not_lt.mp fun hlt ↦ hr (parityIdx_of_lt hlt)
        have hrr : r = Fin.natAdd M ⟨r.val - M, by have := r.isLt; omega⟩ :=
          Fin.ext (by dsimp [Fin.natAdd]; omega)
        rw [hrr]
        exact (mem_superspaceGrading_zero_iff M N).mp hv _
      · subst hq
        have hrM : r.val < M := by
          by_contra hlt
          exact hr (parityIdx_of_le (Nat.not_lt.mp hlt))
        have hrr : r = Fin.castAdd N ⟨r.val, hrM⟩ := Fin.ext rfl
        rw [hrr]
        exact (mem_superspaceGrading_one_iff M N).mp hv _
    have hres : ∀ r, parityIdx M r ≠ q + p → (Matrix.toLinAlgEquiv' A v) r = 0 := fun r hr ↦ by
      rw [Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : parityIdx M j = q
      · have hij : parityIdx M r + parityIdx M j ≠ p := by
          intro heq
          apply hr
          calc parityIdx M r = parityIdx M r + (parityIdx M j + parityIdx M j) := by
                rw [parityIdx_add_self, add_zero]
            _ = (parityIdx M r + parityIdx M j) + parityIdx M j := (add_assoc _ _ _).symm
            _ = q + p := by rw [heq, hj, add_comm]
        rw [hA r j hij, zero_mul]
      · rw [hv' j hj, mul_zero]
    rcases Superalgebra.eq_zero_or_eq_one (q + p) with hqp | hqp
    · rw [hqp, mem_superspaceGrading_zero_iff]
      intro j
      exact hres (Fin.natAdd M j) (by simp [hqp])
    · rw [hqp, mem_superspaceGrading_one_iff]
      intro i
      exact hres (Fin.castAdd N i) (by simp [hqp])

/-- Matrix unit `E_{ij}` has parity `[i] + [j]`. -/
theorem matUnit_mem_glMNGrading (M N : ℕ) (i j : Fin (M + N)) :
    matUnit M N i j ∈ glMNGrading M N (parityIdx M i + parityIdx M j) := by
  rw [mem_glMNGrading_iff]
  intro a b hab
  simp only [matUnit, Matrix.single_apply]
  split_ifs with h
  · exfalso
    exact hab (by rw [h.1, h.2])
  · rfl

/-! ### Cartan subalgebra, dual basis, and root vectors -/

/-- The diagonal Cartan subalgebra `k` of `gl_{M|N}`. -/
abbrev Cartan (M N : ℕ) : Type :=
  ↥(TauCeti.diagonalCartan ℂ (Fin (M + N)))

/-- Basis elements `K_i = E_{ii}` of the Cartan subalgebra `k`. -/
noncomputable def cartanUnit (M N : ℕ) (i : Fin (M + N)) : Cartan M N :=
  TauCeti.diagonalCartanBasis ℂ (Fin (M + N)) i

theorem cartanUnit_def (M N : ℕ) (i : Fin (M + N)) :
    cartanUnit M N i = TauCeti.diagonalCartanBasis ℂ (Fin (M + N)) i := rfl

@[simp] theorem coe_cartanUnit (M N : ℕ) (i : Fin (M + N)) :
    ((cartanUnit M N i : Matrix (Fin (M + N)) (Fin (M + N)) ℂ)) = matUnit M N i i := by
  simp [cartanUnit, matUnit]

/-- Diagonal matrices belong to the even subspace `gl_{M|N}[0]`. -/
theorem cartan_mem_zero (M N : ℕ) (X : Cartan M N) :
    (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) ∈ glMNGrading M N 0 := by
  rw [mem_glMNGrading_iff]
  intro i j hij
  have hne : i ≠ j := by
    rintro rfl
    exact hij (parityIdx_add_self M i)
  exact TauCeti.mem_diagonalCartan_iff.mp X.2 i j hne

/-- Dual basis `(Ξ_i)` of `k^*`. -/
noncomputable def dualBasis (M N : ℕ) (i : Fin (M + N)) : Module.Dual ℂ (Cartan M N) :=
  TauCeti.glWeightEquiv ℂ (Fin (M + N)) (Pi.single i 1)

theorem dualBasis_def (M N : ℕ) (i : Fin (M + N)) :
    dualBasis M N i = TauCeti.glWeightEquiv ℂ (Fin (M + N)) (Pi.single i 1) := rfl

@[simp] theorem dualBasis_apply (M N : ℕ) (i : Fin (M + N)) (X : Cartan M N) :
    dualBasis M N i X = (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) i i := by
  simp [dualBasis, Pi.single_apply]

theorem dualBasis_cartanUnit (M N : ℕ) (i j : Fin (M + N)) :
    dualBasis M N i (cartanUnit M N j) = if i = j then 1 else 0 := by
  simp [coe_cartanUnit, matUnit, Matrix.single_apply, eq_comm]

/-- Root `α_{ij} = Ξ_i - Ξ_j ∈ k^*`. -/
noncomputable def rootVec (M N : ℕ) (i j : Fin (M + N)) : Module.Dual ℂ (Cartan M N) :=
  TauCeti.glWeightSub ℂ (Fin (M + N)) i j

theorem rootVec_def (M N : ℕ) (i j : Fin (M + N)) :
    rootVec M N i j = TauCeti.glWeightSub ℂ (Fin (M + N)) i j := rfl

theorem rootVec_eq_sub (M N : ℕ) (i j : Fin (M + N)) :
    rootVec M N i j = dualBasis M N i - dualBasis M N j := by
  ext X
  simp [rootVec]

@[simp] theorem rootVec_apply (M N : ℕ) (i j : Fin (M + N)) (X : Cartan M N) :
    rootVec M N i j X =
      (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) i i -
        (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) j j := by
  simp [rootVec]

@[simp] theorem rootVec_self (M N : ℕ) (i : Fin (M + N)) : rootVec M N i i = 0 := by
  simp [rootVec]

/-- Superbracket of `X ∈ k` with matrix unit `E_{ij}` equals `⟨Ξ_i - Ξ_j, X⟩ • E_{ij}`. -/
theorem bracket_cartan_matUnit (M N : ℕ) (X : Cartan M N) (i j : Fin (M + N)) :
    LieSuperalgebra.bracket (glMNGrading M N)
      (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ) (matUnit M N i j) =
      rootVec M N i j X • matUnit M N i j := by
  rw [LieSuperalgebra.ofGradedAlgebra_bracket_apply_of_mem _ (cartan_mem_zero M N X)
    (matUnit_mem_glMNGrading M N i j), Superalgebra.supercommutator_zero_left]
  have hdiag : (X : Matrix (Fin (M + N)) (Fin (M + N)) ℂ).IsDiag :=
    TauCeti.mem_diagonalCartan_iff_isDiag.mp X.2
  ext a b
  simp only [matUnit, rootVec_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.single_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single i (fun r _ hr ↦ by simp [Ne.symm hr])
      (fun h ↦ absurd (Finset.mem_univ i) h),
    Finset.sum_eq_single j (fun r _ hr ↦ by simp [Ne.symm hr])
      (fun h ↦ absurd (Finset.mem_univ j) h)]
  by_cases ha : i = a <;> by_cases hb : j = b
  · subst ha hb; simp
  · subst ha; simp [hb, hdiag hb]
  · subst hb; simp [ha, hdiag (Ne.symm ha)]
  · simp [ha, hb]

end Papers.arxiv_2301_08574
