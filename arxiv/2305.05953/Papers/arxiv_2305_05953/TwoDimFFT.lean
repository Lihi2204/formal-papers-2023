module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ze Yu Zhang, Weibo Gao, "Quantum Fourier
   Transform for Image Processing", arXiv:2305.05953, https://arxiv.org/abs/2305.05953. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Foundations.Quantum.Register
public import Papers.arxiv_2305_05953.MatrixTranspose

import CslibFrontier.Foundations.LinearAlgebra.Matrix.Kronecker
import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Nat.Bitwise

/-!
# 2-D Fourier Transform Decomposition and Consecutive-Row Transpose Encodings

Formalization of Section 5.4 of Ze Yu Zhang and Weibo Gao, *Quantum Fourier Transform for Image
Processing* (`arXiv:2305.05953`), under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2305_05953.dft2D`, `Papers.arxiv_2305_05953.rowDFT`,
  `Papers.arxiv_2305_05953.colDFT`, `Papers.arxiv_2305_05953.matTransposeFun`, and
  `Papers.arxiv_2305_05953.swapRegisterUnitary`: 2-D discrete Fourier transform, row/column
  1-D DFTs, and unitary register swap (§5.4).
* `Papers.arxiv_2305_05953.bitsToNatVal`, `Papers.arxiv_2305_05953.bitsToFinEquiv`,
  `Papers.arxiv_2305_05953.swapHalfMap`, `Papers.arxiv_2305_05953.swapHalfCircuit`,
  `Papers.arxiv_2305_05953.rowMajorBitEquiv`, `Papers.arxiv_2305_05953.HasConsecutiveRows`,
  and `Papers.arxiv_2305_05953.HasBlockConsecutiveRows`: binary computational-basis indexing,
  half-register SWAP transposition, and consecutive-row encoding predicates (§5.4).

## Main results

* `Papers.arxiv_2305_05953.dft2D_eq_rowDFT_transpose`,
  `Papers.arxiv_2305_05953.dft2D_eq_colDFT_transpose`, and
  `Papers.arxiv_2305_05953.iqft2D_eq_swap_iqft_swap_iqft`: 2-D DFT and 2-D IQFT decompose via
  row/column 1-D transforms and matrix transposition (§5.4, line 683).
* `Papers.arxiv_2305_05953.not_dft2D_eq_flat_dft_two`: concrete `2 × 2` counterexample showing
  that a single flattened `N²`-point 1-D DFT does not satisfy `dft2D = (DFT (DFT A)ᵀ)ᵀ`.
* `Papers.arxiv_2305_05953.not_blockConsecutiveRows_cnot_four` and
  `Papers.arxiv_2305_05953.not_blockConsecutiveRows_swap_adjacent_four`: impossibility of
  block-consecutive row encodings for the adjacent-pair 4-qubit CNOT and SWAP circuits (§5.4).
* `Papers.arxiv_2305_05953.swapHalfCircuit_rowMajor_transpose` and
  `Papers.arxiv_2305_05953.swapHalfCircuit_four_rowMajor_transpose`: half-register SWAP wiring
  achieves exact transposition on standard consecutive-row (row-major) encoding for all `m`,
  including 4 qubits (`m = 2`), clarifying §5.4 (line 685).
* `Papers.arxiv_2305_05953.not_consecutiveRows_any_cnot`: impossibility of strictly
  consecutive-row transpose encodings for *every* CNOT wiring at all `m ≥ 1`.
-/

public section

namespace Papers.arxiv_2305_05953

open Matrix Finset ZMod Cslib.Quantum
open scoped Real Kronecker

/-! ### Section 5.4: 2-D DFT/IQFT via 1-D Transforms + Matrix Transpose -/

/-- The 2-D discrete Fourier transform on `ZMod N × ZMod N` (§5.4). -/
noncomputable def dft2D (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ)
    (ξ : ZMod N × ZMod N) : ℂ :=
  ∑ v : ZMod N × ZMod N, ZMod.stdAddChar (-(ξ.1 * v.1 + ξ.2 * v.2)) * A v

/-- Entry formula for `dft2D`. -/
theorem dft2D_apply (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ) (ξ : ZMod N × ZMod N) :
    dft2D N A ξ = ∑ v : ZMod N × ZMod N, ZMod.stdAddChar (-(ξ.1 * v.1 + ξ.2 * v.2)) * A v := by
  rfl

/-- Row-wise 1-D DFT on `ZMod N × ZMod N`: applies `𝓕` along the second coordinate (§5.4). -/
noncomputable def rowDFT (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ) :
    ZMod N × ZMod N → ℂ :=
  fun p ↦ 𝓕 (fun j ↦ A (p.1, j)) p.2

/-- Column-wise 1-D DFT on `ZMod N × ZMod N`: applies `𝓕` along the first coordinate (§5.4). -/
noncomputable def colDFT (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ) :
    ZMod N × ZMod N → ℂ :=
  fun p ↦ 𝓕 (fun i ↦ A (i, p.2)) p.1

/-- Matrix transposition on functions `α × α → ℂ`: `(Aᵀ)(r, s) = A(s, r)`. -/
public def matTransposeFun {α : Type*} (A : α × α → ℂ) : α × α → ℂ :=
  fun p ↦ A (p.2, p.1)

/-- **2-D FFT via Row-Wise 1-D FFT and Matrix Transpose (§5.4, line 683)**:
`dft2D N A = (rowDFT N (rowDFT N A)ᵀ)ᵀ`. -/
theorem dft2D_eq_rowDFT_transpose (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ) :
    dft2D N A = matTransposeFun (rowDFT N (matTransposeFun (rowDFT N A))) := by
  ext ⟨k₁, k₂⟩
  simp only [dft2D_apply, matTransposeFun, rowDFT, ZMod.dft_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  simp_rw [mul_sum]
  refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
  rw [neg_add, AddChar.map_add_eq_mul]
  have h1 : -(k₁ * j₁) = -(j₁ * k₁) := by ring
  have h2 : -(k₂ * j₂) = -(j₂ * k₂) := by ring
  rw [h1, h2]
  ring

/-- **2-D FFT via Column-Wise 1-D FFT and Matrix Transpose (§5.4, line 683; MATLAB
`fft2(A) = fft(fft(A).').'`)**: `dft2D N A = (colDFT N (colDFT N A)ᵀ)ᵀ`. -/
theorem dft2D_eq_colDFT_transpose (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ) :
    dft2D N A = matTransposeFun (colDFT N (matTransposeFun (colDFT N A))) := by
  ext ⟨k₁, k₂⟩
  simp only [dft2D_apply, matTransposeFun, colDFT, ZMod.dft_apply, smul_eq_mul,
    Fintype.sum_prod_type]
  simp_rw [mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun j₁ _ ↦ sum_congr rfl fun j₂ _ ↦ ?_
  rw [neg_add, AddChar.map_add_eq_mul]
  have h1 : -(k₁ * j₂) = -(j₂ * k₁) := by ring
  have h2 : -(k₂ * j₁) = -(j₁ * k₂) := by ring
  rw [h1, h2]
  ring

private def swapRegisterMatrix (N : ℕ) :
    Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ :=
  Matrix.of fun p q ↦ if p = (q.2, q.1) then 1 else 0

private theorem swapRegisterMatrix_isHermitian (N : ℕ) :
    (swapRegisterMatrix N).IsHermitian := by
  ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
  simp only [conjTranspose_apply, swapRegisterMatrix, of_apply]
  have hiff : (q₁, q₂) = (p₂, p₁) ↔ (p₁, p₂) = (q₂, q₁) := by
    simp [Prod.ext_iff, eq_comm, and_comm]
  simp only [hiff]
  split_ifs <;> simp

private theorem swapRegisterMatrix_mul_self (N : ℕ) [NeZero N] :
    swapRegisterMatrix N * swapRegisterMatrix N = 1 := by
  ext ⟨p₁, p₂⟩ ⟨r₁, r₂⟩
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [swapRegisterMatrix, of_apply, mul_ite, mul_one, mul_zero]
  rw [sum_ite_eq' univ (r₂, r₁)]
  simp

/-- Unitary register-swap operator `|r, s⟩ ↦ |s, r⟩` on `ZMod N × ZMod N` (§5.4). -/
noncomputable def swapRegisterUnitary (N : ℕ) [NeZero N] :
    Matrix.unitaryGroup (ZMod N × ZMod N) ℂ :=
  ⟨swapRegisterMatrix N,
    (swapRegisterMatrix_isHermitian N).mem_unitaryGroup_of_mul_self
      (swapRegisterMatrix_mul_self N)⟩

/-- Action of `swapRegisterUnitary N` transposes a matrix vector `A : ZMod N × ZMod N → ℂ`. -/
theorem swapRegisterUnitary_mulVec (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ) :
    (swapRegisterUnitary N : Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ) *ᵥ A =
      matTransposeFun A := by
  ext ⟨r, s⟩
  rw [mulVec, dotProduct]
  change ∑ q : ZMod N × ZMod N, (if (r, s) = (q.2, q.1) then (1 : ℂ) else 0) * A q = A (s, r)
  have hcond (q : ZMod N × ZMod N) : ((r, s) = (q.2, q.1)) ↔ (q = (s, r)) := by
    rcases q with ⟨q₁, q₂⟩
    simp [Prod.ext_iff, eq_comm, and_comm]
  simp only [hcond, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte]

/-- **Quantum 2-D IQFT Decomposition (§5.4, line 683)**:
Applying `I ⊗ IQFT`, register SWAP, `I ⊗ IQFT`, and register SWAP implements the exact 2-D
quantum Fourier transform `(1 / N) · dft2D`. -/
theorem iqft2D_eq_swap_iqft_swap_iqft (N : ℕ) [NeZero N] (A : ZMod N × ZMod N → ℂ) :
    ((swapRegisterUnitary N * onSecond (iqft N) * swapRegisterUnitary N *
        onSecond (iqft N) : Matrix.unitaryGroup (ZMod N × ZMod N) ℂ) :
      Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ) *ᵥ A =
      ((N : ℂ)⁻¹) • dft2D N A := by
  have hrow (B : ZMod N × ZMod N → ℂ) :
      ((onSecond (ι := ZMod N) (iqft N) :
          Matrix (ZMod N × ZMod N) (ZMod N × ZMod N) ℂ) *ᵥ B) =
        (((Real.sqrt N)⁻¹ : ℝ) : ℂ) • rowDFT N B := by
    ext ⟨r, k⟩
    rw [coe_onSecond, Matrix.one_kronecker_mulVec_apply, iqft_mulVec_eq_inv_sqrt_smul_dft]
    rfl
  have hmul (c : ℂ) (B : ZMod N × ZMod N → ℂ) :
      matTransposeFun (c • B) = c • matTransposeFun B := rfl
  have hrow_smul (c : ℂ) (B : ZMod N × ZMod N → ℂ) :
      rowDFT N (c • B) = c • rowDFT N B := by
    ext ⟨r, k⟩
    simp only [rowDFT, Pi.smul_apply]
    change 𝓕 (c • fun j ↦ B (r, j)) k = c • 𝓕 (fun j ↦ B (r, j)) k
    rw [_root_.map_smul, Pi.smul_apply]
  rw [Submonoid.coe_mul, Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, swapRegisterUnitary_mulVec, hrow, hmul, hrow, Matrix.mulVec_smul,
    swapRegisterUnitary_mulVec, hrow_smul, hmul, smul_smul,
    Cslib.Quantum.sqrt_inv_mul_sqrt_inv, ← dft2D_eq_rowDFT_transpose]

/-- **Clarification Counterexample to §5.4 (line 683)**:
Applying a single flattened `N²`-point 1-D DFT to the reshaped `2 × 2` matrix `E₀₁`
(`[[0, 1], [0, 0]]`) does *not* satisfy `dft2D 2 A = (DFT₄((DFT₄ A)ᵀ))ᵀ`, because the `4`-point
1-D DFT introduces imaginary parts (`±i`) whereas `dft2D 2` on `ZMod 2 × ZMod 2` is purely real.
This shows that the 1-D FFT in line 683 must act row-wise (or column-wise) as in
`dft2D_eq_rowDFT_transpose` and `dft2D_eq_colDFT_transpose`. -/
theorem not_dft2D_eq_flat_dft_two :
    let e : ZMod 2 × ZMod 2 ≃ ZMod 4 :=
      { toFun := fun p ↦ (2 * p.1.val + p.2.val : ℕ)
        invFun := fun k ↦ ((k.val / 2 : ℕ), (k.val % 2 : ℕ))
        left_inv := fun ⟨a, b⟩ ↦ by fin_cases a <;> fin_cases b <;> rfl
        right_inv := fun k ↦ by fin_cases k <;> rfl }
    let flatDFT : (ZMod 2 × ZMod 2 → ℂ) → (ZMod 2 × ZMod 2 → ℂ) :=
      fun f p ↦ 𝓕 (f ∘ e.symm) (e p)
    let A : ZMod 2 × ZMod 2 → ℂ := fun p ↦ if p = (0, 1) then 1 else 0
    dft2D 2 A ≠ matTransposeFun (flatDFT (matTransposeFun (flatDFT A))) := by
  intro e flatDFT A hEq
  have hval := congrFun hEq (0, 1)
  have hLHS : dft2D 2 A (0, 1) = -1 := by
    rw [dft2D_apply, Fintype.sum_prod_type]
    have h01 : ∑ x : ZMod 2, ∑ y : ZMod 2,
        ZMod.stdAddChar (-((0 : ZMod 2) * x + (1 : ZMod 2) * y)) * A (x, y) =
        ZMod.stdAddChar (-(1 : ZMod 2)) := by
      rw [Fintype.sum_eq_single (0 : ZMod 2) (fun x hx ↦ sum_eq_zero fun y _ ↦ by simp [A, hx]),
        Fintype.sum_eq_single (1 : ZMod 2) (fun y hy ↦ by simp [A, hy])]
      simp [A]
    rw [h01, ZMod.stdAddChar_apply]
    have hneg1 : (-(1 : ZMod 2)) = ((1 : ℕ) : ZMod 2) := by decide
    rw [hneg1, ZMod.toCircle_natCast]
    have hexp : 2 * π * Complex.I * (1 : ℕ) / (2 : ℕ) = π * Complex.I := by
      push_cast; ring
    rw [hexp, Complex.exp_pi_mul_I]
  have hRHS_im : (matTransposeFun (flatDFT (matTransposeFun (flatDFT A))) (0, 1)).im = -2 := by
    have hchar4_1 : ZMod.stdAddChar (1 : ZMod 4) = Complex.I := by
      rw [ZMod.stdAddChar_apply, show (1 : ZMod 4) = ((1 : ℕ) : ZMod 4) by decide,
        ZMod.toCircle_natCast]
      have : 2 * π * Complex.I * (1 : ℕ) / (4 : ℕ) = (π / 2 : ℝ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_mul_I]
      simp
    have hchar4_2 : ZMod.stdAddChar (2 : ZMod 4) = -1 := by
      rw [ZMod.stdAddChar_apply, show (2 : ZMod 4) = ((2 : ℕ) : ZMod 4) by decide,
        ZMod.toCircle_natCast]
      have : 2 * π * Complex.I * (2 : ℕ) / (4 : ℕ) = π * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    have hchar4_3 : ZMod.stdAddChar (3 : ZMod 4) = -Complex.I := by
      rw [show (3 : ZMod 4) = -(1 : ZMod 4) by decide, AddChar.map_neg_eq_conj, hchar4_1,
        Complex.conj_I]
    have hflatA (k : ZMod 4) : 𝓕 (A ∘ e.symm) k = ZMod.stdAddChar (-k) := by
      rw [ZMod.dft_apply]
      rw [Fintype.sum_eq_single (1 : ZMod 4)]
      · have he1 : e.symm (1 : ZMod 4) = (0, 1) := by decide
        simp [A, he1]
      · intro j hj
        have hne : e.symm j ≠ (0, 1) := by
          intro h
          apply hj
          have h1 := congrArg e h
          have he01 : e (0, 1) = (1 : ZMod 4) := rfl
          simpa [he01] using h1
        simp [A, hne]
    have hinner :
        matTransposeFun (flatDFT (matTransposeFun (flatDFT A))) (0, 1) =
          ∑ j : ZMod 4, ZMod.stdAddChar (-(j * (2 : ZMod 4))) *
            ZMod.stdAddChar (-(e ((e.symm j).2, (e.symm j).1))) := by
      change 𝓕 ((matTransposeFun (flatDFT A)) ∘ e.symm) (e (1, 0)) = _
      rw [ZMod.dft_apply]
      have he10 : e (1, 0) = (2 : ZMod 4) := rfl
      rw [he10]
      refine sum_congr rfl fun j _ ↦ ?_
      simp only [smul_eq_mul, Function.comp_apply, matTransposeFun, flatDFT]
      rw [hflatA]
    rw [hinner]
    have hsum4 : ∀ f : ZMod 4 → ℂ, ∑ j : ZMod 4, f j = f 0 + f 1 + f 2 + f 3 := by
      intro f
      have h : (univ : Finset (ZMod 4)) = {0, 1, 2, 3} := by decide
      rw [h, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
        Finset.sum_insert (by decide), Finset.sum_singleton]
      ring
    rw [hsum4]
    have h0 : e ((e.symm (0 : ZMod 4)).2, (e.symm (0 : ZMod 4)).1) = 0 := rfl
    have h1 : e ((e.symm (1 : ZMod 4)).2, (e.symm (1 : ZMod 4)).1) = 2 := rfl
    have h2 : e ((e.symm (2 : ZMod 4)).2, (e.symm (2 : ZMod 4)).1) = 1 := rfl
    have h3 : e ((e.symm (3 : ZMod 4)).2, (e.symm (3 : ZMod 4)).1) = 3 := rfl
    rw [h0, h1, h2, h3]
    have hm0 : -((0 : ZMod 4) * 2) = 0 := by decide
    have hm1 : -((1 : ZMod 4) * 2) = 2 := by decide
    have hm2 : -((2 : ZMod 4) * 2) = 0 := by decide
    have hm3 : -((3 : ZMod 4) * 2) = 2 := by decide
    have hn0 : -(0 : ZMod 4) = 0 := by decide
    have hn1 : -(1 : ZMod 4) = 3 := by decide
    have hn2 : -(2 : ZMod 4) = 2 := by decide
    have hn3 : -(3 : ZMod 4) = 1 := by decide
    rw [hm0, hm1, hm2, hm3, hn0, hn1, hn2, hn3, AddChar.map_zero_eq_one, hchar4_1, hchar4_2,
      hchar4_3]
    norm_num
  have him := congrArg Complex.im hval
  rw [hLHS, hRHS_im] at him
  norm_num at him

/-! ### Section 5.4: Consecutive-Row Encoding Analysis (Resolving Line 685) -/

/-- Binary natural value of an `n`-qubit basis string (qubit `0` = LSB, qubit `n - 1` = MSB,
matching §5.1 line 464). -/
public def bitsToNatVal {n : ℕ} (x : Fin n → Bool) : ℕ :=
  ∑ i : Fin n, if x i then 2 ^ i.val else 0

/-- `bitsToNatVal x < 2 ^ n`. -/
theorem bitsToNatVal_lt {n : ℕ} (x : Fin n → Bool) : bitsToNatVal x < 2 ^ n := by
  induction n with
  | zero => simp [bitsToNatVal]
  | succ n ih =>
    rw [bitsToNatVal, Fin.sum_univ_castSucc, Fin.val_last]
    have hprev : (∑ i : Fin n, if x i.castSucc then 2 ^ (i.castSucc : ℕ) else 0) < 2 ^ n := by
      simpa [bitsToNatVal] using ih (fun i ↦ x i.castSucc)
    have hlast : (if x (Fin.last n) then 2 ^ n else 0) ≤ 2 ^ n := by
      split_ifs <;> omega
    have hpow : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by ring
    omega

/-- Bit `i` of `bitsToNatVal x` equals `x i`. -/
theorem testBit_bitsToNatVal {n : ℕ} (x : Fin n → Bool) (i : Fin n) :
    (bitsToNatVal x).testBit i.val = x i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [bitsToNatVal, Fin.sum_univ_castSucc]
    have hlow : (∑ j : Fin n, if x j.castSucc then 2 ^ (j.castSucc : ℕ) else 0) < 2 ^ n := by
      simpa [bitsToNatVal] using bitsToNatVal_lt (fun j ↦ x j.castSucc)
    set lo := ∑ j : Fin n, if x j.castSucc then 2 ^ (j.castSucc : ℕ) else 0
    have hadd_eq :
        lo + (if x (Fin.last n) then 2 ^ n else 0) =
          2 ^ n * (if x (Fin.last n) then 1 else 0) + lo := by
      split_ifs <;> ring
    rw [Fin.val_last, hadd_eq]
    refine Fin.lastCases ?_ (fun j ↦ ?_) i
    · rw [Fin.val_last]
      have htb := Nat.testBit_two_pow_mul_add (a := if x (Fin.last n) then 1 else 0) hlow (i := n)
      rw [htb]
      cases x (Fin.last n) <;> simp
    · rw [Fin.val_castSucc]
      have hdiv : (2 ^ n * (if x (Fin.last n) then 1 else 0) + lo) % 2 ^ n = lo := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hlow]
      have hbit : ((2 ^ n * (if x (Fin.last n) then 1 else 0) + lo) % 2 ^ n).testBit j.val =
          (2 ^ n * (if x (Fin.last n) then 1 else 0) + lo).testBit j.val := by
        rw [Nat.testBit_mod_two_pow]
        simp [j.isLt]
      rw [← hbit, hdiv]
      exact ih (fun k ↦ x k.castSucc) j

/-- Canonical computable binary bijection `(Fin n → Bool) ≃ Fin (2 ^ n)` (qubit `0` = LSB). -/
public def bitsToFinEquiv (n : ℕ) : (Fin n → Bool) ≃ Fin (2 ^ n) where
  toFun x := ⟨bitsToNatVal x, bitsToNatVal_lt x⟩
  invFun k := fun i ↦ k.val.testBit i.val
  left_inv x := by
    funext i
    exact testBit_bitsToNatVal x i
  right_inv k := by
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases hj : j < n
    · exact testBit_bitsToNatVal (fun i : Fin n ↦ k.val.testBit i.val) ⟨j, hj⟩
    · have hge : n ≤ j := not_lt.mp hj
      have hpow : 2 ^ n ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hge
      rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (bitsToNatVal_lt _) hpow),
        Nat.testBit_lt_two_pow (lt_of_lt_of_le k.isLt hpow)]

/-- Natural value of `bitsToFinEquiv n x` equals `bitsToNatVal x`. -/
@[simp] theorem bitsToFinEquiv_val (n : ℕ) (x : Fin n → Bool) :
    (bitsToFinEquiv n x).val = bitsToNatVal x := by
  rfl

/-- Inverse of `bitsToFinEquiv n`: bit `i` of `(bitsToFinEquiv n).symm k` is `k.val.testBit i.val`.
-/
theorem bitsToFinEquiv_symm_apply (n : ℕ) (k : Fin (2 ^ n)) (i : Fin n) :
    (bitsToFinEquiv n).symm k i = k.val.testBit i.val := by
  rfl

/-- Strict consecutive-row encoding condition (§5.4, line 685): each row `r` occupies a contiguous
increasing block `[2^m · σ(r), 2^m · σ(r) + 2^m - 1]`. -/
public def HasConsecutiveRows {m : ℕ}
    (B : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool)) : Prop :=
  ∃ σ : Equiv.Perm (Fin (2 ^ m)),
    ∀ r c : Fin (2 ^ m), (bitsToFinEquiv (2 * m) (B (r, c))).val = 2 ^ m * (σ r).val + c.val

/-- Weaker block-consecutive-row condition: each row `r` occupies the `2^m` states of a single
aligned block `[2^m · σ(r), 2^m · (σ(r) + 1))` in any order within the row. -/
public def HasBlockConsecutiveRows {m : ℕ}
    (B : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool)) : Prop :=
  ∃ σ : Equiv.Perm (Fin (2 ^ m)),
    ∀ r c : Fin (2 ^ m), (bitsToFinEquiv (2 * m) (B (r, c))).val / 2 ^ m = (σ r).val

/-- Strict consecutive rows imply block-consecutive rows. -/
theorem HasConsecutiveRows.toBlock {m : ℕ}
    {B : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool)} (h : HasConsecutiveRows B) :
    HasBlockConsecutiveRows B := by
  obtain ⟨σ, hσ⟩ := h
  refine ⟨σ, fun r c ↦ ?_⟩
  rw [hσ r c, Nat.mul_add_div (by positivity), Nat.div_eq_of_lt c.isLt, add_zero]

/-- **Impossibility for 4-Qubit Adjacent-Pair CNOT (§5.4, line 685)**:
For the adjacent-pair 4-qubit CNOT circuit of §5.1, no encoding `B` can satisfy both
transpose-compatibility and block-consecutive rows (because block `0` contains two fixed points
`|0000⟩` and `|0010⟩`, leaving block `1` with zero fixed points). -/
theorem not_blockConsecutiveRows_cnot_four
    (B : Fin (2 ^ 2) × Fin (2 ^ 2) ≃ (Fin (2 * 2) → Bool))
    (hB : IsTransposeEncoding (cnotPairMap 2) B) :
    ¬ HasBlockConsecutiveRows B := by
  rintro ⟨σ, hσ⟩
  let r0 : Fin (2 ^ 2) := σ.symm ⟨1, by decide⟩
  have hfix : cnotPairMap 2 (B (r0, r0)) = B (r0, r0) := hB.apply r0 r0
  have hblk : bitsToNatVal (B (r0, r0)) / 4 = 1 := by
    rw [← bitsToFinEquiv_val 4]
    simpa [r0] using hσ r0 r0
  have hbit2 : (B (r0, r0)) ⟨2, by decide⟩ = false :=
    (cnotPairMap_fixed_iff 2 (B (r0, r0))).mp hfix ⟨1, by decide⟩
  set v := bitsToNatVal (B (r0, r0))
  have htest : v.testBit 2 = false := by
    simpa [v] using (testBit_bitsToNatVal (B (r0, r0)) ⟨2, by decide⟩).trans hbit2
  have htest_true : v.testBit 2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 2 = 4 by decide, hblk]
    decide
  rw [htest_true] at htest
  exact Bool.false_ne_true htest.symm

/-- **Impossibility for 4-Qubit Adjacent-Pair SWAP (§5.4, line 685)**:
For the adjacent-pair 4-qubit SWAP circuit of §5.2, no encoding `B` can satisfy both
transpose-compatibility and block-consecutive rows (because block `0` contains two fixed points
`|0000⟩` and `|0011⟩`, leaving block `1` with zero fixed points). -/
theorem not_blockConsecutiveRows_swap_adjacent_four
    (B : Fin (2 ^ 2) × Fin (2 ^ 2) ≃ (Fin (2 * 2) → Bool))
    (hB : IsTransposeEncoding (swapPairMap 2) B) :
    ¬ HasBlockConsecutiveRows B := by
  rintro ⟨σ, hσ⟩
  let r0 : Fin (2 ^ 2) := σ.symm ⟨1, by decide⟩
  have hfix : swapPairMap 2 (B (r0, r0)) = B (r0, r0) := hB.apply r0 r0
  have hblk : bitsToNatVal (B (r0, r0)) / 4 = 1 := by
    rw [← bitsToFinEquiv_val 4]
    simpa [r0] using hσ r0 r0
  have h23 : B (r0, r0) ⟨2, by decide⟩ = B (r0, r0) ⟨3, by decide⟩ :=
    (swapPairMap_fixed_iff 2 (B (r0, r0))).mp hfix ⟨1, by decide⟩
  set v := bitsToNatVal (B (r0, r0))
  have ht2 : v.testBit 2 = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 2 = 4 by decide, hblk]
    decide
  have ht3 : v.testBit 3 = false := by
    rw [Nat.testBit_eq_decide_div_mod_eq, show 2 ^ 3 = 8 by decide]
    have hlt8 : v / 8 = 0 := by omega
    rw [hlt8]
    decide
  rw [← testBit_bitsToNatVal (B (r0, r0)) ⟨2, by decide⟩,
    ← testBit_bitsToNatVal (B (r0, r0)) ⟨3, by decide⟩] at h23
  change v.testBit 2 = v.testBit 3 at h23
  rw [ht2, ht3] at h23
  exact Bool.false_ne_true h23.symm

/-- Half-register SWAP involution on `2m` qubits: swaps qubit `i` with qubit `m + i`
for `i < m` (§5.4). -/
public def swapHalfMap (m : ℕ) (x : Fin (2 * m) → Bool) : Fin (2 * m) → Bool :=
  fun i ↦ if h : i.val < m then x ⟨i.val + m, by omega⟩ else x ⟨i.val - m, by omega⟩

/-- `swapHalfMap m` is an involution. -/
theorem swapHalfMap_involutive (m : ℕ) : Function.Involutive (swapHalfMap m) := by
  intro x
  funext i
  by_cases h : i.val < m
  · have hge : ¬ (i.val + m < m) := by omega
    simp [swapHalfMap, h, hge]
  · have hlt : i.val - m < m := by omega
    have hadd : i.val - m + m = i.val := by omega
    simp [swapHalfMap, h, hlt, hadd]

/-- Half-register SWAP quantum circuit on `2m` qubits: `m` SWAP gates pairing `(i, m + i)`
(§5.4). -/
noncomputable def swapHalfCircuit (m : ℕ) : Circuit (2 * m) :=
  (List.finRange m).map fun k ↦
    placedSwap ⟨k.val, by omega⟩ ⟨k.val + m, by omega⟩
      (by simp [Fin.ext_iff]; have := k.isLt; omega)

/-- Basis-state action of `swapHalfCircuit m`: implements `swapHalfMap m`. -/
theorem swapHalfCircuit_eval_ket (m : ℕ) (x : Fin (2 * m) → Bool) :
    (swapHalfCircuit m).eval (ket x) = ket (swapHalfMap m x) := by
  suffices h : ∀ (r : ℕ) (hr : r ≤ m),
      Circuit.eval (n := 2 * m) (((List.finRange m).take r).map fun k : Fin m ↦
        placedSwap ⟨k.val, by omega⟩ ⟨k.val + m, by omega⟩
          (by simp [Fin.ext_iff]; have := k.isLt; omega)) (ket x) =
        ket (fun i : Fin (2 * m) ↦
          if i.val < r ∨ (m ≤ i.val ∧ i.val < m + r) then swapHalfMap m x i else x i) by
    have hm := h m le_rfl
    rw [List.take_of_length_le (by simp)] at hm
    refine hm.trans ?_
    congr 1
    funext i
    have hcov : i.val < m ∨ (m ≤ i.val ∧ i.val < m + m) := by omega
    simp [hcov]
  intro r hr
  induction r with
  | zero =>
    simp only [List.take_zero, List.map_nil, Circuit.eval_nil]
    congr 1
    funext i
    simp
  | succ r ih =>
    have hr' : r ≤ m := Nat.le_of_succ_le hr
    have htake : (List.finRange m).take (r + 1) = (List.finRange m).take r ++ [⟨r, hr⟩] := by
      rw [List.take_succ_eq_append_getElem (by simp; omega)]
      simp
    rw [htake, List.map_append, List.map_singleton, Circuit.eval_append, ih hr',
      Circuit.eval_cons, Circuit.eval_nil, placedSwap_eval_ket]
    congr 1
    funext i
    by_cases h0 : i = ⟨r, by omega⟩
    · subst h0
      have hc1 : r < r + 1 := by omega
      have hlt : r < m := hr
      have hnot : ¬ (r + m < m + r) := by omega
      simp [hc1, hnot, swapHalfMap, hlt]
    · by_cases h1 : i = ⟨r + m, by omega⟩
      · subst h1
        have hc1 : m ≤ r + m ∧ r + m < m + (r + 1) := by omega
        have hge : ¬ (r + m < m) := by omega
        have hnot : ¬ (m ≤ r) := by omega
        simp [h0, hc1, hnot, swapHalfMap, hge]
      · have hv0 : i.val ≠ r := fun heq ↦ h0 (Fin.ext heq)
        have hv1 : i.val ≠ r + m := fun heq ↦ h1 (Fin.ext heq)
        have hiff : (i.val < r ∨ (m ≤ i.val ∧ i.val < m + r)) ↔
            (i.val < r + 1 ∨ (m ≤ i.val ∧ i.val < m + (r + 1))) := by omega
        simp [h0, h1, hiff]

/-- Standard row-major binary encoding `Fin (2^m) × Fin (2^m) ≃ (Fin (2 * m) → Bool)`:
`(r, c) ↦ 2^m · r + c` (§3.2, §5.4). -/
public def rowMajorBitEquiv (m : ℕ) : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool) :=
  (finProdFinEquiv.trans (finCongr (by rw [← pow_add, two_mul]))).trans
    (bitsToFinEquiv (2 * m)).symm

/-- `rowMajorBitEquiv m` places `(r, c)` at binary index `2^m · r + c`. -/
theorem bitsToFinEquiv_rowMajorBitEquiv (m : ℕ) (r c : Fin (2 ^ m)) :
    (bitsToFinEquiv (2 * m) (rowMajorBitEquiv m (r, c))).val = 2 ^ m * r.val + c.val := by
  simp only [rowMajorBitEquiv, Equiv.trans_apply, Equiv.apply_symm_apply, finCongr_apply,
    Fin.val_cast]
  simp [finProdFinEquiv, Nat.add_comm]

/-- `rowMajorBitEquiv m` has strictly consecutive rows (`HasConsecutiveRows`) for every `m`. -/
theorem hasConsecutiveRows_rowMajorBitEquiv (m : ℕ) :
    HasConsecutiveRows (rowMajorBitEquiv m) :=
  ⟨Equiv.refl _, fun r c ↦ bitsToFinEquiv_rowMajorBitEquiv m r c⟩

/-- **Positive Resolution of §5.4 (line 685) for General SWAP Wiring (All `m ≥ 1`, Including
4 Qubits `m = 2`)**:
Wiring `m` SWAP gates between qubits `(i, m + i)` (`swapHalfCircuit m`) achieves exact matrix
transposition on the **standard consecutive-row (row-major) encoding** `rowMajorBitEquiv m` for
every `m : ℕ`, including the 4-qubit case `m = 2`. -/
theorem swapHalfCircuit_rowMajor_transpose (m : ℕ) :
    IsTransposeEncoding (swapHalfMap m) (rowMajorBitEquiv m) ∧
      HasConsecutiveRows (rowMajorBitEquiv m) ∧
      ∀ A : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ,
        (swapHalfCircuit m).eval (encodeMatrix (rowMajorBitEquiv m) A) =
          encodeMatrix (rowMajorBitEquiv m) Aᵀ := by
  have htrans : IsTransposeEncoding (swapHalfMap m) (rowMajorBitEquiv m) := by
    rw [isTransposeEncoding_iff]
    intro r s
    funext i
    rw [← testBit_bitsToNatVal (rowMajorBitEquiv m (s, r)) i]
    have hval_sr : bitsToNatVal (rowMajorBitEquiv m (s, r)) = 2 ^ m * s.val + r.val := by
      simpa [bitsToFinEquiv_val] using bitsToFinEquiv_rowMajorBitEquiv m s r
    have hval_rs : bitsToNatVal (rowMajorBitEquiv m (r, s)) = 2 ^ m * r.val + s.val := by
      simpa [bitsToFinEquiv_val] using bitsToFinEquiv_rowMajorBitEquiv m r s
    by_cases hi : i.val < m
    · simp only [swapHalfMap, hi, ↓reduceDIte]
      rw [← testBit_bitsToNatVal (rowMajorBitEquiv m (r, s)) ⟨i.val + m, by omega⟩,
        hval_rs, hval_sr]
      have hhi : (2 ^ m * r.val + s.val).testBit (i.val + m) = r.val.testBit i.val := by
        rw [Nat.add_comm i.val m, Nat.testBit_two_pow_mul_add _ s.isLt]
        simp
      have hlo : (2 ^ m * s.val + r.val).testBit i.val = r.val.testBit i.val := by
        have hmod : (2 ^ m * s.val + r.val) % 2 ^ m = r.val := by
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt r.isLt]
        have hbit := congrArg (fun k ↦ k.testBit i.val) hmod
        rw [Nat.testBit_mod_two_pow] at hbit
        simpa [hi] using hbit
      rw [hhi, hlo]
    · simp only [swapHalfMap, hi, ↓reduceDIte]
      rw [← testBit_bitsToNatVal (rowMajorBitEquiv m (r, s)) ⟨i.val - m, by omega⟩,
        hval_rs, hval_sr]
      have hlt' : i.val - m < m := by omega
      have hlo : (2 ^ m * r.val + s.val).testBit (i.val - m) = s.val.testBit (i.val - m) := by
        have hmod : (2 ^ m * r.val + s.val) % 2 ^ m = s.val := by
          rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt s.isLt]
        have hbit := congrArg (fun k ↦ k.testBit (i.val - m)) hmod
        rw [Nat.testBit_mod_two_pow] at hbit
        simpa [hlt'] using hbit
      have hhi : (2 ^ m * s.val + r.val).testBit i.val = s.val.testBit (i.val - m) := by
        have heq : i.val = m + (i.val - m) := by omega
        rw [heq, Nat.testBit_two_pow_mul_add _ r.isLt]
        simp
      rw [hlo, hhi]
  refine ⟨htrans, hasConsecutiveRows_rowMajorBitEquiv m, fun A ↦
    eval_encodeMatrix_eq_transpose (swapHalfCircuit m) (swapHalfMap_involutive m)
      (swapHalfCircuit_eval_ket m) htrans A⟩

/-- **Concrete 4-Qubit Counterexample to §5.4 (line 685) for General SWAP Wiring**:
At `n = 4` qubits (`m = 2`), pairing `(q₀, q₂)` and `(q₁, q₃)` with two SWAP gates achieves
exact `4 × 4` matrix transposition on the standard consecutive-row encoding. -/
theorem swapHalfCircuit_four_rowMajor_transpose :
    IsTransposeEncoding (swapHalfMap 2) (rowMajorBitEquiv 2) ∧
      HasConsecutiveRows (rowMajorBitEquiv 2) ∧
      ∀ A : Matrix (Fin 4) (Fin 4) ℂ,
        (swapHalfCircuit 2).eval (encodeMatrix (rowMajorBitEquiv 2) A) =
          encodeMatrix (rowMajorBitEquiv 2) Aᵀ :=
  swapHalfCircuit_rowMajor_transpose 2

/-- **Negative Resolution of §5.4 (line 685) for Arbitrary CNOT Wirings (All `m ≥ 1`)**:
For every `m` and every basis involution `τ` having at least one control qubit `ctrl : Fin (2 * m)`
that must vanish on all fixed points (`∀ x, τ x = x → x ctrl = false`, which holds for *every*
parallel CNOT wiring on `2m ≥ 2` qubits), **no** encoding `B` can satisfy both
`IsTransposeEncoding τ B` and `HasConsecutiveRows B`. -/
theorem not_consecutiveRows_any_cnot {m : ℕ}
    {τ : (Fin (2 * m) → Bool) → Fin (2 * m) → Bool}
    (ctrl : Fin (2 * m)) (hctrl : ∀ x, τ x = x → x ctrl = false)
    (B : Fin (2 ^ m) × Fin (2 ^ m) ≃ (Fin (2 * m) → Bool))
    (hB : IsTransposeEncoding τ B) :
    ¬ HasConsecutiveRows B := by
  rintro ⟨σ, hσ⟩
  by_cases hlt : ctrl.val < m
  · have hpow_lt : 2 ^ ctrl.val < 2 ^ m := Nat.pow_lt_pow_right (by decide) hlt
    let r : Fin (2 ^ m) := ⟨2 ^ ctrl.val, hpow_lt⟩
    have hfix : B (r, r) ctrl = false := hctrl (B (r, r)) (hB.apply r r)
    have hval : bitsToNatVal (B (r, r)) = 2 ^ m * (σ r).val + 2 ^ ctrl.val := by
      simpa [bitsToFinEquiv_val, r] using hσ r r
    have hbit : (bitsToNatVal (B (r, r))).testBit ctrl.val = true := by
      rw [hval]
      have hmod : (2 ^ m * (σ r).val + 2 ^ ctrl.val) % 2 ^ m = 2 ^ ctrl.val := by
        rw [Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hpow_lt]
      have hb := congrArg (fun k ↦ k.testBit ctrl.val) hmod
      rw [Nat.testBit_mod_two_pow] at hb
      simpa [hlt, Nat.testBit_two_pow_self] using hb
    rw [testBit_bitsToNatVal, hfix] at hbit
    exact Bool.false_ne_true hbit
  · have hsub_lt : ctrl.val - m < m := by omega
    have hpow_lt : 2 ^ (ctrl.val - m) < 2 ^ m := Nat.pow_lt_pow_right (by decide) hsub_lt
    let r : Fin (2 ^ m) := σ.symm ⟨2 ^ (ctrl.val - m), hpow_lt⟩
    have hfix : B (r, r) ctrl = false := hctrl (B (r, r)) (hB.apply r r)
    have hσr : (σ r).val = 2 ^ (ctrl.val - m) := by simp [r]
    have hval : bitsToNatVal (B (r, r)) = 2 ^ m * 2 ^ (ctrl.val - m) + r.val := by
      simpa [bitsToFinEquiv_val, hσr] using hσ r r
    have hbit : (bitsToNatVal (B (r, r))).testBit ctrl.val = true := by
      rw [hval, show ctrl.val = m + (ctrl.val - m) by omega,
        Nat.testBit_two_pow_mul_add _ r.isLt]
      simp [Nat.testBit_two_pow_self]
    rw [testBit_bitsToNatVal, hfix] at hbit
    exact Bool.false_ne_true hbit

end Papers.arxiv_2305_05953
