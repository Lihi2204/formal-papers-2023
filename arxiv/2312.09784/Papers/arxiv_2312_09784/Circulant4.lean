module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Sylvain Laizet, "Quantum
   Algorithm for Solving the Advection Equation using Hamiltonian Simulation", arXiv:2312.09784,
   https://arxiv.org/abs/2312.09784, DOI: https://doi.org/10.1103/PhysRevA.110.012430. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09784.HamiltonianEmbedding

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact 4x4 Circulant Spectral Decomposition and Embedded Operators

This module provides the unitary 4x4 discrete Fourier transform `dft4Matrix` and proves exact
closed-form diagonalization, L2 operator norm, and Hamiltonian-embedded block formulas for
arbitrary 4x4 complex circulant matrices. These shared spectral lemmas power both the 4x4
advection error analysis (Sections III.A-III.C) and the 4x4 heat-equation comparison
(Section III.D) of `arXiv:2312.09784`.

## Main definitions and results

* `dft4Matrix`, `dft4Eig`, `idft4`: 4x4 unitary DFT matrix, circulant eigenvalue map, and
  inverse 4x4 DFT.
* `dft4Matrix_mem_unitaryGroup`: `dft4Matrix ∈ U(4)`.
* `circulant4_eq_conj_diagonal` and `circulant4_l2_opNorm`: unitary diagonalization and exact
  spectral norm `‖circulant v‖₂ = max_k ‖dft4Eig v k‖`.
* `approxA_circulant4` and `approxI_circulant4`: exact circulant formulas for `Ã` and `Ĩ` of
  any 4x4 circulant matrix `A = circulant v`.
-/

public section

namespace Papers.arxiv_2312_09784

open scoped Matrix Matrix.Norms.L2Operator

private lemma l2_opNorm_toEuclideanCLM {m : Type*} [Fintype m] [DecidableEq m]
    (A : Matrix m m ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) A‖ = ‖A‖ :=
  rfl

/-- The 4x4 unitary discrete Fourier transform matrix `(F₄)_{j,k} = (1/2) i^{j k}`. -/
noncomputable def dft4Matrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun j k : Fin 4 ↦ (1 / 2 : ℂ) * Complex.I ^ (j.val * k.val)

/-- The four eigenvalues of a 4x4 circulant matrix `Matrix.circulant v`:
`λ_k = v₀ + (-i)^k v₁ + (-1)^k v₂ + i^k v₃`. -/
noncomputable def dft4Eig (v : Fin 4 → ℂ) : Fin 4 → ℂ
  | 0 => v 0 + v 1 + v 2 + v 3
  | 1 => v 0 - Complex.I * v 1 - v 2 + Complex.I * v 3
  | 2 => v 0 - v 1 + v 2 - v 3
  | 3 => v 0 + Complex.I * v 1 - v 2 - Complex.I * v 3

/-- Inverse 4x4 discrete Fourier transform recovering the generating vector `v` of a 4x4
circulant matrix from its eigenvalues `w : Fin 4 → ℂ`. -/
noncomputable def idft4 (w : Fin 4 → ℂ) : Fin 4 → ℂ
  | 0 => (w 0 + w 1 + w 2 + w 3) / 4
  | 1 => (w 0 + Complex.I * w 1 - w 2 - Complex.I * w 3) / 4
  | 2 => (w 0 - w 1 + w 2 - w 3) / 4
  | 3 => (w 0 - Complex.I * w 1 - w 2 + Complex.I * w 3) / 4

/-- Evaluation of `dft4Eig` at `0`. -/
@[simp]
theorem dft4Eig_zero (v : Fin 4 → ℂ) : dft4Eig v 0 = v 0 + v 1 + v 2 + v 3 := by rfl

/-- Evaluation of `dft4Eig` at `1`. -/
@[simp]
theorem dft4Eig_one (v : Fin 4 → ℂ) :
    dft4Eig v 1 = v 0 - Complex.I * v 1 - v 2 + Complex.I * v 3 := by rfl

/-- Evaluation of `dft4Eig` at `2`. -/
@[simp]
theorem dft4Eig_two (v : Fin 4 → ℂ) : dft4Eig v 2 = v 0 - v 1 + v 2 - v 3 := by rfl

/-- Evaluation of `dft4Eig` at `3`. -/
@[simp]
theorem dft4Eig_three (v : Fin 4 → ℂ) :
    dft4Eig v 3 = v 0 + Complex.I * v 1 - v 2 - Complex.I * v 3 := by rfl

/-- Evaluation of `idft4` at `0`. -/
@[simp]
theorem idft4_zero (w : Fin 4 → ℂ) : idft4 w 0 = (w 0 + w 1 + w 2 + w 3) / 4 := by rfl

/-- Evaluation of `idft4` at `1`. -/
@[simp]
theorem idft4_one (w : Fin 4 → ℂ) :
    idft4 w 1 = (w 0 + Complex.I * w 1 - w 2 - Complex.I * w 3) / 4 := by rfl

/-- Evaluation of `idft4` at `2`. -/
@[simp]
theorem idft4_two (w : Fin 4 → ℂ) : idft4 w 2 = (w 0 - w 1 + w 2 - w 3) / 4 := by rfl

/-- Evaluation of `idft4` at `3`. -/
@[simp]
theorem idft4_three (w : Fin 4 → ℂ) :
    idft4 w 3 = (w 0 - Complex.I * w 1 - w 2 + Complex.I * w 3) / 4 := by rfl

/-- `dft4Eig` is a left inverse to `idft4`. -/
@[simp]
theorem dft4Eig_idft4 (w : Fin 4 → ℂ) : dft4Eig (idft4 w) = w := by
  ext k
  fin_cases k <;> dsimp only [dft4Eig, idft4] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

/-- `dft4Matrix` is unitary: `F₄ᴴ * F₄ = I`. -/
theorem dft4Matrix_mem_unitaryGroup : dft4Matrix ∈ Matrix.unitaryGroup (Fin 4) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;>
    simp [dft4Matrix, Matrix.conjTranspose_apply, pow_succ] <;> ring_nf <;>
    simp [Complex.I_sq] <;> norm_num

/-- Right unitarity of `dft4Matrix`: `F₄ * F₄ᴴ = I`. -/
theorem dft4Matrix_mul_conjTranspose : dft4Matrix * dft4Matrixᴴ = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff.mp dft4Matrix_mem_unitaryGroup

/-- Left unitarity of `dft4Matrix`: `F₄ᴴ * F₄ = I`. -/
theorem dft4Matrix_conjTranspose_mul : dft4Matrixᴴ * dft4Matrix = 1 := by
  rw [← Matrix.star_eq_conjTranspose]
  exact Matrix.mem_unitaryGroup_iff'.mp dft4Matrix_mem_unitaryGroup

/-- Unitary diagonalization of any 4x4 circulant matrix:
`circulant v = F₄ * diagonal (dft4Eig v) * F₄ᴴ`. -/
theorem circulant4_eq_conj_diagonal (v : Fin 4 → ℂ) :
    Matrix.circulant v = dft4Matrix * Matrix.diagonal (dft4Eig v) * dft4Matrixᴴ := by
  have hmul : Matrix.circulant v * dft4Matrix = dft4Matrix * Matrix.diagonal (dft4Eig v) := by
    have hm1 : (-1 : Fin 4) = 3 := by decide
    have hm2 : (-2 : Fin 4) = 2 := by decide
    have hm3 : (-3 : Fin 4) = 1 := by decide
    ext i k
    rw [Matrix.mul_apply, Matrix.mul_diagonal, Fin.sum_univ_four]
    fin_cases i <;> fin_cases k <;>
      simp [dft4Matrix, dft4Eig, Matrix.circulant_apply, pow_succ, hm1, hm2, hm3] <;> ring_nf <;>
      simp [Complex.I_sq] <;> ring
  calc Matrix.circulant v = Matrix.circulant v * (dft4Matrix * dft4Matrixᴴ) := by
        rw [dft4Matrix_mul_conjTranspose, Matrix.mul_one]
    _ = (Matrix.circulant v * dft4Matrix) * dft4Matrixᴴ := by rw [Matrix.mul_assoc]
    _ = dft4Matrix * Matrix.diagonal (dft4Eig v) * dft4Matrixᴴ := by rw [hmul]

/-- Unitary conjugation preserves the L2 operator norm on `Matrix n n ℂ`. -/
theorem l2_opNorm_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (M : Matrix m m ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (U * M * Uᴴ)‖ = ‖Matrix.toEuclideanCLM (𝕜 := ℂ) M‖ := by
  rw [l2_opNorm_toEuclideanCLM, l2_opNorm_toEuclideanCLM]
  have hnorm_U : ‖U‖ ≤ 1 := by
    have hsq : ‖U‖ * ‖U‖ ≤ 1 := by
      rw [← Matrix.l2_opNorm_conjTranspose_mul_self, ← Matrix.star_eq_conjTranspose,
        Matrix.mem_unitaryGroup_iff'.mp hU]
      rw [← l2_opNorm_toEuclideanCLM, map_one]
      exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
    nlinarith [norm_nonneg U]
  have hnorm_Uh : ‖Uᴴ‖ ≤ 1 := by simpa [Matrix.l2_opNorm_conjTranspose] using hnorm_U
  have hL : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hR : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  apply le_antisymm
  · calc ‖U * M * Uᴴ‖ ≤ ‖U * M‖ * ‖Uᴴ‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖U‖ * ‖M‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hnorm_Uh (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖M‖) * 1 := by nlinarith [norm_nonneg M]
      _ = ‖M‖ := by ring
  · have hrec : M = Uᴴ * (U * M * Uᴴ) * U := by
      calc M = 1 * M * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
        _ = (Uᴴ * U) * M * (Uᴴ * U) := by rw [hL]
        _ = Uᴴ * (U * M * Uᴴ) * U := by simp only [Matrix.mul_assoc]
    conv_lhs => rw [hrec]
    calc ‖Uᴴ * (U * M * Uᴴ) * U‖ ≤ ‖Uᴴ * (U * M * Uᴴ)‖ * ‖U‖ := Matrix.l2_opNorm_mul _ _
      _ ≤ (‖Uᴴ‖ * ‖U * M * Uᴴ‖) * 1 :=
          mul_le_mul (Matrix.l2_opNorm_mul _ _) hnorm_U (norm_nonneg _) (by positivity)
      _ ≤ (1 * ‖U * M * Uᴴ‖) * 1 := by nlinarith [norm_nonneg (U * M * Uᴴ)]
      _ = ‖U * M * Uᴴ‖ := by ring

/-- Exact spectral norm of any 4x4 circulant matrix: the maximum modulus of its four DFT
eigenvalues. -/
theorem circulant4_l2_opNorm (v : Fin 4 → ℂ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (Matrix.circulant v)‖ =
      max (max ‖dft4Eig v 0‖ ‖dft4Eig v 1‖) (max ‖dft4Eig v 2‖ ‖dft4Eig v 3‖) := by
  rw [circulant4_eq_conj_diagonal, l2_opNorm_unitary_conj dft4Matrix_mem_unitaryGroup,
    l2_opNorm_toEuclideanCLM, Matrix.l2_opNorm_diagonal]
  apply le_antisymm
  · rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro k
    fin_cases k
    · exact le_trans (le_max_left _ _) (le_max_left _ _)
    · exact le_trans (le_max_right _ _) (le_max_left _ _)
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  · refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
    · exact norm_le_pi_norm (dft4Eig v) 0
    · exact norm_le_pi_norm (dft4Eig v) 1
    · exact norm_le_pi_norm (dft4Eig v) 2
    · exact norm_le_pi_norm (dft4Eig v) 3

/-- Unitary equivariance of `omegaOperator`, `approxA`, and `approxI`: conjugating `A` by a
unitary `U` conjugates `approxA A θ` and `approxI A θ` by `U`. -/
theorem approxA_and_approxI_unitary_conj {m : Type*} [Fintype m] [DecidableEq m]
    {U : Matrix m m ℂ} (hU : U ∈ Matrix.unitaryGroup m ℂ) (D : Matrix m m ℂ) (θ : ℝ) :
    approxA (U * D * Uᴴ) θ = U * approxA D θ * Uᴴ ∧
      approxI (U * D * Uᴴ) θ = U * approxI D θ * Uᴴ := by
  have hUL : Uᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.mp hU
  have hUR : U * Uᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.mp hU
  let V : Matrix (m ⊕ m) (m ⊕ m) ℂ := Matrix.fromBlocks U 0 0 U
  have hVL : Vᴴ * V = 1 := by
    simp [V, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hUL,
      Matrix.fromBlocks_one]
  have hVR : V * Vᴴ = 1 := by
    simp [V, Matrix.fromBlocks_conjTranspose, Matrix.fromBlocks_multiply, hUR,
      Matrix.fromBlocks_one]
  have hV_unit : IsUnit V := ⟨⟨V, Vᴴ, hVR, hVL⟩, rfl⟩
  have hV_inv : V⁻¹ = Vᴴ := by
    calc V⁻¹ = V⁻¹ * (V * Vᴴ) := by rw [hVR, Matrix.mul_one]
      _ = (V⁻¹ * V) * Vᴴ := by rw [Matrix.mul_assoc]
      _ = Vᴴ := by rw [Matrix.nonsing_inv_mul _ (Matrix.isUnit_iff_isUnit_det V |>.mp hV_unit),
          Matrix.one_mul]
  have hH_conj : (-Complex.I * (θ : ℂ)) • hamiltonianEmbedding (U * D * Uᴴ) =
      V * ((-Complex.I * (θ : ℂ)) • hamiltonianEmbedding D) * V⁻¹ := by
    rw [hV_inv]
    simp only [V, hamiltonianEmbedding_eq_fromBlocks, Matrix.fromBlocks_conjTranspose,
      Matrix.conjTranspose_zero, Matrix.fromBlocks_smul, smul_zero, Matrix.fromBlocks_multiply,
      Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
  have hΩ : omegaOperator (U * D * Uᴴ) θ = V * omegaOperator D θ * Vᴴ := by
    rw [omegaOperator_eq_exp, hH_conj, Matrix.exp_conj V _ hV_unit, hV_inv, ← omegaOperator_eq_exp]
  have hdecomp : omegaOperator D θ = Matrix.fromBlocks
      (omegaOperator D θ).toBlocks₁₁ (omegaOperator D θ).toBlocks₁₂
      (omegaOperator D θ).toBlocks₂₁ (omegaOperator D θ).toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks _).symm
  rw [hdecomp] at hΩ
  simp only [V, Matrix.fromBlocks_conjTranspose, Matrix.conjTranspose_zero,
    Matrix.fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add] at hΩ
  constructor
  · rw [approxA_eq_toBlocks₁₂, hΩ, Matrix.toBlocks_fromBlocks₁₂, approxA_eq_toBlocks₁₂]
  · rw [approxI_eq_toBlocks₂₂, hΩ, Matrix.toBlocks_fromBlocks₂₂, approxI_eq_toBlocks₂₂]

/-- Embedded blocks `approxA` and `approxI` of a diagonal complex matrix `diagonal d`:
`approxA (diagonal d) θ = diagonal (fun k ↦ d k * (θ * sinc (θ * ‖d k‖)))` and
`approxI (diagonal d) θ = diagonal (fun k ↦ cos (θ * ‖d k‖))`. -/
theorem approxA_and_approxI_diagonal {m : Type*} [Fintype m] [DecidableEq m]
    (d : m → ℂ) (θ : ℝ) :
    approxA (Matrix.diagonal d) θ =
        Matrix.diagonal (fun k ↦ d k * ((θ * Real.sinc (θ * ‖d k‖) : ℝ) : ℂ)) ∧
      approxI (Matrix.diagonal d) θ =
        Matrix.diagonal (fun k ↦ ((Real.cos (θ * ‖d k‖) : ℝ) : ℂ)) := by
  have hgram : (Matrix.diagonal d)ᴴ * Matrix.diagonal d =
      Matrix.diagonal (fun k ↦ ((‖d k‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    simp [Pi.star_apply, Complex.conj_mul']
  have hpow : ∀ r : ℕ, ((-(θ ^ 2 : ℂ)) • ((Matrix.diagonal d)ᴴ * Matrix.diagonal d)) ^ r =
      Matrix.diagonal (fun k ↦ ((-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ)) ^ r) := by
    intro r
    rw [hgram]
    induction r with
    | zero => simp [Matrix.diagonal_one]
    | succ r ih =>
      rw [pow_succ, ih]
      have hsmul : (-(θ ^ 2 : ℂ)) • Matrix.diagonal (fun k ↦ ((‖d k‖ ^ 2 : ℝ) : ℂ)) =
          Matrix.diagonal (fun k ↦ (-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ)) := by
        ext i j; by_cases hij : i = j <;> simp [hij]
      rw [hsmul, Matrix.diagonal_mul_diagonal]
      simp only [pow_succ]
  have hcos_hasSum : ∀ k : m,
      HasSum (fun r : ℕ ↦ (((2 * r).factorial : ℂ)⁻¹) *
          ((-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ)) ^ r)
        ((Real.cos (θ * ‖d k‖) : ℝ) : ℂ) := by
    intro k
    have h := (Real.hasSum_cos (θ * ‖d k‖)).map Complex.ofRealHom.toAddMonoidHom
      Complex.continuous_ofReal
    convert h using 1
    ext r
    change (((2 * r).factorial : ℂ)⁻¹) * ((-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ)) ^ r =
      ((((-1 : ℝ) ^ r * (θ * ‖d k‖) ^ (2 * r) / ((2 * r).factorial : ℝ)) : ℝ) : ℂ)
    push_cast
    rw [mul_pow, pow_mul, mul_pow]
    ring
  have hsinc_hasSum : ∀ k : m,
      HasSum (fun r : ℕ ↦ (θ : ℂ) * ((((2 * r + 1).factorial : ℂ)⁻¹) *
          ((-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ)) ^ r))
        ((θ * Real.sinc (θ * ‖d k‖) : ℝ) : ℂ) := by
    intro k
    by_cases h0 : θ * ‖d k‖ = 0
    · have hmul : (-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ) = 0 := by
        have hsq : θ ^ 2 * ‖d k‖ ^ 2 = 0 := by
          calc θ ^ 2 * ‖d k‖ ^ 2 = (θ * ‖d k‖) ^ 2 := by ring
            _ = 0 := by rw [h0]; ring
        have : ((θ ^ 2 * ‖d k‖ ^ 2 : ℝ) : ℂ) = 0 := by exact_mod_cast hsq
        push_cast at this ⊢
        linear_combination -this
      rw [h0, Real.sinc_zero, mul_one]
      have hterm : (fun r : ℕ ↦ (θ : ℂ) * ((((2 * r + 1).factorial : ℂ)⁻¹) *
          ((-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ)) ^ r)) =
          fun r ↦ if r = 0 then (θ : ℂ) else 0 := by
        ext r
        cases r with
        | zero => simp
        | succ r => rw [hmul]; simp
      rw [hterm]
      exact hasSum_ite_eq 0 (θ : ℂ)
    · have hdk : ‖d k‖ ≠ 0 := fun h ↦ h0 (by rw [h, mul_zero])
      have hθ : θ ≠ 0 := fun h ↦ h0 (by rw [h, zero_mul])
      have hsin := (Real.hasSum_sin (θ * ‖d k‖)).div_const ‖d k‖
      have hsinC := hsin.map Complex.ofRealHom.toAddMonoidHom Complex.continuous_ofReal
      have htarget : (Real.sin (θ * ‖d k‖) / ‖d k‖ : ℝ) = θ * Real.sinc (θ * ‖d k‖) := by
        rw [Real.sinc_of_ne_zero h0]; field_simp [hdk, hθ]
      rw [htarget] at hsinC
      convert hsinC using 1
      ext r
      change (θ : ℂ) * ((((2 * r + 1).factorial : ℂ)⁻¹) *
          ((-(θ ^ 2 : ℂ)) * ((‖d k‖ ^ 2 : ℝ) : ℂ)) ^ r) =
        ((((-1 : ℝ) ^ r * (θ * ‖d k‖) ^ (2 * r + 1) /
            ((2 * r + 1).factorial : ℝ) / ‖d k‖) : ℝ) : ℂ)
      push_cast
      have hdkC : (‖d k‖ : ℂ) ≠ 0 := by exact_mod_cast hdk
      have hrhs : ((θ : ℂ) * (‖d k‖ : ℂ)) ^ (2 * r + 1) =
          ((θ : ℂ) ^ 2 * (‖d k‖ : ℂ) ^ 2) ^ r * ((θ : ℂ) * (‖d k‖ : ℂ)) := by
        rw [pow_succ, pow_mul, mul_pow]
      rw [hrhs]
      field_simp [hdkC]
      ring
  have hmat_hasSum : ∀ {f : ℕ → Matrix m m ℂ} {S : Matrix m m ℂ},
      (∀ i j, HasSum (fun r ↦ f r i j) (S i j)) → HasSum f S := by
    intro f S h
    have h' : Filter.Tendsto (fun s : Finset ℕ ↦ fun i j ↦ (∑ r ∈ s, f r) i j)
        (SummationFilter.unconditional ℕ).filter (nhds fun i j ↦ S i j) := by
      rw [tendsto_pi_nhds]; intro i; rw [tendsto_pi_nhds]; intro j
      refine (h i j).congr fun s ↦ ?_
      rw [Matrix.sum_apply]
    exact h'
  have hI : approxI (Matrix.diagonal d) θ =
      Matrix.diagonal (fun k ↦ ((Real.cos (θ * ‖d k‖) : ℝ) : ℂ)) := by
    rw [approxI_eq_toBlocks₂₂, omegaOperator_eq_exp_fromBlocks, exp_fromBlocks_offDiag_toBlocks₂₂]
    have hmul : (-(θ : ℂ) • (Matrix.diagonal d)ᴴ) * ((θ : ℂ) • Matrix.diagonal d) =
        (-(θ ^ 2 : ℂ)) • ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    rw [hmul]
    symm
    refine (hmat_hasSum fun i j ↦ ?_).tsum_eq.symm
    simp_rw [Matrix.smul_apply, smul_eq_mul, hpow]
    by_cases hij : i = j
    · subst hij
      simpa [Matrix.diagonal_apply_eq] using hcos_hasSum i
    · simp [Matrix.diagonal_apply_ne _ hij]
  have hA : approxA (Matrix.diagonal d) θ =
      Matrix.diagonal (fun k ↦ d k * ((θ * Real.sinc (θ * ‖d k‖) : ℝ) : ℂ)) := by
    rw [approxA_eq_toBlocks₁₂, omegaOperator_eq_exp_fromBlocks, exp_fromBlocks_offDiag_toBlocks₁₂]
    have hmul : (-(θ : ℂ) • (Matrix.diagonal d)ᴴ) * ((θ : ℂ) • Matrix.diagonal d) =
        (-(θ ^ 2 : ℂ)) • ((Matrix.diagonal d)ᴴ * Matrix.diagonal d) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; congr 1; ring
    rw [hmul, Matrix.smul_mul, ← Matrix.mul_smul]
    have hts : (θ : ℂ) • ∑' r : ℕ, (((2 * r + 1).factorial : ℂ)⁻¹) •
        ((-(θ ^ 2 : ℂ)) • ((Matrix.diagonal d)ᴴ * Matrix.diagonal d)) ^ r =
        Matrix.diagonal (fun k ↦ ((θ * Real.sinc (θ * ‖d k‖) : ℝ) : ℂ)) := by
      have hhs : HasSum
          (fun r : ℕ ↦ (θ : ℂ) • ((((2 * r + 1).factorial : ℂ)⁻¹) •
            ((-(θ ^ 2 : ℂ)) • ((Matrix.diagonal d)ᴴ * Matrix.diagonal d)) ^ r))
          (Matrix.diagonal (fun k ↦ ((θ * Real.sinc (θ * ‖d k‖) : ℝ) : ℂ))) := by
        refine hmat_hasSum fun i j ↦ ?_
        simp_rw [Matrix.smul_apply, smul_eq_mul, hpow]
        by_cases hij : i = j
        · subst hij
          simpa [Matrix.diagonal_apply_eq] using hsinc_hasSum i
        · simp [Matrix.diagonal_apply_ne _ hij]
      have hts_raw : HasSum
          (fun r : ℕ ↦ (((2 * r + 1).factorial : ℂ)⁻¹) •
            ((-(θ ^ 2 : ℂ)) • ((Matrix.diagonal d)ᴴ * Matrix.diagonal d)) ^ r)
          (∑' r : ℕ, (((2 * r + 1).factorial : ℂ)⁻¹) •
            ((-(θ ^ 2 : ℂ)) • ((Matrix.diagonal d)ᴴ * Matrix.diagonal d)) ^ r) := by
        refine (hmat_hasSum (S := Matrix.diagonal fun k ↦
            ((Real.sinc (θ * ‖d k‖) : ℝ) : ℂ)) fun i j ↦ ?_).summable.hasSum
        simp_rw [Matrix.smul_apply, smul_eq_mul, hpow]
        by_cases hij : i = j
        · subst hij
          simp only [Matrix.diagonal_apply_eq]
          by_cases hθ : θ = 0
          · subst hθ
            have hzero : (fun r : ℕ ↦ (((2 * r + 1).factorial : ℂ)⁻¹) *
                ((-(0 ^ 2 : ℂ)) * ((‖d i‖ ^ 2 : ℝ) : ℂ)) ^ r) =
                fun r ↦ if r = 0 then (1 : ℂ) else 0 := by
              ext r; cases r <;> simp
            simp only [Complex.ofReal_zero]
            rw [hzero]
            simpa using hasSum_ite_eq 0 (1 : ℂ)
          · have hθC : (θ : ℂ) ≠ 0 := by exact_mod_cast hθ
            have hdiv := (hsinc_hasSum i).mul_left (θ : ℂ)⁻¹
            have hval : (θ : ℂ)⁻¹ * ((θ * Real.sinc (θ * ‖d i‖) : ℝ) : ℂ) =
                ((Real.sinc (θ * ‖d i‖) : ℝ) : ℂ) := by
              push_cast; field_simp [hθC]
            rw [hval] at hdiv
            refine hdiv.congr_fun fun r ↦ ?_
            field_simp [hθC]
        · simp [Matrix.diagonal_apply_ne _ hij]
      exact (hts_raw.const_smul (θ : ℂ)).unique hhs
    rw [hts, Matrix.diagonal_mul_diagonal]
  exact ⟨hA, hI⟩

/-- Exact circulant formula for `approxA (Matrix.circulant v) θ`: its generating vector is the
inverse 4x4 DFT of `k ↦ dft4Eig v k * (θ * sinc(θ * ‖dft4Eig v k‖))`. -/
theorem approxA_circulant4 (v : Fin 4 → ℂ) (θ : ℝ) :
    approxA (Matrix.circulant v) θ =
      Matrix.circulant (idft4 fun k ↦
        dft4Eig v k * ((θ * Real.sinc (θ * ‖dft4Eig v k‖) : ℝ) : ℂ)) := by
  rw [circulant4_eq_conj_diagonal v,
    (approxA_and_approxI_unitary_conj
      dft4Matrix_mem_unitaryGroup (Matrix.diagonal (dft4Eig v)) θ).1,
    (approxA_and_approxI_diagonal (dft4Eig v) θ).1]
  rw [circulant4_eq_conj_diagonal, dft4Eig_idft4]

/-- Exact circulant formula for `approxI (Matrix.circulant v) θ`: its generating vector is the
inverse 4x4 DFT of `k ↦ cos(θ * ‖dft4Eig v k‖)`. -/
theorem approxI_circulant4 (v : Fin 4 → ℂ) (θ : ℝ) :
    approxI (Matrix.circulant v) θ =
      Matrix.circulant (idft4 fun k ↦ ((Real.cos (θ * ‖dft4Eig v k‖) : ℝ) : ℂ)) := by
  rw [circulant4_eq_conj_diagonal v,
    (approxA_and_approxI_unitary_conj
      dft4Matrix_mem_unitaryGroup (Matrix.diagonal (dft4Eig v)) θ).2,
    (approxA_and_approxI_diagonal (dft4Eig v) θ).2]
  rw [circulant4_eq_conj_diagonal, dft4Eig_idft4]

end Papers.arxiv_2312_09784
