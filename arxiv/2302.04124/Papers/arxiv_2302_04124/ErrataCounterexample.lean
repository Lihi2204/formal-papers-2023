
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Gholami, "An extended Gauss-Newton
   method for full waveform inversion", arXiv:2302.04124, https://arxiv.org/abs/2302.04124.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04124.FWIFormulation

/-!
# Complex-Field Counterexamples and Non-Vacuity Witness for Extended Gauss-Newton FWI

This module records two formal counterexamples on concrete finite-dimensional complex Helmholtz
systems (`Fin 2` and `Fin 1`) illustrating minor notation/conjugation discrepancies in
`EGN_final_2024.tex` (`arXiv:2302.04124v2`) over `ℂ`, together with a joint non-vacuity domain
witness for a discrete 1D Helmholtz acoustic system:

1. **Equation (17) (`GN_Hessian`, line 227)**: Over `ℂ` (where superscript `T` denotes conjugate
   transpose), `∑_i J_iᴴ J_i = (Sᴴ S) ⊙ (Uᴴ U)ᵀ` (`gnHessianMatrix_eq_hadamard_transpose`).
   Omitting the outer transpose on `(Uᴴ U)` yields `(Sᴴ S) ⊙ (Uᴴ U)`, which differs from
   `∑_i J_iᴴ J_i` whenever `Uᴴ U` is non-real Hermitian
   (`gnHessian_complex_transpose_counterexample`).
2. **Equation (27) (`fixedpoint`, line 370)**: Over `ℂ`, the unprojected Frobenius inner product
   ratio `⟨S(α) diag(δm) U(α)ᴴ, Δd⟩_F / ⟨S(α) diag(δm) U(α)ᴴ, S(0) diag(δm) U(α)ᴴ⟩_F` can have
   nonzero imaginary part and hence cannot equal a real step length `α : ℝ`
   (`stepLength_complex_inner_product_counterexample`), whereas taking `RCLike.re` on both inner
   products yields the exact line-search stationarity equation `(d/dα) E(m + α δm) = 0`.
3. **Joint non-vacuity witness** (`helmholtz_domain_nonvacuity_witness`): a concrete `2 × 2`
   discrete Laplacian Helmholtz system at `ω = 2` with invertible `A(m)`, positive-definite
   damped source and receiver Hessians, strictly positive misfit, and nonzero Gauss-Newton
   gradient.
-/

public section

namespace Papers.arxiv_2302_04124

open Matrix
open scoped Matrix RCLike ComplexOrder

private lemma matrix_one_inv {n : Type*} [Fintype n] [DecidableEq n] :
    (1 : Matrix n n ℂ)⁻¹ = 1 :=
  Matrix.inv_eq_right_inv (Matrix.one_mul 1)

section Equation17Counterexample

/-- **Counterexample to untransposed Equation (17) over `ℂ`**: on a concrete invertible `2 × 2`
complex Helmholtz system (`Δ = 0`, `ω = 1`, `m = (1, 1)`, `P = [[1, 1], [0, 1]]`,
`B = [[1, 1], [I, 1]]`), the `(0, 1)` entry of the exact Gauss-Newton Hessian `∑_i J_iᴴ J_i`
equals `1 + I`, whereas the `(0, 1)` entry of `(Sᴴ S) ⊙ (Uᴴ U)` equals `1 - I ≠ 1 + I`. -/
theorem gnHessian_complex_transpose_counterexample :
    let P : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 0 ∨ j = 1 then 1 else 0
    let Δ : Matrix (Fin 2) (Fin 2) ℂ := 0
    let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 0 then Complex.I else 1
    let m : Fin 2 → ℝ := fun _ => 1
    let S := receiverGreenMatrix P Δ 1 m
    let U := sourceWavefieldMatrix Δ 1 B m
    IsUnit (helmholtzMatrix Δ 1 m) ∧
      gnHessianMatrix P Δ 1 B m 0 1 = 1 + Complex.I ∧
      ((Sᴴ * S) ⊙ (Uᴴ * U)) 0 1 = 1 - Complex.I ∧
      gnHessianMatrix P Δ 1 B m ≠ (Sᴴ * S) ⊙ (Uᴴ * U) := by
  intro P Δ B m S U
  have hA : helmholtzMatrix Δ 1 m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [helmholtzMatrix_apply, Δ, m]
  have hunit : IsUnit (helmholtzMatrix Δ 1 m) := by
    rw [hA]; exact isUnit_one
  have hS : S = P := by
    dsimp [S]
    rw [receiverGreenMatrix_def, hA, matrix_one_inv, Matrix.mul_one]
  have hU : U = Bᴴ := by
    dsimp [U]
    rw [sourceWavefieldMatrix_def, hA, matrix_one_inv, Matrix.conjTranspose_one, Matrix.mul_one]
    simp
  refine ⟨hunit, ?_, ?_, ?_⟩
  · rw [gnHessianMatrix_eq_hadamard_transpose]
    change ((Sᴴ * S) ⊙ (Uᴴ * U)ᵀ) 0 1 = 1 + Complex.I
    rw [hS, hU]
    simp [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, P, B, Fin.sum_univ_two]
    ring
  · rw [hS, hU]
    simp [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, P, B,
      Fin.sum_univ_two]
    ring
  · intro hEq
    have h01 := congrFun (congrFun hEq 0) 1
    rw [gnHessianMatrix_eq_hadamard_transpose] at h01
    change ((Sᴴ * S) ⊙ (Uᴴ * U)ᵀ) 0 1 = ((Sᴴ * S) ⊙ (Uᴴ * U)) 0 1 at h01
    rw [hS, hU] at h01
    simp only [Matrix.hadamard_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.transpose_apply, Matrix.of_apply, P, B, Fin.sum_univ_two] at h01
    have him := congrArg Complex.im h01
    norm_num at him

end Equation17Counterexample

section Equation27Counterexample

/-- **Counterexample to unprojected complex Frobenius inner products in Equation (27)**:
on a `1 × 1` complex Helmholtz system (`Δ = 0`, `ω = 1`, `P = 1`, `B = 1`, `m = (1)`,
`d = (I)`, `δm = (1)`), at `α = 0` the unprojected ratio
`⟨S(0) diag(δm) U(0)ᴴ, Δd⟩_F / ⟨S(0) diag(δm) U(0)ᴴ, S(0) diag(δm) U(0)ᴴ⟩_F` equals
`1 - I`, whose imaginary part `-1` is nonzero so it cannot equal any real step length `α : ℝ`. -/
theorem stepLength_complex_inner_product_counterexample :
    let P : Matrix (Fin 1) (Fin 1) ℂ := 1
    let Δ : Matrix (Fin 1) (Fin 1) ℂ := 0
    let B : Matrix (Fin 1) (Fin 1) ℂ := 1
    let D : Matrix (Fin 1) (Fin 1) ℂ := Matrix.of fun _ _ => Complex.I
    let m : Fin 1 → ℝ := fun _ => 1
    let δm : Fin 1 → ℂ := fun _ => 1
    let S0 := receiverGreenMatrix P Δ 1 m
    let U0 := sourceWavefieldMatrix Δ 1 B m
    let Δd := dataResidualMatrix P Δ 1 B D m
    let num := frobInner (S0 * Matrix.diagonal δm * U0ᴴ) Δd
    let den := frobInner (S0 * Matrix.diagonal δm * U0ᴴ) (S0 * Matrix.diagonal δm * U0ᴴ)
    IsUnit (helmholtzMatrix Δ 1 m) ∧
      num / den = 1 - Complex.I ∧
      ∀ α : ℝ, (α : ℂ) ≠ num / den := by
  intro P Δ B D m δm S0 U0 Δd num den
  have hA : helmholtzMatrix Δ 1 m = 1 := by
    ext i j
    fin_cases i; fin_cases j
    simp [helmholtzMatrix_apply, Δ, m]
  have hunit : IsUnit (helmholtzMatrix Δ 1 m) := by
    rw [hA]; exact isUnit_one
  have hS0 : S0 = 1 := by
    dsimp [S0]
    rw [receiverGreenMatrix_def, hA, matrix_one_inv, Matrix.mul_one]
  have hU0 : U0 = 1 := by
    dsimp [U0]
    rw [sourceWavefieldMatrix_def, hA, matrix_one_inv, Matrix.conjTranspose_one, Matrix.mul_one]
    simp
  have hΔd : Δd = 1 - D := by
    dsimp [Δd]
    rw [dataResidualMatrix_def, forwardMatrix_def, hA, matrix_one_inv, Matrix.mul_one,
      Matrix.one_mul]
  have hnum : num = 1 - Complex.I := by
    dsimp [num]
    rw [hS0, hU0, hΔd]
    simp [frobInner_apply, D, δm]
  have hden : den = 1 := by
    dsimp [den]
    rw [hS0, hU0]
    simp [frobInner_apply, δm]
  refine ⟨hunit, ?_, ?_⟩
  · rw [hnum, hden, div_one]
  · intro α hα
    rw [hnum, hden, div_one] at hα
    have him := congrArg Complex.im hα
    simp at him

end Equation27Counterexample

section DomainNonVacuity

/-- **Joint non-vacuity domain witness**: for the 1D two-point Dirichlet Laplacian
`Δ = [[-2, 1], [1, -2]]` at angular frequency `ω = 2` with unit slowness `m = (1, 1)`,
full-aperture `P = I₂`, `B = I₂`, observed data `D = diag(1, 2)`, and positive damping
parameters `μ_S = 1`, `μ_U = 1`:
1. `A(m) = Δ + ω² diag(m)` is invertible (`IsUnit`);
2. both damped Hessians `S Sᴴ + μ_S I` and `U Uᴴ + μ_U I` are Hermitian positive definite;
3. the data misfit `E(m)` is strictly positive; and
4. the Gauss-Newton gradient `∑_i J_iᴴ δd_i` is nonzero. -/
theorem helmholtz_domain_nonvacuity_witness :
    let Δ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of fun i j => if i = j then -2 else 1
    let D : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of fun i j => if i = j then (if i = 0 then 1 else 2) else 0
    let m : Fin 2 → ℝ := fun _ => 1
    let P : Matrix (Fin 2) (Fin 2) ℂ := 1
    let B : Matrix (Fin 2) (Fin 2) ℂ := 1
    let S := receiverGreenMatrix P Δ 2 m
    let U := sourceWavefieldMatrix Δ 2 B m
    IsUnit (helmholtzMatrix Δ 2 m) ∧
      (S * Sᴴ + ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef ∧
      (U * Uᴴ + ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).PosDef ∧
      0 < misfitObjective P Δ 2 B D m ∧
      gnGradientVec P Δ 2 B D m ≠ 0 := by
  intro Δ D m P B S U
  let Ainv : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun i j => if i = j then ((2 / 3 : ℝ) : ℂ) else ((-1 / 3 : ℝ) : ℂ)
  have hA : helmholtzMatrix Δ 2 m = Matrix.of fun i j => if i = j then (2 : ℂ) else 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [helmholtzMatrix_apply, Δ, m] <;> norm_num
  have hmulR : helmholtzMatrix Δ 2 m * Ainv = 1 := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Ainv, Fin.sum_univ_two] <;> norm_num
  have hmulL : Ainv * helmholtzMatrix Δ 2 m = 1 := by
    rw [hA]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Ainv, Fin.sum_univ_two] <;> norm_num
  have hunit : IsUnit (helmholtzMatrix Δ 2 m) :=
    ⟨⟨helmholtzMatrix Δ 2 m, Ainv, hmulR, hmulL⟩, rfl⟩
  have hinv : (helmholtzMatrix Δ 2 m)⁻¹ = Ainv := Matrix.inv_eq_right_inv hmulR
  refine ⟨hunit,
    posDef_mul_conjTranspose_add_smul_one S zero_lt_one,
    posDef_mul_conjTranspose_add_smul_one U zero_lt_one, ?_, ?_⟩
  · rw [misfitObjective_def, frobNormSq_def]
    have h00 : dataResidualMatrix P Δ 2 B D m 0 0 ≠ 0 := by
      simp only [dataResidualMatrix_def, forwardMatrix_def, hinv, P, B, D, Ainv,
        Matrix.sub_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_two]
      norm_num
    have hsq00 : 0 < ‖dataResidualMatrix P Δ 2 B D m 0 0‖ ^ 2 :=
      sq_pos_of_pos (norm_pos_iff.mpr h00)
    have h0 : ‖dataResidualMatrix P Δ 2 B D m 0 0‖ ^ 2 ≤
        ∑ j : Fin 2, ‖dataResidualMatrix P Δ 2 B D m 0 j‖ ^ 2 :=
      Finset.single_le_sum (f := fun j : Fin 2 => ‖dataResidualMatrix P Δ 2 B D m 0 j‖ ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    have hall : (∑ j : Fin 2, ‖dataResidualMatrix P Δ 2 B D m 0 j‖ ^ 2) ≤
        ∑ i : Fin 2, ∑ j : Fin 2, ‖dataResidualMatrix P Δ 2 B D m i j‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun i : Fin 2 => ∑ j : Fin 2, ‖dataResidualMatrix P Δ 2 B D m i j‖ ^ 2)
        (fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _) (Finset.mem_univ (0 : Fin 2))
    linarith
  · intro hgrad
    have h0 := congrFun hgrad 0
    rw [gnGradientVec_apply_eq_diag, Pi.zero_apply] at h0
    simp only [receiverGreenMatrix_def, dataResidualMatrix_def, forwardMatrix_def,
      sourceWavefieldMatrix_def, hinv, P, B, D, Ainv, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      Fin.sum_univ_two, smul_eq_mul] at h0
    norm_num at h0

end DomainNonVacuity

end Papers.arxiv_2302_04124
