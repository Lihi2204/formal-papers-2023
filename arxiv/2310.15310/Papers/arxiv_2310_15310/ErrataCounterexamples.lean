module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michael Sorochan Armstrong, José Carlos Pérez-Girón, José Camacho, and Regino Zamora,
"A direct solution to the interpolative inverse non-uniform fast Fourier transform (i-iNFFT)
problem for spectral analyses of non-equidistant time-series data" (2023; arXiv:2310.15310v3,
updated 2024-02-27), https://arxiv.org/abs/2310.15310. Original paper copyright (c) 2023-2024
the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2310_15310.Optimization
public import Papers.arxiv_2310_15310.Orthogonality

/-!
# Formula Discrepancy Witnesses and Sharpness Counterexamples (`arXiv:2310.15310v3`)

This module collects concrete witnesses on genuine NDFT/DFT matrices and admissible Fejér/Sobolev
weights for Armstrong, Pérez-Girón, Camacho, and Zamora (`arXiv:2310.15310v3`, `main.tex`). It
provides:

1. Direct counterexamples to printed-formula slips present in `main.tex` (v3): the `A^H A` swap in
   Section 4.1 (Eq. (46)), the Hessian expression `\nabla^2 h_k = A A^H W_k + I_N` in Section 4.2
   (Eq. (61)), the omitted `1 / M` scaling and `N ≤ M` rank condition in Appendix A
   (Eqs. (65)–(66), (70)), the `θ = 0` evaluation, geometric-series formula Eq. (73), and boundary
   phase assumption in Appendix B, and the oscillatory kernel norm in Section 2.5
   (Eqs. (21) & (23)).
2. Sharpness / non-simplification witnesses confirming the mathematical necessity of exact factors
   and matrix order appearing in `main.tex` (v3): the right factor `U` in Section 4.1.2
   (Eqs. (57)–(58)), the `1 / M` factor in Section 2.1 (Eq. (5)), the `(M W_k)⁻¹` diagonal form in
   Section 4.1.1, and `A A^H` vs `A^H A` for rectangular `N < M` in Appendix A.

## Main declarations

* `Papers.arxiv_2310_15310.erratum_subkail_missing_U_counterexample`: sharpness witness confirming
  that the right factor `U` in Section 4.1.2, Eq. (57) cannot be omitted on a `2 × 2`
  non-equispaced NDFT matrix with Sobolev weights, while confirming the Kailath formula.
* `Papers.arxiv_2310_15310.erratum_final_missing_U_counterexample`: sharpness witness confirming
  that omitting `U` in Section 4.1.2, Eq. (58) alters the optimal vector on the same instance
  with `y = ![1, 0]`.
* `Papers.arxiv_2310_15310.erratum_dft_self_inversion_counterexample`: sharpness witness on
  `dftMatrix 1 1` showing `Fᴴ ≠ F⁻¹` while `F * Fᴴ = 2 • 1`, confirming necessity of the `1 / M`
  factor in Section 2.1, Eq. (5).
* `Papers.arxiv_2310_15310.erratum_searle_diag_inversion_counterexample`: sharpness witness on
  `M = 4` positive modified Fejér weights showing `(1 / M) • W⁻¹ ≠ M • W` (in contrast to the
  valid `(1 / M) W⁻¹ = (M W)⁻¹` in Section 4.1.1), while confirming the Searle identity.
* `Papers.arxiv_2310_15310.erratum_normal_swap_counterexample`: refutes `Aᴴ * A = A * Aᴴ`
  (Section 4.1, Eq. (46)) on `ndftTypeIMatrix 1 2 ![1 / 4, 1 / 2]`.
* `Papers.arxiv_2310_15310.erratum_hessian_eq_zero_counterexample`: refutes Section 4.2, Eq. (61)
  (`A A^H W_k + I_N`) on `dftMatrix 1 1` with Fejér weights `W = (1 / 2) • 1` (true second Fréchet
  derivative `8` vs `2`), while also witnessing `8 ≠ 0`, `-W⁻¹ ≠ 2 • 1`, and unconditional
  non-equispaced positive definiteness of `W₁⁻¹ + A₁ * A₁ᴴ`.
* `Papers.arxiv_2310_15310.erratum_appA_missing_M_counterexample`: refutes the unscaled sum in
  Appendix A (Eqs. (65)–(66)).
* `Papers.arxiv_2310_15310.erratum_appA_missing_le_counterexample`: refutes `A * Aᴴ = M I_N` when
  `N > M` (Appendix A, Eq. (70)) on `dftMatrix 1 2`.
* `Papers.arxiv_2310_15310.erratum_appA_conjTranspose_mul_self_counterexample`: sharpness witness
  showing that for rectangular `dftMatrix 2 1` (`N = 2 < M = 4`), `A * Aᴴ = 4 • 1` holds
  (matching Appendix A, Eq. (70)) whereas `Aᴴ * A` has nonzero off-diagonal entries.
* `Papers.arxiv_2310_15310.erratum_appB_geom_and_eval_counterexample`: refutes the `θ = 0`
  evaluation (`z = 1` vs `4`), the geometric-sum formula Eq. (73), and `exp (-I * θ * M / 2) = -1`
  (prose after Eq. (74)) at `M = 4`.
* `Papers.arxiv_2310_15310.erratum_sobolev_osc_norm_counterexample`: witnesses the oscillatory-norm
  collapse of `sobolevKernelLiteral` and its disagreement with `sobolevKernel` (Section 2.5,
  Eqs. (21) & (23)).

## Source correspondence

* `main.tex` (`arXiv:2310.15310v3`):
  * Section 2.1, Eq. (5) (sharpness of `1 / M`): `erratum_dft_self_inversion_counterexample`.
  * Section 2.5, Eqs. (21) & (23): `erratum_sobolev_osc_norm_counterexample`.
  * Section 4.1, Eq. (46): `erratum_normal_swap_counterexample`.
  * Section 4.1.1 (sharpness of `(M W_k)⁻¹` vs `M W_k`):
    `erratum_searle_diag_inversion_counterexample`.
  * Section 4.1.2, Eqs. (57)–(58) (sharpness of the right factor `U`):
    `erratum_subkail_missing_U_counterexample`, `erratum_final_missing_U_counterexample`.
  * Section 4.2, Eq. (61): `erratum_hessian_eq_zero_counterexample`.
  * Appendices A–B, Eqs. (65)–(74): `erratum_appA_missing_M_counterexample`,
    `erratum_appA_missing_le_counterexample`, `erratum_appA_conjTranspose_mul_self_counterexample`,
    `erratum_appB_geom_and_eval_counterexample`.

## Formalization notes

* Each witness in this module pairs a concrete intended-domain evaluation on `ndftTypeIMatrix`,
  `dftMatrix`, or Fejér/Sobolev weights with the corresponding theorem in `Transforms`, `Kernels`,
  `Optimization`, or `Orthogonality`.
-/

@[expose] public section

open scoped Matrix ComplexOrder InnerProductSpace

namespace Papers.arxiv_2310_15310

section KailathMissingU

private lemma nonEquispaced_one_third_entries :
    let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
    A 0 0 = 1 ∧
      A 0 1 = Complex.exp (Real.pi / 3 * Complex.I) ∧
      A 1 0 = 1 ∧
      A 1 1 = 1 := by
  intro A
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A]; simp [ndftTypeIMatrix_apply, centeredIdx_apply]
  · dsimp only [A]
    rw [ndftTypeIMatrix_apply]
    congr 1
    simp only [centeredIdx_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_sub,
      Int.cast_neg, Int.cast_one, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.ofReal_div,
      Complex.ofReal_one, Complex.ofReal_ofNat]
    ring
  · dsimp only [A]; simp [ndftTypeIMatrix_apply, centeredIdx_apply]
  · dsimp only [A]; simp [ndftTypeIMatrix_apply, centeredIdx_apply]

private lemma nonEquispaced_one_third_gram_entries :
    let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
    (A * Aᴴ) 0 0 = 2 ∧
      (A * Aᴴ) 0 1 = 1 + Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) ∧
      (A * Aᴴ) 1 0 = 1 + Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) ∧
      (A * Aᴴ) 1 1 = 2 := by
  intro A
  have hent := nonEquispaced_one_third_entries
  dsimp only at hent
  have hent01 : A 0 1 = Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using hent.2.1
  have hconj : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) *
      star (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg, ← Complex.exp_add]
    norm_num
  have hstar : star (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 0 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 0) +
      ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 1 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 1) = 2
    rw [hent.1, hent.2.1, star_one, mul_one]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat, one_add_mul] using
      congrArg (1 + ·) hconj |>.trans (by norm_num)
  · dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 0 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 0) +
      ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 1 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 1) = _
    rw [hent.1, hent.2.1, hent.2.2.1, hent.2.2.2, star_one, one_mul, mul_one]
    simp [Complex.ofReal_div, Complex.ofReal_ofNat]
  · dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 0 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 0) +
      ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 1 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 0 1) = _
    rw [hent.1, hent.2.1, hent.2.2.1, hent.2.2.2, star_one, mul_one, one_mul]
    simpa only [Complex.ofReal_div, Complex.ofReal_ofNat] using congrArg (1 + ·) hstar
  · dsimp only [A]
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    change ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 0 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 0) +
      ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 1 *
        star (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] 1 1) = 2
    rw [hent.2.2.1, hent.2.2.2, star_one, mul_one]
    norm_num

private lemma nonEquispaced_one_third_gram_ne :
    let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
    A * Aᴴ ≠ ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) := by
  intro A hEq
  have h01 := congrFun (congrFun hEq 0) 1
  have hg := nonEquispaced_one_third_gram_entries
  dsimp only at hg
  rw [show A = ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] from rfl, hg.2.1, Matrix.smul_apply,
    Matrix.one_apply_ne (by decide), smul_zero] at h01
  have hre := congrArg Complex.re h01
  rw [Complex.add_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_pi_div_three,
    Complex.zero_re] at hre
  norm_num at hre

private lemma kailath_leftFactor_isUnit {M N : Type*} [Fintype M] [Fintype N] [LinearOrder N]
    {W : Matrix N N ℂ} (hW : W.PosDef) {A : Matrix N M ℂ} {L U : Matrix N N ℂ}
    (hL : L.IsUnitLowerTriangular) (hLU : A * Aᴴ = L * U) :
    IsUnit (W * L * (1 + U * W * L)⁻¹) := by
  have hLu : IsUnit L := ⟨⟨L, L⁻¹, hL.mul_inv, hL.inv_mul⟩, rfl⟩
  have hC : IsUnit (1 + U * W * L) := isUnit_one_add_mul_mul_of_posSemidef hW.posSemidef hLU
  have hC_det : IsUnit (1 + U * W * L).det := (Matrix.isUnit_iff_isUnit_det _).mp hC
  have hCinv : IsUnit (1 + U * W * L)⁻¹ :=
    ⟨⟨(1 + U * W * L)⁻¹, 1 + U * W * L, Matrix.nonsing_inv_mul _ hC_det,
      Matrix.mul_nonsing_inv _ hC_det⟩, rfl⟩
  exact (hW.isUnit.mul hLu).mul hCinv

/-- **Sharpness of the right factor `U` in Kailath/LU (Section 4.1.2, Eq. (57))**: on the `2 × 2`
non-equispaced NDFT matrix `A = ndftTypeIMatrix 1 2 ![0, 1 / 3]` with positive Sobolev diagonal
weights `W` and canonical unpivoted `LU` factors `L = nonEquispacedLower A`,
`U = nonEquispacedUpper A`, all standing hypotheses and Eq. (57) hold, whereas omitting the right
factor `U` fails. -/
theorem erratum_subkail_missing_U_counterexample :
    let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
    let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.diagonal fun k ↦ (sobolevTrigWeight 1 1 (1 / 100) (centeredIdx 1 k) : ℂ)
    let L := nonEquispacedLower A
    let U := nonEquispacedUpper A
    W.PosDef ∧
      L.IsUnitLowerTriangular ∧
      U.IsUpperTriangular ∧
      A * Aᴴ = L * U ∧
      A * Aᴴ ≠ ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) ∧
      (W⁻¹ + L * U)⁻¹ = W - W * L * (1 + U * W * L)⁻¹ * U * W ∧
      (W⁻¹ + L * U)⁻¹ ≠ W - W * L * (1 + U * W * L)⁻¹ * W := by
  intro A W L U
  have hW : W.PosDef := posDef_diagonal_ofReal_iff.mpr fun k ↦
    sobolevTrigWeight_pos one_pos 1 (by norm_num : (0 : ℝ) < 1 / 100) (centeredIdx_mem_Ico 1 k)
  obtain ⟨hL, hU, hLU⟩ := nonEquispacedLower_nonEquispacedUpper_spec A
  have hKail : (W⁻¹ + L * U)⁻¹ = W - W * L * (1 + U * W * L)⁻¹ * U * W := by
    rw [← hLU]
    exact posDef_inv_add_lu_eq_kailath hW hLU
  refine ⟨hW, hL, hU, hLU, nonEquispaced_one_third_gram_ne, hKail, ?_⟩
  intro hEq
  rw [hKail] at hEq
  have hsub : W * L * (1 + U * W * L)⁻¹ * U * W = W * L * (1 + U * W * L)⁻¹ * W := by
    have hneg : -(W * L * (1 + U * W * L)⁻¹ * U * W) = -(W * L * (1 + U * W * L)⁻¹ * W) := by
      simpa only [sub_eq_add_neg] using add_left_cancel hEq
    exact neg_inj.mp hneg
  have hP : IsUnit (W * L * (1 + U * W * L)⁻¹) := kailath_leftFactor_isUnit hW hL hLU
  have hPU : (W * L * (1 + U * W * L)⁻¹ * U) * W = (W * L * (1 + U * W * L)⁻¹ * 1) * W := by
    simpa only [Matrix.mul_one] using hsub
  have hPU' := hW.isUnit.mul_right_cancel hPU
  have hU1 : U = 1 := hP.mul_left_cancel hPU'
  have hL_eq : A * Aᴴ = L := by
    rw [show U = nonEquispacedUpper A from rfl] at hU1
    rw [hLU, hU1, Matrix.mul_one]
  have hL_herm : L.IsHermitian := by
    rw [← hL_eq]
    exact (Matrix.posSemidef_self_mul_conjTranspose A).isHermitian
  have hL1 : L = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [show L = nonEquispacedLower A from rfl, hL.apply_of_lt hij, Matrix.one_apply_ne hij.ne]
    · rw [show L = nonEquispacedLower A from rfl, hL.apply_diag i, Matrix.one_apply_eq]
    · have hij' : L j i = 0 := hL.apply_of_lt hji
      rw [← hL_herm.apply i j, hij', star_zero, Matrix.one_apply_ne hji.ne']
  have h00 := congrFun (congrFun (hL_eq.trans hL1) 0) 0
  have hg := nonEquispaced_one_third_gram_entries
  dsimp only at hg
  rw [show A = ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3] from rfl, hg.1, Matrix.one_apply_eq] at h00
  norm_num at h00

/-- **Sharpness of the right factor `U` in the optimal iNFFT solve (Section 4.1.2, Eq. (58))**:
with the same non-equispaced `2 × 2` NDFT matrix `A`, positive Sobolev weights `W`, `LU` factors
`L`, `U`, and observation vector `y = ![1, 0]`, the true solution `(W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y)`
disagrees with `(W - W * L * (1 + U * W * L)⁻¹ * W) *ᵥ (A *ᵥ y)`. -/
theorem erratum_final_missing_U_counterexample :
    let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]
    let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.diagonal fun k ↦ (sobolevTrigWeight 1 1 (1 / 100) (centeredIdx 1 k) : ℂ)
    let L := nonEquispacedLower A
    let U := nonEquispacedUpper A
    let y : Fin 2 → ℂ := ![1, 0]
    (W⁻¹ + A * Aᴴ)⁻¹ *ᵥ (A *ᵥ y) ≠ (W - W * L * (1 + U * W * L)⁻¹ * W) *ᵥ (A *ᵥ y) := by
  intro A W L U y hEq
  have hW : W.PosDef := posDef_diagonal_ofReal_iff.mpr fun k ↦
    sobolevTrigWeight_pos one_pos 1 (by norm_num : (0 : ℝ) < 1 / 100) (centeredIdx_mem_Ico 1 k)
  obtain ⟨hL, hU, hLU⟩ := nonEquispacedLower_nonEquispacedUpper_spec A
  rw [nonEquispaced_infft_sol_eq_kailath hW hLU y] at hEq
  have hsub : (W * L * (1 + U * W * L)⁻¹ * U * W) *ᵥ (A *ᵥ y) =
      (W * L * (1 + U * W * L)⁻¹ * W) *ᵥ (A *ᵥ y) := by
    simp only [Matrix.sub_mulVec] at hEq
    exact neg_inj.mp (add_left_cancel hEq)
  have hP : IsUnit (W * L * (1 + U * W * L)⁻¹) := kailath_leftFactor_isUnit hW hL hLU
  have hP_det : IsUnit (W * L * (1 + U * W * L)⁻¹).det := (Matrix.isUnit_iff_isUnit_det _).mp hP
  have hPmul : (W * L * (1 + U * W * L)⁻¹) *ᵥ (U *ᵥ (W *ᵥ (A *ᵥ y))) =
      (W * L * (1 + U * W * L)⁻¹) *ᵥ (W *ᵥ (A *ᵥ y)) := by
    simpa only [Matrix.mulVec_mulVec, Matrix.mul_assoc] using hsub
  have hUW : U *ᵥ (W *ᵥ (A *ᵥ y)) = W *ᵥ (A *ᵥ y) := by
    let P := W * L * (1 + U * W * L)⁻¹
    have hPmul' : P *ᵥ (U *ᵥ (W *ᵥ (A *ᵥ y))) = P *ᵥ (W *ᵥ (A *ᵥ y)) := hPmul
    calc U *ᵥ (W *ᵥ (A *ᵥ y))
        = (P⁻¹ * P) *ᵥ (U *ᵥ (W *ᵥ (A *ᵥ y))) := by
            rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]
      _ = P⁻¹ *ᵥ (P *ᵥ (U *ᵥ (W *ᵥ (A *ᵥ y)))) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = P⁻¹ *ᵥ (P *ᵥ (W *ᵥ (A *ᵥ y))) := by rw [hPmul']
      _ = (P⁻¹ * P) *ᵥ (W *ᵥ (A *ᵥ y)) := Matrix.mulVec_mulVec _ _ _
      _ = W *ᵥ (A *ᵥ y) := by rw [Matrix.nonsing_inv_mul _ hP_det, Matrix.one_mulVec]
  have hAy : A *ᵥ y = fun _ ↦ 1 := by
    ext k
    have hent := nonEquispaced_one_third_entries
    dsimp only at hent
    rw [Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two]
    fin_cases k
    · change A 0 0 * y 0 + A 0 1 * y 1 = 1
      dsimp only [A, y]
      rw [hent.1]
      simp
    · change A 1 0 * y 0 + A 1 1 * y 1 = 1
      dsimp only [A, y]
      rw [hent.2.2.1]
      simp
  have hrow1 := congrFun hUW 1
  rw [hAy, Matrix.mulVec_apply_eq_sum, Fin.sum_univ_two,
    show U 1 0 = 0 from hU (by decide : (0 : Fin (2 * 1)) < 1), zero_mul, zero_add] at hrow1
  have hW1 : (W *ᵥ fun _ ↦ (1 : ℂ)) 1 ≠ 0 := by
    rw [Matrix.mulVec_diagonal]
    simp only [mul_one]
    exact Complex.ofReal_ne_zero.mpr
      (sobolevTrigWeight_pos one_pos 1 (by norm_num : (0 : ℝ) < 1 / 100)
        (centeredIdx_mem_Ico 1 1)).ne'
  have hU11 : U 1 1 = 1 := by
    have hmul : U 1 1 * (W *ᵥ fun _ ↦ (1 : ℂ)) 1 = 1 * (W *ᵥ fun _ ↦ (1 : ℂ)) 1 := by
      simpa only [one_mul] using hrow1
    exact mul_right_cancel₀ hW1 hmul
  have hg := nonEquispaced_one_third_gram_entries
  dsimp only at hg
  have h00 := congrFun (congrFun hLU 0) 0
  have h01 := congrFun (congrFun hLU 0) 1
  have h10 := congrFun (congrFun hLU 1) 0
  have h11 := congrFun (congrFun hLU 1) 1
  dsimp only [A, L, U] at h00 h01 h10 h11 hL hU hU11
  rw [hg.1, Matrix.mul_apply, Fin.sum_univ_two] at h00
  rw [hg.2.1, Matrix.mul_apply, Fin.sum_univ_two] at h01
  rw [hg.2.2.1, Matrix.mul_apply, Fin.sum_univ_two] at h10
  rw [hg.2.2.2, Matrix.mul_apply, Fin.sum_univ_two] at h11
  rw [hL.apply_diag 0, show nonEquispacedLower (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]) 0 1 = 0
    from hL.apply_of_lt (by decide : (0 : Fin (2 * 1)) < 1),
    show nonEquispacedUpper (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]) 1 0 = 0
    from hU (by decide : (0 : Fin (2 * 1)) < 1),
    one_mul, zero_mul, add_zero] at h00
  rw [hL.apply_diag 0, show nonEquispacedLower (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]) 0 1 = 0
    from hL.apply_of_lt (by decide : (0 : Fin (2 * 1)) < 1),
    one_mul, zero_mul, add_zero] at h01
  rw [hL.apply_diag 1, show nonEquispacedUpper (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]) 1 0 = 0
    from hU (by decide : (0 : Fin (2 * 1)) < 1),
    mul_zero, add_zero] at h10
  rw [hL.apply_diag 1, one_mul] at h11
  have hL10 : nonEquispacedLower (ndftTypeIMatrix 1 2 ![0, (1 : ℝ) / 3]) 1 0 =
      (1 + Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I))) / 2 := by
    rw [← h00, mul_comm] at h10
    rw [mul_comm Complex.I] at h10
    exact eq_div_of_mul_eq (by norm_num) h10.symm
  rw [← h01, hL10, hU11] at h11
  have hprod : (1 + Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I))) *
      (1 + Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) = 3 := by
    have hmul_exp : Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) *
        Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
    have hcos : Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) +
        Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) = 1 := by
      have hconj : Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
          (starRingEnd ℂ) (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) := by
        rw [← Complex.exp_conj]
        simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
      have hsum : Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) +
          (starRingEnd ℂ) (Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) =
          ((2 * Real.cos (Real.pi / 3) : ℝ) : ℂ) := by
        rw [Complex.add_conj, Complex.exp_ofReal_mul_I_re]
      rw [hconj, add_comm, hsum, Real.cos_pi_div_three]
      norm_num
    calc (1 + Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I))) *
          (1 + Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I))
        = 1 + (Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) +
            Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) +
            Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) *
              Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by ring
      _ = 1 + 1 + 1 := by rw [hcos, hmul_exp]
      _ = 3 := by norm_num
  have h2 : (2 : ℂ) = 3 / 2 + 1 := by
    calc (2 : ℂ)
        = (1 + Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I))) / 2 *
            (1 + Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I)) + 1 := h11
      _ = ((1 + Complex.exp (-(((Real.pi / 3 : ℝ) : ℂ) * Complex.I))) *
            (1 + Complex.exp (((Real.pi / 3 : ℝ) : ℂ) * Complex.I))) / 2 + 1 := by ring
      _ = 3 / 2 + 1 := by rw [hprod]
  norm_num at h2

end KailathMissingU

section DFTAndSearle

/-- **Sharpness of the `1 / M` factor in DFT self-inversion (Section 2.1, Eq. (5))**: for
`F = dftMatrix 1 1` (`M = 2`), `F * Fᴴ = 2 • 1` holds, whereas `Fᴴ ≠ F⁻¹` (at `(1, 1)`,
`Fᴴ 1 1 = 1 ≠ 1 / 2 = F⁻¹ 1 1`), confirming why Eq. (5) requires `(1 / M) Fᴴ = F⁻¹`. -/
theorem erratum_dft_self_inversion_counterexample :
    let F := dftMatrix 1 1
    F * Fᴴ = ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) ∧
      Fᴴ 1 1 = 1 ∧
      F⁻¹ 1 1 = 1 / 2 ∧
      Fᴴ ≠ F⁻¹ := by
  intro F
  have hF : F * Fᴴ = ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) := by
    simpa only [Nat.mul_one] using
      dftMatrix_mul_conjTranspose_eq_smul_one (m0 := 1) (n0 := 1) le_rfl
  have hH11 : Fᴴ 1 1 = 1 := by
    simp [F, centeredIdx_apply]
  have hI11 : F⁻¹ 1 1 = 1 / 2 := by
    rw [show F⁻¹ = idftMatrix 1 1 from dftMatrix_inv_eq_idftMatrix one_pos, idftMatrix_apply]
    simp [centeredIdx_apply]
  refine ⟨hF, hH11, hI11, ?_⟩
  intro hEq
  have h11 := congrFun (congrFun hEq 1) 1
  rw [hH11, hI11] at h11
  norm_num at h11

/-- **Sharpness of the diagonal Searle step (Section 4.1.1)**: for `M = 4` (`m0 = 2, n0 = 2`) and
positive modified Fejér diagonal weights `W`, `W.PosDef` and the Searle identity
`(W⁻¹ + 4 • 1)⁻¹ = (4 • W + 1)⁻¹ * W` hold, whereas `((4 : ℂ)⁻¹) • W⁻¹ ≠ (4 : ℂ) • W`
(at `(0, 0)`, the LHS is `2` while the RHS is `1 / 2`), contrasting with the valid identity
`(1 / M) W⁻¹ = (M W)⁻¹` in Section 4.1.1. -/
theorem erratum_searle_diag_inversion_counterexample :
    let W : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ :=
      Matrix.diagonal fun k ↦ (modifiedFejerWeight 2 (centeredIdx 2 k) : ℂ)
    W.PosDef ∧
      (((4 : ℂ)⁻¹) • W⁻¹) 0 0 = 2 ∧
      ((4 : ℂ) • W) 0 0 = 1 / 2 ∧
      ((4 : ℂ)⁻¹) • W⁻¹ ≠ (4 : ℂ) • W ∧
      (W⁻¹ + (4 : ℂ) • 1)⁻¹ = ((4 : ℂ) • W + 1)⁻¹ * W := by
  intro W
  have hw_pos : ∀ k : Fin (2 * 2), 0 < modifiedFejerWeight 2 (centeredIdx 2 k) := fun k ↦
    modifiedFejerWeight_pos (by decide) (centeredIdx_mem_Ico 2 k)
  have hW : W.PosDef := posDef_diagonal_ofReal_iff.mpr hw_pos
  have hw0 : modifiedFejerWeight 2 (centeredIdx 2 0) = 1 / 8 := by
    rw [modifiedFejerWeight_def, centeredIdx_apply]
    norm_num
  have hWinv : W⁻¹ = Matrix.diagonal fun k ↦ ((modifiedFejerWeight 2 (centeredIdx 2 k) : ℂ)⁻¹) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [show W = Matrix.diagonal fun k ↦ (modifiedFejerWeight 2 (centeredIdx 2 k) : ℂ) from rfl,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    exact congrArg Matrix.diagonal (funext fun k ↦
      mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr (hw_pos k).ne'))
  have hL00 : (((4 : ℂ)⁻¹) • W⁻¹) 0 0 = 2 := by
    rw [Matrix.smul_apply, hWinv, Matrix.diagonal_apply_eq, hw0]
    norm_num
  have hR00 : ((4 : ℂ) • W) 0 0 = 1 / 2 := by
    rw [Matrix.smul_apply]
    simp only [W, Matrix.diagonal_apply_eq, hw0]
    norm_num
  have hne : ((4 : ℂ)⁻¹) • W⁻¹ ≠ (4 : ℂ) • W := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [hL00, hR00] at h00
    norm_num at h00
  have hSearle : (W⁻¹ + (4 : ℂ) • 1)⁻¹ = ((4 : ℂ) • W + 1)⁻¹ * W := by
    simpa only [Complex.ofReal_ofNat] using
      searle_inv_add_smul_one_eq_inv_mul hW (by norm_num : (0 : ℝ) ≤ 4)
  exact ⟨hW, hL00, hR00, hne, hSearle⟩

end DFTAndSearle

section NormalSwapAndHessian

/-- **Normal-matrix swap discrepancy (Section 4.1, Eq. (46))**: for the `2 × 2` non-equispaced
NDFT matrix `A = ndftTypeIMatrix 1 2 ![1 / 4, 1 / 2]`,
`(A * Aᴴ) 0 1 - (Aᴴ * A) 0 1 = Complex.I - 1 ≠ 0`, so `Aᴴ * A ≠ A * Aᴴ`. -/
theorem erratum_normal_swap_counterexample :
    let A : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![1 / 4, 1 / 2]
    (A * Aᴴ) 0 1 - (Aᴴ * A) 0 1 = Complex.I - 1 ∧
      (A * Aᴴ) 0 1 - (Aᴴ * A) 0 1 ≠ 0 ∧
      Aᴴ * A ≠ A * Aᴴ := by
  intro A
  have hA00 : A 0 0 = Complex.exp (Real.pi / 4 * Complex.I) := by
    dsimp only [A]
    rw [ndftTypeIMatrix_apply]
    congr 1
    simp only [centeredIdx_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_sub,
      Int.cast_neg, Int.cast_one, Matrix.cons_val_zero, Complex.ofReal_div, Complex.ofReal_one,
      Complex.ofReal_ofNat]
    ring
  have hA01 : A 0 1 = Complex.I := by
    dsimp only [A]
    rw [ndftTypeIMatrix_apply]
    have hexp : -2 * Real.pi * Complex.I *
        ((centeredIdx 1 0 : ℂ) *
          ((![(1 / 4 : ℝ), 1 / 2] : Fin 2 → ℝ) 1 / ((2 : ℝ) : ℂ))) =
        Real.pi / 2 * Complex.I := by
      simp only [centeredIdx_apply, Fin.val_zero, Nat.cast_zero, Nat.cast_one, zero_sub,
        Int.cast_neg, Int.cast_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    rw [hexp, Complex.exp_pi_div_two_mul_I]
  have hA10 : A 1 0 = 1 := by dsimp only [A]; simp [ndftTypeIMatrix_apply, centeredIdx_apply]
  have hA11 : A 1 1 = 1 := by dsimp only [A]; simp [ndftTypeIMatrix_apply, centeredIdx_apply]
  have hAH00 : Aᴴ 0 0 = Complex.exp (-(Real.pi / 4 * Complex.I)) := by
    rw [Matrix.conjTranspose_apply, hA00, Complex.star_def, ← Complex.exp_conj]
    simp only [map_mul, map_div₀, map_ofNat, Complex.conj_ofReal, Complex.conj_I, mul_neg]
  have hdiff : (A * Aᴴ) 0 1 - (Aᴴ * A) 0 1 = Complex.I - 1 := by
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    have hAAH : A 0 0 * Aᴴ 0 1 + A 0 1 * Aᴴ 1 1 =
        Complex.exp (Real.pi / 4 * Complex.I) + Complex.I := by
      simp only [Matrix.conjTranspose_apply, hA00, hA01, hA10, hA11, star_one, mul_one]
    have hAHA : Aᴴ 0 0 * A 0 1 + Aᴴ 0 1 * A 1 1 =
        Complex.exp (-(Real.pi / 4 * Complex.I)) * Complex.I + 1 := by
      have hAH01 : Aᴴ 0 1 = 1 := by
        simp only [Matrix.conjTranspose_apply, hA10, star_one]
      rw [hAH00, hA01, hAH01, hA11, mul_one]
    have hprod : Complex.exp (-(Real.pi / 4 * Complex.I)) * Complex.I =
        Complex.exp (Real.pi / 4 * Complex.I) := by
      nth_rewrite 2 [← Complex.exp_pi_div_two_mul_I]
      rw [← Complex.exp_add]
      congr 1
      ring
    rw [hAAH, hAHA, hprod]
    ring
  have hne0 : (A * Aᴴ) 0 1 - (Aᴴ * A) 0 1 ≠ 0 := by
    rw [hdiff]
    intro h0
    have him := congrArg Complex.im h0
    simp at him
  refine ⟨hdiff, hne0, ?_⟩
  intro hEq
  apply hne0
  rw [congrFun (congrFun hEq 0) 1, sub_self]

/-- **Second-derivative test discrepancy (Section 4.2, Eq. (61))**: on `dftMatrix 1 1` (`A * Aᴴ =
2 • 1`) with modified Fejér weights `W` (`= (1 / 2) • 1`), `y = ![1, 3]`, `fhat = 0`, and
`v = WithLp.toLp 2 ![1, 0]`, `W.PosDef` holds, and the true second Fréchet derivative evaluates to
`8`, disagreeing with the quadratic form of Eq. (61)'s `A Aᴴ W + 1 = 2 • W + 1` (which evaluates to
`2`) as well as `0`, and `-W⁻¹ ≠ 2 • 1`; moreover, for the non-equispaced Sobolev pair `(W₁, A₁)`,
`(W₁⁻¹ + A₁ * A₁ᴴ).PosDef` holds unconditionally. -/
theorem erratum_hessian_eq_zero_counterexample :
    let W : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.diagonal fun k ↦ (modifiedFejerWeight 1 (centeredIdx 1 k) : ℂ)
    let A := dftMatrix 1 1
    let y : Fin 2 → ℂ := ![1, 3]
    let fhat : EuclideanSpace ℂ (Fin 2) := 0
    let v : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let A₁ : Matrix (Fin (2 * 1)) (Fin 2) ℂ := ndftTypeIMatrix 1 2 ![1 / 4, 1 / 2]
    let W₁ : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ :=
      Matrix.diagonal fun k ↦ (sobolevTrigWeight 1 1 (1 / 100) (centeredIdx 1 k) : ℂ)
    W.PosDef ∧
      fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℂ (Fin 2) ↦ infftObjective W A y x.ofLp))
          fhat v v = 8 ∧
      fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℂ (Fin 2) ↦ infftObjective W A y x.ofLp))
          fhat v v ≠ 0 ∧
      RCLike.re ⟪WithLp.toLp 2 (((2 : ℂ) • W + 1) *ᵥ v.ofLp), v⟫_ℂ = 2 ∧
      fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℂ (Fin 2) ↦ infftObjective W A y x.ofLp))
          fhat v v ≠ RCLike.re ⟪WithLp.toLp 2 (((2 : ℂ) • W + 1) *ᵥ v.ofLp), v⟫_ℂ ∧
      -W⁻¹ ≠ (2 : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) ∧
      W₁.PosDef ∧
      (W₁⁻¹ + A₁ * A₁ᴴ).PosDef := by
  intro W A y fhat v A₁ W₁
  have hW : W.PosDef := posDef_diagonal_ofReal_iff.mpr fun k ↦
    modifiedFejerWeight_pos one_pos (centeredIdx_mem_Ico 1 k)
  have hw : ∀ k : Fin (2 * 1), modifiedFejerWeight 1 (centeredIdx 1 k) = 1 / 2 := by
    intro k
    fin_cases k <;> norm_num [modifiedFejerWeight_def, centeredIdx_apply]
  have hWeq : W = (1 / 2 : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) := by
    ext i j
    rcases eq_or_ne i j with rfl | hij
    · dsimp only [W]
      rw [Matrix.diagonal_apply_eq, hw i]
      norm_num
    · simp [W, hij]
  have hWinv : W⁻¹ = (2 : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [hWeq, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
    norm_num
  have hhess :
      fderiv ℝ (fderiv ℝ (fun x : EuclideanSpace ℂ (Fin 2) ↦ infftObjective W A y x.ofLp))
          fhat v v = 8 := by
    rw [fderiv_fderiv_infftObjective_eq hW.isHermitian A y fhat,
      infftHessianCLM_equispaced_apply le_rfl W v v, hWinv]
    have hsmul : ((2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((2 * 1 : ℕ) : ℂ) • 1) *ᵥ v.ofLp =
        (4 : ℂ) • v.ofLp := by
      have hmat : (2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + ((2 * 1 : ℕ) : ℂ) • 1 =
          (4 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [← add_smul]
        norm_num
      rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hsmul, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    simp only [dotProduct, v]
    rw [Fin.sum_univ_two]
    norm_num
  have hMW : RCLike.re ⟪WithLp.toLp 2 (((2 : ℂ) • W + 1) *ᵥ v.ofLp), v⟫_ℂ = 2 := by
    have hmat : (2 : ℂ) • W + 1 = (2 : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) := by
      rw [hWeq, smul_smul]
      norm_num [two_smul]
    rw [hmat, Matrix.smul_mulVec, Matrix.one_mulVec, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct_comm]
    simp only [dotProduct, v]
    rw [Fin.sum_univ_two]
    norm_num
  have hneg : -W⁻¹ ≠ (2 : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) := by
    intro hEq
    have h00 := congrFun (congrFun hEq 0) 0
    rw [Matrix.neg_apply, hWinv, Matrix.smul_apply, Matrix.one_apply_eq] at h00
    norm_num at h00
  have hW₁ : W₁.PosDef := posDef_diagonal_ofReal_iff.mpr fun k ↦
    sobolevTrigWeight_pos one_pos 1 (by norm_num : (0 : ℝ) < 1 / 100) (centeredIdx_mem_Ico 1 k)
  refine ⟨hW, hhess, ?_, hMW, ?_, hneg, hW₁, posDef_inv_add_self_mul_conjTranspose hW₁ A₁⟩
  · rw [hhess]; norm_num
  · rw [hhess, hMW]; norm_num

end NormalSwapAndHessian

section AppendicesAB

/-- **Appendix A omitted `1 / M` scaling (Appendix A, Eqs. (65)–(66))**: at `m0 = 1, n0 = 1`,
`k_f = ⟨0, _⟩`, `k_a = ⟨1, _⟩`, the unscaled sum printed in Appendix A equals `2 ≠ 0`. -/
theorem erratum_appA_missing_M_counterexample :
    let k_f : Fin (2 * 1) := ⟨0, by decide⟩
    let k_a : Fin (2 * 1) := ⟨1, by decide⟩
    ∑ j ∈ Finset.Ico (-1 : ℤ) 1,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
          ((centeredIdx 1 k_a - centeredIdx 1 k_f : ℤ) : ℂ)) = 2 ∧
      ∑ j ∈ Finset.Ico (-1 : ℤ) 1,
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
          ((centeredIdx 1 k_a - centeredIdx 1 k_f : ℤ) : ℂ)) ≠ 0 := by
  intro k_f k_a
  have hIco : Finset.Ico (-1 : ℤ) 1 = {-1, 0} := by decide
  have hk : centeredIdx 1 k_a - centeredIdx 1 k_f = 1 := by
    simp [k_f, k_a, centeredIdx_apply]
  have hsum :
      ∑ j ∈ Finset.Ico (-1 : ℤ) 1,
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) *
            ((centeredIdx 1 k_a - centeredIdx 1 k_f : ℤ) : ℂ)) = 2 := by
    rw [hIco, Finset.sum_pair (by decide), hk]
    simp only [Int.cast_neg, Int.cast_one, Int.cast_zero, mul_one, mul_zero, Complex.exp_zero]
    rw [show 2 * Real.pi * Complex.I * (-1 : ℂ) =
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  exact ⟨hsum, by rw [hsum]; norm_num⟩

/-- **Appendix A omitted rank threshold `N ≤ M` (Appendix A, Eq. (70))**: for `m0 = 1, n0 = 2`
(`M = 2 < N = 4`), `(dftMatrix 1 2 * (dftMatrix 1 2)ᴴ) 0 2 = 2 ≠ 0`, refuting `A * Aᴴ = M I_N` when
`N > M`. -/
theorem erratum_appA_missing_le_counterexample :
    (dftMatrix 1 2 * (dftMatrix 1 2)ᴴ) 0 2 = 2 ∧
      dftMatrix 1 2 * (dftMatrix 1 2)ᴴ ≠
        ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
  have h02 : (dftMatrix 1 2 * (dftMatrix 1 2)ᴴ) 0 2 = 2 := by
    rw [dftMatrix_mul_conjTranspose_apply, Fin.sum_univ_two]
    have h0 : centeredIdx 2 0 = -2 := by simp [centeredIdx_apply]
    have h2 : centeredIdx 2 2 = 0 := by simp [centeredIdx_apply]
    have hj0 : centeredIdx 1 0 = -1 := by simp [centeredIdx_apply]
    have hj1 : centeredIdx 1 1 = 0 := by simp [centeredIdx_apply]
    rw [h0, h2, hj0, hj1]
    have hexp : 2 * Real.pi * Complex.I * (((0 - (-2 : ℤ) : ℤ) : ℂ)) *
        (((-1 : ℤ) : ℂ) / ((2 * 1 : ℕ) : ℂ)) =
        (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      push_cast
      ring
    simp only [hexp, Complex.exp_int_mul_two_pi_mul_I]
    norm_num
  have hne : dftMatrix 1 2 * (dftMatrix 1 2)ᴴ ≠
      ((2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
    simpa only [Nat.mul_one] using
      dftMatrix_mul_conjTranspose_ne_smul_one_of_lt (by decide : 0 < 1) (by decide : 1 < 2)
  exact ⟨h02, hne⟩

/-- **Appendix A sharpness of `A * Aᴴ` vs `Aᴴ * A` (Appendix A, Eq. (70))**: for
`A = dftMatrix 2 1` (`2 × 4`, `n0 = 1 < m0 = 2`, `M = 4`), `A * Aᴴ = 4 • 1` holds (matching
Eq. (70)), whereas `(Aᴴ * A) 0 1 = 1 + Complex.I ≠ 0`, so `Aᴴ * A ≠ 4 • 1`. -/
theorem erratum_appA_conjTranspose_mul_self_counterexample :
    let A := dftMatrix 2 1
    A * Aᴴ = ((2 * 2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) ∧
      (Aᴴ * A) ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 + Complex.I ∧
      Aᴴ * A ≠ ((2 * 2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 2)) (Fin (2 * 2)) ℂ) := by
  intro A
  have hAAH : A * Aᴴ = ((2 * 2 : ℕ) : ℂ) • (1 : Matrix (Fin (2 * 1)) (Fin (2 * 1)) ℂ) :=
    dftMatrix_mul_conjTranspose_eq_smul_one (by decide : 1 ≤ 2)
  have h01 : (Aᴴ * A) ⟨0, by decide⟩ ⟨1, by decide⟩ = 1 + Complex.I := by
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hterm0 :
        Aᴴ ⟨0, by decide⟩ 0 * A 0 ⟨1, by decide⟩ = Complex.I := by
      rw [show A = dftMatrix 2 1 from rfl, dftMatrix_conjTranspose_apply, dftMatrix_apply,
        ← Complex.exp_add]
      have hexp :
          2 * Real.pi * Complex.I *
              ((centeredIdx 1 0 : ℂ) *
                ((centeredIdx 2 ⟨0, by decide⟩ : ℂ) / ((2 * 2 : ℕ) : ℂ))) +
            -2 * Real.pi * Complex.I *
              ((centeredIdx 1 0 : ℂ) *
                ((centeredIdx 2 ⟨1, by decide⟩ : ℂ) / ((2 * 2 : ℕ) : ℂ))) =
            Real.pi / 2 * Complex.I := by
        simp only [centeredIdx_apply, Fin.val_zero]
        push_cast
        ring
      rw [hexp, Complex.exp_pi_div_two_mul_I]
    have hterm1 :
        Aᴴ ⟨0, by decide⟩ 1 * A 1 ⟨1, by decide⟩ = 1 := by
      rw [show A = dftMatrix 2 1 from rfl, dftMatrix_conjTranspose_apply, dftMatrix_apply]
      simp [centeredIdx_apply]
    change Aᴴ ⟨0, by decide⟩ 0 * A 0 ⟨1, by decide⟩ +
        Aᴴ ⟨0, by decide⟩ 1 * A 1 ⟨1, by decide⟩ = 1 + Complex.I
    rw [hterm0, hterm1]
    ring
  refine ⟨hAAH, h01, ?_⟩
  intro hEq
  have hval := congrFun (congrFun hEq ⟨0, by decide⟩) ⟨1, by decide⟩
  rw [h01, Matrix.smul_apply, Matrix.one_apply_ne (by decide), smul_zero] at hval
  have him := congrArg Complex.im hval
  simp at him

/-- **Appendix B geometric-series and boundary-evaluation discrepancies (Appendix B, opening prose,
Eq. (73), and prose after Eq. (74))**: at `m0 = 2` (`M = 4`):
1. at `θ = 0`, the centered sum equals `4 ≠ 1`;
2. at `θ = π`, the centered sum equals `0`, whereas the printed ratio
   `(1 - exp (I * π * (4 - 1))) / (1 - exp 1)` is nonzero and `exp (-I * π * (4 / 2)) = 1 ≠ -1`. -/
theorem erratum_appB_geom_and_eval_counterexample :
    (∑ j ∈ Finset.Ico (-2 : ℤ) 2, Complex.exp (Complex.I * 0 * (j : ℂ)) = 4 ∧
      ∑ j ∈ Finset.Ico (-2 : ℤ) 2, Complex.exp (Complex.I * 0 * (j : ℂ)) ≠ 1) ∧
      (∑ j ∈ Finset.Ico (-2 : ℤ) 2, Complex.exp (Complex.I * Real.pi * (j : ℂ)) = 0 ∧
        (1 - Complex.exp (Complex.I * Real.pi * ((4 - 1 : ℕ) : ℂ))) / (1 - Complex.exp 1) ≠ 0 ∧
        Complex.exp (-Complex.I * Real.pi * ((4 : ℝ) / 2)) = 1 ∧
        Complex.exp (-Complex.I * Real.pi * ((4 : ℝ) / 2)) ≠ -1) := by
  have hIco : Finset.Ico (-2 : ℤ) 2 = {-2, -1, 0, 1} := by decide
  have hsum0 : ∑ j ∈ Finset.Ico (-2 : ℤ) 2, Complex.exp (Complex.I * 0 * (j : ℂ)) = 4 := by
    rw [hIco]
    simp only [mul_zero, zero_mul, Complex.exp_zero]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    norm_num
  have hsumPi : ∑ j ∈ Finset.Ico (-2 : ℤ) 2, Complex.exp (Complex.I * Real.pi * (j : ℂ)) = 0 := by
    rw [hIco, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    have hm2 : Complex.exp (Complex.I * Real.pi * ((-2 : ℤ) : ℂ)) = 1 := by
      rw [show Complex.I * Real.pi * ((-2 : ℤ) : ℂ) = (-1 : ℤ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    have hm1 : Complex.exp (Complex.I * Real.pi * ((-1 : ℤ) : ℂ)) = -1 := by
      rw [show Complex.I * Real.pi * ((-1 : ℤ) : ℂ) = -(Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I]
      norm_num
    have hp1 : Complex.exp (Complex.I * Real.pi * ((1 : ℤ) : ℂ)) = -1 := by
      rw [show Complex.I * Real.pi * ((1 : ℤ) : ℂ) = Real.pi * Complex.I by
        push_cast; ring, Complex.exp_pi_mul_I]
    rw [hm2, hm1, hp1]
    simp
  have hquot :
      (1 - Complex.exp (Complex.I * Real.pi * ((4 - 1 : ℕ) : ℂ))) / (1 - Complex.exp 1) ≠ 0 := by
    have hnum : 1 - Complex.exp (Complex.I * Real.pi * ((4 - 1 : ℕ) : ℂ)) = 2 := by
      have hexp : Complex.exp (Complex.I * Real.pi * ((4 - 1 : ℕ) : ℂ)) = -1 := by
        rw [show Complex.I * Real.pi * ((4 - 1 : ℕ) : ℂ) =
            ((1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) + Real.pi * Complex.I by
          norm_num; ring, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
          Complex.exp_pi_mul_I]
      rw [hexp]
      norm_num
    have hden : 1 - Complex.exp 1 ≠ 0 := by
      intro h0
      have h1 : Complex.exp 1 = 1 := (sub_eq_zero.mp h0).symm
      have hre := congrArg Complex.re h1
      rw [← Complex.ofReal_one, ← Complex.ofReal_exp, Complex.ofReal_re, Complex.ofReal_re] at hre
      have hlt : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
      linarith
    rw [hnum]
    exact div_ne_zero (by norm_num) hden
  have hleft : Complex.exp (-Complex.I * Real.pi * ((4 : ℝ) / 2)) = 1 := by
    rw [show -Complex.I * Real.pi * (((4 : ℝ) : ℂ) / 2) =
        ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
  exact ⟨⟨hsum0, by rw [hsum0]; norm_num⟩, ⟨hsumPi, hquot, hleft, by rw [hleft]; norm_num⟩⟩

end AppendicesAB

section SobolevKernelOscNorm

/-- **Sobolev kernel oscillatory-norm collapse (Section 2.5, Eqs. (21) & (23))**: at `n0 = 2`,
`α = 1`, `γ = 1 / 100`, `x = 1 / 4`, `kernelOscNorm` is nonzero so `sobolevKernelLiteral` collapses
to `(1 + exp (-2π i / 4)) / 2`, disagreeing with the scalar-normalized `sobolevKernel`. -/
theorem erratum_sobolev_osc_norm_counterexample :
    kernelOscNorm 2 (sobolevWeight 2 1 (1 / 100)) (1 / 4) ≠ 0 ∧
      sobolevKernelLiteral 2 1 (1 / 100) (1 / 4) =
        (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4))) / 2 ∧
      sobolevKernelLiteral 2 1 (1 / 100) (1 / 4) ≠ sobolevKernel 2 1 (1 / 100) (1 / 4) := by
  have hn0 : (0 : ℕ) < 2 := by norm_num
  have hγ : (0 : ℝ) < 1 / 100 := by norm_num
  have hIcc : Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ) = {-2, -1, 0, 1, 2} := by decide
  have hsum_Icc (f : ℤ → ℝ) :
      ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ), f k =
        f (-2) + (f (-1) + (f 0 + (f 1 + f 2))) := by
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsum_IccC (f : ℤ → ℂ) :
      ∑ k ∈ Finset.Icc (-((2 : ℕ) : ℤ)) (2 : ℕ), f k =
        f (-2) + (f (-1) + (f 0 + (f 1 + f 2))) := by
    rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  have hsymm :
      sobolevWeight 2 1 (1 / 100) (((-1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) =
        sobolevWeight 2 1 (1 / 100) (((1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) := by
    rw [sobolevWeight_def, sobolevWeight_def,
      sobolevRawWeight_eq_of_abs_le 1 (1 / 100) (by norm_num),
      sobolevRawWeight_eq_of_abs_le 1 (1 / 100) (by norm_num)]
    norm_num
  have hm2 : sobolevWeight 2 1 (1 / 100) (((-2 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 0 := by
    simpa using sobolevWeight_boundary_neg hn0 1 (1 / 100)
  have hp2 : sobolevWeight 2 1 (1 / 100) (((2 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 0 := by
    simpa using sobolevWeight_boundary_pos hn0 1 (1 / 100)
  have hosc_eq : kernelOscNorm 2 (sobolevWeight 2 1 (1 / 100)) (1 / 4) =
      (sobolevWeight 2 1 (1 / 100) 0 : ℂ) := by
    rw [kernelOscNorm_def, hsum_IccC]
    have hexp_neg :
        Complex.exp (2 * Real.pi * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) =
          -Complex.I := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((-1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
          -(Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
      exact Complex.exp_neg_pi_div_two_mul_I
    have hexp_pos :
        Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ)) =
          Complex.I := by
      rw [show 2 * (Real.pi : ℂ) * Complex.I * ((1 : ℤ) : ℂ) * ((1 / 4 : ℝ) : ℂ) =
          (Real.pi : ℂ) / 2 * Complex.I by push_cast; ring]
      exact Complex.exp_pi_div_two_mul_I
    have h0 : ((0 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 0 := by norm_num
    rw [hm2, hp2, hsymm, h0, hexp_neg, hexp_pos]
    push_cast
    simp only [mul_zero, zero_mul, Complex.exp_zero, mul_one, zero_add, add_zero]
    ring
  have hw0_pos : 0 < sobolevWeight 2 1 (1 / 100) 0 := by
    have h0 : ((0 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 0 := by norm_num
    nth_rewrite 2 [← h0]
    exact sobolevWeight_grid_pos hn0 1 hγ
      (Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩ : (0 : ℤ) ∈ Finset.Ioo (-((2 : ℕ) : ℤ)) 2)
  have hosc_ne : kernelOscNorm 2 (sobolevWeight 2 1 (1 / 100)) (1 / 4) ≠ 0 := by
    rw [hosc_eq]
    exact Complex.ofReal_ne_zero.mpr hw0_pos.ne'
  have hcollapse : sobolevKernelLiteral 2 1 (1 / 100) (1 / 4) =
      (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4))) / 2 := by
    simpa using sobolevKernelLiteral_collapse 2 1 (1 / 100) (1 / 4) hosc_ne
  have hw1_pos : 0 < sobolevWeight 2 1 (1 / 100) (((1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) :=
    sobolevWeight_grid_pos hn0 1 hγ
      (Finset.mem_Ioo.mpr ⟨by norm_num, by norm_num⟩ : (1 : ℤ) ∈ Finset.Ioo (-((2 : ℕ) : ℤ)) 2)
  have hsum1 : sobolevWeight 2 1 (1 / 100) 0 +
      2 * sobolevWeight 2 1 (1 / 100) (((1 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ))) = 1 := by
    have htot := sum_sobolevWeight_eq_one hn0 1 hγ
    rw [hsum_Icc] at htot
    have h0 : ((0 : ℤ) : ℝ) / (2 * ((2 : ℕ) : ℝ)) = 0 := by norm_num
    rw [hm2, hp2, hsymm, h0] at htot
    linarith
  have hw0_lt_one : sobolevWeight 2 1 (1 / 100) 0 < 1 := by linarith
  refine ⟨hosc_ne, hcollapse, ?_⟩
  rw [hcollapse, sobolevKernel_def, sobolevDiscreteL1Norm_sobolevWeight_eq_one hn0 1 hγ,
    Complex.ofReal_one, mul_one, ← kernelOscNorm_def, hosc_eq]
  have hfac_ne : (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℂ))) / 2 ≠ 0 := by
    rw [show -2 * (Real.pi : ℂ) * Complex.I * (1 / 4 : ℂ) =
        -(Real.pi : ℂ) / 2 * Complex.I by ring, Complex.exp_neg_pi_div_two_mul_I]
    intro h0
    have him := congrArg Complex.im h0
    norm_num at him
  intro heq
  have hmul : (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℂ))) / 2 * 1 =
      (1 + Complex.exp (-2 * Real.pi * Complex.I * (1 / 4 : ℂ))) / 2 *
        (sobolevWeight 2 1 (1 / 100) 0 : ℂ) := by
    simpa using heq
  have hr : (1 : ℝ) = sobolevWeight 2 1 (1 / 100) 0 :=
    Complex.ofReal_inj.mp (mul_left_cancel₀ hfac_ne hmul)
  linarith

end SobolevKernelOscNorm

end Papers.arxiv_2310_15310
