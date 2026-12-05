module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.LinearAlgebra.RandomizedSketching
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.SingularValues
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2308_05082.LossRegulariserBounds

import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung

/-!
# Smallest Singular Value, Spectral Norm Inverse Identity, and PCA Projections

This module formalizes the singular-value characterization of $\rho^\ast = \|\Lambda^{-1}\|_2$
and the Rayleigh quotient bound from Appendix A.3 (`Appendix.tex` `rem:ApproxRho`) on canonical
`Matrix.minSingularValue`, connects it to the untamed regulariser matrix counterexample, and proves
the linear PCA projection/recovery identities from Section 6.3 (`NumericalExperiments.tex`).

## Main declarations

* `Papers.arxiv_2308_05082.opNorm_toEuclideanCLM_inv_eq_minSingularValue_inv`,
  `Papers.arxiv_2308_05082.minSingularValue_eq_opNorm_toEuclideanCLM_inv_inv`,
  `Papers.arxiv_2308_05082.minSingularValue_sq_mul_norm_sq_le`,
  `Papers.arxiv_2308_05082.exists_unit_norm_toEuclideanLin_sq_eq_minSingularValue_sq`,
  `Papers.arxiv_2308_05082.minSingularValue_diag_four_two_erratum`,
  `Papers.arxiv_2308_05082.untamedRegLoss_avg_bound_false_matrix_pair`: smallest singular value
  $\sigma_{\min}(\Lambda) = \|\Lambda^{-1}\|_2^{-1}$ (`Matrix.minSingularValue`), Rayleigh quotient
  characterization, and invertible-matrix erratum witnesses (`rem:ApproxRho`).
* `Papers.arxiv_2308_05082.pcaTruncate`, `Papers.arxiv_2308_05082.pcaProj`,
  `Papers.arxiv_2308_05082.pcaRecover`, `Papers.arxiv_2308_05082.pcaProj_comp_pcaRecover`,
  `Papers.arxiv_2308_05082.pcaRecover_comp_pcaProj_idempotent`,
  `Papers.arxiv_2308_05082.norm_pcaRecover`: truncated orthogonal PCA basis projection,
  recovery, symmetric idempotence, and Euclidean isometry (Section 6.3).

## Source correspondence

* `Appendix.tex`: `rem:ApproxRho` (lines 120–128).
* `NumericalExperiments.tex`: Section 6.3 (PCA linear projection and recovery, lines 118–132).

## Formalization Notes

* `Appendix.tex` lines 120 and 125 (`rem:ApproxRho`) state
  $\rho^\ast = \|\Lambda^{-1}\|_2^{-1}$ (missing inversion) and
  $\sigma_{\min}(\Lambda)^2 = (\rho^\ast)^2$ (missing reciprocal), refuted on
  $\Lambda = \mathrm{diag}(4, 2)$ in `minSingularValue_diag_four_two_erratum`.
-/

@[expose] public section

open scoped BigOperators InnerProductSpace Matrix

namespace Papers.arxiv_2308_05082

/-! ### 1. Smallest Singular Value and Spectral Norm of Inverse -/

section SmallestSingularValue

/-- Every singular value at index `i : Fin n` of an invertible real $n \times n$ matrix
is strictly positive. -/
theorem singularValues_pos_of_isUnit_det {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : IsUnit Λ.det) (i : Fin n) :
    0 < (Matrix.toEuclideanLin Λ).singularValues i := by
  have hdet : Λ.det ≠ 0 := hΛ.ne_zero
  have hinj : Function.Injective (Matrix.toEuclideanLin Λ) := by
    let hcle := Λ.toEuclideanCLE hdet
    intro x y hxy
    apply hcle.injective
    dsimp [hcle]
    rw [Matrix.toEuclideanCLE_apply, Matrix.toEuclideanCLE_apply]
    exact hxy
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  exact (LinearMap.injective_iff_forall_lt_finrank_singularValues_pos
    (Matrix.toEuclideanLin Λ)).mp hinj i (hfin.symm ▸ i.isLt)

/-- For an invertible real $n \times n$ matrix with $n \ge 1$, the smallest singular value
`Λ.minSingularValue` is strictly positive. -/
theorem minSingularValue_pos_of_isUnit_det {n : ℕ} (hn : 0 < n)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ.det) :
    0 < Λ.minSingularValue := by
  rw [Matrix.minSingularValue_def, Fintype.card_fin]
  exact singularValues_pos_of_isUnit_det hΛ ⟨n - 1, Nat.sub_lt hn one_pos⟩

/-- Singular values of the inverse of an invertible real $n \times n$ matrix are the reciprocals
of the singular values of the matrix in reverse order. -/
private theorem singularValues_inv_eq {n : ℕ} {Λ : Matrix (Fin n) (Fin n) ℝ}
    (hΛ : IsUnit Λ.det) (i : Fin n) :
    (Matrix.toEuclideanLin Λ⁻¹).singularValues i =
      ((Matrix.toEuclideanLin Λ).singularValues (Fin.rev i))⁻¹ := by
  obtain ⟨U, V, hSVD⟩ := Matrix.exists_unitary_mul_diagonal_mul_unitary Λ
  let σ : Fin n → ℝ := fun k ↦ (Matrix.toEuclideanLin Λ).singularValues k
  have hσ_pos : ∀ k : Fin n, 0 < σ k := fun k ↦ singularValues_pos_of_isUnit_det hΛ k
  let D : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal σ
  let Dinv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun k ↦ (σ k)⁻¹)
  have hDDinv : D * Dinv = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with k
    exact mul_inv_cancel₀ (hσ_pos k).ne'
  have hU_mul : (U : Matrix (Fin n) (Fin n) ℝ) * ((star U : Matrix.unitaryGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.mul_star_self_of_mem U.2
  have hV_mul : (V : Matrix (Fin n) (Fin n) ℝ) * ((star V : Matrix.unitaryGroup (Fin n) ℝ) :
      Matrix (Fin n) (Fin n) ℝ) = 1 :=
    Unitary.mul_star_self_of_mem V.2
  have hSVD' : Λ = (U : Matrix (Fin n) (Fin n) ℝ) * D * (V : Matrix (Fin n) (Fin n) ℝ) := by
    simpa [D, σ] using hSVD
  let W : Matrix (Fin n) (Fin n) ℝ :=
    ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) * Dinv *
      ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)
  have hprod : Λ * W = 1 := by
    calc
      Λ * W = (U : Matrix (Fin n) (Fin n) ℝ) * D *
            ((V : Matrix (Fin n) (Fin n) ℝ) *
              ((star V : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ)) *
            Dinv * ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
              rw [hSVD']
              simp only [W, Matrix.mul_assoc]
      _ = (U : Matrix (Fin n) (Fin n) ℝ) * (D * Dinv) *
            ((star U : Matrix.unitaryGroup (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) := by
              rw [hV_mul, Matrix.mul_one]
              simp only [Matrix.mul_assoc]
      _ = 1 := by
              rw [hDDinv, Matrix.mul_one, hU_mul]
  have hinv_eq : Λ⁻¹ = W := by
    have hmul : Λ⁻¹ * (Λ * W) = Λ⁻¹ * 1 := congrArg (Λ⁻¹ * ·) hprod
    rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul Λ hΛ, Matrix.one_mul, Matrix.mul_one] at hmul
    exact hmul.symm
  rw [hinv_eq]
  dsimp only [W]
  rw [Matrix.singularValues_toEuclideanLin_mul_unitary _ (star U),
    Matrix.singularValues_toEuclideanLin_unitary_mul _ (star V)]
  have hanti : Antitone (fun k : Fin n ↦ ‖(σ (Fin.rev k))⁻¹‖) := by
    intro a b hab
    dsimp only
    rw [Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos _).le),
      Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos _).le)]
    have hrev : Fin.rev b ≤ Fin.rev a := Fin.rev_le_rev.mpr hab
    exact inv_anti₀ (hσ_pos _) ((Matrix.toEuclideanLin Λ).singularValues_antitone hrev)
  have hdiag := Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin n) ℝ)
    (fun k ↦ (σ k)⁻¹) Fin.revPerm hanti i
  rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal] at hdiag
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (hσ_pos _).le)] at hdiag
  exact hdiag

/-- Exact spectral-norm inverse identity (`Appendix.tex` `rem:ApproxRho`): for any invertible
$n \times n$ real matrix $\Lambda$ with $n \ge 1$, the spectral norm of $\Lambda^{-1}$ equals
the reciprocal of the smallest singular value of $\Lambda$, i.e.
$\|\Lambda^{-1}\|_2 = \sigma_{\min}(\Lambda)^{-1}$. -/
theorem opNorm_toEuclideanCLM_inv_eq_minSingularValue_inv {n : ℕ} (hn : 0 < n)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ.det) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹‖ = (Λ.minSingularValue)⁻¹ := by
  have hclm : Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹ =
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Λ⁻¹) := by
    ext x
    simp
  rw [hclm, LinearMap.norm_toContinuousLinearMap_eq_singularValues_zero]
  have h0 : (0 : ℕ) = ((⟨0, hn⟩ : Fin n) : ℕ) := rfl
  rw [h0, singularValues_inv_eq hΛ ⟨0, hn⟩, Matrix.minSingularValue_def, Fintype.card_fin]
  have hrev : ((Fin.rev (⟨0, hn⟩ : Fin n)) : ℕ) = n - 1 := by
    simp [Fin.val_rev]
  rw [hrev]

/-- Equivalent form of `opNorm_toEuclideanCLM_inv_eq_minSingularValue_inv`:
$\sigma_{\min}(\Lambda) = \|\Lambda^{-1}\|_2^{-1}$. -/
theorem minSingularValue_eq_opNorm_toEuclideanCLM_inv_inv {n : ℕ} (hn : 0 < n)
    {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ.det) :
    Λ.minSingularValue = ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹‖⁻¹ := by
  rw [opNorm_toEuclideanCLM_inv_eq_minSingularValue_inv hn hΛ, inv_inv]

private theorem toEuclideanLin_one_eq_id {m : ℕ} :
    Matrix.toEuclideanLin (1 : Matrix (Fin m) (Fin m) ℝ) = LinearMap.id := by
  ext x i
  simp

/-- The squared Euclidean norm of $\Lambda v$ equals the Gram quadratic form
$\langle v, \Lambda^\top \Lambda v \rangle$. -/
theorem norm_toEuclideanLin_sq_eq_inner_transpose_mul {n : ℕ}
    (Λ : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ‖Matrix.toEuclideanLin Λ v‖ ^ 2 =
      ⟪v, Matrix.toEuclideanLin (Λᵀ * Λ) v⟫_ℝ := by
  have hgram := Matrix.inner_toEuclideanLin_toEuclideanLin Λ (1 : Matrix (Fin n) (Fin n) ℝ) v
  rw [toEuclideanLin_one_eq_id] at hgram
  simp only [LinearMap.id_apply, Matrix.mul_one,
    Matrix.conjTranspose_eq_transpose_of_trivial] at hgram
  rw [← hgram, real_inner_self_eq_norm_sq]

/-- Lower Rayleigh quotient bound (`Appendix.tex` `rem:ApproxRho`): for every
$v \in \mathbb{R}^n$, $\sigma_{\min}(\Lambda)^2 \|v\|^2 \le \|\Lambda v\|^2 =
\langle v, \Lambda^\top \Lambda v \rangle$. -/
theorem minSingularValue_sq_mul_norm_sq_le {n : ℕ}
    (Λ : Matrix (Fin n) (Fin n) ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    Λ.minSingularValue ^ 2 * ‖v‖ ^ 2 ≤ ‖Matrix.toEuclideanLin Λ v‖ ^ 2 :=
  Λ.sq_minSingularValue_mul_norm_sq_le v

/-- Attainment of the Rayleigh quotient lower bound: there exists a unit vector
$v \in \mathbb{R}^n$ with $\|v\| = 1$ and
$\|\Lambda v\|^2 = \langle v, \Lambda^\top \Lambda v \rangle = \sigma_{\min}(\Lambda)^2$. -/
theorem exists_unit_norm_toEuclideanLin_sq_eq_minSingularValue_sq {n : ℕ} (hn : 0 < n)
    (Λ : Matrix (Fin n) (Fin n) ℝ) :
    ∃ v : EuclideanSpace ℝ (Fin n),
      ‖v‖ = 1 ∧ ‖Matrix.toEuclideanLin Λ v‖ ^ 2 = Λ.minSingularValue ^ 2 ∧
        ⟪v, Matrix.toEuclideanLin (Λᵀ * Λ) v⟫_ℝ = Λ.minSingularValue ^ 2 := by
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  have hlt : n - 1 < Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) := by
    rw [hfin]
    exact Nat.sub_lt hn one_pos
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin n))) := ⟨n - 1, hlt⟩
  let v := (Matrix.toEuclideanLin Λ).rightSingularBasis idx
  have hv_norm : ‖v‖ = 1 := (Matrix.toEuclideanLin Λ).rightSingularBasis.norm_eq_one idx
  have hΛv : ‖Matrix.toEuclideanLin Λ v‖ = Λ.minSingularValue := by
    simp [v, idx, Matrix.minSingularValue_def, Fintype.card_fin]
  refine ⟨v, hv_norm, ?_, ?_⟩
  · rw [hΛv]
  · rw [← norm_toEuclideanLin_sq_eq_inner_transpose_mul, hΛv]

/-- Concrete matrix witness for the `Appendix.tex` `rem:ApproxRho` erratum (lines 120, 125):
for $\Lambda = \mathrm{diag}(4, 2)$, $\sigma_{\min}(\Lambda) = 2$ and $\rho^\ast =
\|\Lambda^{-1}\|_2 = 1/2$, so $\|\Lambda^{-1}\|_2^{-1} = 2 \neq \rho^\ast$ and
$\sigma_{\min}(\Lambda)^2 = 4 \neq (\rho^\ast)^2 = 1/4$. -/
theorem minSingularValue_diag_four_two_erratum :
    let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![4, 2]
    IsUnit Λ.det ∧
      Λ.minSingularValue = 2 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹‖ = 1 / 2 ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹‖⁻¹ ≠ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹‖ ∧
      Λ.minSingularValue ^ 2 ≠ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹‖ ^ 2 := by
  let d : Fin 2 → ℝ := ![4, 2]
  let Λ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal d
  have hdet : IsUnit Λ.det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    exact isUnit_iff_ne_zero.mpr (by simp [d])
  have hd_nonneg : ∀ i : Fin 2, 0 ≤ d i := fun i ↦ by fin_cases i <;> norm_num [d]
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d]
    norm_num
  have hfact : Λ = ((1 : Matrix.unitaryGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) *
      Matrix.diagonal (fun i ↦ (d i : ℝ)) *
      ((1 : Matrix.unitaryGroup (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) := by
    simp [Λ]
  have hσ : Λ.minSingularValue = 2 := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    exact (Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary Λ d
      hd_nonneg hd_anti 1 1 hfact ⟨1, by decide⟩).trans (by simp [d])
  have hnorm : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) Λ⁻¹‖ = 1 / 2 := by
    rw [opNorm_toEuclideanCLM_inv_eq_minSingularValue_inv (by decide) hdet, hσ]
    norm_num
  refine ⟨hdet, hσ, hnorm, ?_, ?_⟩
  · rw [hnorm]; norm_num
  · rw [hσ, hnorm]; norm_num

/-- Invertible-matrix realization of `untamedRegLoss_avg_bound_false_pair`: for the $1 \times 1$
Hessians $\Lambda_0 = [1/2]$ and $\Lambda_1 = [1]$, $\rho_0 = \|\Lambda_0^{-1}\|_2 = 2$ and
$\rho_1 = \|\Lambda_1^{-1}\|_2 = 1$, yet $\sqrt{\ell_{\mathrm{reg}}} < \rho_0$. -/
theorem untamedRegLoss_avg_bound_false_matrix_pair :
    let Λs : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
      ![Matrix.diagonal ![1 / 2], Matrix.diagonal ![1]]
    let ρ : Fin 2 → ℝ := fun j ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Λs j)⁻¹‖
    (∀ j : Fin 2, IsUnit (Λs j).det ∧ 0 < ρ j) ∧
      Real.sqrt (untamedRegLoss ((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹ Finset.univ ρ) <
        ρ 0 := by
  let Λs : Fin 2 → Matrix (Fin 1) (Fin 1) ℝ :=
    ![Matrix.diagonal ![1 / 2], Matrix.diagonal ![1]]
  let ρ : Fin 2 → ℝ := fun j ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Λs j)⁻¹‖
  have hdet0 : IsUnit (Λs 0).det := by
    rw [show Λs 0 = Matrix.diagonal ![1 / 2] from rfl, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hdet1 : IsUnit (Λs 1).det := by
    rw [show Λs 1 = Matrix.diagonal ![1] from rfl, Matrix.det_diagonal]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hσ0 : (Λs 0).minSingularValue = 1 / 2 := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    refine (Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (Λs 0)
      ![1 / 2] (fun i ↦ by fin_cases i; norm_num) (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
      1 1 (by simp [Λs]) 0).trans (by norm_num)
  have hσ1 : (Λs 1).minSingularValue = 1 := by
    rw [Matrix.minSingularValue_def, Fintype.card_fin]
    have hfac1 : Λs 1 = ((1 : Matrix.unitaryGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) *
        Matrix.diagonal ![1] *
        ((1 : Matrix.unitaryGroup (Fin 1) ℝ) : Matrix (Fin 1) (Fin 1) ℝ) := by
      simp [Λs]
    refine (Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary (Λs 1)
      ![1] (fun i ↦ by fin_cases i; norm_num) (fun i j _ ↦ by fin_cases i; fin_cases j; rfl)
      1 1 hfac1 0).trans (by norm_num)
  have hρ0 : ρ 0 = 2 := by
    dsimp [ρ]
    rw [opNorm_toEuclideanCLM_inv_eq_minSingularValue_inv one_pos hdet0, hσ0]
    norm_num
  have hρ1 : ρ 1 = 1 := by
    dsimp [ρ]
    rw [opNorm_toEuclideanCLM_inv_eq_minSingularValue_inv one_pos hdet1, hσ1]
    norm_num
  refine ⟨fun j ↦ ?_, ?_⟩
  · fin_cases j
    · refine ⟨hdet0, ?_⟩
      change 0 < ρ 0
      rw [hρ0]; norm_num
    · refine ⟨hdet1, ?_⟩
      change 0 < ρ 1
      rw [hρ1]; norm_num
  · have hfun : (fun j ↦ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (Λs j)⁻¹‖) = ![2, 1] := by
      ext j
      fin_cases j
      · exact hρ0
      · exact hρ1
    change Real.sqrt (untamedRegLoss ((Finset.univ : Finset (Fin 2)).card : ℝ)⁻¹
      Finset.univ ρ) < ρ 0
    have hρeq : ρ = ![2, 1] := hfun
    rw [hρeq]
    exact untamedRegLoss_avg_bound_false_pair.2

end SmallestSingularValue

/-! ### 2. PCA / Model Order Reduction Linear Projection and Recovery -/

section PCAReduction

/-- The truncated matrix $A' \in \mathbb{R}^{M \times M_{\mathrm{red}}}$ formed by selecting the
first $M_{\mathrm{red}}$ columns of an orthogonal matrix $A \in O(M)$ (`NumericalExperiments.tex`
Section 6.3). -/
def pcaTruncate {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) : Matrix (Fin M) (Fin Mred) ℝ :=
  Matrix.of fun i j ↦ (A : Matrix (Fin M) (Fin M) ℝ) i (Fin.castLE h j)

theorem pcaTruncate_apply {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) (i : Fin M) (j : Fin Mred) :
    pcaTruncate h A i j = (A : Matrix (Fin M) (Fin M) ℝ) i (Fin.castLE h j) :=
  rfl

/-- The PCA linear projection $\mathrm{pr}(u) = (A')^\top u : \mathbb{R}^M \to
\mathbb{R}^{M_{\mathrm{red}}}$. -/
noncomputable def pcaProj {M Mred : ℕ} (h : Mred ≤ M) (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    EuclideanSpace ℝ (Fin M) →ₗ[ℝ] EuclideanSpace ℝ (Fin Mred) :=
  Matrix.toEuclideanLin (pcaTruncate h A)ᵀ

theorem pcaProj_def {M Mred : ℕ} (h : Mred ≤ M) (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    pcaProj h A = Matrix.toEuclideanLin (pcaTruncate h A)ᵀ := rfl

/-- The PCA linear recovery map $R(q) = A' q : \mathbb{R}^{M_{\mathrm{red}}} \to \mathbb{R}^M$. -/
noncomputable def pcaRecover {M Mred : ℕ} (h : Mred ≤ M) (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    EuclideanSpace ℝ (Fin Mred) →ₗ[ℝ] EuclideanSpace ℝ (Fin M) :=
  Matrix.toEuclideanLin (pcaTruncate h A)

theorem pcaRecover_def {M Mred : ℕ} (h : Mred ≤ M) (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    pcaRecover h A = Matrix.toEuclideanLin (pcaTruncate h A) := rfl

/-- The columns of $A'$ are orthonormal: $(A')^\top A' = I_{M_{\mathrm{red}}}$. -/
theorem pcaTruncate_transpose_mul_self {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    (pcaTruncate h A)ᵀ * pcaTruncate h A = 1 := by
  have hAtA : (A : Matrix (Fin M) (Fin M) ℝ)ᵀ * (A : Matrix (Fin M) (Fin M) ℝ) = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin M) (R := ℝ)).mp A.2
  ext i j
  have hij := congrFun (congrFun hAtA (Fin.castLE h i)) (Fin.castLE h j)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, pcaTruncate_apply] at hij ⊢
  rw [hij]
  have hiff : Fin.castLE h i = Fin.castLE h j ↔ i = j :=
    (Fin.castLE_injective h).eq_iff
  simp [hiff]

/-- Left-inverse property $\mathrm{pr} \circ R = \mathrm{id}_Q$ (`NumericalExperiments.tex`
Section 6.3, line 124). -/
theorem pcaProj_comp_pcaRecover {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    (pcaProj h A).comp (pcaRecover h A) = LinearMap.id := by
  rw [pcaProj_def, pcaRecover_def, Matrix.toEuclideanLin, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, pcaTruncate_transpose_mul_self h A, ← Matrix.toEuclideanLin,
    toEuclideanLin_one_eq_id]

/-- Pointwise left-inverse property $\mathrm{pr}(R(q)) = q$. -/
@[simp]
theorem pcaProj_pcaRecover {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) (q : EuclideanSpace ℝ (Fin Mred)) :
    pcaProj h A (pcaRecover h A q) = q :=
  LinearMap.congr_fun (pcaProj_comp_pcaRecover h A) q

/-- The reconstruction matrix $P = A' (A')^\top$ is symmetric: $P^\top = P$. -/
theorem pcaProjectionMatrix_transpose {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    (pcaTruncate h A * (pcaTruncate h A)ᵀ)ᵀ = pcaTruncate h A * (pcaTruncate h A)ᵀ := by
  rw [Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The reconstruction matrix $P = A' (A')^\top$ is idempotent: $P^2 = P$. -/
theorem pcaProjectionMatrix_mul_self {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    (pcaTruncate h A * (pcaTruncate h A)ᵀ) * (pcaTruncate h A * (pcaTruncate h A)ᵀ) =
      pcaTruncate h A * (pcaTruncate h A)ᵀ := by
  calc
    (pcaTruncate h A * (pcaTruncate h A)ᵀ) * (pcaTruncate h A * (pcaTruncate h A)ᵀ)
        = pcaTruncate h A * ((pcaTruncate h A)ᵀ * pcaTruncate h A) * (pcaTruncate h A)ᵀ := by
          simp only [Matrix.mul_assoc]
    _ = pcaTruncate h A * (pcaTruncate h A)ᵀ := by
          rw [pcaTruncate_transpose_mul_self h A, Matrix.mul_one]

/-- The composite $R \circ \mathrm{pr}$ is idempotent: $(R \circ \mathrm{pr}) \circ
(R \circ \mathrm{pr}) = R \circ \mathrm{pr}$. -/
theorem pcaRecover_comp_pcaProj_idempotent {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) :
    ((pcaRecover h A).comp (pcaProj h A)).comp ((pcaRecover h A).comp (pcaProj h A)) =
      (pcaRecover h A).comp (pcaProj h A) := by
  rw [pcaRecover_def, pcaProj_def, Matrix.toEuclideanLin, Matrix.toEuclideanLin,
    ← Matrix.toLpLin_mul_same, ← Matrix.toLpLin_mul_same, pcaProjectionMatrix_mul_self h A]

/-- The recovery map $R(q) = A' q$ is a Euclidean isometry: $\|R(q)\|_2 = \|q\|_2$. -/
theorem norm_pcaRecover {M Mred : ℕ} (h : Mred ≤ M)
    (A : Matrix.orthogonalGroup (Fin M) ℝ) (q : EuclideanSpace ℝ (Fin Mred)) :
    ‖pcaRecover h A q‖ = ‖q‖ := by
  have hsq : ‖pcaRecover h A q‖ ^ 2 = ‖q‖ ^ 2 := by
    have hgram := Matrix.inner_toEuclideanLin_toEuclideanLin (pcaTruncate h A)
      (1 : Matrix (Fin M) (Fin M) ℝ) q
    rw [toEuclideanLin_one_eq_id, LinearMap.id_apply, Matrix.mul_one,
      Matrix.conjTranspose_eq_transpose_of_trivial, pcaTruncate_transpose_mul_self h A,
      toEuclideanLin_one_eq_id, LinearMap.id_apply, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq] at hgram
    exact hgram
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

end PCAReduction

end Papers.arxiv_2308_05082
