module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Shuigen Liu, Sebastian Reich, and Xin T. Tong, "Dropout ensemble Kalman inversion for high
dimensional inverse problems", arXiv:2308.16784, https://arxiv.org/abs/2308.16784 (published in
SIAM J. Numer. Anal., 2025, https://doi.org/10.1137/23m159860x). Original paper copyright (c) 2025
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Matrix.Order

import PaperLib.Analysis.Matrix.Loewner.Basic
import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Matrix Analysis Results for Dropout Ensemble Kalman Inversion

Formalization of Appendix B ("Some matrix analysis results") of Liu, Reich, and Tong (2025),
together with repaired statements, concrete `2 × 2` Loewner counterexamples, and spectral and
resolvent helpers used throughout the convergence and stability analysis.

## Main declarations

* **Lemma B.1 (Sherman–Morrison–Woodbury and Kalman-update helpers)**:
  `Papers.arxiv_2308_16784.sherman_morrison_woodbury`,
  `Papers.arxiv_2308_16784.posDef_one_add_smul_mul_mul_transpose`,
  `Papers.arxiv_2308_16784.isUnit_one_add_smul_mul_transpose_mul`,
  `Papers.arxiv_2308_16784.isUnit_one_add_smul_transpose_mul_mul`,
  `Papers.arxiv_2308_16784.one_sub_kalmanGain_eq_inv`,
  `Papers.arxiv_2308_16784.one_sub_transpose_kalmanGain_eq_inv`.
* **Lemma B.2 (PSD comparison, counterexample, and repaired monotonicity)**:
  `Papers.arxiv_2308_16784.isHermitian_cfc`,
  `Papers.arxiv_2308_16784.eigenvalues₀_le_of_le`,
  `Papers.arxiv_2308_16784.mul_le_mul_transpose`,
  `Papers.arxiv_2308_16784.cfc_le_cfc_of_le_on_spectrum`,
  `Papers.arxiv_2308_16784.cfc_le_cfc_of_le_on_Icc`,
  `Papers.arxiv_2308_16784.not_cfc_mono_of_monotone`,
  `Papers.arxiv_2308_16784.eigenvalues₀_cfc_of_monotone`,
  `Papers.arxiv_2308_16784.eigenvalues₀_cfc_of_antitone`,
  `Papers.arxiv_2308_16784.eigenvalues₀_cfc_le_of_monotone`,
  `Papers.arxiv_2308_16784.eigenvalues₀_cfc_le_of_antitone`,
  `Papers.arxiv_2308_16784.cfc_le_cfc_of_commute_of_monotone`.
* **Lemma B.3 (Kalman covariance comparison counterexample and repaired bounds)**:
  `Papers.arxiv_2308_16784.not_lem_Ccmp_loewner_upper`,
  `Papers.arxiv_2308_16784.not_lem_Ccmp_loewner_lower`,
  `Papers.arxiv_2308_16784.posSemidef_kalman_cov`,
  `Papers.arxiv_2308_16784.kalman_cov_loewner_upper`,
  `Papers.arxiv_2308_16784.kalman_cov_loewner_lower_general`,
  `Papers.arxiv_2308_16784.kalman_cov_loewner_lower`,
  `Papers.arxiv_2308_16784.l2_opNorm_kalman_cov_le`.
* **Spectral and resolvent helpers**:
  `Papers.arxiv_2308_16784.posDef_one_add_smul_of_posSemidef`,
  `Papers.arxiv_2308_16784.isUnit_one_add_smul_of_posSemidef`,
  `Papers.arxiv_2308_16784.cfc_inv_one_add_smul_eq`,
  `Papers.arxiv_2308_16784.cfc_div_one_add_mul_eq`,
  `Papers.arxiv_2308_16784.posSemidef_mul_inv_one_add_smul`,
  `Papers.arxiv_2308_16784.eigenvalues₀_mul_inv_one_add_smul`,
  `Papers.arxiv_2308_16784.cfc_psi1_eq`,
  `Papers.arxiv_2308_16784.cfc_mul_inv_one_add_smul_sq_eq`,
  `Papers.arxiv_2308_16784.cfc_psi2_eq`,
  `Papers.arxiv_2308_16784.l2_opNorm_inv_one_add_posSemidef_le_one`,
  `Papers.arxiv_2308_16784.l2_opNorm_mul_inv_one_add_posSemidef_le_one`,
  `Papers.arxiv_2308_16784.l2_opNorm_mul_inv_one_add_sq_posSemidef_le`,
  `Papers.arxiv_2308_16784.l2_opNorm_mul_inv_one_add_sq_posSemidef_le_half`,
  `Papers.arxiv_2308_16784.l2_opNorm_transpose_mul_inv_one_add_le`,
  `Papers.arxiv_2308_16784.l2_opNorm_inv_one_add_mul_transpose_mul_inv_le`.

## Source correspondence

Formalizes Appendix B of `DEKI.tex` (`arXiv:2308.16784`):
* `\label{lem:SMW}`: `sherman_morrison_woodbury`, `posDef_one_add_smul_mul_mul_transpose`,
  `isUnit_one_add_smul_mul_transpose_mul`, `isUnit_one_add_smul_transpose_mul_mul`,
  `one_sub_kalmanGain_eq_inv`, `one_sub_transpose_kalmanGain_eq_inv`.
* `\label{lem:PSDcmp}`: `eigenvalues₀_le_of_le`, `mul_le_mul_transpose`,
  `cfc_le_cfc_of_le_on_spectrum`, `cfc_le_cfc_of_le_on_Icc`, `not_cfc_mono_of_monotone`,
  `eigenvalues₀_cfc_le_of_monotone`, `eigenvalues₀_cfc_le_of_antitone`,
  `cfc_le_cfc_of_commute_of_monotone`.
* `\label{lem:Ccmp}`: `not_lem_Ccmp_loewner_upper`, `not_lem_Ccmp_loewner_lower`,
  `posSemidef_kalman_cov`, `kalman_cov_loewner_upper`, `kalman_cov_loewner_lower_general`,
  `kalman_cov_loewner_lower`, `l2_opNorm_kalman_cov_le`.

## Formalization Notes

* Lemma B.2(4): the source claims `ψ(A) ⪯ ψ(B)` in the Loewner order for
  arbitrary monotone `ψ` whenever `0 ⪯ A ⪯ B`. This fails in the Loewner order (`ψ(x) = x ^ 3`
  with noncommuting `2 × 2` PSD matrices; `not_cfc_mono_of_monotone`). Repaired via ordered
  eigenvalue comparison (`eigenvalues₀_cfc_le_of_monotone`, `eigenvalues₀_cfc_le_of_antitone`)
  and Loewner monotonicity under `Commute A B` (`cfc_le_cfc_of_commute_of_monotone`).
* Lemma B.3: the source claims
  `B (I + M B)⁻² ⪯ (I + B A)⁻¹ B (I + A B)⁻¹ ⪯ B (I + m B)⁻²` for PSD `A, B` with
  `m I ⪯ A ⪯ M I` (`0 < m ≤ M`). Both Loewner bounds fail for noncommuting `2 × 2` matrices
  (`not_lem_Ccmp_loewner_upper`, `not_lem_Ccmp_loewner_lower`). Repaired via the exact
  Loewner sandwich `B (I + (2 M + M² ‖B‖) B)⁻¹ ⪯ K ⪯ B (I + 2 m B)⁻¹` (and `B (I + 3 M B)⁻¹ ⪯ K`
  when `M ‖B‖ ≤ 1`) and the operator-norm bound `‖K‖ ≤ ‖B‖ / (1 + m ‖B‖)²` when `m ‖B‖ ≤ 1`.
-/

public section

namespace Papers.arxiv_2308_16784

noncomputable section

open Filter Topology
open scoped Matrix MatrixOrder InnerProductSpace

private lemma real_inner_toEuclideanLin {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℝ) (x : EuclideanSpace ℝ n) :
    ⟪x, Matrix.toEuclideanLin A x⟫_ℝ = x.ofLp ⬝ᵥ A *ᵥ x.ofLp := by
  simpa only [← ContinuousLinearMap.coe_coe, Matrix.coe_toEuclideanCLM_eq_toEuclideanLin] using
    Matrix.inner_toEuclideanCLM A x x

/-! ### Lemma B.1: Sherman–Morrison–Woodbury and Kalman-update helpers -/

section ShermanMorrisonWoodbury

variable {n m : Type*} [Fintype n]

/-- Sherman–Morrison–Woodbury formula: if `A` and `1 + Vᵀ * A⁻¹ * U` are invertible, then
`(A + U * Vᵀ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᵀ * A⁻¹ * U)⁻¹ * Vᵀ * A⁻¹`. -/
theorem sherman_morrison_woodbury [DecidableEq n] [Fintype m] [DecidableEq m]
    {A : Matrix n n ℝ} (hA : IsUnit A) (U V : Matrix n m ℝ)
    (hC : IsUnit (1 + Vᵀ * A⁻¹ * U)) :
    (A + U * Vᵀ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᵀ * A⁻¹ * U)⁻¹ * Vᵀ * A⁻¹ :=
  Matrix.woodbury_inv_add_mul hA hC

/-- For positive semidefinite `C`, arbitrary `H`, and `0 ≤ h`, the innovation matrix
`1 + h • (H * C * Hᵀ)` is positive definite. -/
theorem posDef_one_add_smul_mul_mul_transpose [Finite m] [DecidableEq m] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (H : Matrix m n ℝ) {h : ℝ} (hh : 0 ≤ h) :
    (1 + h • (H * C * Hᵀ)).PosDef := by
  have hHC : (H * C * Hᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.mul_mul_conjTranspose_same H
  exact (Matrix.PosDef.one (n := m) (R := ℝ)).add_posSemidef (hHC.smul hh)

/-- For positive semidefinite `C`, arbitrary `H`, and `0 ≤ h`, `1 + h • (C * (Hᵀ * H))` is a
unit. -/
theorem isUnit_one_add_smul_mul_transpose_mul [DecidableEq n] [Fintype m] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (H : Matrix m n ℝ) {h : ℝ} (hh : 0 ≤ h) :
    IsUnit (1 + h • (C * (Hᵀ * H))) := by
  classical
  have hU : IsUnit (1 + H * (h • (C * Hᵀ))) := by
    simpa only [Matrix.mul_smul, Matrix.mul_assoc] using
      (posDef_one_add_smul_mul_mul_transpose hC H hh).isUnit
  simpa only [Matrix.smul_mul, Matrix.mul_assoc] using
    (Matrix.isUnit_one_add_mul_iff H (h • (C * Hᵀ))).mp hU

/-- For positive semidefinite `C`, arbitrary `H`, and `0 ≤ h`, `1 + h • ((Hᵀ * H) * C)` is a
unit. -/
theorem isUnit_one_add_smul_transpose_mul_mul [DecidableEq n] [Fintype m] {C : Matrix n n ℝ}
    (hC : C.PosSemidef) (H : Matrix m n ℝ) {h : ℝ} (hh : 0 ≤ h) :
    IsUnit (1 + h • ((Hᵀ * H) * C)) := by
  classical
  have hU : IsUnit (1 + (h • (H * C)) * Hᵀ) := by
    simpa only [Matrix.smul_mul, Matrix.mul_assoc] using
      (posDef_one_add_smul_mul_mul_transpose hC H hh).isUnit
  simpa only [Matrix.mul_smul, Matrix.mul_assoc] using
    (Matrix.isUnit_one_add_mul_iff (h • (H * C)) Hᵀ).mp hU

/-- Kalman-gain contraction identity via Sherman–Morrison–Woodbury:
`1 - h • (C * Hᵀ * (1 + h • (H * C * Hᵀ))⁻¹ * H) = (1 + h • (C * (Hᵀ * H)))⁻¹`. -/
theorem one_sub_kalmanGain_eq_inv [DecidableEq n] [Fintype m] [DecidableEq m]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) (H : Matrix m n ℝ) {h : ℝ} (hh : 0 ≤ h) :
    1 - h • (C * Hᵀ * (1 + h • (H * C * Hᵀ))⁻¹ * H) = (1 + h • (C * (Hᵀ * H)))⁻¹ := by
  have hcap : IsUnit (1 + Hᵀᵀ * (1 : Matrix n n ℝ)⁻¹ * (h • (C * Hᵀ))) := by
    simpa only [Matrix.transpose_transpose, _root_.inv_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.mul_assoc] using (posDef_one_add_smul_mul_mul_transpose hC H hh).isUnit
  have hsmw := sherman_morrison_woodbury (isUnit_one (M := Matrix n n ℝ)) (h • (C * Hᵀ)) Hᵀ hcap
  simpa only [_root_.inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.transpose_transpose,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc] using hsmw.symm

/-- Transposed Kalman-gain contraction identity via Sherman–Morrison–Woodbury:
`1 - h • (Hᵀ * (1 + h • (H * C * Hᵀ))⁻¹ * H * C) = (1 + h • ((Hᵀ * H) * C))⁻¹`. -/
theorem one_sub_transpose_kalmanGain_eq_inv [DecidableEq n] [Fintype m] [DecidableEq m]
    {C : Matrix n n ℝ} (hC : C.PosSemidef) (H : Matrix m n ℝ) {h : ℝ} (hh : 0 ≤ h) :
    1 - h • (Hᵀ * (1 + h • (H * C * Hᵀ))⁻¹ * H * C) = (1 + h • ((Hᵀ * H) * C))⁻¹ := by
  have hCt : Cᵀ = C := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hC.isHermitian.eq
  have hV : (h • (C * Hᵀ))ᵀ = h • (H * C) := by
    rw [Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_transpose, hCt]
  have hcap : IsUnit (1 + (h • (C * Hᵀ))ᵀ * (1 : Matrix n n ℝ)⁻¹ * Hᵀ) := by
    rw [hV]
    simpa only [_root_.inv_one, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_assoc] using
      (posDef_one_add_smul_mul_mul_transpose hC H hh).isUnit
  have hsmw := sherman_morrison_woodbury (isUnit_one (M := Matrix n n ℝ)) Hᵀ (h • (C * Hᵀ)) hcap
  rw [hV] at hsmw
  simpa only [_root_.inv_one, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc] using hsmw.symm

end ShermanMorrisonWoodbury

/-! ### Lemma B.2: Positive-semidefinite comparison and functional calculus -/

section PSDComparison

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The real continuous functional calculus `cfc ψ A` of a symmetric matrix `A` is symmetric. -/
theorem isHermitian_cfc (ψ : ℝ → ℝ) {A : Matrix n n ℝ} (hA : A.IsHermitian) :
    (cfc ψ A).IsHermitian := by
  rw [hA.cfc_eq ψ, Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  have hd : (Matrix.diagonal (RCLike.ofReal (K := ℝ) ∘ ψ ∘ hA.eigenvalues)).IsHermitian := by
    simp [Matrix.IsHermitian]
  simpa only [Unitary.coe_star, Matrix.conjTranspose_conjTranspose,
    Matrix.star_eq_conjTranspose] using
    Matrix.isHermitian_conjTranspose_mul_mul (hA.eigenvectorUnitary : Matrix n n ℝ)ᴴ hd

/-- If `A` and `B` are positive semidefinite with `A ≤ B`, then every decreasingly ordered
eigenvalue satisfies `λ_k(A) ≤ λ_k(B)`. -/
theorem eigenvalues₀_le_of_le {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    (hAB : A ≤ B) (k : Fin (Fintype.card n)) :
    hA.isHermitian.eigenvalues₀ k ≤ hB.isHermitian.eigenvalues₀ k := by
  simp only [Matrix.IsHermitian.eigenvalues₀]
  refine LinearMap.IsSymmetric.eigenvalue_mono
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian)
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian)
    finrank_euclideanSpace (fun x ↦ ?_) k
  have hnonneg : 0 ≤ ⟪x, Matrix.toEuclideanLin (B - A) x⟫_ℝ := by
    rw [real_inner_toEuclideanLin]
    have hdot := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg x.ofLp
    rwa [star_trivial] at hdot
  have hcommA : ⟪Matrix.toEuclideanLin A x, x⟫_ℝ = ⟪x, Matrix.toEuclideanLin A x⟫_ℝ :=
    real_inner_comm _ _
  have hcommB : ⟪Matrix.toEuclideanLin B x, x⟫_ℝ = ⟪x, Matrix.toEuclideanLin B x⟫_ℝ :=
    real_inner_comm _ _
  rw [RCLike.re_to_real, RCLike.re_to_real, hcommA, hcommB]
  rw [map_sub, LinearMap.sub_apply, inner_sub_right] at hnonneg
  linarith

omit [DecidableEq n] in
/-- Loewner order is preserved under congruence `C * · * Cᵀ`. -/
theorem mul_le_mul_transpose {m : Type*} [Finite m] {A B : Matrix n n ℝ} (hAB : A ≤ B)
    (C : Matrix m n ℝ) :
    C * A * Cᵀ ≤ C * B * Cᵀ := by
  rw [Matrix.le_iff] at hAB ⊢
  have hdiff : C * B * Cᵀ - C * A * Cᵀ = C * (B - A) * Cᵀ := by
    rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hAB.mul_mul_conjTranspose_same C

/-- If `ψ x ≤ φ x` on `spectrum ℝ A`, then `cfc ψ A ≤ cfc φ A`. -/
theorem cfc_le_cfc_of_le_on_spectrum {A : Matrix n n ℝ} {ψ φ : ℝ → ℝ}
    (hψφ : ∀ x ∈ spectrum ℝ A, ψ x ≤ φ x) :
    cfc ψ A ≤ cfc φ A :=
  cfc_mono hψφ (A.finite_real_spectrum.continuousOn ψ) (A.finite_real_spectrum.continuousOn φ)

/-- If every eigenvalue of positive semidefinite `A` lies in `Set.Icc a b` and `ψ ≤ φ` on
`Set.Icc a b`, then `cfc ψ A ≤ cfc φ A`. -/
theorem cfc_le_cfc_of_le_on_Icc {A : Matrix n n ℝ} (hA : A.PosSemidef) {a b : ℝ}
    (hspec : ∀ k : Fin (Fintype.card n), hA.isHermitian.eigenvalues₀ k ∈ Set.Icc a b)
    {ψ φ : ℝ → ℝ} (hψφ : ∀ x ∈ Set.Icc a b, ψ x ≤ φ x) :
    cfc ψ A ≤ cfc φ A := by
  refine cfc_le_cfc_of_le_on_spectrum fun x hx ↦ hψφ x ?_
  rw [hA.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card n))
  have hi : hA.isHermitian.eigenvalues i = hA.isHermitian.eigenvalues₀ (e.symm i) := rfl
  rw [hi]
  exact hspec (e.symm i)

/-- Counterexample showing Loewner monotonicity fails for general monotone scalar functions:
`ψ(x) = x ^ 3` is monotone on all of `ℝ`, `A` and `B` are `2 × 2` positive semidefinite matrices
with `A ≤ B`, yet `¬ (cfc ψ A ≤ cfc ψ B)`. -/
theorem not_cfc_mono_of_monotone :
    let A : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0)
    let B : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j : Fin 2 ↦ if i = 0 ∧ j = 0 then (2 : ℝ) else 1)
    let ψ : ℝ → ℝ := fun x ↦ x ^ 3
    A.PosSemidef ∧ B.PosSemidef ∧ A ≤ B ∧ Monotone ψ ∧ ¬ (cfc ψ A ≤ cfc ψ B) := by
  intro A B ψ
  have hA : A.PosSemidef := by
    have hvec : A = Matrix.vecMulVec ![1, 0] (star ![1, (0 : ℝ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecMulVec_apply]
    exact hvec ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hle : A ≤ B := by
    rw [Matrix.le_iff]
    have hsub : B - A = Matrix.vecMulVec ![1, 1] (star ![1, (1 : ℝ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, B, Matrix.vecMulVec_apply]
      norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hB : B.PosSemidef := by
    simpa only [add_sub_cancel] using hA.add (Matrix.le_iff.mp hle)
  have hψ : Monotone ψ := fun x y hxy ↦ by
    dsimp [ψ]
    have hdiff : y ^ 3 - x ^ 3 = (y - x) * ((y + x / 2) ^ 2 + 3 / 4 * x ^ 2) := by ring
    have hnonneg : 0 ≤ (y - x) * ((y + x / 2) ^ 2 + 3 / 4 * x ^ 2) :=
      mul_nonneg (sub_nonneg.mpr hxy) (by positivity)
    linarith
  have hnot : ¬ (cfc ψ A ≤ cfc ψ B) := by
    intro hcfc
    have hA3 : cfc ψ A = A ^ 3 := cfc_pow_id A 3 hA.isHermitian.isSelfAdjoint
    have hB3 : cfc ψ B = B ^ 3 := cfc_pow_id B 3 hB.isHermitian.isSelfAdjoint
    rw [hA3, hB3, Matrix.le_iff] at hcfc
    have hv := hcfc.dotProduct_mulVec_nonneg ![-2, 3]
    have hpow : B ^ 3 - A ^ 3 = Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (12 : ℝ) else 8) else (if j = 0 then 8 else 5)) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        (simp [A, B, pow_succ, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
    rw [hpow] at hv
    simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
    norm_num at hv
  exact ⟨hA, hB, hle, hψ, hnot⟩

private lemma eigenvalues₀_cfc_of_monotone_aux {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ) :
    (isHermitian_cfc ψ hA).eigenvalues₀ = fun k ↦ ψ (hA.eigenvalues₀ k) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hTc := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc ψ hA)
  let w := hT.eigenvectorBasis finrank_euclideanSpace
  have hw : ∀ k, (cfc ψ A).toEuclideanLin (w k) = (ψ (hA.eigenvalues₀ k) : ℝ) • w k := by
    intro k
    have heig : A.toEuclideanLin (w k) =
        (hT.eigenvalues finrank_euclideanSpace k : ℝ) • w k :=
      hT.apply_eigenvectorBasis finrank_euclideanSpace k
    have hcfc := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul ψ heig
    have hval : hT.eigenvalues finrank_euclideanSpace k = hA.eigenvalues₀ k := rfl
    simpa only [RCLike.ofReal_real_eq_id, id_eq, hval] using hcfc
  have hant : Antitone (fun k ↦ ψ (hA.eigenvalues₀ k)) :=
    fun i j hij ↦ hψ (hA.eigenvalues₀_antitone hij)
  have heq :=
    LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hTc finrank_euclideanSpace w hant hw
  simpa only [Matrix.IsHermitian.eigenvalues₀] using heq

private lemma eigenvalues₀_cfc_of_antitone_aux {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {ψ : ℝ → ℝ} (hψ : Antitone ψ) :
    (isHermitian_cfc ψ hA).eigenvalues₀ = fun k ↦ ψ (hA.eigenvalues₀ (Fin.rev k)) := by
  let hT := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA
  let hTc := Matrix.isSymmetric_toEuclideanLin_iff.mpr (isHermitian_cfc ψ hA)
  let w := (hT.eigenvectorBasis finrank_euclideanSpace).reindex Fin.revPerm
  have hw : ∀ k,
      (cfc ψ A).toEuclideanLin (w k) = (ψ (hA.eigenvalues₀ (Fin.rev k)) : ℝ) • w k := by
    intro k
    have hw_eq : w k = (hT.eigenvectorBasis finrank_euclideanSpace) (Fin.rev k) := by
      simp only [w, OrthonormalBasis.reindex_apply, Fin.revPerm_symm, Fin.revPerm_apply]
    have heig : A.toEuclideanLin (w k) =
        (hT.eigenvalues finrank_euclideanSpace (Fin.rev k) : ℝ) • w k := by
      rw [hw_eq]
      exact hT.apply_eigenvectorBasis finrank_euclideanSpace (Fin.rev k)
    have hcfc := hA.toEuclideanLin_cfc_apply_of_apply_eq_smul ψ heig
    have hval : hT.eigenvalues finrank_euclideanSpace (Fin.rev k) =
        hA.eigenvalues₀ (Fin.rev k) := rfl
    simpa only [RCLike.ofReal_real_eq_id, id_eq, hval] using hcfc
  have hant : Antitone (fun (k : Fin (Fintype.card n)) ↦ ψ (hA.eigenvalues₀ (Fin.rev k))) :=
    fun i j hij ↦ hψ (hA.eigenvalues₀_antitone (Fin.rev_le_rev.mpr hij))
  have heq :=
    LinearMap.IsSymmetric.eigenvalues_eq_of_eigenbasis hTc finrank_euclideanSpace w hant hw
  simpa only [Matrix.IsHermitian.eigenvalues₀] using heq

/-- Ordered eigenvalues of `cfc ψ A` for a monotone function `ψ`. -/
theorem eigenvalues₀_cfc_of_monotone {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {ψ : ℝ → ℝ} (hψ : Monotone ψ) (k : Fin (Fintype.card n)) :
    (isHermitian_cfc ψ hA).eigenvalues₀ k = ψ (hA.eigenvalues₀ k) :=
  congrFun (eigenvalues₀_cfc_of_monotone_aux hA hψ) k

/-- Ordered eigenvalues of `cfc ψ A` for an antitone function `ψ`. -/
theorem eigenvalues₀_cfc_of_antitone {A : Matrix n n ℝ} (hA : A.IsHermitian)
    {ψ : ℝ → ℝ} (hψ : Antitone ψ) (k : Fin (Fintype.card n)) :
    (isHermitian_cfc ψ hA).eigenvalues₀ k = ψ (hA.eigenvalues₀ (Fin.rev k)) :=
  congrFun (eigenvalues₀_cfc_of_antitone_aux hA hψ) k

/-- For positive semidefinite matrices `A ≤ B` and a monotone function `ψ : ℝ → ℝ`, the ordered
eigenvalues satisfy `λ_k(ψ(A)) ≤ λ_k(ψ(B))` for every index `k`. -/
theorem eigenvalues₀_cfc_le_of_monotone {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : A ≤ B) {ψ : ℝ → ℝ} (hψ : Monotone ψ)
    (k : Fin (Fintype.card n)) :
    (isHermitian_cfc ψ hA.isHermitian).eigenvalues₀ k ≤
      (isHermitian_cfc ψ hB.isHermitian).eigenvalues₀ k := by
  rw [eigenvalues₀_cfc_of_monotone hA.isHermitian hψ k,
    eigenvalues₀_cfc_of_monotone hB.isHermitian hψ k]
  exact hψ (eigenvalues₀_le_of_le hA hB hAB k)

/-- For positive semidefinite matrices `A ≤ B` and an antitone function `ψ : ℝ → ℝ`, the ordered
eigenvalues satisfy `λ_k(ψ(B)) ≤ λ_k(ψ(A))` for every index `k`. -/
theorem eigenvalues₀_cfc_le_of_antitone {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : A ≤ B) {ψ : ℝ → ℝ} (hψ : Antitone ψ)
    (k : Fin (Fintype.card n)) :
    (isHermitian_cfc ψ hB.isHermitian).eigenvalues₀ k ≤
      (isHermitian_cfc ψ hA.isHermitian).eigenvalues₀ k := by
  rw [eigenvalues₀_cfc_of_antitone hA.isHermitian hψ k,
    eigenvalues₀_cfc_of_antitone hB.isHermitian hψ k]
  exact hψ (eigenvalues₀_le_of_le hA hB hAB (Fin.rev k))

/-- If positive semidefinite matrices `A` and `B` commute and `A ≤ B`, then
`cfc ψ A ≤ cfc ψ B` in the Loewner order for every monotone function `ψ : ℝ → ℝ`. -/
theorem cfc_le_cfc_of_commute_of_monotone {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) (hAB : A ≤ B) (hcomm : Commute A B) {ψ : ℝ → ℝ} (hψ : Monotone ψ) :
    cfc ψ A ≤ cfc ψ B := by
  classical
  have hTA := Matrix.isSymmetric_toEuclideanLin_iff.mpr hA.isHermitian
  have hTB := Matrix.isSymmetric_toEuclideanLin_iff.mpr hB.isHermitian
  have hTcomm : Commute A.toEuclideanLin B.toEuclideanLin := by
    rw [commute_iff_eq]
    simpa only [Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same] using
      congrArg Matrix.toEuclideanLin hcomm.eq
  let V : ℝ × ℝ → Submodule ℝ (EuclideanSpace ℝ n) := fun p ↦
    Module.End.eigenspace A.toEuclideanLin p.2 ⊓ Module.End.eigenspace B.toEuclideanLin p.1
  have htop : (⨆ p : ℝ × ℝ, V p) = ⊤ := by
    rw [iSup_prod, iSup_comm]
    exact LinearMap.IsSymmetric.iSup_iSup_eigenspace_inf_eigenspace_eq_top_of_commute hTA hTB hTcomm
  have horth := LinearMap.IsSymmetric.orthogonalFamily_eigenspace_inf_eigenspace hTA hTB
  have hcfcA := isHermitian_cfc ψ hA.isHermitian
  have hcfcB := isHermitian_cfc ψ hB.isHermitian
  rw [Matrix.le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hcfcB.sub hcfcA, fun x ↦ ?_⟩
  let u : EuclideanSpace ℝ n := WithLp.toLp 2 x
  have hu_mem : u ∈ ⨆ p : ℝ × ℝ, V p := by rw [htop]; trivial
  obtain ⟨f, hfV, hfu⟩ := (Submodule.mem_iSup_iff_exists_finsupp V u).mp hu_mem
  have hfsum : u = ∑ p ∈ f.support, f p := by
    simpa [Finsupp.sum] using hfu.symm
  have hA_act : ∀ p, (cfc ψ A).toEuclideanLin (f p) = ψ p.2 • f p := fun p ↦ by
    have hmemA := (Submodule.mem_inf.mp (hfV p)).1
    rw [Module.End.mem_eigenspace_iff] at hmemA
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hA.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul ψ hmemA
  have hB_act : ∀ p, (cfc ψ B).toEuclideanLin (f p) = ψ p.1 • f p := fun p ↦ by
    have hmemB := (Submodule.mem_inf.mp (hfV p)).2
    rw [Module.End.mem_eigenspace_iff] at hmemB
    simpa only [RCLike.ofReal_real_eq_id, id_eq] using
      hB.isHermitian.toEuclideanLin_cfc_apply_of_apply_eq_smul ψ hmemB
  have hdiag : ∀ (T : Matrix n n ℝ) (c : ℝ × ℝ → ℝ),
      (∀ p, T.toEuclideanLin (f p) = c p • f p) →
      ⟪u, T.toEuclideanLin u⟫_ℝ = ∑ p ∈ f.support, c p * ‖f p‖ ^ 2 := by
    intro T c hTact
    rw [hfsum, map_sum, inner_sum]
    have hsum_rw : ∑ q ∈ f.support, ⟪∑ p ∈ f.support, f p, T.toEuclideanLin (f q)⟫_ℝ =
        ∑ q ∈ f.support, ∑ p ∈ f.support, c q * ⟪f p, f q⟫_ℝ := by
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [sum_inner]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [hTact q, inner_smul_right]
    rw [hsum_rw, Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hcross : ∀ q ∈ f.support, q ≠ p → c q * ⟪f p, f q⟫_ℝ = 0 := by
      intro q _ hqp
      have h0 : ⟪f p, f q⟫_ℝ = 0 := horth.pairwise hqp (hfV q) (f p) (hfV p)
      rw [h0, mul_zero]
    rw [Finset.sum_eq_single p (fun q hq hqp ↦ hcross q hq hqp)
      (fun hp ↦ by simp only [Finsupp.mem_support_iff, ne_eq, not_not] at hp; simp [hp])]
    rw [real_inner_self_eq_norm_sq]
  have hinnerA : ⟪u, (cfc ψ A).toEuclideanLin u⟫_ℝ = ∑ p ∈ f.support, ψ p.2 * ‖f p‖ ^ 2 :=
    hdiag (cfc ψ A) (fun p ↦ ψ p.2) hA_act
  have hinnerB : ⟪u, (cfc ψ B).toEuclideanLin u⟫_ℝ = ∑ p ∈ f.support, ψ p.1 * ‖f p‖ ^ 2 :=
    hdiag (cfc ψ B) (fun p ↦ ψ p.1) hB_act
  have hle_sum : ⟪u, (cfc ψ A).toEuclideanLin u⟫_ℝ ≤ ⟪u, (cfc ψ B).toEuclideanLin u⟫_ℝ := by
    rw [hinnerA, hinnerB]
    refine Finset.sum_le_sum fun p _ ↦ ?_
    by_cases hfp : f p = 0
    · simp [hfp]
    · have hfp_pos : 0 < ‖f p‖ ^ 2 := pow_pos (norm_pos_iff.mpr hfp) 2
      have hmemA := Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp (hfV p)).1
      have hmemB := Module.End.mem_eigenspace_iff.mp (Submodule.mem_inf.mp (hfV p)).2
      have hdiff_nonneg : 0 ≤ ⟪f p, (B - A).toEuclideanLin (f p)⟫_ℝ := by
        rw [real_inner_toEuclideanLin]
        have hdot := (Matrix.le_iff.mp hAB).dotProduct_mulVec_nonneg (f p).ofLp
        rwa [star_trivial] at hdot
      have heval : ⟪f p, (B - A).toEuclideanLin (f p)⟫_ℝ = (p.1 - p.2) * ‖f p‖ ^ 2 := by
        rw [map_sub, LinearMap.sub_apply, hmemB, hmemA, inner_sub_right, inner_smul_right,
          inner_smul_right, real_inner_self_eq_norm_sq]
        ring
      rw [heval] at hdiff_nonneg
      have hp12 : p.2 ≤ p.1 := by
        have hsub : 0 ≤ p.1 - p.2 := (mul_nonneg_iff_left_nonneg_of_pos hfp_pos).mp hdiff_nonneg
        linarith
      exact mul_le_mul_of_nonneg_right (hψ hp12) (sq_nonneg _)
  have hsub_inner : ⟪u, (cfc ψ B - cfc ψ A).toEuclideanLin u⟫_ℝ =
      ⟪u, (cfc ψ B).toEuclideanLin u⟫_ℝ - ⟪u, (cfc ψ A).toEuclideanLin u⟫_ℝ := by
    rw [map_sub, LinearMap.sub_apply, inner_sub_right]
  have hfinal : star x ⬝ᵥ (cfc ψ B - cfc ψ A) *ᵥ x =
      ⟪u, (cfc ψ B - cfc ψ A).toEuclideanLin u⟫_ℝ := by
    rw [star_trivial]
    exact (real_inner_toEuclideanLin (cfc ψ B - cfc ψ A) u).symm
  rw [hfinal, hsub_inner]
  linarith

end PSDComparison

/-! ### Spectral and Resolvent Helpers -/

section SpectralResolventHelpers

variable {n : Type*} [DecidableEq n]

/-- If `B` is positive semidefinite and `0 ≤ c`, then `1 + c • B` is positive definite. -/
theorem posDef_one_add_smul_of_posSemidef {B : Matrix n n ℝ} (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (1 + c • B).PosDef :=
  Matrix.PosDef.one.add_posSemidef (hB.smul hc)

variable [Fintype n]

/-- If `B` is positive semidefinite and `0 ≤ c`, then `1 + c • B` is invertible (`IsUnit`). -/
theorem isUnit_one_add_smul_of_posSemidef {B : Matrix n n ℝ} (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : IsUnit (1 + c • B) :=
  (posDef_one_add_smul_of_posSemidef hB hc).isUnit

/-- Resolvent functional-calculus identity for positive semidefinite `B` and `0 ≤ c`:
`cfc (fun x ↦ (1 + c * x)⁻¹) B = (1 + c • B)⁻¹`. -/
theorem cfc_inv_one_add_smul_eq {B : Matrix n n ℝ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    cfc (fun x : ℝ ↦ (1 + c * x)⁻¹) B = (1 + c • B)⁻¹ := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) := B.finite_real_spectrum.continuousOn f
  have hden : ∀ x ∈ spectrum ℝ B, 1 + c * x ≠ 0 := fun x hx ↦ by
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB.nonneg hx
    positivity
  have hpoly : cfc (fun x : ℝ ↦ 1 + c * x) B = 1 + c • B := by
    have hadd := cfc_const_add 1 (fun x : ℝ ↦ c * x) B (hcont _) hB.isHermitian.isSelfAdjoint
    simpa only [cfc_const_mul c (fun x : ℝ ↦ x) B (hcont _),
      cfc_id' ℝ B hB.isHermitian.isSelfAdjoint, Algebra.algebraMap_eq_smul_one, one_smul] using
      hadd
  rw [← hpoly, Matrix.nonsing_inv_eq_ringInverse,
    cfc_inv (fun x : ℝ ↦ 1 + c * x) B hden (hcont _) hB.isHermitian.isSelfAdjoint]

/-- Resolvent-product functional-calculus identity for positive semidefinite `B` and `0 ≤ c`:
`cfc (fun x ↦ x / (1 + c * x)) B = B * (1 + c • B)⁻¹`. -/
theorem cfc_div_one_add_mul_eq {B : Matrix n n ℝ} (hB : B.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    cfc (fun x : ℝ ↦ x / (1 + c * x)) B = B * (1 + c • B)⁻¹ := by
  rw [← cfc_inv_one_add_smul_eq hB hc, hB.isHermitian.mul_cfc]
  exact cfc_congr fun x _ ↦ (div_eq_mul_inv x (1 + c * x)).symm

/-- For positive semidefinite `B` and `0 ≤ c`, `B * (1 + c • B)⁻¹` is positive semidefinite. -/
theorem posSemidef_mul_inv_one_add_smul {B : Matrix n n ℝ} (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) : (B * (1 + c • B)⁻¹).PosSemidef := by
  rw [← cfc_div_one_add_mul_eq hB hc]
  refine Matrix.LE.le.posSemidef (cfc_nonneg fun x hx ↦ ?_)
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB.nonneg hx
  exact div_nonneg hx0 (by positivity)

private lemma eigenvalues₀_congr {A B : Matrix n n ℝ} (h : A = B)
    (hA : A.IsHermitian) (hB : B.IsHermitian) : hA.eigenvalues₀ = hB.eigenvalues₀ := by
  subst h; rfl

/-- Ordered eigenvalues of `B * (1 + c • B)⁻¹` for positive semidefinite `B` and `0 ≤ c`:
`λ_k(B * (1 + c • B)⁻¹) = λ_k(B) / (1 + c * λ_k(B))`. -/
theorem eigenvalues₀_mul_inv_one_add_smul {B : Matrix n n ℝ} (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) (k : Fin (Fintype.card n)) :
    (posSemidef_mul_inv_one_add_smul hB hc).isHermitian.eigenvalues₀ k =
      hB.isHermitian.eigenvalues₀ k / (1 + c * hB.isHermitian.eigenvalues₀ k) := by
  let g : ℝ → ℝ := fun x ↦ if 0 ≤ x then x / (1 + c * x) else 0
  have hg_mono : Monotone g := by
    intro x y hxy
    by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
    · simp only [g, hx, ↓reduceIte, hy]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    · exfalso; exact hy (hx.trans hxy)
    · simp only [g, hx, ↓reduceIte, hy]
      exact div_nonneg hy (by positivity)
    · simp only [g, hx, ↓reduceIte, hy, le_rfl]
  have hcfc : B * (1 + c • B)⁻¹ = cfc g B := by
    rw [← cfc_div_one_add_mul_eq hB hc]
    refine cfc_congr fun x hx ↦ ?_
    simp only [g, spectrum_nonneg_of_nonneg hB.nonneg hx, ↓reduceIte]
  have hcongr := congrFun
    (eigenvalues₀_congr hcfc (posSemidef_mul_inv_one_add_smul hB hc).isHermitian
      (isHermitian_cfc g hB.isHermitian)) k
  rw [hcongr, eigenvalues₀_cfc_of_monotone hB.isHermitian hg_mono k]
  simp only [g, hB.eigenvalues₀_nonneg k, ↓reduceIte]

/-- Functional calculus identity for `ψ₁(x) = x * (1 + x)⁻¹` at positive semidefinite `B`. -/
theorem cfc_psi1_eq {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    cfc (fun x : ℝ ↦ x * (1 + x)⁻¹) B = B * (1 + B)⁻¹ := by
  simpa only [one_mul, one_smul, div_eq_mul_inv] using cfc_div_one_add_mul_eq hB zero_le_one

/-- Scaled functional calculus identity for `x ↦ x * ((1 + c * x)⁻¹) ^ 2` at PSD `B` (`0 ≤ c`).
-/
theorem cfc_mul_inv_one_add_smul_sq_eq {B : Matrix n n ℝ} (hB : B.PosSemidef)
    {c : ℝ} (hc : 0 ≤ c) :
    cfc (fun x : ℝ ↦ x * ((1 + c * x)⁻¹) ^ 2) B = B * ((1 + c • B)⁻¹) ^ 2 := by
  have hcont (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ B) := B.finite_real_spectrum.continuousOn f
  calc cfc (fun x : ℝ ↦ x * ((1 + c * x)⁻¹) ^ 2) B
      = cfc (fun x : ℝ ↦ (x / (1 + c * x)) * (1 + c * x)⁻¹) B :=
          cfc_congr fun x _ ↦ by rw [div_eq_mul_inv, sq, mul_assoc]
    _ = cfc (fun x : ℝ ↦ x / (1 + c * x)) B * cfc (fun x : ℝ ↦ (1 + c * x)⁻¹) B :=
          cfc_mul _ _ B (hcont _) (hcont _)
    _ = (B * (1 + c • B)⁻¹) * (1 + c • B)⁻¹ := by
          rw [cfc_div_one_add_mul_eq hB hc, cfc_inv_one_add_smul_eq hB hc]
    _ = B * ((1 + c • B)⁻¹) ^ 2 := by rw [sq, Matrix.mul_assoc]

/-- Functional calculus identity for `ψ₂(x) = x * ((1 + x)⁻¹) ^ 2` at positive semidefinite `B`. -/
theorem cfc_psi2_eq {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    cfc (fun x : ℝ ↦ x * ((1 + x)⁻¹) ^ 2) B = B * ((1 + B)⁻¹) ^ 2 := by
  simpa only [one_mul, one_smul] using cfc_mul_inv_one_add_smul_sq_eq hB zero_le_one

section L2NormHelpers

open scoped Matrix.Norms.L2Operator

/-- For positive semidefinite `P`, `‖(1 + P)⁻¹‖ ≤ 1`. -/
theorem l2_opNorm_inv_one_add_posSemidef_le_one {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ‖(1 + P)⁻¹‖ ≤ 1 := by
  have hcfc : (1 + P)⁻¹ = cfc (fun x : ℝ ↦ (1 + x)⁻¹) P := by
    simpa only [one_mul, one_smul] using (cfc_inv_one_add_smul_eq hP zero_le_one).symm
  rw [hcfc]
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hP.nonneg hx
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (by positivity))]
  exact inv_le_one_of_one_le₀ (by linarith)

/-- For positive semidefinite `P`, `‖P * (1 + P)⁻¹‖ ≤ 1`. -/
theorem l2_opNorm_mul_inv_one_add_posSemidef_le_one {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ‖P * (1 + P)⁻¹‖ ≤ 1 := by
  rw [← cfc_psi1_eq hP]
  refine norm_cfc_le zero_le_one fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hP.nonneg hx
  rw [Real.norm_of_nonneg (mul_nonneg hx0 (inv_nonneg.mpr (by positivity))), ← div_eq_mul_inv]
  exact (div_le_one (by linarith)).mpr (by linarith)

/-- For positive semidefinite `P`, `‖P * ((1 + P)⁻¹) ^ 2‖ ≤ 1 / 4`. -/
theorem l2_opNorm_mul_inv_one_add_sq_posSemidef_le {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ‖P * ((1 + P)⁻¹) ^ 2‖ ≤ 1 / 4 := by
  rw [← cfc_psi2_eq hP]
  refine norm_cfc_le (by norm_num) fun x hx ↦ ?_
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hP.nonneg hx
  rw [Real.norm_of_nonneg (mul_nonneg hx0 (sq_nonneg _)), inv_pow, ← div_eq_mul_inv,
    div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith [sq_nonneg (1 - x)]

/-- Coarse `1 / 2` bound for `‖P * ((1 + P)⁻¹) ^ 2‖` when `P` is positive semidefinite. -/
theorem l2_opNorm_mul_inv_one_add_sq_posSemidef_le_half {P : Matrix n n ℝ} (hP : P.PosSemidef) :
    ‖P * ((1 + P)⁻¹) ^ 2‖ ≤ 1 / 2 :=
  (l2_opNorm_mul_inv_one_add_sq_posSemidef_le hP).trans (by norm_num)

omit [DecidableEq n] in
/-- Resolvent-sandwich norm bound: for any `Z : Matrix m n ℝ` and `0 < h`,
`‖(1 + h • (Z * Zᵀ))⁻¹ * (Z * Zᵀ) * (1 + h • (Z * Zᵀ))⁻¹‖ ≤ (4 * h)⁻¹`. -/
theorem l2_opNorm_inv_one_add_mul_transpose_mul_inv_le {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix m n ℝ) {h : ℝ} (hh : 0 < h) :
    ‖(1 + h • (Z * Zᵀ))⁻¹ * (Z * Zᵀ) * (1 + h • (Z * Zᵀ))⁻¹‖ ≤ (4 * h)⁻¹ := by
  classical
  let P : Matrix m m ℝ := h • (Z * Zᵀ)
  have hZZt : (Z * Zᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Z
  have hP : P.PosSemidef := hZZt.smul hh.le
  have hcomm : Commute (1 + P) P := by
    rw [commute_iff_eq, add_mul, mul_add, one_mul, mul_one]
  have hunit : IsUnit (1 + P) := isUnit_one_add_smul_of_posSemidef hZZt hh.le
  have hinv_comm : (1 + P)⁻¹ * P = P * (1 + P)⁻¹ := by
    let _ : Invertible (1 + P) := hunit.invertible
    calc (1 + P)⁻¹ * P
        = (1 + P)⁻¹ * (P * (1 + P) * (1 + P)⁻¹) := by
            rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = (1 + P)⁻¹ * ((1 + P) * P) * (1 + P)⁻¹ := by
            rw [hcomm.eq]; simp only [Matrix.mul_assoc]
      _ = P * (1 + P)⁻¹ := by
            rw [← Matrix.mul_assoc (1 + P)⁻¹, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have heq : (1 + h • (Z * Zᵀ))⁻¹ * (Z * Zᵀ) * (1 + h • (Z * Zᵀ))⁻¹ =
      h⁻¹ • (P * ((1 + P)⁻¹) ^ 2) := by
    change (1 + P)⁻¹ * (Z * Zᵀ) * (1 + P)⁻¹ = h⁻¹ • (P * ((1 + P)⁻¹) ^ 2)
    have hZeq : Z * Zᵀ = h⁻¹ • P := by
      dsimp [P]; rw [smul_smul, inv_mul_cancel₀ hh.ne', one_smul]
    rw [hZeq, Matrix.mul_smul, Matrix.smul_mul, hinv_comm, Matrix.mul_assoc, ← sq]
  rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh.le)]
  calc h⁻¹ * ‖P * ((1 + P)⁻¹) ^ 2‖ ≤ h⁻¹ * (1 / 4) :=
        mul_le_mul_of_nonneg_left (l2_opNorm_mul_inv_one_add_sq_posSemidef_le hP)
          (inv_nonneg.mpr hh.le)
    _ = (4 * h)⁻¹ := by ring

omit [DecidableEq n] in
/-- Ridge-regression operator norm bound: for any `Z : Matrix m n ℝ` and `0 < h`,
`‖Zᵀ * (1 + h • (Z * Zᵀ))⁻¹‖ ≤ (Real.sqrt h)⁻¹`. -/
theorem l2_opNorm_transpose_mul_inv_one_add_le {m : Type*} [Fintype m] [DecidableEq m]
    (Z : Matrix m n ℝ) {h : ℝ} (hh : 0 < h) :
    ‖Zᵀ * (1 + h • (Z * Zᵀ))⁻¹‖ ≤ (Real.sqrt h)⁻¹ := by
  classical
  let W : Matrix n m ℝ := Zᵀ * (1 + h • (Z * Zᵀ))⁻¹
  have hZZt : (Z * Zᵀ).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose Z
  have hinv_symm : ((1 + h • (Z * Zᵀ))⁻¹)ᵀ = (1 + h • (Z * Zᵀ))⁻¹ :=
    (posDef_one_add_smul_of_posSemidef hZZt hh.le).inv.isHermitian.eq
  have hWtW : Wᴴ * W = (1 + h • (Z * Zᵀ))⁻¹ * (Z * Zᵀ) * (1 + h • (Z * Zᵀ))⁻¹ := by
    simp only [W, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul,
      Matrix.transpose_transpose, hinv_symm, Matrix.mul_assoc]
  have hsq : ‖W‖ ^ 2 ≤ ((Real.sqrt h)⁻¹) ^ 2 := by
    rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self W, hWtW, inv_pow, Real.sq_sqrt hh.le]
    refine (l2_opNorm_inv_one_add_mul_transpose_mul_inv_le Z hh).trans ?_
    exact inv_anti₀ hh (by linarith)
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

end L2NormHelpers

end SpectralResolventHelpers

/-! ### Lemma B.3: Counterexample and Repaired Bounds -/

section LemmaB3Counterexample

private lemma lemCcmp_counterexample_setup :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
    A.PosSemidef ∧ B.PosSemidef ∧ (1 : ℝ) • 1 ≤ A ∧ A ≤ (3 : ℝ) • 1 ∧
      (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ = Matrix.of (fun i j : Fin 2 ↦
        if i = 0 then (if j = 0 then (27 / 169 : ℝ) else -16 / 169)
        else (if j = 0 then (-16 / 169 : ℝ) else 22 / 169)) := by
  intro B A
  have hmA : (1 : ℝ) • 1 ≤ A := by
    rw [Matrix.le_iff]
    have hsub : A - (1 : ℝ) • 1 = Matrix.vecMulVec ![1, 1] (star ![1, (1 : ℝ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecMulVec_apply]
      all_goals norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hAM : A ≤ (3 : ℝ) • 1 := by
    rw [Matrix.le_iff]
    have hsub : (3 : ℝ) • 1 - A = Matrix.vecMulVec ![1, -1] (star ![1, (-1 : ℝ)]) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.vecMulVec_apply]
      all_goals norm_num
    exact hsub ▸ Matrix.posSemidef_vecMulVec_self_star _
  have hA : A.PosSemidef := by
    have h1 : ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
      (Matrix.PosDef.one.smul zero_lt_one).posSemidef
    simpa only [add_sub_cancel] using h1.add (Matrix.le_iff.mp hmA)
  have hB : B.PosSemidef := Matrix.PosSemidef.diagonal fun i ↦ by fin_cases i <;> norm_num
  have hinv1 : (1 + B * A)⁻¹ = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (5 / 13 : ℝ) else -1 / 13)
      else (if j = 0 then (-2 / 13 : ℝ) else 3 / 13)) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  have hinv2 : (1 + A * B)⁻¹ = Matrix.of (fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then (5 / 13 : ℝ) else -2 / 13)
      else (if j = 0 then (-1 / 13 : ℝ) else 3 / 13)) := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, B, Matrix.mul_apply, Fin.sum_univ_two]; norm_num)
  refine ⟨hA, hB, hmA, hAM, ?_⟩
  rw [hinv1, hinv2]
  ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals norm_num

/-- Counterexample showing that the matrix-square upper Loewner bound
`(1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ ≤ B * ((1 + m • B)⁻¹) ^ 2` fails in general for
non-commuting positive semidefinite matrices `A, B` with `m • 1 ≤ A ≤ M • 1`: for
`B = diag(1, 2)` and `A = [[2, 1], [1, 2]]` (`1 • 1 ≤ A ≤ 3 • 1`), the upper bound fails. -/
theorem not_lem_Ccmp_loewner_upper :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
    A.PosSemidef ∧ B.PosSemidef ∧ (1 : ℝ) • 1 ≤ A ∧ A ≤ (3 : ℝ) • 1 ∧
      ¬ ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ ≤ B * ((1 + (1 : ℝ) • B)⁻¹) ^ 2) := by
  intro B A
  obtain ⟨hA, hB, hmA, hAM, hK⟩ := lemCcmp_counterexample_setup
  refine ⟨hA, hB, hmA, hAM, fun hle ↦ ?_⟩
  have hinvB : (1 + (1 : ℝ) • B)⁻¹ = Matrix.diagonal ![1 / 2, 1 / 3] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hv := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg ![1, -1]
  rw [hK, hinvB] at hv
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.mul_apply, sq, B, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
  norm_num at hv

/-- Counterexample showing that the matrix-square lower Loewner bound
`B * ((1 + M • B)⁻¹) ^ 2 ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹` fails in general for
non-commuting positive semidefinite matrices `A, B` with `m • 1 ≤ A ≤ M • 1`: for
`B = diag(1, 2)` and `A = [[2, 1], [1, 2]]` (`1 • 1 ≤ A ≤ 3 • 1`), the lower bound fails. -/
theorem not_lem_Ccmp_loewner_lower :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of (fun i j : Fin 2 ↦ if i = j then (2 : ℝ) else 1)
    A.PosSemidef ∧ B.PosSemidef ∧ (1 : ℝ) • 1 ≤ A ∧ A ≤ (3 : ℝ) • 1 ∧
      ¬ (B * ((1 + (3 : ℝ) • B)⁻¹) ^ 2 ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹) := by
  intro B A
  obtain ⟨hA, hB, hmA, hAM, hK⟩ := lemCcmp_counterexample_setup
  refine ⟨hA, hB, hmA, hAM, fun hle ↦ ?_⟩
  have hinvB : (1 + (3 : ℝ) • B)⁻¹ = Matrix.diagonal ![1 / 4, 1 / 7] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals norm_num
  have hv := (Matrix.le_iff.mp hle).dotProduct_mulVec_nonneg ![1, 1]
  rw [hK, hinvB] at hv
  simp only [star_trivial, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Matrix.sub_apply,
    Matrix.mul_apply, sq, B, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv
  norm_num at hv

end LemmaB3Counterexample

section LemmaB3Repaired

variable {n : Type*} [Fintype n] [DecidableEq n]

private lemma isUnit_one_add_mul_of_posSemidef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : IsUnit (1 + B * A) ∧ IsUnit (1 + A * B) := by
  let S : Matrix n n ℝ := CFC.sqrt B
  have hSsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian.eq
  have hSAS : (S * A * S).PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSt] at h
  have hU_SAS : IsUnit (1 + S * A * S) := (Matrix.PosDef.one.add_posSemidef hSAS).isUnit
  have hU_BA : IsUnit (1 + B * A) := by
    have heq : 1 + B * A = 1 + S * (S * A) := by rw [← Matrix.mul_assoc, hSsq]
    rw [heq, Matrix.isUnit_one_add_mul_iff]
    simpa only [Matrix.mul_assoc] using hU_SAS
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hBt : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hU_AB : IsUnit (1 + A * B) := by
    have heq : (1 + B * A)ᵀ = 1 + A * B := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hAt, hBt]
    rw [← heq, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose, ← Matrix.isUnit_iff_isUnit_det]
    exact hU_BA
  exact ⟨hU_BA, hU_AB⟩

private lemma kalman_cov_eq_mul_transpose {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    let S : Matrix n n ℝ := CFC.sqrt B
    let C : Matrix n n ℝ := S * A * S
    (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ = (S * (1 + C)⁻¹) * (S * (1 + C)⁻¹)ᵀ := by
  intro S C
  have hSsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian.eq
  have hC : C.PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSt] at h
  have hU_BA : IsUnit (1 + B * A) := (isUnit_one_add_mul_of_posSemidef hA hB).1
  have hU_C : IsUnit (1 + C) := (Matrix.PosDef.one.add_posSemidef hC).isUnit
  have hinter : (1 + B * A) * S = S * (1 + C) := by
    calc (1 + B * A) * S = S + B * A * S := by rw [Matrix.add_mul, Matrix.one_mul]
      _ = S + S * (S * A * S) := by rw [← hSsq]; simp only [Matrix.mul_assoc]
      _ = S * (1 + C) := by rw [Matrix.mul_add, Matrix.mul_one]
  let _ : Invertible (1 + B * A) := hU_BA.invertible
  let _ : Invertible (1 + C) := hU_C.invertible
  have hleft : (1 + B * A)⁻¹ * S = S * (1 + C)⁻¹ := by
    calc (1 + B * A)⁻¹ * S
        = (1 + B * A)⁻¹ * (S * (1 + C) * (1 + C)⁻¹) := by
            rw [Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = ((1 + B * A)⁻¹ * ((1 + B * A) * S)) * (1 + C)⁻¹ := by
            rw [hinter]; simp only [Matrix.mul_assoc]
      _ = S * (1 + C)⁻¹ := by
            rw [← Matrix.mul_assoc (1 + B * A)⁻¹, Matrix.inv_mul_of_invertible, Matrix.one_mul]
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hBt : Bᵀ = B := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hB.isHermitian.eq
  have hright : S * (1 + A * B)⁻¹ = (S * (1 + C)⁻¹)ᵀ := by
    have htr_BA : (1 + B * A)ᵀ = 1 + A * B := by
      rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_mul, hAt, hBt]
    have ht := congrArg Matrix.transpose hleft
    rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, htr_BA, hSt] at ht
    exact ht
  calc (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹
      = ((1 + B * A)⁻¹ * S) * (S * (1 + A * B)⁻¹) := by
          rw [← hSsq]; simp only [Matrix.mul_assoc]
    _ = (S * (1 + C)⁻¹) * (S * (1 + C)⁻¹)ᵀ := by rw [hleft, hright]

/-- For positive semidefinite `A` and `B`, `(1 + B * A)⁻¹ * B * (1 + A * B)⁻¹` is positive
semidefinite. -/
theorem posSemidef_kalman_cov {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹).PosSemidef := by
  rw [kalman_cov_eq_mul_transpose hA hB]
  have h := Matrix.posSemidef_self_mul_conjTranspose
    (CFC.sqrt B * (1 + CFC.sqrt B * A * CFC.sqrt B)⁻¹)
  rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h

private lemma posDef_kalman_cov_inv_eq {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosDef) :
    ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹).PosDef ∧
      ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹)⁻¹ = B⁻¹ + (2 : ℝ) • A + A * B * A := by
  let K := (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹
  let R := B⁻¹ + (2 : ℝ) • A + A * B * A
  have hU_BA : IsUnit (1 + B * A) := (isUnit_one_add_mul_of_posSemidef hA hB.posSemidef).1
  have hU_AB : IsUnit (1 + A * B) := (isUnit_one_add_mul_of_posSemidef hA hB.posSemidef).2
  let _ : Invertible B := hB.isUnit.invertible
  let _ : Invertible (1 + B * A) := hU_BA.invertible
  let _ : Invertible (1 + A * B) := hU_AB.invertible
  have hR_eq : (1 + A * B) * B⁻¹ * (1 + B * A) = R := by
    calc (1 + A * B) * B⁻¹ * (1 + B * A)
        = (B⁻¹ + A * (B * B⁻¹)) * (1 + B * A) := by
            rw [Matrix.add_mul, Matrix.one_mul, Matrix.mul_assoc]
      _ = (B⁻¹ + A) * (1 + B * A) := by rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]
      _ = B⁻¹ + B⁻¹ * B * A + A + A * B * A := by
            rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.mul_one]
            simp only [Matrix.mul_one, Matrix.mul_assoc]; abel
      _ = B⁻¹ + (2 : ℝ) • A + A * B * A := by
            rw [Matrix.inv_mul_of_invertible, Matrix.one_mul, two_smul]; abel
  have hRK : R * K = 1 := by
    rw [← hR_eq]
    calc (1 + A * B) * B⁻¹ * (1 + B * A) * ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹)
        = (1 + A * B) * B⁻¹ * ((1 + B * A) * (1 + B * A)⁻¹) * B * (1 + A * B)⁻¹ := by
            simp only [Matrix.mul_assoc]
      _ = (1 + A * B) * (B⁻¹ * B) * (1 + A * B)⁻¹ := by
            rw [Matrix.mul_inv_of_invertible, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = 1 := by
            rw [Matrix.inv_mul_of_invertible, Matrix.mul_one, Matrix.mul_inv_of_invertible]
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hR_pd : R.PosDef := by
    have h2A : ((2 : ℝ) • A).PosSemidef := hA.smul (by norm_num)
    have hABA : (A * B * A).PosSemidef := by
      have h := hB.posSemidef.conjTranspose_mul_mul_same A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hAt] at h
    exact (hB.inv.add_posSemidef h2A).add_posSemidef hABA
  have hKR : K = R⁻¹ := (Matrix.inv_eq_right_inv hRK).symm
  have hK_pd : K.PosDef := hKR ▸ hR_pd.inv
  let _ : Invertible R := hR_pd.isUnit.invertible
  have hK_inv : K⁻¹ = R := by rw [hKR, Matrix.inv_inv_of_invertible]
  exact ⟨hK_pd, hK_inv⟩

private lemma posDef_inv_add_smul_one_inv {B : Matrix n n ℝ} (hB : B.PosDef)
    {c : ℝ} (hc : 0 ≤ c) :
    (B⁻¹ + c • (1 : Matrix n n ℝ))⁻¹ = B * (1 + c • B)⁻¹ := by
  let _ : Invertible B := hB.isUnit.invertible
  let _ : Invertible (1 + c • B) := (isUnit_one_add_smul_of_posSemidef hB.posSemidef hc).invertible
  have hmul : (B⁻¹ + c • (1 : Matrix n n ℝ)) * (B * (1 + c • B)⁻¹) = 1 := by
    calc (B⁻¹ + c • (1 : Matrix n n ℝ)) * (B * (1 + c • B)⁻¹)
        = (B⁻¹ * B + c • B) * (1 + c • B)⁻¹ := by
            rw [← Matrix.mul_assoc, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
      _ = (1 + c • B) * (1 + c • B)⁻¹ := by rw [Matrix.inv_mul_of_invertible]
      _ = 1 := Matrix.mul_inv_of_invertible _
  exact Matrix.inv_eq_right_inv hmul

private lemma kalman_cov_loewner_upper_of_posDef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) {m : ℝ} (hm0 : 0 ≤ m) (hmA : m • 1 ≤ A) :
    (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ ≤ B * (1 + (2 * m) • B)⁻¹ := by
  obtain ⟨hK_pd, hK_inv⟩ := posDef_kalman_cov_inv_eq hA hB
  have hM_pd : (B⁻¹ + (2 * m) • (1 : Matrix n n ℝ)).PosDef :=
    hB.inv.add_posSemidef ((Matrix.PosDef.one (n := n) (R := ℝ)).posSemidef.smul (by positivity))
  have hAt : Aᵀ = A := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
  have hinv_le : B⁻¹ + (2 * m) • (1 : Matrix n n ℝ) ≤
      ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹)⁻¹ := by
    rw [hK_inv, Matrix.le_iff]
    have h2A : ((2 : ℝ) • A - (2 * m) • (1 : Matrix n n ℝ)).PosSemidef := by
      rw [← Matrix.le_iff, show (2 * m) • (1 : Matrix n n ℝ) = (2 : ℝ) • (m • 1) by rw [smul_smul]]
      exact smul_le_smul_of_nonneg_left hmA (by norm_num)
    have hABA : (A * B * A).PosSemidef := by
      have h := hB.posSemidef.conjTranspose_mul_mul_same A
      rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hAt] at h
    have hdiff : B⁻¹ + (2 : ℝ) • A + A * B * A - (B⁻¹ + (2 * m) • 1) =
        ((2 : ℝ) • A - (2 * m) • 1) + A * B * A := by abel
    rw [hdiff]
    exact h2A.add hABA
  have hle := hM_pd.inv_le_inv hinv_le
  let _ : Invertible ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹) := hK_pd.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible, posDef_inv_add_smul_one_inv hB (by positivity)] at hle
  exact hle

omit [Fintype n] in
private lemma tendsto_add_smul_one_nhdsWithin (B : Matrix n n ℝ) :
    Tendsto (fun ε : ℝ ↦ B + ε • (1 : Matrix n n ℝ)) (𝓝[>] 0) (𝓝 B) := by
  have hcont : Continuous (fun ε : ℝ ↦ B + ε • (1 : Matrix n n ℝ)) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Tendsto (fun ε : ℝ ↦ B + ε • (1 : Matrix n n ℝ)) (𝓝 0) (𝓝 B) := by
    simpa only [zero_smul, add_zero] using hcont.continuousAt (x := (0 : ℝ)).tendsto
  exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_matrix_inv_of_tendsto {f : ℝ → Matrix n n ℝ} {M₀ : Matrix n n ℝ}
    (hf : Tendsto f (𝓝[>] 0) (𝓝 M₀)) (hdet : IsUnit M₀) :
    Tendsto (fun ε : ℝ ↦ (f ε)⁻¹) (𝓝[>] 0) (𝓝 M₀⁻¹) := by
  have hdet0 : M₀.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det _).mp hdet |>.ne_zero
  have hcont : ContinuousAt Inv.inv M₀ :=
    continuousAt_matrix_inv M₀ (by rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ hdet0)
  exact hcont.tendsto.comp hf

private lemma tendsto_kalman_cov_perturb {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    Tendsto (fun ε : ℝ ↦
        (1 + (B + ε • 1) * A)⁻¹ * (B + ε • 1) * (1 + A * (B + ε • 1))⁻¹)
      (𝓝[>] 0) (𝓝 ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹)) := by
  have hB_t := tendsto_add_smul_one_nhdsWithin B
  have h1 := tendsto_matrix_inv_of_tendsto (tendsto_const_nhds.add (hB_t.mul tendsto_const_nhds))
    (isUnit_one_add_mul_of_posSemidef hA hB).1
  have h2 := tendsto_matrix_inv_of_tendsto (tendsto_const_nhds.add (tendsto_const_nhds.mul hB_t))
    (isUnit_one_add_mul_of_posSemidef hA hB).2
  exact (h1.mul hB_t).mul h2

private lemma tendsto_mul_inv_one_add_smul_perturb {B : Matrix n n ℝ} (hB : B.PosSemidef)
    {c : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀) (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀)) :
    Tendsto (fun ε : ℝ ↦ (B + ε • 1) * (1 + c ε • (B + ε • 1))⁻¹) (𝓝[>] 0)
      (𝓝 (B * (1 + c₀ • B)⁻¹)) := by
  have hB_t := tendsto_add_smul_one_nhdsWithin B
  have hinv := tendsto_matrix_inv_of_tendsto
    (tendsto_const_nhds.add (hc.smul hB_t)) (isUnit_one_add_smul_of_posSemidef hB hc₀)
  exact hB_t.mul hinv

private lemma kalman_cov_loewner_lower_limit {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) {c : ℝ → ℝ} {c₀ : ℝ} (hc₀ : 0 ≤ c₀)
    (hc : Tendsto c (𝓝[>] 0) (𝓝 c₀))
    (hle : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (B + ε • 1) * (1 + c ε • (B + ε • 1))⁻¹ ≤
        (1 + (B + ε • 1) * A)⁻¹ * (B + ε • 1) * (1 + A * (B + ε • 1))⁻¹) :
    B * (1 + c₀ • B)⁻¹ ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ :=
  le_of_tendsto_of_tendsto (tendsto_mul_inv_one_add_smul_perturb hB hc₀ hc)
    (tendsto_kalman_cov_perturb hA hB) hle

/-- Upper Loewner bound for the Kalman covariance update: for positive semidefinite
`A, B` with `0 ≤ m` and `m • 1 ≤ A`,
`(1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ ≤ B * (1 + (2 * m) • B)⁻¹`. -/
theorem kalman_cov_loewner_upper {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {m : ℝ} (hm0 : 0 ≤ m) (hmA : m • 1 ≤ A) :
    (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ ≤ B * (1 + (2 * m) • B)⁻¹ := by
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (1 + (B + ε • 1) * A)⁻¹ * (B + ε • 1) * (1 + A * (B + ε • 1))⁻¹ ≤
        (B + ε • 1) * (1 + (2 * m) • (B + ε • 1))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact kalman_cov_loewner_upper_of_posDef hA
      (add_comm (ε • (1 : Matrix n n ℝ)) B ▸
        ((Matrix.PosDef.one (n := n) (R := ℝ)).smul hε).add_posSemidef hB) hm0 hmA
  exact le_of_tendsto_of_tendsto (tendsto_kalman_cov_perturb hA hB)
    (tendsto_mul_inv_one_add_smul_perturb hB (by positivity) tendsto_const_nhds) hle

section L2NormB3

open scoped Matrix.Norms.L2Operator

private lemma posSemidef_le_l2_opNorm_smul_one {B : Matrix n n ℝ} (hB : B.PosSemidef) :
    B ≤ ‖B‖ • (1 : Matrix n n ℝ) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  refine le_algebraMap_of_spectrum_le (fun x hx ↦ ?_) hB.isHermitian.isSelfAdjoint
  rw [hB.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
  obtain ⟨i, rfl⟩ := hx
  calc hB.isHermitian.eigenvalues i
      ≤ |hB.isHermitian.eigenvalues i| := le_abs_self _
    _ = ‖hB.isHermitian.eigenvalues i‖ := (Real.norm_eq_abs _).symm
    _ ≤ ‖hB.isHermitian.eigenvalues‖ := norm_le_pi_norm _ i
    _ = ‖B‖ := hB.isHermitian.l2_opNorm_eq_norm_eigenvalues.symm

private lemma kalman_cov_loewner_lower_of_posDef {A B : Matrix n n ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) {M : ℝ} (hM0 : 0 ≤ M) (hAM : A ≤ M • 1) :
    B * (1 + (2 * M + M ^ 2 * ‖B‖) • B)⁻¹ ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ := by
  obtain ⟨hK_pd, hK_inv⟩ := posDef_kalman_cov_inv_eq hA hB
  have hc0 : 0 ≤ 2 * M + M ^ 2 * ‖B‖ := by positivity
  have hAsq : A * A ≤ M ^ 2 • (1 : Matrix n n ℝ) := by
    have hspec : ∀ x ∈ spectrum ℝ A, x ^ 2 ≤ M ^ 2 := fun x hx ↦ by
      have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hA.nonneg hx
      have hxM : x ≤ M :=
        (le_algebraMap_iff_spectrum_le (ha := hA.isHermitian.isSelfAdjoint)).mp
          (by simpa only [Algebra.algebraMap_eq_smul_one] using hAM) x hx
      nlinarith
    have hcfc : cfc (fun x : ℝ ↦ x ^ 2) A = A * A := by
      rw [cfc_pow_id A 2 hA.isHermitian.isSelfAdjoint, sq]
    rw [← hcfc, ← Algebra.algebraMap_eq_smul_one]
    exact cfc_le_algebraMap (fun x : ℝ ↦ x ^ 2) (M ^ 2) A hspec
      (A.finite_real_spectrum.continuousOn _) hA.isHermitian.isSelfAdjoint
  have hABA : A * B * A ≤ (M ^ 2 * ‖B‖) • (1 : Matrix n n ℝ) := by
    have hB_le : B ≤ ‖B‖ • (1 : Matrix n n ℝ) := posSemidef_le_l2_opNorm_smul_one hB.posSemidef
    have hAt : Aᵀ = A := by
      simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.isHermitian.eq
    have h1 : A * B * A ≤ A * (‖B‖ • (1 : Matrix n n ℝ)) * A := by
      simpa only [hAt] using mul_le_mul_transpose hB_le A
    have h2 : A * (‖B‖ • (1 : Matrix n n ℝ)) * A = ‖B‖ • (A * A) := by
      rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
    have h3 : ‖B‖ • (A * A) ≤ ‖B‖ • (M ^ 2 • (1 : Matrix n n ℝ)) :=
      smul_le_smul_of_nonneg_left hAsq (norm_nonneg B)
    rw [smul_smul, mul_comm ‖B‖ (M ^ 2)] at h3
    exact h1.trans (h2 ▸ h3)
  have h2A : (2 : ℝ) • A ≤ (2 * M) • (1 : Matrix n n ℝ) := by
    rw [show (2 * M) • (1 : Matrix n n ℝ) = (2 : ℝ) • (M • 1) by rw [smul_smul]]
    exact smul_le_smul_of_nonneg_left hAM (by norm_num)
  have hinv_le : ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹)⁻¹ ≤
      B⁻¹ + (2 * M + M ^ 2 * ‖B‖) • (1 : Matrix n n ℝ) := by
    rw [hK_inv]
    have hsum : B⁻¹ + (2 : ℝ) • A + A * B * A ≤ B⁻¹ + (2 * M) • 1 + (M ^ 2 * ‖B‖) • 1 :=
      add_le_add (add_le_add_right h2A B⁻¹) hABA
    simpa only [add_assoc, ← add_smul] using hsum
  have hle := hK_pd.inv.inv_le_inv hinv_le
  let _ : Invertible ((1 + B * A)⁻¹ * B * (1 + A * B)⁻¹) := hK_pd.isUnit.invertible
  rw [Matrix.inv_inv_of_invertible, posDef_inv_add_smul_one_inv hB hc0] at hle
  exact hle

/-- General lower Loewner bound for the Kalman covariance update: for positive
semidefinite `A, B` with `0 ≤ M` and `A ≤ M • 1`,
`B * (1 + (2 * M + M ^ 2 * ‖B‖) • B)⁻¹ ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹`. -/
theorem kalman_cov_loewner_lower_general {A B : Matrix n n ℝ} (hA : A.PosSemidef)
    (hB : B.PosSemidef) {M : ℝ} (hM0 : 0 ≤ M) (hAM : A ≤ M • 1) :
    B * (1 + (2 * M + M ^ 2 * ‖B‖) • B)⁻¹ ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ := by
  have hle : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (B + ε • 1) * (1 + (2 * M + M ^ 2 * ‖B + ε • (1 : Matrix n n ℝ)‖) • (B + ε • 1))⁻¹ ≤
        (1 + (B + ε • 1) * A)⁻¹ * (B + ε • 1) * (1 + A * (B + ε • 1))⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact kalman_cov_loewner_lower_of_posDef hA
      (add_comm (ε • (1 : Matrix n n ℝ)) B ▸
        ((Matrix.PosDef.one (n := n) (R := ℝ)).smul hε).add_posSemidef hB) hM0 hAM
  have hnorm : Tendsto (fun ε : ℝ ↦ ‖B + ε • (1 : Matrix n n ℝ)‖) (𝓝[>] 0) (𝓝 ‖B‖) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro δ hδ
    refine ⟨δ, hδ, fun {ε} _ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    calc |‖B + ε • (1 : Matrix n n ℝ)‖ - ‖B‖|
        ≤ ‖(B + ε • (1 : Matrix n n ℝ)) - B‖ := abs_norm_sub_norm_le _ _
      _ = |ε| * ‖(1 : Matrix n n ℝ)‖ := by simp [norm_smul, Real.norm_eq_abs]
      _ ≤ |ε| * 1 := mul_le_mul_of_nonneg_left Matrix.l2_opNorm_one_le (abs_nonneg _)
      _ < δ := by simpa [Real.dist_eq] using hdist
  have hc : Tendsto (fun ε : ℝ ↦ 2 * M + M ^ 2 * ‖B + ε • (1 : Matrix n n ℝ)‖)
      (𝓝[>] 0) (𝓝 (2 * M + M ^ 2 * ‖B‖)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hnorm)
  exact kalman_cov_loewner_lower_limit hA hB (by positivity) hc hle

/-- Corollary lower Loewner bound for the Kalman covariance update: under the
step-size regime `M * ‖B‖ ≤ 1`,
`B * (1 + (3 * M) • B)⁻¹ ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹`. -/
theorem kalman_cov_loewner_lower {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {M : ℝ} (hM0 : 0 ≤ M) (hAM : A ≤ M • 1) (hMB : M * ‖B‖ ≤ 1) :
    B * (1 + (3 * M) • B)⁻¹ ≤ (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ := by
  have hc_le : 2 * M + M ^ 2 * ‖B‖ ≤ 3 * M := by
    have hM2 : M ^ 2 * ‖B‖ ≤ M := by
      calc M ^ 2 * ‖B‖ = M * (M * ‖B‖) := by ring
        _ ≤ M * 1 := mul_le_mul_of_nonneg_left hMB hM0
        _ = M := mul_one M
    linarith
  have hcfc_le : B * (1 + (3 * M) • B)⁻¹ ≤ B * (1 + (2 * M + M ^ 2 * ‖B‖) • B)⁻¹ := by
    rw [← cfc_div_one_add_mul_eq hB (by positivity), ← cfc_div_one_add_mul_eq hB (by positivity)]
    refine cfc_le_cfc_of_le_on_spectrum fun x hx ↦ ?_
    have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hB.nonneg hx
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (2 * M + M ^ 2 * ‖B‖) * x ^ 2 ≤ (3 * M) * x ^ 2 :=
      mul_le_mul_of_nonneg_right hc_le (sq_nonneg x)
    nlinarith
  exact hcfc_le.trans (kalman_cov_loewner_lower_general hA hB hM0 hAM)

/-- Exact `L²` operator-norm contraction for the Kalman covariance update: for positive
semidefinite `A, B` with `0 ≤ m`, `m • 1 ≤ A`, and `m * ‖B‖ ≤ 1`,
`‖(1 + B * A)⁻¹ * B * (1 + A * B)⁻¹‖ ≤ ‖B‖ / (1 + m * ‖B‖) ^ 2`. -/
theorem l2_opNorm_kalman_cov_le {A B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef)
    {m : ℝ} (hm0 : 0 ≤ m) (hmA : m • 1 ≤ A) (hmB : m * ‖B‖ ≤ 1) :
    ‖(1 + B * A)⁻¹ * B * (1 + A * B)⁻¹‖ ≤ ‖B‖ / (1 + m * ‖B‖) ^ 2 := by
  let S : Matrix n n ℝ := CFC.sqrt B
  let C : Matrix n n ℝ := S * A * S
  have hSsq : S * S = B := CFC.sqrt_mul_sqrt_self B hB.nonneg
  have hSt : Sᵀ = S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg B)).isHermitian.eq
  have hC : C.PosSemidef := by
    have h := hA.conjTranspose_mul_mul_same S
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial, hSt] at h
  have hU_C : IsUnit (1 + C) := (Matrix.PosDef.one.add_posSemidef hC).isUnit
  have hC1_symm : ((1 + C)⁻¹)ᵀ = (1 + C)⁻¹ :=
    (Matrix.PosDef.one.add_posSemidef hC).inv.isHermitian.eq
  let W : Matrix n n ℝ := (1 + C)⁻¹ * S
  have hWt : Wᵀ = S * (1 + C)⁻¹ := by
    simp only [W, Matrix.transpose_mul, hC1_symm, hSt]
  have hK : (1 + B * A)⁻¹ * B * (1 + A * B)⁻¹ = Wᴴ * W := by
    rw [kalman_cov_eq_mul_transpose hA hB]
    have hW_tr : (S * (1 + C)⁻¹)ᵀ = W := by
      have ht := congrArg Matrix.transpose hWt
      simpa only [Matrix.transpose_transpose] using ht.symm
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hWt, hW_tr]
  have hnorm_S : ‖S‖ = Real.sqrt ‖B‖ := by
    have hS2 : ‖S‖ ^ 2 = ‖B‖ := by
      rw [sq, ← Matrix.l2_opNorm_conjTranspose_mul_self S,
        Matrix.conjTranspose_eq_transpose_of_trivial, hSt, hSsq]
    rw [← hS2, Real.sqrt_sq (norm_nonneg S)]
  let r : ℝ := Real.sqrt ‖B‖
  have hr_sq : r ^ 2 = ‖B‖ := Real.sq_sqrt (norm_nonneg B)
  have hden_pos : 0 < 1 + m * ‖B‖ := by positivity
  have hW_bound : ‖W‖ ≤ r / (1 + m * ‖B‖) := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM]
    refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg (Real.sqrt_nonneg _) hden_pos.le)
      fun y ↦ ?_
    let x : EuclideanSpace ℝ n := (Matrix.toEuclideanCLM (𝕜 := ℝ) W) y
    have h1C_x : (1 + C).toEuclideanLin x = S.toEuclideanLin y := by
      have hmul : (1 + C) * W = S := by
        let _ : Invertible (1 + C) := hU_C.invertible
        simp only [W, ← Matrix.mul_assoc, Matrix.mul_inv_of_invertible, Matrix.one_mul]
      calc (1 + C).toEuclideanLin x
          = ((1 + C) * W).toEuclideanLin y := by
              simp only [x, ← ContinuousLinearMap.coe_coe,
                Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.toEuclideanLin,
                Matrix.toLpLin_mul_same, LinearMap.comp_apply]
        _ = S.toEuclideanLin y := by rw [hmul]
    let Sx : EuclideanSpace ℝ n := S.toEuclideanLin x
    have hSx_le : ‖Sx‖ ≤ r * ‖x‖ := by
      have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) S).le_opNorm x
      simpa only [Sx, ← ContinuousLinearMap.coe_coe,
        Matrix.coe_toEuclideanCLM_eq_toEuclideanLin, Matrix.l2_opNorm_toEuclideanCLM, hnorm_S] using
        h
    have hfac1 : 0 ≤ r * ‖x‖ - ‖Sx‖ := sub_nonneg.mpr hSx_le
    have hfac2 : 0 ≤ ‖x‖ - m * r * ‖Sx‖ := by
      have h1 : m * r * ‖Sx‖ ≤ m * r * (r * ‖x‖) :=
        mul_le_mul_of_nonneg_left hSx_le (mul_nonneg hm0 (Real.sqrt_nonneg _))
      have h2 : m * r * (r * ‖x‖) = (m * ‖B‖) * ‖x‖ := by
        rw [mul_assoc, ← mul_assoc r r ‖x‖, ← sq, hr_sq, mul_assoc]
      have h3 : (m * ‖B‖) * ‖x‖ ≤ 1 * ‖x‖ :=
        mul_le_mul_of_nonneg_right hmB (norm_nonneg x)
      linarith
    have hprod : 0 ≤ (r * ‖x‖ - ‖Sx‖) * (‖x‖ - m * r * ‖Sx‖) := mul_nonneg hfac1 hfac2
    have hpoly : (1 + m * ‖B‖) * ‖x‖ * ‖Sx‖ ≤ r * (‖x‖ ^ 2 + m * ‖Sx‖ ^ 2) := by
      have hid : r * (‖x‖ ^ 2 + m * ‖Sx‖ ^ 2) - (1 + m * ‖B‖) * ‖x‖ * ‖Sx‖ =
          (r * ‖x‖ - ‖Sx‖) * (‖x‖ - m * r * ‖Sx‖) := by
        calc r * (‖x‖ ^ 2 + m * ‖Sx‖ ^ 2) - (1 + m * ‖B‖) * ‖x‖ * ‖Sx‖
            = r * (‖x‖ ^ 2 + m * ‖Sx‖ ^ 2) - (1 + m * r ^ 2) * ‖x‖ * ‖Sx‖ := by rw [hr_sq]
          _ = (r * ‖x‖ - ‖Sx‖) * (‖x‖ - m * r * ‖Sx‖) := by ring
      linarith
    have hquad_A : m * ‖Sx‖ ^ 2 ≤ ⟪Sx, A.toEuclideanLin Sx⟫_ℝ := by
      have hinner : 0 ≤ ⟪Sx, (A - m • 1).toEuclideanLin Sx⟫_ℝ := by
        rw [real_inner_toEuclideanLin]
        have hdot := (Matrix.le_iff.mp hmA).dotProduct_mulVec_nonneg Sx.ofLp
        rwa [star_trivial] at hdot
      rw [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_one, LinearMap.id_apply,
        inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq] at hinner
      linarith
    have hSsym : S.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr (by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, hSt])
    have hinner_S : ⟪x, S.toEuclideanLin y⟫_ℝ = ⟪Sx, y⟫_ℝ := (hSsym x y).symm
    have hinner_C : ⟪x, (1 + C).toEuclideanLin x⟫_ℝ = ‖x‖ ^ 2 + ⟪Sx, A.toEuclideanLin Sx⟫_ℝ := by
      have hC_eq : ⟪x, C.toEuclideanLin x⟫_ℝ = ⟪Sx, A.toEuclideanLin Sx⟫_ℝ := by
        calc ⟪x, (S * A * S).toEuclideanLin x⟫_ℝ
            = ⟪x, S.toEuclideanLin (A.toEuclideanLin (S.toEuclideanLin x))⟫_ℝ := by
                simp only [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, LinearMap.comp_apply,
                  Matrix.mul_assoc]
          _ = ⟪S.toEuclideanLin x, A.toEuclideanLin (S.toEuclideanLin x)⟫_ℝ := (hSsym x _).symm
      rw [map_add, LinearMap.add_apply, Matrix.toEuclideanLin, Matrix.toLpLin_one,
        LinearMap.id_apply, inner_add_right, real_inner_self_eq_norm_sq, hC_eq]
    have hmain : ‖x‖ ^ 2 + m * ‖Sx‖ ^ 2 ≤ ⟪Sx, y⟫_ℝ := by
      have hle1 : ‖x‖ ^ 2 + m * ‖Sx‖ ^ 2 ≤ ⟪x, (1 + C).toEuclideanLin x⟫_ℝ := by linarith
      rwa [h1C_x, hinner_S] at hle1
    have hcs : ⟪Sx, y⟫_ℝ ≤ ‖Sx‖ * ‖y‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm Sx y)
    change ‖x‖ ≤ (r / (1 + m * ‖B‖)) * ‖y‖
    by_cases hSx0 : ‖Sx‖ = 0
    · have hx0 : ‖x‖ ^ 2 ≤ 0 := by linarith [hSx0 ▸ hmain, hSx0 ▸ hcs]
      have hx_norm0 : ‖x‖ = 0 := by nlinarith [norm_nonneg x]
      rw [hx_norm0]
      exact mul_nonneg (div_nonneg (Real.sqrt_nonneg _) hden_pos.le) (norm_nonneg y)
    · have hSx_pos : 0 < ‖Sx‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hSx0)
      have h1 : (1 + m * ‖B‖) * ‖x‖ * ‖Sx‖ ≤ r * ‖Sx‖ * ‖y‖ := by
        have h2 : r * (‖x‖ ^ 2 + m * ‖Sx‖ ^ 2) ≤ r * (‖Sx‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left (hmain.trans hcs) (Real.sqrt_nonneg _)
        linarith
      have h2 : (1 + m * ‖B‖) * ‖x‖ ≤ r * ‖y‖ := by
        have h3 : ((1 + m * ‖B‖) * ‖x‖) * ‖Sx‖ ≤ (r * ‖y‖) * ‖Sx‖ := by linarith
        exact le_of_mul_le_mul_right h3 hSx_pos
      exact ((le_div_iff₀' hden_pos).mpr h2).trans_eq (mul_div_right_comm _ _ _)
  calc ‖(1 + B * A)⁻¹ * B * (1 + A * B)⁻¹‖
      = ‖W‖ ^ 2 := by rw [hK, Matrix.l2_opNorm_conjTranspose_mul_self, sq]
    _ ≤ (r / (1 + m * ‖B‖)) ^ 2 := by gcongr
    _ = ‖B‖ / (1 + m * ‖B‖) ^ 2 := by rw [div_pow, hr_sq]

end L2NormB3

end LemmaB3Repaired

end

end Papers.arxiv_2308_16784
