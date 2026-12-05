module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liam Burke, Stefan Güttel, "Krylov Subspace
   Recycling with Randomized Sketching for Matrix Functions", arXiv:2308.02290v2,
   https://arxiv.org/abs/2308.02290v2, DOI: https://doi.org/10.1137/23m1595904. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Krylov.ConjugateGradient
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2308_02290.Defs

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Stieltjes Matrix-Function Convergence of Augmented FOM

This module formalizes Section 2.2 (*Convergence of augmented FOM*) of Burke and Güttel (2024),
*Krylov Subspace Recycling with Randomized Sketching for Matrix Functions* (`arXiv:2308.02290`).

## Main declarations

- `posDef_add_smul_one`, `energyNorm_le_sqrt_div_energyNorm_add_smul_one`:
  positive definiteness of $A + t I$ for $t \ge 0$ and the $A$-energy norm comparison
  $\|v\|_A \le \sqrt{\lambda_{\max} / (\lambda_{\max} + t)} \|v\|_{A + t I}$.
- `posDef_conjTranspose_mul_self`, `posDef_conjTranspose_mul_mul`,
  `shiftedAugmentedFOMSol_eq_conjTranspose_inv`, `shiftedAugmentedFOMSol_mem_range`,
  `shiftedAugmentedFOMSol_res_orthog`, `shiftedAugmentedFOMSol_energyNorm_le`,
  `shiftedAugmentedFOMSol_energyNorm_mono`, `range_toEuclideanLin_le_fromCols`:
  Petrov--Galerkin orthogonality, minimal $(A + t I)$-energy error characterization, and subspace
  monotonicity of the shifted augmented FOM approximant $\mathbf{x}_m(t)$.
- `krylovSubspace_add_smul_one`, `shiftedAugmentedFOMSol_eq_cgIterate`:
  shift invariance of Krylov subspaces and identification of the non-augmented shifted FOM
  iterate $\underline{\mathbf{x}}_m(t)$ with `Matrix.cgIterate` for $A + t I$.
- `energyNorm_cgIterate_add_smul_one_sub_le`, `energyNorm_inv_add_smul_one_le`:
  sharp Chebyshev convergence factor $\alpha_m(t) = 1 / \cosh(m \ln c(t))$ for shifted FOM.
- `sqrt_mul_add_le_sqrt_add_mul_add`, `one_div_sqrt_add_mul_add_le`, `stieltjesKappa_anti`,
  `stieltjesRateC_bounds`, `stieltjesRateC_anti`, `stieltjesAlphaCont_anti`,
  `stieltjesAlpha_anti`:
  AM--GM denominator bound and monotonicity of $\kappa(t)$, $c(t)$, and $\alpha_m(t)$.
- `augmentedFOM_stieltjes_convergence`, `augmentedFOM_stieltjes_convergence_fromCols`:
  the main Stieltjes convergence bound $\|f(A)\mathbf{b} - \mathbf{f}_m\|_A \le C \alpha_m(t_0)$.
- `exists_augmentedFOM_stieltjes_convergence_fin_two`:
  concrete `Fin 2` non-vacuity witness with a non-identity positive definite matrix and Dirac
  Stieltjes measure.

## Source correspondence

- `main.tex` (`arXiv:2308.02290`), Section 2.2
  (`main.tex:337`--`395`):
  - `main.tex:344`--`348`: `shiftedAugmentedFOMSol_eq_conjTranspose_inv`,
    `shiftedAugmentedFOMSol_mem_range`.
  - `main.tex:352`--`355`: `posDef_add_smul_one`,
    `energyNorm_le_sqrt_div_energyNorm_add_smul_one`.
  - `main.tex:356`--`364`: `shiftedAugmentedFOMSol_res_orthog`,
    `shiftedAugmentedFOMSol_energyNorm_le`, `shiftedAugmentedFOMSol_energyNorm_mono`.
  - `main.tex:366`--`371`: `krylovSubspace_add_smul_one`, `shiftedAugmentedFOMSol_eq_cgIterate`,
    `energyNorm_cgIterate_add_smul_one_sub_le`, `energyNorm_inv_add_smul_one_le`,
    `sqrt_mul_add_le_sqrt_add_mul_add`, `stieltjesAlpha_anti`.
  - Theorem (`main.tex:373`--`388`): `augmentedFOM_stieltjes_convergence`,
    `augmentedFOM_stieltjes_convergence_fromCols`.
-/

public section

namespace Papers.arxiv_2308_02290

open Complex Matrix MeasureTheory Polynomial
open scoped Matrix InnerProductSpace MatrixOrder Real ComplexOrder Matrix.Norms.L2Operator

section ShiftedPosDef

variable {N : Type*} [DecidableEq N]

private lemma posSemidef_real_smul_one {t : ℝ} (ht : 0 ≤ t) :
    ((t : ℂ) • (1 : Matrix N N ℂ)).PosSemidef := by
  have hdiag : (t : ℂ) • (1 : Matrix N N ℂ) = Matrix.diagonal (fun _ : N ↦ (t : ℂ)) := by
    ext i j
    simp only [Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hdiag]
  exact Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ by exact_mod_cast ht

/-- If $A \in \mathbb{C}^{N \times N}$ is Hermitian positive definite and $t \ge 0$, then
$A + t I$ is Hermitian positive definite. -/
theorem posDef_add_smul_one {A : Matrix N N ℂ} (hA : A.PosDef) {t : ℝ} (ht : 0 ≤ t) :
    (A + (t : ℂ) • (1 : Matrix N N ℂ)).PosDef :=
  hA.add_posSemidef (posSemidef_real_smul_one ht)

end ShiftedPosDef

section ShiftedOperators

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma inv_toEuclideanLin_apply_self {M : Matrix N N ℂ} (hM : IsUnit M)
    (v : EuclideanSpace ℂ N) :
    M⁻¹.toEuclideanLin (M.toEuclideanLin v) = v ∧ M.toEuclideanLin (M⁻¹.toEuclideanLin v) = v := by
  have hdet : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM
  exact ⟨by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      nonsing_inv_mul M hdet, toLpLin_one, LinearMap.id_apply],
    by simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same,
      mul_nonsing_inv M hdet, toLpLin_one, LinearMap.id_apply]⟩

private lemma re_inner_toEuclideanLin_le_of_eigenvalues_le {A : Matrix N N ℂ} (hA : A.IsHermitian)
    {lamMax : ℝ} (hmax : ∀ i : N, hA.eigenvalues i ≤ lamMax) (v : EuclideanSpace ℂ N) :
    Complex.re ⟪v, A.toEuclideanLin v⟫_ℂ ≤ lamMax * ‖v‖ ^ 2 := by
  let U : unitaryGroup N ℂ := hA.eigenvectorUnitary
  let w : EuclideanSpace ℂ N := Matrix.UnitaryGroup.toLinearIsometryEquiv (star U) v
  have hw_norm : ‖w‖ = ‖v‖ := (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U)).norm_map v
  have hU_mul : ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) * (U : Matrix N N ℂ) = 1 :=
    Unitary.coe_star_mul_self U
  have hspec : A = (U : Matrix N N ℂ) * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
      ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := hA.spectral_theorem.trans rfl
  have hquad : ⟪v, A.toEuclideanLin v⟫_ℂ =
      ⟪diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) |>.toEuclideanLin w, w⟫_ℂ := by
    have hv_eq : v = (U : Matrix N N ℂ).toEuclideanLin w := by
      apply WithLp.ofLp_injective 2
      simp [w, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, toLpLin_apply, mulVec_mulVec]
    have h1 : ⟪v, A.toEuclideanLin v⟫_ℂ =
        ⟪(U : Matrix N N ℂ).toEuclideanLin w,
          A.toEuclideanLin ((U : Matrix N N ℂ).toEuclideanLin w)⟫_ℂ := by
      conv_lhs => rw [hv_eq]
    rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin]
    have hconj : ((U : Matrix N N ℂ)ᴴ * A * (U : Matrix N N ℂ)) =
        diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
      calc (U : Matrix N N ℂ)ᴴ * A * (U : Matrix N N ℂ)
          = ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) *
              ((U : Matrix N N ℂ) * diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
                ((star U : unitaryGroup N ℂ) : Matrix N N ℂ)) * (U : Matrix N N ℂ) := by
              conv_lhs => rw [hspec]
              rfl
        _ = (((star U : unitaryGroup N ℂ) : Matrix N N ℂ) * (U : Matrix N N ℂ)) *
              diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) *
              (((star U : unitaryGroup N ℂ) : Matrix N N ℂ) * (U : Matrix N N ℂ)) := by
              simp only [Matrix.mul_assoc]
        _ = diagonal (fun i ↦ (hA.eigenvalues i : ℂ)) := by
              rw [hU_mul, Matrix.one_mul, Matrix.mul_one]
    have hdiag_herm : (diagonal (fun i ↦ (hA.eigenvalues i : ℂ))).IsHermitian := by
      ext r s
      simp only [Matrix.conjTranspose_apply, Matrix.diagonal_apply]
      by_cases hrs : r = s
      · subst hrs; simp
      · simp [hrs, Ne.symm hrs]
    rw [hconj, ← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hdiag_herm.eq]
  have hre : Complex.re ⟪v, A.toEuclideanLin v⟫_ℂ = ∑ i : N, ‖w i‖ ^ 2 * hA.eigenvalues i := by
    rw [hquad]
    simpa using Matrix.re_inner_toEuclideanLin_diagonal_apply_self hA.eigenvalues w
  have hsum_norm : ∑ i : N, ‖w i‖ ^ 2 = ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
  calc Complex.re ⟪v, A.toEuclideanLin v⟫_ℂ
      = ∑ i : N, ‖w i‖ ^ 2 * hA.eigenvalues i := hre
    _ ≤ ∑ i : N, ‖w i‖ ^ 2 * lamMax :=
        Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hmax i) (sq_nonneg _)
    _ = (∑ i : N, ‖w i‖ ^ 2) * lamMax := (Finset.sum_mul _ _ _).symm
    _ = lamMax * ‖v‖ ^ 2 := by rw [hsum_norm, hw_norm, mul_comm]

/-- **Energy-norm comparison (`main.tex:354`)**: for Hermitian positive definite $A$ with largest
eigenvalue bounded above by $\lambda_{\max} \ge 0$ and any $t \ge 0$,
$$\|v\|_A \le \sqrt{\frac{\lambda_{\max}}{\lambda_{\max} + t}} \, \|v\|_{A + t I}.$$ -/
theorem energyNorm_le_sqrt_div_energyNorm_add_smul_one {A : Matrix N N ℂ} (hA : A.PosDef)
    {lamMax t : ℝ} (hmax_nonneg : 0 ≤ lamMax)
    (hmax : ∀ i : N, hA.isHermitian.eigenvalues i ≤ lamMax)
    (ht : 0 ≤ t) (v : EuclideanSpace ℂ N) :
    A.energyNorm v ≤
      Real.sqrt (lamMax / (lamMax + t)) * (A + (t : ℂ) • (1 : Matrix N N ℂ)).energyNorm v := by
  let reA : ℝ := Complex.re ⟪v, A.toEuclideanLin v⟫_ℂ
  let reAt : ℝ := Complex.re ⟪v, (A + (t : ℂ) • (1 : Matrix N N ℂ)).toEuclideanLin v⟫_ℂ
  have hreA_nonneg : 0 ≤ reA := by
    have hnonneg : 0 ≤ ⟪v, A.toEuclideanLin v⟫_ℂ := by
      simpa [toLpLin_apply, dotProduct, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using
        hA.posSemidef.dotProduct_mulVec_nonneg v.ofLp
    exact (Complex.nonneg_iff.mp hnonneg).1
  have hreAt_eq : reAt = reA + t * ‖v‖ ^ 2 := by
    have hlin : (A + (t : ℂ) • (1 : Matrix N N ℂ)).toEuclideanLin v =
        A.toEuclideanLin v + (t : ℂ) • v := by
      apply WithLp.ofLp_injective 2
      simp [toLpLin_apply, smul_mulVec]
    have hinner : ⟪v, (A + (t : ℂ) • (1 : Matrix N N ℂ)).toEuclideanLin v⟫_ℂ =
        ⟪v, A.toEuclideanLin v⟫_ℂ + (t : ℂ) * ⟪v, v⟫_ℂ := by
      rw [hlin, inner_add_right, inner_smul_right]
    have hvv : ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by simp
    dsimp only [reAt, reA]
    rw [hinner, hvv, ← Complex.ofReal_mul, Complex.add_re, Complex.ofReal_re]
  have hreA_le : reA ≤ lamMax * ‖v‖ ^ 2 :=
    re_inner_toEuclideanLin_le_of_eigenvalues_le hA.isHermitian hmax v
  rcases eq_or_lt_of_le hmax_nonneg with rfl | hlam_pos
  · have hreA0 : reA = 0 := le_antisymm (by simpa using hreA_le) hreA_nonneg
    rw [Matrix.energyNorm_def]
    change Real.sqrt reA ≤ _
    rw [hreA0, Real.sqrt_zero, zero_div, Real.sqrt_zero, zero_mul]
  · have hden_pos : 0 < lamMax + t := by linarith
    have hmul_le : (lamMax + t) * reA ≤ lamMax * reAt := by
      rw [hreAt_eq]
      have ht_mul : t * reA ≤ t * (lamMax * ‖v‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hreA_le ht
      nlinarith
    have hdiv_le : reA ≤ (lamMax / (lamMax + t)) * reAt := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hden_pos]
      linarith
    rw [Matrix.energyNorm_def, Matrix.energyNorm_def]
    change Real.sqrt reA ≤ Real.sqrt (lamMax / (lamMax + t)) * Real.sqrt reAt
    rw [← Real.sqrt_mul (div_nonneg hlam_pos.le hden_pos.le)]
    exact Real.sqrt_le_sqrt hdiv_le

end ShiftedOperators

section ShiftedGram

/-- For a matrix $W \in \mathbb{C}^{N \times d}$ with injective `mulVec`, the Gram matrix
$W^* W$ is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_self {N d : Type*} [Fintype N] [Fintype d]
    {W : Matrix N d ℂ} (hW : Function.Injective W.mulVec) :
    (Wᴴ * W).PosDef := by
  classical
  exact (posSemidef_conjTranspose_mul_self W).posDef_iff_isUnit.mpr
    ((isUnit_conjTranspose_mul_self_iff_mulVec_injective W).mpr hW)

/-- For Hermitian positive definite $A \in \mathbb{C}^{N \times N}$ and full-column-rank
$W \in \mathbb{C}^{N \times d}$, the Galerkin matrix $W^* A W$ is Hermitian positive definite. -/
theorem posDef_conjTranspose_mul_mul {N d : Type*} [Fintype N] [Fintype d]
    {A : Matrix N N ℂ} (hA : A.PosDef)
    {W : Matrix N d ℂ} (hW : Function.Injective W.mulVec) :
    (Wᴴ * A * W).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_conjTranspose_mul_mul W hA.isHermitian, fun x hx ↦ ?_⟩
  have hWx : W *ᵥ x ≠ 0 := fun h0 ↦ hx (hW (h0.trans (mulVec_zero W).symm))
  have hquad : star x ⬝ᵥ (Wᴴ * A * W) *ᵥ x = star (W *ᵥ x) ⬝ᵥ A *ᵥ (W *ᵥ x) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
  rw [hquad]
  exact (Matrix.posDef_iff_dotProduct_mulVec.mp hA).2 hWx

end ShiftedGram

section ShiftedGalerkin

variable {N d : Type*} [Fintype N] [DecidableEq N] [Fintype d] [DecidableEq d]

/-- Closed-form rewrite of `shiftedAugmentedFOMSol` without pseudoinverses when $W$ has full
column rank:
$$\mathbf{x}_m(t) = W \big(W^* (A + t I) W\big)^{-1} W^* \mathbf{b}.$$ -/
theorem shiftedAugmentedFOMSol_eq_conjTranspose_inv {A : Matrix N N ℂ} (hA : A.PosDef)
    {W : Matrix N d ℂ} (hW : Function.Injective W.mulVec) (b : EuclideanSpace ℂ N)
    {t : ℝ} (ht : 0 ≤ t) :
    shiftedAugmentedFOMSol A W b t =
      (W * (Wᴴ * (A + (t : ℂ) • (1 : Matrix N N ℂ)) * W)⁻¹ * Wᴴ).toEuclideanLin b := by
  let A_t : Matrix N N ℂ := A + (t : ℂ) • (1 : Matrix N N ℂ)
  let M : Matrix d d ℂ := Wᴴ * W
  let G : Matrix d d ℂ := Wᴴ * A_t * W
  have hA_t : A_t.PosDef := posDef_add_smul_one hA ht
  have hM_unit : IsUnit M := (posDef_conjTranspose_mul_self hW).isUnit
  have hG_unit : IsUnit G := (posDef_conjTranspose_mul_mul hA_t hW).isUnit
  have hM_det : IsUnit M.det := M.isUnit_iff_isUnit_det.mp hM_unit
  have hG_det : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG_unit
  have hWpinv : W.pinv = M⁻¹ * Wᴴ := pinv_eq_of_mulVec_injective hW
  have hred : W.pinv * A * W + (t : ℂ) • (1 : Matrix d d ℂ) = M⁻¹ * G := by
    calc W.pinv * A * W + (t : ℂ) • (1 : Matrix d d ℂ)
        = (M⁻¹ * Wᴴ) * A * W + (t : ℂ) • (M⁻¹ * M) := by
            rw [hWpinv, nonsing_inv_mul M hM_det]
      _ = M⁻¹ * (Wᴴ * A * W + Wᴴ * ((t : ℂ) • (1 : Matrix N N ℂ)) * W) := by
            simp only [M, Matrix.mul_add, Matrix.mul_smul, Matrix.smul_mul,
              Matrix.mul_one, Matrix.mul_assoc]
      _ = M⁻¹ * G := by
            simp only [G, A_t, Matrix.mul_add, Matrix.add_mul]
  have hinv_eq : (M⁻¹ * G)⁻¹ = G⁻¹ * M := by
    apply Matrix.inv_eq_left_inv
    calc (G⁻¹ * M) * (M⁻¹ * G)
        = G⁻¹ * (M * M⁻¹) * G := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * G := by rw [mul_nonsing_inv M hM_det, Matrix.mul_one]
      _ = 1 := nonsing_inv_mul G hG_det
  rw [shiftedAugmentedFOMSol_def]
  change (W * (W.pinv * A * W + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹ * W.pinv).toEuclideanLin b =
    (W * G⁻¹ * Wᴴ).toEuclideanLin b
  refine congr_arg (fun X : Matrix N N ℂ ↦ X.toEuclideanLin b) ?_
  calc W * (W.pinv * A * W + (t : ℂ) • (1 : Matrix d d ℂ))⁻¹ * W.pinv
      = W * (G⁻¹ * M) * (M⁻¹ * Wᴴ) := by rw [hred, hinv_eq, hWpinv]
    _ = W * G⁻¹ * (M * M⁻¹) * Wᴴ := by simp only [Matrix.mul_assoc]
    _ = W * G⁻¹ * Wᴴ := by rw [mul_nonsing_inv M hM_det, Matrix.mul_one]

/-- The shifted augmented FOM approximant $\mathbf{x}_m(t)$ lies in $\mathrm{range}(W)$. -/
theorem shiftedAugmentedFOMSol_mem_range {A : Matrix N N ℂ} (hA : A.PosDef)
    {W : Matrix N d ℂ} (hW : Function.Injective W.mulVec) (b : EuclideanSpace ℂ N)
    {t : ℝ} (ht : 0 ≤ t) :
    shiftedAugmentedFOMSol A W b t ∈ LinearMap.range W.toEuclideanLin := by
  rw [shiftedAugmentedFOMSol_eq_conjTranspose_inv hA hW b ht]
  let G : Matrix d d ℂ := Wᴴ * (A + (t : ℂ) • (1 : Matrix N N ℂ)) * W
  refine ⟨(G⁻¹ * Wᴴ).toEuclideanLin b, ?_⟩
  dsimp only [G]
  simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]

/-- **Petrov--Galerkin residual orthogonality (`main.tex:356`)**: for all $w \in \mathrm{range}(W)$,
$$\langle w, \mathbf{b} - (A + t I)\mathbf{x}_m(t) \rangle = 0.$$ -/
theorem shiftedAugmentedFOMSol_res_orthog {A : Matrix N N ℂ} (hA : A.PosDef)
    {W : Matrix N d ℂ} (hW : Function.Injective W.mulVec) (b : EuclideanSpace ℂ N)
    {t : ℝ} (ht : 0 ≤ t) {w : EuclideanSpace ℂ N}
    (hw : w ∈ LinearMap.range W.toEuclideanLin) :
    ⟪w, b - (A + (t : ℂ) • (1 : Matrix N N ℂ)).toEuclideanLin
      (shiftedAugmentedFOMSol A W b t)⟫_ℂ = 0 := by
  rcases hw with ⟨c, rfl⟩
  let A_t : Matrix N N ℂ := A + (t : ℂ) • (1 : Matrix N N ℂ)
  let G : Matrix d d ℂ := Wᴴ * A_t * W
  have hG_unit : IsUnit G :=
    (posDef_conjTranspose_mul_mul (posDef_add_smul_one hA ht) hW).isUnit
  have hG_det : IsUnit G.det := G.isUnit_iff_isUnit_det.mp hG_unit
  rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, map_sub]
  have hWres : Wᴴ.toEuclideanLin (A_t.toEuclideanLin (shiftedAugmentedFOMSol A W b t)) =
      Wᴴ.toEuclideanLin b := by
    rw [shiftedAugmentedFOMSol_eq_conjTranspose_inv hA hW b ht]
    change Wᴴ.toEuclideanLin (A_t.toEuclideanLin ((W * G⁻¹ * Wᴴ).toEuclideanLin b)) =
      Wᴴ.toEuclideanLin b
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same]
    refine congr_arg (fun X : Matrix d N ℂ ↦ (toLpLin 2 2 X) b) ?_
    calc Wᴴ * (A_t * (W * G⁻¹ * Wᴴ))
        = (G * G⁻¹) * Wᴴ := by simp only [G, Matrix.mul_assoc]
      _ = Wᴴ := by rw [mul_nonsing_inv G hG_det, Matrix.one_mul]
  rw [hWres, sub_self, inner_zero_right]

/-- **Minimal $(A + t I)$-energy error (`main.tex:358`)**: letting
$\mathbf{x}(t) = (A + t I)^{-1}\mathbf{b}$, for every $y \in \mathrm{range}(W)$,
$$\|\mathbf{x}(t) - \mathbf{x}_m(t)\|_{A + t I} \le \|\mathbf{x}(t) - y\|_{A + t I}.$$ -/
theorem shiftedAugmentedFOMSol_energyNorm_le {A : Matrix N N ℂ} (hA : A.PosDef)
    {W : Matrix N d ℂ} (hW : Function.Injective W.mulVec) (b : EuclideanSpace ℂ N)
    {t : ℝ} (ht : 0 ≤ t) {y : EuclideanSpace ℂ N}
    (hy : y ∈ LinearMap.range W.toEuclideanLin) :
    let A_t := A + (t : ℂ) • (1 : Matrix N N ℂ)
    let x_t := A_t⁻¹.toEuclideanLin b
    A_t.energyNorm (x_t - shiftedAugmentedFOMSol A W b t) ≤ A_t.energyNorm (x_t - y) := by
  intro A_t x_t
  have hA_t : A_t.PosDef := posDef_add_smul_one hA ht
  let x_W := shiftedAugmentedFOMSol A W b t
  have hdiff_mem : x_W - y ∈ LinearMap.range W.toEuclideanLin :=
    Submodule.sub_mem _ (shiftedAugmentedFOMSol_mem_range hA hW b ht) hy
  have hAx_t : A_t.toEuclideanLin x_t = b := (inv_toEuclideanLin_apply_self hA_t.isUnit b).2
  have horth : ⟪x_t - x_W, A_t.toEuclideanLin (x_W - y)⟫_ℂ = 0 := by
    rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA_t.isHermitian.eq, map_sub, hAx_t, ← inner_conj_symm,
      shiftedAugmentedFOMSol_res_orthog hA hW b ht hdiff_mem, map_zero]
  have hpyth : A_t.energyNorm (x_t - y) ^ 2 =
      A_t.energyNorm (x_t - x_W) ^ 2 + A_t.energyNorm (x_W - y) ^ 2 := by
    have hre0 : Complex.re ⟪x_t - x_W, A_t.toEuclideanLin (x_W - y)⟫_ℂ = 0 := by
      rw [horth, Complex.zero_re]
    have hsymm : Complex.re ⟪x_W - y, A_t.toEuclideanLin (x_t - x_W)⟫_ℂ = 0 := by
      rw [← LinearMap.adjoint_inner_left, ← toEuclideanLin_conjTranspose_eq_adjoint,
        hA_t.isHermitian.eq, ← inner_conj_symm, horth, map_zero, Complex.zero_re]
    have hdecomp : x_t - y = (x_t - x_W) + (x_W - y) := by abel
    rw [Matrix.energyNorm_def, Matrix.energyNorm_def, Matrix.energyNorm_def,
      Real.sq_sqrt (by
        have := hA_t.posSemidef.dotProduct_mulVec_nonneg (x_t - y).ofLp
        simpa [toLpLin_apply, dotProduct, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using
          (Complex.nonneg_iff.mp this).1),
      Real.sq_sqrt (by
        have := hA_t.posSemidef.dotProduct_mulVec_nonneg (x_t - x_W).ofLp
        simpa [toLpLin_apply, dotProduct, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using
          (Complex.nonneg_iff.mp this).1),
      Real.sq_sqrt (by
        have := hA_t.posSemidef.dotProduct_mulVec_nonneg (x_W - y).ofLp
        simpa [toLpLin_apply, dotProduct, PiLp.inner_apply, RCLike.inner_apply', mul_comm] using
          (Complex.nonneg_iff.mp this).1),
      hdecomp, map_add, inner_add_left, inner_add_right, inner_add_right,
      RCLike.re_to_complex, RCLike.re_to_complex, RCLike.re_to_complex,
      Complex.add_re, Complex.add_re, Complex.add_re]
    linarith
  rw [← Real.sqrt_sq (A_t.energyNorm_nonneg _), ← Real.sqrt_sq (A_t.energyNorm_nonneg (x_t - y))]
  exact Real.sqrt_le_sqrt (by rw [hpyth]; exact le_add_of_nonneg_right (sq_nonneg _))

/-- **Subspace monotonicity (`main.tex:362`)**: enlarging the approximation subspace from
$\mathrm{range}(V_m)$ to $\mathrm{range}(\mathbf{V}_m)$ cannot increase the $(A + t I)$-energy
error:
$$\|\mathbf{e}_m(t)\|_{A + t I} \le \|\underline{\mathbf{e}}_m(t)\|_{A + t I}.$$ -/
theorem shiftedAugmentedFOMSol_energyNorm_mono {d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    {A : Matrix N N ℂ} (hA : A.PosDef)
    {V_m : Matrix N d₁ ℂ} (hVm : Function.Injective V_m.mulVec)
    {V_aug : Matrix N d₂ ℂ} (hVaug : Function.Injective V_aug.mulVec)
    (hsub : LinearMap.range V_m.toEuclideanLin ≤ LinearMap.range V_aug.toEuclideanLin)
    (b : EuclideanSpace ℂ N) {t : ℝ} (ht : 0 ≤ t) :
    let A_t := A + (t : ℂ) • (1 : Matrix N N ℂ)
    let x_t := A_t⁻¹.toEuclideanLin b
    A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_aug b t) ≤
      A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_m b t) :=
  shiftedAugmentedFOMSol_energyNorm_le hA hVaug b ht
    (hsub (shiftedAugmentedFOMSol_mem_range hA hVm b ht))

end ShiftedGalerkin

section FromColsRange

/-- The column space of $V_m$ is contained in the column space of $[V_m, U]$. -/
theorem range_toEuclideanLin_le_fromCols {N d₁ d₂ : Type*} [Fintype d₁] [DecidableEq d₁]
    [Fintype d₂] [DecidableEq d₂]
    (V_m : Matrix N d₁ ℂ) (U : Matrix N d₂ ℂ) :
    LinearMap.range V_m.toEuclideanLin ≤
      LinearMap.range (Matrix.fromCols V_m U).toEuclideanLin := by
  rintro _ ⟨c, rfl⟩
  refine ⟨WithLp.toLp 2 (Sum.elim c.ofLp 0), ?_⟩
  apply WithLp.ofLp_injective 2
  simp [toLpLin_apply, Matrix.fromCols_mulVec]

end FromColsRange

section KrylovShiftInvariance

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma aeval_add_algebraMap_eq {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    (f : Module.End R E) (c : R) (p : R[X]) :
    Polynomial.aeval (f + algebraMap R (Module.End R E) c) p =
      Polynomial.aeval f (p.comp (X + C c)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [map_add, add_comp, hp, hq]
  | monomial n a =>
    rw [aeval_monomial, monomial_comp, aeval_mul, aeval_C, map_pow,
      aeval_add, aeval_X, aeval_C]

private lemma comp_X_add_C_mem_degreeLT {R : Type*} [CommRing R] (c : R) {m : ℕ}
    {p : R[X]} (hp : p ∈ Polynomial.degreeLT R m) :
    p.comp (X + C c) ∈ Polynomial.degreeLT R m := by
  rw [Polynomial.mem_degreeLT] at hp ⊢
  have hdeg1 : (X + C c : R[X]).natDegree ≤ 1 :=
    (natDegree_add_le X (C c)).trans (max_le natDegree_X_le (by simp))
  rcases eq_or_ne p 0 with rfl | hp0
  · simp at hp ⊢
  · have hnat : p.natDegree < m := by
      rw [Polynomial.degree_eq_natDegree hp0] at hp
      exact WithBot.coe_lt_coe.mp hp
    calc (p.comp (X + C c)).degree
        ≤ ((p.comp (X + C c)).natDegree : WithBot ℕ) := degree_le_natDegree
      _ ≤ ((p.natDegree * (X + C c : R[X]).natDegree : ℕ) : WithBot ℕ) :=
          WithBot.coe_le_coe.mpr natDegree_comp_le
      _ ≤ (p.natDegree : WithBot ℕ) :=
          WithBot.coe_le_coe.mpr ((Nat.mul_le_mul_left _ hdeg1).trans (Nat.mul_one _).le)
      _ < (m : WithBot ℕ) := WithBot.coe_lt_coe.mpr hnat

/-- **Shift invariance of Krylov subspaces (`main.tex:345`--`346`)**: for any scalar
$t \in \mathbb{R}$,
$$\mathcal{K}_m(A + t I, \mathbf{b}) = \mathcal{K}_m(A, \mathbf{b}).$$ -/
theorem krylovSubspace_add_smul_one (A : Matrix N N ℂ) (b : EuclideanSpace ℂ N) (m : ℕ) (t : ℝ) :
    Module.End.krylovSubspace (A + (t : ℂ) • (1 : Matrix N N ℂ)).toEuclideanLin b m =
      Module.End.krylovSubspace A.toEuclideanLin b m := by
  let f : Module.End ℂ (EuclideanSpace ℂ N) := A.toEuclideanLin
  have hshift : (A + (t : ℂ) • (1 : Matrix N N ℂ)).toEuclideanLin =
      f + algebraMap ℂ (Module.End ℂ (EuclideanSpace ℂ N)) (t : ℂ) := by
    ext v i
    simp [f, toLpLin_apply, smul_mulVec]
  rw [hshift]
  ext x
  simp only [Module.End.mem_krylovSubspace_iff_exists_degreeLT]
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.comp (X + C (t : ℂ)), comp_X_add_C_mem_degreeLT (t : ℂ) hp, ?_⟩
    rw [aeval_add_algebraMap_eq]
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q.comp (X + C (-(t : ℂ))), comp_X_add_C_mem_degreeLT (-(t : ℂ)) hq, ?_⟩
    rw [aeval_add_algebraMap_eq, comp_assoc]
    have hX : (X + C (-(t : ℂ))).comp (X + C (t : ℂ)) = X := by
      simp [add_comp, C_comp]
    rw [hX, comp_X]

/-- **Identification of non-augmented shifted FOM with Conjugate Gradients (`main.tex:371`)**:
when $\mathrm{range}(V_m) = \mathcal{K}_m(A, \mathbf{b})$ and $V_m$ has full column rank, the
non-augmented shifted FOM approximant $\underline{\mathbf{x}}_m(t)$ coincides with the $m$-th
Conjugate Gradient iterate for $(A + t I)\mathbf{x} = \mathbf{b}$ starting from $\mathbf{0}$. -/
theorem shiftedAugmentedFOMSol_eq_cgIterate {d₁ : Type*} [Fintype d₁] [DecidableEq d₁]
    {A : Matrix N N ℂ} (hA : A.PosDef)
    {V_m : Matrix N d₁ ℂ} (hVm : Function.Injective V_m.mulVec)
    {b : EuclideanSpace ℂ N} {m : ℕ}
    (hspan : LinearMap.range V_m.toEuclideanLin = Module.End.krylovSubspace A.toEuclideanLin b m)
    {t : ℝ} (ht : 0 ≤ t) :
    shiftedAugmentedFOMSol A V_m b t =
      (A + (t : ℂ) • (1 : Matrix N N ℂ)).cgIterate b 0 m := by
  let A_t : Matrix N N ℂ := A + (t : ℂ) • (1 : Matrix N N ℂ)
  have hA_t : A_t.PosDef := posDef_add_smul_one hA ht
  have hspan_t : LinearMap.range V_m.toEuclideanLin =
      Module.End.krylovSubspace A_t.toEuclideanLin b m :=
    hspan.trans (krylovSubspace_add_smul_one A b m t).symm
  have hmem : shiftedAugmentedFOMSol A V_m b t - 0 ∈
      Module.End.krylovSubspace A_t.toEuclideanLin (b - A_t.toEuclideanLin 0) m := by
    rw [map_zero, sub_zero, sub_zero, ← hspan_t]
    exact shiftedAugmentedFOMSol_mem_range hA hVm b ht
  have huniq := (Matrix.existsUnique_cgIterate_orthog hA_t b 0 m).2
    (shiftedAugmentedFOMSol A V_m b t) hmem
  refine huniq.2.mp fun w hw ↦ ?_
  rw [map_zero, sub_zero, ← hspan_t] at hw
  rw [← inner_conj_symm, shiftedAugmentedFOMSol_res_orthog hA hVm b ht hw, map_zero]

end KrylovShiftInvariance

section SharpChebyshevShifted

variable {N : Type*} [Fintype N] [DecidableEq N]

private lemma chebyshev_T_eval_half_add_inv {z : ℝ} (hz : z ≠ 0) :
    ∀ k : ℕ, (Polynomial.Chebyshev.T ℝ k).eval ((z + z⁻¹) / 2) = (z ^ k + (z⁻¹) ^ k) / 2
  | 0 => by norm_num
  | 1 => by simp
  | k + 2 => by
    have hrec : Polynomial.Chebyshev.T ℝ ((k + 2 : ℕ) : ℤ) =
        2 * X * Polynomial.Chebyshev.T ℝ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.T ℝ k := by
      simpa only [Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, add_assoc] using
        Polynomial.Chebyshev.T_add_two ℝ k
    rw [hrec]
    simp only [eval_sub, eval_mul, eval_ofNat, eval_X]
    rw [chebyshev_T_eval_half_add_inv hz (k + 1), chebyshev_T_eval_half_add_inv hz k]
    have h1 : z ^ (k + 2) = z * z ^ (k + 1) := by ring
    have h2 : (z⁻¹) ^ (k + 2) = z⁻¹ * (z⁻¹) ^ (k + 1) := by ring
    have h3 : z * (z⁻¹) ^ (k + 1) = (z⁻¹) ^ k := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
    have h4 : z⁻¹ * z ^ (k + 1) = z ^ k := by
      rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hz, one_mul]
    linear_combination -h1 / 2 - h2 / 2 + h3 / 2 + h4 / 2

private lemma exists_residualPoly_abs_eval_le_sharp_chebyshev {μ L : ℝ} (hμ : 0 < μ) (hμL : μ < L)
    (m : ℕ) :
    let κ := L / μ
    let c := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    ∃ p ∈ Polynomial.residualPolySet ℝ m, ∀ s ∈ Set.Icc μ L,
      |p.eval s| ≤ 2 * c ^ m / (1 + c ^ (2 * m)) := by
  intro κ c
  have hκ_gt : 1 < κ := (one_lt_div hμ).mpr hμL
  have hsqrt_gt : 1 < Real.sqrt κ := by rwa [Real.lt_sqrt zero_le_one, one_pow]
  have hc_pos : 0 < c := div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
  have hsub_pos : 0 < L - μ := sub_pos.mpr hμL
  let ψ : ℝ[X] := C ((L + μ) / (L - μ)) - C (2 / (L - μ)) * X
  have hψ_natDeg : ψ.natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (max_le (by simp) ((natDegree_C_mul_le _ _).trans (by simp)))
  have hψ0 : ψ.eval 0 = (c⁻¹ + (c⁻¹)⁻¹) / 2 := by
    simp only [ψ, eval_sub, eval_C, eval_mul, eval_X, mul_zero, sub_zero, inv_inv, c]
    have hsq : Real.sqrt κ ^ 2 = κ := Real.sq_sqrt (by positivity)
    have hκ_sub : κ - 1 ≠ 0 := sub_ne_zero.mpr hκ_gt.ne'
    have hs_add : Real.sqrt κ + 1 ≠ 0 := by positivity
    have hs_sub : Real.sqrt κ - 1 ≠ 0 := sub_ne_zero.mpr hsqrt_gt.ne'
    have hdiff_sq : (Real.sqrt κ + 1) * (Real.sqrt κ - 1) = κ - 1 := by linear_combination hsq
    have hL : L = κ * μ := (div_mul_cancel₀ L hμ.ne').symm
    rw [show (L + μ) / (L - μ) = (κ + 1) / (κ - 1) by rw [hL]; field_simp [hμ.ne', hκ_sub],
      inv_div]
    field_simp [hs_add, hs_sub, hκ_sub]
    linear_combination 2 * (κ + 1) * hdiff_sq - 2 * (κ - 1) * hsq
  let Q : ℝ[X] := (Polynomial.Chebyshev.T ℝ m).comp ψ
  have hQ0_eq : Q.eval 0 = ((c⁻¹) ^ m + c ^ m) / 2 := by
    rw [eval_comp, hψ0, chebyshev_T_eval_half_add_inv (inv_ne_zero hc_pos.ne') m, inv_inv]
  have hQ0_pos : 0 < Q.eval 0 := by
    rw [hQ0_eq]
    positivity
  let p : ℝ[X] := C (Q.eval 0)⁻¹ * Q
  refine ⟨p, Polynomial.mem_residualPolySet_iff.mpr
    ⟨Polynomial.mem_degreeLE.mpr (degree_le_of_natDegree_le ((natDegree_C_mul_le _ _).trans
      (by rw [natDegree_comp, Polynomial.Chebyshev.natDegree_T ℝ m, Int.natAbs_natCast]
          exact (Nat.mul_le_mul_left m hψ_natDeg).trans (Nat.mul_one m).le))),
      by simp [p, inv_mul_cancel₀ hQ0_pos.ne']⟩, fun s hs ↦ ?_⟩
  rw [show p.eval s = (Q.eval 0)⁻¹ * (Polynomial.Chebyshev.T ℝ m).eval (ψ.eval s) by simp [p, Q],
    abs_mul, abs_of_pos (inv_pos.mpr hQ0_pos)]
  have hψs : |ψ.eval s| ≤ 1 := by
    rw [show ψ.eval s = (L + μ - 2 * s) / (L - μ) by
      simp only [ψ, eval_sub, eval_C, eval_mul, eval_X]; ring,
      abs_div, abs_of_pos hsub_pos, div_le_one hsub_pos, abs_le]
    rcases hs with ⟨hs1, hs2⟩
    constructor <;> linarith
  have hinv_Q0 : (Q.eval 0)⁻¹ = 2 * c ^ m / (1 + c ^ (2 * m)) := by
    rw [hQ0_eq, inv_div]
    have hcm : c ^ m ≠ 0 := (pow_pos hc_pos m).ne'
    have h2m : c ^ (2 * m) = c ^ m * c ^ m := by rw [two_mul, pow_add]
    rw [inv_pow, h2m]
    field_simp [hcm]
  calc (Q.eval 0)⁻¹ * |(Polynomial.Chebyshev.T ℝ m).eval (ψ.eval s)|
      ≤ (Q.eval 0)⁻¹ * 1 := mul_le_mul_of_nonneg_left
          (Polynomial.Chebyshev.abs_eval_T_real_le_one m hψs) (inv_nonneg.mpr hQ0_pos.le)
    _ = 2 * c ^ m / (1 + c ^ (2 * m)) := by rw [mul_one, hinv_Q0]

private lemma eigenvalues_add_smul_one_mem_Icc {A : Matrix N N ℂ} (hA : A.IsHermitian)
    {lamMin lamMax t : ℝ} (heig : ∀ i : N, hA.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (hAt : (A + (t : ℂ) • (1 : Matrix N N ℂ)).IsHermitian) (i : N) :
    hAt.eigenvalues i ∈ Set.Icc (lamMin + t) (lamMax + t) := by
  let U : unitaryGroup N ℂ := hA.eigenvectorUnitary
  have hspec : A = (U : Matrix N N ℂ) * diagonal (fun j ↦ (hA.eigenvalues j : ℂ)) *
      ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := hA.spectral_theorem.trans rfl
  have hdiag_t : A + (t : ℂ) • (1 : Matrix N N ℂ) =
      (U : Matrix N N ℂ) * diagonal (fun j ↦ ((hA.eigenvalues j + t : ℝ) : ℂ)) *
        ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := by
    calc A + (t : ℂ) • (1 : Matrix N N ℂ)
        = (U : Matrix N N ℂ) * diagonal (fun j ↦ (hA.eigenvalues j : ℂ)) *
            ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) +
          (U : Matrix N N ℂ) * diagonal (fun _ : N ↦ (t : ℂ)) *
            ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := by
            congr 1
            have h1 : diagonal (fun _ : N ↦ (t : ℂ)) = (t : ℂ) • (1 : Matrix N N ℂ) := by
              ext r s
              simp only [Matrix.diagonal_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
              split_ifs <;> simp
            rw [h1, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Unitary.coe_mul_star_self]
      _ = (U : Matrix N N ℂ) *
            (diagonal (fun j ↦ (hA.eigenvalues j : ℂ)) + diagonal (fun _ : N ↦ (t : ℂ))) *
            ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := by
            rw [Matrix.mul_add, Matrix.add_mul]
      _ = (U : Matrix N N ℂ) * diagonal (fun j ↦ ((hA.eigenvalues j + t : ℝ) : ℂ)) *
            ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := by
            congr 2
            ext r s
            simp only [Matrix.add_apply, Matrix.diagonal_apply]
            split_ifs <;> simp
  have hmem : ((hAt.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ (A + (t : ℂ) • (1 : Matrix N N ℂ)) :=
    spectrum.of_algebraMap_mem ℂ (hAt.eigenvalues_mem_spectrum_real i)
  have hU_inv : ((U : Matrix N N ℂ))⁻¹ = ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hmem' : ((hAt.eigenvalues i : ℝ) : ℂ) ∈
      spectrum ℂ ((U : Matrix N N ℂ) *
        diagonal (fun j ↦ ((hA.eigenvalues j + t : ℝ) : ℂ)) *
        ((U : Matrix N N ℂ))⁻¹) := by
    rw [hU_inv, ← hdiag_t]
    exact hmem
  rw [spectrum_mul_mul_inv_eq _ Unitary.isUnit_coe] at hmem'
  have hdet0 : (algebraMap ℂ (Matrix N N ℂ) ((hAt.eigenvalues i : ℝ) : ℂ) -
      diagonal (fun j ↦ ((hA.eigenvalues j + t : ℝ) : ℂ))).det = 0 := by
    by_contra hne
    exact hmem' ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
  have hsub_diag : algebraMap ℂ (Matrix N N ℂ) ((hAt.eigenvalues i : ℝ) : ℂ) -
      diagonal (fun j ↦ ((hA.eigenvalues j + t : ℝ) : ℂ)) =
      diagonal (fun j ↦ ((hAt.eigenvalues i - (hA.eigenvalues j + t) : ℝ) : ℂ)) := by
    ext r s
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hsub_diag, Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hdet0
  obtain ⟨j, -, hj⟩ := hdet0
  have heq : hAt.eigenvalues i = hA.eigenvalues j + t := sub_eq_zero.mp (by exact_mod_cast hj)
  rw [heq]
  exact ⟨by linarith [(heig j).1], by linarith [(heig j).2]⟩

private lemma energyNorm_sqrt_eq {A : Matrix N N ℂ} (hA : A.PosSemidef)
    (u : EuclideanSpace ℂ N) :
    A.energyNorm u = ‖(CFC.sqrt A).toEuclideanLin u‖ := by
  have hS_herm : (CFC.sqrt A).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian
  have hS_sq : CFC.sqrt A * CFC.sqrt A = A := by rw [← sq, CFC.sq_sqrt A]
  have hinner : ⟪(CFC.sqrt A).toEuclideanLin u, (CFC.sqrt A).toEuclideanLin u⟫_ℂ =
      ⟪u, A.toEuclideanLin u⟫_ℂ := by
    rw [← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint, hS_herm.eq]
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hS_sq]
  rw [inner_self_eq_norm_sq_to_K] at hinner
  have hre : ‖(CFC.sqrt A).toEuclideanLin u‖ ^ 2 = Complex.re ⟪u, A.toEuclideanLin u⟫_ℂ := by
    exact_mod_cast congr_arg Complex.re hinner
  rw [Matrix.energyNorm_def, RCLike.re_to_complex, ← hre, Real.sqrt_sq (norm_nonneg _)]

private lemma energyNorm_aeval_le_of_posSemidef {A : Matrix N N ℂ} (hA : A.PosSemidef)
    (p : ℂ[X]) {M : ℝ} (hM0 : 0 ≤ M)
    (hM : ∀ i : N, ‖p.eval (hA.isHermitian.eigenvalues i : ℂ)‖ ≤ M)
    (v : EuclideanSpace ℂ N) :
    A.energyNorm ((aeval (A.toEuclideanLin : Module.End ℂ (EuclideanSpace ℂ N)) p) v) ≤
      M * A.energyNorm v := by
  let U : unitaryGroup N ℂ := hA.isHermitian.eigenvectorUnitary
  have hU_inv : (U : Matrix N N ℂ)⁻¹ = ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) :=
    Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
  have hspec : A = (U : Matrix N N ℂ) * diagonal (fun i ↦ (hA.isHermitian.eigenvalues i : ℂ)) *
      (U : Matrix N N ℂ)⁻¹ := by rw [hU_inv]; exact hA.isHermitian.spectral_theorem.trans rfl
  have hop_le : ‖aeval A p‖ ≤ M := by
    rw [Matrix.aeval_conj_diagonal Unitary.isUnit_coe _ hspec p, hU_inv,
      CStarRing.norm_mul_coe_unitary _ (star U), CStarRing.norm_coe_unitary_mul U,
      l2_opNorm_diagonal]
    exact (pi_norm_le_iff_of_nonneg hM0).mpr hM
  have hcommA : Commute (CFC.sqrt A) A := by
    rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A hA.nonneg]
    simpa only [cfc_id' ℝ A hA.isHermitian.isSelfAdjoint] using
      cfc_commute_cfc (fun x : ℝ ↦ ↑(NNReal.sqrt x.toNNReal)) (fun x : ℝ ↦ x) A
  have hcomm_p : ∀ q : ℂ[X], CFC.sqrt A * aeval A q = aeval A q * CFC.sqrt A := fun q ↦ by
    induction q using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, Matrix.mul_add, Matrix.add_mul, hp, hq]
    | monomial n c =>
      rw [aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul,
        Matrix.mul_smul, Matrix.smul_mul, (hcommA.pow_right n).eq]
  rw [Matrix.aeval_toEuclideanLin_eq, energyNorm_sqrt_eq hA, energyNorm_sqrt_eq hA]
  have hmul : (CFC.sqrt A).toEuclideanLin ((aeval A p).toEuclideanLin v) =
      (aeval A p).toEuclideanLin ((CFC.sqrt A).toEuclideanLin v) := by
    simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, hcomm_p p]
  rw [hmul]
  exact ((aeval A p).l2_opNorm_mulVec ((CFC.sqrt A).toEuclideanLin v)).trans
    (mul_le_mul_of_nonneg_right hop_le (norm_nonneg _))

/-- **Sharp Chebyshev convergence bound for shifted FOM (`main.tex:371, 381`)**:
for $0 < \lambda_{\min} \le \lambda_{\max}$, eigenvalues of $A$ in
$[\lambda_{\min}, \lambda_{\max}]$, and $t \ge 0$,
$$\|\underline{\mathbf{x}}_m(t) - \mathbf{x}(t)\|_{A + t I}
  \le \alpha_m^{\mathrm{cont}}(t) \, \|\mathbf{x}(t)\|_{A + t I}.$$ -/
theorem energyNorm_cgIterate_add_smul_one_sub_le {A : Matrix N N ℂ} (hA : A.PosDef)
    {lamMin lamMax t : ℝ} (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax)
    (heig : ∀ i : N, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (ht : 0 ≤ t) (b : EuclideanSpace ℂ N) (m : ℕ) :
    let A_t := A + (t : ℂ) • (1 : Matrix N N ℂ)
    A_t.energyNorm (A_t.cgIterate b 0 m - A_t⁻¹.toEuclideanLin b) ≤
      stieltjesAlphaCont lamMin lamMax m t * A_t.energyNorm (A_t⁻¹.toEuclideanLin b) := by
  intro A_t
  have hA_t : A_t.PosDef := posDef_add_smul_one hA ht
  have heig_t : ∀ i : N, hA_t.isHermitian.eigenvalues i ∈ Set.Icc (lamMin + t) (lamMax + t) :=
    eigenvalues_add_smul_one_mem_Icc hA.isHermitian heig hA_t.isHermitian
  have h0_eq : A_t.energyNorm (0 - A_t⁻¹.toEuclideanLin b) =
      A_t.energyNorm (A_t⁻¹.toEuclideanLin b) := by
    rw [zero_sub, Matrix.energyNorm_neg]
  rcases eq_or_ne m 0 with rfl | hm0
  · simp only [Matrix.cgIterate_zero, stieltjesAlphaCont_def, pow_zero, mul_zero, mul_one]
    norm_num [h0_eq]
  rcases eq_or_lt_of_le hle with rfl | hlt
  · have hc0 : stieltjesRateC lamMin lamMin t = 0 := by
      have hden : 0 < lamMin + t := by linarith
      rw [stieltjesRateC_def, stieltjesKappa_def, div_self hden.ne', Real.sqrt_one, sub_self,
        zero_div]
    rw [stieltjesAlphaCont_def, hc0, zero_pow hm0, mul_zero, zero_div, zero_mul]
    let p : ℂ[X] := 1 - C (((lamMin + t : ℝ) : ℂ)⁻¹) * X
    have hp_mem : p ∈ Polynomial.residualPolySet ℂ m :=
      Polynomial.mem_residualPolySet_iff_exists_degreeLT.mpr ⟨C (((lamMin + t : ℝ) : ℂ)⁻¹),
        Polynomial.mem_degreeLT.mpr (degree_C_le.trans_lt
          (WithBot.coe_lt_coe.mpr (Nat.pos_of_ne_zero hm0))), by simp only [p, mul_comm X]⟩
    have hp_eval : ∀ i : N, ‖p.eval (hA_t.isHermitian.eigenvalues i : ℂ)‖ ≤ 0 := fun i ↦ by
      have hμK : ((lamMin + t : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      rw [le_antisymm (heig_t i).2 (heig_t i).1]
      have hev : p.eval ((lamMin + t : ℝ) : ℂ) = 0 := by
        simp only [p, eval_sub, eval_one, eval_mul, eval_C, eval_X, inv_mul_cancel₀ hμK, sub_self]
      rw [hev, norm_zero]
    have hpe := energyNorm_aeval_le_of_posSemidef hA_t.posSemidef p le_rfl hp_eval
      (0 - A_t⁻¹.toEuclideanLin b)
    rw [zero_mul] at hpe
    exact ((Matrix.isLeast_energyNorm_cgIterate_sub hA_t b 0 m).2 ⟨p, hp_mem, rfl⟩).trans hpe
  · have hμ : 0 < lamMin + t := by linarith
    have hμL : lamMin + t < lamMax + t := by linarith
    obtain ⟨pR, hpR_mem, hpR_bound⟩ := exists_residualPoly_abs_eval_le_sharp_chebyshev hμ hμL m
    have ⟨hpR_deg, hpR0⟩ := Polynomial.mem_residualPolySet_iff.mp hpR_mem
    let p : ℂ[X] := pR.map (algebraMap ℝ ℂ)
    have heval_map : ∀ s : ℝ, p.eval (s : ℂ) = ((pR.eval s : ℝ) : ℂ) := fun s ↦ by
      rw [show p = pR.map (algebraMap ℝ ℂ) from rfl, eval_map, ← aeval_def]
      clear hpR_mem hpR_bound hpR_deg hpR0 p
      induction pR using Polynomial.induction_on' with
      | add p₁ p₂ hp₁ hp₂ => simp [hp₁, hp₂]
      | monomial n c => simp [aeval_monomial]
    have hp_mem : p ∈ Polynomial.residualPolySet ℂ m :=
      Polynomial.mem_residualPolySet_iff.mpr
        ⟨Polynomial.mem_degreeLE.mpr (degree_map_le.trans (Polynomial.mem_degreeLE.mp hpR_deg)),
          by simpa only [Complex.ofReal_zero, hpR0, Complex.ofReal_one] using heval_map 0⟩
    have hκ_gt : 1 < stieltjesKappa lamMin lamMax t := by
      rw [stieltjesKappa_def, one_lt_div hμ]; exact hμL
    have hsqrt_gt : 1 < Real.sqrt (stieltjesKappa lamMin lamMax t) := by
      rwa [Real.lt_sqrt zero_le_one, one_pow]
    have hc_pos : 0 < stieltjesRateC lamMin lamMax t := by
      rw [stieltjesRateC_def]; exact div_pos (sub_pos.mpr hsqrt_gt) (by positivity)
    have hα_nonneg : 0 ≤ stieltjesAlphaCont lamMin lamMax m t := by
      rw [stieltjesAlphaCont_def]; positivity
    have hp_eval : ∀ i : N, ‖p.eval (hA_t.isHermitian.eigenvalues i : ℂ)‖ ≤
        stieltjesAlphaCont lamMin lamMax m t := fun i ↦ by
      rw [heval_map _, Complex.norm_real, Real.norm_eq_abs]
      simpa only [stieltjesAlphaCont_def, stieltjesRateC_def, stieltjesKappa_def] using
        hpR_bound _ (heig_t i)
    calc A_t.energyNorm (A_t.cgIterate b 0 m - A_t⁻¹.toEuclideanLin b)
        ≤ A_t.energyNorm ((aeval A_t.toEuclideanLin p) (0 - A_t⁻¹.toEuclideanLin b)) :=
            (Matrix.isLeast_energyNorm_cgIterate_sub hA_t b 0 m).2 ⟨p, hp_mem, rfl⟩
      _ ≤ stieltjesAlphaCont lamMin lamMax m t * A_t.energyNorm (0 - A_t⁻¹.toEuclideanLin b) :=
            energyNorm_aeval_le_of_posSemidef hA_t.posSemidef p hα_nonneg hp_eval _
      _ = stieltjesAlphaCont lamMin lamMax m t * A_t.energyNorm (A_t⁻¹.toEuclideanLin b) := by
            rw [h0_eq]

/-- Bound on the $(A + t I)$-energy norm of the exact shifted solution $\mathbf{x}(t) =
(A + t I)^{-1}\mathbf{b}$:
$$\|(A + t I)^{-1}\mathbf{b}\|_{A + t I}
  \le \frac{\|\mathbf{b}\|_2}{\sqrt{\lambda_{\min} + t}}.$$ -/
theorem energyNorm_inv_add_smul_one_le {A : Matrix N N ℂ} (hA : A.PosDef)
    {lamMin lamMax t : ℝ} (hmin : 0 < lamMin)
    (heig : ∀ i : N, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (ht : 0 ≤ t) (b : EuclideanSpace ℂ N) :
    let A_t := A + (t : ℂ) • (1 : Matrix N N ℂ)
    A_t.energyNorm (A_t⁻¹.toEuclideanLin b) ≤ ‖b‖ / Real.sqrt (lamMin + t) := by
  intro A_t
  have hA_t : A_t.PosDef := posDef_add_smul_one hA ht
  have heig_t : ∀ i : N, hA_t.isHermitian.eigenvalues i ∈ Set.Icc (lamMin + t) (lamMax + t) :=
    eigenvalues_add_smul_one_mem_Icc hA.isHermitian heig hA_t.isHermitian
  have hA_t_inv : A_t⁻¹.PosDef := Matrix.posDef_inv_iff.mpr hA_t
  have hμ_pos : 0 < lamMin + t := by linarith
  have heig_inv : ∀ i : N, hA_t_inv.isHermitian.eigenvalues i ≤ (lamMin + t)⁻¹ := fun i ↦ by
    have hmem : ((hA_t_inv.isHermitian.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ A_t⁻¹ :=
      spectrum.of_algebraMap_mem ℂ (hA_t_inv.isHermitian.eigenvalues_mem_spectrum_real i)
    let U : unitaryGroup N ℂ := hA_t.isHermitian.eigenvectorUnitary
    have hU_mul : ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) * (U : Matrix N N ℂ) = 1 :=
      Unitary.coe_star_mul_self U
    have hspec : A_t = (U : Matrix N N ℂ) *
        diagonal (fun j ↦ (hA_t.isHermitian.eigenvalues j : ℂ)) *
        ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := hA_t.isHermitian.spectral_theorem.trans rfl
    have hinv_spec : A_t⁻¹ = (U : Matrix N N ℂ) *
        diagonal (fun j ↦ ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ)) *
        ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := by
      apply Matrix.inv_eq_right_inv
      calc A_t * ((U : Matrix N N ℂ) *
            diagonal (fun j ↦ ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ)) *
            ((star U : unitaryGroup N ℂ) : Matrix N N ℂ))
          = ((U : Matrix N N ℂ) * diagonal (fun j ↦ (hA_t.isHermitian.eigenvalues j : ℂ)) *
              ((star U : unitaryGroup N ℂ) : Matrix N N ℂ)) *
              ((U : Matrix N N ℂ) *
                diagonal (fun j ↦ ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ)) *
                ((star U : unitaryGroup N ℂ) : Matrix N N ℂ)) := by
              conv_lhs => enter [1]; rw [hspec]
        _ = (U : Matrix N N ℂ) * (diagonal (fun j ↦ (hA_t.isHermitian.eigenvalues j : ℂ)) *
              (((star U : unitaryGroup N ℂ) : Matrix N N ℂ) * (U : Matrix N N ℂ)) *
              diagonal (fun j ↦ ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ))) *
              ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) := by
              simp only [Matrix.mul_assoc]
        _ = 1 := by
              have hdiag1 : (diagonal fun j ↦ (hA_t.isHermitian.eigenvalues j : ℂ) *
                  ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ)) = 1 := by
                rw [← diagonal_one]; congr 1; ext j
                exact_mod_cast mul_inv_cancel₀ (hA_t.eigenvalues_pos j).ne'
              rw [hU_mul, Matrix.mul_one, diagonal_mul_diagonal, hdiag1, Matrix.mul_one,
                Unitary.coe_mul_star_self]
    have hU_inv : ((U : Matrix N N ℂ))⁻¹ = ((star U : unitaryGroup N ℂ) : Matrix N N ℂ) :=
      Matrix.inv_eq_right_inv (Unitary.coe_mul_star_self U)
    have hmem' : ((hA_t_inv.isHermitian.eigenvalues i : ℝ) : ℂ) ∈
        spectrum ℂ ((U : Matrix N N ℂ) *
          diagonal (fun j ↦ ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ)) *
          ((U : Matrix N N ℂ))⁻¹) := by
      rw [hU_inv, ← hinv_spec]
      exact hmem
    rw [spectrum_mul_mul_inv_eq _ Unitary.isUnit_coe] at hmem'
    have hdet0 : (algebraMap ℂ (Matrix N N ℂ) ((hA_t_inv.isHermitian.eigenvalues i : ℝ) : ℂ) -
        diagonal (fun j ↦ ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ))).det = 0 := by
      by_contra hne
      exact hmem' ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hsub_diag : algebraMap ℂ (Matrix N N ℂ) ((hA_t_inv.isHermitian.eigenvalues i : ℝ) : ℂ) -
        diagonal (fun j ↦ ((hA_t.isHermitian.eigenvalues j)⁻¹ : ℂ)) =
        diagonal (fun j ↦
          ((hA_t_inv.isHermitian.eigenvalues i - (hA_t.isHermitian.eigenvalues j)⁻¹ : ℝ) : ℂ)) := by
      ext r s
      simp only [Algebra.algebraMap_eq_smul_one, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
      split_ifs <;> simp
    rw [hsub_diag, Matrix.det_diagonal, Finset.prod_eq_zero_iff] at hdet0
    obtain ⟨j, -, hj⟩ := hdet0
    have heq : hA_t_inv.isHermitian.eigenvalues i = (hA_t.isHermitian.eigenvalues j)⁻¹ :=
      sub_eq_zero.mp (by exact_mod_cast hj)
    rw [heq]
    exact inv_anti₀ hμ_pos (heig_t j).1
  have hquad_eq : ⟪A_t⁻¹.toEuclideanLin b, A_t.toEuclideanLin (A_t⁻¹.toEuclideanLin b)⟫_ℂ =
      ⟪b, A_t⁻¹.toEuclideanLin b⟫_ℂ := by
    rw [(inv_toEuclideanLin_apply_self hA_t.isUnit b).2,
      ← LinearMap.adjoint_inner_right, ← toEuclideanLin_conjTranspose_eq_adjoint,
      hA_t_inv.isHermitian.eq]
  have hre_le : Complex.re ⟪b, A_t⁻¹.toEuclideanLin b⟫_ℂ ≤ (lamMin + t)⁻¹ * ‖b‖ ^ 2 :=
    re_inner_toEuclideanLin_le_of_eigenvalues_le hA_t_inv.isHermitian heig_inv b
  rw [Matrix.energyNorm_def, hquad_eq]
  calc Real.sqrt (Complex.re ⟪b, A_t⁻¹.toEuclideanLin b⟫_ℂ)
      ≤ Real.sqrt ((lamMin + t)⁻¹ * ‖b‖ ^ 2) := Real.sqrt_le_sqrt hre_le
    _ = ‖b‖ / Real.sqrt (lamMin + t) := by
        rw [Real.sqrt_mul (inv_nonneg.mpr hμ_pos.le), Real.sqrt_inv, Real.sqrt_sq (norm_nonneg b),
          inv_mul_eq_div]

end SharpChebyshevShifted

section MonotonicityAndAMGM

/-- AM--GM denominator inequality (`main.tex:385`--`387`):
$\sqrt{\lambda_{\min}\lambda_{\max}} + t \le \sqrt{(\lambda_{\max} + t)(\lambda_{\min} + t)}$ for
$\lambda_{\min}, \lambda_{\max}, t \ge 0$. -/
theorem sqrt_mul_add_le_sqrt_add_mul_add {lamMin lamMax t : ℝ}
    (hmin : 0 ≤ lamMin) (hmax : 0 ≤ lamMax) (ht : 0 ≤ t) :
    Real.sqrt (lamMin * lamMax) + t ≤ Real.sqrt ((lamMax + t) * (lamMin + t)) := by
  refine Real.le_sqrt_of_sq_le ?_
  have hamgm : 2 * Real.sqrt (lamMin * lamMax) ≤ lamMin + lamMax := by
    have hsq : 0 ≤ (Real.sqrt lamMin - Real.sqrt lamMax) ^ 2 := sq_nonneg _
    rw [Real.sqrt_mul hmin]
    nlinarith [Real.sq_sqrt hmin, Real.sq_sqrt hmax]
  have htsq : 2 * t * Real.sqrt (lamMin * lamMax) ≤ t * (lamMin + lamMax) := by
    nlinarith
  nlinarith [Real.sq_sqrt (mul_nonneg hmin hmax)]

/-- Reciprocal AM--GM bound:
$1 / \sqrt{(\lambda_{\max} + t)(\lambda_{\min} + t)} \le
1 / (\sqrt{\lambda_{\min}\lambda_{\max}} + t)$. -/
theorem one_div_sqrt_add_mul_add_le {lamMin lamMax t : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) (ht : 0 ≤ t) :
    1 / Real.sqrt ((lamMax + t) * (lamMin + t)) ≤ 1 / (Real.sqrt (lamMin * lamMax) + t) := by
  have hmax : 0 < lamMax := lt_of_lt_of_le hmin hle
  have hden : 0 < Real.sqrt (lamMin * lamMax) + t := by positivity
  exact one_div_le_one_div_of_le hden
    (sqrt_mul_add_le_sqrt_add_mul_add hmin.le hmax.le ht)

/-- The shifted condition number $\kappa(t) = (\lambda_{\max} + t) / (\lambda_{\min} + t)$ is
antitone in $t \ge 0$. -/
theorem stieltjesKappa_anti {lamMin lamMax t₀ t : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) :
    stieltjesKappa lamMin lamMax t ≤ stieltjesKappa lamMin lamMax t₀ := by
  rw [stieltjesKappa_def, stieltjesKappa_def, div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Bounds $0 \le c(t) < 1$ on the Chebyshev contraction factor for $0 < \lambda_{\min} \le
\lambda_{\max}$ and $t \ge 0$. -/
theorem stieltjesRateC_bounds {lamMin lamMax t : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) (ht : 0 ≤ t) :
    0 ≤ stieltjesRateC lamMin lamMax t ∧ stieltjesRateC lamMin lamMax t < 1 := by
  have hden : 0 < lamMin + t := by linarith
  have hκ : 1 ≤ stieltjesKappa lamMin lamMax t := by
    rw [stieltjesKappa_def, one_le_div hden]; linarith
  have hκ0 : 0 ≤ stieltjesKappa lamMin lamMax t := zero_le_one.trans hκ
  have hsqrt : 1 ≤ Real.sqrt (stieltjesKappa lamMin lamMax t) := by
    rwa [Real.le_sqrt zero_le_one, one_pow]
  rw [stieltjesRateC_def]
  exact ⟨div_nonneg (sub_nonneg.mpr hsqrt) (by positivity),
    (div_lt_one (by positivity)).mpr (by linarith)⟩

/-- The Chebyshev contraction factor $c(t)$ is antitone in $t \ge 0$. -/
theorem stieltjesRateC_anti {lamMin lamMax t₀ t : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) :
    stieltjesRateC lamMin lamMax t ≤ stieltjesRateC lamMin lamMax t₀ := by
  have hden : 0 < lamMin + t := by linarith
  have hκ_ge : 1 ≤ stieltjesKappa lamMin lamMax t := by
    rw [stieltjesKappa_def, one_le_div hden]; linarith
  have hκ_le := stieltjesKappa_anti hmin hle ht₀ ht₀t
  have hs_le : Real.sqrt (stieltjesKappa lamMin lamMax t) ≤
      Real.sqrt (stieltjesKappa lamMin lamMax t₀) := Real.sqrt_le_sqrt hκ_le
  have hs_nonneg : 0 ≤ Real.sqrt (stieltjesKappa lamMin lamMax t) := Real.sqrt_nonneg _
  have hs₀_nonneg : 0 ≤ Real.sqrt (stieltjesKappa lamMin lamMax t₀) := Real.sqrt_nonneg _
  rw [stieltjesRateC_def, stieltjesRateC_def,
    div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- The continuous convergence factor $\alpha_m^{\mathrm{cont}}(t) = 2 c(t)^m / (1 + c(t)^{2m})$
is antitone in $t \ge 0$. -/
theorem stieltjesAlphaCont_anti {lamMin lamMax t₀ t : ℝ}
    (hmin : 0 < lamMin) (hle : lamMin ≤ lamMax) (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (m : ℕ) :
    stieltjesAlphaCont lamMin lamMax m t ≤ stieltjesAlphaCont lamMin lamMax m t₀ := by
  have ht : 0 ≤ t := ht₀.trans ht₀t
  obtain ⟨hc_nonneg, _⟩ := stieltjesRateC_bounds hmin hle ht
  obtain ⟨_, hc₀_lt⟩ := stieltjesRateC_bounds hmin hle ht₀
  have hc_le : stieltjesRateC lamMin lamMax t ≤ stieltjesRateC lamMin lamMax t₀ :=
    stieltjesRateC_anti hmin hle ht₀ ht₀t
  set c := stieltjesRateC lamMin lamMax t
  set c₀ := stieltjesRateC lamMin lamMax t₀
  have hcm_le : c ^ m ≤ c₀ ^ m := pow_le_pow_left₀ hc_nonneg hc_le m
  have hc₀m_le : c₀ ^ m ≤ 1 := pow_le_one₀ (hc_nonneg.trans hc_le) hc₀_lt.le
  have hcm_le1 : c ^ m ≤ 1 := hcm_le.trans hc₀m_le
  have hprod_le : c ^ m * c₀ ^ m ≤ 1 :=
    (mul_le_mul hcm_le1 hc₀m_le (pow_nonneg (hc_nonneg.trans hc_le) m) zero_le_one).trans
      (by norm_num)
  rw [stieltjesAlphaCont_def, stieltjesAlphaCont_def,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h2m : c ^ (2 * m) = c ^ m * c ^ m := by rw [two_mul, pow_add]
  have h2m₀ : c₀ ^ (2 * m) = c₀ ^ m * c₀ ^ m := by rw [two_mul, pow_add]
  rw [h2m, h2m₀]
  nlinarith [sub_nonneg.mpr hcm_le, sub_nonneg.mpr hprod_le]

/-- For $0 < \lambda_{\min} < \lambda_{\max}$, the convergence factor $\alpha_m(t) =
1 / \cosh(m \ln c(t))$ is antitone in $t \ge 0$. -/
theorem stieltjesAlpha_anti {lamMin lamMax t₀ t : ℝ}
    (hmin : 0 < lamMin) (hlt : lamMin < lamMax) (ht₀ : 0 ≤ t₀) (ht₀t : t₀ ≤ t) (m : ℕ) :
    stieltjesAlpha lamMin lamMax m t ≤ stieltjesAlpha lamMin lamMax m t₀ := by
  rw [stieltjesAlpha_eq_stieltjesAlphaCont hmin hlt (ht₀.trans ht₀t) m,
    stieltjesAlpha_eq_stieltjesAlphaCont hmin hlt ht₀ m]
  exact stieltjesAlphaCont_anti hmin hlt.le ht₀ ht₀t m

end MonotonicityAndAMGM

section MainConvergence

/-- **Main Convergence Theorem (`main.tex:373`--`388`)**: for Hermitian positive definite
$A \in \mathbb{C}^{N \times N}$, $\mathbf{b} \in \mathbb{C}^N$, a Stieltjes function
$f(z) = \int_{t_0}^{+\infty} (z + t)^{-1}\,\mathrm{d}\mu(t)$ with $t_0 \ge 0$, a full-column-rank
matrix $V_m$ spanning $\mathcal{K}_m(A, \mathbf{b})$, and a full-column-rank augmented matrix
$\mathbf{V}_m$ with $\mathrm{range}(V_m) \subseteq \mathrm{range}(\mathbf{V}_m)$,
$$\|f(A)\mathbf{b} - \mathbf{f}_m\|_A \le
\big(\|\mathbf{b}\|_2 \sqrt{\lambda_{\max}} \, f(\sqrt{\lambda_{\min}\lambda_{\max}})\big)
\alpha_m(t_0).$$ -/
theorem augmentedFOM_stieltjes_convergence {N d₁ d₂ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (μ : Measure ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {A : Matrix N N ℂ} (hA : A.PosDef) (b : EuclideanSpace ℂ N)
    {m : ℕ} {V_m : Matrix N d₁ ℂ} (hVm : Function.Injective V_m.mulVec)
    (hspan : LinearMap.range V_m.toEuclideanLin = Module.End.krylovSubspace A.toEuclideanLin b m)
    {V_aug : Matrix N d₂ ℂ} (hVaug : Function.Injective V_aug.mulVec)
    (hsub : LinearMap.range V_m.toEuclideanLin ≤ LinearMap.range V_aug.toEuclideanLin)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hlt : lamMin < lamMax)
    (heig : ∀ i : N, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (hint_A : IntegrableOn (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹) (Set.Ici t₀) μ)
    (hint_V : IntegrableOn
      (fun t : ℝ ↦ (V_aug.pinv * A * V_aug + (t : ℂ) • (1 : Matrix d₂ d₂ ℂ))⁻¹) (Set.Ici t₀) μ)
    (hint_scalar : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (lamMin * lamMax) + t)⁻¹)
      (Set.Ici t₀) μ) :
    A.energyNorm ((stieltjesMatrixFun μ t₀ A).toEuclideanLin b -
      stieltjesAugmentedFOMApprox μ t₀ A V_aug b) ≤
      (‖b‖ * Real.sqrt lamMax * stieltjesFun μ t₀ (Real.sqrt (lamMin * lamMax))) *
        stieltjesAlpha lamMin lamMax m t₀ := by
  have hmax_pos : 0 < lamMax := hmin.trans hlt
  have hmax : ∀ i : N, hA.isHermitian.eigenvalues i ≤ lamMax := fun i ↦ (heig i).2
  let L_A : Matrix N N ℂ →L[ℝ] EuclideanSpace ℂ N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun X ↦ X.toEuclideanLin b
        map_add' := fun X Y ↦ by simp
        map_smul' := fun r X ↦ by
          change ((r : ℂ) • X).toEuclideanLin b = r • X.toEuclideanLin b
          ext i
          change (((r : ℂ) • X) *ᵥ b.ofLp) i = (r : ℂ) * (X *ᵥ b.ofLp) i
          simp [Matrix.smul_mulVec] }
  let L_V : Matrix d₂ d₂ ℂ →L[ℝ] EuclideanSpace ℂ N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun Y ↦ V_aug.toEuclideanLin (Y.toEuclideanLin (V_aug.pinv.toEuclideanLin b))
        map_add' := fun X Y ↦ by simp
        map_smul' := fun r X ↦ by
          change V_aug.toEuclideanLin
              (((r : ℂ) • X).toEuclideanLin (V_aug.pinv.toEuclideanLin b)) =
            r • V_aug.toEuclideanLin (X.toEuclideanLin (V_aug.pinv.toEuclideanLin b))
          have h : ((r : ℂ) • X).toEuclideanLin (V_aug.pinv.toEuclideanLin b) =
              (r : ℂ) • X.toEuclideanLin (V_aug.pinv.toEuclideanLin b) := by
            ext i
            change (((r : ℂ) • X) *ᵥ (V_aug.pinv.toEuclideanLin b).ofLp) i =
              (r : ℂ) * (X *ᵥ (V_aug.pinv.toEuclideanLin b).ofLp) i
            simp [Matrix.smul_mulVec]
          rw [h, map_smul]; rfl }
  let L_S : EuclideanSpace ℂ N →L[ℝ] EuclideanSpace ℂ N :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ (CFC.sqrt A).toEuclideanLin v
        map_add' := fun u v ↦ map_add _ u v
        map_smul' := fun r u ↦ by
          change (CFC.sqrt A).toEuclideanLin ((r : ℂ) • u) =
            (r : ℂ) • (CFC.sqrt A).toEuclideanLin u
          exact map_smul _ (r : ℂ) u }
  have hint_vecA : IntegrableOn
      (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b) (Set.Ici t₀) μ :=
    L_A.integrable_comp hint_A
  have hint_vecV :
      IntegrableOn (fun t : ℝ ↦ shiftedAugmentedFOMSol A V_aug b t) (Set.Ici t₀) μ := by
    refine (L_V.integrable_comp hint_V).congr
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦ ?_)
    dsimp only
    rw [shiftedAugmentedFOMSol_def]
    simp only [L_V, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
  have hint_err : IntegrableOn
      (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
        shiftedAugmentedFOMSol A V_aug b t) (Set.Ici t₀) μ :=
    hint_vecA.sub hint_vecV
  have hdiff_eq : (stieltjesMatrixFun μ t₀ A).toEuclideanLin b -
      stieltjesAugmentedFOMApprox μ t₀ A V_aug b =
      ∫ t in Set.Ici t₀, ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
        shiftedAugmentedFOMSol A V_aug b t) ∂μ := by
    rw [stieltjesMatrixFun_mulVec μ t₀ A hint_A b, stieltjesAugmentedFOMApprox_def]
    have haug : (V_aug * stieltjesMatrixFun μ t₀ (V_aug.pinv * A * V_aug) *
        V_aug.pinv).toEuclideanLin b =
        ∫ t in Set.Ici t₀, shiftedAugmentedFOMSol A V_aug b t ∂μ := by
      have hmul : (V_aug * stieltjesMatrixFun μ t₀ (V_aug.pinv * A * V_aug) *
          V_aug.pinv).toEuclideanLin b =
          V_aug.toEuclideanLin ((stieltjesMatrixFun μ t₀ (V_aug.pinv * A * V_aug)).toEuclideanLin
            (V_aug.pinv.toEuclideanLin b)) := by
        simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
      rw [hmul, mul_stieltjesMatrixFun_mulVec μ t₀ V_aug (V_aug.pinv * A * V_aug)
        (V_aug.pinv.toEuclideanLin b) hint_V]
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
      rw [shiftedAugmentedFOMSol_def]
      simp only [toEuclideanLin, ← LinearMap.comp_apply, ← toLpLin_mul_same, Matrix.mul_assoc]
    rw [haug, ← MeasureTheory.integral_sub hint_vecA hint_vecV]
  have hnorm_int_le : A.energyNorm
      (∫ t in Set.Ici t₀, ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
        shiftedAugmentedFOMSol A V_aug b t) ∂μ) ≤
      ∫ t in Set.Ici t₀, A.energyNorm ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
        shiftedAugmentedFOMSol A V_aug b t) ∂μ := by
    rw [energyNorm_sqrt_eq hA.posSemidef]
    change ‖L_S (∫ t in Set.Ici t₀, ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
      shiftedAugmentedFOMSol A V_aug b t) ∂μ)‖ ≤ _
    rw [← L_S.integral_comp_comm hint_err]
    refine (MeasureTheory.norm_integral_le_integral_norm _).trans_eq ?_
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ici fun t _ ↦ ?_
    exact (energyNorm_sqrt_eq hA.posSemidef _).symm
  let C₀ : ℝ := ‖b‖ * Real.sqrt lamMax * stieltjesAlpha lamMin lamMax m t₀
  have hα₀_nonneg : 0 ≤ stieltjesAlpha lamMin lamMax m t₀ := by
    rw [stieltjesAlpha_eq_stieltjesAlphaCont hmin hlt ht₀ m, stieltjesAlphaCont_def]
    obtain ⟨hc, _⟩ := stieltjesRateC_bounds hmin hlt.le ht₀
    positivity
  have hC₀_nonneg : 0 ≤ C₀ := by positivity
  have hpt : ∀ t ∈ Set.Ici t₀,
      A.energyNorm ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
        shiftedAugmentedFOMSol A V_aug b t) ≤
      C₀ * (Real.sqrt (lamMin * lamMax) + t)⁻¹ := fun t ht_mem ↦ by
    have ht₀t : t₀ ≤ t := ht_mem
    have ht : 0 ≤ t := ht₀.trans ht₀t
    let A_t : Matrix N N ℂ := A + (t : ℂ) • (1 : Matrix N N ℂ)
    let x_t : EuclideanSpace ℂ N := A_t⁻¹.toEuclideanLin b
    have h1 : A.energyNorm (x_t - shiftedAugmentedFOMSol A V_aug b t) ≤
        Real.sqrt (lamMax / (lamMax + t)) *
          A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_aug b t) :=
      energyNorm_le_sqrt_div_energyNorm_add_smul_one hA hmax_pos.le hmax ht _
    have h2 : A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_aug b t) ≤
        A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_m b t) :=
      shiftedAugmentedFOMSol_energyNorm_mono hA hVm hVaug hsub b ht
    have h3 : A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_m b t) =
        A_t.energyNorm (A_t.cgIterate b 0 m - x_t) := by
      rw [shiftedAugmentedFOMSol_eq_cgIterate hA hVm hspan ht, ← neg_sub, Matrix.energyNorm_neg]
    have h4 : A_t.energyNorm (A_t.cgIterate b 0 m - x_t) ≤
        stieltjesAlphaCont lamMin lamMax m t * A_t.energyNorm x_t :=
      energyNorm_cgIterate_add_smul_one_sub_le hA hmin hlt.le heig ht b m
    have h5 : stieltjesAlphaCont lamMin lamMax m t * A_t.energyNorm x_t ≤
        stieltjesAlpha lamMin lamMax m t₀ * (‖b‖ / Real.sqrt (lamMin + t)) := by
      rw [← stieltjesAlpha_eq_stieltjesAlphaCont hmin hlt ht m]
      exact mul_le_mul (stieltjesAlpha_anti hmin hlt ht₀ ht₀t m)
        (energyNorm_inv_add_smul_one_le hA hmin heig ht b) (A_t.energyNorm_nonneg _) hα₀_nonneg
    have h6 : Real.sqrt (lamMax / (lamMax + t)) *
        (stieltjesAlpha lamMin lamMax m t₀ * (‖b‖ / Real.sqrt (lamMin + t))) =
        C₀ * (1 / Real.sqrt ((lamMax + t) * (lamMin + t))) := by
      have hden1 : 0 ≤ lamMax + t := by linarith
      have hden2 : 0 ≤ lamMin + t := by linarith
      rw [Real.sqrt_div hmax_pos.le, Real.sqrt_mul hden1]
      dsimp only [C₀]
      ring
    have h7 : C₀ * (1 / Real.sqrt ((lamMax + t) * (lamMin + t))) ≤
        C₀ * (Real.sqrt (lamMin * lamMax) + t)⁻¹ := by
      rw [← one_div]
      exact mul_le_mul_of_nonneg_left (one_div_sqrt_add_mul_add_le hmin hlt.le ht) hC₀_nonneg
    calc A.energyNorm (x_t - shiftedAugmentedFOMSol A V_aug b t)
        ≤ Real.sqrt (lamMax / (lamMax + t)) *
            A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_aug b t) := h1
      _ ≤ Real.sqrt (lamMax / (lamMax + t)) *
            A_t.energyNorm (x_t - shiftedAugmentedFOMSol A V_m b t) :=
          mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)
      _ = Real.sqrt (lamMax / (lamMax + t)) *
            A_t.energyNorm (A_t.cgIterate b 0 m - x_t) := by rw [h3]
      _ ≤ Real.sqrt (lamMax / (lamMax + t)) *
            (stieltjesAlphaCont lamMin lamMax m t * A_t.energyNorm x_t) :=
          mul_le_mul_of_nonneg_left h4 (Real.sqrt_nonneg _)
      _ ≤ Real.sqrt (lamMax / (lamMax + t)) *
            (stieltjesAlpha lamMin lamMax m t₀ * (‖b‖ / Real.sqrt (lamMin + t))) :=
          mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg _)
      _ = C₀ * (1 / Real.sqrt ((lamMax + t) * (lamMin + t))) := h6
      _ ≤ C₀ * (Real.sqrt (lamMin * lamMax) + t)⁻¹ := h7
  have hint_lhs : IntegrableOn
      (fun t : ℝ ↦ A.energyNorm ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
        shiftedAugmentedFOMSol A V_aug b t)) (Set.Ici t₀) μ := by
    refine (L_S.integrable_comp hint_err).norm.congr
      (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ici fun t _ ↦ ?_)
    exact (energyNorm_sqrt_eq hA.posSemidef _).symm
  have hint_rhs : IntegrableOn
      (fun t : ℝ ↦ C₀ * (Real.sqrt (lamMin * lamMax) + t)⁻¹) (Set.Ici t₀) μ :=
    hint_scalar.const_mul C₀
  have hint_mono : ∫ t in Set.Ici t₀,
      A.energyNorm ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
        shiftedAugmentedFOMSol A V_aug b t) ∂μ ≤
      ∫ t in Set.Ici t₀, C₀ * (Real.sqrt (lamMin * lamMax) + t)⁻¹ ∂μ := by
    refine MeasureTheory.integral_mono_ae hint_lhs hint_rhs ?_
    filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ici] with t ht_mem
    exact hpt t ht_mem
  rw [hdiff_eq]
  calc A.energyNorm (∫ t in Set.Ici t₀,
        ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
          shiftedAugmentedFOMSol A V_aug b t) ∂μ)
      ≤ ∫ t in Set.Ici t₀, A.energyNorm ((A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹.toEuclideanLin b -
          shiftedAugmentedFOMSol A V_aug b t) ∂μ := hnorm_int_le
    _ ≤ ∫ t in Set.Ici t₀, C₀ * (Real.sqrt (lamMin * lamMax) + t)⁻¹ ∂μ := hint_mono
    _ = C₀ * ∫ t in Set.Ici t₀, (Real.sqrt (lamMin * lamMax) + t)⁻¹ ∂μ :=
        MeasureTheory.integral_const_mul C₀ _
    _ = (‖b‖ * Real.sqrt lamMax * stieltjesFun μ t₀ (Real.sqrt (lamMin * lamMax))) *
          stieltjesAlpha lamMin lamMax m t₀ := by
        rw [← stieltjesFun_def]
        dsimp only [C₀]
        ring

/-- Specialization of `augmentedFOM_stieltjes_convergence` to the block-column augmented basis
$\mathbf{V}_m = [V_m, U]$ (`Matrix.fromCols V_m U`, `main.tex:374`). -/
theorem augmentedFOM_stieltjes_convergence_fromCols {N d₁ d₂ : Type*} [Fintype N] [DecidableEq N]
    [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (μ : Measure ℝ) {t₀ : ℝ} (ht₀ : 0 ≤ t₀)
    {A : Matrix N N ℂ} (hA : A.PosDef) (b : EuclideanSpace ℂ N)
    {m : ℕ} {V_m : Matrix N d₁ ℂ} (hVm : Function.Injective V_m.mulVec)
    (hspan : LinearMap.range V_m.toEuclideanLin = Module.End.krylovSubspace A.toEuclideanLin b m)
    (U : Matrix N d₂ ℂ) (hVaug : Function.Injective (Matrix.fromCols V_m U).mulVec)
    {lamMin lamMax : ℝ} (hmin : 0 < lamMin) (hlt : lamMin < lamMax)
    (heig : ∀ i : N, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax)
    (hint_A : IntegrableOn (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix N N ℂ))⁻¹) (Set.Ici t₀) μ)
    (hint_V : IntegrableOn
      (fun t : ℝ ↦ ((Matrix.fromCols V_m U).pinv * A * (Matrix.fromCols V_m U) +
        (t : ℂ) • (1 : Matrix (d₁ ⊕ d₂) (d₁ ⊕ d₂) ℂ))⁻¹) (Set.Ici t₀) μ)
    (hint_scalar : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (lamMin * lamMax) + t)⁻¹)
      (Set.Ici t₀) μ) :
    A.energyNorm ((stieltjesMatrixFun μ t₀ A).toEuclideanLin b -
      stieltjesAugmentedFOMApprox μ t₀ A (Matrix.fromCols V_m U) b) ≤
      (‖b‖ * Real.sqrt lamMax * stieltjesFun μ t₀ (Real.sqrt (lamMin * lamMax))) *
        stieltjesAlpha lamMin lamMax m t₀ :=
  augmentedFOM_stieltjes_convergence μ ht₀ hA b hVm hspan hVaug
    (range_toEuclideanLin_le_fromCols V_m U) hmin hlt heig hint_A hint_V hint_scalar

end MainConvergence

section NonVacuityWitness

/-- Concrete `Fin 2` non-vacuity witness for `augmentedFOM_stieltjes_convergence` with the
non-identity Hermitian positive definite matrix $A = \mathrm{diag}(4, 1)$, Stieltjes Dirac measure
$\mu = \delta_1$ ($t_0 = 0$), Krylov basis $V_1 = [b]$, and augmentation $U = [1, -1]^T$, verifying
that all hypotheses hold jointly with a strictly positive upper bound. -/
theorem exists_augmentedFOM_stieltjes_convergence_fin_two :
    ∃ (μ : Measure ℝ) (t₀ : ℝ) (A : Matrix (Fin 2) (Fin 2) ℂ) (hA : A.PosDef)
      (b : EuclideanSpace ℂ (Fin 2)) (V_1 U : Matrix (Fin 2) (Fin 1) ℂ) (lamMin lamMax : ℝ),
      0 ≤ t₀ ∧ A ≠ 1 ∧ b ≠ 0 ∧
      Function.Injective V_1.mulVec ∧
      LinearMap.range V_1.toEuclideanLin = Module.End.krylovSubspace A.toEuclideanLin b 1 ∧
      Function.Injective (Matrix.fromCols V_1 U).mulVec ∧
      0 < lamMin ∧ lamMin < lamMax ∧
      (∀ i : Fin 2, hA.isHermitian.eigenvalues i ∈ Set.Icc lamMin lamMax) ∧
      0 < (‖b‖ * Real.sqrt lamMax * stieltjesFun μ t₀ (Real.sqrt (lamMin * lamMax))) *
        stieltjesAlpha lamMin lamMax 1 t₀ ∧
      A.energyNorm ((stieltjesMatrixFun μ t₀ A).toEuclideanLin b -
        stieltjesAugmentedFOMApprox μ t₀ A (Matrix.fromCols V_1 U) b) ≤
        (‖b‖ * Real.sqrt lamMax * stieltjesFun μ t₀ (Real.sqrt (lamMin * lamMax))) *
          stieltjesAlpha lamMin lamMax 1 t₀ := by
  let μ : Measure ℝ := Measure.dirac 1
  let t₀ : ℝ := 0
  let d : Fin 2 → ℂ := fun i ↦ if i = 0 then 4 else 1
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal d
  let b : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℂ))
  let V_1 : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun _ _ ↦ (1 : ℂ)
  let U : Matrix (Fin 2) (Fin 1) ℂ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by
    fin_cases i <;> simp [d]
  have hA_ne : A ≠ 1 := fun h ↦ by
    have h00 := congr_fun (congr_fun h 0) 0
    simp [A, d] at h00
  have hb_ne : b ≠ 0 := fun h ↦ by
    have h0 := congr_fun (congr_arg WithLp.ofLp h) 0
    simp [b] at h0
  have hV1 : Function.Injective V_1.mulVec := fun x y hxy ↦ by
    ext j
    fin_cases j
    have h0 := congr_fun hxy 0
    simpa [V_1, mulVec, dotProduct] using h0
  have hspan : LinearMap.range V_1.toEuclideanLin =
      Module.End.krylovSubspace A.toEuclideanLin b 1 := by
    rw [Module.End.krylovSubspace_one]
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, ?_⟩, fun ⟨α, hα⟩ ↦ ⟨WithLp.toLp 2 (fun _ ↦ α), ?_⟩⟩
    · rw [← hc]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [V_1, b, toLpLin_apply, mulVec, dotProduct]
    · rw [← hα]
      apply WithLp.ofLp_injective 2
      ext i
      fin_cases i <;> simp [V_1, b, toLpLin_apply, mulVec, dotProduct]
  have hVaug : Function.Injective (Matrix.fromCols V_1 U).mulVec := fun x y hxy ↦ by
    rw [Matrix.fromCols_mulVec, Matrix.fromCols_mulVec] at hxy
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have h0 := congr_fun hxy 0
    have h1 := congr_fun hxy 1
    simp only [Pi.add_apply, V_1, U, mulVec, dotProduct, Matrix.of_apply,
      Finset.univ_unique, Fin.default_eq_zero, Fin.isValue, Finset.sum_singleton, one_mul,
      ↓reduceIte, Function.comp_apply, h10] at h0 h1
    ext j
    rcases j with j | j <;> fin_cases j <;> simp only [Fin.zero_eta]
    · linear_combination h0 / 2 + h1 / 2
    · linear_combination h0 / 2 - h1 / 2
  have heig : ∀ i : Fin 2, hA.isHermitian.eigenvalues i ∈ Set.Icc (1 : ℝ) 4 := fun i ↦ by
    have hmem : ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) ∈ spectrum ℂ A :=
      spectrum.of_algebraMap_mem ℂ (hA.isHermitian.eigenvalues_mem_spectrum_real i)
    have hnot_unit :
        ¬ IsUnit (((hA.isHermitian.eigenvalues i : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) - A) := by
      simpa [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] using hmem
    have hdet0 :
        (((hA.isHermitian.eigenvalues i : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) - A).det = 0 := by
      by_contra hne
      exact hnot_unit ((Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hne))
    have hsub : ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - A =
        diagonal (fun j ↦ ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) - d j) := by
      ext r s
      simp only [A, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.diagonal_apply,
        smul_eq_mul]
      split_ifs <;> simp
    rw [hsub, Matrix.det_diagonal, Fin.prod_univ_two] at hdet0
    rcases mul_eq_zero.mp hdet0 with h0 | h1
    · have h0' : ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) = (4 : ℝ) :=
        sub_eq_zero.mp (by simpa [d] using h0)
      have heq : hA.isHermitian.eigenvalues i = 4 := by exact_mod_cast h0'
      rw [heq]; norm_num
    · have h1' : ((hA.isHermitian.eigenvalues i : ℝ) : ℂ) = (1 : ℝ) :=
        sub_eq_zero.mp (by simpa [d] using h1)
      have heq : hA.isHermitian.eigenvalues i = 1 := by exact_mod_cast h1'
      rw [heq]; norm_num
  have hint_A : IntegrableOn
      (fun t : ℝ ↦ (A + (t : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))⁻¹) (Set.Ici t₀) μ :=
    (integrable_dirac (by simp)).integrableOn
  have hint_V : IntegrableOn
      (fun t : ℝ ↦ ((Matrix.fromCols V_1 U).pinv * A * (Matrix.fromCols V_1 U) +
        (t : ℂ) • (1 : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℂ))⁻¹) (Set.Ici t₀) μ :=
    (integrable_dirac (by simp)).integrableOn
  have hint_scalar : IntegrableOn (fun t : ℝ ↦ (Real.sqrt (1 * 4) + t)⁻¹) (Set.Ici t₀) μ :=
    (integrable_dirac (by simp)).integrableOn
  have hrhs_pos : 0 < (‖b‖ * Real.sqrt 4 * stieltjesFun μ t₀ (Real.sqrt (1 * 4))) *
      stieltjesAlpha 1 4 1 t₀ := by
    have hb_pos : 0 < ‖b‖ := norm_pos_iff.mpr hb_ne
    have hsq4 : Real.sqrt (1 * 4) = 2 := by
      rw [one_mul, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hst : stieltjesFun μ t₀ (Real.sqrt (1 * 4)) = 1 / 3 := by
      rw [stieltjesFun_def, ← MeasureTheory.integral_indicator measurableSet_Ici,
        MeasureTheory.integral_dirac, Set.indicator_of_mem (by norm_num [t₀]), hsq4]
      norm_num
    have hα : stieltjesAlpha 1 4 1 t₀ = 3 / 5 := by
      rw [stieltjesAlpha_eq_stieltjesAlphaCont (by norm_num) (by norm_num) le_rfl 1,
        stieltjesAlphaCont_def, stieltjesRateC_def, stieltjesKappa_def]
      have hsq4' : Real.sqrt ((4 + t₀) / (1 + t₀)) = 2 := by
        rw [show (4 + t₀) / (1 + t₀) = 2 ^ 2 by norm_num [t₀], Real.sqrt_sq (by norm_num)]
      rw [hsq4']
      norm_num
    rw [hst, hα]
    positivity
  exact ⟨μ, t₀, A, hA, b, V_1, U, 1, 4, le_rfl, hA_ne, hb_ne, hV1, hspan, hVaug,
    by norm_num, by norm_num, heig, hrhs_pos,
    augmentedFOM_stieltjes_convergence_fromCols μ le_rfl hA b hV1 hspan U hVaug
      (by norm_num) (by norm_num) heig hint_A hint_V hint_scalar⟩

end NonVacuityWitness

end Papers.arxiv_2308_02290
