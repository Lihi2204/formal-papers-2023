module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomas Lundquist, Andrew Winters, and Jan
   Nordström, "Encapsulated generalized summation-by-parts formulations for curvilinear and
   non-conforming meshes", arXiv:2305.18195 (v1), https://arxiv.org/abs/2305.18195v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2305_18195.TensorProduct
public import Papers.arxiv_2305_18195.GeneralizedSBP

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Curvilinear Encapsulated Generalized SBP Operators

Formalization of Section 3.1.2 (`\label{sec:curvi}`, equations `\label{eq:curvi_cont}`–
`\label{eq:curvi_boun}`, Proposition `\label{thm:curvi_SBP}`, and Proposition
`\label{thm:consistency}`) of Lundquist, Winters, and Nordström, *Encapsulated generalized
summation-by-parts formulations for curvilinear and non-conforming meshes* (`arXiv:2305.18195v1`),
inside `namespace Papers.arxiv_2305_18195`:

1. **Continuous skew-symmetric curvilinear derivative identities**: exact multivariable calculus
   proofs (`curvilinear_deriv_x_skew_contDiff`, `curvilinear_deriv_y_skew_contDiff`) via Fréchet
   derivatives, chain rule, product rule, and Schwarz symmetry of mixed second partial derivatives
   for `C^2` coordinate mappings `(x, y) = (x(ξ, η), y(ξ, η))` and scalar fields `φ`, together
   with the algebraic chain-rule identities `curvilinear_deriv_x_skew` and
   `curvilinear_deriv_y_skew`.
2. **Encapsulated curvilinear generalized SBP operators**: naive skew-symmetric stiffness matrices
   `naiveCurviStiffnessX` / `naiveCurviStiffnessY`, penalty-corrected stiffness matrices
   `curviStiffnessX` / `curviStiffnessY` via `varCoeffStiffness` and their explicit penalty-term
   forms (`curviStiffnessX_eq_naive_add`, `curviStiffnessY_eq_naive_add`), rescaled volume/surface
   quadrature weights (`curviVolWeights`, `curviSurfWeights`), surface stretching factor
   `curviFaceStretch`, physical outward unit normals (`curviNormalX`, `curviNormalY`) and their
   unit-norm identity (`curviNormalX_sq_add_curviNormalY_sq_eq_one`).
3. **Physical-domain SBP and free-stream metric consistency**: `curviStiffnessX_sbp`,
   `curviStiffnessY_sbp`, `curviDiff_isGeneralizedSBPOp_x`, `curviDiff_isGeneralizedSBPOp_y`,
   `curviStiffnessX_mulVec_one`, and `curviStiffnessY_mulVec_one`.
4. **Concrete curvilinear 2D Gauss–Legendre witnesses**: general positive-metric witness
   `curviGL_sbp_and_consistent_witness` and explicit non-affine quadratic coordinate map witness
   `curviGL_quadMap_sbp_and_consistent_witness` on `[0, 1]^2`.
-/

public section

namespace Papers.arxiv_2305_18195

open NumericalAnalysis
open scoped Matrix Polynomial

/-! ### 1. Continuous Skew-Symmetric Curvilinear Derivative Identities -/

section ContinuousCurvilinear

/-- Algebraic skew-symmetric chain-rule identity for `∂_x φ`. -/
theorem curvilinear_deriv_x_skew
    {xξ xη yξ yη yξη φ φx φy φξ φη dYηφ_ξ dYξφ_η : ℝ}
    (hJ : xξ * yη - yξ * xη ≠ 0)
    (hφξ : φξ = φx * xξ + φy * yξ)
    (hφη : φη = φx * xη + φy * yη)
    (hprod1 : dYηφ_ξ = yξη * φ + yη * φξ)
    (hprod2 : dYξφ_η = yξη * φ + yξ * φη) :
    φx = (1 / 2 : ℝ) * (xξ * yη - yξ * xη)⁻¹ *
      (dYηφ_ξ + yη * φξ - dYξφ_η - yξ * φη) := by
  have hnum : dYηφ_ξ + yη * φξ - dYξφ_η - yξ * φη = 2 * (xξ * yη - yξ * xη) * φx := by
    rw [hprod1, hprod2, hφξ, hφη]; ring
  rw [hnum]; field_simp [hJ]

/-- Algebraic skew-symmetric chain-rule identity for `∂_y φ`. -/
theorem curvilinear_deriv_y_skew
    {xξ xη yξ yη xξη φ φx φy φξ φη dXξφ_η dXηφ_ξ : ℝ}
    (hJ : xξ * yη - yξ * xη ≠ 0)
    (hφξ : φξ = φx * xξ + φy * yξ)
    (hφη : φη = φx * xη + φy * yη)
    (hprod1 : dXξφ_η = xξη * φ + xξ * φη)
    (hprod2 : dXηφ_ξ = xξη * φ + xη * φξ) :
    φy = (1 / 2 : ℝ) * (xξ * yη - yξ * xη)⁻¹ *
      (dXξφ_η + xξ * φη - dXηφ_ξ - xη * φξ) := by
  have hnum : dXξφ_η + xξ * φη - dXηφ_ξ - xη * φξ = 2 * (xξ * yη - yξ * xη) * φy := by
    rw [hprod1, hprod2, hφξ, hφη]; ring
  rw [hnum]; field_simp [hJ]

private noncomputable def partialDir (v : ℝ × ℝ) (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p v

private lemma partialDir_mul_eq (v : ℝ × ℝ) {f g : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDir v (fun q ↦ f q * g q) p = partialDir v f p * g p + f p * partialDir v g p := by
  have hfg : fderiv ℝ (fun q ↦ f q * g q) p = f p • fderiv ℝ g p + g p • fderiv ℝ f p :=
    (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  rw [partialDir, hfg]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  change f p * partialDir v g p + g p * partialDir v f p = _
  ring

private lemma partialDir_comp_eq {x y φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : DifferentiableAt ℝ x p) (hy : DifferentiableAt ℝ y p)
    (hφ : DifferentiableAt ℝ φ (x p, y p)) (v : ℝ × ℝ) :
    fderiv ℝ (fun q ↦ φ (x q, y q)) p v =
      fderiv ℝ φ (x p, y p) (1, 0) * fderiv ℝ x p v +
        fderiv ℝ φ (x p, y p) (0, 1) * fderiv ℝ y p v := by
  let T : ℝ × ℝ → ℝ × ℝ := fun q ↦ (x q, y q)
  have hcomp : HasFDerivAt (fun q ↦ φ (T q))
      ((fderiv ℝ φ (T p)).comp ((fderiv ℝ x p).prod (fderiv ℝ y p))) p :=
    hφ.hasFDerivAt.comp p (hx.hasFDerivAt.prodMk hy.hasFDerivAt)
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply]
  have hv : (fderiv ℝ x p v, fderiv ℝ y p v) =
      fderiv ℝ x p v • (1, (0 : ℝ)) + fderiv ℝ y p v • ((0 : ℝ), 1) := by ext <;> simp
  conv_lhs => rw [hv, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  simp only [T]
  ring

private lemma partialDir_comm {f : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hf : ContDiffAt ℝ 2 f p) :
    partialDir (1, 0) (partialDir (0, 1) f) p = partialDir (0, 1) (partialDir (1, 0) f) p := by
  have hf1 : DifferentiableAt ℝ (fderiv ℝ f) p :=
    (hf.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have h1 : partialDir (1, 0) (partialDir (0, 1) f) p = fderiv ℝ (fderiv ℝ f) p (1, 0) (0, 1) := by
    rw [partialDir]
    change fderiv ℝ (fun q ↦ fderiv ℝ f q (0, 1)) p (1, 0) = _
    rw [(hf1.hasFDerivAt.clm_apply (hasFDerivAt_const (0, (1 : ℝ)) p)).fderiv]; simp
  have h2 : partialDir (0, 1) (partialDir (1, 0) f) p = fderiv ℝ (fderiv ℝ f) p (0, 1) (1, 0) := by
    rw [partialDir]
    change fderiv ℝ (fun q ↦ fderiv ℝ f q (1, 0)) p (0, 1) = _
    rw [(hf1.hasFDerivAt.clm_apply (hasFDerivAt_const ((1 : ℝ), 0) p)).fderiv]; simp
  rw [h1, h2]
  exact (hf.isSymmSndFDerivAt (by norm_num)).eq (1, 0) (0, 1)

/-- **Continuous skew-symmetric curvilinear `x`-derivative identity**: for a `C^2` coordinate map
`T(ξ, η) = (x(ξ, η), y(ξ, η))` with nonvanishing Jacobian determinant `J = x_ξ y_η - y_ξ x_η ≠ 0`
at `p = (ξ, η)` and any function `φ : ℝ × ℝ → ℝ` differentiable at `(x(p), y(p))`,
`φ_x = (1 / 2) J⁻¹ ((y_η φ)_ξ + y_η φ_ξ - (y_ξ φ)_η - y_ξ φ_η)`. -/
theorem curvilinear_deriv_x_skew_contDiff {x y φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : ContDiffAt ℝ 1 x p) (hy : ContDiffAt ℝ 2 y p)
    (hφ : DifferentiableAt ℝ φ (x p, y p))
    (hJ : fderiv ℝ x p (1, 0) * fderiv ℝ y p (0, 1) -
      fderiv ℝ y p (1, 0) * fderiv ℝ x p (0, 1) ≠ 0) :
    let φhat := fun q ↦ φ (x q, y q)
    let yξ := fun q ↦ fderiv ℝ y q (1, 0)
    let yη := fun q ↦ fderiv ℝ y q (0, 1)
    let J := fderiv ℝ x p (1, 0) * fderiv ℝ y p (0, 1) -
      fderiv ℝ y p (1, 0) * fderiv ℝ x p (0, 1)
    fderiv ℝ φ (x p, y p) (1, 0) =
      (1 / 2 : ℝ) * J⁻¹ *
        (fderiv ℝ (fun q ↦ yη q * φhat q) p (1, 0) + yη p * fderiv ℝ φhat p (1, 0) -
          fderiv ℝ (fun q ↦ yξ q * φhat q) p (0, 1) - yξ p * fderiv ℝ φhat p (0, 1)) := by
  intro φhat yξ yη J
  have hx1 : DifferentiableAt ℝ x p := hx.differentiableAt one_ne_zero
  have hy1 : DifferentiableAt ℝ y p := hy.differentiableAt (by norm_num)
  have hyf : DifferentiableAt ℝ (fderiv ℝ y) p :=
    (hy.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hyξ : DifferentiableAt ℝ yξ p := by
    simpa [yξ] using hyf.clm_apply (differentiableAt_const (1, (0 : ℝ)))
  have hyη : DifferentiableAt ℝ yη p := by
    simpa [yη] using hyf.clm_apply (differentiableAt_const ((0 : ℝ), 1))
  have hφhat : DifferentiableAt ℝ φhat p := hφ.comp p (hx1.prodMk hy1)
  have hprod1 : fderiv ℝ (fun q ↦ yη q * φhat q) p (1, 0) =
      partialDir (1, 0) yη p * φhat p + yη p * fderiv ℝ φhat p (1, 0) :=
    partialDir_mul_eq (1, 0) hyη hφhat
  have hprod2 : fderiv ℝ (fun q ↦ yξ q * φhat q) p (0, 1) =
      partialDir (0, 1) yξ p * φhat p + yξ p * fderiv ℝ φhat p (0, 1) :=
    partialDir_mul_eq (0, 1) hyξ hφhat
  have hschwarz : partialDir (1, 0) yη p = partialDir (0, 1) yξ p := partialDir_comm hy
  rw [hschwarz] at hprod1
  exact curvilinear_deriv_x_skew hJ
    (partialDir_comp_eq hx1 hy1 hφ (1, 0)) (partialDir_comp_eq hx1 hy1 hφ (0, 1)) hprod1 hprod2

/-- **Continuous skew-symmetric curvilinear `y`-derivative identity**: for a `C^2` coordinate map
`T(ξ, η) = (x(ξ, η), y(ξ, η))` with nonvanishing Jacobian determinant `J = x_ξ y_η - y_ξ x_η ≠ 0`
at `p = (ξ, η)` and any function `φ : ℝ × ℝ → ℝ` differentiable at `(x(p), y(p))`,
`φ_y = (1 / 2) J⁻¹ ((x_ξ φ)_η + x_ξ φ_η - (x_η φ)_ξ - x_η φ_ξ)`. -/
theorem curvilinear_deriv_y_skew_contDiff {x y φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hx : ContDiffAt ℝ 2 x p) (hy : ContDiffAt ℝ 1 y p)
    (hφ : DifferentiableAt ℝ φ (x p, y p))
    (hJ : fderiv ℝ x p (1, 0) * fderiv ℝ y p (0, 1) -
      fderiv ℝ y p (1, 0) * fderiv ℝ x p (0, 1) ≠ 0) :
    let φhat := fun q ↦ φ (x q, y q)
    let xξ := fun q ↦ fderiv ℝ x q (1, 0)
    let xη := fun q ↦ fderiv ℝ x q (0, 1)
    let J := fderiv ℝ x p (1, 0) * fderiv ℝ y p (0, 1) -
      fderiv ℝ y p (1, 0) * fderiv ℝ x p (0, 1)
    fderiv ℝ φ (x p, y p) (0, 1) =
      (1 / 2 : ℝ) * J⁻¹ *
        (fderiv ℝ (fun q ↦ xξ q * φhat q) p (0, 1) + xξ p * fderiv ℝ φhat p (0, 1) -
          fderiv ℝ (fun q ↦ xη q * φhat q) p (1, 0) - xη p * fderiv ℝ φhat p (1, 0)) := by
  intro φhat xξ xη J
  have hx1 : DifferentiableAt ℝ x p := hx.differentiableAt (by norm_num)
  have hy1 : DifferentiableAt ℝ y p := hy.differentiableAt one_ne_zero
  have hxf : DifferentiableAt ℝ (fderiv ℝ x) p :=
    (hx.fderiv_right (by norm_num)).differentiableAt one_ne_zero
  have hxξ : DifferentiableAt ℝ xξ p := by
    simpa [xξ] using hxf.clm_apply (differentiableAt_const (1, (0 : ℝ)))
  have hxη : DifferentiableAt ℝ xη p := by
    simpa [xη] using hxf.clm_apply (differentiableAt_const ((0 : ℝ), 1))
  have hφhat : DifferentiableAt ℝ φhat p := hφ.comp p (hx1.prodMk hy1)
  have hprod1 : fderiv ℝ (fun q ↦ xξ q * φhat q) p (0, 1) =
      partialDir (0, 1) xξ p * φhat p + xξ p * fderiv ℝ φhat p (0, 1) :=
    partialDir_mul_eq (0, 1) hxξ hφhat
  have hprod2 : fderiv ℝ (fun q ↦ xη q * φhat q) p (1, 0) =
      partialDir (1, 0) xη p * φhat p + xη p * fderiv ℝ φhat p (1, 0) :=
    partialDir_mul_eq (1, 0) hxη hφhat
  have hschwarz : partialDir (0, 1) xξ p = partialDir (1, 0) xη p := (partialDir_comm hx).symm
  rw [hschwarz] at hprod1
  exact curvilinear_deriv_y_skew hJ
    (partialDir_comp_eq hx1 hy1 hφ (1, 0)) (partialDir_comp_eq hx1 hy1 hφ (0, 1)) hprod1 hprod2

end ContinuousCurvilinear

/-! ### 2. Encapsulated Curvilinear Generalized SBP Operators -/

section CurvilinearStiffness

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

/-- Naive skew-symmetric curvilinear `x`-stiffness matrix
`\tilde{Q}_x = (1 / 2) (Q_ξ diag(Y_η) + diag(Y_η) Q_ξ - Q_η diag(Y_ξ) - diag(Y_ξ) Q_η)`. -/
@[expose] noncomputable def naiveCurviStiffnessX (Qξ Qη : Matrix ι ι ℝ) (Yη Yξ : ι → ℝ) :
    Matrix ι ι ℝ :=
  (1 / 2 : ℝ) •
    (Qξ * Matrix.diagonal Yη + Matrix.diagonal Yη * Qξ -
      Qη * Matrix.diagonal Yξ - Matrix.diagonal Yξ * Qη)

theorem naiveCurviStiffnessX_def (Qξ Qη : Matrix ι ι ℝ) (Yη Yξ : ι → ℝ) :
    naiveCurviStiffnessX Qξ Qη Yη Yξ =
      (1 / 2 : ℝ) •
        (Qξ * Matrix.diagonal Yη + Matrix.diagonal Yη * Qξ -
          Qη * Matrix.diagonal Yξ - Matrix.diagonal Yξ * Qη) := rfl

@[simp, grind =]
theorem naiveCurviStiffnessX_apply (Qξ Qη : Matrix ι ι ℝ) (Yη Yξ : ι → ℝ) (i j : ι) :
    naiveCurviStiffnessX Qξ Qη Yη Yξ i j =
      (1 / 2 : ℝ) * (Qξ i j * Yη j + Yη i * Qξ i j - Qη i j * Yξ j - Yξ i * Qη i j) := by
  simp [naiveCurviStiffnessX_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Naive skew-symmetric curvilinear `y`-stiffness matrix
`\tilde{Q}_y = (1 / 2) (Q_η diag(X_ξ) + diag(X_ξ) Q_η - Q_ξ diag(X_η) - diag(X_η) Q_ξ)`. -/
@[expose] noncomputable def naiveCurviStiffnessY (Qξ Qη : Matrix ι ι ℝ) (Xξ Xη : ι → ℝ) :
    Matrix ι ι ℝ :=
  (1 / 2 : ℝ) •
    (Qη * Matrix.diagonal Xξ + Matrix.diagonal Xξ * Qη -
      Qξ * Matrix.diagonal Xη - Matrix.diagonal Xη * Qξ)

theorem naiveCurviStiffnessY_def (Qξ Qη : Matrix ι ι ℝ) (Xξ Xη : ι → ℝ) :
    naiveCurviStiffnessY Qξ Qη Xξ Xη =
      (1 / 2 : ℝ) •
        (Qη * Matrix.diagonal Xξ + Matrix.diagonal Xξ * Qη -
          Qξ * Matrix.diagonal Xη - Matrix.diagonal Xη * Qξ) := rfl

@[simp, grind =]
theorem naiveCurviStiffnessY_apply (Qξ Qη : Matrix ι ι ℝ) (Xξ Xη : ι → ℝ) (i j : ι) :
    naiveCurviStiffnessY Qξ Qη Xξ Xη i j =
      (1 / 2 : ℝ) * (Qη i j * Xξ j + Xξ i * Qη i j - Qξ i j * Xη j - Xη i * Qξ i j) := by
  simp [naiveCurviStiffnessY_def, Matrix.mul_diagonal, Matrix.diagonal_mul]

/-- Penalty-corrected encapsulated curvilinear `x`-stiffness matrix defined via
`varCoeffStiffness`. -/
@[expose] noncomputable def curviStiffnessX (Qξ Qη : Matrix ι ι ℝ) (E : Matrix σ ι ℝ)
    (pHat nξ nη : σ → ℝ) (Yη Yξ : ι → ℝ) (yη yξ : σ → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) •
    (varCoeffStiffness Qξ E pHat nξ Yη 1 yη 1 +
      varCoeffStiffness Qξ E pHat nξ 1 Yη 1 yη -
      varCoeffStiffness Qη E pHat nη Yξ 1 yξ 1 -
      varCoeffStiffness Qη E pHat nη 1 Yξ 1 yξ)

theorem curviStiffnessX_def (Qξ Qη : Matrix ι ι ℝ) (E : Matrix σ ι ℝ)
    (pHat nξ nη : σ → ℝ) (Yη Yξ : ι → ℝ) (yη yξ : σ → ℝ) :
    curviStiffnessX Qξ Qη E pHat nξ nη Yη Yξ yη yξ =
      (1 / 2 : ℝ) •
        (varCoeffStiffness Qξ E pHat nξ Yη 1 yη 1 +
          varCoeffStiffness Qξ E pHat nξ 1 Yη 1 yη -
          varCoeffStiffness Qη E pHat nη Yξ 1 yξ 1 -
          varCoeffStiffness Qη E pHat nη 1 Yξ 1 yξ) := rfl

/-- Penalty-corrected encapsulated curvilinear `y`-stiffness matrix defined via
`varCoeffStiffness`. -/
@[expose] noncomputable def curviStiffnessY (Qξ Qη : Matrix ι ι ℝ) (E : Matrix σ ι ℝ)
    (pHat nξ nη : σ → ℝ) (Xξ Xη : ι → ℝ) (xξ xη : σ → ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) •
    (varCoeffStiffness Qη E pHat nη Xξ 1 xξ 1 +
      varCoeffStiffness Qη E pHat nη 1 Xξ 1 xξ -
      varCoeffStiffness Qξ E pHat nξ Xη 1 xη 1 -
      varCoeffStiffness Qξ E pHat nξ 1 Xη 1 xη)

theorem curviStiffnessY_def (Qξ Qη : Matrix ι ι ℝ) (E : Matrix σ ι ℝ)
    (pHat nξ nη : σ → ℝ) (Xξ Xη : ι → ℝ) (xξ xη : σ → ℝ) :
    curviStiffnessY Qξ Qη E pHat nξ nη Xξ Xη xξ xη =
      (1 / 2 : ℝ) •
        (varCoeffStiffness Qη E pHat nη Xξ 1 xξ 1 +
          varCoeffStiffness Qη E pHat nη 1 Xξ 1 xξ -
          varCoeffStiffness Qξ E pHat nξ Xη 1 xη 1 -
          varCoeffStiffness Qξ E pHat nξ 1 Xη 1 xη) := rfl

/-- Explicit boundary-penalty form of `curviStiffnessX` as `naiveCurviStiffnessX` plus the
surface metric-commutation correction. -/
theorem curviStiffnessX_eq_naive_add (Qξ Qη : Matrix ι ι ℝ) (E : Matrix σ ι ℝ)
    (pHat nξ nη : σ → ℝ) (Yη Yξ : ι → ℝ) (yη yξ : σ → ℝ) :
    curviStiffnessX Qξ Qη E pHat nξ nη Yη Yξ yη yξ =
      naiveCurviStiffnessX Qξ Qη Yη Yξ +
        (1 / 2 : ℝ) •
          (Eᵀ * Matrix.diagonal pHat *
            (Matrix.diagonal nξ * (Matrix.diagonal yη * E - E * Matrix.diagonal Yη) -
              Matrix.diagonal nη * (Matrix.diagonal yξ * E - E * Matrix.diagonal Yξ))) := by
  rw [curviStiffnessX_def, naiveCurviStiffnessX_def,
    varCoeffStiffness_one_right, varCoeffStiffness_one_left,
    varCoeffStiffness_one_right, varCoeffStiffness_one_left, ← smul_add]
  congr 1
  rw [Matrix.mul_sub (Eᵀ * Matrix.diagonal pHat), ← Matrix.mul_assoc (Eᵀ * Matrix.diagonal pHat),
    ← Matrix.mul_assoc (Eᵀ * Matrix.diagonal pHat)]
  abel

/-- Explicit boundary-penalty form of `curviStiffnessY` as `naiveCurviStiffnessY` plus the
surface metric-commutation correction. -/
theorem curviStiffnessY_eq_naive_add (Qξ Qη : Matrix ι ι ℝ) (E : Matrix σ ι ℝ)
    (pHat nξ nη : σ → ℝ) (Xξ Xη : ι → ℝ) (xξ xη : σ → ℝ) :
    curviStiffnessY Qξ Qη E pHat nξ nη Xξ Xη xξ xη =
      naiveCurviStiffnessY Qξ Qη Xξ Xη +
        (1 / 2 : ℝ) •
          (Eᵀ * Matrix.diagonal pHat *
            (Matrix.diagonal nη * (Matrix.diagonal xξ * E - E * Matrix.diagonal Xξ) -
              Matrix.diagonal nξ * (Matrix.diagonal xη * E - E * Matrix.diagonal Xη))) := by
  rw [curviStiffnessY_def, naiveCurviStiffnessY_def,
    varCoeffStiffness_one_right, varCoeffStiffness_one_left,
    varCoeffStiffness_one_right, varCoeffStiffness_one_left, ← smul_add]
  congr 1
  rw [Matrix.mul_sub (Eᵀ * Matrix.diagonal pHat), ← Matrix.mul_assoc (Eᵀ * Matrix.diagonal pHat),
    ← Matrix.mul_assoc (Eᵀ * Matrix.diagonal pHat)]
  abel

end CurvilinearStiffness

section CurvilinearMetrics

variable {ι σ : Type*}

/-- Physical-domain volume quadrature weights `P = diag(J) * \hat{P}`. -/
@[expose] def curviVolWeights (J pHatV : ι → ℝ) : ι → ℝ := fun i ↦ J i * pHatV i

@[simp, grind =]
theorem curviVolWeights_apply (J pHatV : ι → ℝ) (i : ι) :
    curviVolWeights J pHatV i = J i * pHatV i := rfl

/-- Physical-domain surface quadrature weights `P_S = diag(j) * \hat{P}_S`. -/
@[expose] def curviSurfWeights (j pHatS : σ → ℝ) : σ → ℝ := fun s ↦ j s * pHatS s

@[simp, grind =]
theorem curviSurfWeights_apply (j pHatS : σ → ℝ) (s : σ) :
    curviSurfWeights j pHatS s = j s * pHatS s := rfl

/-- Surface stretching factor `j` between `∂[0, 1]^2` and `∂Ω` on the four boundary faces:
`√(x_η^2 + y_η^2)` on East and West (`ξ = 1, 0`), and `√(x_ξ^2 + y_ξ^2)` on North and South
(`η = 1, 0`). -/
@[expose] noncomputable def curviFaceStretch {ιξ ιη : Type*}
    (xξ xη yξ yη : TensorFace ιξ ιη → ℝ) : TensorFace ιξ ιη → ℝ
  | s@(.east _) => Real.sqrt (xη s ^ 2 + yη s ^ 2)
  | s@(.west _) => Real.sqrt (xη s ^ 2 + yη s ^ 2)
  | s@(.north _) => Real.sqrt (xξ s ^ 2 + yξ s ^ 2)
  | s@(.south _) => Real.sqrt (xξ s ^ 2 + yξ s ^ 2)

@[simp, grind =]
theorem curviFaceStretch_east {ιξ ιη : Type*}
    (xξ xη yξ yη : TensorFace ιξ ιη → ℝ) (k : ιη) :
    curviFaceStretch xξ xη yξ yη (.east k) =
      Real.sqrt (xη (.east k) ^ 2 + yη (.east k) ^ 2) := rfl

@[simp, grind =]
theorem curviFaceStretch_west {ιξ ιη : Type*}
    (xξ xη yξ yη : TensorFace ιξ ιη → ℝ) (k : ιη) :
    curviFaceStretch xξ xη yξ yη (.west k) =
      Real.sqrt (xη (.west k) ^ 2 + yη (.west k) ^ 2) := rfl

@[simp, grind =]
theorem curviFaceStretch_north {ιξ ιη : Type*}
    (xξ xη yξ yη : TensorFace ιξ ιη → ℝ) (i : ιξ) :
    curviFaceStretch xξ xη yξ yη (.north i) =
      Real.sqrt (xξ (.north i) ^ 2 + yξ (.north i) ^ 2) := rfl

@[simp, grind =]
theorem curviFaceStretch_south {ιξ ιη : Type*}
    (xξ xη yξ yη : TensorFace ιξ ιη → ℝ) (i : ιξ) :
    curviFaceStretch xξ xη yξ yη (.south i) =
      Real.sqrt (xξ (.south i) ^ 2 + yξ (.south i) ^ 2) := rfl

/-- Physical outward unit normal `x`-component `n_x = j⁻¹ (n_ξ y_η - n_η y_ξ)`. -/
@[expose] noncomputable def curviNormalX (j nξ nη yη yξ : σ → ℝ) : σ → ℝ :=
  fun s ↦ (j s)⁻¹ * (nξ s * yη s - nη s * yξ s)

@[simp, grind =]
theorem curviNormalX_apply (j nξ nη yη yξ : σ → ℝ) (s : σ) :
    curviNormalX j nξ nη yη yξ s = (j s)⁻¹ * (nξ s * yη s - nη s * yξ s) := rfl

/-- Physical outward unit normal `y`-component `n_y = j⁻¹ (n_η x_ξ - n_ξ x_η)`. -/
@[expose] noncomputable def curviNormalY (j nξ nη xξ xη : σ → ℝ) : σ → ℝ :=
  fun s ↦ (j s)⁻¹ * (nη s * xξ s - nξ s * xη s)

@[simp, grind =]
theorem curviNormalY_apply (j nξ nη xξ xη : σ → ℝ) (s : σ) :
    curviNormalY j nξ nη xξ xη s = (j s)⁻¹ * (nη s * xξ s - nξ s * xη s) := rfl

private lemma unit_norm_of_sq {j a b : ℝ} (hj : j ≠ 0) (hsq : j ^ 2 = a ^ 2 + b ^ 2) :
    (j⁻¹ * a) ^ 2 + (j⁻¹ * b) ^ 2 = 1 := by
  calc
    (j⁻¹ * a) ^ 2 + (j⁻¹ * b) ^ 2 = (a ^ 2 + b ^ 2) * (j ^ 2)⁻¹ := by ring
    _ = j ^ 2 * (j ^ 2)⁻¹ := by rw [hsq]
    _ = 1 := mul_inv_cancel₀ (pow_ne_zero 2 hj)

/-- **Unit-normal normalization on physical boundaries**: when `j = curviFaceStretch xξ xη yξ yη`
is nonzero at boundary node `s`, the physical outward normal `(n_x, n_y)` has Euclidean unit norm
`n_x(s)^2 + n_y(s)^2 = 1`. -/
theorem curviNormalX_sq_add_curviNormalY_sq_eq_one {ιξ ιη : Type*}
    (xξ xη yξ yη : TensorFace ιξ ιη → ℝ) (s : TensorFace ιξ ιη)
    (hj : curviFaceStretch xξ xη yξ yη s ≠ 0) :
    (curviNormalX (curviFaceStretch xξ xη yξ yη)
        tensorNormalXi tensorNormalEta yη yξ s) ^ 2 +
      (curviNormalY (curviFaceStretch xξ xη yξ yη)
        tensorNormalXi tensorNormalEta xξ xη s) ^ 2 = 1 := by
  cases s with
  | east k =>
    simpa [curviNormalX_apply, curviNormalY_apply] using
      unit_norm_of_sq hj (by rw [curviFaceStretch_east, Real.sq_sqrt (by positivity)]; ring)
  | west k =>
    simpa [curviNormalX_apply, curviNormalY_apply] using
      unit_norm_of_sq hj (by rw [curviFaceStretch_west, Real.sq_sqrt (by positivity)]; ring)
  | north i =>
    simpa [curviNormalX_apply, curviNormalY_apply] using
      unit_norm_of_sq hj (by rw [curviFaceStretch_north, Real.sq_sqrt (by positivity)]; ring)
  | south i =>
    simpa [curviNormalX_apply, curviNormalY_apply] using
      unit_norm_of_sq hj (by rw [curviFaceStretch_south, Real.sq_sqrt (by positivity)]; ring)

end CurvilinearMetrics

/-! ### 3. Physical-Domain Curvilinear SBP and Consistency Theorems -/

section CurvilinearTheorems

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]

private lemma curviStiffness_sbp_aux {QA QB : Matrix ι ι ℝ} {E : Matrix σ ι ℝ}
    {pHat nA nB : σ → ℝ}
    (hA : IsGeneralizedSBP QA E pHat nA) (hB : IsGeneralizedSBP QB E pHat nB)
    (CA CB : ι → ℝ) (cA cB : σ → ℝ) :
    let Q := (1 / 2 : ℝ) •
      (varCoeffStiffness QA E pHat nA CA 1 cA 1 +
        varCoeffStiffness QA E pHat nA 1 CA 1 cA -
        varCoeffStiffness QB E pHat nB CB 1 cB 1 -
        varCoeffStiffness QB E pHat nB 1 CB 1 cB)
    Q + Qᵀ = Eᵀ * Matrix.diagonal (fun s ↦ pHat s * (nA s * cA s - nB s * cB s)) * E := by
  intro Q
  have h1 := varCoeffStiffness_sbp hA CA 1 cA 1
  have h2 := varCoeffStiffness_sbp hA 1 CA 1 cA
  have h3 := varCoeffStiffness_sbp hB CB 1 cB 1
  have h4 := varCoeffStiffness_sbp hB 1 CB 1 cB
  have hdiag1 : Matrix.diagonal (1 : σ → ℝ) = 1 := Matrix.diagonal_one
  have hdiag : ∀ (n c : σ → ℝ),
      (Matrix.diagonal (1 : σ → ℝ) * E)ᵀ * Matrix.diagonal pHat * Matrix.diagonal n *
          (Matrix.diagonal c * E) =
        Eᵀ * Matrix.diagonal (fun s ↦ pHat s * (n s * c s)) * E := fun n c ↦ by
    rw [hdiag1, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (Matrix.diagonal pHat), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2; ext s; ring
  have hdiag' : ∀ (n c : σ → ℝ),
      (Matrix.diagonal c * E)ᵀ * Matrix.diagonal pHat * Matrix.diagonal n *
          (Matrix.diagonal (1 : σ → ℝ) * E) =
        Eᵀ * Matrix.diagonal (fun s ↦ pHat s * (n s * c s)) * E := fun n c ↦ by
    rw [hdiag1, Matrix.one_mul, Matrix.transpose_mul, Matrix.diagonal_transpose]
    simp only [Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc (Matrix.diagonal c), Matrix.diagonal_mul_diagonal,
      ← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal]
    congr 2; ext s; ring
  rw [hdiag nA cA] at h1; rw [hdiag' nA cA] at h2
  rw [hdiag nB cB] at h3; rw [hdiag' nB cB] at h4
  have hsub :
      Eᵀ * Matrix.diagonal (fun s ↦ pHat s * (nA s * cA s)) * E -
          Eᵀ * Matrix.diagonal (fun s ↦ pHat s * (nB s * cB s)) * E =
        Eᵀ * Matrix.diagonal (fun s ↦ pHat s * (nA s * cA s - nB s * cB s)) * E := by
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2; ext s t; by_cases hst : s = t <;> simp [Matrix.diagonal, hst]; ring
  have hsum :
      (varCoeffStiffness QA E pHat nA CA 1 cA 1 + varCoeffStiffness QA E pHat nA 1 CA 1 cA -
          varCoeffStiffness QB E pHat nB CB 1 cB 1 - varCoeffStiffness QB E pHat nB 1 CB 1 cB) +
        (varCoeffStiffness QA E pHat nA CA 1 cA 1 + varCoeffStiffness QA E pHat nA 1 CA 1 cA -
          varCoeffStiffness QB E pHat nB CB 1 cB 1 - varCoeffStiffness QB E pHat nB 1 CB 1 cB)ᵀ =
      (2 : ℝ) •
        (Eᵀ * Matrix.diagonal (fun s ↦ pHat s * (nA s * cA s - nB s * cB s)) * E) := by
    have hrearr :
        (varCoeffStiffness QA E pHat nA CA 1 cA 1 + varCoeffStiffness QA E pHat nA 1 CA 1 cA -
            varCoeffStiffness QB E pHat nB CB 1 cB 1 - varCoeffStiffness QB E pHat nB 1 CB 1 cB) +
          (varCoeffStiffness QA E pHat nA CA 1 cA 1 + varCoeffStiffness QA E pHat nA 1 CA 1 cA -
            varCoeffStiffness QB E pHat nB CB 1 cB 1 -
            varCoeffStiffness QB E pHat nB 1 CB 1 cB)ᵀ =
        (varCoeffStiffness QA E pHat nA CA 1 cA 1 + (varCoeffStiffness QA E pHat nA 1 CA 1 cA)ᵀ) +
          (varCoeffStiffness QA E pHat nA 1 CA 1 cA + (varCoeffStiffness QA E pHat nA CA 1 cA 1)ᵀ) -
          (varCoeffStiffness QB E pHat nB CB 1 cB 1 + (varCoeffStiffness QB E pHat nB 1 CB 1 cB)ᵀ) -
          (varCoeffStiffness QB E pHat nB 1 CB 1 cB +
            (varCoeffStiffness QB E pHat nB CB 1 cB 1)ᵀ) := by
      simp only [Matrix.transpose_add, Matrix.transpose_sub]; abel
    rw [hrearr, h1, h2, h3, h4, ← hsub, two_smul]; abel
  dsimp only [Q]
  rw [Matrix.transpose_smul, ← smul_add, hsum, smul_smul]; norm_num

/-- **Encapsulated curvilinear generalized SBP property (`x`-derivative)**. -/
theorem curviStiffnessX_sbp {Qξ Qη : Matrix ι ι ℝ} {E : Matrix σ ι ℝ}
    {pHat nξ nη : σ → ℝ}
    (hξ : IsGeneralizedSBP Qξ E pHat nξ) (hη : IsGeneralizedSBP Qη E pHat nη)
    {j : σ → ℝ} (hj : ∀ s, j s ≠ 0)
    (Yη Yξ : ι → ℝ) (yη yξ : σ → ℝ) :
    IsGeneralizedSBP (curviStiffnessX Qξ Qη E pHat nξ nη Yη Yξ yη yξ) E
      (curviSurfWeights j pHat) (curviNormalX j nξ nη yη yξ) := by
  rw [isGeneralizedSBP_iff, curviStiffnessX_def, curviStiffness_sbp_aux hξ hη Yη Yξ yη yξ,
    Matrix.mul_assoc Eᵀ (Matrix.diagonal (curviSurfWeights j pHat)), Matrix.diagonal_mul_diagonal]
  have hfun : (fun s ↦ pHat s * (nξ s * yη s - nη s * yξ s)) =
      (fun s ↦ curviSurfWeights j pHat s * curviNormalX j nξ nη yη yξ s) := by
    funext s; simp only [curviSurfWeights_apply, curviNormalX_apply]
    have hjs := hj s; field_simp [hjs]
  rw [hfun]

/-- **Encapsulated curvilinear generalized SBP property (`y`-derivative)**. -/
theorem curviStiffnessY_sbp {Qξ Qη : Matrix ι ι ℝ} {E : Matrix σ ι ℝ}
    {pHat nξ nη : σ → ℝ}
    (hξ : IsGeneralizedSBP Qξ E pHat nξ) (hη : IsGeneralizedSBP Qη E pHat nη)
    {j : σ → ℝ} (hj : ∀ s, j s ≠ 0)
    (Xξ Xη : ι → ℝ) (xξ xη : σ → ℝ) :
    IsGeneralizedSBP (curviStiffnessY Qξ Qη E pHat nξ nη Xξ Xη xξ xη) E
      (curviSurfWeights j pHat) (curviNormalY j nξ nη xξ xη) := by
  rw [isGeneralizedSBP_iff, curviStiffnessY_def, curviStiffness_sbp_aux hη hξ Xξ Xη xξ xη,
    Matrix.mul_assoc Eᵀ (Matrix.diagonal (curviSurfWeights j pHat)), Matrix.diagonal_mul_diagonal]
  have hfun : (fun s ↦ pHat s * (nη s * xξ s - nξ s * xη s)) =
      (fun s ↦ curviSurfWeights j pHat s * curviNormalY j nξ nη xξ xη s) := by
    funext s; simp only [curviSurfWeights_apply, curviNormalY_apply]
    have hjs := hj s; field_simp [hjs]
  rw [hfun]

/-- Full diagonal-norm physical-domain generalized SBP property for `D_x = P⁻¹ Q_x`. -/
theorem curviDiff_isGeneralizedSBPOp_x {pHatV : ι → ℝ} {Qξ Qη : Matrix ι ι ℝ}
    {E : Matrix σ ι ℝ} {pHatS nξ nη : σ → ℝ}
    (hpV : ∀ i, 0 < pHatV i) (hpS : ∀ s, 0 < pHatS s)
    (hξ : IsGeneralizedSBP Qξ E pHatS nξ) (hη : IsGeneralizedSBP Qη E pHatS nη)
    {J : ι → ℝ} (hJ : ∀ i, 0 < J i) {j : σ → ℝ} (hj : ∀ s, 0 < j s)
    (Yη Yξ : ι → ℝ) (yη yξ : σ → ℝ) :
    IsGeneralizedSBPOp (curviVolWeights J pHatV)
      (Matrix.diagonal (fun i ↦ (curviVolWeights J pHatV i)⁻¹) *
        curviStiffnessX Qξ Qη E pHatS nξ nη Yη Yξ yη yξ)
      E (curviSurfWeights j pHatS) (curviNormalX j nξ nη yη yξ) :=
  isGeneralizedSBPOp_of_isGeneralizedSBP (fun i ↦ mul_pos (hJ i) (hpV i))
    (fun s ↦ mul_pos (hj s) (hpS s))
    (curviStiffnessX_sbp hξ hη (fun s ↦ (hj s).ne') Yη Yξ yη yξ)

/-- Full diagonal-norm physical-domain generalized SBP property for `D_y = P⁻¹ Q_y`. -/
theorem curviDiff_isGeneralizedSBPOp_y {pHatV : ι → ℝ} {Qξ Qη : Matrix ι ι ℝ}
    {E : Matrix σ ι ℝ} {pHatS nξ nη : σ → ℝ}
    (hpV : ∀ i, 0 < pHatV i) (hpS : ∀ s, 0 < pHatS s)
    (hξ : IsGeneralizedSBP Qξ E pHatS nξ) (hη : IsGeneralizedSBP Qη E pHatS nη)
    {J : ι → ℝ} (hJ : ∀ i, 0 < J i) {j : σ → ℝ} (hj : ∀ s, 0 < j s)
    (Xξ Xη : ι → ℝ) (xξ xη : σ → ℝ) :
    IsGeneralizedSBPOp (curviVolWeights J pHatV)
      (Matrix.diagonal (fun i ↦ (curviVolWeights J pHatV i)⁻¹) *
        curviStiffnessY Qξ Qη E pHatS nξ nη Xξ Xη xξ xη)
      E (curviSurfWeights j pHatS) (curviNormalY j nξ nη xξ xη) :=
  isGeneralizedSBPOp_of_isGeneralizedSBP (fun i ↦ mul_pos (hJ i) (hpV i))
    (fun s ↦ mul_pos (hj s) (hpS s))
    (curviStiffnessY_sbp hξ hη (fun s ↦ (hj s).ne') Xξ Xη xξ xη)

private lemma diag_mul_E_sub_E_mul_diag_mulVec_one (E : Matrix σ ι ℝ)
    (hE : E *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (V : ι → ℝ) :
    (Matrix.diagonal (E *ᵥ V) * E - E * Matrix.diagonal V) *ᵥ (fun _ ↦ 1) = 0 := by
  rw [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hE, ← Matrix.mulVec_mulVec]
  have h1 : Matrix.diagonal (E *ᵥ V) *ᵥ (fun _ ↦ 1) = E *ᵥ V := by
    ext s; simp [Matrix.mulVec_diagonal]
  have h2 : Matrix.diagonal V *ᵥ (fun _ ↦ 1) = V := by
    ext i; simp [Matrix.mulVec_diagonal]
  rw [h1, h2, sub_self]

private lemma curviStiffness_mulVec_one_aux {pHatV : ι → ℝ} {DA DB : Matrix ι ι ℝ}
    {E : Matrix σ ι ℝ} (pHatS nA nB : σ → ℝ) (Z : ι → ℝ)
    (hQA : (Matrix.diagonal pHatV * DA) *ᵥ (fun _ ↦ 1) = 0)
    (hQB : (Matrix.diagonal pHatV * DB) *ᵥ (fun _ ↦ 1) = 0)
    (hE : E *ᵥ (fun _ ↦ 1) = fun _ ↦ 1) (hcomm : DA * DB = DB * DA) :
    let QA := Matrix.diagonal pHatV * DA
    let QB := Matrix.diagonal pHatV * DB
    let ZB := DB *ᵥ Z
    let ZA := DA *ᵥ Z
    ((1 / 2 : ℝ) • (QA * Matrix.diagonal ZB + Matrix.diagonal ZB * QA -
        QB * Matrix.diagonal ZA - Matrix.diagonal ZA * QB) +
      (1 / 2 : ℝ) • (Eᵀ * Matrix.diagonal pHatS *
        (Matrix.diagonal nA * (Matrix.diagonal (E *ᵥ ZB) * E - E * Matrix.diagonal ZB) -
          Matrix.diagonal nB * (Matrix.diagonal (E *ᵥ ZA) * E - E * Matrix.diagonal ZA)))) *ᵥ
      (fun _ ↦ 1) = 0 := by
  intro QA QB ZB ZA
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec]
  have hpen : (Eᵀ * Matrix.diagonal pHatS *
      (Matrix.diagonal nA * (Matrix.diagonal (E *ᵥ ZB) * E - E * Matrix.diagonal ZB) -
        Matrix.diagonal nB * (Matrix.diagonal (E *ᵥ ZA) * E - E * Matrix.diagonal ZA))) *ᵥ
      (fun _ ↦ 1) = 0 := by
    rw [← Matrix.mulVec_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec (M := Matrix.diagonal nA),
      ← Matrix.mulVec_mulVec (M := Matrix.diagonal nB),
      diag_mul_E_sub_E_mul_diag_mulVec_one E hE ZB, diag_mul_E_sub_E_mul_diag_mulVec_one E hE ZA,
      Matrix.mulVec_zero, Matrix.mulVec_zero, sub_self, Matrix.mulVec_zero]
  have hdiag1 : ∀ v : ι → ℝ, Matrix.diagonal v *ᵥ (fun _ ↦ 1) = v := fun v ↦ by
    ext i; simp [Matrix.mulVec_diagonal]
  have hQA' : QA *ᵥ (fun _ ↦ 1) = 0 := hQA
  have hQB' : QB *ᵥ (fun _ ↦ 1) = 0 := hQB
  have hnaive : (QA * Matrix.diagonal ZB + Matrix.diagonal ZB * QA -
      QB * Matrix.diagonal ZA - Matrix.diagonal ZA * QB) *ᵥ (fun _ ↦ 1) = 0 := by
    simp only [Matrix.sub_mulVec, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, hdiag1, hQA', hQB',
      Matrix.mulVec_zero, add_zero, sub_zero]
    rw [show QA *ᵥ ZB = Matrix.diagonal pHatV *ᵥ ((DA * DB) *ᵥ Z) by
          simp only [QA, ZB, Matrix.mulVec_mulVec, Matrix.mul_assoc],
      show QB *ᵥ ZA = Matrix.diagonal pHatV *ᵥ ((DB * DA) *ᵥ Z) by
          simp only [QB, ZA, Matrix.mulVec_mulVec, Matrix.mul_assoc], hcomm, sub_self]
  rw [hnaive, hpen, smul_zero, add_zero]

/-- **Consistency of the curvilinear `x`-stiffness operator**: `Q_x *ᵥ 1 = 0`. -/
theorem curviStiffnessX_mulVec_one {pHatV : ι → ℝ} {Dξ Dη : Matrix ι ι ℝ}
    {E : Matrix σ ι ℝ} (pHatS nξ nη : σ → ℝ) (Y : ι → ℝ)
    (hQξ : (Matrix.diagonal pHatV * Dξ) *ᵥ (fun _ ↦ 1) = 0)
    (hQη : (Matrix.diagonal pHatV * Dη) *ᵥ (fun _ ↦ 1) = 0)
    (hE : E *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hcomm : Dξ * Dη = Dη * Dξ) :
    curviStiffnessX (Matrix.diagonal pHatV * Dξ) (Matrix.diagonal pHatV * Dη) E pHatS nξ nη
      (Dη *ᵥ Y) (Dξ *ᵥ Y) (E *ᵥ (Dη *ᵥ Y)) (E *ᵥ (Dξ *ᵥ Y)) *ᵥ (fun _ ↦ 1) = 0 := by
  rw [curviStiffnessX_eq_naive_add, naiveCurviStiffnessX_def]
  exact curviStiffness_mulVec_one_aux pHatS nξ nη Y hQξ hQη hE hcomm

/-- **Consistency of the curvilinear `y`-stiffness operator**: `Q_y *ᵥ 1 = 0`. -/
theorem curviStiffnessY_mulVec_one {pHatV : ι → ℝ} {Dξ Dη : Matrix ι ι ℝ}
    {E : Matrix σ ι ℝ} (pHatS nξ nη : σ → ℝ) (X : ι → ℝ)
    (hQξ : (Matrix.diagonal pHatV * Dξ) *ᵥ (fun _ ↦ 1) = 0)
    (hQη : (Matrix.diagonal pHatV * Dη) *ᵥ (fun _ ↦ 1) = 0)
    (hE : E *ᵥ (fun _ ↦ 1) = fun _ ↦ 1)
    (hcomm : Dξ * Dη = Dη * Dξ) :
    curviStiffnessY (Matrix.diagonal pHatV * Dξ) (Matrix.diagonal pHatV * Dη) E pHatS nξ nη
      (Dξ *ᵥ X) (Dη *ᵥ X) (E *ᵥ (Dξ *ᵥ X)) (E *ᵥ (Dη *ᵥ X)) *ᵥ (fun _ ↦ 1) = 0 := by
  rw [curviStiffnessY_eq_naive_add, naiveCurviStiffnessY_def]
  exact curviStiffness_mulVec_one_aux pHatS nη nξ X hQη hQξ hE hcomm.symm

end CurvilinearTheorems

/-! ### 4. Concrete Curvilinear 2D Gauss–Legendre Witnesses -/

section CurvilinearWitness

/-- **Joint intended-domain witness**: for any polynomial degrees `Nξ, Nη : ℕ`, any smooth
curvilinear coordinate vectors `X, Y` on the 2D Gauss–Legendre collocation grid on `[0, 1]^2`
with strictly positive volume Jacobian `J` and surface stretching `j`, the tensor-product
Gauss–Legendre reference operators induce physical-domain curvilinear generalized SBP operators
`Q_x`, `Q_y` that simultaneously satisfy `IsGeneralizedSBPOp` and constant consistency
`Q_x 1 = 0`, `Q_y 1 = 0`. -/
theorem curviGL_sbp_and_consistent_witness (Nξ Nη : ℕ)
    (X Y J : Fin (Nξ + 1) × Fin (Nη + 1) → ℝ)
    (j : TensorFace (Fin (Nξ + 1)) (Fin (Nη + 1)) → ℝ)
    (hJ : ∀ p, 0 < J p) (hj : ∀ s, 0 < j s) :
    let pξ := (Quadrature.gaussLegendreUnitRule Nξ).weights
    let pη := (Quadrature.gaussLegendreUnitRule Nη).weights
    let Dξ1 := DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLegendreUnitNodes Nξ)
    let Dη1 := DiscontinuousGalerkin.diffMatrix1D (Quadrature.gaussLegendreUnitNodes Nη)
    let eξ0 := lagrangeBoundaryProj (Quadrature.gaussLegendreUnitNodes Nξ) 0
    let eξ1 := lagrangeBoundaryProj (Quadrature.gaussLegendreUnitNodes Nξ) 1
    let eη0 := lagrangeBoundaryProj (Quadrature.gaussLegendreUnitNodes Nη) 0
    let eη1 := lagrangeBoundaryProj (Quadrature.gaussLegendreUnitNodes Nη) 1
    let pHatV := tensorVolWeights pξ pη
    let pHatS := tensorSurfWeights pξ pη
    let E := tensorBoundaryProj eξ0 eξ1 eη0 eη1
    let Dξ := tensorDiffXi (ιη := Fin (Nη + 1)) Dξ1
    let Dη := tensorDiffEta (ιξ := Fin (Nξ + 1)) Dη1
    let Qξ := Matrix.diagonal pHatV * Dξ
    let Qη := Matrix.diagonal pHatV * Dη
    let Qx := curviStiffnessX Qξ Qη E pHatS tensorNormalXi tensorNormalEta
      (Dη *ᵥ Y) (Dξ *ᵥ Y) (E *ᵥ (Dη *ᵥ Y)) (E *ᵥ (Dξ *ᵥ Y))
    let Qy := curviStiffnessY Qξ Qη E pHatS tensorNormalXi tensorNormalEta
      (Dξ *ᵥ X) (Dη *ᵥ X) (E *ᵥ (Dξ *ᵥ X)) (E *ᵥ (Dη *ᵥ X))
    IsGeneralizedSBPOp (curviVolWeights J pHatV)
        (Matrix.diagonal (fun p ↦ (curviVolWeights J pHatV p)⁻¹) * Qx)
        E (curviSurfWeights j pHatS)
        (curviNormalX j tensorNormalXi tensorNormalEta (E *ᵥ (Dη *ᵥ Y)) (E *ᵥ (Dξ *ᵥ Y))) ∧
      IsGeneralizedSBPOp (curviVolWeights J pHatV)
        (Matrix.diagonal (fun p ↦ (curviVolWeights J pHatV p)⁻¹) * Qy)
        E (curviSurfWeights j pHatS)
        (curviNormalY j tensorNormalXi tensorNormalEta (E *ᵥ (Dξ *ᵥ X)) (E *ᵥ (Dη *ᵥ X))) ∧
      Qx *ᵥ (fun _ ↦ 1) = 0 ∧
      Qy *ᵥ (fun _ ↦ 1) = 0 := by
  intro pξ pη Dξ1 Dη1 eξ0 eξ1 eη0 eη1 pHatV pHatS E Dξ Dη Qξ Qη Qx Qy
  have hpξ : ∀ i, 0 < pξ i := Quadrature.isPositive_gaussLegendreUnitRule Nξ
  have hpη : ∀ i, 0 < pη i := Quadrature.isPositive_gaussLegendreUnitRule Nη
  have hQξ1_eq : Matrix.diagonal pξ * Dξ1 =
      pseudoSpectralQ 0 1 (Quadrature.gaussLegendreUnitNodes Nξ) :=
    (pseudoSpectralQ_gl_eq_diagonal_mul_diff Nξ).symm
  have hQη1_eq : Matrix.diagonal pη * Dη1 =
      pseudoSpectralQ 0 1 (Quadrature.gaussLegendreUnitNodes Nη) :=
    (pseudoSpectralQ_gl_eq_diagonal_mul_diff Nη).symm
  have hOpξ := isGeneralizedSBPOp_tensorXi eη0 eη1 hpξ hpη
    (by rw [hQξ1_eq]; exact pseudoSpectralQ_sbp 0 1 _)
  have hOpη := isGeneralizedSBPOp_tensorEta eξ0 eξ1 hpξ hpη
    (by rw [hQη1_eq]; exact pseudoSpectralQ_sbp 0 1 _)
  have hQξ_one : Qξ *ᵥ (fun _ ↦ 1) = 0 := by
    change (Matrix.diagonal (tensorVolWeights pξ pη) * tensorDiffXi Dξ1) *ᵥ (fun _ ↦ 1) = 0
    rw [diagonal_tensorVolWeights_mul_tensorDiffXi]
    refine tensorStiffnessXi_mulVec_one ?_ pη
    rw [hQξ1_eq]
    exact pseudoSpectralQ_mulVec_one 0 1 (Quadrature.injective_gaussLegendreUnitNodes Nξ)
  have hQη_one : Qη *ᵥ (fun _ ↦ 1) = 0 := by
    change (Matrix.diagonal (tensorVolWeights pξ pη) * tensorDiffEta Dη1) *ᵥ (fun _ ↦ 1) = 0
    rw [diagonal_tensorVolWeights_mul_tensorDiffEta]
    refine tensorStiffnessEta_mulVec_one pξ ?_
    rw [hQη1_eq]
    exact pseudoSpectralQ_mulVec_one 0 1 (Quadrature.injective_gaussLegendreUnitNodes Nη)
  have hE_one : E *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := tensorBoundaryProj_mulVec_one
    (sum_lagrangeBoundaryProj (Quadrature.injective_gaussLegendreUnitNodes Nξ) 0)
    (sum_lagrangeBoundaryProj (Quadrature.injective_gaussLegendreUnitNodes Nξ) 1)
    (sum_lagrangeBoundaryProj (Quadrature.injective_gaussLegendreUnitNodes Nη) 0)
    (sum_lagrangeBoundaryProj (Quadrature.injective_gaussLegendreUnitNodes Nη) 1)
  have hcomm : Dξ * Dη = Dη * Dξ := tensorDiff_comm Dξ1 Dη1
  exact ⟨curviDiff_isGeneralizedSBPOp_x hOpξ.1 hOpξ.2.1 hOpξ.2.2 hOpη.2.2 hJ hj _ _ _ _,
    curviDiff_isGeneralizedSBPOp_y hOpξ.1 hOpξ.2.1 hOpξ.2.2 hOpη.2.2 hJ hj _ _ _ _,
    curviStiffnessX_mulVec_one pHatS tensorNormalXi tensorNormalEta Y hQξ_one hQη_one hE_one hcomm,
    curviStiffnessY_mulVec_one pHatS tensorNormalXi tensorNormalEta X hQξ_one hQη_one hE_one hcomm⟩

private lemma diffMatrix1D_mulVec_one {N : ℕ} {nodes : Fin (N + 1) → ℝ}
    (h : Function.Injective nodes) :
    DiscontinuousGalerkin.diffMatrix1D nodes *ᵥ (fun _ ↦ 1) = 0 := by
  have hp := diffMatrix1D_mulVec_eval_poly (N := N) h (p := 1) (by simp)
  ext i; simpa using congrFun hp i

private lemma diffMatrix1D_mulVec_id {N : ℕ} (hN : 1 ≤ N) {nodes : Fin (N + 1) → ℝ}
    (h : Function.Injective nodes) :
    DiscontinuousGalerkin.diffMatrix1D nodes *ᵥ nodes = fun _ ↦ 1 := by
  simpa using diffMatrix1D_mulVec_eval_poly (N := N) h (p := Polynomial.X)
    (Polynomial.natDegree_X_le.trans hN)

private lemma diffMatrix1D_mulVec_quad {N : ℕ} (hN : 2 ≤ N) {nodes : Fin (N + 1) → ℝ}
    (h : Function.Injective nodes) :
    DiscontinuousGalerkin.diffMatrix1D nodes *ᵥ (fun i ↦ nodes i * (1 - nodes i)) =
      fun i ↦ 1 - 2 * nodes i := by
  let p : ℝ[X] := Polynomial.X * (1 - Polynomial.X)
  have hdeg : p.natDegree ≤ N := by
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
      (Polynomial.natDegree_sub_le 1 Polynomial.X).trans (by simp)
    have h2 : p.natDegree ≤ 2 :=
      Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_X_le h1)
    omega
  have hp := diffMatrix1D_mulVec_eval_poly (N := N) h hdeg
  have hder : ∀ t : ℝ, p.derivative.eval t = 1 - 2 * t := by
    intro t
    simp only [p, Polynomial.derivative_mul, Polynomial.derivative_X, Polynomial.derivative_sub,
      Polynomial.derivative_one, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_one,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_zero]
    ring
  ext i
  simpa only [p, hder, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_sub,
    Polynomial.eval_one] using congrFun hp i

private lemma tensorDiffXi_mulVec_add {ιξ ιη : Type*} [Fintype ιξ]
    [Fintype ιη] [DecidableEq ιη] (Dξ : Matrix ιξ ιξ ℝ) (f : ιξ → ℝ) (g : ιη → ℝ) :
    tensorDiffXi Dξ *ᵥ (fun p : ιξ × ιη ↦ f p.1 + g p.2) =
      fun p ↦ (Dξ *ᵥ f) p.1 + (Dξ *ᵥ (fun _ ↦ 1)) p.1 * g p.2 := by
  ext ⟨i, k⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type_right, Finset.sum_eq_single k]
  · simp only [tensorDiffXi_apply, Matrix.one_apply_eq, mul_one, Matrix.mulVec, dotProduct]
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  · intro l _ hlk; exact Finset.sum_eq_zero fun q _ ↦ by
      simp only [tensorDiffXi_apply, Matrix.one_apply_ne (Ne.symm hlk), mul_zero, zero_mul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma tensorDiffEta_mulVec_add {ιξ ιη : Type*} [Fintype ιξ] [DecidableEq ιξ]
    [Fintype ιη] (Dη : Matrix ιη ιη ℝ) (f : ιξ → ℝ) (g : ιη → ℝ) :
    tensorDiffEta Dη *ᵥ (fun p : ιξ × ιη ↦ f p.1 + g p.2) =
      fun p ↦ f p.1 * (Dη *ᵥ (fun _ ↦ 1)) p.2 + (Dη *ᵥ g) p.2 := by
  ext ⟨i, k⟩
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · simp only [tensorDiffEta_apply, Matrix.one_apply_eq, one_mul, Matrix.mulVec, dotProduct,
    mul_one]
    have hsplit : ∑ l : ιη, Dη k l * (f i + g l) =
        (∑ l : ιη, Dη k l) * f i + ∑ l : ιη, Dη k l * g l := by
      simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    rw [hsplit, mul_comm (f i)]
  · intro q _ hqi; exact Finset.sum_eq_zero fun l _ ↦ by
      rw [tensorDiffEta_apply, Matrix.one_apply_ne (Ne.symm hqi), zero_mul, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- **Concrete non-degenerate curvilinear Gauss–Legendre witness**: for any polynomial degrees
`Nξ ≥ 2`, `Nη ≥ 2`, consider the non-affine quadratic coordinate map
`x(ξ, η) = ξ + (1 / 4) * η * (1 - η)`, `y(ξ, η) = η + (1 / 4) * ξ * (1 - ξ)` evaluated on the 2D
Gauss–Legendre collocation grid on `[0, 1]^2` with discrete volume metrics `X_ξ = D_ξ X`,
`X_η = D_η X`, `Y_ξ = D_ξ Y`, `Y_η = D_η Y`, discrete volume Jacobian
`J = X_ξ * Y_η - Y_ξ * X_η`, surface metrics `x_ξ = E X_ξ`, `x_η = E X_η`, `y_ξ = E Y_ξ`,
`y_η = E Y_η`, and surface stretching `j = curviFaceStretch x_ξ x_η y_ξ y_η`. Then:
1. `J p ≥ 15 / 16` and `0 < J p` at every volume node `p`,
2. `0 < j s` at every boundary node `s`,
3. `(n_x s)^2 + (n_y s)^2 = 1` at every boundary node `s`,
4. `P⁻¹ Q_x` and `P⁻¹ Q_y` satisfy `IsGeneralizedSBPOp` on the physical domain, and
5. `Q_x *ᵥ 1 = 0` and `Q_y *ᵥ 1 = 0`. -/
theorem curviGL_quadMap_sbp_and_consistent_witness (Nξ Nη : ℕ) (hNξ : 2 ≤ Nξ) (hNη : 2 ≤ Nη) :
    let ξ := Quadrature.gaussLegendreUnitNodes Nξ
    let η := Quadrature.gaussLegendreUnitNodes Nη
    let pξ := (Quadrature.gaussLegendreUnitRule Nξ).weights
    let pη := (Quadrature.gaussLegendreUnitRule Nη).weights
    let Dξ1 := DiscontinuousGalerkin.diffMatrix1D ξ
    let Dη1 := DiscontinuousGalerkin.diffMatrix1D η
    let eξ0 := lagrangeBoundaryProj ξ 0
    let eξ1 := lagrangeBoundaryProj ξ 1
    let eη0 := lagrangeBoundaryProj η 0
    let eη1 := lagrangeBoundaryProj η 1
    let pHatV := tensorVolWeights pξ pη
    let pHatS := tensorSurfWeights pξ pη
    let E := tensorBoundaryProj eξ0 eξ1 eη0 eη1
    let Dξ := tensorDiffXi (ιη := Fin (Nη + 1)) Dξ1
    let Dη := tensorDiffEta (ιξ := Fin (Nξ + 1)) Dη1
    let Qξ := Matrix.diagonal pHatV * Dξ
    let Qη := Matrix.diagonal pHatV * Dη
    let X : Fin (Nξ + 1) × Fin (Nη + 1) → ℝ :=
      fun p ↦ ξ p.1 + (1 / 4 : ℝ) * η p.2 * (1 - η p.2)
    let Y : Fin (Nξ + 1) × Fin (Nη + 1) → ℝ :=
      fun p ↦ η p.2 + (1 / 4 : ℝ) * ξ p.1 * (1 - ξ p.1)
    let Xξ := Dξ *ᵥ X
    let Xη := Dη *ᵥ X
    let Yξ := Dξ *ᵥ Y
    let Yη := Dη *ᵥ Y
    let J : Fin (Nξ + 1) × Fin (Nη + 1) → ℝ := fun p ↦ Xξ p * Yη p - Yξ p * Xη p
    let xξ := E *ᵥ Xξ
    let xη := E *ᵥ Xη
    let yξ := E *ᵥ Yξ
    let yη := E *ᵥ Yη
    let j := curviFaceStretch xξ xη yξ yη
    let nx := curviNormalX j tensorNormalXi tensorNormalEta yη yξ
    let ny := curviNormalY j tensorNormalXi tensorNormalEta xξ xη
    let Qx := curviStiffnessX Qξ Qη E pHatS tensorNormalXi tensorNormalEta Yη Yξ yη yξ
    let Qy := curviStiffnessY Qξ Qη E pHatS tensorNormalXi tensorNormalEta Xξ Xη xξ xη
    (∀ p, (15 / 16 : ℝ) ≤ J p) ∧
      (∀ p, 0 < J p) ∧
      (∀ s, 0 < j s) ∧
      (∀ s, nx s ^ 2 + ny s ^ 2 = 1) ∧
      IsGeneralizedSBPOp (curviVolWeights J pHatV)
        (Matrix.diagonal (fun p ↦ (curviVolWeights J pHatV p)⁻¹) * Qx)
        E (curviSurfWeights j pHatS) nx ∧
      IsGeneralizedSBPOp (curviVolWeights J pHatV)
        (Matrix.diagonal (fun p ↦ (curviVolWeights J pHatV p)⁻¹) * Qy)
        E (curviSurfWeights j pHatS) ny ∧
      Qx *ᵥ (fun _ ↦ 1) = 0 ∧
      Qy *ᵥ (fun _ ↦ 1) = 0 := by
  intro ξ η pξ pη Dξ1 Dη1 eξ0 eξ1 eη0 eη1 pHatV pHatS E Dξ Dη Qξ Qη
    X Y Xξ Xη Yξ Yη J xξ xη yξ yη j nx ny Qx Qy
  have hξ_inj : Function.Injective ξ := Quadrature.injective_gaussLegendreUnitNodes Nξ
  have hη_inj : Function.Injective η := Quadrature.injective_gaussLegendreUnitNodes Nη
  have hY_comm : Y = fun p ↦ (1 / 4 : ℝ) * (ξ p.1 * (1 - ξ p.1)) + η p.2 :=
    funext fun p ↦ by dsimp only [Y]; ring
  have hXξ : Xξ = fun _ ↦ 1 := by
    dsimp only [Xξ, Dξ, X]
    rw [tensorDiffXi_mulVec_add Dξ1 ξ (fun k ↦ (1 / 4 : ℝ) * η k * (1 - η k)),
      diffMatrix1D_mulVec_id (by omega) hξ_inj, diffMatrix1D_mulVec_one hξ_inj]; ext p; simp
  have hYη : Yη = fun _ ↦ 1 := by
    dsimp only [Yη, Dη]
    rw [hY_comm, tensorDiffEta_mulVec_add Dη1 (fun i ↦ (1 / 4 : ℝ) * (ξ i * (1 - ξ i))) η,
      diffMatrix1D_mulVec_id (by omega) hη_inj, diffMatrix1D_mulVec_one hη_inj]; ext p; simp
  have hXη : Xη = fun p ↦ (1 / 4 : ℝ) * (1 - 2 * η p.2) := by
    dsimp only [Xη, Dη, X]
    rw [tensorDiffEta_mulVec_add Dη1 ξ (fun k ↦ (1 / 4 : ℝ) * η k * (1 - η k)),
      diffMatrix1D_mulVec_one hη_inj]
    have hsmul : Dη1 *ᵥ (fun k ↦ (1 / 4 : ℝ) * η k * (1 - η k)) =
        (1 / 4 : ℝ) • (Dη1 *ᵥ (fun k ↦ η k * (1 - η k))) := by
      ext k; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsmul, diffMatrix1D_mulVec_quad hNη hη_inj]; ext p; simp
  have hYξ : Yξ = fun p ↦ (1 / 4 : ℝ) * (1 - 2 * ξ p.1) := by
    dsimp only [Yξ, Dξ]
    rw [hY_comm, tensorDiffXi_mulVec_add Dξ1 (fun i ↦ (1 / 4 : ℝ) * (ξ i * (1 - ξ i))) η,
      diffMatrix1D_mulVec_one hξ_inj]
    have hsmul : Dξ1 *ᵥ (fun i ↦ (1 / 4 : ℝ) * (ξ i * (1 - ξ i))) =
        (1 / 4 : ℝ) • (Dξ1 *ᵥ (fun i ↦ ξ i * (1 - ξ i))) := by
      ext i; simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦ by ring
    rw [hsmul, diffMatrix1D_mulVec_quad hNξ hξ_inj]; ext p; simp
  have hJ_ge : ∀ p, (15 / 16 : ℝ) ≤ J p := by
    intro p
    have hξ_mem := Quadrature.gaussLegendreUnitNodes_mem_Ioo Nξ p.1
    have hη_mem := Quadrature.gaussLegendreUnitNodes_mem_Ioo Nη p.2
    have h1 : -1 ≤ 1 - 2 * ξ p.1 ∧ 1 - 2 * ξ p.1 ≤ 1 :=
      ⟨by linarith [hξ_mem.2], by linarith [hξ_mem.1]⟩
    have h2 : -1 ≤ 1 - 2 * η p.2 ∧ 1 - 2 * η p.2 ≤ 1 :=
      ⟨by linarith [hη_mem.2], by linarith [hη_mem.1]⟩
    have hprod : (1 - 2 * ξ p.1) * (1 - 2 * η p.2) ≤ 1 := by nlinarith
    have hJp : J p = 1 - (1 / 16 : ℝ) * ((1 - 2 * ξ p.1) * (1 - 2 * η p.2)) := by
      dsimp only [J]; rw [hXξ, hYη, hXη, hYξ]; ring
    linarith
  have hJ : ∀ p, 0 < J p := fun p ↦ lt_of_lt_of_le (by norm_num) (hJ_ge p)
  have hE_one : E *ᵥ (fun _ ↦ 1) = fun _ ↦ 1 := tensorBoundaryProj_mulVec_one
    (sum_lagrangeBoundaryProj hξ_inj 0) (sum_lagrangeBoundaryProj hξ_inj 1)
    (sum_lagrangeBoundaryProj hη_inj 0) (sum_lagrangeBoundaryProj hη_inj 1)
  have hxξ : xξ = fun _ ↦ 1 := by dsimp only [xξ]; rw [hXξ, hE_one]
  have hyη : yη = fun _ ↦ 1 := by dsimp only [yη]; rw [hYη, hE_one]
  have hj : ∀ s, 0 < j s := by
    intro s
    cases s with
    | east k =>
      dsimp only [j]
      rw [curviFaceStretch_east, hyη]
      exact Real.sqrt_pos.mpr (by positivity)
    | west k =>
      dsimp only [j]
      rw [curviFaceStretch_west, hyη]
      exact Real.sqrt_pos.mpr (by positivity)
    | north i =>
      dsimp only [j]
      rw [curviFaceStretch_north, hxξ]
      exact Real.sqrt_pos.mpr (by positivity)
    | south i =>
      dsimp only [j]
      rw [curviFaceStretch_south, hxξ]
      exact Real.sqrt_pos.mpr (by positivity)
  exact ⟨hJ_ge, hJ, hj,
    fun s ↦ curviNormalX_sq_add_curviNormalY_sq_eq_one xξ xη yξ yη s (hj s).ne',
    curviGL_sbp_and_consistent_witness Nξ Nη X Y J j hJ hj⟩

end CurvilinearWitness

end Papers.arxiv_2305_18195
