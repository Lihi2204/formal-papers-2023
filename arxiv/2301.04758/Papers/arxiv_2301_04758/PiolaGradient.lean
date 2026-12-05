module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Olivier, Terry S. Haut, "High-Order
   Mixed Finite Element Variable Eddington Factor Methods", arXiv:2301.04758,
   https://arxiv.org/abs/2301.04758. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2301_04758.PiolaTransform

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Gradient of the Contravariant Piola Transform, Piola Identity, and Curved-Element Integrals

This module formalizes the curved-element gradient of the contravariant Piola transform, the
flattened Hessian and curvature correction matrix $\hat{\mathbf{B}}$, the affine-element vanishing
theorem, the Piola identity $\mathrm{tr}(\hat{\mathbf{B}}) = 0$, the Frobenius contraction and
divergence transformation formulas, mixed weak-form reference-element volume and boundary
normal-flux integral identities on mapped edges of $[0, 1]^2$, and a non-vacuous curved
quadrilateral element witness from Samuel Olivier and Terry S. Haut, *High-Order Mixed Finite
Element Variable Eddington Factor Methods* (`arXiv:2301.04758`).

## Main declarations

* `Papers.arxiv_2301_04758.hessianFlat`,
  `Papers.arxiv_2301_04758.fderiv_jacobianMatrix_zero_apply_one_eq_hessianFlat_one`,
  `Papers.arxiv_2301_04758.piolaCorrectionMatrix`,
  `Papers.arxiv_2301_04758.piolaCorrectionFlatVec`,
  `Papers.arxiv_2301_04758.piolaCorrectionFlatCoeff`,
  `Papers.arxiv_2301_04758.piolaCorrectionFlatVec_eq_mulVec`
* `Papers.arxiv_2301_04758.jacobianMatrix_contravariantPiola`,
  `Papers.arxiv_2301_04758.piolaCorrectionMatrix_affine_eq_zero`,
  `Papers.arxiv_2301_04758.trace_piolaCorrectionMatrix`,
  `Papers.arxiv_2301_04758.frobInner_jacobianMatrix_contravariantPiola`,
  `Papers.arxiv_2301_04758.div2D_contravariantPiola`
* `Papers.arxiv_2301_04758.integral_grad2D_dot_contravariantPiola`,
  `Papers.arxiv_2301_04758.integral_mul_div2D_contravariantPiola`,
  `Papers.arxiv_2301_04758.integral_grad2D_dot_add_mul_div2D_contravariantPiola`
* `Papers.arxiv_2301_04758.edgeParam`, `Papers.arxiv_2301_04758.refEdgeTangent`,
  `Papers.arxiv_2301_04758.refEdgeOutwardNormal`, `Papers.arxiv_2301_04758.rotCW`,
  `Papers.arxiv_2301_04758.physEdgeSpeed`, `Papers.arxiv_2301_04758.physEdgeOutwardNormal`,
  `Papers.arxiv_2301_04758.hasDerivAt_edgeParam`,
  `Papers.arxiv_2301_04758.hasDerivAt_comp_edgeParam`,
  `Papers.arxiv_2301_04758.rotCW_mulVec_eq_det_smul_invTranspose_mulVec_rotCW`,
  `Papers.arxiv_2301_04758.physEdgeSpeed_pos`,
  `Papers.arxiv_2301_04758.physEdgeOutwardNormal_dot_self`,
  `Papers.arxiv_2301_04758.physEdgeOutwardNormal_dot_tangent`,
  `Papers.arxiv_2301_04758.physEdgeSpeed_smul_physEdgeOutwardNormal`,
  `Papers.arxiv_2301_04758.contravariantPiola_dot_physEdgeOutwardNormal_mul_speed`,
  `Papers.arxiv_2301_04758.edgeIntegral_contravariantPiola`,
  `Papers.arxiv_2301_04758.boundaryIntegral_contravariantPiola`
* `Papers.arxiv_2301_04758.openUnitSquare2D`, `Papers.arxiv_2301_04758.shearedQuadMap`,
  `Papers.arxiv_2301_04758.shearedQuadInv`,
  `Papers.arxiv_2301_04758.shearedQuad_curved_element_witness`,
  `Papers.arxiv_2301_04758.shearedQuad_boundaryIntegral_witness`

## Source correspondence

* `doc.tex` (`arXiv:2301.04758`):
  *  (lines 263–288):
    * Mixed weak-form volume integral identities (, ,
      lines 264–286): `integral_grad2D_dot_contravariantPiola`,
      `integral_mul_div2D_contravariantPiola`,
      `integral_grad2D_dot_add_mul_div2D_contravariantPiola`.
    * Boundary normal-flux integral invariance (following , Eq. 27,
      lines 283–288): `edgeParam`, `refEdgeTangent`, `refEdgeOutwardNormal`, `rotCW`,
      `physEdgeSpeed`, `physEdgeOutwardNormal`, `physEdgeSpeed_smul_physEdgeOutwardNormal`,
      `contravariantPiola_dot_physEdgeOutwardNormal_mul_speed`, `edgeIntegral_contravariantPiola`,
      `boundaryIntegral_contravariantPiola`.
    * Piola gradient and divergence transformations (,
      , lines 267–278): `jacobianMatrix_contravariantPiola`,
      `div2D_contravariantPiola`.
  *  (lines 1647–1736):
    * Flattened Hessian $\langle \mathbf{H} \rangle$ (lines 1649–1653): `hessianFlat`,
      `fderiv_jacobianMatrix_zero_apply_one_eq_hessianFlat_one`.
    * Curvature correction $\hat{\mathbf{B}}$ and flattened form (,
      , lines 1690–1708): `piolaCorrectionMatrix`,
      `piolaCorrectionFlatVec`, `piolaCorrectionFlatCoeff`, `piolaCorrectionFlatVec_eq_mulVec`.
    * Frobenius contraction, affine vanishing, Piola identity, and thick-diffusion collapse
      (, lines 1714–1736):
      `frobInner_jacobianMatrix_contravariantPiola`, `piolaCorrectionMatrix_affine_eq_zero`,
      `trace_piolaCorrectionMatrix`, `div2D_contravariantPiola`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_04758

open MeasureTheory Matrix
open scoped Topology

/-! ### 1. Hessian, Curvature Correction Matrix, and Gradient of Piola Transform -/

/-- The flattened $2 \times 3$ Hessian matrix $\langle \mathbf{H} \rangle(\xi)$ of a planar map
$T$, with columns $(\partial^2 T_i / \partial \xi^2,
\partial^2 T_i / \partial \xi \partial \eta, \partial^2 T_i / \partial \eta^2)$. -/
def hessianFlat (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 3) ℝ :=
  Matrix.of fun i k ↦ match k with
    | ⟨0, _⟩ => fderiv ℝ (fun η ↦ jacobianMatrix T η i 0) ξ (Pi.single 0 1)
    | ⟨1, _⟩ => fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 0 1)
    | ⟨2, _⟩ => fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 1 1)

theorem hessianFlat_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    hessianFlat T ξ = Matrix.of fun i k ↦ match k with
      | ⟨0, _⟩ => fderiv ℝ (fun η ↦ jacobianMatrix T η i 0) ξ (Pi.single 0 1)
      | ⟨1, _⟩ => fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 0 1)
      | ⟨2, _⟩ => fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 1 1) := rfl

@[simp] theorem hessianFlat_apply_zero (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) (i : Fin 2) :
    hessianFlat T ξ i 0 = fderiv ℝ (fun η ↦ jacobianMatrix T η i 0) ξ (Pi.single 0 1) := rfl

@[simp] theorem hessianFlat_apply_one (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) (i : Fin 2) :
    hessianFlat T ξ i 1 = fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 0 1) := rfl

@[simp] theorem hessianFlat_apply_two (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) (i : Fin 2) :
    hessianFlat T ξ i 2 = fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 1 1) := rfl

/-- Equality of mixed second partial derivatives
$\partial_\eta(\partial_\xi T_i) = \partial_\xi(\partial_\eta T_i) = H_{i,2}$ for a $C^2$ map $T$,
proved via `ContDiffAt.isSymmSndFDerivAt`. -/
theorem fderiv_jacobianMatrix_zero_apply_one_eq_hessianFlat_one {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hT : ContDiffAt ℝ 2 T ξ) (i : Fin 2) :
    fderiv ℝ (fun η ↦ jacobianMatrix T η i 0) ξ (Pi.single 1 1) = hessianFlat T ξ i 1 := by
  have hdiffF : DifferentiableAt ℝ (fderiv ℝ T) ξ :=
    (hT.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hev : ∀ b a : Fin 2, fderiv ℝ (fun η ↦ jacobianMatrix T η i b) ξ (Pi.single a 1) =
      fderiv ℝ (fderiv ℝ T) ξ (Pi.single a 1) (Pi.single b 1) i := fun b a ↦ by
    let ev : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single b 1))
    have hEq : (fun η ↦ jacobianMatrix T η i b) = ev ∘ fderiv ℝ T := rfl
    rw [hEq, fderiv_comp ξ ev.differentiableAt hdiffF, ContinuousLinearMap.comp_apply, ev.fderiv]
    rfl
  rw [hev 0 1, hessianFlat_apply_one, hev 1 0]
  exact congrFun ((hT.isSymmSndFDerivAt (by simp)).eq (Pi.single 1 1) (Pi.single 0 1)) i

/-- The Piola curvature correction matrix
$\hat{\mathbf{B}}(\xi) = J(\xi)^{-1}\hat{\nabla}(J\mathbf{F}^{-1})(\mathbf{F}\hat{v})$. -/
def piolaCorrectionMatrix (T vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let v := (jacobianDet T ξ)⁻¹ • (jacobianMatrix T ξ *ᵥ vhat ξ)
  let H := hessianFlat T ξ
  v 0 • Matrix.of ![![H 1 1, H 1 2], ![-H 1 0, -H 1 1]] +
    v 1 • Matrix.of ![![-H 0 1, -H 0 2], ![H 0 0, H 0 1]]

theorem piolaCorrectionMatrix_def (T vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    piolaCorrectionMatrix T vhat ξ =
      let v := (jacobianDet T ξ)⁻¹ • (jacobianMatrix T ξ *ᵥ vhat ξ)
      let H := hessianFlat T ξ
      v 0 • Matrix.of ![![H 1 1, H 1 2], ![-H 1 0, -H 1 1]] +
        v 1 • Matrix.of ![![-H 0 1, -H 0 2], ![H 0 0, H 0 1]] := rfl

/-- Row-major flattening $\langle \hat{\mathbf{B}} \rangle =
(\hat{B}_{11}, \hat{B}_{12}, \hat{B}_{21}, \hat{B}_{22})^{\mathsf{T}} \in \mathbb{R}^4$ of
`piolaCorrectionMatrix T vhat ξ`. -/
def piolaCorrectionFlatVec (T vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) : Fin 4 → ℝ :=
  let B := piolaCorrectionMatrix T vhat ξ
  ![B 0 0, B 0 1, B 1 0, B 1 1]

theorem piolaCorrectionFlatVec_def (T vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    piolaCorrectionFlatVec T vhat ξ =
      ![piolaCorrectionMatrix T vhat ξ 0 0, piolaCorrectionMatrix T vhat ξ 0 1,
        piolaCorrectionMatrix T vhat ξ 1 0, piolaCorrectionMatrix T vhat ξ 1 1] := rfl

/-- The $4 \times 2$ Hessian coefficient matrix expressing the flattened curvature correction
$\langle \hat{\mathbf{B}} \rangle(\xi)$ as a linear map of
$J(\xi)^{-1}\mathbf{F}(\xi)\hat{v}(\xi)$. -/
def piolaCorrectionFlatCoeff (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    Matrix (Fin 4) (Fin 2) ℝ :=
  let H := hessianFlat T ξ
  Matrix.of ![![H 1 1, -H 0 1], ![H 1 2, -H 0 2], ![-H 1 0, H 0 0], ![-H 1 1, H 0 1]]

theorem piolaCorrectionFlatCoeff_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    piolaCorrectionFlatCoeff T ξ =
      let H := hessianFlat T ξ
      Matrix.of ![![H 1 1, -H 0 1], ![H 1 2, -H 0 2], ![-H 1 0, H 0 0], ![-H 1 1, H 0 1]] := rfl

/-- Flattened matrix-vector representation of the Piola curvature correction:
$\langle \hat{\mathbf{B}} \rangle = M_H(\xi)\,(J(\xi)^{-1}\mathbf{F}(\xi)\hat{v}(\xi))$. -/
theorem piolaCorrectionFlatVec_eq_mulVec (T vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    piolaCorrectionFlatVec T vhat ξ =
      piolaCorrectionFlatCoeff T ξ *ᵥ ((jacobianDet T ξ)⁻¹ • (jacobianMatrix T ξ *ᵥ vhat ξ)) := by
  ext r; fin_cases r <;> (simp [piolaCorrectionFlatVec, piolaCorrectionFlatCoeff,
    piolaCorrectionMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring)

private lemma differentiableAt_jacobianMatrix_entry {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hT : ContDiffAt ℝ 2 T ξ) (i j : Fin 2) :
    DifferentiableAt ℝ (fun η ↦ jacobianMatrix T η i j) ξ := by
  have hdiffF : DifferentiableAt ℝ (fderiv ℝ T) ξ :=
    (hT.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  let ev : ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.apply ℝ (Fin 2 → ℝ) (Pi.single j 1))
  exact ev.differentiableAt.comp ξ hdiffF

private lemma fderiv_jacobianDet_apply {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hT : ContDiffAt ℝ 2 T ξ) (a : Fin 2) :
    fderiv ℝ (jacobianDet T) ξ (Pi.single a 1) =
      jacobianMatrix T ξ 1 1 * fderiv ℝ (fun η ↦ jacobianMatrix T η 0 0) ξ (Pi.single a 1) +
        jacobianMatrix T ξ 0 0 * fderiv ℝ (fun η ↦ jacobianMatrix T η 1 1) ξ (Pi.single a 1) -
      (jacobianMatrix T ξ 1 0 * fderiv ℝ (fun η ↦ jacobianMatrix T η 0 1) ξ (Pi.single a 1) +
        jacobianMatrix T ξ 0 1 * fderiv ℝ (fun η ↦ jacobianMatrix T η 1 0) ξ (Pi.single a 1)) := by
  have h00 := differentiableAt_jacobianMatrix_entry hT 0 0
  have h01 := differentiableAt_jacobianMatrix_entry hT 0 1
  have h10 := differentiableAt_jacobianMatrix_entry hT 1 0
  have h11 := differentiableAt_jacobianMatrix_entry hT 1 1
  have hd : HasFDerivAt (jacobianDet T)
      ((jacobianMatrix T ξ 0 0 • fderiv ℝ (fun η ↦ jacobianMatrix T η 1 1) ξ +
          jacobianMatrix T ξ 1 1 • fderiv ℝ (fun η ↦ jacobianMatrix T η 0 0) ξ) -
        (jacobianMatrix T ξ 0 1 • fderiv ℝ (fun η ↦ jacobianMatrix T η 1 0) ξ +
          jacobianMatrix T ξ 1 0 • fderiv ℝ (fun η ↦ jacobianMatrix T η 0 1) ξ)) ξ := by
    rw [funext (jacobianDet_eq T)]
    exact (h00.hasFDerivAt.mul h11.hasFDerivAt).sub (h01.hasFDerivAt.mul h10.hasFDerivAt)
  rw [hd.fderiv]
  simp only [FunLike.coe_sub, Pi.sub_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_smul,
    Pi.smul_apply, smul_eq_mul]; ring

private lemma fderiv_jacobianMatrix_eq_hessianFlat {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hT : ContDiffAt ℝ 2 T ξ) (i : Fin 2) :
    fderiv ℝ (fun η ↦ jacobianMatrix T η i 0) ξ (Pi.single 0 1) = hessianFlat T ξ i 0 ∧
      fderiv ℝ (fun η ↦ jacobianMatrix T η i 0) ξ (Pi.single 1 1) = hessianFlat T ξ i 1 ∧
      fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 0 1) = hessianFlat T ξ i 1 ∧
      fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ (Pi.single 1 1) = hessianFlat T ξ i 2 :=
  ⟨rfl, fderiv_jacobianMatrix_zero_apply_one_eq_hessianFlat_one hT i, rfl, rfl⟩

private lemma jacobianMatrix_piola_pullback {T vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hT : ContDiffAt ℝ 2 T ξ) (hJ : jacobianDet T ξ ≠ 0) (hv : DifferentiableAt ℝ vhat ξ) :
    DifferentiableAt ℝ (fun η ↦ (jacobianDet T η)⁻¹ • (jacobianMatrix T η *ᵥ vhat η)) ξ ∧
      jacobianMatrix (fun η ↦ (jacobianDet T η)⁻¹ • (jacobianMatrix T η *ᵥ vhat η)) ξ =
        (jacobianDet T ξ)⁻¹ •
          (jacobianMatrix T ξ * (jacobianMatrix vhat ξ - piolaCorrectionMatrix T vhat ξ)) := by
  have h00 := differentiableAt_jacobianMatrix_entry hT 0 0
  have h01 := differentiableAt_jacobianMatrix_entry hT 0 1
  have h10 := differentiableAt_jacobianMatrix_entry hT 1 0
  have h11 := differentiableAt_jacobianMatrix_entry hT 1 1
  have hv0 : DifferentiableAt ℝ (fun η ↦ vhat η 0) ξ := differentiableAt_pi.mp hv 0
  have hv1 : DifferentiableAt ℝ (fun η ↦ vhat η 1) ξ := differentiableAt_pi.mp hv 1
  have hJdiff : DifferentiableAt ℝ (jacobianDet T) ξ := by
    rw [funext (jacobianDet_eq T)]; exact (h00.mul h11).sub (h01.mul h10)
  have hJinv_has : HasFDerivAt (fun η ↦ (jacobianDet T η)⁻¹)
      ((ContinuousLinearMap.toSpanSingleton ℝ (-(jacobianDet T ξ ^ 2)⁻¹)).comp
        (fderiv ℝ (jacobianDet T) ξ)) ξ := (hasFDerivAt_inv hJ).comp ξ hJdiff.hasFDerivAt
  let w : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun η ↦ jacobianMatrix T η *ᵥ vhat η
  have hw_coord : ∀ i : Fin 2, (fun η ↦ w η i) = fun η ↦
      jacobianMatrix T η i 0 * vhat η 0 + jacobianMatrix T η i 1 * vhat η 1 := fun i ↦ by
    ext η; dsimp only [w]; simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hw0 : DifferentiableAt ℝ (fun η ↦ w η 0) ξ := by
    rw [hw_coord 0]; exact (h00.mul hv0).add (h01.mul hv1)
  have hw1 : DifferentiableAt ℝ (fun η ↦ w η 1) ξ := by
    rw [hw_coord 1]; exact (h10.mul hv0).add (h11.mul hv1)
  have hw : DifferentiableAt ℝ w ξ := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i; exacts [hw0, hw1]
  let g : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun η ↦ (jacobianDet T η)⁻¹ • w η
  have hg : DifferentiableAt ℝ g ξ := hJinv_has.differentiableAt.smul hw
  refine ⟨hg, ?_⟩
  obtain ⟨h0_00, h0_01, h0_10, h0_11⟩ := fderiv_jacobianMatrix_eq_hessianFlat hT 0
  obtain ⟨h1_00, h1_01, h1_10, h1_11⟩ := fderiv_jacobianMatrix_eq_hessianFlat hT 1
  have hJ_eq := jacobianDet_eq T ξ
  ext i a
  have hgi_has : HasFDerivAt (fun η ↦ g η i)
      ((jacobianDet T ξ)⁻¹ • fderiv ℝ (fun η ↦ w η i) ξ +
        w ξ i • ((ContinuousLinearMap.toSpanSingleton ℝ (-(jacobianDet T ξ ^ 2)⁻¹)).comp
          (fderiv ℝ (jacobianDet T) ξ))) ξ := by
    change HasFDerivAt (fun η ↦ (jacobianDet T η)⁻¹ * w η i) _ ξ
    exact hJinv_has.mul (differentiableAt_pi.mp hw i).hasFDerivAt
  have hwi_has : HasFDerivAt (fun η ↦ w η i)
      ((jacobianMatrix T ξ i 0 • fderiv ℝ (fun η ↦ vhat η 0) ξ +
          vhat ξ 0 • fderiv ℝ (fun η ↦ jacobianMatrix T η i 0) ξ) +
        (jacobianMatrix T ξ i 1 • fderiv ℝ (fun η ↦ vhat η 1) ξ +
          vhat ξ 1 • fderiv ℝ (fun η ↦ jacobianMatrix T η i 1) ξ)) ξ := by
    rw [hw_coord i]
    exact ((differentiableAt_jacobianMatrix_entry hT i 0).hasFDerivAt.mul hv0.hasFDerivAt).add
      ((differentiableAt_jacobianMatrix_entry hT i 1).hasFDerivAt.mul hv1.hasFDerivAt)
  rw [jacobianMatrix_apply_eq_fderiv_coord hg i a, hgi_has.fderiv, hwi_has.fderiv]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [fderiv_jacobianDet_apply hT a, ← jacobianMatrix_apply_eq_fderiv_coord hv 0 a,
    ← jacobianMatrix_apply_eq_fderiv_coord hv 1 a]
  fin_cases i <;> fin_cases a <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, w, piolaCorrectionMatrix,
        h0_00, h0_01, h0_10, h0_11, h1_00, h1_01, h1_10, h1_11,
        Matrix.smul_apply, Matrix.mul_apply, Matrix.sub_apply, Matrix.add_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.mulVec,
        dotProduct, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      field_simp [hJ]; rw [hJ_eq]; ring

/-- **Gradient of the Contravariant Piola Transform**: for a $C^2$ mesh transformation $T$ at
$\xi$ with $J(\xi) \neq 0$, local inverse $T^{-1}$ near $T(\xi)$, and differentiable reference
vector field $\hat{v}$ at $\xi$, $\nabla v(T(\xi)) =
J(\xi)^{-1}\mathbf{F}(\xi)(\hat{\nabla}\hat{v}(\xi) -
\hat{\mathbf{B}}(\xi))\mathbf{F}(\xi)^{-1}$. -/
theorem jacobianMatrix_contravariantPiola {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hT : ContDiffAt ℝ 2 T ξ) (hJ : jacobianDet T ξ ≠ 0)
    (hTinv : DifferentiableAt ℝ Tinv (T ξ)) (hLeft : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id)
    (hv : DifferentiableAt ℝ vhat ξ) :
    jacobianMatrix (contravariantPiola T Tinv vhat) (T ξ) =
      (jacobianDet T ξ)⁻¹ •
        (jacobianMatrix T ξ * (jacobianMatrix vhat ξ - piolaCorrectionMatrix T vhat ξ) *
          (jacobianMatrix T ξ)⁻¹) := by
  obtain ⟨hg_diff, hg_jac⟩ := jacobianMatrix_piola_pullback hT hJ hv
  have hEq : contravariantPiola T Tinv vhat =
      (fun η ↦ (jacobianDet T η)⁻¹ • (jacobianMatrix T η *ᵥ vhat η)) ∘ Tinv := rfl
  rw [hEq, jacobianMatrix_comp_inv (hT.differentiableAt two_ne_zero) hTinv hLeft hg_diff,
    hg_jac, Matrix.smul_mul]

/-- When the mesh transformation is affine ($T(\xi) = A\xi + b$), the flattened Hessian and the
Piola curvature correction matrix $\hat{\mathbf{B}}$ vanish identically. -/
theorem piolaCorrectionMatrix_affine_eq_zero (A : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ)
    (vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    piolaCorrectionMatrix (fun η ↦ A *ᵥ η + b) vhat ξ = 0 := by
  let T : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun η ↦ A *ᵥ η + b
  have hjac : ∀ η : Fin 2 → ℝ, jacobianMatrix T η = A := fun η ↦ by
    let L : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) := (Matrix.toLin' A).toContinuousLinearMap
    have hL : HasFDerivAt T L η := by simpa [T, L] using (L.hasFDerivAt (x := η)).add_const b
    ext i j; rw [jacobianMatrix_apply, hL.fderiv]; simp [L]
  have hH : hessianFlat T ξ = 0 := by
    ext i k
    have hconst : ∀ j : Fin 2, (fun η ↦ jacobianMatrix T η i j) = fun _ ↦ A i j := fun j ↦ by
      ext η; rw [hjac]
    fin_cases k
    · rw [Fin.zero_eta, hessianFlat_apply_zero, hconst 0, fderiv_const_apply]; rfl
    · rw [Fin.mk_one, hessianFlat_apply_one, hconst 1, fderiv_const_apply]; rfl
    · change hessianFlat T ξ i 2 = 0
      rw [hessianFlat_apply_two, hconst 1, fderiv_const_apply]; rfl
  rw [piolaCorrectionMatrix_def, hH]; ext i j; fin_cases i <;> fin_cases j <;> simp

/-- **The Piola Identity**: for every planar transformation $T$, reference vector field $\hat{v}$,
and point $\xi$, the curvature correction matrix has zero trace:
$\mathrm{tr}(\hat{\mathbf{B}}(\xi)) = 0$. -/
@[simp] theorem trace_piolaCorrectionMatrix (T vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (ξ : Fin 2 → ℝ) :
    (piolaCorrectionMatrix T vhat ξ).trace = 0 := by
  rw [Matrix.trace_fin_two]; simp [piolaCorrectionMatrix]; ring

/-- Frobenius contraction transformation for the contravariant Piola gradient:
$(\nabla v(T(\xi)) : \mathbf{E})\,J(\xi) = (\hat{\nabla}\hat{v}(\xi) - \hat{\mathbf{B}}(\xi)) :
(\mathbf{F}(\xi)^{\mathsf{T}}\mathbf{E}\mathbf{F}(\xi)^{-\mathsf{T}})$. -/
theorem frobInner_jacobianMatrix_contravariantPiola {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {ξ : Fin 2 → ℝ} (hT : ContDiffAt ℝ 2 T ξ) (hJ : jacobianDet T ξ ≠ 0)
    (hTinv : DifferentiableAt ℝ Tinv (T ξ)) (hLeft : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id)
    (hv : DifferentiableAt ℝ vhat ξ) (E : Matrix (Fin 2) (Fin 2) ℝ) :
    frobInner (jacobianMatrix (contravariantPiola T Tinv vhat) (T ξ)) E * jacobianDet T ξ =
      frobInner (jacobianMatrix vhat ξ - piolaCorrectionMatrix T vhat ξ)
        ((jacobianMatrix T ξ)ᵀ * E * (jacobianMatrix T ξ)⁻¹ᵀ) := by
  rw [jacobianMatrix_contravariantPiola hT hJ hTinv hLeft hv]
  set M := jacobianMatrix vhat ξ - piolaCorrectionMatrix T vhat ξ
  set F := jacobianMatrix T ξ
  rw [frobInner_eq_trace_mul_transpose, frobInner_eq_trace_mul_transpose,
    Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm (jacobianDet T ξ)⁻¹,
    mul_assoc, inv_mul_cancel₀ hJ, mul_one]
  have htr : ((Fᵀ * E * F⁻¹ᵀ)ᵀ) = F⁻¹ * Eᵀ * F := by simp [Matrix.transpose_mul, Matrix.mul_assoc]
  rw [htr, Matrix.mul_assoc F M F⁻¹, Matrix.mul_assoc F (M * F⁻¹) Eᵀ,
    Matrix.trace_mul_comm F (M * F⁻¹ * Eᵀ)]
  simp [Matrix.mul_assoc]

/-- **Divergence of the Contravariant Piola Transform**:
$\nabla \cdot v(T(\xi)) = J(\xi)^{-1}\,\hat{\nabla} \cdot \hat{v}(\xi)$. -/
theorem div2D_contravariantPiola {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} {ξ : Fin 2 → ℝ}
    (hT : ContDiffAt ℝ 2 T ξ) (hJ : jacobianDet T ξ ≠ 0)
    (hTinv : DifferentiableAt ℝ Tinv (T ξ)) (hLeft : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id)
    (hv : DifferentiableAt ℝ vhat ξ) :
    div2D (contravariantPiola T Tinv vhat) (T ξ) = (jacobianDet T ξ)⁻¹ * div2D vhat ξ := by
  have hunit : IsUnit (jacobianMatrix T ξ).det := isUnit_iff_ne_zero.mpr hJ
  have hfrob := frobInner_jacobianMatrix_contravariantPiola hT hJ hTinv hLeft hv 1
  have hF : (jacobianMatrix T ξ)ᵀ * 1 * (jacobianMatrix T ξ)⁻¹ᵀ = 1 := by
    rw [Matrix.mul_one, Matrix.transpose_nonsing_inv,
      Matrix.mul_nonsing_inv _ (Matrix.isUnit_det_transpose _ hunit)]
  rw [frobInner_one_right, trace_jacobianMatrix, hF, frobInner_one_right,
    Matrix.trace_sub, trace_piolaCorrectionMatrix, sub_zero, trace_jacobianMatrix] at hfrob
  exact (eq_inv_mul_iff_mul_eq₀ hJ).mpr (by linarith)

/-! ### 2. Integral Transformations for Mixed Weak Forms -/

/-- Gradient-dot mixed weak-form integral invariance: for a scalar field $u = \hat{u} \circ T^{-1}$
and a contravariant Piola vector field $v = J^{-1}\mathbf{F}\hat{v} \circ T^{-1}$ on an
orientation-preserving element $K = T(\hat{K})$,
$\int_{T(\hat{K})} \nabla u \cdot v\,dx =
\int_{\hat{K}} \hat{\nabla}\hat{u} \cdot \hat{v}\,d\xi$. -/
theorem integral_grad2D_dot_contravariantPiola {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Khat : Set (Fin 2 → ℝ)} (hOpen : IsOpen Khat) (hT : ∀ ξ ∈ Khat, DifferentiableAt ℝ T ξ)
    (hTinv : ∀ ξ ∈ Khat, DifferentiableAt ℝ Tinv (T ξ)) (hLeft : ∀ ξ ∈ Khat, Tinv (T ξ) = ξ)
    (hPos : ∀ ξ ∈ Khat, 0 < jacobianDet T ξ)
    {uhat : (Fin 2 → ℝ) → ℝ} (hu : ∀ ξ ∈ Khat, DifferentiableAt ℝ uhat ξ)
    (vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) :
    (∫ x in T '' Khat, grad2D (uhat ∘ Tinv) x ⬝ᵥ contravariantPiola T Tinv vhat x) =
      ∫ ξ in Khat, grad2D uhat ξ ⬝ᵥ vhat ξ := by
  have hinj : Set.InjOn T Khat := fun ξ₁ h₁ ξ₂ h₂ hEq ↦ by rw [← hLeft ξ₁ h₁, ← hLeft ξ₂ h₂, hEq]
  have hf' : ∀ ξ ∈ Khat, HasFDerivWithinAt T (fderiv ℝ T ξ) Khat ξ :=
    fun ξ hξ ↦ (hT ξ hξ).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hOpen.measurableSet hf' hinj
    (fun x ↦ grad2D (uhat ∘ Tinv) x ⬝ᵥ contravariantPiola T Tinv vhat x)]
  refine setIntegral_congr_fun hOpen.measurableSet fun ξ hξ ↦ ?_
  have hEv : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id :=
    Filter.eventually_of_mem (hOpen.mem_nhds hξ) fun η hη ↦ hLeft η hη
  have hJne : jacobianDet T ξ ≠ 0 := (hPos ξ hξ).ne'
  have hunit : IsUnit (jacobianMatrix T ξ).det := isUnit_iff_ne_zero.mpr hJne
  rw [fderiv_det_eq_jacobianDet, abs_of_pos (hPos ξ hξ),
    grad2D_comp_inv (hT ξ hξ) (hTinv ξ hξ) hEv (hu ξ hξ),
    contravariantPiola_apply_of_left_inv (hLeft ξ hξ), dotProduct_smul, smul_smul,
    mul_inv_cancel₀ hJne, one_smul, Matrix.dotProduct_mulVec, Matrix.mulVec_transpose,
    Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hunit, Matrix.vecMul_one]

/-- Scalar-divergence mixed weak-form integral invariance: for a scalar field
$u = \hat{u} \circ T^{-1}$ and a contravariant Piola vector field $v$ on an orientation-preserving
$C^2$ element $K = T(\hat{K})$, $\int_{T(\hat{K})} u\,(\nabla \cdot v)\,dx =
\int_{\hat{K}} \hat{u}\,(\hat{\nabla} \cdot \hat{v})\,d\xi$. -/
theorem integral_mul_div2D_contravariantPiola {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Khat : Set (Fin 2 → ℝ)} (hOpen : IsOpen Khat) (hT : ∀ ξ ∈ Khat, ContDiffAt ℝ 2 T ξ)
    (hTinv : ∀ ξ ∈ Khat, DifferentiableAt ℝ Tinv (T ξ)) (hLeft : ∀ ξ ∈ Khat, Tinv (T ξ) = ξ)
    (hPos : ∀ ξ ∈ Khat, 0 < jacobianDet T ξ) (uhat : (Fin 2 → ℝ) → ℝ)
    {vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hv : ∀ ξ ∈ Khat, DifferentiableAt ℝ vhat ξ) :
    (∫ x in T '' Khat, (uhat ∘ Tinv) x * div2D (contravariantPiola T Tinv vhat) x) =
      ∫ ξ in Khat, uhat ξ * div2D vhat ξ := by
  have hinj : Set.InjOn T Khat := fun ξ₁ h₁ ξ₂ h₂ hEq ↦ by rw [← hLeft ξ₁ h₁, ← hLeft ξ₂ h₂, hEq]
  have hf' : ∀ ξ ∈ Khat, HasFDerivWithinAt T (fderiv ℝ T ξ) Khat ξ :=
    fun ξ hξ ↦ ((hT ξ hξ).differentiableAt two_ne_zero).hasFDerivAt.hasFDerivWithinAt
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hOpen.measurableSet hf' hinj
    (fun x ↦ (uhat ∘ Tinv) x * div2D (contravariantPiola T Tinv vhat) x)]
  refine setIntegral_congr_fun hOpen.measurableSet fun ξ hξ ↦ ?_
  have hEv : (fun η ↦ Tinv (T η)) =ᶠ[𝓝 ξ] id :=
    Filter.eventually_of_mem (hOpen.mem_nhds hξ) fun η hη ↦ hLeft η hη
  have hJne : jacobianDet T ξ ≠ 0 := (hPos ξ hξ).ne'
  rw [fderiv_det_eq_jacobianDet, abs_of_pos (hPos ξ hξ), Function.comp_apply, hLeft ξ hξ,
    div2D_contravariantPiola (hT ξ hξ) hJne (hTinv ξ hξ) hEv (hv ξ hξ), smul_eq_mul]
  calc
    jacobianDet T ξ * (uhat ξ * ((jacobianDet T ξ)⁻¹ * div2D vhat ξ))
      = (jacobianDet T ξ * (jacobianDet T ξ)⁻¹) * (uhat ξ * div2D vhat ξ) := by ring
    _ = uhat ξ * div2D vhat ξ := by rw [mul_inv_cancel₀ hJne, one_mul]

/-- Combined divergence-product integral invariance: combining the gradient-dot and
scalar-divergence integral transformations preserves the divergence-product volume integrand
$\int_K (\nabla u \cdot v + u \nabla \cdot v)\,dx =
\int_{\hat{K}} (\hat{\nabla}\hat{u} \cdot \hat{v} + \hat{u} \hat{\nabla} \cdot \hat{v})\,d\xi$. -/
theorem integral_grad2D_dot_add_mul_div2D_contravariantPiola {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    {Khat : Set (Fin 2 → ℝ)} (hOpen : IsOpen Khat) (hT : ∀ ξ ∈ Khat, ContDiffAt ℝ 2 T ξ)
    (hTinv : ∀ ξ ∈ Khat, DifferentiableAt ℝ Tinv (T ξ)) (hLeft : ∀ ξ ∈ Khat, Tinv (T ξ) = ξ)
    (hPos : ∀ ξ ∈ Khat, 0 < jacobianDet T ξ)
    {uhat : (Fin 2 → ℝ) → ℝ} (hu : ∀ ξ ∈ Khat, DifferentiableAt ℝ uhat ξ)
    {vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (hv : ∀ ξ ∈ Khat, DifferentiableAt ℝ vhat ξ)
    (hi1 : IntegrableOn (fun x ↦ grad2D (uhat ∘ Tinv) x ⬝ᵥ contravariantPiola T Tinv vhat x)
      (T '' Khat))
    (hi2 : IntegrableOn (fun x ↦ (uhat ∘ Tinv) x * div2D (contravariantPiola T Tinv vhat) x)
      (T '' Khat))
    (hi1' : IntegrableOn (fun ξ ↦ grad2D uhat ξ ⬝ᵥ vhat ξ) Khat)
    (hi2' : IntegrableOn (fun ξ ↦ uhat ξ * div2D vhat ξ) Khat) :
    (∫ x in T '' Khat, grad2D (uhat ∘ Tinv) x ⬝ᵥ contravariantPiola T Tinv vhat x +
        (uhat ∘ Tinv) x * div2D (contravariantPiola T Tinv vhat) x) =
      ∫ ξ in Khat, grad2D uhat ξ ⬝ᵥ vhat ξ + uhat ξ * div2D vhat ξ := by
  rw [integral_add hi1 hi2, integral_add hi1' hi2',
    integral_grad2D_dot_contravariantPiola hOpen (fun ξ hξ ↦ (hT ξ hξ).differentiableAt two_ne_zero)
      hTinv hLeft hPos hu vhat,
    integral_mul_div2D_contravariantPiola hOpen hT hTinv hLeft hPos uhat hv]

/-- Counterclockwise unit-speed parameterization of the four boundary edges of $[0, 1]^2$:
bottom (`0`), right (`1`), top (`2`), and left (`3`). -/
def edgeParam (e : Fin 4) (t : ℝ) : Fin 2 → ℝ :=
  match e with
  | ⟨0, _⟩ => ![t, 0] | ⟨1, _⟩ => ![1, t] | ⟨2, _⟩ => ![1 - t, 1] | ⟨3, _⟩ => ![0, 1 - t]

theorem edgeParam_def (e : Fin 4) (t : ℝ) :
    edgeParam e t = match e with
      | ⟨0, _⟩ => ![t, 0] | ⟨1, _⟩ => ![1, t] | ⟨2, _⟩ => ![1 - t, 1] | ⟨3, _⟩ => ![0, 1 - t] :=
  rfl

@[simp] theorem edgeParam_zero (t : ℝ) : edgeParam 0 t = ![t, 0] := rfl
@[simp] theorem edgeParam_one (t : ℝ) : edgeParam 1 t = ![1, t] := rfl
@[simp] theorem edgeParam_two (t : ℝ) : edgeParam 2 t = ![1 - t, 1] := rfl
@[simp] theorem edgeParam_three (t : ℝ) : edgeParam 3 t = ![0, 1 - t] := rfl

/-- Constant counterclockwise unit tangent vector along edge `e` of $[0, 1]^2$. -/
def refEdgeTangent (e : Fin 4) : Fin 2 → ℝ :=
  match e with
  | ⟨0, _⟩ => ![1, 0] | ⟨1, _⟩ => ![0, 1] | ⟨2, _⟩ => ![-1, 0] | ⟨3, _⟩ => ![0, -1]

theorem refEdgeTangent_def (e : Fin 4) :
    refEdgeTangent e = match e with
      | ⟨0, _⟩ => ![1, 0] | ⟨1, _⟩ => ![0, 1] | ⟨2, _⟩ => ![-1, 0] | ⟨3, _⟩ => ![0, -1] := rfl

@[simp] theorem refEdgeTangent_zero : refEdgeTangent 0 = ![1, 0] := rfl
@[simp] theorem refEdgeTangent_one : refEdgeTangent 1 = ![0, 1] := rfl
@[simp] theorem refEdgeTangent_two : refEdgeTangent 2 = ![-1, 0] := rfl
@[simp] theorem refEdgeTangent_three : refEdgeTangent 3 = ![0, -1] := rfl

/-- Constant outward unit normal vector $\hat{\mathbf{n}}$ along edge `e` of $[0, 1]^2$. -/
def refEdgeOutwardNormal (e : Fin 4) : Fin 2 → ℝ :=
  match e with
  | ⟨0, _⟩ => ![0, -1] | ⟨1, _⟩ => ![1, 0] | ⟨2, _⟩ => ![0, 1] | ⟨3, _⟩ => ![-1, 0]

theorem refEdgeOutwardNormal_def (e : Fin 4) :
    refEdgeOutwardNormal e = match e with
      | ⟨0, _⟩ => ![0, -1] | ⟨1, _⟩ => ![1, 0] | ⟨2, _⟩ => ![0, 1] | ⟨3, _⟩ => ![-1, 0] := rfl

@[simp] theorem refEdgeOutwardNormal_zero : refEdgeOutwardNormal 0 = ![0, -1] := rfl
@[simp] theorem refEdgeOutwardNormal_one : refEdgeOutwardNormal 1 = ![1, 0] := rfl
@[simp] theorem refEdgeOutwardNormal_two : refEdgeOutwardNormal 2 = ![0, 1] := rfl
@[simp] theorem refEdgeOutwardNormal_three : refEdgeOutwardNormal 3 = ![-1, 0] := rfl

/-- Quarter-turn clockwise rotation $w \mapsto w \times \hat{\mathbf{e}}_3 = (w_2, -w_1)$ in
$\mathbb{R}^2$. -/
def rotCW (w : Fin 2 → ℝ) : Fin 2 → ℝ := ![w 1, -w 0]

theorem rotCW_def (w : Fin 2 → ℝ) : rotCW w = ![w 1, -w 0] := rfl
@[simp] theorem rotCW_apply_zero (w : Fin 2 → ℝ) : rotCW w 0 = w 1 := rfl
@[simp] theorem rotCW_apply_one (w : Fin 2 → ℝ) : rotCW w 1 = -w 0 := rfl

theorem dotProduct_rotCW_self (w : Fin 2 → ℝ) : w ⬝ᵥ rotCW w = 0 := by
  simp [dotProduct, Fin.sum_univ_two]; ring

theorem rotCW_dotProduct_self (w : Fin 2 → ℝ) : rotCW w ⬝ᵥ w = 0 := by
  simp [dotProduct, Fin.sum_univ_two]; ring

theorem rotCW_dotProduct_rotCW (u v : Fin 2 → ℝ) : rotCW u ⬝ᵥ rotCW v = u ⬝ᵥ v := by
  simp [dotProduct, Fin.sum_univ_two]; ring

@[simp] theorem rotCW_refEdgeTangent (e : Fin 4) :
    rotCW (refEdgeTangent e) = refEdgeOutwardNormal e := by
  fin_cases e <;> ext i <;> fin_cases i <;> simp

/-- Arc-length speed $\mathrm{d}s / \mathrm{d}t = \|\mathbf{F}(\gamma_e(t))\hat{\tau}_e\|_2$ along
the image of edge `e` under a planar element transformation $T$. -/
def physEdgeSpeed (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (e : Fin 4) (t : ℝ) : ℝ :=
  Real.sqrt ((jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e) ⬝ᵥ
    (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e))

theorem physEdgeSpeed_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (e : Fin 4) (t : ℝ) :
    physEdgeSpeed T e t = Real.sqrt ((jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e) ⬝ᵥ
      (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e)) := rfl

/-- Physical outward unit normal vector $\mathbf{n} =
(\mathbf{F}\hat{\tau}_e \times \hat{\mathbf{e}}_3) / \|\mathbf{F}\hat{\tau}_e\|_2$ along the image
of edge `e` under a planar element transformation $T$. -/
def physEdgeOutwardNormal (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (e : Fin 4) (t : ℝ) : Fin 2 → ℝ :=
  (physEdgeSpeed T e t)⁻¹ • rotCW (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e)

theorem physEdgeOutwardNormal_def (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (e : Fin 4) (t : ℝ) :
    physEdgeOutwardNormal T e t =
      (physEdgeSpeed T e t)⁻¹ • rotCW (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e) := rfl

private lemma hasDerivAt_fin2 {f : ℝ → Fin 2 → ℝ} {v : Fin 2 → ℝ} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (v 0) t) (h1 : HasDerivAt (fun s ↦ f s 1) (v 1) t) :
    HasDerivAt f v t := by
  have h : ContinuousLinearMap.toSpanSingleton ℝ v =
      ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.toSpanSingleton ℝ (v i) := by
    ext i; simp
  rw [hasDerivAt_iff_hasFDerivAt, h, hasFDerivAt_pi]; intro i; fin_cases i
  exacts [h0.hasFDerivAt, h1.hasFDerivAt]

/-- The derivative of `edgeParam e` is the constant unit tangent vector `refEdgeTangent e`. -/
theorem hasDerivAt_edgeParam (e : Fin 4) (t : ℝ) :
    HasDerivAt (edgeParam e) (refEdgeTangent e) t := by
  fin_cases e
  · exact hasDerivAt_fin2 (hasDerivAt_id t) (hasDerivAt_const t 0)
  · exact hasDerivAt_fin2 (hasDerivAt_const t 1) (hasDerivAt_id t)
  · exact hasDerivAt_fin2 (by simpa using (hasDerivAt_id t).const_sub 1) (hasDerivAt_const t 1)
  · exact hasDerivAt_fin2 (hasDerivAt_const t 0) (by simpa using (hasDerivAt_id t).const_sub 1)

/-- Chain rule along a mapped reference edge: the velocity of $s \mapsto T(\gamma_e(s))$ at $t$
equals $\mathbf{F}(\gamma_e(t))\hat{\tau}_e$. -/
theorem hasDerivAt_comp_edgeParam {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (e : Fin 4) {t : ℝ}
    (hT : DifferentiableAt ℝ T (edgeParam e t)) :
    HasDerivAt (fun s ↦ T (edgeParam e s))
      (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e) t := by
  rw [jacobianMatrix_mulVec]; exact hT.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_edgeParam e t)

/-- Two-dimensional algebraic Nanson identity: for invertible $F \in \mathbb{R}^{2 \times 2}$ and
$\tau \in \mathbb{R}^2$,
$\mathrm{rotCW}(F\tau) = (\det F)\, F^{-\mathsf{T}} (\mathrm{rotCW}\,\tau)$. -/
theorem rotCW_mulVec_eq_det_smul_invTranspose_mulVec_rotCW {F : Matrix (Fin 2) (Fin 2) ℝ}
    (hF : F.det ≠ 0) (τ : Fin 2 → ℝ) :
    rotCW (F *ᵥ τ) = F.det • (F⁻¹ᵀ *ᵥ rotCW τ) := by
  have h : Fᵀ *ᵥ rotCW (F *ᵥ τ) = F.det • rotCW τ := by
    ext i; fin_cases i <;>
      (simp [rotCW, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.det_fin_two]; ring)
  rw [← Matrix.one_mulVec (rotCW (F *ᵥ τ)), ← Matrix.transpose_one,
    ← Matrix.mul_nonsing_inv F (isUnit_iff_ne_zero.mpr hF), Matrix.transpose_mul,
    ← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul]

/-- The arc-length speed along a mapped edge is strictly positive wherever the Jacobian
determinant is nonzero. -/
theorem physEdgeSpeed_pos {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (e : Fin 4) {t : ℝ}
    (hJ : jacobianDet T (edgeParam e t) ≠ 0) : 0 < physEdgeSpeed T e t := by
  rw [physEdgeSpeed_def]
  set w := jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e with hw_def
  have hw_ne : w ≠ 0 := fun hw0 ↦ by
    have hτ0 : refEdgeTangent e = 0 := by
      rw [← Matrix.one_mulVec (refEdgeTangent e),
        ← Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ), ← Matrix.mulVec_mulVec,
        ← hw_def, hw0, Matrix.mulVec_zero]
    have hτ1 : refEdgeTangent e ⬝ᵥ refEdgeTangent e = 1 := by
      fin_cases e <;> simp [dotProduct, Fin.sum_univ_two]
    rw [hτ0, zero_dotProduct] at hτ1; exact zero_ne_one hτ1
  refine Real.sqrt_pos.mpr ?_
  have hnot : ¬ (w 0 = 0 ∧ w 1 = 0) := fun ⟨h0, h1⟩ ↦
    hw_ne (by ext i; fin_cases i <;> assumption)
  rw [dotProduct, Fin.sum_univ_two]
  rcases not_and_or.mp hnot with h0 | h1
  · linarith [mul_self_pos.mpr h0, mul_self_nonneg (w 1)]
  · linarith [mul_self_nonneg (w 0), mul_self_pos.mpr h1]

/-- The physical outward normal `physEdgeOutwardNormal T e t` has unit Euclidean length wherever
the Jacobian determinant is nonzero. -/
theorem physEdgeOutwardNormal_dot_self {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (e : Fin 4) {t : ℝ}
    (hJ : jacobianDet T (edgeParam e t) ≠ 0) :
    physEdgeOutwardNormal T e t ⬝ᵥ physEdgeOutwardNormal T e t = 1 := by
  have hs := physEdgeSpeed_pos e hJ
  have hnn : 0 ≤ (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e) ⬝ᵥ
      (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e) := by
    rw [dotProduct, Fin.sum_univ_two]; exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  rw [physEdgeOutwardNormal_def, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
    rotCW_dotProduct_rotCW, ← Real.sq_sqrt hnn, ← physEdgeSpeed_def]
  field_simp [hs.ne']

/-- The physical outward normal is orthogonal to the physical edge tangent vector. -/
theorem physEdgeOutwardNormal_dot_tangent {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (e : Fin 4) (t : ℝ) :
    physEdgeOutwardNormal T e t ⬝ᵥ
      (jacobianMatrix T (edgeParam e t) *ᵥ refEdgeTangent e) = 0 := by
  rw [physEdgeOutwardNormal_def, smul_dotProduct, rotCW_dotProduct_self, smul_zero]

/-- Nanson's surface-element formula along a mapped edge:
$\mathbf{n}\,\mathrm{d}s / \mathrm{d}t = J\,\mathbf{F}^{-\mathsf{T}}\hat{\mathbf{n}}$. -/
theorem physEdgeSpeed_smul_physEdgeOutwardNormal {T : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (e : Fin 4)
    {t : ℝ} (hJ : jacobianDet T (edgeParam e t) ≠ 0) :
    physEdgeSpeed T e t • physEdgeOutwardNormal T e t =
      jacobianDet T (edgeParam e t) •
        ((jacobianMatrix T (edgeParam e t))⁻¹ᵀ *ᵥ refEdgeOutwardNormal e) := by
  rw [physEdgeOutwardNormal_def, smul_smul, mul_inv_cancel₀ (physEdgeSpeed_pos e hJ).ne', one_smul,
    rotCW_mulVec_eq_det_smul_invTranspose_mulVec_rotCW hJ, rotCW_refEdgeTangent]; rfl

/-- Pointwise normal-flux invariance under the contravariant Piola transform:
$(v(T(\gamma_e(t))) \cdot \mathbf{n}(t))\,(\mathrm{d}s / \mathrm{d}t) =
\hat{v}(\gamma_e(t)) \cdot \hat{\mathbf{n}}_e$. -/
theorem contravariantPiola_dot_physEdgeOutwardNormal_mul_speed
    {T Tinv vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)} (e : Fin 4) {t : ℝ}
    (hJ : jacobianDet T (edgeParam e t) ≠ 0) (hpt : Tinv (T (edgeParam e t)) = edgeParam e t) :
    (contravariantPiola T Tinv vhat (T (edgeParam e t)) ⬝ᵥ physEdgeOutwardNormal T e t) *
        physEdgeSpeed T e t = vhat (edgeParam e t) ⬝ᵥ refEdgeOutwardNormal e := by
  rw [mul_comm, ← smul_eq_mul, ← dotProduct_smul, physEdgeSpeed_smul_physEdgeOutwardNormal e hJ,
    contravariantPiola_apply_of_left_inv hpt, smul_dotProduct, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hJ, one_mul, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose, Matrix.transpose_transpose, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hJ), Matrix.one_mulVec]

/-- Single-edge normal-flux integral invariance under the contravariant Piola transform:
$\int_0^1 u(T(\gamma_e(t)))\,(v(T(\gamma_e(t))) \cdot \mathbf{n}(t))\,(\mathrm{d}s/\mathrm{d}t)
\,\mathrm{d}t = \int_0^1 \hat{u}(\gamma_e(t))\,(\hat{v}(\gamma_e(t)) \cdot \hat{\mathbf{n}}_e)
\,\mathrm{d}t$. -/
theorem edgeIntegral_contravariantPiola {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (uhat : (Fin 2 → ℝ) → ℝ) (vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ)) (e : Fin 4)
    (hJ : ∀ t ∈ Set.uIcc (0 : ℝ) 1, jacobianDet T (edgeParam e t) ≠ 0)
    (hLeft : ∀ t ∈ Set.uIcc (0 : ℝ) 1, Tinv (T (edgeParam e t)) = edgeParam e t) :
    (∫ t in (0 : ℝ)..1, (uhat ∘ Tinv) (T (edgeParam e t)) *
        (contravariantPiola T Tinv vhat (T (edgeParam e t)) ⬝ᵥ physEdgeOutwardNormal T e t) *
        physEdgeSpeed T e t) =
      ∫ t in (0 : ℝ)..1, uhat (edgeParam e t) * (vhat (edgeParam e t) ⬝ᵥ refEdgeOutwardNormal e) :=
  intervalIntegral.integral_congr fun t ht ↦ by
    rw [mul_assoc, Function.comp_apply, hLeft t ht,
      contravariantPiola_dot_physEdgeOutwardNormal_mul_speed e (hJ t ht) (hLeft t ht)]

/-- Boundary normal-flux integral invariance under the contravariant Piola transform over the four
mapped edges of $[0, 1]^2$:
$\int_{\partial K} u\,v \cdot \mathbf{n}\,\mathrm{d}s =
\int_{\partial \hat{K}} \hat{u}\,\hat{v} \cdot \hat{\mathbf{n}}\,\mathrm{d}\hat{s}$. -/
theorem boundaryIntegral_contravariantPiola {T Tinv : (Fin 2 → ℝ) → (Fin 2 → ℝ)}
    (uhat : (Fin 2 → ℝ) → ℝ) (vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ))
    (hJ : ∀ e : Fin 4, ∀ t ∈ Set.uIcc (0 : ℝ) 1, jacobianDet T (edgeParam e t) ≠ 0)
    (hLeft : ∀ e : Fin 4, ∀ t ∈ Set.uIcc (0 : ℝ) 1, Tinv (T (edgeParam e t)) = edgeParam e t) :
    (∑ e : Fin 4, ∫ t in (0 : ℝ)..1, (uhat ∘ Tinv) (T (edgeParam e t)) *
        (contravariantPiola T Tinv vhat (T (edgeParam e t)) ⬝ᵥ physEdgeOutwardNormal T e t) *
        physEdgeSpeed T e t) =
      ∑ e : Fin 4, ∫ t in (0 : ℝ)..1,
        uhat (edgeParam e t) * (vhat (edgeParam e t) ⬝ᵥ refEdgeOutwardNormal e) :=
  Finset.sum_congr rfl fun e _ ↦ edgeIntegral_contravariantPiola uhat vhat e (hJ e) (hLeft e)

/-! ### 3. Non-Vacuous Curved Quadrilateral Element Witness -/

/-- The open reference unit square $\hat{K}^\circ = (0, 1)^2 \subset \mathbb{R}^2$. -/
def openUnitSquare2D : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1

theorem openUnitSquare2D_def :
    openUnitSquare2D = Set.pi Set.univ fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) 1 := rfl

@[simp, grind =] theorem mem_openUnitSquare2D_iff (ξ : Fin 2 → ℝ) :
    ξ ∈ openUnitSquare2D ↔ (0 < ξ 0 ∧ ξ 0 < 1) ∧ (0 < ξ 1 ∧ ξ 1 < 1) := by
  simp [openUnitSquare2D, Fin.forall_fin_two]

/-- Non-affine bilinear curved-element transformation
$T(\xi, \eta) = (\xi, \eta + \frac{1}{4}\xi\eta)$ mapping $(0, 1)^2$ onto a curved trapezoidal
quadrilateral element. -/
def shearedQuadMap (ξ : Fin 2 → ℝ) : Fin 2 → ℝ := ![ξ 0, ξ 1 + (4 : ℝ)⁻¹ * ξ 0 * ξ 1]

theorem shearedQuadMap_def (ξ : Fin 2 → ℝ) :
    shearedQuadMap ξ = ![ξ 0, ξ 1 + (4 : ℝ)⁻¹ * ξ 0 * ξ 1] := rfl

@[simp] theorem shearedQuadMap_apply_zero (ξ : Fin 2 → ℝ) : shearedQuadMap ξ 0 = ξ 0 := rfl

@[simp] theorem shearedQuadMap_apply_one (ξ : Fin 2 → ℝ) :
    shearedQuadMap ξ 1 = ξ 1 + (4 : ℝ)⁻¹ * ξ 0 * ξ 1 := rfl

/-- Exact closed-form inverse $T^{-1}(x, y) = (x, y / (1 + x / 4))$ of `shearedQuadMap` on the
half-plane $x > -4$. -/
def shearedQuadInv (x : Fin 2 → ℝ) : Fin 2 → ℝ := ![x 0, x 1 / (1 + (4 : ℝ)⁻¹ * x 0)]

theorem shearedQuadInv_def (x : Fin 2 → ℝ) :
    shearedQuadInv x = ![x 0, x 1 / (1 + (4 : ℝ)⁻¹ * x 0)] := rfl

@[simp] theorem shearedQuadInv_apply_zero (x : Fin 2 → ℝ) : shearedQuadInv x 0 = x 0 := rfl

@[simp] theorem shearedQuadInv_apply_one (x : Fin 2 → ℝ) :
    shearedQuadInv x 1 = x 1 / (1 + (4 : ℝ)⁻¹ * x 0) := rfl

private lemma hasFDerivAt_coord2D (i : Fin 2) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun η : Fin 2 → ℝ ↦ η i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) ξ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i).hasFDerivAt

private lemma jacobianMatrix_shearedQuadMap (ξ : Fin 2 → ℝ) :
    jacobianMatrix shearedQuadMap ξ =
      Matrix.of ![![1, 0], ![(4 : ℝ)⁻¹ * ξ 1, 1 + (4 : ℝ)⁻¹ * ξ 0]] := by
  have h0 := hasFDerivAt_coord2D 0 ξ
  have h1 := hasFDerivAt_coord2D 1 ξ
  have hq1 : HasFDerivAt (fun η : Fin 2 → ℝ ↦ shearedQuadMap η 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
        (((4 : ℝ)⁻¹ * ξ 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 1 +
          ξ 1 • ((4 : ℝ)⁻¹ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0))) ξ :=
    h1.fun_add ((h0.const_mul (4 : ℝ)⁻¹).fun_mul h1)
  have hdiff : DifferentiableAt ℝ shearedQuadMap ξ := differentiableAt_pi.mpr fun i ↦ by
    fin_cases i; exacts [h0.differentiableAt, hq1.differentiableAt]
  ext i j; rw [jacobianMatrix_apply_eq_fderiv_coord hdiff i j]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  · change fderiv ℝ (fun η : Fin 2 → ℝ ↦ η 0) ξ (Pi.single 0 1) = 1; rw [h0.fderiv]; simp
  · change fderiv ℝ (fun η : Fin 2 → ℝ ↦ η 0) ξ (Pi.single 1 1) = 0; rw [h0.fderiv]; simp
  · rw [hq1.fderiv]; simp; ring
  · rw [hq1.fderiv]; simp

/-- Joint intended-domain witness verifying that the non-affine bilinear element map
`shearedQuadMap` and its closed-form inverse `shearedQuadInv` simultaneously satisfy all
smoothness, positive-Jacobian, non-vanishing curvature (`piolaCorrectionMatrix ≠ 0`), trace-free
Piola identity, gradient/divergence transformation, and strictly positive reference/physical
integral identities on $\hat{K}^\circ = (0, 1)^2$. -/
theorem shearedQuad_curved_element_witness :
    IsOpen openUnitSquare2D ∧ (∀ ξ ∈ openUnitSquare2D, ContDiffAt ℝ 2 shearedQuadMap ξ) ∧
    (∀ ξ ∈ openUnitSquare2D, DifferentiableAt ℝ shearedQuadInv (shearedQuadMap ξ)) ∧
    (∀ ξ ∈ openUnitSquare2D, shearedQuadInv (shearedQuadMap ξ) = ξ) ∧
    (∀ ξ ∈ openUnitSquare2D, 0 < jacobianDet shearedQuadMap ξ) ∧
    (let vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![1 + ξ 0, ξ 1]
     let uhat : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 0 + ξ 1
     let ξ₀ : Fin 2 → ℝ := ![(2 : ℝ)⁻¹, (2 : ℝ)⁻¹]
     ξ₀ ∈ openUnitSquare2D ∧ piolaCorrectionMatrix shearedQuadMap vhat ξ₀ ≠ 0 ∧
     (piolaCorrectionMatrix shearedQuadMap vhat ξ₀).trace = 0 ∧
     div2D (contravariantPiola shearedQuadMap shearedQuadInv vhat) (shearedQuadMap ξ₀) =
       (jacobianDet shearedQuadMap ξ₀)⁻¹ * div2D vhat ξ₀ ∧
     0 < (∫ ξ in openUnitSquare2D, uhat ξ * div2D vhat ξ) ∧
     (∫ x in shearedQuadMap '' openUnitSquare2D, (uhat ∘ shearedQuadInv) x *
        div2D (contravariantPiola shearedQuadMap shearedQuadInv vhat) x) =
       ∫ ξ in openUnitSquare2D, uhat ξ * div2D vhat ξ) := by
  have hOpen : IsOpen openUnitSquare2D := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hC2 : ∀ ξ ∈ openUnitSquare2D, ContDiffAt ℝ 2 shearedQuadMap ξ := fun ξ _ ↦ by
    rw [contDiffAt_pi]; intro i; fin_cases i
    · exact contDiffAt_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0 ξ
    · change ContDiffAt ℝ 2 (fun η : Fin 2 → ℝ ↦ η 1 + (4 : ℝ)⁻¹ * η 0 * η 1) ξ
      exact (contDiffAt_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1 ξ).add ((contDiffAt_const.mul
        (contDiffAt_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0 ξ)).mul
        (contDiffAt_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1 ξ))
  have hDenomPos : ∀ ξ ∈ openUnitSquare2D, 0 < 1 + (4 : ℝ)⁻¹ * shearedQuadMap ξ 0 := fun ξ hξ ↦ by
    rw [mem_openUnitSquare2D_iff] at hξ; simp only [shearedQuadMap_apply_zero]; linarith [hξ.1.1]
  have hInvDiff : ∀ ξ ∈ openUnitSquare2D, DifferentiableAt ℝ shearedQuadInv (shearedQuadMap ξ) := by
    intro ξ hξ; rw [differentiableAt_pi]; intro i; fin_cases i
    · exact differentiableAt_apply 0 (shearedQuadMap ξ)
    · change DifferentiableAt ℝ (fun x ↦ x 1 * (1 + (4 : ℝ)⁻¹ * x 0)⁻¹) (shearedQuadMap ξ)
      have hd : DifferentiableAt ℝ (fun x ↦ 1 + (4 : ℝ)⁻¹ * x 0) (shearedQuadMap ξ) :=
        (differentiableAt_const (1 : ℝ)).add
          ((differentiableAt_apply 0 (shearedQuadMap ξ)).const_mul (4 : ℝ)⁻¹)
      exact (differentiableAt_apply 1 (shearedQuadMap ξ)).mul (hd.inv (hDenomPos ξ hξ).ne')
  have hLeft : ∀ ξ ∈ openUnitSquare2D, shearedQuadInv (shearedQuadMap ξ) = ξ := fun ξ hξ ↦ by
    have hne : 1 + (4 : ℝ)⁻¹ * ξ 0 ≠ 0 := by
      simpa [shearedQuadMap_apply_zero] using (hDenomPos ξ hξ).ne'
    ext i; fin_cases i; · rfl
    · simp only [Fin.mk_one, Fin.isValue, shearedQuadInv_apply_one, shearedQuadMap_apply_zero,
        shearedQuadMap_apply_one]
      rw [show ξ 1 + (4 : ℝ)⁻¹ * ξ 0 * ξ 1 = ξ 1 * (1 + (4 : ℝ)⁻¹ * ξ 0) by ring,
        mul_div_cancel_right₀ _ hne]
  have hJ_eq : ∀ ξ : Fin 2 → ℝ, jacobianDet shearedQuadMap ξ = 1 + (4 : ℝ)⁻¹ * ξ 0 := fun ξ ↦ by
    rw [jacobianDet_def, jacobianMatrix_shearedQuadMap, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; ring
  have hPos : ∀ ξ ∈ openUnitSquare2D, 0 < jacobianDet shearedQuadMap ξ := fun ξ hξ ↦ by
    rw [hJ_eq]; rw [mem_openUnitSquare2D_iff] at hξ; linarith [hξ.1.1]
  refine ⟨hOpen, hC2, hInvDiff, hLeft, hPos, ?_⟩
  let vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![1 + ξ 0, ξ 1]
  let uhat : (Fin 2 → ℝ) → ℝ := fun ξ ↦ ξ 0 + ξ 1
  let ξ₀ : Fin 2 → ℝ := ![(2 : ℝ)⁻¹, (2 : ℝ)⁻¹]
  have hξ₀ : ξ₀ ∈ openUnitSquare2D := by rw [mem_openUnitSquare2D_iff]; simp [ξ₀]; norm_num
  have hv_diff : ∀ ξ : Fin 2 → ℝ, DifferentiableAt ℝ vhat ξ := fun ξ ↦ by
    rw [differentiableAt_pi]; intro i; fin_cases i
    · exact (differentiableAt_const (1 : ℝ)).add (differentiableAt_apply 0 ξ)
    · exact differentiableAt_apply 1 ξ
  have hH11 : hessianFlat shearedQuadMap ξ₀ 1 1 = (4 : ℝ)⁻¹ := by
    rw [hessianFlat_apply_one]
    have hEq : (fun η ↦ jacobianMatrix shearedQuadMap η 1 1) = fun η ↦ 1 + (4 : ℝ)⁻¹ * η 0 := by
      ext η; rw [jacobianMatrix_shearedQuadMap]; rfl
    rw [hEq, (((hasFDerivAt_coord2D 0 ξ₀).const_mul (4 : ℝ)⁻¹).const_add 1).fderiv]; simp
  have hH01 : hessianFlat shearedQuadMap ξ₀ 0 1 = 0 := by
    rw [hessianFlat_apply_one]
    have hEq : (fun η ↦ jacobianMatrix shearedQuadMap η 0 1) = fun _ ↦ (0 : ℝ) := by
      ext η; rw [jacobianMatrix_shearedQuadMap]; rfl
    rw [hEq, fderiv_const_apply]; rfl
  have hBne : piolaCorrectionMatrix shearedQuadMap vhat ξ₀ ≠ 0 := by
    intro hB; have h00 : piolaCorrectionMatrix shearedQuadMap vhat ξ₀ 0 0 = 0 := by rw [hB]; rfl
    simp only [piolaCorrectionMatrix, hH11, hH01, jacobianMatrix_shearedQuadMap, hJ_eq,
      Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
      Pi.smul_apply, smul_eq_mul, vhat, ξ₀] at h00; norm_num at h00
  have hEv₀ := Filter.eventually_of_mem (hOpen.mem_nhds hξ₀) fun η hη ↦ hLeft η hη
  have hdiv_pt := div2D_contravariantPiola (hC2 ξ₀ hξ₀) (hPos ξ₀ hξ₀).ne'
    (hInvDiff ξ₀ hξ₀) hEv₀ (hv_diff ξ₀)
  have hdiv_vhat : ∀ ξ : Fin 2 → ℝ, div2D vhat ξ = 2 := fun ξ ↦ by
    rw [div2D_eq_add, jacobianMatrix_apply_eq_fderiv_coord (hv_diff ξ) 0 0,
      jacobianMatrix_apply_eq_fderiv_coord (hv_diff ξ) 1 1]
    change fderiv ℝ (fun η : Fin 2 → ℝ ↦ 1 + η 0) ξ (Pi.single 0 1) +
        fderiv ℝ (fun η : Fin 2 → ℝ ↦ η 1) ξ (Pi.single 1 1) = 2
    rw [((hasFDerivAt_coord2D 0 ξ).const_add 1).fderiv, (hasFDerivAt_coord2D 1 ξ).fderiv]
    simp; norm_num
  have hint_pos : 0 < ∫ ξ in openUnitSquare2D, uhat ξ * div2D vhat ξ := by
    let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ : Fin 2 ↦ Set.Icc (0 : ℝ) 1
    have hsub : openUnitSquare2D ⊆ box := Set.pi_mono fun _ _ ↦ Set.Ioo_subset_Icc_self
    have hcomp : IsCompact box := isCompact_univ_pi fun _ ↦ isCompact_Icc
    have hcont : Continuous (fun ξ : Fin 2 → ℝ ↦ uhat ξ * 2) :=
      ((continuous_apply 0).add (continuous_apply 1)).mul continuous_const
    have hint_on : IntegrableOn (fun ξ : Fin 2 → ℝ ↦ uhat ξ * 2) openUnitSquare2D volume :=
      (hcont.continuousOn.integrableOn_compact hcomp).mono_set hsub
    rw [setIntegral_congr_fun hOpen.measurableSet fun ξ _ ↦ by rw [hdiv_vhat]]
    let subbox : Set (Fin 2 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Ioo ((4 : ℝ)⁻¹) ((4 : ℝ)⁻¹ * 3)
    have hsub_open : IsOpen subbox := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
    have hsub2 : subbox ⊆ openUnitSquare2D :=
      Set.pi_mono fun _ _ _ hx ↦ ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hnonneg : ∀ ξ ∈ openUnitSquare2D, 0 ≤ uhat ξ * 2 := fun ξ hξ ↦ by
      rw [mem_openUnitSquare2D_iff] at hξ; dsimp [uhat]; linarith [hξ.1.1, hξ.2.1]
    have hbound : ∀ ξ ∈ subbox, (1 : ℝ) ≤ uhat ξ * 2 := fun ξ hξ ↦ by
      have h0 := hξ 0 trivial; have h1 := hξ 1 trivial; dsimp [uhat]; linarith [h0.1, h1.1]
    have hvol_pos : (0 : ENNReal) < volume subbox := by
      rw [volume_pi_pi]; simp only [Fin.prod_univ_two, Real.volume_Ioo]; norm_num
    have hvol_fin : volume subbox ≠ ⊤ :=
      ne_of_lt (lt_of_le_of_lt (measure_mono (hsub2.trans hsub)) hcomp.measure_lt_top)
    have hle1 : (∫ _ in subbox, (1 : ℝ)) ≤ ∫ ξ in subbox, uhat ξ * 2 :=
      setIntegral_mono_on (integrableOn_const hvol_fin) (hint_on.mono_set hsub2)
        hsub_open.measurableSet hbound
    have hle2 : (∫ ξ in subbox, uhat ξ * 2) ≤ ∫ ξ in openUnitSquare2D, uhat ξ * 2 :=
      setIntegral_mono_set hint_on
        ((ae_restrict_iff' hOpen.measurableSet).mpr (Filter.Eventually.of_forall hnonneg))
        (Filter.Eventually.of_forall hsub2)
    have hconst_pos : 0 < ∫ _ in subbox, (1 : ℝ) := by
      rw [setIntegral_const, smul_eq_mul, mul_one]; exact ENNReal.toReal_pos hvol_pos.ne' hvol_fin
    linarith
  exact ⟨hξ₀, hBne, trace_piolaCorrectionMatrix shearedQuadMap vhat ξ₀, hdiv_pt, hint_pos,
    integral_mul_div2D_contravariantPiola hOpen hC2 hInvDiff hLeft hPos uhat (fun ξ _ ↦ hv_diff ξ)⟩

/-- Non-vacuous curved-element boundary normal-flux witness on `shearedQuadMap`: all four mapped
edges satisfy nonzero Jacobian determinant and left-inversion, and the physical boundary flux
integral of $\hat{u} \equiv 1$, $\hat{v}(\xi, \eta) = (\xi, 0)$ equals $1$. -/
theorem shearedQuad_boundaryIntegral_witness :
    (∀ e : Fin 4, ∀ t ∈ Set.uIcc (0 : ℝ) 1, jacobianDet shearedQuadMap (edgeParam e t) ≠ 0) ∧
    (∀ e : Fin 4, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      shearedQuadInv (shearedQuadMap (edgeParam e t)) = edgeParam e t) ∧
    (let uhat : (Fin 2 → ℝ) → ℝ := fun _ ↦ 1
     let vhat : (Fin 2 → ℝ) → (Fin 2 → ℝ) := fun ξ ↦ ![ξ 0, 0]
     (∑ e : Fin 4, ∫ t in (0 : ℝ)..1, (uhat ∘ shearedQuadInv) (shearedQuadMap (edgeParam e t)) *
         (contravariantPiola shearedQuadMap shearedQuadInv vhat (shearedQuadMap (edgeParam e t)) ⬝ᵥ
           physEdgeOutwardNormal shearedQuadMap e t) * physEdgeSpeed shearedQuadMap e t) = 1) := by
  have hx0 : ∀ e : Fin 4, ∀ t ∈ Set.uIcc (0 : ℝ) 1, 0 ≤ edgeParam e t 0 := fun e t ht ↦ by
    rw [Set.uIcc_of_le zero_le_one] at ht; fin_cases e <;> simp [ht.1, ht.2]
  have hJ : ∀ e : Fin 4, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      jacobianDet shearedQuadMap (edgeParam e t) ≠ 0 := fun e t ht ↦ by
    rw [jacobianDet_def, jacobianMatrix_shearedQuadMap, Matrix.det_fin_two]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]; linarith [hx0 e t ht]
  have hLeft : ∀ e : Fin 4, ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      shearedQuadInv (shearedQuadMap (edgeParam e t)) = edgeParam e t := fun e t ht ↦ by
    ext i; fin_cases i; · rfl
    · simp only [Fin.mk_one, Fin.isValue, shearedQuadInv_apply_one, shearedQuadMap_apply_zero,
        shearedQuadMap_apply_one]
      rw [show edgeParam e t 1 + (4 : ℝ)⁻¹ * edgeParam e t 0 * edgeParam e t 1 =
          edgeParam e t 1 * (1 + (4 : ℝ)⁻¹ * edgeParam e t 0) by ring,
        mul_div_cancel_right₀ _ (by linarith [hx0 e t ht])]
  refine ⟨hJ, hLeft, ?_⟩
  dsimp only; rw [boundaryIntegral_contravariantPiola _ _ hJ hLeft, Fin.sum_univ_four]
  simp [dotProduct, Fin.sum_univ_two]

end Papers.arxiv_2301_04758

end
