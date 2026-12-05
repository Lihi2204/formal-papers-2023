module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tom Fisher, Mengzhen Liu, "Minimisation of
   2-coverings of genus 2 Jacobians", arXiv:2309.06220, https://arxiv.org/abs/2309.06220, DOI:
   https://doi.org/10.1007/s00229-024-01602-x. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2309_06220.QuadraticForms
public import TauCeti.LinearAlgebra.QuadraticForm.TotallyIsotropic
public import TauCeti.RingTheory.Polynomial.Resultant.Discriminant

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Models for 2-Coverings of Genus 2 Jacobians and the `Kˣ × PGL₄(K)` Action

Formalization of models $(\lambda, H)$ for $2$-coverings of genus $2$ Jacobians, the right action
of $K^\times \times \mathrm{PGL}_4(K)$ and $K$-equivalence, and the two algebraic families of
$3$-dimensional $G$-isotropic subspaces from Tom Fisher and Mengzhen Liu, *Minimisation of
2-coverings of genus 2 Jacobians* (`arXiv:2309.06220`, Sections 1.1–1.2).

## Main declarations

* `modelDetPoly`, `modelDetPoly_smul_wedge2`, `IsModel`, `isModel_iff`
* `quadPGLAct`, `modelAct`, `IsModel.modelAct`, `KEquiv`, `isModel_dualQuad_iff`
* `bivectorKernel`, `finrank_bivectorKernel_map_wedge2`, `alphaPlane`, `betaPlane`,
  `not_exists_wedge2_map_alphaPlane_eq_betaPlane`, `map_bG_alphaPlane_mem_wedge2_orbit_betaPlane`,
  `map_bG_betaPlane_mem_wedge2_orbit_alphaPlane`, `witness_rat_isModel`

## Source correspondence

`main.tex` (`arXiv:2309.06220`): Section 1.1 (`\label{sec:models}`,
`\label{def:model}`, `\label{def:action}`, lines 85–143) and Section 1.2 (`\label{rem:index2}`,
lines 230–247). Errata: none.
-/

public section

namespace Papers.arxiv_2309_06220

open scoped Matrix

/-! ### 1. Model Characteristic Polynomial and Definition of Models -/

section ModelPoly

private noncomputable abbrev modelMat {K : Type*} [Field K] (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : Matrix (Fin 6) (Fin 6) (Polynomial K) :=
  Polynomial.C lam.1 • ((Polynomial.X (R := K)) • (bG K).map (Polynomial.C (R := K))) -
    (hessianMat H).map (Polynomial.C (R := K))

/-- The model characteristic polynomial $\det(\lambda x \mathbf{G} - \mathbf{H})$ in `K[x]`. -/
noncomputable def modelDetPoly {K : Type*} [Field K] (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : Polynomial K :=
  (modelMat lam H).det

/-- Definitional unfolding of `modelDetPoly`. -/
theorem modelDetPoly_def {K : Type*} [Field K] (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K)) :
    modelDetPoly lam H =
      ((Polynomial.C lam.1 • ((Polynomial.X (R := K)) •
        (bG K).map (Polynomial.C (R := K)))) -
        (hessianMat H).map (Polynomial.C (R := K))).det := by rfl

private theorem modelEntry_natDegree_le {K : Type*} [Field K] (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) (i j : Fin 6) : (modelMat lam H i j).natDegree ≤ 1 := by
  simp only [modelMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  exact (Polynomial.natDegree_sub_le _ _).trans (max_le
    ((Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_mul_le).trans (by simp)))
    (by simp))

/-- The degree-6 coefficient of `modelDetPoly lam H` equals `-lam.1 ^ 6`. -/
@[simp] theorem modelDetPoly_coeff_six {K : Type*} [Field K] (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : (modelDetPoly lam H).coeff 6 = -(lam.1 ^ 6) := by
  classical
  change (modelMat lam H).det.coeff 6 = -(lam.1 ^ 6)
  rw [Matrix.det_apply, ← Polynomial.lcoeff_apply, map_sum]
  simp only [Polynomial.lcoeff_apply, Units.smul_def, zsmul_eq_mul, Polynomial.coeff_intCast_mul]
  have hterm (σ : Equiv.Perm (Fin 6)) :
      ((Equiv.Perm.sign σ : ℤ) : K) * (∏ i : Fin 6, modelMat lam H (σ i) i).coeff 6 =
        (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 6, (lam.1 * bG K (σ i) i) := by
    have hprod := Polynomial.coeff_prod_of_natDegree_le Finset.univ
      (fun i ↦ modelMat lam H (σ i) i) 1 (fun i _ ↦ modelEntry_natDegree_le lam H _ _)
    rw [Finset.card_univ, Fintype.card_fin, mul_one] at hprod
    rw [hprod, zsmul_eq_mul]; congr 1; refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp only [modelMat, Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
    rw [Polynomial.X_mul_C, ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_sub,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one,
      Polynomial.coeff_C_of_ne_zero (by decide), sub_zero]
  simp_rw [hterm]
  have hdet : (∑ σ : Equiv.Perm (Fin 6),
      (Equiv.Perm.sign σ : ℤ) • ∏ i : Fin 6, (lam.1 * bG K (σ i) i)) = (lam.1 • bG K).det := by
    rw [Matrix.det_apply]; rfl
  rw [hdet, Matrix.det_smul, Fintype.card_fin, det_bG]; ring

/-- `modelDetPoly lam H` has degree at most `6`. -/
theorem modelDetPoly_natDegree_le {K : Type*} [Field K] (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : (modelDetPoly lam H).natDegree ≤ 6 := by
  classical
  change (modelMat lam H).det.natDegree ≤ 6; rw [Matrix.det_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, ← map_intCast (Polynomial.C (R := K))]
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((Polynomial.natDegree_prod_le _ _).trans ?_)
  simpa using Finset.sum_le_card_nsmul (Finset.univ : Finset (Fin 6))
    (fun i ↦ (modelMat lam H (σ i) i).natDegree) 1 (fun i _ ↦ modelEntry_natDegree_le lam H _ _)

/-- `modelDetPoly lam H` has `natDegree = 6`. -/
@[simp] theorem modelDetPoly_natDegree {K : Type*} [Field K] (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : (modelDetPoly lam H).natDegree = 6 := by
  refine le_antisymm (modelDetPoly_natDegree_le lam H) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [modelDetPoly_coeff_six]; exact neg_ne_zero.mpr (pow_ne_zero 6 lam.ne_zero)

/-- `modelDetPoly lam H` is invariant under passing to `dualQuad H`. -/
@[simp] theorem modelDetPoly_dualQuad {K : Type*} [Field K] (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : modelDetPoly lam (dualQuad H) = modelDetPoly lam H := by
  change (modelMat lam (dualQuad H)).det = (modelMat lam H).det
  let B : Matrix (Fin 6) (Fin 6) (Polynomial K) := (bG K).map (Polynomial.C (R := K))
  have hBB : B * B = 1 := by
    dsimp [B]; rw [← Matrix.map_mul, bG_mul_self]
    exact Matrix.ext fun i j ↦ by simp [Matrix.map_apply, Matrix.one_apply]
  have hBdet : B.det = -1 := by
    dsimp [B]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_bG, map_neg, map_one]
  have hmat : modelMat lam (dualQuad H) = B * modelMat lam H * B := by
    dsimp [modelMat]; rw [dualQuad_def, hessianMat_comp, bG_transpose, Matrix.map_mul,
      Matrix.map_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc, hBB, Matrix.one_mul]
  rw [hmat, Matrix.det_mul, Matrix.det_mul, hBdet]; ring

/-- Transformation of `modelDetPoly` under the twisted `GL₄` action on `(lam, H)`. -/
theorem modelDetPoly_smul_wedge2 {K : Type*} [Field K] (c lam : Kˣ) (P : GL (Fin 4) K)
    (H : QuadraticForm K (Fin 6 → K)) :
    modelDetPoly (c * lam) ((c.1 / P.1.det) • H.comp (wedge2 P.1).mulVecLin) =
      Polynomial.C (c.1 ^ 6) * modelDetPoly lam H := by
  have hpdet : P.1.det ≠ 0 := by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact P.det.ne_zero
  change (modelMat (c * lam) ((c.1 / P.1.det) • H.comp (wedge2 P.1).mulVecLin)).det =
    Polynomial.C (c.1 ^ 6) * (modelMat lam H).det
  let W := (wedge2 P.1).map (Polynomial.C (R := K))
  let G := (bG K).map (Polynomial.C (R := K))
  have hbG : Wᵀ * G * W = Polynomial.C P.1.det • G := by
    dsimp [W, G]; rw [← Matrix.transpose_map, ← Matrix.map_mul, ← Matrix.map_mul,
      wedge2_transpose_mul_bG_mul_wedge2]
    exact Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      map_mul]
  have hG : Polynomial.C (c * lam).1 • ((Polynomial.X (R := K)) • G) =
      Polynomial.C (c.1 / P.1.det) •
        (Wᵀ * (Polynomial.C lam.1 • ((Polynomial.X (R := K)) • G)) * W) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hbG, smul_smul,
      smul_smul, smul_smul, smul_smul]; congr 1
    have hc : (c * lam).1 = (c.1 / P.1.det) * P.1.det * lam.1 := by rw [Units.val_mul]; field_simp
    rw [hc, map_mul, map_mul]; ring
  have hH : (hessianMat ((c.1 / P.1.det) • H.comp (wedge2 P.1).mulVecLin)).map
      (Polynomial.C (R := K)) =
      Polynomial.C (c.1 / P.1.det) • (Wᵀ * (hessianMat H).map (Polynomial.C (R := K)) * W) := by
    rw [hessianMat_smul, hessianMat_comp]; dsimp [W]; rw [← Matrix.transpose_map]
    exact Matrix.ext fun i j ↦ by simp only [Matrix.map_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, map_mul, map_sum, Finset.mul_sum, mul_assoc]
  have hsub : modelMat (c * lam) ((c.1 / P.1.det) • H.comp (wedge2 P.1).mulVecLin) =
      Polynomial.C (c.1 / P.1.det) • (Wᵀ * modelMat lam H * W) := by
    dsimp only [modelMat]; rw [show (bG K).map (Polynomial.C (R := K)) = G from rfl, hG, hH,
      ← smul_sub, Matrix.mul_sub, Matrix.sub_mul]
  have hWdet : W.det = Polynomial.C (P.1.det ^ 3) := by
    dsimp [W]; rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, det_wedge2]
  have hpow : (c.1 / P.1.det) ^ 6 * (P.1.det ^ 3 * P.1.det ^ 3) = c.1 ^ 6 := by field_simp
  rw [hsub, Matrix.det_smul, Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, hWdet, ← map_pow, mul_comm (Polynomial.C (P.1.det ^ 3)) _,
    mul_assoc (modelMat lam H).det, mul_comm (modelMat lam H).det, ← mul_assoc, ← map_mul,
    ← map_mul, hpow]

/-- Predicate expressing that `(lam, H)` is a model for `y^2 = f(x)`. -/
def IsModel {K : Type*} [Field K] (f : Polynomial K) (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : Prop :=
  f.coeff 6 ≠ 0 ∧ modelDetPoly lam H = -Polynomial.C (lam.1 ^ 6 * (f.coeff 6)⁻¹) * f

/-- Simplification characterization of `IsModel`. -/
@[simp] theorem isModel_iff {K : Type*} [Field K] (f : Polynomial K) (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) :
    IsModel f lam H ↔
      f.coeff 6 ≠ 0 ∧ modelDetPoly lam H = -Polynomial.C (lam.1 ^ 6 * (f.coeff 6)⁻¹) * f := by rfl

/-- If `IsModel f lam H`, then `f.natDegree = 6`. -/
theorem IsModel.natDegree_eq_six {K : Type*} [Field K] {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (h : IsModel f lam H) : f.natDegree = 6 := by
  rcases (isModel_iff f lam H).mp h with ⟨hc6, hdet⟩
  have hc : -(lam.1 ^ 6 * (f.coeff 6)⁻¹) ≠ 0 := by simp [hc6, lam.ne_zero]
  have hdeg := congrArg Polynomial.natDegree hdet
  rw [modelDetPoly_natDegree, ← Polynomial.C_neg, Polynomial.natDegree_C_mul hc] at hdeg
  exact hdeg.symm

/-- If `IsModel f lam H`, then `modelDetPoly lam H` is separable iff `f` is separable. -/
theorem IsModel.separable_modelDetPoly_iff {K : Type*} [Field K] {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (h : IsModel f lam H) :
    (modelDetPoly lam H).Separable ↔ f.Separable := by
  rcases (isModel_iff f lam H).mp h with ⟨hc6, hdet⟩
  have hc : IsUnit (Polynomial.C (-(lam.1 ^ 6 * (f.coeff 6)⁻¹))) :=
    Polynomial.isUnit_C.mpr (Ne.isUnit (by simp [hc6, lam.ne_zero]))
  rw [hdet, ← Polynomial.C_neg]; exact ⟨fun hs ↦ hs.of_mul_right, fun hs ↦ hs.unit_mul hc⟩

/-- If `IsModel f lam H`, `(modelDetPoly lam H).discr` is a `10`-th power multiple of `f.discr`. -/
theorem IsModel.discr_modelDetPoly {K : Type*} [Field K] {f : Polynomial K} {lam : Kˣ}
    {H : QuadraticForm K (Fin 6 → K)} (h : IsModel f lam H) :
    (modelDetPoly lam H).discr = (-(lam.1 ^ 6 * (f.coeff 6)⁻¹)) ^ 10 * f.discr := by
  rcases (isModel_iff f lam H).mp h with ⟨hc6, hdet⟩
  have hc : -(lam.1 ^ 6 * (f.coeff 6)⁻¹) ≠ 0 := by simp [hc6, lam.ne_zero]
  rw [hdet, ← Polynomial.C_neg, TauCeti.discr_C_mul _ hc, h.natDegree_eq_six]

end ModelPoly

/-! ### 2. Group Action of `Kˣ × PGL₄(K)` and `K`-Equivalence -/

section GroupAction

private noncomputable def quadGLActEnd (K : Type*) [Field K] :
    GL (Fin 4) K →* (Module.End K (QuadraticForm K (Fin 6 → K)))ᵐᵒᵖ where
  toFun P := MulOpposite.op
    { toFun := fun H ↦ (P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin
      map_add' := fun _ _ ↦ by ext z; simp [mul_add]
      map_smul' := fun _ _ ↦ by
        ext z; simp only [QuadraticMap.comp_apply, smul_apply, smul_eq_mul, RingHom.id_apply]
        ring }
  map_one' := MulOpposite.unop_injective (LinearMap.ext fun H ↦ by ext z; simp)
  map_mul' P Q :=
    MulOpposite.unop_injective (LinearMap.ext fun H ↦ det_inv_smul_comp_wedge2_mul H P Q)

/-- Monoid homomorphism from `PGL₄(K)` to opposite linear endomorphisms of
`QuadraticForm K (Fin 6 → K)`. -/
noncomputable def quadPGLActHom (K : Type*) [Field K] :
    Matrix.ProjGenLinGroup (Fin 4) K →* (Module.End K (QuadraticForm K (Fin 6 → K)))ᵐᵒᵖ :=
  Matrix.ProjGenLinGroup.lift (quadGLActEnd K) <| by
    refine MonoidHom.ext fun u ↦ MulOpposite.unop_injective (LinearMap.ext fun H ↦ ?_); ext z
    simpa [quadGLActEnd] using
      congrArg (fun Q : QuadraticForm K (Fin 6 → K) ↦ Q z) (det_inv_smul_comp_wedge2_scalar H u 1)

/-- Right action of `PGL₄(K)` on quadratic forms via `P : H ↦ (det P)⁻¹ • H ∘ wedge2 P`. -/
noncomputable def quadPGLAct {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) : QuadraticForm K (Fin 6 → K) :=
  (quadPGLActHom K P).unop H

/-- Definitional characterization of `quadPGLAct`. -/
theorem quadPGLAct_def {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) : quadPGLAct H P = (quadPGLActHom K P).unop H := by rfl

/-- Evaluation of `quadPGLAct` on a representative `P : GL (Fin 4) K`. -/
@[simp] theorem quadPGLAct_mk {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K))
    (P : GL (Fin 4) K) :
    quadPGLAct H (Matrix.ProjGenLinGroup.mk P) = (P.1.det)⁻¹ • H.comp (wedge2 P.1).mulVecLin := by
  rw [quadPGLAct_def, quadPGLActHom, Matrix.ProjGenLinGroup.lift_mk]; rfl

/-- The identity element of `PGL₄(K)` acts trivially on quadratic forms. -/
@[simp] theorem quadPGLAct_one {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K)) :
    quadPGLAct H 1 = H := by simp [quadPGLAct_def]

/-- `quadPGLAct` is a right group action of `PGL₄(K)`. -/
theorem quadPGLAct_mul {K : Type*} [Field K] (H : QuadraticForm K (Fin 6 → K))
    (P Q : Matrix.ProjGenLinGroup (Fin 4) K) :
    quadPGLAct (quadPGLAct H P) Q = quadPGLAct H (P * Q) := by simp [quadPGLAct_def, map_mul]

/-- `quadPGLAct` is additive in the quadratic form. -/
theorem quadPGLAct_add {K : Type*} [Field K] (H₁ H₂ : QuadraticForm K (Fin 6 → K))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) :
    quadPGLAct (H₁ + H₂) P = quadPGLAct H₁ P + quadPGLAct H₂ P := by
  simpa only [quadPGLAct_def] using (quadPGLActHom K P).unop.map_add H₁ H₂

/-- `quadPGLAct` is `K`-linear in the quadratic form. -/
theorem quadPGLAct_smul {K : Type*} [Field K] (c : K) (H : QuadraticForm K (Fin 6 → K))
    (P : Matrix.ProjGenLinGroup (Fin 4) K) :
    quadPGLAct (c • H) P = c • quadPGLAct H P := by
  simpa only [quadPGLAct_def] using (quadPGLActHom K P).unop.map_smul c H

/-- `quadPGLAct` fixes the zero quadratic form. -/
@[simp] theorem quadPGLAct_zero {K : Type*} [Field K] (P : Matrix.ProjGenLinGroup (Fin 4) K) :
    quadPGLAct (0 : QuadraticForm K (Fin 6 → K)) P = 0 := by
  simpa only [quadPGLAct_def] using (quadPGLActHom K P).unop.map_zero

/-- `quadPGLAct` fixes the Klein quadratic form `kleinG K`. -/
@[simp] theorem quadPGLAct_kleinG {K : Type*} [Field K] (P : Matrix.ProjGenLinGroup (Fin 4) K) :
    quadPGLAct (kleinG K) P = kleinG K := by
  induction P using Matrix.ProjGenLinGroup.induction_on with | mk g =>
    have hg : g.1.det ≠ 0 := by rw [← Matrix.GeneralLinearGroup.val_det_apply]; exact g.det.ne_zero
    rw [quadPGLAct_mk, kleinG_comp_wedge2, smul_smul, inv_mul_cancel₀ hg, one_smul]

/-- Right action of `Kˣ × PGL₄(K)` on `(lam, H)` via
`(c, P) : (lam, H) ↦ (c * lam, (c / det P) • H ∘ wedge2 P)`. -/
noncomputable def modelAct {K : Type*} [Field K] (m : Kˣ × QuadraticForm K (Fin 6 → K))
    (g : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K) : Kˣ × QuadraticForm K (Fin 6 → K) :=
  (g.1 * m.1, g.1.1 • quadPGLAct m.2 g.2)

/-- Definitional unfolding of `modelAct`. -/
theorem modelAct_def {K : Type*} [Field K] (m : Kˣ × QuadraticForm K (Fin 6 → K))
    (g : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K) :
    modelAct m g = (g.1 * m.1, g.1.1 • quadPGLAct m.2 g.2) := by rfl

/-- First projection of `modelAct`. -/
@[simp] theorem modelAct_fst {K : Type*} [Field K] (m : Kˣ × QuadraticForm K (Fin 6 → K))
    (g : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K) : (modelAct m g).1 = g.1 * m.1 := by rfl

/-- Second projection of `modelAct`. -/
@[simp] theorem modelAct_snd {K : Type*} [Field K] (m : Kˣ × QuadraticForm K (Fin 6 → K))
    (g : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K) :
    (modelAct m g).2 = g.1.1 • quadPGLAct m.2 g.2 := by rfl

/-- Representative evaluation of `modelAct` for `g = (c, mk P)`. -/
@[simp] theorem modelAct_mk {K : Type*} [Field K] (lam : Kˣ) (H : QuadraticForm K (Fin 6 → K))
    (c : Kˣ) (P : GL (Fin 4) K) :
    modelAct (lam, H) (c, Matrix.ProjGenLinGroup.mk P) =
      (c * lam, (c.1 / P.1.det) • H.comp (wedge2 P.1).mulVecLin) := by
  simp [modelAct_def, div_eq_mul_inv, smul_smul]

/-- The identity element `(1, 1)` acts trivially under `modelAct`. -/
@[simp] theorem modelAct_one {K : Type*} [Field K] (m : Kˣ × QuadraticForm K (Fin 6 → K)) :
    modelAct m 1 = m := by rcases m with ⟨lam, H⟩; simp [modelAct_def]

/-- `modelAct` is a right group action of `Kˣ × PGL₄(K)`. -/
theorem modelAct_mul {K : Type*} [Field K] (m : Kˣ × QuadraticForm K (Fin 6 → K))
    (g₁ g₂ : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K) :
    modelAct (modelAct m g₁) g₂ = modelAct m (g₁ * g₂) := by
  refine Prod.ext (by simp only [modelAct_fst, Prod.fst_mul]; ac_rfl) ?_
  simp only [modelAct_snd, quadPGLAct_smul, quadPGLAct_mul, smul_smul, Prod.snd_mul,
    Prod.fst_mul, Units.val_mul, mul_comm]

/-- `modelAct` preserves the property of being a model for `y^2 = f(x)`. -/
theorem IsModel.modelAct {K : Type*} [Field K] {f : Polynomial K}
    {m : Kˣ × QuadraticForm K (Fin 6 → K)} (hm : IsModel f m.1 m.2)
    (g : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K) : IsModel f (modelAct m g).1 (modelAct m g).2 := by
  rcases m with ⟨lam, H⟩; rcases g with ⟨c, P⟩
  induction P using Matrix.ProjGenLinGroup.induction_on with | mk P =>
    rw [modelAct_mk]; rcases (isModel_iff f lam H).mp hm with ⟨hc6, hdet⟩
    refine (isModel_iff f _ _).mpr ⟨hc6, ?_⟩
    rw [modelDetPoly_smul_wedge2, hdet]; simp only [Units.val_mul, mul_pow, Polynomial.C_mul]; ring

/-- Two models `m₁, m₂` are `K`-equivalent if they lie in the same orbit of `Kˣ × PGL₄(K)`. -/
def KEquiv {K : Type*} [Field K] (m₁ m₂ : Kˣ × QuadraticForm K (Fin 6 → K)) : Prop :=
  ∃ g : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K, modelAct m₁ g = m₂

/-- Definitional characterization of `KEquiv`. -/
theorem kEquiv_def {K : Type*} [Field K] (m₁ m₂ : Kˣ × QuadraticForm K (Fin 6 → K)) :
    KEquiv m₁ m₂ ↔ ∃ g : Kˣ × Matrix.ProjGenLinGroup (Fin 4) K, modelAct m₁ g = m₂ := by rfl

/-- `KEquiv` is reflexive. -/
@[refl] theorem KEquiv.refl {K : Type*} [Field K] (m : Kˣ × QuadraticForm K (Fin 6 → K)) :
    KEquiv m m := ⟨1, modelAct_one m⟩

/-- `KEquiv` is symmetric. -/
theorem KEquiv.symm {K : Type*} [Field K] {m₁ m₂ : Kˣ × QuadraticForm K (Fin 6 → K)}
    (h : KEquiv m₁ m₂) : KEquiv m₂ m₁ := by
  rcases h with ⟨g, rfl⟩; exact ⟨g⁻¹, by rw [modelAct_mul, mul_inv_cancel, modelAct_one]⟩

/-- `KEquiv` is transitive. -/
theorem KEquiv.trans {K : Type*} [Field K] {m₁ m₂ m₃ : Kˣ × QuadraticForm K (Fin 6 → K)}
    (h₁₂ : KEquiv m₁ m₂) (h₂₃ : KEquiv m₂ m₃) : KEquiv m₁ m₃ := by
  rcases h₁₂ with ⟨g₁, rfl⟩; rcases h₂₃ with ⟨g₂, rfl⟩
  exact ⟨g₁ * g₂, (modelAct_mul m₁ g₁ g₂).symm⟩

/-- `KEquiv` preserves the property of being a model for `y^2 = f(x)`. -/
theorem KEquiv.isModel {K : Type*} [Field K] {f : Polynomial K}
    {m₁ m₂ : Kˣ × QuadraticForm K (Fin 6 → K)} (heq : KEquiv m₁ m₂) (hm : IsModel f m₁.1 m₁.2) :
    IsModel f m₂.1 m₂.2 := by rcases heq with ⟨g, rfl⟩; exact hm.modelAct g

/-- `K`-equivalent pairs are simultaneously models for `y^2 = f(x)`. -/
theorem kEquiv_isModel_iff {K : Type*} [Field K] {f : Polynomial K}
    {m₁ m₂ : Kˣ × QuadraticForm K (Fin 6 → K)} (heq : KEquiv m₁ m₂) :
    IsModel f m₁.1 m₁.2 ↔ IsModel f m₂.1 m₂.2 := ⟨fun h ↦ heq.isModel h, fun h ↦ heq.symm.isModel h⟩

/-- Passing to the dual quadratic form `dualQuad H` preserves `IsModel f lam`. -/
theorem isModel_dualQuad_iff {K : Type*} [Field K] (f : Polynomial K) (lam : Kˣ)
    (H : QuadraticForm K (Fin 6 → K)) : IsModel f lam (dualQuad H) ↔ IsModel f lam H := by
  simp [isModel_iff, modelDetPoly_dualQuad]

end GroupAction

/-! ### 3. The Two Families of 3-Dimensional `G`-Isotropic Subspaces -/

section IndexTwoFamilies

/-- The kernel subspace `{v | ∀ w ∈ W, altMatrix w *ᵥ v = 0}` in `K^4` attached to `W ≤ K^6`. -/
def bivectorKernel {K : Type*} [Field K] (W : Submodule K (Fin 6 → K)) :
    Submodule K (Fin 4 → K) where
  carrier := {v | ∀ w ∈ W, altMatrix w *ᵥ v = 0}
  add_mem' hx hy w hw := by rw [Matrix.mulVec_add, hx w hw, hy w hw, add_zero]
  zero_mem' _ _ := Matrix.mulVec_zero _
  smul_mem' c _ hx w hw := by rw [Matrix.mulVec_smul, hx w hw, smul_zero]

/-- Membership characterization for `bivectorKernel`. -/
@[simp] theorem mem_bivectorKernel {K : Type*} [Field K] (W : Submodule K (Fin 6 → K))
    (v : Fin 4 → K) : v ∈ bivectorKernel W ↔ ∀ w ∈ W, altMatrix w *ᵥ v = 0 := by rfl

/-- `v ∈ bivectorKernel (span s)` iff `altMatrix w *ᵥ v = 0` on the spanning set `s`. -/
theorem mem_bivectorKernel_span {K : Type*} [Field K] (s : Set (Fin 6 → K)) (v : Fin 4 → K) :
    v ∈ bivectorKernel (Submodule.span K s) ↔ ∀ w ∈ s, altMatrix w *ᵥ v = 0 := by
  refine ⟨fun hv w hw ↦ hv w (Submodule.subset_span hw), fun hs w hw ↦ ?_⟩
  induction hw using Submodule.span_induction with
  | mem x hx => exact hs x hx
  | zero => simp
  | add x y _ _ hx hy => simp [Matrix.add_mulVec, hx, hy]
  | smul c x _ hx => simp [Matrix.smul_mulVec, hx]

/-- Under `P : GL₄(K)`, `bivectorKernel` transforms via comap by `(Pᵀ).mulVecLin`. -/
theorem bivectorKernel_map_wedge2 {K : Type*} [Field K] (W : Submodule K (Fin 6 → K))
    (P : GL (Fin 4) K) :
    bivectorKernel (W.map (wedge2 P.1).mulVecLin) = (bivectorKernel W).comap (P.1ᵀ).mulVecLin := by
  ext v; simp only [mem_bivectorKernel, Submodule.mem_map, Matrix.mulVecLin_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Submodule.mem_comap]
  refine forall₂_congr fun w _ ↦ ?_
  rw [← altMatrix_wedge2_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, Matrix.mulVec_zero]⟩
  simpa [Matrix.mulVec_mulVec, P.inv_mul] using
    congrArg (fun x ↦ (↑P⁻¹ : Matrix (Fin 4) (Fin 4) K) *ᵥ x) h

/-- The dimension of `bivectorKernel W` is invariant under `wedge2 P` for `P : GL₄(K)`. -/
theorem finrank_bivectorKernel_map_wedge2 {K : Type*} [Field K] (W : Submodule K (Fin 6 → K))
    (P : GL (Fin 4) K) :
    Module.finrank K (bivectorKernel (W.map (wedge2 P.1).mulVecLin)) =
      Module.finrank K (bivectorKernel W) := by
  rw [bivectorKernel_map_wedge2]
  let e : (Fin 4 → K) ≃ₗ[K] (Fin 4 → K) :=
    { toLinearMap := (P.1ᵀ).mulVecLin, invFun := ((↑P⁻¹ : Matrix (Fin 4) (Fin 4) K)ᵀ).mulVecLin
      left_inv := fun v ↦ by
        change ((↑P⁻¹ : Matrix (Fin 4) (Fin 4) K)ᵀ) *ᵥ (P.1ᵀ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.mul_inv, Matrix.transpose_one,
          Matrix.one_mulVec]
      right_inv := fun v ↦ by
        change P.1ᵀ *ᵥ ((↑P⁻¹ : Matrix (Fin 4) (Fin 4) K)ᵀ *ᵥ v) = v
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, P.inv_mul, Matrix.transpose_one,
          Matrix.one_mulVec] }
  have hsub : (bivectorKernel W).comap e.toLinearMap =
      (bivectorKernel W).map e.symm.toLinearMap := by
    ext v; simp only [Submodule.mem_comap, Submodule.mem_map, LinearEquiv.coe_coe]
    exact ⟨fun hv ↦ ⟨e v, hv, e.symm_apply_apply v⟩, fun ⟨y, hy, hy'⟩ ↦ by simpa [← hy'] using hy⟩
  rw [hsub]; exact (e.symm.submoduleMap (bivectorKernel W)).finrank_eq.symm

/-- Representative `3`-dimensional `G`-isotropic subspace `span {e₀, e₁, e₂}` (first family). -/
def alphaPlane (K : Type*) [Field K] : Submodule K (Fin 6 → K) :=
  Submodule.span K {Pi.single (0 : Fin 6) (1 : K), Pi.single 1 1, Pi.single 2 1}

/-- Definitional unfolding of `alphaPlane`. -/
theorem alphaPlane_def (K : Type*) [Field K] : alphaPlane K =
    Submodule.span K {Pi.single (0 : Fin 6) (1 : K), Pi.single 1 1, Pi.single 2 1} := by rfl

/-- Representative `3`-dimensional `G`-isotropic subspace `span {e₀, e₁, e₃}` (second family). -/
def betaPlane (K : Type*) [Field K] : Submodule K (Fin 6 → K) :=
  Submodule.span K {Pi.single (0 : Fin 6) (1 : K), Pi.single 1 1, Pi.single 3 1}

/-- Definitional unfolding of `betaPlane`. -/
theorem betaPlane_def (K : Type*) [Field K] : betaPlane K =
    Submodule.span K {Pi.single (0 : Fin 6) (1 : K), Pi.single 1 1, Pi.single 3 1} := by rfl

private theorem span_three_single_mem {K : Type*} [Field K] {a b c : Fin 6} {z : Fin 6 → K}
    (hz : z = z a • Pi.single a (1 : K) + z b • Pi.single b 1 + z c • Pi.single c 1) :
    z ∈ Submodule.span K {Pi.single a (1 : K), Pi.single b 1, Pi.single c 1} := by
  rw [hz]; exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))) (Submodule.smul_mem _ _
    (Submodule.subset_span (by simp)))) (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

/-- Coordinate characterization of `alphaPlane K`: `z ∈ alphaPlane K` iff `z 3 = z 4 = z 5 = 0`. -/
@[simp] theorem mem_alphaPlane_iff {K : Type*} [Field K] (z : Fin 6 → K) :
    z ∈ alphaPlane K ↔ z 3 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := by
  refine ⟨fun hz ↦ ?_, fun ⟨h3, h4, h5⟩ ↦ ?_⟩
  · rw [alphaPlane_def] at hz
    induction hz using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> simp
    | zero => simp | add x y _ _ hx hy => simp [hx, hy] | smul c x _ hx => simp [hx]
  · rw [alphaPlane_def]; exact span_three_single_mem (by ext i; fin_cases i <;> simp [h3, h4, h5])

/-- Coordinate characterization of `betaPlane K`: `z ∈ betaPlane K` iff `z 2 = z 4 = z 5 = 0`. -/
@[simp] theorem mem_betaPlane_iff {K : Type*} [Field K] (z : Fin 6 → K) :
    z ∈ betaPlane K ↔ z 2 = 0 ∧ z 4 = 0 ∧ z 5 = 0 := by
  refine ⟨fun hz ↦ ?_, fun ⟨h2, h4, h5⟩ ↦ ?_⟩
  · rw [betaPlane_def] at hz
    induction hz using Submodule.span_induction with
    | mem x hx => rcases hx with rfl | rfl | rfl <;> simp
    | zero => simp | add x y _ _ hx hy => simp [hx, hy] | smul c x _ hx => simp [hx]
  · rw [betaPlane_def]; exact span_three_single_mem (by ext i; fin_cases i <;> simp [h2, h4, h5])

/-- `alphaPlane K` has dimension `3`. -/
theorem finrank_alphaPlane (K : Type*) [Field K] : Module.finrank K (alphaPlane K) = 3 := by
  let e : (Fin 3 → K) ≃ₗ[K] alphaPlane K :=
    { toFun := fun v ↦ ⟨![v 0, v 1, v 2, 0, 0, 0], by simp⟩, invFun := fun z v ↦ z.1 ⟨v.1, by omega⟩
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by
        ext i; have hz := (mem_alphaPlane_iff z.1).mp z.2; fin_cases i <;> simp [hz] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- `betaPlane K` has dimension `3`. -/
theorem finrank_betaPlane (K : Type*) [Field K] : Module.finrank K (betaPlane K) = 3 := by
  let e : (Fin 3 → K) ≃ₗ[K] betaPlane K :=
    { toFun := fun v ↦ ⟨![v 0, v 1, 0, v 2, 0, 0], by simp⟩
      invFun := fun z v ↦ match v with | 0 => z.1 0 | 1 => z.1 1 | 2 => z.1 3
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      left_inv := fun _ ↦ by ext i; fin_cases i <;> rfl
      right_inv := fun z ↦ by
        ext i; have hz := (mem_betaPlane_iff z.1).mp z.2; fin_cases i <;> simp [hz] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- `alphaPlane K` is totally isotropic for `kleinG K`. -/
theorem isTotallyIsotropic_alphaPlane (K : Type*) [Field K] :
    (kleinG K).IsTotallyIsotropic (alphaPlane K) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
  rcases (mem_alphaPlane_iff z).mp hz with ⟨h3, h4, h5⟩; simp [kleinG_apply, h3, h4, h5]

/-- `betaPlane K` is totally isotropic for `kleinG K`. -/
theorem isTotallyIsotropic_betaPlane (K : Type*) [Field K] :
    (kleinG K).IsTotallyIsotropic (betaPlane K) := by
  rw [QuadraticMap.isTotallyIsotropic_iff]; intro z hz
  rcases (mem_betaPlane_iff z).mp hz with ⟨h2, h4, h5⟩; simp [kleinG_apply, h2, h4, h5]

private theorem bivectorKernel_e01_zero {K : Type*} [Field K] {v : Fin 4 → K}
    (h0 : altMatrix (Pi.single 0 (1 : K)) *ᵥ v = 0)
    (h1 : altMatrix (Pi.single 1 (1 : K)) *ᵥ v = 0) : v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply] using congrFun h0 1
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply] using congrFun h0 0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply] using congrFun h1 0

/-- `bivectorKernel (alphaPlane K)` is the line spanned by `Pi.single (3 : Fin 4) (1 : K)`. -/
theorem bivectorKernel_alphaPlane (K : Type*) [Field K] :
    bivectorKernel (alphaPlane K) = Submodule.span K {Pi.single (3 : Fin 4) (1 : K)} := by
  ext v; rw [alphaPlane_def, mem_bivectorKernel_span, Submodule.mem_span_singleton]
  constructor
  · intro hv; obtain ⟨hv0, hv1, hv2⟩ :=
      bivectorKernel_e01_zero (hv (Pi.single 0 1) (by simp)) (hv (Pi.single 1 1) (by simp))
    exact ⟨v 3, by ext i; fin_cases i <;> simp [hv0, hv1, hv2]⟩
  · rintro ⟨c, rfl⟩ w hw; rcases hw with rfl | rfl | rfl <;>
      · ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, altMatrix_apply]

/-- `bivectorKernel (alphaPlane K)` has dimension `1`. -/
theorem finrank_bivectorKernel_alphaPlane (K : Type*) [Field K] :
    Module.finrank K (bivectorKernel (alphaPlane K)) = 1 := by
  rw [bivectorKernel_alphaPlane]; exact finrank_span_singleton (by simp)

/-- `bivectorKernel (betaPlane K)` is trivial. -/
theorem bivectorKernel_betaPlane (K : Type*) [Field K] : bivectorKernel (betaPlane K) = ⊥ := by
  ext v; rw [betaPlane_def, mem_bivectorKernel_span, Submodule.mem_bot]
  constructor
  · intro hv; obtain ⟨hv0, hv1, hv2⟩ :=
      bivectorKernel_e01_zero (hv (Pi.single 0 1) (by simp)) (hv (Pi.single 1 1) (by simp))
    have hv3 : v 3 = 0 := by simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_four,
      altMatrix_apply] using congrFun (hv (Pi.single 3 1) (by simp)) 0
    ext i; fin_cases i <;> simp [hv0, hv1, hv2, hv3]
  · rintro rfl _ _; simp

/-- `bivectorKernel (betaPlane K)` has dimension `0`. -/
theorem finrank_bivectorKernel_betaPlane (K : Type*) [Field K] :
    Module.finrank K (bivectorKernel (betaPlane K)) = 0 := by
  rw [bivectorKernel_betaPlane, finrank_bot]

private theorem not_exists_wedge2_map_of_finrank_ne {K : Type*} [Field K]
    {W₁ W₂ : Submodule K (Fin 6 → K)}
    (hne : Module.finrank K (bivectorKernel W₁) ≠ Module.finrank K (bivectorKernel W₂)) :
    ¬ ∃ P : GL (Fin 4) K, W₁.map (wedge2 P.1).mulVecLin = W₂ := by
  rintro ⟨P, hP⟩; have h := congrArg (fun W ↦ Module.finrank K (bivectorKernel W)) hP
  rw [finrank_bivectorKernel_map_wedge2] at h; exact hne h

/-- No element `P : GL₄(K)` maps `alphaPlane K` to `betaPlane K` via `wedge2 P`. -/
theorem not_exists_wedge2_map_alphaPlane_eq_betaPlane (K : Type*) [Field K] :
    ¬ ∃ P : GL (Fin 4) K, (alphaPlane K).map (wedge2 P.1).mulVecLin = betaPlane K :=
  not_exists_wedge2_map_of_finrank_ne <| by
    rw [finrank_bivectorKernel_alphaPlane, finrank_bivectorKernel_betaPlane]; decide

/-- No element `P : GL₄(K)` maps `betaPlane K` to `alphaPlane K` via `wedge2 P`. -/
theorem not_exists_wedge2_map_betaPlane_eq_alphaPlane (K : Type*) [Field K] :
    ¬ ∃ P : GL (Fin 4) K, (betaPlane K).map (wedge2 P.1).mulVecLin = alphaPlane K :=
  not_exists_wedge2_map_of_finrank_ne <| by
    rw [finrank_bivectorKernel_betaPlane, finrank_bivectorKernel_alphaPlane]; decide

private def swap03Mat (K : Type*) [Field K] : Matrix (Fin 4) (Fin 4) K :=
  Matrix.of fun i j ↦ if i = Equiv.swap 0 3 j then 1 else 0

private theorem swap03Mat_mul_self (K : Type*) [Field K] : swap03Mat K * swap03Mat K = 1 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [swap03Mat, Equiv.swap_apply_def]

private theorem wedge2_swap03Mat_mulVec (K : Type*) [Field K] (z : Fin 6 → K) :
    wedge2 (swap03Mat K) *ᵥ z = ![-z 4, -z 5, z 2, -z 3, -z 0, -z 1] := by
  ext p; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_six]
  fin_cases p <;> simp [swap03Mat, wedge2_apply, Equiv.swap_apply_def]

private theorem mem_map_mulVecLin_of_mul_self {K : Type*} [Field K] {M : Matrix (Fin 6) (Fin 6) K}
    (hMM : M * M = 1) (W : Submodule K (Fin 6 → K)) (z : Fin 6 → K) :
    z ∈ W.map M.mulVecLin ↔ M *ᵥ z ∈ W := by
  rw [Submodule.mem_map]; refine ⟨fun ⟨w, hw, h⟩ ↦ ?_, fun h ↦ ⟨M *ᵥ z, h, ?_⟩⟩
  · have hm : M *ᵥ z = w := by rw [← h, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMM]; simp
    exact hm ▸ hw
  · rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hMM]; simp

private theorem map_bG_swap03_orbit {K : Type*} [Field K] (W₁ W₂ : Submodule K (Fin 6 → K))
    (h : ∀ z : Fin 6 → K, bG K *ᵥ z ∈ W₁ ↔ wedge2 (swap03Mat K) *ᵥ z ∈ W₂) :
    ∃ P : GL (Fin 4) K, W₁.map (bG K).mulVecLin = W₂.map (wedge2 P.1).mulVecLin := by
  have hw2 : wedge2 (swap03Mat K) * wedge2 (swap03Mat K) = 1 := by
    rw [← wedge2_mul, swap03Mat_mul_self, wedge2_one]
  refine ⟨⟨swap03Mat K, swap03Mat K, swap03Mat_mul_self K, swap03Mat_mul_self K⟩, ?_⟩
  ext z; change z ∈ W₁.map (bG K).mulVecLin ↔ z ∈ W₂.map (wedge2 (swap03Mat K)).mulVecLin
  rw [mem_map_mulVecLin_of_mul_self (bG_mul_self K), mem_map_mulVecLin_of_mul_self hw2]; exact h z

/-- `(bG K).mulVecLin` preserves `kleinG K`. -/
theorem kleinG_comp_bG (K : Type*) [Field K] : (kleinG K).comp (bG K).mulVecLin = kleinG K :=
  dualQuad_kleinG K

/-- `(bG K).mulVecLin` maps `alphaPlane K` into the `GL₄(K)`-orbit of `betaPlane K`. -/
theorem map_bG_alphaPlane_mem_wedge2_orbit_betaPlane (K : Type*) [Field K] :
    ∃ P : GL (Fin 4) K, (alphaPlane K).map (bG K).mulVecLin =
      (betaPlane K).map (wedge2 P.1).mulVecLin :=
  map_bG_swap03_orbit _ _ fun z ↦ by simp [bG_mulVec, wedge2_swap03Mat_mulVec, neg_eq_zero]; tauto

/-- `(bG K).mulVecLin` maps `betaPlane K` into the `GL₄(K)`-orbit of `alphaPlane K`. -/
theorem map_bG_betaPlane_mem_wedge2_orbit_alphaPlane (K : Type*) [Field K] :
    ∃ P : GL (Fin 4) K, (betaPlane K).map (bG K).mulVecLin =
      (alphaPlane K).map (wedge2 P.1).mulVecLin :=
  map_bG_swap03_orbit _ _ fun z ↦ by simp [bG_mulVec, wedge2_swap03Mat_mulVec, neg_eq_zero]; tauto

end IndexTwoFamilies

/-! ### 4. Diagonal Formula and Rational Non-Vacuity Witness -/

section Witnesses

private def pairBlockEquiv : Fin 2 ⊕ (Fin 2 ⊕ Fin 2) ≃ Fin 6 where
  toFun | .inl 0 => 0 | .inl 1 => 5 | .inr (.inl 0) => 1 | .inr (.inl 1) => 4
        | .inr (.inr 0) => 2 | .inr (.inr 1) => 3
  invFun | 0 => .inl 0 | 1 => .inr (.inl 0) | 2 => .inr (.inr 0)
         | 3 => .inr (.inr 1) | 4 => .inr (.inl 1) | 5 => .inl 1
  left_inv x := by rcases x with i | (i | i) <;> fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Closed-form product formula for `modelDetPoly` of a diagonal quadratic form. -/
theorem modelDetPoly_diagonal {K : Type*} [Field K] (lam : Kˣ) (a : Fin 6 → K) :
    modelDetPoly lam (quadOfUpper (Matrix.diagonal a)) =
      -((Polynomial.C (lam.1 ^ 2) * Polynomial.X ^ 2 - Polynomial.C (4 * a 0 * a 5)) *
        (Polynomial.C (lam.1 ^ 2) * Polynomial.X ^ 2 - Polynomial.C (4 * a 1 * a 4)) *
        (Polynomial.C (lam.1 ^ 2) * Polynomial.X ^ 2 - Polynomial.C (4 * a 2 * a 3))) := by
  have hsymm : ∀ i j : Fin 6, Matrix.diagonal a j i = Matrix.diagonal a i j := fun i j ↦ by
    by_cases hij : i = j <;> simp [hij, eq_comm]
  have hhess : hessianMat (quadOfUpper (Matrix.diagonal a)) = Matrix.diagonal (2 * a ·) := by
    ext i j; by_cases hij : i = j
    · subst hij; rw [hessianMat_diag, coeffUpper_quadOfUpper hsymm]; simp
    · rw [hessianMat_eq_coeffUpper_of_ne _ hij, coeffUpper_quadOfUpper hsymm]; simp [hij]
  rw [modelDetPoly_def, hhess]
  let lx := Polynomial.C lam.1 * Polynomial.X; let c (i : Fin 6) := -Polynomial.C (2 * a i)
  let B0 : Matrix (Fin 2) (Fin 2) (Polynomial K) := !![c 0, lx; lx, c 5]
  let B1 : Matrix (Fin 2) (Fin 2) (Polynomial K) := !![c 1, -lx; -lx, c 4]
  let B2 : Matrix (Fin 2) (Fin 2) (Polynomial K) := !![c 2, lx; lx, c 3]
  have hmat :
      ((Polynomial.C lam.1 • ((Polynomial.X (R := K)) • (bG K).map (Polynomial.C (R := K)))) -
        (Matrix.diagonal (2 * a ·)).map (Polynomial.C (R := K))).reindex
          pairBlockEquiv.symm pairBlockEquiv.symm =
        Matrix.fromBlocks B0 0 0 (Matrix.fromBlocks B1 0 0 B2) := by
    ext x y; rcases x with i | (i | i) <;> rcases y with j | (j | j) <;> fin_cases i <;>
      fin_cases j <;> simp [pairBlockEquiv, B0, B1, B2, c, lx, bG_apply,
        Matrix.smul_apply, smul_eq_mul]
  rw [← Matrix.det_reindex_self pairBlockEquiv.symm, hmat, Matrix.det_fromBlocks_zero₁₂,
    Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_two, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [B0, B1, B2, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, c, lx,
    Polynomial.C_mul, Polynomial.C_pow, map_ofNat]; ring

/-- Non-vacuity witness over `ℚ`: `f(x) = (x^2 - 1)(x^2 - 4)(x^2 - 9)` is a separable degree-`6`
polynomial with rational model `(1, diag(1/4, 1, 9/4, 1, 1, 1))`. -/
theorem witness_rat_isModel :
    let f : Polynomial ℚ :=
      (Polynomial.X ^ 2 - 1) * (Polynomial.X ^ 2 - 4) * (Polynomial.X ^ 2 - 9)
    let H : QuadraticForm ℚ (Fin 6 → ℚ) :=
      quadOfUpper (Matrix.diagonal ![1 / 4, 1, 9 / 4, 1, 1, 1])
    f.natDegree = 6 ∧ f.Separable ∧ IsModel f 1 H := by
  intro f H; let r : Fin 6 → ℚ := ![-3, -2, -1, 1, 2, 3]
  have hf_prod : f = ∏ i : Fin 6, (Polynomial.X - Polynomial.C (r i)) := by
    dsimp [f, r]; rw [Fin.prod_univ_six]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, map_neg, map_one, map_ofNat]; ring
  have hf_monic : f.Monic :=
    hf_prod ▸ Polynomial.monic_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _
  have hf_deg : f.natDegree = 6 := by
    rw [hf_prod, Polynomial.natDegree_prod_of_monic _ _ fun i _ ↦ Polynomial.monic_X_sub_C _]; simp
  have hf_sep : f.Separable := by
    rw [← Polynomial.discr_ne_zero_iff hf_monic.ne_zero, hf_prod, Polynomial.discr_prod_X_sub_C,
      Finset.prod_ne_zero_iff]
    refine fun i _ ↦ Finset.prod_ne_zero_iff.mpr fun j hj ↦ pow_ne_zero 2 ?_
    have hij := Finset.mem_Ioi.mp hj; fin_cases i <;> fin_cases j <;> simp_all [r] <;> norm_num
  refine ⟨hf_deg, hf_sep, ?_⟩
  rw [isModel_iff, show f.coeff 6 = 1 from hf_deg ▸ hf_monic.leadingCoeff]
  exact ⟨one_ne_zero, by rw [modelDetPoly_diagonal]; dsimp [f]; norm_num [map_ofNat]⟩

end Witnesses

end Papers.arxiv_2309_06220
