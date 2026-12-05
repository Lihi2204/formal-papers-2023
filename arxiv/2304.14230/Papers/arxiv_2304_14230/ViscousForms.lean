module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Frachon, Erik Nilsson, Sara Zahedi,
   "Divergence-free cut finite element methods for Stokes flow", arXiv:2304.14230 (v1),
   https://arxiv.org/abs/2304.14230, DOI: https://doi.org/10.1007/s10543-024-01040-x. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14230.EdgeAndNormalForms

/-!
# Viscous and Nitsche Boundary Forms (`formA`, `calA`, `formASplit`, `calASplit`)

This module defines the Method NC viscous/Nitsche bilinear forms `formA` (`eq. (16)`) and
`calA` (`eq. (10)`), together with their split tangential/normal penalty variants `formASplit`
and `calASplit` used in `Section 7.2` (`NumericalExample.tex:408`), and proves symmetry/diagonal
cancellation (`formA_self_eq`, `formASplit_self_eq`), coincidence when `\lambda_{u_t} =
\lambda_{u_n} = \lambda_{\mathbf{u}}` (`formASplit_eq_formA`, `calASplit_eq_calA`), `@[simp]`
zero rules, and bilinearity APIs.

## Main declarations

* `formA`, `formA_def`, `formA_self_eq`.
* `calA`, `calA_def`.
* `formASplit`, `formASplit_def`, `formASplit_self_eq`, `formASplit_eq_formA`.
* `calASplit`, `calASplit_def`, `calASplit_eq_calA`.

## Source correspondence

* `NumericalMethods.tex` (`\label{sec:method_wang}`, `eqs. (10), (16)`): `formA`, `calA`.
* `NumericalExample.tex` (`line 408`): `formASplit`, `calASplit`, `formASplit_eq_formA`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Private Bulk Viscous and Boundary Nitsche Building Blocks -/

private noncomputable def bulkViscous (M : CutMesh2D) (mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega,
      mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (v.1 T i)) x⟫_ℝ

private lemma bulkViscous_symm (M : CutMesh2D) (mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bulkViscous M mu u v = bulkViscous M mu v u := by
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ mu * ∑ i : Fin 2,
        ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (v.1 T i)) x⟫_ℝ) =
      fun x ↦ mu * ∑ i : Fin 2,
        ⟪grad2D (evalPoly2 (v.1 T i)) x, grad2D (evalPoly2 (u.1 T i)) x⟫_ℝ := by
    ext x
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ real_inner_comm _ _
  rw [heq]

private lemma bulkViscous_zero_left (M : CutMesh2D) (mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    bulkViscous M mu 0 v = 0 := by
  have hg0 : grad2D (evalPoly2 0) = 0 := by
    ext x i; rw [grad2D_evalPoly2_apply, map_zero, evalPoly2_zero]; rfl
  rw [bulkViscous]
  refine Finset.sum_eq_zero fun T _ ↦ ?_
  have hz : (0 : VelocitySpace M k fam).1 T = 0 := velocitySpace_zero_apply T
  simp only [hz, Pi.zero_apply, hg0, Pi.zero_apply, inner_zero_left, Finset.sum_const_zero,
    mul_zero, integral_zero]

private lemma bulkViscous_add_left (M : CutMesh2D) (mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u₁ u₂ v : VelocitySpace M k fam) :
    bulkViscous M mu (u₁ + u₂) v = bulkViscous M mu u₁ v + bulkViscous M mu u₂ v := by
  have hc : ∀ w : VelocitySpace M k fam, ∀ T ∈ M.activeElems, Continuous (fun x ↦
      mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (w.1 T i)) x, grad2D (evalPoly2 (v.1 T i)) x⟫_ℝ) :=
    fun _ _ _ ↦ by
      simp_rw [Fin.sum_univ_two]
      exact continuous_const.mul
        (((grad2D_evalPoly2_continuous _).inner (grad2D_evalPoly2_continuous _)).add
         ((grad2D_evalPoly2_continuous _).inner (grad2D_evalPoly2_continuous _)))
  rw [bulkViscous, bulkViscous, bulkViscous, ← activeSum_integral_add M _ _ (hc u₁) (hc u₂)]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp only [velocitySpace_add_apply, Pi.add_apply, grad2D_evalPoly2_apply, inner_vec2_eq,
    Fin.sum_univ_two, map_add, evalPoly2_add]
  ring

private lemma bulkViscous_add_right (M : CutMesh2D) (mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v₁ v₂ : VelocitySpace M k fam) :
    bulkViscous M mu u (v₁ + v₂) = bulkViscous M mu u v₁ + bulkViscous M mu u v₂ := by
  rw [bulkViscous_symm, bulkViscous_add_left, bulkViscous_symm M mu v₁ u,
    bulkViscous_symm M mu v₂ u]

private lemma bulkViscous_smul_left (M : CutMesh2D) (mu c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bulkViscous M mu (c • u) v = c * bulkViscous M mu u v := by
  rw [bulkViscous, bulkViscous, ← activeSum_integral_smul M c]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp only [velocitySpace_smul_apply, Pi.smul_apply, grad2D_evalPoly2_apply, inner_vec2_eq,
    Fin.sum_univ_two, Derivation.map_smul, evalPoly2_smul]
  ring

private lemma bulkViscous_smul_right (M : CutMesh2D) (mu c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bulkViscous M mu u (c • v) = c * bulkViscous M mu u v := by
  rw [bulkViscous_symm, bulkViscous_smul_left, bulkViscous_symm]

private noncomputable def bdryNitscheCross (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) : ℝ :=
  ∑ T ∈ M.cutElems,
    (-bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪vecNormalGrad (u.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ)
        (fun _ ↦ 1) +
     bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪evalVecPoly2 (u.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ)
        (fun _ ↦ 1))

private lemma bdryNitscheCross_skew (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    bdryNitscheCross M bdryOmega bdryNormal mu v u =
      -bdryNitscheCross M bdryOmega bdryNormal mu u v := by
  rw [bdryNitscheCross, bdryNitscheCross, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have h1 : bdryCellInner bdryOmega T
      (fun x ↦ mu * ⟪vecNormalGrad (v.1 T) bdryNormal x, evalVecPoly2 (u.1 T) x⟫_ℝ)
      (fun _ ↦ 1) =
    bdryCellInner bdryOmega T
      (fun x ↦ mu * ⟪evalVecPoly2 (u.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ)
      (fun _ ↦ 1) := by
    rw [bdryCellInner_def, bdryCellInner_def]; simp_rw [real_inner_comm]
  have h2 : bdryCellInner bdryOmega T
      (fun x ↦ mu * ⟪evalVecPoly2 (v.1 T) x, vecNormalGrad (u.1 T) bdryNormal x⟫_ℝ)
      (fun _ ↦ 1) =
    bdryCellInner bdryOmega T
      (fun x ↦ mu * ⟪vecNormalGrad (u.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ)
      (fun _ ↦ 1) := by
    rw [bdryCellInner_def, bdryCellInner_def]; simp_rw [real_inner_comm]
  rw [h1, h2]
  ring

private lemma bdryNitscheCross_self_eq_zero (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    bdryNitscheCross M bdryOmega bdryNormal mu u u = 0 := by
  linarith [bdryNitscheCross_skew M bdryOmega bdryNormal mu u u]

private lemma bdryNitscheCross_zero_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    bdryNitscheCross M bdryOmega bdryNormal mu 0 v = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  simp [bdryNitscheCross, velocitySpace_zero_apply, hf0]

private lemma bdryNitscheCross_add_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (mu : ℝ) {k : ℕ} {fam : HDivFamily} (u₁ u₂ v : VelocitySpace M k fam) :
    bdryNitscheCross M bdryOmega bdryNormal mu (u₁ + u₂) v =
      bdryNitscheCross M bdryOmega bdryNormal mu u₁ v +
      bdryNitscheCross M bdryOmega bdryNormal mu u₂ v := by
  rw [bdryNitscheCross, bdryNitscheCross, bdryNitscheCross, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hadd : (u₁ + u₂).1 T = u₁.1 T + u₂.1 T := rfl
  have he1 : (fun x ↦ mu * ⟪vecNormalGrad (u₁.1 T + u₂.1 T) bdryNormal x,
      evalVecPoly2 (v.1 T) x⟫_ℝ) =
      fun x ↦ mu * ⟪vecNormalGrad (u₁.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ +
        mu * ⟪vecNormalGrad (u₂.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ := by
    ext x; rw [vecNormalGrad_add, inner_add_left, mul_add]
  have he2 : (fun x ↦ mu * ⟪evalVecPoly2 (u₁.1 T + u₂.1 T) x,
      vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) =
      fun x ↦ mu * ⟪evalVecPoly2 (u₁.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ +
        mu * ⟪evalVecPoly2 (u₂.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ := by
    ext x; rw [evalVecPoly2_add, inner_add_left, mul_add]
  have hi1 : ∀ wT : Fin 2 → MvPolynomial (Fin 2) ℝ, IntegrableOn
      (fun x ↦ (mu * ⟪vecNormalGrad wT bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ) * 1)
      (T.closedInterior ∩ bdryOmega) μHE[1] := fun wT ↦ by
    have hfun : (fun x ↦ (mu * ⟪vecNormalGrad wT bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ) * 1) =
        fun x ↦ mu * ⟪vecNormalGrad wT bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ := by
      ext x; exact mul_one _
    rw [hfun]
    exact (bdryCellInner_polyVec_normal_integrableOn hB hT wT (v.1 T)).const_mul mu
  have hi2 : ∀ wT : Fin 2 → MvPolynomial (Fin 2) ℝ, IntegrableOn
      (fun x ↦ (mu * ⟪evalVecPoly2 wT x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) * 1)
      (T.closedInterior ∩ bdryOmega) μHE[1] := fun wT ↦ by
    have hfun : (fun x ↦ (mu * ⟪evalVecPoly2 wT x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) * 1) =
        fun x ↦ mu * ⟪evalVecPoly2 wT x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ := by
      ext x; exact mul_one _
    rw [hfun]
    exact (inner_evalVecPoly2_vecNormalGrad_integrableOn hB hT wT (v.1 T)).const_mul mu
  rw [hadd, he1, he2, bdryCellInner_add_left bdryOmega T (hi1 (u₁.1 T)) (hi1 (u₂.1 T)),
    bdryCellInner_add_left bdryOmega T (hi2 (u₁.1 T)) (hi2 (u₂.1 T))]
  ring

private lemma bdryNitscheCross_add_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (mu : ℝ) {k : ℕ} {fam : HDivFamily} (u v₁ v₂ : VelocitySpace M k fam) :
    bdryNitscheCross M bdryOmega bdryNormal mu u (v₁ + v₂) =
      bdryNitscheCross M bdryOmega bdryNormal mu u v₁ +
      bdryNitscheCross M bdryOmega bdryNormal mu u v₂ := by
  have h1 := bdryNitscheCross_add_left M hB mu v₁ v₂ u
  rw [bdryNitscheCross_skew M bdryOmega bdryNormal mu u (v₁ + v₂),
    bdryNitscheCross_skew M bdryOmega bdryNormal mu u v₁,
    bdryNitscheCross_skew M bdryOmega bdryNormal mu u v₂] at h1
  linarith

private lemma bdryNitscheCross_smul_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    bdryNitscheCross M bdryOmega bdryNormal mu (c • u) v =
      c * bdryNitscheCross M bdryOmega bdryNormal mu u v := by
  rw [bdryNitscheCross, bdryNitscheCross, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hc : (c • u).1 T = c • u.1 T := rfl
  have he1 : (fun x ↦ mu * ⟪vecNormalGrad (c • u.1 T) bdryNormal x,
      evalVecPoly2 (v.1 T) x⟫_ℝ) =
      fun x ↦ c * (mu * ⟪vecNormalGrad (u.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ) := by
    ext x; rw [vecNormalGrad_smul, real_inner_smul_left]; ring
  have he2 : (fun x ↦ mu * ⟪evalVecPoly2 (c • u.1 T) x,
      vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) =
      fun x ↦ c * (mu * ⟪evalVecPoly2 (u.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) := by
    ext x; rw [evalVecPoly2_smul, real_inner_smul_left]; ring
  rw [hc, he1, he2]
  rw [bdryCellInner_smul_left bdryOmega T c, bdryCellInner_smul_left bdryOmega T c]
  ring

private lemma bdryNitscheCross_smul_right (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    bdryNitscheCross M bdryOmega bdryNormal mu u (c • v) =
      c * bdryNitscheCross M bdryOmega bdryNormal mu u v := by
  have h1 := bdryNitscheCross_smul_left M bdryOmega bdryNormal mu c v u
  rw [bdryNitscheCross_skew M bdryOmega bdryNormal mu u (c • v),
    bdryNitscheCross_skew M bdryOmega bdryNormal mu u v] at h1
  linarith

private noncomputable def bdryNitschePenaltyVec (M : CutMesh2D) (bdryOmega : Set Vec2)
    (c : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  ∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T
      (fun x ↦ c * ⟪evalVecPoly2 (u.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ) (fun _ ↦ 1)

private lemma bdryNitschePenaltyVec_symm (M : CutMesh2D) (bdryOmega : Set Vec2)
    (c : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bdryNitschePenaltyVec M bdryOmega c u v = bdryNitschePenaltyVec M bdryOmega c v u := by
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [bdryCellInner_def, bdryCellInner_def]; simp_rw [real_inner_comm]

private lemma bdryNitschePenaltyVec_zero_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (c : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    bdryNitschePenaltyVec M bdryOmega c 0 v = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  simp [bdryNitschePenaltyVec, velocitySpace_zero_apply, hf0]

private lemma bdryNitschePenaltyVec_add_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (c : ℝ) {k : ℕ} {fam : HDivFamily} (u₁ u₂ v : VelocitySpace M k fam) :
    bdryNitschePenaltyVec M bdryOmega c (u₁ + u₂) v =
      bdryNitschePenaltyVec M bdryOmega c u₁ v + bdryNitschePenaltyVec M bdryOmega c u₂ v := by
  rw [bdryNitschePenaltyVec, bdryNitschePenaltyVec, bdryNitschePenaltyVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  have hadd : (u₁ + u₂).1 T = u₁.1 T + u₂.1 T := rfl
  have heq : (fun x ↦ c * ⟪evalVecPoly2 (u₁.1 T + u₂.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ) =
      fun x ↦ c * ⟪evalVecPoly2 (u₁.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ +
        c * ⟪evalVecPoly2 (u₂.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ := by
    ext x; rw [evalVecPoly2_add, inner_add_left, mul_add]
  rw [hadd, heq]
  exact bdryCellInner_add_left bdryOmega T
    (bdryCellInner_polyVec_prod_integrableOn hB hT c (u₁.1 T) (v.1 T))
    (bdryCellInner_polyVec_prod_integrableOn hB hT c (u₂.1 T) (v.1 T))

private lemma bdryNitschePenaltyVec_add_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (c : ℝ) {k : ℕ} {fam : HDivFamily} (u v₁ v₂ : VelocitySpace M k fam) :
    bdryNitschePenaltyVec M bdryOmega c u (v₁ + v₂) =
      bdryNitschePenaltyVec M bdryOmega c u v₁ + bdryNitschePenaltyVec M bdryOmega c u v₂ := by
  rw [bdryNitschePenaltyVec_symm, bdryNitschePenaltyVec_add_left M hB,
    bdryNitschePenaltyVec_symm M bdryOmega c v₁ u, bdryNitschePenaltyVec_symm M bdryOmega c v₂ u]

private lemma bdryNitschePenaltyVec_smul_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (c s : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bdryNitschePenaltyVec M bdryOmega c (s • u) v =
      s * bdryNitschePenaltyVec M bdryOmega c u v := by
  rw [bdryNitschePenaltyVec, bdryNitschePenaltyVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hc : (s • u).1 T = s • u.1 T := rfl
  have heq : (fun x ↦ c * ⟪evalVecPoly2 (s • u.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ) =
      fun x ↦ s * (c * ⟪evalVecPoly2 (u.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ) := by
    ext x; rw [evalVecPoly2_smul, real_inner_smul_left]; ring
  rw [hc, heq, bdryCellInner_smul_left]

private lemma bdryNitschePenaltyVec_smul_right (M : CutMesh2D) (bdryOmega : Set Vec2)
    (c s : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bdryNitschePenaltyVec M bdryOmega c u (s • v) =
      s * bdryNitschePenaltyVec M bdryOmega c u v := by
  rw [bdryNitschePenaltyVec_symm, bdryNitschePenaltyVec_smul_left, bdryNitschePenaltyVec_symm]

private noncomputable def bdryDirVecPenalty (M : CutMesh2D) (bdryOmega : Set Vec2)
    (w : Vec2 → Vec2) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) : ℝ :=
  ∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T
      (fun x ↦ c * ⟪evalVecPoly2 (u.1 T) x, w x⟫_ℝ) (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ)

private lemma bdryDirVecPenalty_symm (M : CutMesh2D) (bdryOmega : Set Vec2)
    (w : Vec2 → Vec2) (c : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bdryDirVecPenalty M bdryOmega w c u v = bdryDirVecPenalty M bdryOmega w c v u := by
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [bdryCellInner_def, bdryCellInner_def]
  have heq : (fun x ↦ (c * ⟪evalVecPoly2 (u.1 T) x, w x⟫_ℝ) * ⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ) =
      fun x ↦ (c * ⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ) * ⟪evalVecPoly2 (u.1 T) x, w x⟫_ℝ := by
    ext x; ring
  rw [heq]

private lemma bdryDirVecPenalty_zero_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (w : Vec2 → Vec2) (c : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    bdryDirVecPenalty M bdryOmega w c 0 v = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  simp [bdryDirVecPenalty, velocitySpace_zero_apply, hf0]

private lemma bdryDirVecPenalty_add_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {w : Vec2 → Vec2}
    (hw_meas : ∀ T ∈ M.cutElems,
      AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ v : VelocitySpace M k fam) :
    bdryDirVecPenalty M bdryOmega w c (u₁ + u₂) v =
      bdryDirVecPenalty M bdryOmega w c u₁ v + bdryDirVecPenalty M bdryOmega w c u₂ v := by
  rw [bdryDirVecPenalty, bdryDirVecPenalty, bdryDirVecPenalty]
  have h1 : ∀ T ∈ M.cutElems,
      (fun x ↦ c * ⟪evalVecPoly2 ((u₁ + u₂).1 T) x, w x⟫_ℝ) =
        fun x ↦ c * ⟪evalVecPoly2 (u₁.1 T) x, w x⟫_ℝ +
          c * ⟪evalVecPoly2 (u₂.1 T) x, w x⟫_ℝ := fun T _ ↦ by
    ext x; simp [velocitySpace_add_apply, inner_add_left]; ring
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [h1 T hT]]
  exact cutSum_bdryCellInner_add_left M bdryOmega _ _ _
    (fun T hT ↦ bdryCellInner_inner_bdryVec_prod_integrableOn hB hT (hw_meas T hT) hw_unit
      c (u₁.1 T) (v.1 T))
    (fun T hT ↦ bdryCellInner_inner_bdryVec_prod_integrableOn hB hT (hw_meas T hT) hw_unit
      c (u₂.1 T) (v.1 T))

private lemma bdryDirVecPenalty_add_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {w : Vec2 → Vec2}
    (hw_meas : ∀ T ∈ M.cutElems,
      AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v₁ v₂ : VelocitySpace M k fam) :
    bdryDirVecPenalty M bdryOmega w c u (v₁ + v₂) =
      bdryDirVecPenalty M bdryOmega w c u v₁ + bdryDirVecPenalty M bdryOmega w c u v₂ := by
  rw [bdryDirVecPenalty_symm, bdryDirVecPenalty_add_left M hB hw_meas hw_unit,
    bdryDirVecPenalty_symm M bdryOmega w c v₁ u, bdryDirVecPenalty_symm M bdryOmega w c v₂ u]

private lemma bdryDirVecPenalty_smul_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (w : Vec2 → Vec2) (c s : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bdryDirVecPenalty M bdryOmega w c (s • u) v =
      s * bdryDirVecPenalty M bdryOmega w c u v := by
  rw [bdryDirVecPenalty, bdryDirVecPenalty, ← cutSum_bdryCellInner_smul_left]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ c * ⟪evalVecPoly2 ((s • u).1 T) x, w x⟫_ℝ) =
      fun x ↦ s * (c * ⟪evalVecPoly2 (u.1 T) x, w x⟫_ℝ) := by
    ext x; simp [velocitySpace_smul_apply, real_inner_smul_left]; ring
  rw [heq]

private lemma bdryDirVecPenalty_smul_right (M : CutMesh2D) (bdryOmega : Set Vec2)
    (w : Vec2 → Vec2) (c s : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    bdryDirVecPenalty M bdryOmega w c u (s • v) =
      s * bdryDirVecPenalty M bdryOmega w c u v := by
  rw [bdryDirVecPenalty_symm, bdryDirVecPenalty_smul_left, bdryDirVecPenalty_symm]

/-! ### 2. Method NC Viscous Forms `formA` (`eq. (16)`) and `calA` (`eq. (10)`) -/

/-- Method NC viscous and Nitsche boundary bilinear form `a(\mathbf{u}_h, \mathbf{v}_h)`
(`eq. (16)`, `\label{eq:a}`). -/
noncomputable def formA (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega,
      mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (v.1 T i)) x⟫_ℝ) +
  (∑ T ∈ M.cutElems,
    (-bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪vecNormalGrad (u.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ)
        (fun _ ↦ 1) +
     bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪evalVecPoly2 (u.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ)
        (fun _ ↦ 1) +
     bdryCellInner bdryOmega T
        (fun x ↦ lambdaU * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ)
        (fun _ ↦ 1))) +
  formT M h lambdaT mu u v

lemma formA_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT u v =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (v.1 T i)) x⟫_ℝ) +
      (∑ T ∈ M.cutElems,
        (-bdryCellInner bdryOmega T
            (fun x ↦ mu * ⟪vecNormalGrad (u.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ)
            (fun _ ↦ 1) +
         bdryCellInner bdryOmega T
            (fun x ↦ mu * ⟪evalVecPoly2 (u.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ)
            (fun _ ↦ 1) +
         bdryCellInner bdryOmega T
            (fun x ↦ lambdaU * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, evalVecPoly2 (v.1 T) x⟫_ℝ)
            (fun _ ↦ 1))) +
      formT M h lambdaT mu u v := by
  rw [formA]

private lemma formA_eq_parts (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT u v =
      bulkViscous M mu u v + bdryNitscheCross M bdryOmega bdryNormal mu u v +
        bdryNitschePenaltyVec M bdryOmega (lambdaU * h⁻¹) u v + formT M h lambdaT mu u v := by
  rw [formA_def, bulkViscous, bdryNitscheCross, bdryNitschePenaltyVec]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Anti-symmetry cancellation of `a(\mathbf{u}_h, \mathbf{u}_h)` (`NumericalMethods.tex:37`). -/
theorem formA_self_eq (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT u u =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (u.1 T i)) x⟫_ℝ) +
      (∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ lambdaU * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, evalVecPoly2 (u.1 T) x⟫_ℝ)
          (fun _ ↦ 1)) +
      formT M h lambdaT mu u u := by
  rw [formA_eq_parts, bdryNitscheCross_self_eq_zero, bulkViscous, bdryNitschePenaltyVec]
  ring

@[simp] lemma formA_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT 0 v = 0 := by
  rw [formA_eq_parts, bulkViscous_zero_left, bdryNitscheCross_zero_left,
    bdryNitschePenaltyVec_zero_left, formT_zero_left]
  ring

@[simp] lemma formA_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT u 0 = 0 := by
  rw [formA_eq_parts, bulkViscous_symm, bulkViscous_zero_left, bdryNitscheCross_skew,
    bdryNitscheCross_zero_left, bdryNitschePenaltyVec_symm, bdryNitschePenaltyVec_zero_left,
    formT_zero_right]
  ring

lemma formA_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ v : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT (u₁ + u₂) v =
      formA M hB h mu lambdaU lambdaT u₁ v + formA M hB h mu lambdaU lambdaT u₂ v := by
  rw [formA_eq_parts, formA_eq_parts, formA_eq_parts, bulkViscous_add_left,
    bdryNitscheCross_add_left M hB, bdryNitschePenaltyVec_add_left M hB, formT_add_left]
  ring

lemma formA_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v₁ v₂ : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT u (v₁ + v₂) =
      formA M hB h mu lambdaU lambdaT u v₁ + formA M hB h mu lambdaU lambdaT u v₂ := by
  rw [formA_eq_parts, formA_eq_parts, formA_eq_parts, bulkViscous_add_right,
    bdryNitscheCross_add_right M hB, bdryNitschePenaltyVec_add_right M hB, formT_add_right]
  ring

lemma formA_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT (c • u) v =
      c * formA M hB h mu lambdaU lambdaT u v := by
  rw [formA_eq_parts, formA_eq_parts, bulkViscous_smul_left, bdryNitscheCross_smul_left,
    bdryNitschePenaltyVec_smul_left, formT_smul_left]
  ring

lemma formA_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formA M hB h mu lambdaU lambdaT u (c • v) =
      c * formA M hB h mu lambdaU lambdaT u v := by
  rw [formA_eq_parts, formA_eq_parts, bulkViscous_smul_right, bdryNitscheCross_smul_right,
    bdryNitschePenaltyVec_smul_right, formT_smul_right]
  ring

/-- Stabilized Method NC bilinear form `\mathcal{A}(\mathbf{u}_h, \mathbf{v}_h)`
(`eq. (10)`, `\label{eq:Af}`, with `\gamma_a = -1`). -/
noncomputable def calA (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) : ℝ :=
  formA M hB h mu lambdaU lambdaT u v + stabA M h tauA (-1) u v

lemma calA_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    calA M hB h mu lambdaU lambdaT tauA u v =
      formA M hB h mu lambdaU lambdaT u v + stabA M h tauA (-1) u v := by
  rw [calA]

@[simp] lemma calA_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    calA M hB h mu lambdaU lambdaT tauA 0 v = 0 := by
  rw [calA_def, formA_zero_left, stabA_zero_left, add_zero]

@[simp] lemma calA_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    calA M hB h mu lambdaU lambdaT tauA u 0 = 0 := by
  rw [calA_def, formA_zero_right, stabA_zero_right, add_zero]

lemma calA_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ v : VelocitySpace M k fam) :
    calA M hB h mu lambdaU lambdaT tauA (u₁ + u₂) v =
      calA M hB h mu lambdaU lambdaT tauA u₁ v + calA M hB h mu lambdaU lambdaT tauA u₂ v := by
  rw [calA_def, calA_def, calA_def, formA_add_left, stabA_add_left]; ring

lemma calA_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v₁ v₂ : VelocitySpace M k fam) :
    calA M hB h mu lambdaU lambdaT tauA u (v₁ + v₂) =
      calA M hB h mu lambdaU lambdaT tauA u v₁ + calA M hB h mu lambdaU lambdaT tauA u v₂ := by
  rw [calA_def, calA_def, calA_def, formA_add_right, stabA_add_right]; ring

lemma calA_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    calA M hB h mu lambdaU lambdaT tauA (c • u) v =
      c * calA M hB h mu lambdaU lambdaT tauA u v := by
  rw [calA_def, calA_def, formA_smul_left, stabA_smul_left]; ring

lemma calA_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    calA M hB h mu lambdaU lambdaT tauA u (c • v) =
      c * calA M hB h mu lambdaU lambdaT tauA u v := by
  rw [calA_def, calA_def, formA_smul_right, stabA_smul_right]; ring

/-! ### 3. Split-Penalty Viscous Forms `formASplit` and `calASplit` (`NumericalExample.tex:408`) -/

/-- Method NC bilinear form with tangential/normal split Nitsche boundary penalties
`(\lambda_{u_t} h^{-1} \mathbf{u}_h \cdot \mathbf{t}, \mathbf{v}_h \cdot \mathbf{t}) +
(\lambda_{u_n} h^{-1} \mathbf{u}_h \cdot \mathbf{n}, \mathbf{v}_h \cdot \mathbf{n})`
(`NumericalExample.tex:408`). -/
noncomputable def formASplit (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega,
      mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (v.1 T i)) x⟫_ℝ) +
  (∑ T ∈ M.cutElems,
    (-bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪vecNormalGrad (u.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ)
        (fun _ ↦ 1) +
     bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪evalVecPoly2 (u.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ)
        (fun _ ↦ 1) +
     bdryCellInner bdryOmega T
        (fun x ↦ lambdaUt * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryTangent bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryTangent bdryNormal x⟫_ℝ) +
     bdryCellInner bdryOmega T
        (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ))) +
  formT M h lambdaT mu u v

lemma formASplit_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT u v =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (v.1 T i)) x⟫_ℝ) +
      (∑ T ∈ M.cutElems,
        (-bdryCellInner bdryOmega T
            (fun x ↦ mu * ⟪vecNormalGrad (u.1 T) bdryNormal x, evalVecPoly2 (v.1 T) x⟫_ℝ)
            (fun _ ↦ 1) +
         bdryCellInner bdryOmega T
            (fun x ↦ mu * ⟪evalVecPoly2 (u.1 T) x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ)
            (fun _ ↦ 1) +
         bdryCellInner bdryOmega T
            (fun x ↦ lambdaUt * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryTangent bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryTangent bdryNormal x⟫_ℝ) +
         bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ))) +
      formT M h lambdaT mu u v := by
  rw [formASplit]

private lemma formASplit_eq_parts (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT u v =
      bulkViscous M mu u v + bdryNitscheCross M bdryOmega bdryNormal mu u v +
        bdryDirVecPenalty M bdryOmega (bdryTangent bdryNormal) (lambdaUt * h⁻¹) u v +
        bdryDirVecPenalty M bdryOmega bdryNormal (lambdaUn * h⁻¹) u v +
        formT M h lambdaT mu u v := by
  rw [formASplit_def, bulkViscous, bdryNitscheCross, bdryDirVecPenalty, bdryDirVecPenalty]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Diagonal cancellation for `formASplit`. -/
theorem formASplit_self_eq (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT u u =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          mu * ∑ i : Fin 2, ⟪grad2D (evalPoly2 (u.1 T i)) x, grad2D (evalPoly2 (u.1 T i)) x⟫_ℝ) +
      (∑ T ∈ M.cutElems,
        (bdryCellInner bdryOmega T
            (fun x ↦ lambdaUt * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryTangent bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryTangent bdryNormal x⟫_ℝ) +
         bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ))) +
      formT M h lambdaT mu u u := by
  rw [formASplit_eq_parts, bdryNitscheCross_self_eq_zero, bulkViscous, bdryDirVecPenalty,
    bdryDirVecPenalty]
  simp_rw [Finset.sum_add_distrib]
  ring

/-- Coincidence of `formASplit` with `formA` when `\lambda_{u_t} = \lambda_{u_n} =
\lambda_{\mathbf{u}}`. -/
theorem formASplit_eq_formA (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaU lambdaU lambdaT u v =
      formA M hB h mu lambdaU lambdaT u v := by
  have hpen :
      bdryDirVecPenalty M bdryOmega (bdryTangent bdryNormal) (lambdaU * h⁻¹) u v +
        bdryDirVecPenalty M bdryOmega bdryNormal (lambdaU * h⁻¹) u v =
      bdryNitschePenaltyVec M bdryOmega (lambdaU * h⁻¹) u v := by
    rw [bdryDirVecPenalty, bdryDirVecPenalty, bdryNitschePenaltyVec, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    rw [bdryCellInner_def, bdryCellInner_def, bdryCellInner_def,
      ← integral_add
        (bdryCellInner_inner_bdryVec_prod_integrableOn hB hT (bdryTangent_aestronglyMeasurable hB T)
          (fun x hx ↦ norm_bdryTangent (hB.normal_unit x hx)) (lambdaU * h⁻¹) (u.1 T) (v.1 T))
        (bdryCellInner_inner_bdryVec_prod_integrableOn hB hT (bdryNormal_aestronglyMeasurable hB T)
          hB.normal_unit (lambdaU * h⁻¹) (u.1 T) (v.1 T))]
    refine setIntegral_congr_fun
      ((FiniteElement.isCompact_closedInterior T).measurableSet.inter hB.bdry_measurable)
      fun x hx ↦ ?_
    have horth := inner_bdryTangent_add_inner_bdryNormal_eq (hB.normal_unit x hx.2)
      (evalVecPoly2 (u.1 T) x) (evalVecPoly2 (v.1 T) x)
    linear_combination (lambdaU * h⁻¹) * horth
  rw [formASplit_eq_parts, formA_eq_parts]
  linarith

@[simp] lemma formASplit_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT 0 v = 0 := by
  rw [formASplit_eq_parts, bulkViscous_zero_left, bdryNitscheCross_zero_left,
    bdryDirVecPenalty_zero_left, bdryDirVecPenalty_zero_left, formT_zero_left]
  ring

@[simp] lemma formASplit_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT u 0 = 0 := by
  rw [formASplit_eq_parts, bulkViscous_symm, bulkViscous_zero_left, bdryNitscheCross_skew,
    bdryNitscheCross_zero_left, bdryDirVecPenalty_symm, bdryDirVecPenalty_zero_left,
    bdryDirVecPenalty_symm M bdryOmega bdryNormal, bdryDirVecPenalty_zero_left, formT_zero_right]
  ring

lemma formASplit_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ v : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT (u₁ + u₂) v =
      formASplit M hB h mu lambdaUt lambdaUn lambdaT u₁ v +
      formASplit M hB h mu lambdaUt lambdaUn lambdaT u₂ v := by
  rw [formASplit_eq_parts, formASplit_eq_parts, formASplit_eq_parts, bulkViscous_add_left,
    bdryNitscheCross_add_left M hB,
    bdryDirVecPenalty_add_left M hB (fun T _ ↦ bdryTangent_aestronglyMeasurable hB T)
      (fun x hx ↦ norm_bdryTangent (hB.normal_unit x hx)),
    bdryDirVecPenalty_add_left M hB (fun T _ ↦ bdryNormal_aestronglyMeasurable hB T) hB.normal_unit,
    formT_add_left]
  ring

lemma formASplit_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v₁ v₂ : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT u (v₁ + v₂) =
      formASplit M hB h mu lambdaUt lambdaUn lambdaT u v₁ +
      formASplit M hB h mu lambdaUt lambdaUn lambdaT u v₂ := by
  rw [formASplit_eq_parts, formASplit_eq_parts, formASplit_eq_parts, bulkViscous_add_right,
    bdryNitscheCross_add_right M hB,
    bdryDirVecPenalty_add_right M hB (fun T _ ↦ bdryTangent_aestronglyMeasurable hB T)
      (fun x hx ↦ norm_bdryTangent (hB.normal_unit x hx)),
    bdryDirVecPenalty_add_right M hB (fun T _ ↦ bdryNormal_aestronglyMeasurable hB T)
      hB.normal_unit,
    formT_add_right]
  ring

lemma formASplit_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT (c • u) v =
      c * formASplit M hB h mu lambdaUt lambdaUn lambdaT u v := by
  rw [formASplit_eq_parts, formASplit_eq_parts, bulkViscous_smul_left, bdryNitscheCross_smul_left,
    bdryDirVecPenalty_smul_left, bdryDirVecPenalty_smul_left, formT_smul_left]
  ring

lemma formASplit_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formASplit M hB h mu lambdaUt lambdaUn lambdaT u (c • v) =
      c * formASplit M hB h mu lambdaUt lambdaUn lambdaT u v := by
  rw [formASplit_eq_parts, formASplit_eq_parts, bulkViscous_smul_right, bdryNitscheCross_smul_right,
    bdryDirVecPenalty_smul_right, bdryDirVecPenalty_smul_right, formT_smul_right]
  ring

/-- Stabilized Method NC bilinear form `\mathcal{A}_{\mathrm{split}}` with split
tangential/normal Nitsche boundary penalties (`NumericalExample.tex:408`). -/
noncomputable def calASplit (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) : ℝ :=
  formASplit M hB h mu lambdaUt lambdaUn lambdaT u v + stabA M h tauA (-1) u v

lemma calASplit_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u v =
      formASplit M hB h mu lambdaUt lambdaUn lambdaT u v + stabA M h tauA (-1) u v := by
  rw [calASplit]

/-- Coincidence of `calASplit` with `calA` when `\lambda_{u_t} = \lambda_{u_n} =
\lambda_{\mathbf{u}}`. -/
theorem calASplit_eq_calA (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaU lambdaU lambdaT tauA u v =
      calA M hB h mu lambdaU lambdaT tauA u v := by
  rw [calASplit_def, calA_def, formASplit_eq_formA]

@[simp] lemma calASplit_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA 0 v = 0 := by
  rw [calASplit_def, formASplit_zero_left, stabA_zero_left, add_zero]

@[simp] lemma calASplit_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u 0 = 0 := by
  rw [calASplit_def, formASplit_zero_right, stabA_zero_right, add_zero]

lemma calASplit_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ v : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA (u₁ + u₂) v =
      calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u₁ v +
      calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u₂ v := by
  rw [calASplit_def, calASplit_def, calASplit_def, formASplit_add_left, stabA_add_left]; ring

lemma calASplit_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v₁ v₂ : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u (v₁ + v₂) =
      calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u v₁ +
      calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u v₂ := by
  rw [calASplit_def, calASplit_def, calASplit_def, formASplit_add_right, stabA_add_right]; ring

lemma calASplit_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA (c • u) v =
      c * calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u v := by
  rw [calASplit_def, calASplit_def, formASplit_smul_left, stabA_smul_left]; ring

lemma calASplit_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn lambdaT tauA c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u (c • v) =
      c * calASplit M hB h mu lambdaUt lambdaUn lambdaT tauA u v := by
  rw [calASplit_def, calASplit_def, formASplit_smul_right, stabA_smul_right]; ring

end Papers.arxiv_2304_14230
