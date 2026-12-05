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

public import Papers.arxiv_2304_14230.MacroPatchStab

/-!
# Interior-Edge Tangential Forms, Normal Gradients, and Integrability Helpers

This module provides shared smoothness, boundary measurability, integrability, sum-linearity,
and orthogonal decomposition helpers for discrete CutFEM bilinear forms, together with the
interior-edge tangential jump operator `edgeTangentialJump`, the normal-flux average
`edgeTangentialNormalGradAvg`, the anti-symmetric interior penalty form `formT` (`eq. (19)`),
and the local boundary normal-derivative operator `vecNormalGrad`.

## Main declarations

* `grad2D_evalPoly2_apply`, `grad2D_evalPoly2_continuous`, `inner_evalVecPoly2_const`,
  `omega_integrableOn_of_continuous`.
* `bdryNormal_aestronglyMeasurable`, `bdryTangent_aestronglyMeasurable`,
  `integrableOn_bdryCell_of_bounded`, `bdryCellInner_inner_bdryVec_prod_integrableOn`,
  `bdryCellInner_inner_bdryVec_scalar_integrableOn`, `bdryCellInner_polyVec_prod_integrableOn`.
* `inner_bdryTangent_add_inner_bdryNormal_eq`, `activeSum_integral_add`, `activeSum_integral_smul`,
  `cutSum_bdryCellInner_add_left`, `cutSum_bdryCellInner_add_right`,
  `cutSum_bdryCellInner_smul_left`, `cutSum_bdryCellInner_smul_right`.
* `edgeTangentialJump`, `edgeTangentialNormalGradAvg`, `formT`, `formT_self_eq`.
* `vecNormalGrad`, `bdryCellInner_polyVec_normal_integrableOn`.

## Source correspondence

* `NumericalMethods.tex` (`\label{sec:method_wang}`, `eq. (19)`, `\label{eq:t}`):
  `edgeTangentialJump`, `edgeTangentialNormalGradAvg`, `formT`, `formT_self_eq`, `vecNormalGrad`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Shared Smoothness, Boundary Integrability, and Sum-Linearity Helpers -/

lemma grad2D_evalPoly2_apply (p : MvPolynomial (Fin 2) ℝ) (x : Vec2) (i : Fin 2) :
    grad2D (evalPoly2 p) x i = evalPoly2 (MvPolynomial.pderiv i p) x := by
  rw [grad2D_apply, ← evalPoly2_pderiv]

lemma grad2D_evalPoly2_continuous (p : MvPolynomial (Fin 2) ℝ) :
    Continuous (grad2D (evalPoly2 p)) := by
  have heq : grad2D (evalPoly2 p) =
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm ∘
        fun x i ↦ evalPoly2 (MvPolynomial.pderiv i p) x := by
    ext x i; rw [grad2D_evalPoly2_apply]; rfl
  rw [heq]
  exact (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.continuous.comp
    (continuous_pi fun i ↦ evalPoly2_continuous _)

lemma inner_evalVecPoly2_const (uT : Fin 2 → MvPolynomial (Fin 2) ℝ) (t : Vec2) :
    (fun y ↦ ⟪evalVecPoly2 uT y, t⟫_ℝ) = evalPoly2 (t 0 • uT 0 + t 1 • uT 1) := by
  ext y
  rw [inner_vec2_eq, evalVecPoly2_apply, evalVecPoly2_apply, evalPoly2_add, evalPoly2_smul,
    evalPoly2_smul]
  ring

lemma inner_evalVecPoly2_const_apply (uT : Fin 2 → MvPolynomial (Fin 2) ℝ) (t x : Vec2) :
    ⟪evalVecPoly2 uT x, t⟫_ℝ = evalPoly2 (t 0 • uT 0 + t 1 • uT 1) x :=
  congrFun (inner_evalVecPoly2_const uT t) x

lemma omega_integrableOn_of_continuous (T : Affine.Triangle ℝ Vec2)
    (omega : Set Vec2) {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (T.closedInterior ∩ omega) :=
  (hf.continuousOn.integrableOn_compact
    (FiniteElement.isCompact_closedInterior T)).mono_set Set.inter_subset_left

lemma bdryNormal_aestronglyMeasurable
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (T : Affine.Triangle ℝ Vec2) :
    AEStronglyMeasurable bdryNormal (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
  hB.normal_aestronglyMeasurable.mono_measure (Measure.restrict_mono Set.inter_subset_right le_rfl)

lemma bdryTangent_aestronglyMeasurable
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (T : Affine.Triangle ℝ Vec2) :
    AEStronglyMeasurable (bdryTangent bdryNormal)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) := by
  have heq : bdryTangent bdryNormal =
      fun x ↦ EuclideanSpace.rotQuarterFinTwoₗᵢ (bdryNormal x) := by
    funext x; rw [bdryTangent_def]
  rw [heq]
  exact EuclideanSpace.rotQuarterFinTwoₗᵢ.continuous.comp_aestronglyMeasurable
    (bdryNormal_aestronglyMeasurable hB T)

private lemma bdryVec_aestronglyMeasurable_comp
    {bdryOmega : Set Vec2} {w : Vec2 → Vec2} (T : Affine.Triangle ℝ Vec2)
    (hw : AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (j : Fin 2) :
    AEStronglyMeasurable (fun x ↦ w x j) (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
  (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw

lemma integrableOn_bdryCell_of_bounded
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    {f : Vec2 → ℝ}
    (hmeas : AEStronglyMeasurable f (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    {C : ℝ} (hbound : ∀ x ∈ T.closedInterior ∩ bdryOmega, ‖f x‖ ≤ C) :
    IntegrableOn f (T.closedInterior ∩ bdryOmega) μHE[1] :=
  (integrableOn_const (C := C) (hB.cell_lt_top T hT).ne).mono' hmeas
    ((ae_restrict_iff' ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
      hB.bdry_measurable)).mpr (Eventually.of_forall hbound))

private lemma bdryCellInner_bdryVec_comp_prod_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    {w : Vec2 → Vec2}
    (hw_meas : AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1)
    {f g : Vec2 → ℝ} (hf : Continuous f) (hg : Continuous g) (j l : Fin 2) :
    IntegrableOn (fun x ↦ (f x * w x j) * (g x * w x l))
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  obtain ⟨Cf, hCf⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨Cg, hCg⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hg.continuousOn
  have hm_f := hf.aestronglyMeasurable.mul (bdryVec_aestronglyMeasurable_comp T hw_meas j)
  have hm_g := hg.aestronglyMeasurable.mul (bdryVec_aestronglyMeasurable_comp T hw_meas l)
  refine integrableOn_bdryCell_of_bounded hB hT (hm_f.mul hm_g) (C := Cf * Cg) fun x hx ↦ ?_
  have hw_le : ∀ m : Fin 2, |w x m| ≤ 1 := fun m ↦ by
    have hle : ‖w x m‖ ≤ ‖w x‖ := PiLp.norm_apply_le (x := w x) m
    rwa [Real.norm_eq_abs, hw_unit x hx.2] at hle
  have hf_b : |f x * w x j| ≤ Cf := by
    rw [abs_mul]
    simpa using mul_le_mul (hCf x hx.1) (hw_le j) (abs_nonneg _)
      (le_trans (norm_nonneg _) (hCf x hx.1))
  have hg_b : |g x * w x l| ≤ Cg := by
    rw [abs_mul]
    simpa using mul_le_mul (hCg x hx.1) (hw_le l) (abs_nonneg _)
      (le_trans (norm_nonneg _) (hCg x hx.1))
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul hf_b hg_b (abs_nonneg _) (le_trans (norm_nonneg _) (hCf x hx.1))

private lemma bdryCellInner_bdryVec_comp_single_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    {w : Vec2 → Vec2}
    (hw_meas : AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1)
    {f : Vec2 → ℝ} (hf : Continuous f) (j : Fin 2) :
    IntegrableOn (fun x ↦ f x * w x j) (T.closedInterior ∩ bdryOmega) μHE[1] := by
  obtain ⟨Cf, hCf⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hf.continuousOn
  have hm := hf.aestronglyMeasurable.mul (bdryVec_aestronglyMeasurable_comp T hw_meas j)
  refine integrableOn_bdryCell_of_bounded hB hT hm (C := Cf) fun x hx ↦ ?_
  have hw_le : |w x j| ≤ 1 := by
    have hle : ‖w x j‖ ≤ ‖w x‖ := PiLp.norm_apply_le (x := w x) j
    rwa [Real.norm_eq_abs, hw_unit x hx.2] at hle
  rw [Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul (hCf x hx.1) hw_le (abs_nonneg _)
    (le_trans (norm_nonneg _) (hCf x hx.1))

lemma bdryCellInner_inner_bdryVec_prod_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    {w : Vec2 → Vec2}
    (hw_meas : AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1)
    (c : ℝ) (uT vT : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    IntegrableOn
      (fun x ↦ (c * ⟪evalVecPoly2 uT x, w x⟫_ℝ) * ⟪evalVecPoly2 vT x, w x⟫_ℝ)
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  have heq : (fun x ↦ (c * ⟪evalVecPoly2 uT x, w x⟫_ℝ) * ⟪evalVecPoly2 vT x, w x⟫_ℝ) =
      fun x ↦ c * (
        ((evalPoly2 (uT 0) x * w x 0) * (evalPoly2 (vT 0) x * w x 0) +
         (evalPoly2 (uT 0) x * w x 0) * (evalPoly2 (vT 1) x * w x 1)) +
        ((evalPoly2 (uT 1) x * w x 1) * (evalPoly2 (vT 0) x * w x 0) +
         (evalPoly2 (uT 1) x * w x 1) * (evalPoly2 (vT 1) x * w x 1))) := by
    ext x; simp only [inner_vec2_eq, evalVecPoly2_apply]; ring
  rw [heq]
  exact (((bdryCellInner_bdryVec_comp_prod_integrableOn hB hT hw_meas hw_unit
      (evalPoly2_continuous _) (evalPoly2_continuous _) 0 0).add
    (bdryCellInner_bdryVec_comp_prod_integrableOn hB hT hw_meas hw_unit
      (evalPoly2_continuous _) (evalPoly2_continuous _) 0 1)).add
    ((bdryCellInner_bdryVec_comp_prod_integrableOn hB hT hw_meas hw_unit
      (evalPoly2_continuous _) (evalPoly2_continuous _) 1 0).add
    (bdryCellInner_bdryVec_comp_prod_integrableOn hB hT hw_meas hw_unit
      (evalPoly2_continuous _) (evalPoly2_continuous _) 1 1))).const_mul c

lemma bdryCellInner_inner_bdryVec_scalar_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    {w : Vec2 → Vec2}
    (hw_meas : AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1)
    (vT : Fin 2 → MvPolynomial (Fin 2) ℝ) (pT : MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ ⟪evalVecPoly2 vT x, w x⟫_ℝ * evalPoly2 pT x)
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  have heq : (fun x ↦ ⟪evalVecPoly2 vT x, w x⟫_ℝ * evalPoly2 pT x) =
      fun x ↦ evalPoly2 (vT 0 * pT) x * w x 0 + evalPoly2 (vT 1 * pT) x * w x 1 := by
    ext x; simp only [inner_vec2_eq, evalVecPoly2_apply, evalPoly2_mul]; ring
  rw [heq]
  exact (bdryCellInner_bdryVec_comp_single_integrableOn hB hT hw_meas hw_unit
      (evalPoly2_continuous _) 0).add
    (bdryCellInner_bdryVec_comp_single_integrableOn hB hT hw_meas hw_unit
      (evalPoly2_continuous _) 1)

lemma bdryCellInner_polyVec_prod_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    (c : ℝ) (uT vT : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ (c * ⟪evalVecPoly2 uT x, evalVecPoly2 vT x⟫_ℝ) * 1)
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  have hc : Continuous (fun x ↦ (c * ⟪evalVecPoly2 uT x, evalVecPoly2 vT x⟫_ℝ) * 1) :=
    (continuous_const.mul
      ((evalVecPoly2_continuous uT).inner (evalVecPoly2_continuous vT))).mul continuous_const
  obtain ⟨C, hC⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hc.continuousOn
  exact integrableOn_bdryCell_of_bounded hB hT hc.aestronglyMeasurable
    (C := C) fun x hx ↦ hC x hx.1

lemma inner_bdryTangent_add_inner_bdryNormal_eq
    {bdryNormal : Vec2 → Vec2} {x : Vec2} (hn : ‖bdryNormal x‖ = 1) (u v : Vec2) :
    ⟪u, bdryTangent bdryNormal x⟫_ℝ * ⟪v, bdryTangent bdryNormal x⟫_ℝ +
      ⟪u, bdryNormal x⟫_ℝ * ⟪v, bdryNormal x⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hnorm_sq : bdryNormal x 0 ^ 2 + bdryNormal x 1 ^ 2 = 1 := by
    have hsq := congrArg (· ^ 2) hn
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs, one_pow] using hsq
  simp only [inner_vec2_eq, bdryTangent_zero, bdryTangent_one]
  linear_combination (u 0 * v 0 + u 1 * v 1) * hnorm_sq

lemma activeSum_integral_add (M : CutMesh2D) (f₁ f₂ : Affine.Triangle ℝ Vec2 → Vec2 → ℝ)
    (hf₁ : ∀ T ∈ M.activeElems, Continuous (f₁ T))
    (hf₂ : ∀ T ∈ M.activeElems, Continuous (f₂ T)) :
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, (f₁ T x + f₂ T x)) =
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, f₁ T x) +
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, f₂ T x) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  exact integral_add (omega_integrableOn_of_continuous T M.omega (hf₁ T hT))
    (omega_integrableOn_of_continuous T M.omega (hf₂ T hT))

lemma activeSum_integral_smul (M : CutMesh2D) (c : ℝ) (f : Affine.Triangle ℝ Vec2 → Vec2 → ℝ) :
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, c * f T x) =
      c * ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, f T x := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ integral_const_mul c _

lemma cutSum_bdryCellInner_add_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (f₁ f₂ g : Affine.Triangle ℝ Vec2 → Vec2 → ℝ)
    (hf₁ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f₁ T x * g T x) (T.closedInterior ∩ bdryOmega) μHE[1])
    (hf₂ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f₂ T x * g T x) (T.closedInterior ∩ bdryOmega) μHE[1]) :
    (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ f₁ T x + f₂ T x) (g T)) =
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f₁ T) (g T)) +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f₂ T) (g T)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦
    bdryCellInner_add_left bdryOmega T (hf₁ T hT) (hf₂ T hT)

lemma cutSum_bdryCellInner_add_right (M : CutMesh2D) (bdryOmega : Set Vec2)
    (f g₁ g₂ : Affine.Triangle ℝ Vec2 → Vec2 → ℝ)
    (hg₁ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f T x * g₁ T x) (T.closedInterior ∩ bdryOmega) μHE[1])
    (hg₂ : ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ f T x * g₂ T x) (T.closedInterior ∩ bdryOmega) μHE[1]) :
    (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T) (fun x ↦ g₁ T x + g₂ T x)) =
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T) (g₁ T)) +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T) (g₂ T)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T hT ↦
    bdryCellInner_add_right bdryOmega T (hg₁ T hT) (hg₂ T hT)

lemma cutSum_bdryCellInner_smul_left (M : CutMesh2D) (bdryOmega : Set Vec2) (c : ℝ)
    (f g : Affine.Triangle ℝ Vec2 → Vec2 → ℝ) :
    (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ c * f T x) (g T)) =
      c * ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T) (g T) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ bdryCellInner_smul_left bdryOmega T c (f T) (g T)

lemma cutSum_bdryCellInner_smul_right (M : CutMesh2D) (bdryOmega : Set Vec2) (c : ℝ)
    (f g : Affine.Triangle ℝ Vec2 → Vec2 → ℝ) :
    (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T) (fun x ↦ c * g T x)) =
      c * ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (f T) (g T) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun T _ ↦ bdryCellInner_smul_right bdryOmega T c (f T) (g T)

/-! ### 2. Interior-Edge Tangential Jumps and Anti-Symmetric Form `t` (`eq. (19)`) -/

/-- Tangential jump `\llbracket \mathbf{v}_h \cdot \mathbf{t}_F \rrbracket` across an interior
edge `F = e`. -/
noncomputable def edgeTangentialJump (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) : ℝ :=
  ⟪evalVecPoly2 (v e.posElem) x, e.tangent⟫_ℝ -
    ⟪evalVecPoly2 (v e.negElem) x, e.tangent⟫_ℝ

/-- Average normal derivative `\{\mu \nabla(\mathbf{v}_h \cdot \mathbf{t}_F) \cdot \mathbf{n}_F\}`
across an interior edge `F = e` (`Main.tex:206`). -/
noncomputable def edgeTangentialNormalGradAvg (mu : ℝ) (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) : ℝ :=
  (1 / 2 : ℝ) *
    (mu * ⟪grad2D (fun y ↦ ⟪evalVecPoly2 (v e.posElem) y, e.tangent⟫_ℝ) x, e.normal⟫_ℝ +
     mu * ⟪grad2D (fun y ↦ ⟪evalVecPoly2 (v e.negElem) y, e.tangent⟫_ℝ) x, e.normal⟫_ℝ)

lemma edgeTangentialJump_def (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    edgeTangentialJump e v x =
      ⟪evalVecPoly2 (v e.posElem) x, e.tangent⟫_ℝ -
        ⟪evalVecPoly2 (v e.negElem) x, e.tangent⟫_ℝ := by
  rw [edgeTangentialJump]

lemma edgeTangentialNormalGradAvg_def (mu : ℝ) (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) (x : Vec2) :
    edgeTangentialNormalGradAvg mu e v x =
      (1 / 2 : ℝ) *
        (mu * ⟪grad2D (fun y ↦ ⟪evalVecPoly2 (v e.posElem) y, e.tangent⟫_ℝ) x, e.normal⟫_ℝ +
         mu * ⟪grad2D (fun y ↦ ⟪evalVecPoly2 (v e.negElem) y, e.tangent⟫_ℝ) x, e.normal⟫_ℝ) := by
  rw [edgeTangentialNormalGradAvg]

private lemma edgeTangentialJump_continuous (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    Continuous (edgeTangentialJump e v) := by
  have heq : edgeTangentialJump e v = fun x ↦
      evalPoly2 (e.tangent 0 • v e.posElem 0 + e.tangent 1 • v e.posElem 1) x -
      evalPoly2 (e.tangent 0 • v e.negElem 0 + e.tangent 1 • v e.negElem 1) x := by
    ext x
    rw [edgeTangentialJump_def, inner_evalVecPoly2_const_apply, inner_evalVecPoly2_const_apply]
  rw [heq]
  exact (evalPoly2_continuous _).sub (evalPoly2_continuous _)

private lemma edgeTangentialNormalGradAvg_continuous (mu : ℝ) (e : MeshEdge2D)
    (v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    Continuous (edgeTangentialNormalGradAvg mu e v) := by
  have heq : edgeTangentialNormalGradAvg mu e v = fun x ↦
      (1 / 2 : ℝ) *
        (mu * ⟪grad2D (evalPoly2 (e.tangent 0 • v e.posElem 0 +
            e.tangent 1 • v e.posElem 1)) x, e.normal⟫_ℝ +
         mu * ⟪grad2D (evalPoly2 (e.tangent 0 • v e.negElem 0 +
            e.tangent 1 • v e.negElem 1)) x, e.normal⟫_ℝ) := by
    ext x
    rw [edgeTangentialNormalGradAvg_def, inner_evalVecPoly2_const, inner_evalVecPoly2_const]
  rw [heq]
  exact continuous_const.mul
    ((continuous_const.mul ((grad2D_evalPoly2_continuous _).inner continuous_const)).add
     (continuous_const.mul ((grad2D_evalPoly2_continuous _).inner continuous_const)))

@[simp] lemma edgeTangentialJump_zero (e : MeshEdge2D) :
    edgeTangentialJump e 0 = 0 := by
  ext x; simp [edgeTangentialJump_def]

@[simp] lemma edgeTangentialNormalGradAvg_zero (mu : ℝ) (e : MeshEdge2D) :
    edgeTangentialNormalGradAvg mu e 0 = 0 := by
  ext x
  rw [edgeTangentialNormalGradAvg_def, inner_evalVecPoly2_const, inner_evalVecPoly2_const]
  simp only [Pi.zero_apply, smul_zero, add_zero, inner_vec2_eq, grad2D_evalPoly2_apply,
    map_zero, evalPoly2_zero, zero_mul, mul_zero]

private lemma edgeTangentialJump_add (e : MeshEdge2D)
    (u v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    edgeTangentialJump e (u + v) =
      fun x ↦ edgeTangentialJump e u x + edgeTangentialJump e v x := by
  ext x
  simp only [edgeTangentialJump_def, Pi.add_apply, evalVecPoly2_add, inner_add_left]
  ring

private lemma edgeTangentialJump_smul (e : MeshEdge2D) (c : ℝ)
    (u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    edgeTangentialJump e (c • u) = fun x ↦ c * edgeTangentialJump e u x := by
  ext x
  simp only [edgeTangentialJump_def, Pi.smul_apply, evalVecPoly2_smul, real_inner_smul_left]
  ring

private lemma edgeTangentialNormalGradAvg_add (mu : ℝ) (e : MeshEdge2D)
    (u v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    edgeTangentialNormalGradAvg mu e (u + v) =
      fun x ↦ edgeTangentialNormalGradAvg mu e u x + edgeTangentialNormalGradAvg mu e v x := by
  ext x
  have h1 : (e.tangent 0 • (u + v) e.posElem 0 + e.tangent 1 • (u + v) e.posElem 1) =
      (e.tangent 0 • u e.posElem 0 + e.tangent 1 • u e.posElem 1) +
        (e.tangent 0 • v e.posElem 0 + e.tangent 1 • v e.posElem 1) := by
    simp [Pi.add_apply, smul_add]; abel
  have h2 : (e.tangent 0 • (u + v) e.negElem 0 + e.tangent 1 • (u + v) e.negElem 1) =
      (e.tangent 0 • u e.negElem 0 + e.tangent 1 • u e.negElem 1) +
        (e.tangent 0 • v e.negElem 0 + e.tangent 1 • v e.negElem 1) := by
    simp [Pi.add_apply, smul_add]; abel
  rw [edgeTangentialNormalGradAvg_def, edgeTangentialNormalGradAvg_def,
    edgeTangentialNormalGradAvg_def]
  simp_rw [inner_evalVecPoly2_const]
  rw [h1, h2]
  simp only [inner_vec2_eq, grad2D_evalPoly2_apply, map_add, evalPoly2_add]
  ring

private lemma edgeTangentialNormalGradAvg_smul (mu : ℝ) (e : MeshEdge2D) (c : ℝ)
    (u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    edgeTangentialNormalGradAvg mu e (c • u) =
      fun x ↦ c * edgeTangentialNormalGradAvg mu e u x := by
  ext x
  have h1 : (e.tangent 0 • (c • u) e.posElem 0 + e.tangent 1 • (c • u) e.posElem 1) =
      c • (e.tangent 0 • u e.posElem 0 + e.tangent 1 • u e.posElem 1) := by
    simp [Pi.smul_apply, smul_add, smul_comm c]
  have h2 : (e.tangent 0 • (c • u) e.negElem 0 + e.tangent 1 • (c • u) e.negElem 1) =
      c • (e.tangent 0 • u e.negElem 0 + e.tangent 1 • u e.negElem 1) := by
    simp [Pi.smul_apply, smul_add, smul_comm c]
  rw [edgeTangentialNormalGradAvg_def, edgeTangentialNormalGradAvg_def]
  simp_rw [inner_evalVecPoly2_const]
  rw [h1, h2]
  simp only [inner_vec2_eq, grad2D_evalPoly2_apply, Derivation.map_smul, evalPoly2_smul]
  ring

/-- Anti-symmetric interior-penalty form `t(\mathbf{u}_h, \mathbf{v}_h)` (`eq. (19)`,
`\label{eq:t}`). -/
noncomputable def formT (M : CutMesh2D) (h lambdaT mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  ∑ e ∈ M.intEdges,
    (-cutEdgeInner M.omega e (edgeTangentialNormalGradAvg mu e u.1) (edgeTangentialJump e v.1) +
     cutEdgeInner M.omega e (edgeTangentialJump e u.1) (edgeTangentialNormalGradAvg mu e v.1) +
     cutEdgeInner M.omega e (fun x ↦ lambdaT * h⁻¹ * edgeTangentialJump e u.1 x)
       (edgeTangentialJump e v.1))

lemma formT_def (M : CutMesh2D) (h lambdaT mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    formT M h lambdaT mu u v = ∑ e ∈ M.intEdges,
      (-cutEdgeInner M.omega e (edgeTangentialNormalGradAvg mu e u.1) (edgeTangentialJump e v.1) +
       cutEdgeInner M.omega e (edgeTangentialJump e u.1) (edgeTangentialNormalGradAvg mu e v.1) +
       cutEdgeInner M.omega e (fun x ↦ lambdaT * h⁻¹ * edgeTangentialJump e u.1 x)
         (edgeTangentialJump e v.1)) := by
  rw [formT]

/-- Anti-symmetry cancellation of `t(\mathbf{u}_h, \mathbf{u}_h)` (`NumericalMethods.tex:37`). -/
theorem formT_self_eq (M : CutMesh2D) (h lambdaT mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    formT M h lambdaT mu u u =
      ∑ e ∈ M.intEdges,
        cutEdgeInner M.omega e (fun x ↦ lambdaT * h⁻¹ * edgeTangentialJump e u.1 x)
          (edgeTangentialJump e u.1) := by
  rw [formT_def]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [cutEdgeInner_symm M.omega e (edgeTangentialNormalGradAvg mu e u.1)
    (edgeTangentialJump e u.1)]
  ring

@[simp] lemma formT_zero_left (M : CutMesh2D) (h lambdaT mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    formT M h lambdaT mu 0 v = 0 := by
  rw [formT_def]
  have h0 : (0 : VelocitySpace M k fam).1 = 0 := rfl
  rw [h0]
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  simp [edgeTangentialJump_zero, edgeTangentialNormalGradAvg_zero, hf0]

@[simp] lemma formT_zero_right (M : CutMesh2D) (h lambdaT mu : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    formT M h lambdaT mu u 0 = 0 := by
  rw [formT_def]
  have h0 : (0 : VelocitySpace M k fam).1 = 0 := rfl
  rw [h0]
  simp [edgeTangentialJump_zero, edgeTangentialNormalGradAvg_zero]

lemma formT_add_left (M : CutMesh2D) (h lambdaT mu : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ v : VelocitySpace M k fam) :
    formT M h lambdaT mu (u₁ + u₂) v =
      formT M h lambdaT mu u₁ v + formT M h lambdaT mu u₂ v := by
  rw [formT_def, formT_def, formT_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hj12 : (u₁ + u₂).1 = u₁.1 + u₂.1 := rfl
  rw [hj12, edgeTangentialNormalGradAvg_add, edgeTangentialJump_add]
  have heq : (fun x ↦ lambdaT * h⁻¹ *
      (edgeTangentialJump e u₁.1 x + edgeTangentialJump e u₂.1 x)) =
      fun x ↦ lambdaT * h⁻¹ * edgeTangentialJump e u₁.1 x +
        lambdaT * h⁻¹ * edgeTangentialJump e u₂.1 x := by ext x; ring
  have hc1 : Continuous (fun x ↦ lambdaT * h⁻¹ * edgeTangentialJump e u₁.1 x) :=
    continuous_const.mul (edgeTangentialJump_continuous e u₁.1)
  have hc2 : Continuous (fun x ↦ lambdaT * h⁻¹ * edgeTangentialJump e u₂.1 x) :=
    continuous_const.mul (edgeTangentialJump_continuous e u₂.1)
  rw [heq,
    cutEdgeInner_add_left M.omega e (edgeTangentialNormalGradAvg_continuous mu e u₁.1)
      (edgeTangentialNormalGradAvg_continuous mu e u₂.1) (edgeTangentialJump_continuous e v.1),
    cutEdgeInner_add_left M.omega e (edgeTangentialJump_continuous e u₁.1)
      (edgeTangentialJump_continuous e u₂.1) (edgeTangentialNormalGradAvg_continuous mu e v.1),
    cutEdgeInner_add_left M.omega e hc1 hc2 (edgeTangentialJump_continuous e v.1)]
  ring

lemma formT_add_right (M : CutMesh2D) (h lambdaT mu : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v₁ v₂ : VelocitySpace M k fam) :
    formT M h lambdaT mu u (v₁ + v₂) =
      formT M h lambdaT mu u v₁ + formT M h lambdaT mu u v₂ := by
  rw [formT_def, formT_def, formT_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hj12 : (v₁ + v₂).1 = v₁.1 + v₂.1 := rfl
  rw [hj12, edgeTangentialNormalGradAvg_add, edgeTangentialJump_add]
  have hc : Continuous (fun x ↦ lambdaT * h⁻¹ * edgeTangentialJump e u.1 x) :=
    continuous_const.mul (edgeTangentialJump_continuous e u.1)
  rw [cutEdgeInner_add_right M.omega e (edgeTangentialNormalGradAvg_continuous mu e u.1)
      (edgeTangentialJump_continuous e v₁.1) (edgeTangentialJump_continuous e v₂.1),
    cutEdgeInner_add_right M.omega e (edgeTangentialJump_continuous e u.1)
      (edgeTangentialNormalGradAvg_continuous mu e v₁.1)
      (edgeTangentialNormalGradAvg_continuous mu e v₂.1),
    cutEdgeInner_add_right M.omega e hc
      (edgeTangentialJump_continuous e v₁.1) (edgeTangentialJump_continuous e v₂.1)]
  ring

lemma formT_smul_left (M : CutMesh2D) (h lambdaT mu c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formT M h lambdaT mu (c • u) v = c * formT M h lambdaT mu u v := by
  rw [formT_def, formT_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hc : (c • u).1 = c • u.1 := rfl
  rw [hc, edgeTangentialNormalGradAvg_smul, edgeTangentialJump_smul]
  have heq : (fun x ↦ lambdaT * h⁻¹ * (c * edgeTangentialJump e u.1 x)) =
      fun x ↦ c * (lambdaT * h⁻¹ * edgeTangentialJump e u.1 x) := by ext x; ring
  rw [heq, cutEdgeInner_smul_left, cutEdgeInner_smul_left, cutEdgeInner_smul_left]
  ring

lemma formT_smul_right (M : CutMesh2D) (h lambdaT mu c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) :
    formT M h lambdaT mu u (c • v) = c * formT M h lambdaT mu u v := by
  rw [formT_def, formT_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have hc : (c • v).1 = c • v.1 := rfl
  rw [hc, edgeTangentialNormalGradAvg_smul, edgeTangentialJump_smul,
    cutEdgeInner_smul_right, cutEdgeInner_smul_right, cutEdgeInner_smul_right]
  ring

/-! ### 3. Local Boundary Normal-Derivative Operator `vecNormalGrad` -/

/-- Normal-directional derivative `((\nabla \mathbf{u}_T)\mathbf{n})(x)` of a local polynomial
vector field `\mathbf{u}_T` along `\mathbf{n}(x)`. -/
noncomputable def vecNormalGrad (uT : Fin 2 → MvPolynomial (Fin 2) ℝ) (n : Vec2 → Vec2)
    (x : Vec2) : Vec2 :=
  WithLp.toLp 2 (fun i ↦ ⟪grad2D (evalPoly2 (uT i)) x, n x⟫_ℝ)

lemma vecNormalGrad_apply (uT : Fin 2 → MvPolynomial (Fin 2) ℝ) (n : Vec2 → Vec2)
    (x : Vec2) (i : Fin 2) :
    vecNormalGrad uT n x i =
      evalPoly2 (MvPolynomial.pderiv 0 (uT i)) x * n x 0 +
        evalPoly2 (MvPolynomial.pderiv 1 (uT i)) x * n x 1 := by
  rw [vecNormalGrad, PiLp.toLp_apply, inner_vec2_eq, grad2D_evalPoly2_apply,
    grad2D_evalPoly2_apply]

@[simp] lemma vecNormalGrad_zero (n : Vec2 → Vec2) :
    vecNormalGrad 0 n = 0 := by
  ext x i
  simp [vecNormalGrad_apply]

lemma vecNormalGrad_add (uT vT : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (n : Vec2 → Vec2) (x : Vec2) :
    vecNormalGrad (uT + vT) n x = vecNormalGrad uT n x + vecNormalGrad vT n x := by
  ext i
  rw [PiLp.add_apply, vecNormalGrad_apply, vecNormalGrad_apply, vecNormalGrad_apply]
  simp only [Pi.add_apply, map_add, evalPoly2_add]
  ring

lemma vecNormalGrad_smul (c : ℝ) (uT : Fin 2 → MvPolynomial (Fin 2) ℝ)
    (n : Vec2 → Vec2) (x : Vec2) :
    vecNormalGrad (c • uT) n x = c • vecNormalGrad uT n x := by
  ext i
  rw [PiLp.smul_apply, vecNormalGrad_apply, vecNormalGrad_apply]
  simp only [Pi.smul_apply, Derivation.map_smul, evalPoly2_smul, smul_eq_mul]
  ring

lemma bdryCellInner_polyVec_normal_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    (uT vT : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ ⟪vecNormalGrad uT bdryNormal x, evalVecPoly2 vT x⟫_ℝ)
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  have heq : (fun x ↦ ⟪vecNormalGrad uT bdryNormal x, evalVecPoly2 vT x⟫_ℝ) = fun x ↦
      evalPoly2 (MvPolynomial.pderiv 0 (uT 0) * vT 0 + MvPolynomial.pderiv 0 (uT 1) * vT 1) x *
        bdryNormal x 0 +
      evalPoly2 (MvPolynomial.pderiv 1 (uT 0) * vT 0 + MvPolynomial.pderiv 1 (uT 1) * vT 1) x *
        bdryNormal x 1 := by
    ext x
    simp only [inner_vec2_eq, vecNormalGrad_apply, evalVecPoly2_apply, evalPoly2_add, evalPoly2_mul]
    ring
  rw [heq]
  exact (bdryCellInner_bdryVec_comp_single_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (evalPoly2_continuous _) 0).add
    (bdryCellInner_bdryVec_comp_single_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (evalPoly2_continuous _) 1)

lemma inner_evalVecPoly2_vecNormalGrad_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    (uT vT : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ ⟪evalVecPoly2 uT x, vecNormalGrad vT bdryNormal x⟫_ℝ)
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  have heq : (fun x ↦ ⟪evalVecPoly2 uT x, vecNormalGrad vT bdryNormal x⟫_ℝ) =
      fun x ↦ ⟪vecNormalGrad vT bdryNormal x, evalVecPoly2 uT x⟫_ℝ := by
    ext x; exact real_inner_comm _ _
  rw [heq]
  exact bdryCellInner_polyVec_normal_integrableOn hB hT vT uT

end Papers.arxiv_2304_14230
