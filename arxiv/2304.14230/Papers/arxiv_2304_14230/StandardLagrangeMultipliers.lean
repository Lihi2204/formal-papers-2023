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

public import Papers.arxiv_2304_14230.MacroAndStandardMethods

/-!
# Linearity Helpers and Standard Pressure-Mean Lagrange Multipliers (`Section 5.1`)

This module provides test-function linearity helpers and formalizes the standard pressure-mean
Lagrange multiplier formulation (`Section 5.1`, `eqs. (224)-(249)`) of `arXiv:2304.14230v1` under
standard Lean axioms:

1. **Linearity and zero-mean helpers**: `rhsF_add_test`, `rhsFSplit_add_test`, `methodC1MomRhs`
   with `methodC1MomRhs_add_test` and `methodC1MomRhs_smul_test`, and
   `zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero`.
2. **Standard Lagrange multiplier formulation (`Section 5.1`, `eqs. (224)-(249)`)**:
   `IsStandardLagrangeNC`, `IsStandardLagrangeC1`, `IsStandardLagrangeC1_repaired`, multiplier
   formulas `*_alpha_formula` (`eq. (239)`), vanishing criteria `*_alpha_eq_zero`, and the
   constant divergence shift `active_discreteDiv_eq_neg_const_of_calB0_add_alpha` (`eq. (249)`).

Case-1 erratum (`NumericalMethods.tex:288`): both literal `+` and repaired `-` vorticity boundary
sign variants are formalized (`IsStandardLagrangeC1` vs. `IsStandardLagrangeC1_repaired`).
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped ENNReal InnerProductSpace Topology

/-! ### 1. Linearity and Zero-Mean Helpers -/

private lemma bulk_inner_integrableOn (M : CutMesh2D) {f : Vec2 → Vec2}
    (hf_int : IntegrableOn f M.omega) (T : Affine.Triangle ℝ Vec2)
    (vT : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ ⟪f x, evalVecPoly2 vT x⟫_ℝ) (T.closedInterior ∩ M.omega) := by
  have hf_T : IntegrableOn f (T.closedInterior ∩ M.omega) :=
    hf_int.mono_set Set.inter_subset_right
  obtain ⟨C, hC⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    (evalVecPoly2_continuous vT).continuousOn
  have hmeas : AEStronglyMeasurable (fun x ↦ ⟪f x, evalVecPoly2 vT x⟫_ℝ)
      (volume.restrict (T.closedInterior ∩ M.omega)) :=
    continuous_inner.comp_aestronglyMeasurable
      (hf_T.aestronglyMeasurable.prodMk (evalVecPoly2_continuous vT).aestronglyMeasurable)
  have hdom : ∀ᵐ x ∂(volume.restrict (T.closedInterior ∩ M.omega)),
      ‖⟪f x, evalVecPoly2 vT x⟫_ℝ‖ ≤ C * ‖f x‖ := by
    refine Filter.Eventually.mono
      (ae_restrict_mem ((FiniteElement.isCompact_closedInterior T).measurableSet.inter
        M.omega_open.measurableSet)) fun x hx ↦ ?_
    calc ‖⟪f x, evalVecPoly2 vT x⟫_ℝ‖ ≤ ‖f x‖ * ‖evalVecPoly2 vT x‖ := norm_inner_le_norm _ _
      _ ≤ ‖f x‖ * C := mul_le_mul_of_nonneg_left (hC x hx.1) (norm_nonneg _)
      _ = C * ‖f x‖ := mul_comm _ _
  exact (hf_T.norm.const_mul C).mono' hmeas hdom

private lemma activeBulkRhs_add (M : CutMesh2D) {f : Vec2 → Vec2}
    (hf_int : IntegrableOn f M.omega) {k : ℕ} {fam : HDivFamily}
    (v₁ v₂ : VelocitySpace M k fam) :
    (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 ((v₁ + v₂).1 T) x⟫_ℝ) =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v₁.1 T) x⟫_ℝ) +
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v₂.1 T) x⟫_ℝ) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ ⟪f x, evalVecPoly2 ((v₁ + v₂).1 T) x⟫_ℝ) =
      fun x ↦ ⟪f x, evalVecPoly2 (v₁.1 T) x⟫_ℝ + ⟪f x, evalVecPoly2 (v₂.1 T) x⟫_ℝ := by
    ext x; simp [velocitySpace_add_apply, inner_add_right]
  rw [heq]
  exact integral_add (bulk_inner_integrableOn M hf_int T (v₁.1 T))
    (bulk_inner_integrableOn M hf_int T (v₂.1 T))

private lemma bdryCell_cont_integrableOn {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems) {f : Vec2 → ℝ} (hf : Continuous f) :
    IntegrableOn f (T.closedInterior ∩ bdryOmega) μHE[1] := by
  obtain ⟨C, hC⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hf.continuousOn
  exact integrableOn_bdryCell_of_bounded hB hT hf.aestronglyMeasurable (C := C) fun x hx ↦ hC x hx.1

private lemma bdryCell_cont_mul_dir_integrableOn {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems) {w : Vec2 → Vec2}
    (hw_meas : AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1) {f : Vec2 → ℝ} (hf : Continuous f) (j : Fin 2) :
    IntegrableOn (fun x ↦ f x * w x j) (T.closedInterior ∩ bdryOmega) μHE[1] := by
  obtain ⟨C, hC⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hf.continuousOn
  have hwj : AEStronglyMeasurable (fun x ↦ w x j)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
    (EuclideanSpace.proj j : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_meas
  refine integrableOn_bdryCell_of_bounded hB hT (hf.aestronglyMeasurable.mul hwj) (C := C) ?_
  intro x hx
  have hle : |w x j| ≤ 1 := by
    have hnorm : ‖w x j‖ ≤ ‖w x‖ := PiLp.norm_apply_le (x := w x) j
    rwa [Real.norm_eq_abs, hw_unit x hx.2] at hnorm
  rw [Real.norm_eq_abs, abs_mul]
  simpa using mul_le_mul (hC x hx.1) hle (abs_nonneg _) (le_trans (norm_nonneg _) (hC x hx.1))

private lemma bdryNormalGradRhs_add (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (mu : ℝ)
    {g : Vec2 → Vec2} (hg : Continuous g) {k : ℕ} {fam : HDivFamily}
    (v₁ v₂ : VelocitySpace M k fam) :
    (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪g x, vecNormalGrad ((v₁ + v₂).1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1)) =
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪g x, vecNormalGrad (v₁.1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1)) +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪g x, vecNormalGrad (v₂.1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1)) := by
  have hint : ∀ v : VelocitySpace M k fam, ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ (mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) * 1)
        (T.closedInterior ∩ bdryOmega) μHE[1] := by
    intro v T hT
    let f0 : Vec2 → ℝ := fun x ↦ mu * (g x 0 * evalPoly2 (MvPolynomial.pderiv 0 (v.1 T 0)) x +
      g x 1 * evalPoly2 (MvPolynomial.pderiv 0 (v.1 T 1)) x)
    let f1 : Vec2 → ℝ := fun x ↦ mu * (g x 0 * evalPoly2 (MvPolynomial.pderiv 1 (v.1 T 0)) x +
      g x 1 * evalPoly2 (MvPolynomial.pderiv 1 (v.1 T 1)) x)
    have hg0 : Continuous fun x ↦ g x 0 :=
      (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp hg
    have hg1 : Continuous fun x ↦ g x 1 :=
      (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp hg
    have hf0 : Continuous f0 := continuous_const.mul
      ((hg0.mul (evalPoly2_continuous _)).add (hg1.mul (evalPoly2_continuous _)))
    have hf1 : Continuous f1 := continuous_const.mul
      ((hg0.mul (evalPoly2_continuous _)).add (hg1.mul (evalPoly2_continuous _)))
    have heq : (fun x ↦ (mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) * 1) =
        fun x ↦ f0 x * bdryNormal x 0 + f1 x * bdryNormal x 1 := by
      ext x; dsimp only [f0, f1]; simp only [inner_vec2_eq, vecNormalGrad_apply]; ring
    rw [heq]
    exact (bdryCell_cont_mul_dir_integrableOn hB hT (bdryNormal_aestronglyMeasurable hB T)
        hB.normal_unit hf0 0).add
      (bdryCell_cont_mul_dir_integrableOn hB hT (bdryNormal_aestronglyMeasurable hB T)
        hB.normal_unit hf1 1)
  have heq : ∀ T ∈ M.cutElems,
      (fun x ↦ mu * ⟪g x, vecNormalGrad ((v₁ + v₂).1 T) bdryNormal x⟫_ℝ) =
        fun x ↦ mu * ⟪g x, vecNormalGrad (v₁.1 T) bdryNormal x⟫_ℝ +
          mu * ⟪g x, vecNormalGrad (v₂.1 T) bdryNormal x⟫_ℝ := fun T _ ↦ by
    ext x; rw [velocitySpace_add_apply, vecNormalGrad_add, inner_add_right, mul_add]
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [heq T hT]]
  exact cutSum_bdryCellInner_add_left M bdryOmega _ _ _ (hint v₁) (hint v₂)

private lemma bdryDirRhs_add (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (lam : ℝ) (w : Vec2 → Vec2)
    (hw_meas : ∀ T ∈ M.cutElems,
      AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1) {g : Vec2 → Vec2} (hg : Continuous g) {k : ℕ}
    {fam : HDivFamily} (v₁ v₂ : VelocitySpace M k fam) :
    (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lam * ⟪g x, w x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 ((v₁ + v₂).1 T) x, w x⟫_ℝ)) =
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lam * ⟪g x, w x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v₁.1 T) x, w x⟫_ℝ)) +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lam * ⟪g x, w x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v₂.1 T) x, w x⟫_ℝ)) := by
  have hint : ∀ v : VelocitySpace M k fam, ∀ T ∈ M.cutElems,
      IntegrableOn (fun x ↦ (lam * ⟪g x, w x⟫_ℝ) * ⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ)
        (T.closedInterior ∩ bdryOmega) μHE[1] := by
    intro v T hT
    obtain ⟨Cg, hCg⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
      hg.continuousOn
    obtain ⟨Cv, hCv⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
      (evalVecPoly2_continuous (v.1 T)).continuousOn
    have hg_m : AEStronglyMeasurable (fun x ↦ lam * ⟪g x, w x⟫_ℝ)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      (continuous_inner.comp_aestronglyMeasurable
        (hg.aestronglyMeasurable.prodMk (hw_meas T hT))).const_mul lam
    have hv_m : AEStronglyMeasurable (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      continuous_inner.comp_aestronglyMeasurable
        ((evalVecPoly2_continuous (v.1 T)).aestronglyMeasurable.prodMk (hw_meas T hT))
    refine integrableOn_bdryCell_of_bounded hB hT (hg_m.mul hv_m) (C := |lam| * Cg * Cv) ?_
    intro x hx
    have h1 : |⟪g x, w x⟫_ℝ| ≤ Cg := by
      calc |⟪g x, w x⟫_ℝ| = ‖⟪g x, w x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
        _ ≤ ‖g x‖ * ‖w x‖ := norm_inner_le_norm _ _
        _ ≤ Cg * 1 := mul_le_mul (hCg x hx.1) (by rw [hw_unit x hx.2]) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hCg x hx.1))
        _ = Cg := mul_one Cg
    have h2 : |⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ| ≤ Cv := by
      calc |⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ| = ‖⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ‖ :=
            (Real.norm_eq_abs _).symm
        _ ≤ ‖evalVecPoly2 (v.1 T) x‖ * ‖w x‖ := norm_inner_le_norm _ _
        _ ≤ Cv * 1 := mul_le_mul (hCv x hx.1) (by rw [hw_unit x hx.2]) (norm_nonneg _)
            (le_trans (norm_nonneg _) (hCv x hx.1))
        _ = Cv := mul_one Cv
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (abs_nonneg lam)) h2 (abs_nonneg _)
      (mul_nonneg (abs_nonneg lam) (le_trans (norm_nonneg _) (hCg x hx.1)))
  have heq : ∀ T ∈ M.cutElems, (fun x ↦ ⟪evalVecPoly2 ((v₁ + v₂).1 T) x, w x⟫_ℝ) =
      fun x ↦ ⟪evalVecPoly2 (v₁.1 T) x, w x⟫_ℝ + ⟪evalVecPoly2 (v₂.1 T) x, w x⟫_ℝ :=
    fun T _ ↦ by ext x; simp [velocitySpace_add_apply, inner_add_left]
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [heq T hT]]
  exact cutSum_bdryCellInner_add_right M bdryOmega _ _ _ (hint v₁) (hint v₂)

/-- Additivity in the test function for `rhsF`. -/
theorem rhsF_add_test (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaU : ℝ)
    {f g : Vec2 → Vec2} (hf_int : IntegrableOn f M.omega) (hg : Continuous g)
    {k : ℕ} {fam : HDivFamily} (v₁ v₂ : VelocitySpace M k fam) :
    rhsF M hB h mu lambdaU f g (v₁ + v₂) =
      rhsF M hB h mu lambdaU f g v₁ + rhsF M hB h mu lambdaU f g v₂ := by
  rw [rhsF_def, rhsF_def, rhsF_def]
  have hpen : (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 ((v₁ + v₂).1 T) x⟫_ℝ) (fun _ ↦ 1)) =
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v₁.1 T) x⟫_ℝ) (fun _ ↦ 1)) +
      (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v₂.1 T) x⟫_ℝ) (fun _ ↦ 1)) := by
    have heq : ∀ T ∈ M.cutElems,
        (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 ((v₁ + v₂).1 T) x⟫_ℝ) =
          fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v₁.1 T) x⟫_ℝ +
            lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v₂.1 T) x⟫_ℝ := fun T _ ↦ by
      ext x; simp [velocitySpace_add_apply, inner_add_right, mul_add]
    rw [Finset.sum_congr rfl fun T hT ↦ by rw [heq T hT]]
    exact cutSum_bdryCellInner_add_left M bdryOmega _ _ _
      (fun T hT ↦ bdryCell_cont_integrableOn hB hT
        ((continuous_const.mul (hg.inner (evalVecPoly2_continuous _))).mul continuous_const))
      (fun T hT ↦ bdryCell_cont_integrableOn hB hT
        ((continuous_const.mul (hg.inner (evalVecPoly2_continuous _))).mul continuous_const))
  simp_rw [Finset.sum_add_distrib]
  rw [activeBulkRhs_add M hf_int v₁ v₂, hpen, bdryNormalGradRhs_add M hB mu hg v₁ v₂]
  ring

/-- Additivity in the test function for `rhsFSplit`. -/
theorem rhsFSplit_add_test (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUt lambdaUn : ℝ)
    {f g : Vec2 → Vec2} (hf_int : IntegrableOn f M.omega) (hg : Continuous g)
    {k : ℕ} {fam : HDivFamily} (v₁ v₂ : VelocitySpace M k fam) :
    rhsFSplit M hB h mu lambdaUt lambdaUn f g (v₁ + v₂) =
      rhsFSplit M hB h mu lambdaUt lambdaUn f g v₁ +
      rhsFSplit M hB h mu lambdaUt lambdaUn f g v₂ := by
  rw [rhsFSplit_def, rhsFSplit_def, rhsFSplit_def]
  simp_rw [Finset.sum_add_distrib]
  rw [activeBulkRhs_add M hf_int v₁ v₂,
    bdryDirRhs_add M hB (lambdaUt * h⁻¹) (bdryTangent bdryNormal)
      (fun T _ ↦ bdryTangent_aestronglyMeasurable hB T)
      (fun x hx ↦ norm_bdryTangent (hB.normal_unit x hx)) hg v₁ v₂,
    bdryDirRhs_add M hB (lambdaUn * h⁻¹) bdryNormal
      (fun T _ ↦ bdryNormal_aestronglyMeasurable hB T) hB.normal_unit hg v₁ v₂,
    bdryNormalGradRhs_add M hB mu hg v₁ v₂]
  ring

/-- Right-hand side functional of the **Method C1** momentum equation. -/
noncomputable def methodC1MomRhs (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h lambdaUn : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} (v : VelocitySpace M k .RT) : ℝ :=
  (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
  ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
    (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)

/-- Definitional expansion of `methodC1MomRhs`. -/
lemma methodC1MomRhs_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h lambdaUn : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} (v : VelocitySpace M k .RT) :
    methodC1MomRhs M hB h lambdaUn f g v =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ) := by
  rw [methodC1MomRhs]

/-- Additivity in the test function for `methodC1MomRhs`. -/
theorem methodC1MomRhs_add_test (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h lambdaUn : ℝ)
    {f g : Vec2 → Vec2} (hf_int : IntegrableOn f M.omega) (hg : Continuous g)
    {k : ℕ} (v₁ v₂ : VelocitySpace M k .RT) :
    methodC1MomRhs M hB h lambdaUn f g (v₁ + v₂) =
      methodC1MomRhs M hB h lambdaUn f g v₁ + methodC1MomRhs M hB h lambdaUn f g v₂ := by
  rw [methodC1MomRhs_def, methodC1MomRhs_def, methodC1MomRhs_def,
    activeBulkRhs_add M hf_int v₁ v₂,
    bdryDirRhs_add M hB (lambdaUn * h⁻¹) bdryNormal
      (fun T _ ↦ bdryNormal_aestronglyMeasurable hB T) hB.normal_unit hg v₁ v₂]
  ring

/-- Homogeneity in the test function for `methodC1MomRhs`. -/
theorem methodC1MomRhs_smul_test (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h lambdaUn c : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (v : VelocitySpace M k .RT) :
    methodC1MomRhs M hB h lambdaUn f g (c • v) = c * methodC1MomRhs M hB h lambdaUn f g v := by
  rw [methodC1MomRhs_def, methodC1MomRhs_def]
  have hbulk : (∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 ((c • v).1 T) x⟫_ℝ) =
      c * ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ := by
    rw [← activeSum_integral_smul M c]
    refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
      ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
      fun x _ ↦ by simp [velocitySpace_smul_apply, real_inner_smul_right]
  have hpen : (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
      (fun x ↦ ⟪evalVecPoly2 ((c • v).1 T) x, bdryNormal x⟫_ℝ)) =
      c * ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ) := by
    rw [← cutSum_bdryCellInner_smul_right]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have heq : (fun x ↦ ⟪evalVecPoly2 ((c • v).1 T) x, bdryNormal x⟫_ℝ) =
        fun x ↦ c * ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ := by
      ext x; simp [velocitySpace_smul_apply, real_inner_smul_left]
    rw [heq]
  rw [hbulk, hpen]; ring

/-- Characterization of the zero-mean pressure constraint `(\sigma, p_h)_\Omega = 0` for all
`\sigma \in \mathbb{R}` (`eq. (226)`). -/
theorem zeroMean_iff_forall_mul_brokenOmegaIntegral_eq_zero {M : CutMesh2D} {deg : ℕ}
    (p : BrokenPolySpace M deg) :
    (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0) ↔
      brokenOmegaIntegral p = 0 := by
  constructor
  · intro h; simpa [brokenOmegaIntegral_apply] using h 1
  · intro h sigma
    simp_rw [integral_const_mul, ← Finset.mul_sum]
    rw [← brokenOmegaIntegral_apply, h, mul_zero]

/-! ### 2. Standard Lagrange Multiplier Formulation (`Section 5.1`, `eqs. (224)-(249)`) -/

/-- Standard Lagrange multiplier formulation for **Method NC** (`eqs. (224)-(226)`). -/
def IsStandardLagrangeNC (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaU lambdaT tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (p : BrokenPolySpace M (pressureDegree fam k)) (alpha : ℝ) : Prop :=
  (∀ v : VelocitySpace M k fam,
    calA M hB h mu lambdaU lambdaT tauA u v - calB M hB h tauB v p =
      rhsF M hB h mu lambdaU f g v) ∧
  (∀ q : BrokenPolySpace M (pressureDegree fam k),
    calB0 M h tauB u q +
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) ∧
  (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0)

/-- Characterization lemma for `IsStandardLagrangeNC`. -/
lemma isStandardLagrangeNC_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ} :
    IsStandardLagrangeNC M hB h mu lambdaU lambdaT tauA tauB f g u p alpha ↔
      (∀ v : VelocitySpace M k fam,
        calA M hB h mu lambdaU lambdaT tauA u v - calB M hB h tauB v p =
          rhsF M hB h mu lambdaU f g v) ∧
      (∀ q : BrokenPolySpace M (pressureDegree fam k),
        calB0 M h tauB u q + (∑ T ∈ M.activeElems,
          ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) ∧
      (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0) := Iff.rfl

/-- Standard Lagrange multiplier formulation for **Method C1** (literal `+` sign). -/
def IsStandardLagrangeC1 (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal) (h mu lambdaUn tauM tauC tauA tauB : ℝ)
    (f g : Vec2 → Vec2) {k : ℕ} (w : VorticitySpace M k) (u : VelocitySpace M k .RT)
    (p : BrokenPolySpace M k) (alpha : ℝ) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p =
      methodC1MomRhs M hB h lambdaUn f g v) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q +
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) ∧
  (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0)

/-- Characterization lemma for `IsStandardLagrangeC1`. -/
lemma isStandardLagrangeC1_iff {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaUn tauM tauC tauA tauB : ℝ}
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : BrokenPolySpace M k} {alpha : ℝ} :
    IsStandardLagrangeC1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p =
          methodC1MomRhs M hB h lambdaUn f g v) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q + (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) ∧
      (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0) := Iff.rfl

/-- Case-1 repaired standard Lagrange multiplier formulation for **Method C1** (`-` sign). -/
def IsStandardLagrangeC1_repaired (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUn tauM tauC tauA tauB : ℝ) (f g : Vec2 → Vec2) {k : ℕ}
    (w : VorticitySpace M k) (u : VelocitySpace M k .RT) (p : BrokenPolySpace M k)
    (alpha : ℝ) : Prop :=
  (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
    -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
      (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
  (∀ v : VelocitySpace M k .RT,
    formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p =
      methodC1MomRhs M hB h lambdaUn f g v) ∧
  (∀ q : BrokenPolySpace M k, calB0 M h tauB u q +
    (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) ∧
  (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0)

/-- Characterization lemma for `IsStandardLagrangeC1_repaired`. -/
lemma isStandardLagrangeC1_repaired_iff {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} {alpha : ℝ} :
    IsStandardLagrangeC1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha ↔
      (∀ phi : VorticitySpace M k, formM M h mu tauM w phi - formC M h tauC phi u =
        -∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
          (fun x ↦ ⟪g x, bdryTangent bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (phi.1 T) x)) ∧
      (∀ v : VelocitySpace M k .RT,
        formACheck M hB h lambdaUn tauA u v + formC M h tauC w v - calB M hB h tauB v p =
          methodC1MomRhs M hB h lambdaUn f g v) ∧
      (∀ q : BrokenPolySpace M k, calB0 M h tauB u q + (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) ∧
      (∀ sigma : ℝ, ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, sigma * evalPoly2 (p.1 T) x = 0) := Iff.rfl

private lemma omega_mul_alpha_eq_neg_bdryFlux {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h tauB : ℝ} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam} {alpha : ℝ}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hB0 : ∀ q : BrokenPolySpace M (pressureDegree fam k), calB0 M h tauB u q +
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) :
    volume.real M.omega * alpha = -bdryVelocityNormalFlux hB u := by
  have h1 := hB0 (brokenConstPoly M (pressureDegree fam k) 1)
  simp_rw [integral_const_mul, ← Finset.mul_sum] at h1
  rw [calB0_const_right, one_mul, hIBP, ← brokenOmegaIntegral_apply,
    brokenOmegaIntegral_brokenConstPoly, one_mul] at h1
  linarith

/-- Multiplier formula `|\Omega|\alpha = -\int_{\partial\Omega}\mathbf{u}_h\cdot\mathbf{n}`
(`eq. (239)`) for standard-Lagrange **Method NC**. -/
theorem standardLagrangeNC_alpha_formula {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsStandardLagrangeNC M hB h mu lambdaU lambdaT tauA tauB f g u p alpha) :
    volume.real M.omega * alpha = -bdryVelocityNormalFlux hB u :=
  omega_mul_alpha_eq_neg_bdryFlux hIBP hsol.2.1

/-- Multiplier formula (`eq. (239)`) for standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1_alpha_formula {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} {alpha : ℝ}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsStandardLagrangeC1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    volume.real M.omega * alpha = -bdryVelocityNormalFlux hB u := by
  have hB0 : ∀ q : BrokenPolySpace M (pressureDegree .RT k), calB0 M h tauB u q +
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) =
        0 := by
    rw [pressureDegree_rt]; exact hsol.2.2.1
  exact omega_mul_alpha_eq_neg_bdryFlux hIBP hB0

/-- Multiplier formula (`eq. (239)`) for repaired standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1Repaired_alpha_formula {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} {f g : Vec2 → Vec2} {k : ℕ}
    {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k} {alpha : ℝ}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hsol : IsStandardLagrangeC1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    volume.real M.omega * alpha = -bdryVelocityNormalFlux hB u := by
  have hB0 : ∀ q : BrokenPolySpace M (pressureDegree .RT k), calB0 M h tauB u q +
      (∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) =
        0 := by
    rw [pressureDegree_rt]; exact hsol.2.2.1
  exact omega_mul_alpha_eq_neg_bdryFlux hIBP hB0

/-- Vanishing of `\alpha` when `|\Omega| > 0` and `\int_{\partial\Omega} \mathbf{u}_h \cdot
\mathbf{n} = 0` for standard-Lagrange **Method NC** (`NumericalMethods.tex:243`). -/
theorem standardLagrangeNC_alpha_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaU lambdaT tauA tauB : ℝ} (hOmega_pos : 0 < volume.real M.omega)
    {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily} {u : VelocitySpace M k fam}
    {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hflux : bdryVelocityNormalFlux hB u = 0)
    (hsol : IsStandardLagrangeNC M hB h mu lambdaU lambdaT tauA tauB f g u p alpha) :
    alpha = 0 := by
  have hmul := standardLagrangeNC_alpha_formula hIBP hsol
  rw [hflux, neg_zero, mul_eq_zero] at hmul
  exact hmul.resolve_left hOmega_pos.ne'

/-- Vanishing of `\alpha` under zero boundary flux for standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1_alpha_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hOmega_pos : 0 < volume.real M.omega)
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : BrokenPolySpace M k} {alpha : ℝ}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hflux : bdryVelocityNormalFlux hB u = 0)
    (hsol : IsStandardLagrangeC1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    alpha = 0 := by
  have hmul := standardLagrangeC1_alpha_formula hIBP hsol
  rw [hflux, neg_zero, mul_eq_zero] at hmul
  exact hmul.resolve_left hOmega_pos.ne'

/-- Vanishing of `\alpha` under zero boundary flux for repaired standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1Repaired_alpha_eq_zero {M : CutMesh2D} {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hOmega_pos : 0 < volume.real M.omega)
    {f g : Vec2 → Vec2} {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT}
    {p : BrokenPolySpace M k} {alpha : ℝ}
    (hIBP : brokenOmegaIntegral (discreteDiv u) = bdryVelocityNormalFlux hB u)
    (hflux : bdryVelocityNormalFlux hB u = 0)
    (hsol : IsStandardLagrangeC1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    alpha = 0 := by
  have hmul := standardLagrangeC1Repaired_alpha_formula hIBP hsol
  rw [hflux, neg_zero, mul_eq_zero] at hmul
  exact hmul.resolve_left hOmega_pos.ne'

/-- Constant divergence shift `\mathrm{div}\,\mathbf{u}_h = -\alpha` on active elements from
`\mathcal{B}_0(\mathbf{u}_h, q_h) + (\alpha, q_h)_\Omega = 0` (`eq. (249)`). -/
theorem active_discreteDiv_eq_neg_const_of_calB0_add_alpha {M : CutMesh2D}
    (part : MacroElementPartition2D M) {h tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) (alpha : ℝ)
    (hB0 : ∀ q : BrokenPolySpace M (pressureDegree fam k),
      calB0 M h tauB u q + (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (q.1 T) x) = 0) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = -MvPolynomial.C alpha := by
  let r : BrokenPolySpace M (pressureDegree fam k) :=
    discreteDiv u + brokenConstPoly M (pressureDegree fam k) alpha
  have hstab : stabP M h tauB r r = stabB M h tauB u r := by
    dsimp only [r]
    rw [stabP_add_left, stabP_symm M h tauB (brokenConstPoly M (pressureDegree fam k) alpha) _,
      stabP_const_right, add_zero, stabB_eq_stabP_discreteDiv]
  have hbulk : (∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (r.1 T) x * evalPoly2 (r.1 T) x) =
      formB0 M u r +
        ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (r.1 T) x := by
    rw [formB0_def, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T hT ↦ ?_
    have heq : (fun x ↦ evalPoly2 (r.1 T) x * evalPoly2 (r.1 T) x) =
        fun x ↦ evalPoly2 ((discreteDiv u).1 T) x * evalPoly2 (r.1 T) x +
          alpha * evalPoly2 (r.1 T) x := by
      ext x; dsimp only [r]
      rw [brokenPolySpace_add_apply, evalPoly2_add, brokenConstPoly_apply_of_mem alpha hT,
        evalPoly2_C]
      ring
    rw [heq]
    exact integral_add
      (omega_integrableOn_of_continuous T M.omega
        ((evalPoly2_continuous _).mul (evalPoly2_continuous _)))
      (omega_integrableOn_of_continuous T M.omega
        (continuous_const.mul (evalPoly2_continuous _)))
  have hle : (∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (r.1 T) x * evalPoly2 (r.1 T) x) +
      stabP M h tauB r r ≤ 0 := by
    rw [hbulk, hstab]
    have hsum : formB0 M u r + (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (r.1 T) x) + stabB M h tauB u r =
        calB0 M h tauB u r +
          ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, alpha * evalPoly2 (r.1 T) x := by
      rw [calB0_def]; ring
    rw [hsum]
    exact le_of_eq (hB0 r)
  have hr0 := brokenPoly_eq_zero_on_active_of_norm_add_stabP_le_zero part hh htau r hle
  intro T hT
  have hT0 := hr0 T hT
  dsimp only [r] at hT0
  rw [brokenPolySpace_add_apply, brokenConstPoly_apply_of_mem alpha hT] at hT0
  exact add_eq_zero_iff_eq_neg.mp hT0

/-- Divergence identity `\mathrm{div}\,\mathbf{u}_h = -\alpha` (`eq. (249)`) for
standard-Lagrange **Method NC**. -/
theorem standardLagrangeNC_div_eq_neg_alpha {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ}
    (hsol : IsStandardLagrangeNC M hB h mu lambdaU lambdaT tauA tauB f g u p alpha) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = -MvPolynomial.C alpha :=
  active_discreteDiv_eq_neg_const_of_calB0_add_alpha part hh htau u alpha hsol.2.1

/-- Pointwise divergence identity `\mathrm{div}\,\mathbf{u}_h(x) = -\alpha` for
standard-Lagrange **Method NC**. -/
theorem standardLagrangeNC_div_pointwise {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal} {h mu lambdaU lambdaT tauA tauB : ℝ}
    (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2} {k : ℕ} {fam : HDivFamily}
    {u : VelocitySpace M k fam} {p : BrokenPolySpace M (pressureDegree fam k)} {alpha : ℝ}
    (hsol : IsStandardLagrangeNC M hB h mu lambdaU lambdaT tauA tauB f g u p alpha)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.activeElems) (x : Vec2) :
    div2D (evalVecPoly2 (u.1 T)) x = -alpha := by
  rw [← evalPoly2_discreteDiv_apply u T x,
    standardLagrangeNC_div_eq_neg_alpha part hh htau hsol T hT, evalPoly2_neg, evalPoly2_C]

/-- Divergence identity (`eq. (249)`) for standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1_div_eq_neg_alpha {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    {alpha : ℝ}
    (hsol : IsStandardLagrangeC1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = -MvPolynomial.C alpha := by
  refine active_discreteDiv_eq_neg_const_of_calB0_add_alpha part hh htau u alpha ?_
  rw [pressureDegree_rt]; exact hsol.2.2.1

/-- Pointwise divergence identity for standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1_div_pointwise {M : CutMesh2D} (part : MacroElementPartition2D M)
    {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    {alpha : ℝ}
    (hsol : IsStandardLagrangeC1 M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.activeElems) (x : Vec2) :
    div2D (evalVecPoly2 (u.1 T)) x = -alpha := by
  rw [← evalPoly2_discreteDiv_apply u T x,
    standardLagrangeC1_div_eq_neg_alpha part hh htau hsol T hT, evalPoly2_neg, evalPoly2_C]

/-- Divergence identity (`eq. (249)`) for repaired standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1Repaired_div_eq_neg_alpha {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    {alpha : ℝ}
    (hsol : IsStandardLagrangeC1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha) :
    ∀ T ∈ M.activeElems, (discreteDiv u).1 T = -MvPolynomial.C alpha := by
  refine active_discreteDiv_eq_neg_const_of_calB0_add_alpha part hh htau u alpha ?_
  rw [pressureDegree_rt]; exact hsol.2.2.1

/-- Pointwise divergence identity for repaired standard-Lagrange **Method C1**. -/
theorem standardLagrangeC1Repaired_div_pointwise {M : CutMesh2D}
    (part : MacroElementPartition2D M) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    {hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal}
    {h mu lambdaUn tauM tauC tauA tauB : ℝ} (hh : 0 < h) (htau : 0 < tauB) {f g : Vec2 → Vec2}
    {k : ℕ} {w : VorticitySpace M k} {u : VelocitySpace M k .RT} {p : BrokenPolySpace M k}
    {alpha : ℝ}
    (hsol : IsStandardLagrangeC1_repaired M hB h mu lambdaUn tauM tauC tauA tauB f g w u p alpha)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.activeElems) (x : Vec2) :
    div2D (evalVecPoly2 (u.1 T)) x = -alpha := by
  rw [← evalPoly2_discreteDiv_apply u T x,
    standardLagrangeC1Repaired_div_eq_neg_alpha part hh htau hsol T hT, evalPoly2_neg, evalPoly2_C]

end Papers.arxiv_2304_14230
