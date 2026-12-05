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

public import Papers.arxiv_2304_14230.ViscousForms

/-!
# Divergence Forms and Right-Hand Side Functionals (`Section 3`, `Section 7.2`)

This module defines the Method NC pressure-velocity and divergence bilinear forms (`formB0`,
`formB`, `calB`, `calB0`) and right-hand side functionals (`rhsF`, `rhsFSplit`), together with
definitional rewrites, `formB0_discreteDiv_self`, `calB0_const_right`, `rhsFSplit_eq_rhsF`,
`@[simp]` zero rules, and bilinearity/linearity APIs.

## Main declarations

* `formB0`, `formB0_def`, `formB0_discreteDiv_self`.
* `formB`, `formB_def`.
* `calB`, `calB_def`.
* `calB0`, `calB0_def`, `calB0_const_right`.
* `rhsF`, `rhsF_def`, `rhsFSplit`, `rhsFSplit_def`, `rhsFSplit_eq_rhsF`.

## Source correspondence

* `NumericalMethods.tex` (`\label{sec:method_wang}`, `eqs. (11)-(12), (20)-(22)`):
  `formB0`, `formB`, `calB`, `calB0`, `rhsF`.
* `NumericalExample.tex` (`line 408`): `rhsFSplit`, `rhsFSplit_eq_rhsF`.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Private Bulk, Boundary-Flux, and Right-Hand-Side Helpers -/

private noncomputable def activePolyProd (M : CutMesh2D)
    (f g : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, evalPoly2 (f T) x * evalPoly2 (g T) x

private lemma activePolyProd_symm (M : CutMesh2D)
    (f g : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    activePolyProd M f g = activePolyProd M g f := by
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ evalPoly2 (f T) x * evalPoly2 (g T) x) =
      fun x ↦ evalPoly2 (g T) x * evalPoly2 (f T) x := by ext x; ring
  rw [heq]

private lemma activePolyProd_add_left (M : CutMesh2D)
    (f₁ f₂ g : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    activePolyProd M (f₁ + f₂) g = activePolyProd M f₁ g + activePolyProd M f₂ g := by
  have hc : ∀ h : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ, ∀ T ∈ M.activeElems,
      Continuous (fun x ↦ evalPoly2 (h T) x * evalPoly2 (g T) x) :=
    fun _ _ _ ↦ (evalPoly2_continuous _).mul (evalPoly2_continuous _)
  rw [activePolyProd, activePolyProd, activePolyProd,
    ← activeSum_integral_add M _ _ (hc f₁) (hc f₂)]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp only [Pi.add_apply, evalPoly2_add]; ring

private lemma activePolyProd_smul_left (M : CutMesh2D) (c : ℝ)
    (f g : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    activePolyProd M (c • f) g = c * activePolyProd M f g := by
  rw [activePolyProd, activePolyProd, ← activeSum_integral_smul M c]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp only [Pi.smul_apply, evalPoly2_smul]; ring

private noncomputable def bdryNormalPolyInner (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2)
    (u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ)
    (p : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T
      (fun x ↦ ⟪evalVecPoly2 (u T) x, bdryNormal x⟫_ℝ) (fun x ↦ evalPoly2 (p T) x)

private lemma bdryNormalPolyInner_add_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (u₁ u₂ : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ)
    (p : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPolyInner M bdryOmega bdryNormal (u₁ + u₂) p =
      bdryNormalPolyInner M bdryOmega bdryNormal u₁ p +
      bdryNormalPolyInner M bdryOmega bdryNormal u₂ p := by
  rw [bdryNormalPolyInner, bdryNormalPolyInner, bdryNormalPolyInner]
  have heq : ∀ T ∈ M.cutElems,
      (fun x ↦ ⟪evalVecPoly2 ((u₁ + u₂) T) x, bdryNormal x⟫_ℝ) =
        fun x ↦ ⟪evalVecPoly2 (u₁ T) x, bdryNormal x⟫_ℝ +
          ⟪evalVecPoly2 (u₂ T) x, bdryNormal x⟫_ℝ := fun T _ ↦ by
    ext x; simp [inner_add_left]
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [heq T hT]]
  exact cutSum_bdryCellInner_add_left M bdryOmega _ _ _
    (fun T hT ↦ bdryCellInner_inner_bdryVec_scalar_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (u₁ T) (p T))
    (fun T hT ↦ bdryCellInner_inner_bdryVec_scalar_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (u₂ T) (p T))

private lemma bdryNormalPolyInner_add_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ)
    (p₁ p₂ : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPolyInner M bdryOmega bdryNormal u (p₁ + p₂) =
      bdryNormalPolyInner M bdryOmega bdryNormal u p₁ +
      bdryNormalPolyInner M bdryOmega bdryNormal u p₂ := by
  rw [bdryNormalPolyInner, bdryNormalPolyInner, bdryNormalPolyInner]
  have heq : ∀ T ∈ M.cutElems,
      (fun x ↦ evalPoly2 ((p₁ + p₂) T) x) =
        fun x ↦ evalPoly2 (p₁ T) x + evalPoly2 (p₂ T) x := fun T _ ↦ by
    ext x; simp
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [heq T hT]]
  exact cutSum_bdryCellInner_add_right M bdryOmega _ _ _
    (fun T hT ↦ bdryCellInner_inner_bdryVec_scalar_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (u T) (p₁ T))
    (fun T hT ↦ bdryCellInner_inner_bdryVec_scalar_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (u T) (p₂ T))

private lemma bdryNormalPolyInner_smul_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (c : ℝ)
    (u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ)
    (p : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPolyInner M bdryOmega bdryNormal (c • u) p =
      c * bdryNormalPolyInner M bdryOmega bdryNormal u p := by
  rw [bdryNormalPolyInner, bdryNormalPolyInner, ← cutSum_bdryCellInner_smul_left]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ ⟪evalVecPoly2 ((c • u) T) x, bdryNormal x⟫_ℝ) =
      fun x ↦ c * ⟪evalVecPoly2 (u T) x, bdryNormal x⟫_ℝ := by
    ext x; simp [real_inner_smul_left]
  rw [heq]

private lemma bdryNormalPolyInner_smul_right (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (c : ℝ)
    (u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ)
    (p : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPolyInner M bdryOmega bdryNormal u (c • p) =
      c * bdryNormalPolyInner M bdryOmega bdryNormal u p := by
  rw [bdryNormalPolyInner, bdryNormalPolyInner, ← cutSum_bdryCellInner_smul_right]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ evalPoly2 ((c • p) T) x) = fun x ↦ c * evalPoly2 (p T) x := by
    ext x; simp
  rw [heq]

private noncomputable def rhsBulkPart (M : CutMesh2D) (f : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) : ℝ :=
  ∑ T ∈ M.activeElems, ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ

private lemma rhsBulkPart_smul (M : CutMesh2D) (c : ℝ) (f : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    rhsBulkPart M f (c • v) = c * rhsBulkPart M f v := by
  rw [rhsBulkPart, rhsBulkPart, ← activeSum_integral_smul M c]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp [velocitySpace_smul_apply, real_inner_smul_right]

private noncomputable def rhsBdryNormalGradPart (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu : ℝ) (g : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) : ℝ :=
  ∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T
      (fun x ↦ mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1)

private lemma rhsBdryNormalGradPart_smul (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (mu c : ℝ) (g : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    rhsBdryNormalGradPart M bdryOmega bdryNormal mu g (c • v) =
      c * rhsBdryNormalGradPart M bdryOmega bdryNormal mu g v := by
  rw [rhsBdryNormalGradPart, rhsBdryNormalGradPart, ← cutSum_bdryCellInner_smul_left]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hc : (c • v).1 T = c • v.1 T := rfl
  have heq : (fun x ↦ mu * ⟪g x, vecNormalGrad (c • v.1 T) bdryNormal x⟫_ℝ) =
      fun x ↦ c * (mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) := by
    ext x; rw [vecNormalGrad_smul, real_inner_smul_right]; ring
  rw [hc, heq]

private lemma bdryCellInner_g_dirVec_integrableOn
    {M : CutMesh2D} {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {T : Affine.Triangle ℝ Vec2} (hT : T ∈ M.cutElems)
    {w : Vec2 → Vec2}
    (hw_meas : AEStronglyMeasurable w (μHE[1].restrict (T.closedInterior ∩ bdryOmega)))
    (hw_unit : ∀ x ∈ bdryOmega, ‖w x‖ = 1)
    {g : Vec2 → Vec2} (hg : Continuous g) (c : ℝ) (vT : Fin 2 → MvPolynomial (Fin 2) ℝ) :
    IntegrableOn (fun x ↦ (c * ⟪g x, w x⟫_ℝ) * ⟪evalVecPoly2 vT x, w x⟫_ℝ)
      (T.closedInterior ∩ bdryOmega) μHE[1] := by
  obtain ⟨Cg, hCg⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    hg.continuousOn
  obtain ⟨Cv, hCv⟩ := (FiniteElement.isCompact_closedInterior T).exists_bound_of_continuousOn
    (evalVecPoly2_continuous vT).continuousOn
  have hw0 : AEStronglyMeasurable (fun x ↦ w x 0)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
    (EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_meas
  have hw1 : AEStronglyMeasurable (fun x ↦ w x 1)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
    (EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp_aestronglyMeasurable hw_meas
  have hg_inn : AEStronglyMeasurable (fun x ↦ c * ⟪g x, w x⟫_ℝ)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) := by
    have heq : (fun x ↦ c * ⟪g x, w x⟫_ℝ) =
        fun x ↦ c * (g x 0 * w x 0 + g x 1 * w x 1) := by
      ext x; rw [inner_vec2_eq]
    rw [heq]
    have hm0 : AEStronglyMeasurable (fun x ↦ g x 0)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      ((EuclideanSpace.proj 0 : Vec2 →L[ℝ] ℝ).continuous.comp hg).aestronglyMeasurable
    have hm1 : AEStronglyMeasurable (fun x ↦ g x 1)
        (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) :=
      ((EuclideanSpace.proj 1 : Vec2 →L[ℝ] ℝ).continuous.comp hg).aestronglyMeasurable
    exact ((hm0.mul hw0).add (hm1.mul hw1)).const_mul c
  have hv_inn : AEStronglyMeasurable (fun x ↦ ⟪evalVecPoly2 vT x, w x⟫_ℝ)
      (μHE[1].restrict (T.closedInterior ∩ bdryOmega)) := by
    have heq : (fun x ↦ ⟪evalVecPoly2 vT x, w x⟫_ℝ) =
        fun x ↦ evalPoly2 (vT 0) x * w x 0 + evalPoly2 (vT 1) x * w x 1 := by
      ext x; simp only [inner_vec2_eq, evalVecPoly2_apply]
    rw [heq]
    exact ((evalPoly2_continuous _).aestronglyMeasurable.mul hw0).add
      ((evalPoly2_continuous _).aestronglyMeasurable.mul hw1)
  refine integrableOn_bdryCell_of_bounded hB hT (hg_inn.mul hv_inn)
    (C := |c| * Cg * Cv) fun x hx ↦ ?_
  have h1 : |⟪g x, w x⟫_ℝ| ≤ Cg := by
    calc |⟪g x, w x⟫_ℝ| = ‖⟪g x, w x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖g x‖ * ‖w x‖ := norm_inner_le_norm _ _
      _ ≤ Cg * 1 := mul_le_mul (hCg x hx.1) (by rw [hw_unit x hx.2]) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hCg x hx.1))
      _ = Cg := mul_one Cg
  have h2 : |⟪evalVecPoly2 vT x, w x⟫_ℝ| ≤ Cv := by
    calc |⟪evalVecPoly2 vT x, w x⟫_ℝ| = ‖⟪evalVecPoly2 vT x, w x⟫_ℝ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ‖evalVecPoly2 vT x‖ * ‖w x‖ := norm_inner_le_norm _ _
      _ ≤ Cv * 1 := mul_le_mul (hCv x hx.1) (by rw [hw_unit x hx.2]) (norm_nonneg _)
          (le_trans (norm_nonneg _) (hCv x hx.1))
      _ = Cv := mul_one Cv
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul
    (mul_le_mul_of_nonneg_left h1 (abs_nonneg c)) h2 (abs_nonneg _)
    (mul_nonneg (abs_nonneg c) (le_trans (norm_nonneg _) (hCg x hx.1)))

/-! ### 2. Divergence Forms `formB0`, `formB`, `calB`, `calB0` (`eqs. (11)-(12), (20)-(21)`) -/

/-- Unstabilized divergence bilinear form `b_0(\mathbf{v}_h, q_h) := (\mathrm{div}\,\mathbf{v}_h,
q_h)_\Omega` (`eq. (20)`, `\label{eq:b0}`). -/
noncomputable def formB0 (M : CutMesh2D) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) : ℝ :=
  ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega,
      evalPoly2 ((discreteDiv v).1 T) x * evalPoly2 (q.1 T) x

lemma formB0_def (M : CutMesh2D) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    formB0 M v q = ∑ T ∈ M.activeElems,
      ∫ x in T.closedInterior ∩ M.omega,
        evalPoly2 ((discreteDiv v).1 T) x * evalPoly2 (q.1 T) x := by
  rw [formB0]

/-- Pointwise divergence `L^2(\Omega)` norm squared identity:
`b_0(\mathbf{u}_h, \mathrm{div}\,\mathbf{u}_h) = \|\mathrm{div}\,\mathbf{u}_h\|_\Omega^2`. -/
theorem formB0_discreteDiv_self (M : CutMesh2D) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    formB0 M u (discreteDiv u) =
      ∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          evalPoly2 ((discreteDiv u).1 T) x * evalPoly2 ((discreteDiv u).1 T) x := by
  rw [formB0_def]

@[simp] lemma formB0_zero_left (M : CutMesh2D) {k : ℕ} {fam : HDivFamily}
    {deg : ℕ} (q : BrokenPolySpace M deg) :
    formB0 M (0 : VelocitySpace M k fam) q = 0 := by
  rw [formB0_def]; simp

@[simp] lemma formB0_zero_right (M : CutMesh2D) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) {deg : ℕ} :
    formB0 M v (0 : BrokenPolySpace M deg) = 0 := by
  rw [formB0_def]; simp

lemma formB0_add_left (M : CutMesh2D) {k : ℕ} {fam : HDivFamily}
    (v₁ v₂ : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    formB0 M (v₁ + v₂) q = formB0 M v₁ q + formB0 M v₂ q := by
  simpa [formB0_def, activePolyProd] using
    activePolyProd_add_left M (discreteDiv v₁).1 (discreteDiv v₂).1 q.1

lemma formB0_add_right (M : CutMesh2D) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) {deg : ℕ} (q₁ q₂ : BrokenPolySpace M deg) :
    formB0 M v (q₁ + q₂) = formB0 M v q₁ + formB0 M v q₂ := by
  rw [formB0_def, formB0_def, formB0_def]
  change activePolyProd M (discreteDiv v).1 (q₁ + q₂).1 =
    activePolyProd M (discreteDiv v).1 q₁.1 + activePolyProd M (discreteDiv v).1 q₂.1
  rw [activePolyProd_symm M _ (q₁ + q₂).1, activePolyProd_symm M _ q₁.1,
    activePolyProd_symm M _ q₂.1]
  exact activePolyProd_add_left M q₁.1 q₂.1 (discreteDiv v).1

lemma formB0_smul_left (M : CutMesh2D) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    formB0 M (c • v) q = c * formB0 M v q := by
  simpa [formB0_def, activePolyProd] using
    activePolyProd_smul_left M c (discreteDiv v).1 q.1

lemma formB0_smul_right (M : CutMesh2D) (c : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    formB0 M v (c • q) = c * formB0 M v q := by
  rw [formB0_def, formB0_def]
  change activePolyProd M (discreteDiv v).1 (c • q).1 =
    c * activePolyProd M (discreteDiv v).1 q.1
  rw [activePolyProd_symm M _ (c • q).1, activePolyProd_symm M _ q.1]
  exact activePolyProd_smul_left M c q.1 (discreteDiv v).1

/-- Pressure-velocity coupling form `b(\mathbf{v}_h, p_h)` (`eq. (21)`, `\label{eq:b}`). -/
noncomputable def formB (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) : ℝ :=
  formB0 M v p -
    ∑ T ∈ M.cutElems,
      bdryCellInner bdryOmega T
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)
        (fun x ↦ evalPoly2 (p.1 T) x)

lemma formB_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    formB M hB v p = formB0 M v p -
      ∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)
          (fun x ↦ evalPoly2 (p.1 T) x) := by
  rw [formB]

@[simp] lemma formB_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} {deg : ℕ} (p : BrokenPolySpace M deg) :
    formB M hB (0 : VelocitySpace M k fam) p = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [formB_def, formB0_zero_left]; simp [velocitySpace_zero_apply, hf0]

@[simp] lemma formB_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) {deg : ℕ} :
    formB M hB v (0 : BrokenPolySpace M deg) = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [formB_def, formB0_zero_right]; simp [brokenPolySpace_zero_apply, hf0]

lemma formB_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} (v₁ v₂ : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    formB M hB (v₁ + v₂) p = formB M hB v₁ p + formB M hB v₂ p := by
  have h1 := formB0_add_left M v₁ v₂ p
  have h2 := bdryNormalPolyInner_add_left M hB v₁.1 v₂.1 p.1
  change formB0 M (v₁ + v₂) p - bdryNormalPolyInner M bdryOmega bdryNormal (v₁ + v₂).1 p.1 =
    (formB0 M v₁ p - bdryNormalPolyInner M bdryOmega bdryNormal v₁.1 p.1) +
    (formB0 M v₂ p - bdryNormalPolyInner M bdryOmega bdryNormal v₂.1 p.1)
  have hv : (v₁ + v₂).1 = v₁.1 + v₂.1 := rfl
  rw [hv, h1, h2]; ring

lemma formB_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p₁ p₂ : BrokenPolySpace M deg) :
    formB M hB v (p₁ + p₂) = formB M hB v p₁ + formB M hB v p₂ := by
  have h1 := formB0_add_right M v p₁ p₂
  have h2 := bdryNormalPolyInner_add_right M hB v.1 p₁.1 p₂.1
  change formB0 M v (p₁ + p₂) - bdryNormalPolyInner M bdryOmega bdryNormal v.1 (p₁ + p₂).1 =
    (formB0 M v p₁ - bdryNormalPolyInner M bdryOmega bdryNormal v.1 p₁.1) +
    (formB0 M v p₂ - bdryNormalPolyInner M bdryOmega bdryNormal v.1 p₂.1)
  have hp : (p₁ + p₂).1 = p₁.1 + p₂.1 := rfl
  rw [hp, h1, h2]; ring

lemma formB_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (c : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    formB M hB (c • v) p = c * formB M hB v p := by
  have h1 := formB0_smul_left M c v p
  have h2 := bdryNormalPolyInner_smul_left M bdryOmega bdryNormal c v.1 p.1
  change formB0 M (c • v) p - bdryNormalPolyInner M bdryOmega bdryNormal (c • v).1 p.1 =
    c * (formB0 M v p - bdryNormalPolyInner M bdryOmega bdryNormal v.1 p.1)
  have hv : (c • v).1 = c • v.1 := rfl
  rw [hv, h1, h2]; ring

lemma formB_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (c : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    formB M hB v (c • p) = c * formB M hB v p := by
  have h1 := formB0_smul_right M c v p
  have h2 := bdryNormalPolyInner_smul_right M bdryOmega bdryNormal c v.1 p.1
  change formB0 M v (c • p) - bdryNormalPolyInner M bdryOmega bdryNormal v.1 (c • p).1 =
    c * (formB0 M v p - bdryNormalPolyInner M bdryOmega bdryNormal v.1 p.1)
  have hp : (c • p).1 = c • p.1 := rfl
  rw [hp, h1, h2]; ring

/-- Stabilized pressure-velocity form `\mathcal{B}(\mathbf{v}_h, p_h)` (`eq. (11)`,
`\label{eq:Bf}`). -/
noncomputable def calB (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) : ℝ :=
  formB M hB v p + stabB M h tauB v p

lemma calB_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    calB M hB h tauB v p = formB M hB v p + stabB M h tauB v p := by
  rw [calB]

@[simp] lemma calB_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB : ℝ) {k : ℕ} {fam : HDivFamily} {deg : ℕ} (p : BrokenPolySpace M deg) :
    calB M hB h tauB (0 : VelocitySpace M k fam) p = 0 := by
  rw [calB_def, formB_zero_left, stabB_zero_left, add_zero]

@[simp] lemma calB_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) {deg : ℕ} :
    calB M hB h tauB v (0 : BrokenPolySpace M deg) = 0 := by
  rw [calB_def, formB_zero_right, stabB_zero_right, add_zero]

lemma calB_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB : ℝ) {k : ℕ} {fam : HDivFamily} (v₁ v₂ : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    calB M hB h tauB (v₁ + v₂) p = calB M hB h tauB v₁ p + calB M hB h tauB v₂ p := by
  rw [calB_def, calB_def, calB_def, formB_add_left, stabB_add_left]; ring

lemma calB_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p₁ p₂ : BrokenPolySpace M deg) :
    calB M hB h tauB v (p₁ + p₂) = calB M hB h tauB v p₁ + calB M hB h tauB v p₂ := by
  rw [calB_def, calB_def, calB_def, formB_add_right, stabB_add_right]; ring

lemma calB_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB c : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    calB M hB h tauB (c • v) p = c * calB M hB h tauB v p := by
  rw [calB_def, calB_def, formB_smul_left, stabB_smul_left]; ring

lemma calB_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h tauB c : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    {deg : ℕ} (p : BrokenPolySpace M deg) :
    calB M hB h tauB v (c • p) = c * calB M hB h tauB v p := by
  rw [calB_def, calB_def, formB_smul_right, stabB_smul_right]; ring

/-- Stabilized divergence form `\mathcal{B}_0(\mathbf{u}_h, q_h) :=
b_0(\mathbf{u}_h, q_h) + s_b(\mathbf{u}_h, q_h)` (`eq. (12)`, `\label{eq:Bf0}`). -/
noncomputable def calB0 (M : CutMesh2D) (h tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    {deg : ℕ} (q : BrokenPolySpace M deg) : ℝ :=
  formB0 M u q + stabB M h tauB u q

lemma calB0_def (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    calB0 M h tauB u q = formB0 M u q + stabB M h tauB u q := by
  rw [calB0]

@[simp] lemma calB0_zero_left (M : CutMesh2D) (h tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} {deg : ℕ} (q : BrokenPolySpace M deg) :
    calB0 M h tauB (0 : VelocitySpace M k fam) q = 0 := by
  rw [calB0_def, formB0_zero_left, stabB_zero_left, add_zero]

@[simp] lemma calB0_zero_right (M : CutMesh2D) (h tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) {deg : ℕ} :
    calB0 M h tauB v (0 : BrokenPolySpace M deg) = 0 := by
  rw [calB0_def, formB0_zero_right, stabB_zero_right, add_zero]

lemma calB0_add_left (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u₁ u₂ : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    calB0 M h tauB (u₁ + u₂) q = calB0 M h tauB u₁ q + calB0 M h tauB u₂ q := by
  rw [calB0_def, calB0_def, calB0_def, formB0_add_left, stabB_add_left]; ring

lemma calB0_add_right (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q₁ q₂ : BrokenPolySpace M deg) :
    calB0 M h tauB u (q₁ + q₂) = calB0 M h tauB u q₁ + calB0 M h tauB u q₂ := by
  rw [calB0_def, calB0_def, calB0_def, formB0_add_right, stabB_add_right]; ring

lemma calB0_smul_left (M : CutMesh2D) (h tauB c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    calB0 M h tauB (c • u) q = c * calB0 M h tauB u q := by
  rw [calB0_def, calB0_def, formB0_smul_left, stabB_smul_left]; ring

lemma calB0_smul_right (M : CutMesh2D) (h tauB c : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (q : BrokenPolySpace M deg) :
    calB0 M h tauB u (c • q) = c * calB0 M h tauB u q := by
  rw [calB0_def, calB0_def, formB0_smul_right, stabB_smul_right]; ring

lemma calB0_const_right (M : CutMesh2D) (h tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) {deg : ℕ} (c : ℝ) :
    calB0 M h tauB u (brokenConstPoly M deg c) = c * brokenOmegaIntegral (discreteDiv u) := by
  rw [calB0_def, stabB_const_right, add_zero, formB0_def, brokenOmegaIntegral_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [brokenConstPoly_apply_of_mem c hT]
  have heq : (fun x ↦ evalPoly2 ((discreteDiv u).1 T) x * evalPoly2 (MvPolynomial.C c) x) =
      fun x ↦ c * evalPoly2 ((discreteDiv u).1 T) x := by ext x; simp [mul_comm]
  rw [heq, integral_const_mul]

/-! ### 3. Right-Hand Side Functionals `rhsF` (`eq. (22)`) and `rhsFSplit` -/

/-- Method NC right-hand side functional `\mathcal{F}(\mathbf{v}_h)` (`eq. (22)`,
`\label{eq:f0}`). -/
noncomputable def rhsF (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
  ∑ T ∈ M.cutElems,
    (bdryCellInner bdryOmega T
        (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v.1 T) x⟫_ℝ) (fun _ ↦ 1) +
     bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1))

lemma rhsF_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    rhsF M hB h mu lambdaU f g v =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems,
        (bdryCellInner bdryOmega T
            (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v.1 T) x⟫_ℝ) (fun _ ↦ 1) +
         bdryCellInner bdryOmega T
            (fun x ↦ mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1)) := by
  rw [rhsF]

@[simp] lemma rhsF_zero (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    rhsF M hB h mu lambdaU 0 0 v = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [rhsF_def]; simp [hf0]

@[simp] lemma rhsF_zero_test (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU : ℝ) (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} :
    rhsF M hB h mu lambdaU f g (0 : VelocitySpace M k fam) = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [rhsF_def]; simp [velocitySpace_zero_apply, hf0]

lemma rhsF_smul_test (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU c : ℝ) (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    rhsF M hB h mu lambdaU f g (c • v) = c * rhsF M hB h mu lambdaU f g v := by
  have hbulk := rhsBulkPart_smul M c f v
  have hgrad := rhsBdryNormalGradPart_smul M bdryOmega bdryNormal mu c g v
  have hpen : (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 ((c • v).1 T) x⟫_ℝ) (fun _ ↦ 1)) =
      c * ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v.1 T) x⟫_ℝ) (fun _ ↦ 1) := by
    rw [← cutSum_bdryCellInner_smul_left]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have heq : (fun x ↦ lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 ((c • v).1 T) x⟫_ℝ) =
        fun x ↦ c * (lambdaU * h⁻¹ * ⟪g x, evalVecPoly2 (v.1 T) x⟫_ℝ) := by
      ext x; simp [velocitySpace_smul_apply, real_inner_smul_right]; ring
    rw [heq]
  rw [rhsF_def, rhsF_def]
  simp_rw [Finset.sum_add_distrib]
  change rhsBulkPart M f (c • v) + (_ + rhsBdryNormalGradPart M bdryOmega bdryNormal mu g (c • v)) =
    c * (rhsBulkPart M f v + (_ + rhsBdryNormalGradPart M bdryOmega bdryNormal mu g v))
  rw [hbulk, hpen, hgrad]; ring

/-- Split-penalty right-hand side functional `\mathcal{F}_{\mathrm{split}}(\mathbf{v}_h)`
with separate tangential/normal boundary penalty weights `\lambda_{u_t}`, `\lambda_{u_n}`
(`NumericalExample.tex:408`). -/
noncomputable def rhsFSplit (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
  ∑ T ∈ M.cutElems,
    (bdryCellInner bdryOmega T
        (fun x ↦ lambdaUt * h⁻¹ * ⟪g x, bdryTangent bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryTangent bdryNormal x⟫_ℝ) +
     bdryCellInner bdryOmega T
        (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
        (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ) +
     bdryCellInner bdryOmega T
        (fun x ↦ mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1))

lemma rhsFSplit_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn : ℝ) (f g : Vec2 → Vec2)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    rhsFSplit M hB h mu lambdaUt lambdaUn f g v =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega, ⟪f x, evalVecPoly2 (v.1 T) x⟫_ℝ) +
      ∑ T ∈ M.cutElems,
        (bdryCellInner bdryOmega T
            (fun x ↦ lambdaUt * h⁻¹ * ⟪g x, bdryTangent bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryTangent bdryNormal x⟫_ℝ) +
         bdryCellInner bdryOmega T
            (fun x ↦ lambdaUn * h⁻¹ * ⟪g x, bdryNormal x⟫_ℝ)
            (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ) +
         bdryCellInner bdryOmega T
            (fun x ↦ mu * ⟪g x, vecNormalGrad (v.1 T) bdryNormal x⟫_ℝ) (fun _ ↦ 1)) := by
  rw [rhsFSplit]

@[simp] lemma rhsFSplit_zero (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    rhsFSplit M hB h mu lambdaUt lambdaUn 0 0 v = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [rhsFSplit_def]; simp [hf0]

@[simp] lemma rhsFSplit_zero_test (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn : ℝ) (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily} :
    rhsFSplit M hB h mu lambdaUt lambdaUn f g (0 : VelocitySpace M k fam) = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [rhsFSplit_def]; simp [velocitySpace_zero_apply, hf0]

lemma rhsFSplit_smul_test (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaUt lambdaUn c : ℝ) (f g : Vec2 → Vec2) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    rhsFSplit M hB h mu lambdaUt lambdaUn f g (c • v) =
      c * rhsFSplit M hB h mu lambdaUt lambdaUn f g v := by
  have hbulk := rhsBulkPart_smul M c f v
  have hgrad := rhsBdryNormalGradPart_smul M bdryOmega bdryNormal mu c g v
  have hdir : ∀ lam : ℝ, ∀ w : Vec2 → Vec2, (∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lam * ⟪g x, w x⟫_ℝ) (fun x ↦ ⟪evalVecPoly2 ((c • v).1 T) x, w x⟫_ℝ)) =
      c * ∑ T ∈ M.cutElems, bdryCellInner bdryOmega T
        (fun x ↦ lam * ⟪g x, w x⟫_ℝ) (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ) := by
    intro lam w
    rw [← cutSum_bdryCellInner_smul_right]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    have heq : (fun x ↦ ⟪evalVecPoly2 ((c • v).1 T) x, w x⟫_ℝ) =
        fun x ↦ c * ⟪evalVecPoly2 (v.1 T) x, w x⟫_ℝ := by
      ext x; simp [velocitySpace_smul_apply, real_inner_smul_left]
    rw [heq]
  rw [rhsFSplit_def, rhsFSplit_def]
  simp_rw [Finset.sum_add_distrib]
  change rhsBulkPart M f (c • v) +
      ((_ + _) + rhsBdryNormalGradPart M bdryOmega bdryNormal mu g (c • v)) =
    c * (rhsBulkPart M f v + ((_ + _) + rhsBdryNormalGradPart M bdryOmega bdryNormal mu g v))
  rw [hbulk, hdir (lambdaUt * h⁻¹) (bdryTangent bdryNormal),
    hdir (lambdaUn * h⁻¹) bdryNormal, hgrad]
  ring

/-- Coincidence of `rhsFSplit` with `rhsF` when `\lambda_{u_t} = \lambda_{u_n} =
\lambda_{\mathbf{u}}`. -/
theorem rhsFSplit_eq_rhsF (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h mu lambdaU : ℝ) (f : Vec2 → Vec2) {g : Vec2 → Vec2} (hg : Continuous g)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    rhsFSplit M hB h mu lambdaU lambdaU f g v = rhsF M hB h mu lambdaU f g v := by
  rw [rhsFSplit_def, rhsF_def]
  congr 1
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  congr 1
  rw [bdryCellInner_def, bdryCellInner_def, bdryCellInner_def,
    ← integral_add
      (bdryCellInner_g_dirVec_integrableOn hB hT (bdryTangent_aestronglyMeasurable hB T)
        (fun x hx ↦ norm_bdryTangent (hB.normal_unit x hx)) hg (lambdaU * h⁻¹) (v.1 T))
      (bdryCellInner_g_dirVec_integrableOn hB hT (bdryNormal_aestronglyMeasurable hB T)
        hB.normal_unit hg (lambdaU * h⁻¹) (v.1 T))]
  refine setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter hB.bdry_measurable)
    fun x hx ↦ ?_
  have horth := inner_bdryTangent_add_inner_bdryNormal_eq (hB.normal_unit x hx.2)
    (g x) (evalVecPoly2 (v.1 T) x)
  linear_combination (lambdaU * h⁻¹) * horth

end Papers.arxiv_2304_14230
