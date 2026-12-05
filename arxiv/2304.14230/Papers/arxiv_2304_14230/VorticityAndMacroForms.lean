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

public import Papers.arxiv_2304_14230.DiscreteForms

/-!
# Method C Vorticity Forms and Macro-Patch Discrete Forms (`Sections 4.1, 6.2`)

This module defines the Method C vorticity, curl, and normal-penalty forms (`formM`, `formC`,
`formACheck`, `eqs. (104), (108), (112)`) and the macro-patch stabilized forms (`macroPatchCalA`,
`macroPatchCalASplit`, `macroPatchCalB`, `macroPatchCalB0`, `macroPatchFormM`, `macroPatchFormC`,
`macroPatchFormACheck`, `Section 6.2`, `eqs. (360)-(364)`), together with symmetry, constant
orthogonality (`macroPatchCalB0_const_right`), `@[simp]` zero laws, and bilinearity APIs.

## Main declarations

* `formM`, `formM_def`, `formM_symm`.
* `formC`, `formC_def`.
* `formACheck`, `formACheck_def`, `formACheck_symm`.
* `macroPatchCalA`, `macroPatchCalASplit`, `macroPatchCalB`, `macroPatchCalB0`,
  `macroPatchCalB0_const_right`.
* `macroPatchFormM`, `macroPatchFormC`, `macroPatchFormACheck`.

## Source correspondence

* `NumericalMethods.tex` (`\label{sec:method_vort}`, `eqs. (104)-(115)`):
  `formM`, `formC`, `formACheck`.
* `NumericalMethods.tex` (`\label{sec:equivalent_stab}`, `eqs. (360)-(364)`):
  `macroPatchCalA`, `macroPatchCalB`, `macroPatchCalB0`, `macroPatchFormM`, `macroPatchFormC`,
  `macroPatchFormACheck`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_14230

open Filter MeasureTheory Set
open scoped InnerProductSpace Topology

/-! ### 1. Private Bulk and Boundary Normal-Penalty Helpers -/

private noncomputable def bulkScalarWeighted (M : CutMesh2D) (mu : ℝ)
    (w phi : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, mu⁻¹ * evalPoly2 (w T) x * evalPoly2 (phi T) x

private lemma bulkScalarWeighted_symm (M : CutMesh2D) (mu : ℝ)
    (w phi : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bulkScalarWeighted M mu w phi = bulkScalarWeighted M mu phi w := by
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ mu⁻¹ * evalPoly2 (w T) x * evalPoly2 (phi T) x) =
      fun x ↦ mu⁻¹ * evalPoly2 (phi T) x * evalPoly2 (w T) x := by ext x; ring
  rw [heq]

private lemma bulkScalarWeighted_add_left (M : CutMesh2D) (mu : ℝ)
    (w₁ w₂ phi : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bulkScalarWeighted M mu (w₁ + w₂) phi =
      bulkScalarWeighted M mu w₁ phi + bulkScalarWeighted M mu w₂ phi := by
  have hc : ∀ w : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ, ∀ T ∈ M.activeElems,
      Continuous (fun x ↦ mu⁻¹ * evalPoly2 (w T) x * evalPoly2 (phi T) x) :=
    fun _ _ _ ↦ (continuous_const.mul (evalPoly2_continuous _)).mul (evalPoly2_continuous _)
  rw [bulkScalarWeighted, bulkScalarWeighted, bulkScalarWeighted,
    ← activeSum_integral_add M _ _ (hc w₁) (hc w₂)]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp only [Pi.add_apply, evalPoly2_add]; ring

private lemma bulkScalarWeighted_add_right (M : CutMesh2D) (mu : ℝ)
    (w phi₁ phi₂ : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bulkScalarWeighted M mu w (phi₁ + phi₂) =
      bulkScalarWeighted M mu w phi₁ + bulkScalarWeighted M mu w phi₂ := by
  rw [bulkScalarWeighted_symm, bulkScalarWeighted_add_left,
    bulkScalarWeighted_symm M mu phi₁ w, bulkScalarWeighted_symm M mu phi₂ w]

private lemma bulkScalarWeighted_smul_left (M : CutMesh2D) (mu c : ℝ)
    (w phi : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bulkScalarWeighted M mu (c • w) phi = c * bulkScalarWeighted M mu w phi := by
  rw [bulkScalarWeighted, bulkScalarWeighted, ← activeSum_integral_smul M c]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp only [Pi.smul_apply, evalPoly2_smul]; ring

private lemma bulkScalarWeighted_smul_right (M : CutMesh2D) (mu c : ℝ)
    (w phi : Affine.Triangle ℝ Vec2 → MvPolynomial (Fin 2) ℝ) :
    bulkScalarWeighted M mu w (c • phi) = c * bulkScalarWeighted M mu w phi := by
  rw [bulkScalarWeighted_symm, bulkScalarWeighted_smul_left, bulkScalarWeighted_symm]

private noncomputable def bulkVecInner (M : CutMesh2D)
    (a u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, ⟪evalVecPoly2 (a T) x, evalVecPoly2 (u T) x⟫_ℝ

private lemma bulkVecInner_symm (M : CutMesh2D)
    (a u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bulkVecInner M a u = bulkVecInner M u a := by
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ ⟪evalVecPoly2 (a T) x, evalVecPoly2 (u T) x⟫_ℝ) =
      fun x ↦ ⟪evalVecPoly2 (u T) x, evalVecPoly2 (a T) x⟫_ℝ := by
    ext x; exact real_inner_comm _ _
  rw [heq]

private lemma bulkVecInner_add_left (M : CutMesh2D)
    (a₁ a₂ u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bulkVecInner M (a₁ + a₂) u = bulkVecInner M a₁ u + bulkVecInner M a₂ u := by
  have hc : ∀ a : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ, ∀ T ∈ M.activeElems,
      Continuous (fun x ↦ ⟪evalVecPoly2 (a T) x, evalVecPoly2 (u T) x⟫_ℝ) :=
    fun _ _ _ ↦ (evalVecPoly2_continuous _).inner (evalVecPoly2_continuous _)
  rw [bulkVecInner, bulkVecInner, bulkVecInner, ← activeSum_integral_add M _ _ (hc a₁) (hc a₂)]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp [Pi.add_apply, inner_add_left]

private lemma bulkVecInner_add_right (M : CutMesh2D)
    (a u₁ u₂ : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bulkVecInner M a (u₁ + u₂) = bulkVecInner M a u₁ + bulkVecInner M a u₂ := by
  rw [bulkVecInner_symm, bulkVecInner_add_left,
    bulkVecInner_symm M u₁ a, bulkVecInner_symm M u₂ a]

private lemma bulkVecInner_smul_left (M : CutMesh2D) (c : ℝ)
    (a u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bulkVecInner M (c • a) u = c * bulkVecInner M a u := by
  rw [bulkVecInner, bulkVecInner, ← activeSum_integral_smul M c]
  refine Finset.sum_congr rfl fun T _ ↦ setIntegral_congr_fun
    ((FiniteElement.isCompact_closedInterior T).measurableSet.inter M.omega_open.measurableSet)
    fun x _ ↦ ?_
  simp [Pi.smul_apply, real_inner_smul_left]

private lemma bulkVecInner_smul_right (M : CutMesh2D) (c : ℝ)
    (a u : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bulkVecInner M a (c • u) = c * bulkVecInner M a u := by
  rw [bulkVecInner_symm, bulkVecInner_smul_left, bulkVecInner_symm]

private noncomputable def bdryNormalPenalty (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (h lambdaUn : ℝ)
    (u v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) : ℝ :=
  ∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T
      (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u T) x, bdryNormal x⟫_ℝ)
      (fun x ↦ ⟪evalVecPoly2 (v T) x, bdryNormal x⟫_ℝ)

private lemma bdryNormalPenalty_symm (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (h lambdaUn : ℝ)
    (u v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u v =
      bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn v u := by
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [bdryCellInner_def, bdryCellInner_def]
  have heq : (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u T) x, bdryNormal x⟫_ℝ *
      ⟪evalVecPoly2 (v T) x, bdryNormal x⟫_ℝ) =
      fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (v T) x, bdryNormal x⟫_ℝ *
        ⟪evalVecPoly2 (u T) x, bdryNormal x⟫_ℝ := by ext x; ring
  rw [heq]

private lemma bdryNormalPenalty_add_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn : ℝ) (u₁ u₂ v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn (u₁ + u₂) v =
      bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u₁ v +
      bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u₂ v := by
  rw [bdryNormalPenalty, bdryNormalPenalty, bdryNormalPenalty]
  have heq : ∀ T ∈ M.cutElems,
      (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 ((u₁ + u₂) T) x, bdryNormal x⟫_ℝ) =
        fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u₁ T) x, bdryNormal x⟫_ℝ +
          lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u₂ T) x, bdryNormal x⟫_ℝ := fun T _ ↦ by
    ext x; simp [Pi.add_apply, inner_add_left, mul_add]
  rw [Finset.sum_congr rfl fun T hT ↦ by rw [heq T hT]]
  exact cutSum_bdryCellInner_add_left M bdryOmega _ _ _
    (fun T hT ↦ bdryCellInner_inner_bdryVec_prod_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (lambdaUn * h⁻¹) (u₁ T) (v T))
    (fun T hT ↦ bdryCellInner_inner_bdryVec_prod_integrableOn hB hT
      (bdryNormal_aestronglyMeasurable hB T) hB.normal_unit (lambdaUn * h⁻¹) (u₂ T) (v T))

private lemma bdryNormalPenalty_add_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn : ℝ) (u v₁ v₂ : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u (v₁ + v₂) =
      bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u v₁ +
      bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u v₂ := by
  rw [bdryNormalPenalty_symm, bdryNormalPenalty_add_left M hB,
    bdryNormalPenalty_symm M bdryOmega bdryNormal h lambdaUn v₁ u,
    bdryNormalPenalty_symm M bdryOmega bdryNormal h lambdaUn v₂ u]

private lemma bdryNormalPenalty_smul_left (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (h lambdaUn c : ℝ)
    (u v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn (c • u) v =
      c * bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u v := by
  rw [bdryNormalPenalty, bdryNormalPenalty, ← cutSum_bdryCellInner_smul_left]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have heq : (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 ((c • u) T) x, bdryNormal x⟫_ℝ) =
      fun x ↦ c * (lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u T) x, bdryNormal x⟫_ℝ) := by
    ext x; simp only [Pi.smul_apply, evalVecPoly2_smul, real_inner_smul_left]; ring
  rw [heq]

private lemma bdryNormalPenalty_smul_right (M : CutMesh2D) (bdryOmega : Set Vec2)
    (bdryNormal : Vec2 → Vec2) (h lambdaUn c : ℝ)
    (u v : Affine.Triangle ℝ Vec2 → Fin 2 → MvPolynomial (Fin 2) ℝ) :
    bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u (c • v) =
      c * bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u v := by
  rw [bdryNormalPenalty_symm, bdryNormalPenalty_smul_left, bdryNormalPenalty_symm]

/-! ### 2. Method C Forms `formM`, `formC`, `formACheck` (`eqs. (104), (108), (112)`) -/

/-- Method C vorticity mass-stabilization form `m(\omega_h, \phi_h) :=
(\mu^{-1}\omega_h, \phi_h)_\Omega + s_m(\omega_h, \phi_h)` (`eq. (104)`, `\label{eq:m}`). -/
noncomputable def formM (M : CutMesh2D) (h mu tauM : ℝ) {k : ℕ}
    (w phi : VorticitySpace M k) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) +
  stabM M h tauM w phi

lemma formM_def (M : CutMesh2D) (h mu tauM : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    formM M h mu tauM w phi =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) +
      stabM M h tauM w phi := by
  rw [formM]

lemma formM_symm (M : CutMesh2D) (h mu tauM : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    formM M h mu tauM w phi = formM M h mu tauM phi w := by
  change bulkScalarWeighted M mu w.1 phi.1 + stabM M h tauM w phi =
    bulkScalarWeighted M mu phi.1 w.1 + stabM M h tauM phi w
  rw [bulkScalarWeighted_symm, stabM_symm]

@[simp] lemma formM_zero_left (M : CutMesh2D) (h mu tauM : ℝ) {k : ℕ}
    (phi : VorticitySpace M k) :
    formM M h mu tauM 0 phi = 0 := by
  rw [formM_def, stabM_zero_left]
  simp [vorticitySpace_zero_apply]

@[simp] lemma formM_zero_right (M : CutMesh2D) (h mu tauM : ℝ) {k : ℕ}
    (w : VorticitySpace M k) :
    formM M h mu tauM w 0 = 0 := by
  rw [formM_symm, formM_zero_left]

lemma formM_add_left (M : CutMesh2D) (h mu tauM : ℝ) {k : ℕ}
    (w₁ w₂ phi : VorticitySpace M k) :
    formM M h mu tauM (w₁ + w₂) phi =
      formM M h mu tauM w₁ phi + formM M h mu tauM w₂ phi := by
  change bulkScalarWeighted M mu (w₁ + w₂).1 phi.1 + stabM M h tauM (w₁ + w₂) phi =
    (bulkScalarWeighted M mu w₁.1 phi.1 + stabM M h tauM w₁ phi) +
    (bulkScalarWeighted M mu w₂.1 phi.1 + stabM M h tauM w₂ phi)
  have hw : (w₁ + w₂).1 = w₁.1 + w₂.1 := rfl
  rw [hw, bulkScalarWeighted_add_left, stabM_add_left]; ring

lemma formM_add_right (M : CutMesh2D) (h mu tauM : ℝ) {k : ℕ}
    (w phi₁ phi₂ : VorticitySpace M k) :
    formM M h mu tauM w (phi₁ + phi₂) =
      formM M h mu tauM w phi₁ + formM M h mu tauM w phi₂ := by
  rw [formM_symm, formM_add_left, formM_symm M h mu tauM phi₁ w,
    formM_symm M h mu tauM phi₂ w]

lemma formM_smul_left (M : CutMesh2D) (h mu tauM c : ℝ) {k : ℕ}
    (w phi : VorticitySpace M k) :
    formM M h mu tauM (c • w) phi = c * formM M h mu tauM w phi := by
  change bulkScalarWeighted M mu (c • w).1 phi.1 + stabM M h tauM (c • w) phi =
    c * (bulkScalarWeighted M mu w.1 phi.1 + stabM M h tauM w phi)
  have hw : (c • w).1 = c • w.1 := rfl
  rw [hw, bulkScalarWeighted_smul_left, stabM_smul_left]; ring

lemma formM_smul_right (M : CutMesh2D) (h mu tauM c : ℝ) {k : ℕ}
    (w phi : VorticitySpace M k) :
    formM M h mu tauM w (c • phi) = c * formM M h mu tauM w phi := by
  rw [formM_symm, formM_smul_left, formM_symm]

/-- Method C curl coupling form `c(\phi_h, \mathbf{u}_h) :=
(\mathrm{curl}\,\phi_h, \mathbf{u}_h)_\Omega + s_c(\phi_h, \mathbf{u}_h)` (`eq. (108)`). -/
noncomputable def formC (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega,
      ⟪evalVecPoly2 ((discreteCurl (fam := fam) phi).1 T) x, evalVecPoly2 (u.1 T) x⟫_ℝ) +
  stabC M h tauC phi u

lemma formC_def (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    formC M h tauC phi u =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          ⟪evalVecPoly2 ((discreteCurl (fam := fam) phi).1 T) x, evalVecPoly2 (u.1 T) x⟫_ℝ) +
      stabC M h tauC phi u := by
  rw [formC]

@[simp] lemma formC_zero_left (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (u : VelocitySpace M k fam) :
    formC M h tauC 0 u = 0 := by
  rw [formC_def, stabC_zero_left, map_zero]
  simp [velocitySpace_zero_apply]

@[simp] lemma formC_zero_right (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) :
    formC M h tauC phi (0 : VelocitySpace M k fam) = 0 := by
  rw [formC_def, stabC_zero_right]
  simp [velocitySpace_zero_apply]

lemma formC_add_left (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi₁ phi₂ : VorticitySpace M k) (u : VelocitySpace M k fam) :
    formC M h tauC (phi₁ + phi₂) u = formC M h tauC phi₁ u + formC M h tauC phi₂ u := by
  change bulkVecInner M (discreteCurl (fam := fam) (phi₁ + phi₂)).1 u.1 +
      stabC M h tauC (phi₁ + phi₂) u =
    (bulkVecInner M (discreteCurl (fam := fam) phi₁).1 u.1 + stabC M h tauC phi₁ u) +
    (bulkVecInner M (discreteCurl (fam := fam) phi₂).1 u.1 + stabC M h tauC phi₂ u)
  have hc : (discreteCurl (fam := fam) (phi₁ + phi₂)).1 =
      (discreteCurl (fam := fam) phi₁).1 + (discreteCurl (fam := fam) phi₂).1 := by
    rw [map_add]; rfl
  rw [hc, bulkVecInner_add_left, stabC_add_left]; ring

lemma formC_add_right (M : CutMesh2D) (h tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u₁ u₂ : VelocitySpace M k fam) :
    formC M h tauC phi (u₁ + u₂) = formC M h tauC phi u₁ + formC M h tauC phi u₂ := by
  change bulkVecInner M (discreteCurl (fam := fam) phi).1 (u₁ + u₂).1 +
      stabC M h tauC phi (u₁ + u₂) =
    (bulkVecInner M (discreteCurl (fam := fam) phi).1 u₁.1 + stabC M h tauC phi u₁) +
    (bulkVecInner M (discreteCurl (fam := fam) phi).1 u₂.1 + stabC M h tauC phi u₂)
  have hu : (u₁ + u₂).1 = u₁.1 + u₂.1 := rfl
  rw [hu, bulkVecInner_add_right, stabC_add_right]; ring

lemma formC_smul_left (M : CutMesh2D) (h tauC c : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    formC M h tauC (c • phi) u = c * formC M h tauC phi u := by
  change bulkVecInner M (discreteCurl (fam := fam) (c • phi)).1 u.1 + stabC M h tauC (c • phi) u =
    c * (bulkVecInner M (discreteCurl (fam := fam) phi).1 u.1 + stabC M h tauC phi u)
  have hc : (discreteCurl (fam := fam) (c • phi)).1 = c • (discreteCurl (fam := fam) phi).1 := by
    rw [map_smul]; rfl
  rw [hc, bulkVecInner_smul_left, stabC_smul_left]; ring

lemma formC_smul_right (M : CutMesh2D) (h tauC c : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    formC M h tauC phi (c • u) = c * formC M h tauC phi u := by
  change bulkVecInner M (discreteCurl (fam := fam) phi).1 (c • u).1 + stabC M h tauC phi (c • u) =
    c * (bulkVecInner M (discreteCurl (fam := fam) phi).1 u.1 + stabC M h tauC phi u)
  have hu : (c • u).1 = c • u.1 := rfl
  rw [hu, bulkVecInner_smul_right, stabC_smul_right]; ring

/-- Method C1 normal-velocity penalty form `\check{a}(\mathbf{u}_h, \mathbf{v}_h)` (`eq. (112)`,
`\label{eq:MCpenalty}`, with `\gamma_a = 1`). -/
noncomputable def formACheck (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA : ℝ) {k : ℕ} {fam : HDivFamily}
    (u v : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T
      (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ)
      (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) +
  stabA M h tauA 1 u v

lemma formACheck_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA u v =
      (∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ)
          (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) +
      stabA M h tauA 1 u v := by
  rw [formACheck]

lemma formACheck_symm (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA u v = formACheck M hB h lambdaUn tauA v u := by
  change bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u.1 v.1 + stabA M h tauA 1 u v =
    bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn v.1 u.1 + stabA M h tauA 1 v u
  rw [bdryNormalPenalty_symm, stabA_symm]

@[simp] lemma formACheck_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA : ℝ) {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA 0 v = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [formACheck_def, stabA_zero_left]
  simp [velocitySpace_zero_apply, hf0]

@[simp] lemma formACheck_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA u 0 = 0 := by
  rw [formACheck_symm, formACheck_zero_left]

lemma formACheck_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA : ℝ) {k : ℕ} {fam : HDivFamily} (u₁ u₂ v : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA (u₁ + u₂) v =
      formACheck M hB h lambdaUn tauA u₁ v + formACheck M hB h lambdaUn tauA u₂ v := by
  change bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn (u₁ + u₂).1 v.1 +
      stabA M h tauA 1 (u₁ + u₂) v =
    (bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u₁.1 v.1 + stabA M h tauA 1 u₁ v) +
    (bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u₂.1 v.1 + stabA M h tauA 1 u₂ v)
  have hu : (u₁ + u₂).1 = u₁.1 + u₂.1 := rfl
  rw [hu, bdryNormalPenalty_add_left M hB, stabA_add_left]; ring

lemma formACheck_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA : ℝ) {k : ℕ} {fam : HDivFamily} (u v₁ v₂ : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA u (v₁ + v₂) =
      formACheck M hB h lambdaUn tauA u v₁ + formACheck M hB h lambdaUn tauA u v₂ := by
  rw [formACheck_symm, formACheck_add_left, formACheck_symm M hB h lambdaUn tauA v₁ u,
    formACheck_symm M hB h lambdaUn tauA v₂ u]

lemma formACheck_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA c : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA (c • u) v = c * formACheck M hB h lambdaUn tauA u v := by
  change bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn (c • u).1 v.1 +
      stabA M h tauA 1 (c • u) v =
    c * (bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u.1 v.1 + stabA M h tauA 1 u v)
  have hu : (c • u).1 = c • u.1 := rfl
  rw [hu, bdryNormalPenalty_smul_left, stabA_smul_left]; ring

lemma formACheck_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (h lambdaUn tauA c : ℝ) {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    formACheck M hB h lambdaUn tauA u (c • v) = c * formACheck M hB h lambdaUn tauA u v := by
  rw [formACheck_symm, formACheck_smul_left, formACheck_symm]

/-! ### 3. Macro-Patch Discrete Forms (`Section 6.2`, `eqs. (360)-(364)`) -/

/-- Macro-patch stabilized Method NC viscous form
`\mathcal{A}^{\mathrm{macro}}(\mathbf{u}_h, \mathbf{v}_h) := a(\mathbf{u}_h, \mathbf{v}_h) +
s_a^{\mathrm{macro}}(\mathbf{u}_h, \mathbf{v}_h)` (`Section 6.2`, `eq. (360)`). -/
noncomputable def macroPatchCalA (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  formA M hB h mu lambdaU lambdaT u v + macroPatchStabA M part h tauA (-1) u v

lemma macroPatchCalA_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v =
      formA M hB h mu lambdaU lambdaT u v + macroPatchStabA M part h tauA (-1) u v := by
  rw [macroPatchCalA]

@[simp] lemma macroPatchCalA_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA 0 v = 0 := by
  rw [macroPatchCalA_def, formA_zero_left, macroPatchStabA_zero_left, add_zero]

@[simp] lemma macroPatchCalA_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA u 0 = 0 := by
  rw [macroPatchCalA_def, formA_zero_right, macroPatchStabA_zero_right, add_zero]

lemma macroPatchCalA_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u₁ u₂ v : VelocitySpace M k fam) :
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA (u₁ + u₂) v =
      macroPatchCalA M hB part h mu lambdaU lambdaT tauA u₁ v +
      macroPatchCalA M hB part h mu lambdaU lambdaT tauA u₂ v := by
  rw [macroPatchCalA_def, macroPatchCalA_def, macroPatchCalA_def,
    formA_add_left, macroPatchStabA_add_left]; ring

lemma macroPatchCalA_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v₁ v₂ : VelocitySpace M k fam) :
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA u (v₁ + v₂) =
      macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v₁ +
      macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v₂ := by
  rw [macroPatchCalA_def, macroPatchCalA_def, macroPatchCalA_def,
    formA_add_right, macroPatchStabA_add_right]; ring

lemma macroPatchCalA_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA (c • u) v =
      c * macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v := by
  rw [macroPatchCalA_def, macroPatchCalA_def, formA_smul_left, macroPatchStabA_smul_left]; ring

lemma macroPatchCalA_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchCalA M hB part h mu lambdaU lambdaT tauA u (c • v) =
      c * macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v := by
  rw [macroPatchCalA_def, macroPatchCalA_def, formA_smul_right, macroPatchStabA_smul_right]; ring

/-- Macro-patch stabilized Method NC viscous form with split tangential/normal boundary penalty
weights `\lambda_{u_t}`, `\lambda_{u_n}` (`Section 6.2` & `NumericalExample.tex:408`). -/
noncomputable def macroPatchCalASplit (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaUt lambdaUn lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  formASplit M hB h mu lambdaUt lambdaUn lambdaT u v + macroPatchStabA M part h tauA (-1) u v

lemma macroPatchCalASplit_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaUt lambdaUn lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchCalASplit M hB part h mu lambdaUt lambdaUn lambdaT tauA u v =
      formASplit M hB h mu lambdaUt lambdaUn lambdaT u v +
      macroPatchStabA M part h tauA (-1) u v := by
  rw [macroPatchCalASplit]

theorem macroPatchCalASplit_eq_macroPatchCalA (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h mu lambdaU lambdaT tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchCalASplit M hB part h mu lambdaU lambdaU lambdaT tauA u v =
      macroPatchCalA M hB part h mu lambdaU lambdaT tauA u v := by
  rw [macroPatchCalASplit_def, macroPatchCalA_def, formASplit_eq_formA]

/-- Macro-patch stabilized pressure-velocity form `\mathcal{B}^{\mathrm{macro}}(\mathbf{v}_h,
p_h) := b(\mathbf{v}_h, p_h) + s_b^{\mathrm{macro}}(\mathbf{v}_h, p_h)` (`Section 6.2`,
`eq. (361)`). -/
noncomputable def macroPatchCalB (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    (p : BrokenPolySpace M (pressureDegree fam k)) : ℝ :=
  formB M hB v p + macroPatchStabB M part tauB v p

lemma macroPatchCalB_def (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam)
    (p : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB M hB part tauB v p = formB M hB v p + macroPatchStabB M part tauB v p := by
  rw [macroPatchCalB]

@[simp] lemma macroPatchCalB_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (p : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB M hB part tauB (0 : VelocitySpace M k fam) p = 0 := by
  rw [macroPatchCalB_def, formB_zero_left, macroPatchStabB_zero_left, add_zero]

@[simp] lemma macroPatchCalB_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) :
    macroPatchCalB M hB part tauB v 0 = 0 := by
  rw [macroPatchCalB_def, formB_zero_right, macroPatchStabB_zero_right, add_zero]

lemma macroPatchCalB_add_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (v₁ v₂ : VelocitySpace M k fam) (p : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB M hB part tauB (v₁ + v₂) p =
      macroPatchCalB M hB part tauB v₁ p + macroPatchCalB M hB part tauB v₂ p := by
  rw [macroPatchCalB_def, macroPatchCalB_def, macroPatchCalB_def,
    formB_add_left, macroPatchStabB_add_left]; ring

lemma macroPatchCalB_add_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) (p₁ p₂ : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB M hB part tauB v (p₁ + p₂) =
      macroPatchCalB M hB part tauB v p₁ + macroPatchCalB M hB part tauB v p₂ := by
  rw [macroPatchCalB_def, macroPatchCalB_def, macroPatchCalB_def,
    formB_add_right, macroPatchStabB_add_right]; ring

lemma macroPatchCalB_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB c : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) (p : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB M hB part tauB (c • v) p = c * macroPatchCalB M hB part tauB v p := by
  rw [macroPatchCalB_def, macroPatchCalB_def, formB_smul_left, macroPatchStabB_smul_left]; ring

lemma macroPatchCalB_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2} {bdryNormal : Vec2 → Vec2}
    (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (tauB c : ℝ) {k : ℕ} {fam : HDivFamily}
    (v : VelocitySpace M k fam) (p : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB M hB part tauB v (c • p) = c * macroPatchCalB M hB part tauB v p := by
  rw [macroPatchCalB_def, macroPatchCalB_def, formB_smul_right, macroPatchStabB_smul_right]; ring

/-- Macro-patch stabilized divergence form `\mathcal{B}_0^{\mathrm{macro}}(\mathbf{u}_h, q_h) :=
b_0(\mathbf{u}_h, q_h) + s_b^{\mathrm{macro}}(\mathbf{u}_h, q_h)` (`Section 6.2`, `eq. (361)`). -/
noncomputable def macroPatchCalB0 (M : CutMesh2D)
    (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) : ℝ :=
  formB0 M u q + macroPatchStabB M part tauB u q

lemma macroPatchCalB0_def (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB0 M part tauB u q = formB0 M u q + macroPatchStabB M part tauB u q := by
  rw [macroPatchCalB0]

@[simp] lemma macroPatchCalB0_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) {k : ℕ} {fam : HDivFamily} (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB0 M part tauB (0 : VelocitySpace M k fam) q = 0 := by
  rw [macroPatchCalB0_def, formB0_zero_left, macroPatchStabB_zero_left, add_zero]

@[simp] lemma macroPatchCalB0_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauB : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    macroPatchCalB0 M part tauB u 0 = 0 := by
  rw [macroPatchCalB0_def, formB0_zero_right, macroPatchStabB_zero_right, add_zero]

lemma macroPatchCalB0_add_left (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u₁ u₂ : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB0 M part tauB (u₁ + u₂) q =
      macroPatchCalB0 M part tauB u₁ q + macroPatchCalB0 M part tauB u₂ q := by
  rw [macroPatchCalB0_def, macroPatchCalB0_def, macroPatchCalB0_def,
    formB0_add_left, macroPatchStabB_add_left]; ring

lemma macroPatchCalB0_add_right (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q₁ q₂ : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB0 M part tauB u (q₁ + q₂) =
      macroPatchCalB0 M part tauB u q₁ + macroPatchCalB0 M part tauB u q₂ := by
  rw [macroPatchCalB0_def, macroPatchCalB0_def, macroPatchCalB0_def,
    formB0_add_right, macroPatchStabB_add_right]; ring

lemma macroPatchCalB0_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB0 M part tauB (c • u) q = c * macroPatchCalB0 M part tauB u q := by
  rw [macroPatchCalB0_def, macroPatchCalB0_def, formB0_smul_left, macroPatchStabB_smul_left]; ring

lemma macroPatchCalB0_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam)
    (q : BrokenPolySpace M (pressureDegree fam k)) :
    macroPatchCalB0 M part tauB u (c • q) = c * macroPatchCalB0 M part tauB u q := by
  rw [macroPatchCalB0_def, macroPatchCalB0_def, formB0_smul_right, macroPatchStabB_smul_right]; ring

lemma macroPatchCalB0_const_right (M : CutMesh2D) (part : MacroElementPartition2D M) (tauB : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) (c : ℝ) :
    macroPatchCalB0 M part tauB u (brokenConstPoly M (pressureDegree fam k) c) =
      c * brokenOmegaIntegral (discreteDiv u) := by
  rw [macroPatchCalB0_def, macroPatchStabB_const_right, add_zero, formB0_def,
    brokenOmegaIntegral_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun T hT ↦ ?_
  rw [brokenConstPoly_apply_of_mem c hT]
  have heq : (fun x ↦ evalPoly2 ((discreteDiv u).1 T) x * evalPoly2 (MvPolynomial.C c) x) =
      fun x ↦ c * evalPoly2 ((discreteDiv u).1 T) x := by ext x; simp [mul_comm]
  rw [heq, integral_const_mul]

/-- Macro-patch stabilized Method C vorticity mass form `m^{\mathrm{macro}}(\omega_h, \phi_h) :=
(\mu^{-1}\omega_h, \phi_h)_\Omega + s_m^{\mathrm{macro}}(\omega_h, \phi_h)` (`eq. (363)`). -/
noncomputable def macroPatchFormM (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM : ℝ) {k : ℕ} (w phi : VorticitySpace M k) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega, mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) +
  macroPatchStabM M part tauM w phi

lemma macroPatchFormM_def (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchFormM M part mu tauM w phi =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          mu⁻¹ * evalPoly2 (w.1 T) x * evalPoly2 (phi.1 T) x) +
      macroPatchStabM M part tauM w phi := by
  rw [macroPatchFormM]

lemma macroPatchFormM_symm (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchFormM M part mu tauM w phi = macroPatchFormM M part mu tauM phi w := by
  change bulkScalarWeighted M mu w.1 phi.1 + macroPatchStabM M part tauM w phi =
    bulkScalarWeighted M mu phi.1 w.1 + macroPatchStabM M part tauM phi w
  rw [bulkScalarWeighted_symm, macroPatchStabM_symm]

@[simp] lemma macroPatchFormM_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM : ℝ) {k : ℕ} (phi : VorticitySpace M k) :
    macroPatchFormM M part mu tauM 0 phi = 0 := by
  rw [macroPatchFormM_def, macroPatchStabM_zero_left]
  simp [vorticitySpace_zero_apply]

@[simp] lemma macroPatchFormM_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM : ℝ) {k : ℕ} (w : VorticitySpace M k) :
    macroPatchFormM M part mu tauM w 0 = 0 := by
  rw [macroPatchFormM_symm, macroPatchFormM_zero_left]

lemma macroPatchFormM_add_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM : ℝ) {k : ℕ} (w₁ w₂ phi : VorticitySpace M k) :
    macroPatchFormM M part mu tauM (w₁ + w₂) phi =
      macroPatchFormM M part mu tauM w₁ phi + macroPatchFormM M part mu tauM w₂ phi := by
  change bulkScalarWeighted M mu (w₁ + w₂).1 phi.1 + macroPatchStabM M part tauM (w₁ + w₂) phi =
    (bulkScalarWeighted M mu w₁.1 phi.1 + macroPatchStabM M part tauM w₁ phi) +
    (bulkScalarWeighted M mu w₂.1 phi.1 + macroPatchStabM M part tauM w₂ phi)
  have hw : (w₁ + w₂).1 = w₁.1 + w₂.1 := rfl
  rw [hw, bulkScalarWeighted_add_left, macroPatchStabM_add_left]; ring

lemma macroPatchFormM_add_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM : ℝ) {k : ℕ} (w phi₁ phi₂ : VorticitySpace M k) :
    macroPatchFormM M part mu tauM w (phi₁ + phi₂) =
      macroPatchFormM M part mu tauM w phi₁ + macroPatchFormM M part mu tauM w phi₂ := by
  rw [macroPatchFormM_symm, macroPatchFormM_add_left,
    macroPatchFormM_symm M part mu tauM phi₁ w, macroPatchFormM_symm M part mu tauM phi₂ w]

lemma macroPatchFormM_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM c : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchFormM M part mu tauM (c • w) phi = c * macroPatchFormM M part mu tauM w phi := by
  change bulkScalarWeighted M mu (c • w).1 phi.1 + macroPatchStabM M part tauM (c • w) phi =
    c * (bulkScalarWeighted M mu w.1 phi.1 + macroPatchStabM M part tauM w phi)
  have hw : (c • w).1 = c • w.1 := rfl
  rw [hw, bulkScalarWeighted_smul_left, macroPatchStabM_smul_left]; ring

lemma macroPatchFormM_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (mu tauM c : ℝ) {k : ℕ} (w phi : VorticitySpace M k) :
    macroPatchFormM M part mu tauM w (c • phi) = c * macroPatchFormM M part mu tauM w phi := by
  rw [macroPatchFormM_symm, macroPatchFormM_smul_left, macroPatchFormM_symm]

/-- Macro-patch stabilized Method C curl coupling form `c^{\mathrm{macro}}(\phi_h, \mathbf{u}_h)
:= (\mathrm{curl}\,\phi_h, \mathbf{u}_h)_\Omega + s_c^{\mathrm{macro}}(\phi_h, \mathbf{u}_h)`
(`eq. (362)`). -/
noncomputable def macroPatchFormC (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.activeElems,
    ∫ x in T.closedInterior ∩ M.omega,
      ⟪evalVecPoly2 ((discreteCurl (fam := fam) phi).1 T) x, evalVecPoly2 (u.1 T) x⟫_ℝ) +
  macroPatchStabC M part tauC phi u

lemma macroPatchFormC_def (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    macroPatchFormC M part tauC phi u =
      (∑ T ∈ M.activeElems,
        ∫ x in T.closedInterior ∩ M.omega,
          ⟪evalVecPoly2 ((discreteCurl (fam := fam) phi).1 T) x, evalVecPoly2 (u.1 T) x⟫_ℝ) +
      macroPatchStabC M part tauC phi u := by
  rw [macroPatchFormC]

@[simp] lemma macroPatchFormC_zero_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    macroPatchFormC M part tauC 0 u = 0 := by
  rw [macroPatchFormC_def, macroPatchStabC_zero_left, map_zero]
  simp [velocitySpace_zero_apply]

@[simp] lemma macroPatchFormC_zero_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily} (phi : VorticitySpace M k) :
    macroPatchFormC M part tauC phi (0 : VelocitySpace M k fam) = 0 := by
  rw [macroPatchFormC_def, macroPatchStabC_zero_right]
  simp [velocitySpace_zero_apply]

lemma macroPatchFormC_add_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi₁ phi₂ : VorticitySpace M k) (u : VelocitySpace M k fam) :
    macroPatchFormC M part tauC (phi₁ + phi₂) u =
      macroPatchFormC M part tauC phi₁ u + macroPatchFormC M part tauC phi₂ u := by
  change bulkVecInner M (discreteCurl (fam := fam) (phi₁ + phi₂)).1 u.1 +
      macroPatchStabC M part tauC (phi₁ + phi₂) u =
    (bulkVecInner M (discreteCurl (fam := fam) phi₁).1 u.1 + macroPatchStabC M part tauC phi₁ u) +
    (bulkVecInner M (discreteCurl (fam := fam) phi₂).1 u.1 + macroPatchStabC M part tauC phi₂ u)
  have hc : (discreteCurl (fam := fam) (phi₁ + phi₂)).1 =
      (discreteCurl (fam := fam) phi₁).1 + (discreteCurl (fam := fam) phi₂).1 := by
    rw [map_add]; rfl
  rw [hc, bulkVecInner_add_left, macroPatchStabC_add_left]; ring

lemma macroPatchFormC_add_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u₁ u₂ : VelocitySpace M k fam) :
    macroPatchFormC M part tauC phi (u₁ + u₂) =
      macroPatchFormC M part tauC phi u₁ + macroPatchFormC M part tauC phi u₂ := by
  change bulkVecInner M (discreteCurl (fam := fam) phi).1 (u₁ + u₂).1 +
      macroPatchStabC M part tauC phi (u₁ + u₂) =
    (bulkVecInner M (discreteCurl (fam := fam) phi).1 u₁.1 + macroPatchStabC M part tauC phi u₁) +
    (bulkVecInner M (discreteCurl (fam := fam) phi).1 u₂.1 + macroPatchStabC M part tauC phi u₂)
  have hu : (u₁ + u₂).1 = u₁.1 + u₂.1 := rfl
  rw [hu, bulkVecInner_add_right, macroPatchStabC_add_right]; ring

lemma macroPatchFormC_smul_left (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC c : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    macroPatchFormC M part tauC (c • phi) u = c * macroPatchFormC M part tauC phi u := by
  change bulkVecInner M (discreteCurl (fam := fam) (c • phi)).1 u.1 +
      macroPatchStabC M part tauC (c • phi) u =
    c * (bulkVecInner M (discreteCurl (fam := fam) phi).1 u.1 + macroPatchStabC M part tauC phi u)
  have hc : (discreteCurl (fam := fam) (c • phi)).1 = c • (discreteCurl (fam := fam) phi).1 := by
    rw [map_smul]; rfl
  rw [hc, bulkVecInner_smul_left, macroPatchStabC_smul_left]; ring

lemma macroPatchFormC_smul_right (M : CutMesh2D) (part : MacroElementPartition2D M)
    (tauC c : ℝ) {k : ℕ} {fam : HDivFamily}
    (phi : VorticitySpace M k) (u : VelocitySpace M k fam) :
    macroPatchFormC M part tauC phi (c • u) = c * macroPatchFormC M part tauC phi u := by
  change bulkVecInner M (discreteCurl (fam := fam) phi).1 (c • u).1 +
      macroPatchStabC M part tauC phi (c • u) =
    c * (bulkVecInner M (discreteCurl (fam := fam) phi).1 u.1 + macroPatchStabC M part tauC phi u)
  have hu : (c • u).1 = c • u.1 := rfl
  rw [hu, bulkVecInner_smul_right, macroPatchStabC_smul_right]; ring

/-- Macro-patch stabilized Method C1 normal-velocity penalty form
`\check{a}^{\mathrm{macro}}(\mathbf{u}_h, \mathbf{v}_h)` (`eqs. (112), (360)`). -/
noncomputable def macroPatchFormACheck (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (_hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) : ℝ :=
  (∑ T ∈ M.cutElems,
    bdryCellInner bdryOmega T
      (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ)
      (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) +
  macroPatchStabA M part h tauA 1 u v

lemma macroPatchFormACheck_def (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA u v =
      (∑ T ∈ M.cutElems,
        bdryCellInner bdryOmega T
          (fun x ↦ lambdaUn * h⁻¹ * ⟪evalVecPoly2 (u.1 T) x, bdryNormal x⟫_ℝ)
          (fun x ↦ ⟪evalVecPoly2 (v.1 T) x, bdryNormal x⟫_ℝ)) +
      macroPatchStabA M part h tauA 1 u v := by
  rw [macroPatchFormACheck]

lemma macroPatchFormACheck_symm (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA u v =
      macroPatchFormACheck M hB part h lambdaUn tauA v u := by
  change bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u.1 v.1 +
      macroPatchStabA M part h tauA 1 u v =
    bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn v.1 u.1 +
      macroPatchStabA M part h tauA 1 v u
  rw [bdryNormalPenalty_symm, macroPatchStabA_symm]

@[simp] lemma macroPatchFormACheck_zero_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (v : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA 0 v = 0 := by
  have hf0 : (fun _ : Vec2 ↦ (0 : ℝ)) = 0 := rfl
  rw [macroPatchFormACheck_def, macroPatchStabA_zero_left]
  simp [velocitySpace_zero_apply, hf0]

@[simp] lemma macroPatchFormACheck_zero_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA u 0 = 0 := by
  rw [macroPatchFormACheck_symm, macroPatchFormACheck_zero_left]

lemma macroPatchFormACheck_add_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u₁ u₂ v : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA (u₁ + u₂) v =
      macroPatchFormACheck M hB part h lambdaUn tauA u₁ v +
      macroPatchFormACheck M hB part h lambdaUn tauA u₂ v := by
  change bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn (u₁ + u₂).1 v.1 +
      macroPatchStabA M part h tauA 1 (u₁ + u₂) v =
    (bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u₁.1 v.1 +
      macroPatchStabA M part h tauA 1 u₁ v) +
    (bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u₂.1 v.1 +
      macroPatchStabA M part h tauA 1 u₂ v)
  have hu : (u₁ + u₂).1 = u₁.1 + u₂.1 := rfl
  rw [hu, bdryNormalPenalty_add_left M hB, macroPatchStabA_add_left]; ring

lemma macroPatchFormACheck_add_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v₁ v₂ : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA u (v₁ + v₂) =
      macroPatchFormACheck M hB part h lambdaUn tauA u v₁ +
      macroPatchFormACheck M hB part h lambdaUn tauA u v₂ := by
  rw [macroPatchFormACheck_symm, macroPatchFormACheck_add_left,
    macroPatchFormACheck_symm M hB part h lambdaUn tauA v₁ u,
    macroPatchFormACheck_symm M hB part h lambdaUn tauA v₂ u]

lemma macroPatchFormACheck_smul_left (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA (c • u) v =
      c * macroPatchFormACheck M hB part h lambdaUn tauA u v := by
  change bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn (c • u).1 v.1 +
      macroPatchStabA M part h tauA 1 (c • u) v =
    c * (bdryNormalPenalty M bdryOmega bdryNormal h lambdaUn u.1 v.1 +
      macroPatchStabA M part h tauA 1 u v)
  have hu : (c • u).1 = c • u.1 := rfl
  rw [hu, bdryNormalPenalty_smul_left, macroPatchStabA_smul_left]; ring

lemma macroPatchFormACheck_smul_right (M : CutMesh2D) {bdryOmega : Set Vec2}
    {bdryNormal : Vec2 → Vec2} (hB : IsAdmissibleCutBoundary M bdryOmega bdryNormal)
    (part : MacroElementPartition2D M) (h lambdaUn tauA c : ℝ)
    {k : ℕ} {fam : HDivFamily} (u v : VelocitySpace M k fam) :
    macroPatchFormACheck M hB part h lambdaUn tauA u (c • v) =
      c * macroPatchFormACheck M hB part h lambdaUn tauA u v := by
  rw [macroPatchFormACheck_symm, macroPatchFormACheck_smul_left, macroPatchFormACheck_symm]

end Papers.arxiv_2304_14230
