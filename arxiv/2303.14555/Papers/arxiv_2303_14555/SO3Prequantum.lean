module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Chern, Sadashige Ishida, "Area
   formula for spherical polygons via prequantization", arXiv:2303.14555,
   https://arxiv.org/abs/2303.14555, DOI: https://doi.org/10.1137/23m1565255. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Lie.SpecialOrthogonalGroup
public import PaperLib.Geometry.Lie.SpinorCover
public import Mathlib.Basic.Real.Sign
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2303_14555.Dihedral
public import Papers.arxiv_2303_14555.PrequantumBundle
public import TauCeti.Geometry.Symplectic.Manifold.Sphere

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic

/-!
# The $\mathrm{SO}(3)$ Prequantum Bundle and Classical Exterior-Angle Integral

This file formalizes the three-dimensional rotation group
$\mathrm{SO}(3) = \mathrm{Matrix.specialOrthogonalGroup\,(Fin\,3)\,\mathbb{R}}$ as a prequantum
circle bundle over the unit two-sphere $(\mathbb{S}^2, \sigma)$, its compatibility with the
quaternionic Hopf double cover $\pi_1 \colon \mathbb{S}^3 \to \mathrm{SO}(3)$ and the unit tangent
bundle $\mathrm{UT}(\mathbb{S}^2)$, and the derivation of the classical exterior-angle sum from the
line integral of the connection $1$-form $\eta$ along the Darboux geodesic frame lift of a
spherical polygon, under standard Lean axioms.

## Main declarations

- **Bundle projection $\pi_2 \colon \mathrm{SO}(3) \to \mathbb{S}^2$ and covering bridges**:
  `Papers.arxiv_2303_14555.so3Proj`, `Papers.arxiv_2303_14555.coe_so3Proj`,
  `Papers.arxiv_2303_14555.contMDiff_so3Proj`,
  `Papers.arxiv_2303_14555.hopfMap_eq_so3Proj_comp_sphereToSO3`,
  `Papers.arxiv_2303_14555.so3Proj_stiefelTwoDiffeomorphSpecialOrthogonalGroup`.
- **Principal `Circle` action on $\mathrm{SO}(3)$**:
  `Papers.arxiv_2303_14555.so3CircleEmbed`, `Papers.arxiv_2303_14555.contMDiff_so3CircleEmbed`,
  `Papers.arxiv_2303_14555.sphereToSO3_quatOfCircle_exp_div_two`,
  `Papers.arxiv_2303_14555.so3CircleAction`,
  `Papers.arxiv_2303_14555.isSmoothPrincipalCircleBundle_so3Proj`.
- **Connection $1$-form $\eta$ and $\mathrm{SO}(3)$ prequantum bundle**:
  `Papers.arxiv_2303_14555.so3OneForm`, `Papers.arxiv_2303_14555.so3OneForm_apply`,
  `Papers.arxiv_2303_14555.so3OneForm_apply_of_mvfderiv_eq_mul_so3Hat`,
  `Papers.arxiv_2303_14555.so3OneForm_mpullback_sphereToSO3_apply`,
  `Papers.arxiv_2303_14555.isCircleConnectionOneForm_neg_so3OneForm`,
  `Papers.arxiv_2303_14555.mextDeriv_so3OneForm`,
  `Papers.arxiv_2303_14555.isPrequantumBundle_so3`.
- **Exterior angle, Darboux geodesic frame lift, and classical polygon integral**:
  `Papers.arxiv_2303_14555.unitCross`, `Papers.arxiv_2303_14555.exteriorAngle`,
  `Papers.arxiv_2303_14555.geodesicSO3Frame`,
  `Papers.arxiv_2303_14555.coe_geodesicSO3Frame`,
  `Papers.arxiv_2303_14555.geodesicSO3Frame_coe_mul_rotZ`,
  `Papers.arxiv_2303_14555.geodesicSO3Frame_col_two`,
  `Papers.arxiv_2303_14555.so3_eq_of_col_zero_eq_of_col_two_eq`,
  `Papers.arxiv_2303_14555.contMDiff_geodesicSO3Frame`,
  `Papers.arxiv_2303_14555.isHorizontalCurve_geodesicSO3Frame`,
  `Papers.arxiv_2303_14555.geodesicSO3Frame_corner_transition`,
  `Papers.arxiv_2303_14555.pathIntegral_so3OneForm_corner`,
  `Papers.arxiv_2303_14555.sum_pathIntegral_so3OneForm_eq_neg_sum_exteriorAngle`,
  `Papers.arxiv_2303_14555.octant_sum_pathIntegral_so3OneForm`.

## Source correspondence

- Exterior angle formula (`\label{eq:exterior_angle1}`, `main.tex:118–126`):
  `Papers.arxiv_2303_14555.unitCross`, `Papers.arxiv_2303_14555.exteriorAngle`.
- Projection $\pi_2$, connection $1$-form $\eta$, and $\mathrm{SO}(3)$ prequantum bundle
  (`\label{sec:derivation_classical_formula}`, `main.tex:799–858, 1299–1322`):
  `Papers.arxiv_2303_14555.so3Proj`, `Papers.arxiv_2303_14555.so3CircleEmbed`,
  `Papers.arxiv_2303_14555.so3CircleAction`,
  `Papers.arxiv_2303_14555.isSmoothPrincipalCircleBundle_so3Proj`,
  `Papers.arxiv_2303_14555.so3OneForm`,
  `Papers.arxiv_2303_14555.isCircleConnectionOneForm_neg_so3OneForm`,
  `Papers.arxiv_2303_14555.mextDeriv_so3OneForm`,
  `Papers.arxiv_2303_14555.isPrequantumBundle_so3`.
- Darboux geodesic frame lift and classical exterior-angle integral
  (`\label{eq:classical_from_SO3}`, `main.tex:907–924`):
  `Papers.arxiv_2303_14555.geodesicSO3Frame`,
  `Papers.arxiv_2303_14555.isHorizontalCurve_geodesicSO3Frame`,
  `Papers.arxiv_2303_14555.geodesicSO3Frame_corner_transition`,
  `Papers.arxiv_2303_14555.pathIntegral_so3OneForm_corner`,
  `Papers.arxiv_2303_14555.sum_pathIntegral_so3OneForm_eq_neg_sum_exteriorAngle`,
  `Papers.arxiv_2303_14555.octant_sum_pathIntegral_so3OneForm`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2303_14555

open Metric Module Quaternion Set TauCeti TopologicalSpace WithLp
open scoped ContDiff InnerProductSpace Manifold Matrix
  Matrix.SpecialOrthogonalGroup.SO3Manifold Topology

local notation "S²" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1
local notation "S³" => Metric.sphere (0 : ℍ[ℝ]) 1
local notation "SO3" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

attribute [local instance] Quaternion.fact_finrank_real_eq_three_add_one

private local instance instFactFinrankRealComplex : Fact (Module.finrank ℝ ℂ = 1 + 1) :=
  finrank_real_complex_fact'

private local instance instFactFinrankEuclideanThree :
    Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### 1. Projection `π₂ : SO(3) → S²` and Hopf / Stiefel bridges -/

open scoped Matrix.Norms.Elementwise in
private lemma contDiff_coe_specialOrthogonalChart_symm_three (P : SO3) {r : ℕ∞ω} :
    ContDiff ℝ r (fun u : EuclideanSpace ℝ (Fin 3) ↦
      (((Matrix.specialOrthogonalChart P).symm u : SO3) : Matrix (Fin 3) (Fin 3) ℝ)) := by
  let ιCLM : EuclideanSpace ℝ (Fin 3) →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
    ((skewAdjoint.submodule ℝ (Matrix (Fin 3) (Fin 3) ℝ)).subtype.comp
      (Matrix.skewAdjointEuclideanLinearEquiv (Fin 3)).symm.toLinearMap).toContinuousLinearMap
  have hcay : ContDiff ℝ r (fun u ↦ Matrix.orthCayley (ιCLM u)) := by
    rw [← contDiffOn_univ]
    exact (Matrix.contDiffOn_orthCayley (r := r)).comp ιCLM.contDiff.contDiffOn
      fun u _ ↦ ((Matrix.skewAdjointEuclideanLinearEquiv (Fin 3)).symm u).2
  refine contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ ?_
  change ContDiff ℝ r (fun u ↦ (P.1 * Matrix.orthCayley (ιCLM u)) i j)
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun m _ ↦ contDiff_const.mul
    (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp
      (contDiff_apply ℝ (fun _ : Fin 3 ↦ Fin 3 → ℝ) m)).comp hcay)

private local instance instIsManifoldOmegaSO3 : IsManifold (𝓡 3) ω SO3 := by
  open scoped Matrix.Norms.Elementwise in
  refine isManifold_of_contDiffOn (𝓡 3) ω SO3 ?_
  rintro _ _ ⟨P, rfl⟩ ⟨P', rfl⟩
  have hsym := contDiff_coe_specialOrthogonalChart_symm_three P (r := ω)
  have hF : ContDiff ℝ ω (fun u : EuclideanSpace ℝ (Fin 3) ↦
      (P'⁻¹ : SO3).1 *
        (((Matrix.specialOrthogonalChart P).symm u : SO3) : Matrix (Fin 3) (Fin 3) ℝ)) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      simp only [Matrix.mul_apply]
      exact ContDiff.sum fun m _ ↦ contDiff_const.mul
        (((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp
          (contDiff_apply ℝ (fun _ : Fin 3 ↦ Fin 3 → ℝ) m)).comp hsym)
  let projCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((Matrix.skewAdjointEuclideanLinearEquiv (Fin 3)).toLinearMap.comp
      (skewAdjointPart ℝ)).toContinuousLinearMap
  have hG : ContDiffOn ℝ ω (fun X ↦ projCLM (Matrix.orthCayleyInv X))
      {X : Matrix (Fin 3) (Fin 3) ℝ | (1 + X).det ≠ 0} :=
    projCLM.contDiff.comp_contDiffOn Matrix.contDiffOn_orthCayleyInv
  refine (hG.comp hF.contDiffOn ?_).congr fun _ _ ↦ rfl
  intro u hu
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hu.1.2).ne_zero

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
private lemma contMDiff_subtypeVal_all {k : ℕ∞ω} :
    ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) k
      (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) := by
  let _ : IsManifold (𝓡 3) k SO3 := IsManifold.of_le le_top
  exact contMDiff_iff.mpr ⟨continuous_subtype_val,
    fun P _ ↦ (contDiff_coe_specialOrthogonalChart_symm_three P (r := k)).contDiffOn⟩

private lemma first_col_mem_sphere (P : SO3) :
    toLp 2 (P.1.col 0) ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
  have hcol := Matrix.col_dotProduct_col_of_mem_orthogonalGroup
    (Matrix.mem_specialOrthogonalGroup_iff.mp P.2).1 0 0
  rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  rw [dotProduct, Fin.sum_univ_three] at hcol
  simp only [Matrix.col_apply, Matrix.one_apply_eq, Real.norm_eq_abs, sq_abs] at hcol ⊢
  rw [show P.1 0 0 ^ 2 + P.1 1 0 ^ 2 + P.1 2 0 ^ 2 = 1 by linarith, Real.sqrt_one]

/-- First-column bundle projection `π₂ : SO(3) → S²` sending a rotation matrix `P` to its first
column vector. -/
def so3Proj (P : SO3) : S² :=
  ⟨toLp 2 (P.1.col 0), first_col_mem_sphere P⟩

@[simp, grind =]
theorem coe_so3Proj (P : SO3) : (so3Proj P).1 = toLp 2 (P.1.col 0) := by rfl

@[simp, grind =]
theorem so3Proj_one : so3Proj 1 = sphereI := by
  apply Subtype.ext; ext i; fin_cases i <;> simp [coe_sphereI]

open scoped Matrix.Norms.Elementwise in
private noncomputable def matColCLM (j : Fin 3) :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ toLp 2 (M.col j)
      map_add' := fun M N ↦ by ext i; simp
      map_smul' := fun c M ↦ by ext i; simp }

/-- Smoothness (`C^k` for every `k : ℕ∞ω`) of the bundle projection `so3Proj : SO(3) → S²`. -/
theorem contMDiff_so3Proj {k : ℕ∞ω} : ContMDiff (𝓡 3) (𝓡 2) k so3Proj := by
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  let _ : IsManifold (𝓡 3) k SO3 := IsManifold.of_le le_top
  exact ((matColCLM 0).contMDiff.comp contMDiff_subtypeVal_all).codRestrict_sphere
    first_col_mem_sphere

@[simp, grind =]
theorem so3Proj_sphereToSO3 (q : S³) : so3Proj (Quaternion.sphereToSO3 q) = hopfMap q := by
  apply Subtype.ext
  rw [coe_so3Proj, coe_hopfMap, imQuatToVec_apply, Quaternion.sphereToSO3_def]
  ext i; fin_cases i <;> rfl

/-- Factorization `π = π₂ ∘ π₁` of the Hopf map through `Quaternion.sphereToSO3` and `so3Proj`. -/
theorem hopfMap_eq_so3Proj_comp_sphereToSO3 : hopfMap = so3Proj ∘ Quaternion.sphereToSO3 :=
  funext fun q ↦ (so3Proj_sphereToSO3 q).symm

/-- Compatibility of `so3Proj` with `UT(S²) ≃ₘ SO(3)` and `TauCeti.stiefelProj`. -/
@[simp, grind =]
theorem so3Proj_stiefelTwoDiffeomorphSpecialOrthogonalGroup
    (v : TauCeti.stiefel (EuclideanSpace ℝ (Fin 3)) 2) :
    so3Proj (Matrix.stiefelTwoDiffeomorphSpecialOrthogonalGroup v) =
      TauCeti.stiefelProj (EuclideanSpace ℝ (Fin 3)) 2 0 v := by
  apply Subtype.ext
  rw [coe_so3Proj, TauCeti.coe_stiefelProj,
    Matrix.coe_stiefelTwoDiffeomorphSpecialOrthogonalGroup_apply,
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero, toLp_ofLp]

/-! ### 2. Principal `Circle` action on `SO(3)` -/

private lemma so3CircleMatrix_mem (u : Circle) :
    Matrix.of ![![1, 0, 0], ![0, (u : ℂ).re, -(u : ℂ).im], ![0, (u : ℂ).im, (u : ℂ).re]] ∈
      SO3 := by
  have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff']
  refine ⟨by ext i j; rw [Matrix.mul_apply, Fin.sum_univ_three]; fin_cases i <;> fin_cases j <;>
    simp [Matrix.transpose_apply] <;> linarith, by rw [Matrix.det_fin_three]; simp; linarith⟩

/-- Embedding of `Circle` into `SO(3)` as planar rotations in the `(e₁, e₂)`-plane fixing `e₀`. -/
def so3CircleEmbed (u : Circle) : SO3 :=
  ⟨Matrix.of ![![1, 0, 0], ![0, (u : ℂ).re, -(u : ℂ).im], ![0, (u : ℂ).im, (u : ℂ).re]],
    so3CircleMatrix_mem u⟩

@[simp, grind =]
theorem coe_so3CircleEmbed (u : Circle) :
    (so3CircleEmbed u : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, (u : ℂ).re, -(u : ℂ).im], ![0, (u : ℂ).im, (u : ℂ).re]] := by
  rfl

@[simp, grind =]
theorem so3CircleEmbed_one : so3CircleEmbed 1 = 1 := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =]
theorem so3CircleEmbed_mul (u v : Circle) :
    so3CircleEmbed (u * v) = so3CircleEmbed u * so3CircleEmbed v := by
  apply Subtype.ext; ext i j
  rw [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

@[simp, grind =]
theorem so3CircleEmbed_inv (u : Circle) : so3CircleEmbed u⁻¹ = (so3CircleEmbed u)⁻¹ :=
  mul_left_cancel (by rw [← so3CircleEmbed_mul, mul_inv_cancel, so3CircleEmbed_one, mul_inv_cancel])

/-- Trigonometric matrix form of `so3CircleEmbed (Circle.exp θ)`. -/
theorem so3CircleEmbed_exp (θ : ℝ) :
    (so3CircleEmbed (Circle.exp θ) : Matrix (Fin 3) (Fin 3) ℝ) =
      Matrix.of ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- Injectivity of `so3CircleEmbed`. -/
theorem so3CircleEmbed_injective : Function.Injective so3CircleEmbed := fun u v h ↦
  Circle.ext (Complex.ext (by simpa using congrFun₂ (congrArg Subtype.val h) 1 1)
    (by simpa using congrFun₂ (congrArg Subtype.val h) 2 1))

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
private lemma contMDiff_so3_of_coe {EM HM M : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM} [TopologicalSpace M] [ChartedSpace HM M]
    {k : ℕ∞ω} [IsManifold IM k M] {f : M → SO3}
    (hf : ContMDiff IM 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) k
      (fun y ↦ (f y : Matrix (Fin 3) (Fin 3) ℝ))) :
    ContMDiff IM (𝓡 3) k f := by
  rw [contMDiff_iff_target]
  refine ⟨Topology.IsInducing.subtypeVal.continuous_iff.mpr hf.continuous, fun P x hx ↦ ?_⟩
  let projCLM : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    ((Matrix.skewAdjointEuclideanLinearEquiv (Fin 3)).toLinearMap.comp
      (skewAdjointPart ℝ)).toContinuousLinearMap
  have hopen : IsOpen {X : Matrix (Fin 3) (Fin 3) ℝ | (1 + (P⁻¹ : SO3).1 * X).det ≠ 0} :=
    isOpen_ne_fun (Continuous.matrix_det
      (continuous_const.add (continuous_const.mul continuous_id))) continuous_const
  have hmul_cd : ContDiff ℝ k (fun X : Matrix (Fin 3) (Fin 3) ℝ ↦ (P⁻¹ : SO3).1 * X) :=
    contDiff_pi.mpr fun i ↦ contDiff_pi.mpr fun j ↦ by
      simp only [Matrix.mul_apply]
      exact ContDiff.sum fun m _ ↦ contDiff_const.mul
        ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) j).comp
          (contDiff_apply ℝ (fun _ : Fin 3 ↦ Fin 3 → ℝ) m))
  have hGon : ContDiffOn ℝ k (fun X ↦ projCLM (Matrix.orthCayleyInv ((P⁻¹ : SO3).1 * X)))
      {X : Matrix (Fin 3) (Fin 3) ℝ | (1 + (P⁻¹ : SO3).1 * X).det ≠ 0} :=
    projCLM.contDiff.comp_contDiffOn
      (Matrix.contDiffOn_orthCayleyInv.comp hmul_cd.contDiffOn fun _ hX ↦ hX)
  have hsrc : IsUnit (1 + (P⁻¹ : SO3).1 * (f x).1) := by
    simpa [extChartAt_source, chartAt, ChartedSpace.chartAt] using hx
  exact (((hGon.contDiffAt (hopen.mem_nhds
    ((Matrix.isUnit_iff_isUnit_det _).mp hsrc).ne_zero)).contMDiffAt).comp x
      (hf x)).contMDiffWithinAt

/-- Smoothness (`C^k` for every `k : ℕ∞ω`) of `so3CircleEmbed : Circle → SO(3)`. -/
theorem contMDiff_so3CircleEmbed {k : ℕ∞ω} : ContMDiff (𝓡 1) (𝓡 3) k so3CircleEmbed := by
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  let _ : IsManifold (𝓡 1) k Circle := IsManifold.of_le le_top
  refine contMDiff_so3_of_coe (contMDiff_pi_module_iff.mpr fun i ↦
    contMDiff_pi_module_iff.mpr fun j ↦ ?_)
  have hcoe : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) k (fun u : Circle ↦ (u : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hre := Complex.reCLM.contMDiff.comp hcoe
  have him := Complex.imCLM.contMDiff.comp hcoe
  fin_cases i <;> fin_cases j <;>
    simp only [coe_so3CircleEmbed, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  all_goals first | exact contMDiff_const | exact hre | exact him | exact him.neg

/-- Compatibility of `Quaternion.sphereToSO3` with `quatOfCircle`. -/
@[simp, grind =]
theorem sphereToSO3_quatOfCircle (u : Circle) :
    Quaternion.sphereToSO3 (quatOfCircle u) = so3CircleEmbed (u ^ 2) := by
  have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  apply Subtype.ext; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Quaternion.sphereToSO3_def, coe_quatOfCircle_mk, sq] <;> linarith

/-- Half-angle spinor cover relation `π₁(e^{iθ/2}) = so3CircleEmbed(e^{iθ})`. -/
theorem sphereToSO3_quatOfCircle_exp_div_two (θ : ℝ) :
    Quaternion.sphereToSO3 (quatOfCircle (Circle.exp (θ / 2))) =
      so3CircleEmbed (Circle.exp θ) := by
  rw [sphereToSO3_quatOfCircle, sq, ← Circle.exp_add, add_halves]

/-- Principal `Circle` action on `SO(3)` acting on the right via `(u, P) ↦ P * so3CircleEmbed u`. -/
@[instance_reducible]
def so3CircleAction : MulAction Circle SO3 where
  smul u P := P * so3CircleEmbed u
  one_smul P := by change P * so3CircleEmbed 1 = P; rw [so3CircleEmbed_one, mul_one]
  mul_smul u v P := by
    change P * so3CircleEmbed (u * v) = P * so3CircleEmbed v * so3CircleEmbed u
    rw [mul_comm u v, so3CircleEmbed_mul, mul_assoc]

/-- Unfolding identity for `so3CircleAction.smul`. -/
theorem so3CircleAction_smul_def (u : Circle) (P : SO3) :
    so3CircleAction.smul u P = P * so3CircleEmbed u := by rfl

@[simp, grind =]
theorem so3Proj_smul (u : Circle) (P : SO3) :
    so3Proj (so3CircleAction.smul u P) = so3Proj P := by
  apply Subtype.ext
  rw [coe_so3Proj, coe_so3Proj, so3CircleAction_smul_def, Submonoid.coe_mul]
  ext i
  rw [ofLp_toLp, ofLp_toLp, Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i <;> simp

private lemma mem_sphere_of_so3Proj_eq_sphereI {R : SO3} (hR : so3Proj R = sphereI) :
    ((R.1 1 1 : ℂ) + (R.1 2 1 : ℂ) * Complex.I) ∈ sphere (0 : ℂ) 1 := by
  have hrr := congrFun₂ ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1) 0 0
  have hc00 : R.1 0 0 = 1 := by
    simpa [coe_sphereI] using congrFun (congrArg (fun p : S² ↦ ofLp p.1) hR) 0
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hrr
  simp only [Matrix.transpose_apply, Matrix.one_apply_eq, hc00] at hrr
  have hrow0 : R.1 0 1 = 0 := by nlinarith [sq_nonneg (R.1 0 1), sq_nonneg (R.1 0 2)]
  have hc11 := Matrix.col_dotProduct_col_of_mem_orthogonalGroup
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1 1 1
  rw [dotProduct, Fin.sum_univ_three] at hc11
  simp only [Matrix.col_apply, Matrix.one_apply_eq, hrow0] at hc11
  rw [mem_sphere_zero_iff_norm, Complex.norm_add_mul_I,
    show R.1 1 1 ^ 2 + R.1 2 1 ^ 2 = 1 by linarith, Real.sqrt_one]

private lemma eq_so3CircleEmbed_of_so3Proj_eq_sphereI {R : SO3} (hR : so3Proj R = sphereI) :
    R = so3CircleEmbed ⟨(R.1 1 1 : ℂ) + (R.1 2 1 : ℂ) * Complex.I,
      mem_sphere_of_so3Proj_eq_sphereI hR⟩ := by
  have hv := congrArg (fun p : S² ↦ ofLp p.1) hR
  have hc00 : R.1 0 0 = 1 := by simpa [coe_sphereI] using congrFun hv 0
  have hc10 : R.1 1 0 = 0 := by simpa [coe_sphereI] using congrFun hv 1
  have hc20 : R.1 2 0 = 0 := by simpa [coe_sphereI] using congrFun hv 2
  have hrr := congrFun₂ ((Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1) 0 0
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hrr
  simp only [Matrix.transpose_apply, Matrix.one_apply_eq, hc00] at hrr
  have hc01 : R.1 0 1 = 0 := by nlinarith [sq_nonneg (R.1 0 1), sq_nonneg (R.1 0 2)]
  have hc02 : R.1 0 2 = 0 := by nlinarith [sq_nonneg (R.1 0 1), sq_nonneg (R.1 0 2)]
  have horth := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).1
  have hcol1 := Matrix.col_dotProduct_col_of_mem_orthogonalGroup horth 1 1
  have hcol2 := Matrix.col_dotProduct_col_of_mem_orthogonalGroup horth 2 2
  rw [dotProduct, Fin.sum_univ_three] at hcol1 hcol2
  simp only [Matrix.col_apply, Matrix.one_apply_eq, hc01, hc02] at hcol1 hcol2
  have hdet : R.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp R.2).2
  rw [Matrix.det_fin_three] at hdet
  simp only [hc00, hc01, hc02] at hdet
  have h22 : R.1 2 2 = R.1 1 1 := by
    nlinarith [sq_nonneg (R.1 2 2 - R.1 1 1), sq_nonneg (R.1 1 2 + R.1 2 1)]
  have h12 : R.1 1 2 = -R.1 2 1 := by
    nlinarith [sq_nonneg (R.1 2 2 - R.1 1 1), sq_nonneg (R.1 1 2 + R.1 2 1)]
  let u : Circle := ⟨(R.1 1 1 : ℂ) + (R.1 2 1 : ℂ) * Complex.I,
    mem_sphere_of_so3Proj_eq_sphereI hR⟩
  have hmat : R.1 = (so3CircleEmbed u).1 := by
    rw [coe_so3CircleEmbed]; ext i j
    fin_cases i <;> fin_cases j <;> simp [u, hc00, hc01, hc02, hc10, hc20, h12, h22]
  exact Subtype.ext hmat

private lemma coe_inv_so3 (P : SO3) : (P⁻¹ : SO3).1 = P.1ᵀ := by
  change star P.1 = P.1ᵀ
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial]

private lemma so3Proj_inv_mul_eq_sphereI {P Q : SO3} (h : so3Proj Q = so3Proj P) :
    so3Proj (Q⁻¹ * P) = sphereI := by
  have hcol (j : Fin 3) : P.1 j 0 = Q.1 j 0 := by
    simpa [coe_so3Proj] using (congrFun (congrArg (fun p : S² ↦ ofLp p.1) h) j).symm
  have horth := Matrix.col_dotProduct_col_of_mem_orthogonalGroup
    (Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).1
  apply Subtype.ext; ext i
  rw [coe_so3Proj, coe_sphereI, ofLp_toLp, ofLp_toLp, Submonoid.coe_mul, coe_inv_so3,
    Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three]
  fin_cases i
  · have hi := horth 0 0; rw [dotProduct, Fin.sum_univ_three] at hi
    simp [hcol, Matrix.transpose_apply, Matrix.col_apply] at hi ⊢; linarith
  · have hi := horth 1 0; rw [dotProduct, Fin.sum_univ_three] at hi
    simp [hcol, Matrix.transpose_apply, Matrix.col_apply] at hi ⊢; linarith
  · have hi := horth 2 0; rw [dotProduct, Fin.sum_univ_three] at hi
    simp [hcol, Matrix.transpose_apply, Matrix.col_apply] at hi ⊢; linarith

private lemma isOpen_ne_neg (p₀ : S²) : IsOpen {y : S² | p₀ ≠ -y} := by
  convert isOpen_compl_singleton (x := -p₀) using 1
  ext y
  exact ⟨fun h (h' : y = -p₀) ↦ h (by rw [h', neg_neg]),
    fun (h : y ≠ -p₀) h' ↦ h (by rw [h', neg_neg])⟩

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
private lemma contMDiffOn_dihedralSO3Section (p₀ : S²) :
    ContMDiffOn (𝓡 2) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (fun y : S² ↦
        if hy : p₀ ≠ -y then (Quaternion.sphereToSO3 (dihedralSphere p₀ y hy)).1 else 1)
      {y : S² | p₀ ≠ -y} := by
  let UO : Opens S² := ⟨{y : S² | p₀ ≠ -y}, isOpen_ne_neg p₀⟩
  have hcoe : ContMDiff (𝓡 2) (𝓡 3) ∞ (fun y : UO ↦ (y.1 : EuclideanSpace ℝ (Fin 3))) :=
    (contMDiff_coe_sphere (n := 2)).comp contMDiff_subtype_val
  let denom : UO → ℝ := fun y ↦ 2 * (1 + ⟪p₀.1, y.1.1⟫_ℝ)
  have hdenom : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ denom :=
    contMDiff_const.mul (contMDiff_const.add ((innerSL ℝ p₀.1).contMDiff.comp hcoe))
  have hd_pos (y : UO) : 0 < denom y := mul_pos two_pos (one_add_inner_pos_of_ne_neg y.2)
  have hsqrt : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ (fun y : UO ↦ Real.sqrt (denom y)) := fun y ↦
    ((Real.contDiffAt_sqrt (hd_pos y).ne').contMDiffAt).comp y (hdenom y)
  let mulRightP0 : ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    (LinearMap.mulRight ℝ (vecToImQuat p₀.1)).toContinuousLinearMap
  let qRaw : UO → ℍ[ℝ] := fun y ↦
    (Real.sqrt (denom y))⁻¹ • (1 - mulRightP0 (vecToImQuat y.1.1))
  have hqRaw_eq (y : UO) : qRaw y = (dihedralSphere p₀ y.1 y.2).1 := by
    have hsc := (sqrt_two_mul_dihedralSphere y.2).symm
    change (Real.sqrt (denom y))⁻¹ • (1 - vecToImQuat y.1.1 * vecToImQuat p₀.1) = _
    rw [hsc, smul_smul, inv_mul_cancel₀ (Real.sqrt_pos.mpr (hd_pos y)).ne', one_smul]
  have hqRaw_mem (y : UO) : qRaw y ∈ sphere (0 : ℍ[ℝ]) 1 := by
    rw [hqRaw_eq y]; exact (dihedralSphere p₀ y.1 y.2).2
  have hqRaw_smooth : ContMDiff (𝓡 2) 𝓘(ℝ, ℍ[ℝ]) ∞ qRaw :=
    (hsqrt.inv₀ fun y ↦ (Real.sqrt_pos.mpr (hd_pos y)).ne').smul
      (contMDiff_const.sub (mulRightP0.contMDiff.comp
        (vecToImQuat.toContinuousLinearMap.contMDiff.comp hcoe)))
  let sUO : UO → Matrix (Fin 3) (Fin 3) ℝ := fun y ↦
    (Quaternion.sphereToSO3 (Set.codRestrict qRaw (sphere (0 : ℍ[ℝ]) 1) hqRaw_mem y)).1
  have hsUO : ContMDiff (𝓡 2) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ sUO :=
    (Matrix.contMDiff_subtypeVal (n := Fin 3) le_rfl).comp
      (Quaternion.contMDiff_sphereToSO3.comp (hqRaw_smooth.codRestrict_sphere hqRaw_mem))
  have hext : ContMDiffOn (𝓡 2) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (Subtype.val.extend sUO (fun _ ↦ 1)) {y : S² | p₀ ≠ -y} := fun y hy ↦
    (ContMDiffAt.extend_subtypeVal (x := (⟨y, hy⟩ : UO)) (hsUO ⟨y, hy⟩)
      (fun _ ↦ 1)).contMDiffWithinAt
  refine hext.congr fun y (hy : p₀ ≠ -y) ↦ ?_
  let uo : UO := ⟨y, hy⟩
  rw [Subtype.val_injective.extend_apply sUO (fun _ ↦ 1) uo]
  split_ifs
  exact congrArg (fun q : S³ ↦ (Quaternion.sphereToSO3 q).1) (Subtype.ext (hqRaw_eq uo).symm)

/-- `so3Proj : SO(3) → S²` is a smooth principal circle bundle under `so3CircleAction`. -/
theorem isSmoothPrincipalCircleBundle_so3Proj :
    IsSmoothPrincipalCircleBundle (𝓡 3) (𝓡 2) so3CircleAction so3Proj where
  contMDiff_proj := contMDiff_so3Proj
  contMDiff_smul := contMDiff_snd.mul (contMDiff_so3CircleEmbed.comp contMDiff_fst)
  proj_smul := so3Proj_smul
  fiber_iff P Q := by
    refine ⟨fun h ↦ ?_, fun ⟨u, hu⟩ ↦ hu ▸ (so3Proj_smul u P).symm⟩
    have hR := so3Proj_inv_mul_eq_sphereI h
    refine ⟨⟨((P⁻¹ * Q).1 1 1 : ℂ) + ((P⁻¹ * Q).1 2 1 : ℂ) * Complex.I,
      mem_sphere_of_so3Proj_eq_sphereI hR⟩, ?_⟩
    change P * so3CircleEmbed _ = Q
    rw [← eq_so3CircleEmbed_of_so3Proj_eq_sphereI hR, mul_inv_cancel_left]
  smul_eq_self u P h :=
    so3CircleEmbed_injective ((mul_left_cancel (h.trans (mul_one P).symm)).trans
      so3CircleEmbed_one.symm)
  exists_local_section x := by
    open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
    by_cases hx : sphereI ≠ -x
    · refine ⟨{y : S² | sphereI ≠ -y}, isOpen_ne_neg sphereI, hx,
        fun y ↦ if hy : sphereI ≠ -y then Quaternion.sphereToSO3 (dihedralSphere sphereI y hy)
          else 1, ?_, fun y (hy : sphereI ≠ -y) ↦ ?_⟩
      · exact (Matrix.contMDiffOn_specialOrthogonalGroup_iff (n := Fin 3) le_rfl).mpr
          ((contMDiffOn_dihedralSO3Section sphereI).congr fun y (hy : sphereI ≠ -y) ↦ by
            split_ifs; rfl)
      · dsimp only; split_ifs; rw [so3Proj_sphereToSO3]
        simpa using hopfMap_dihedralSphere_mul hy hopfMap_one
    · push Not at hx
      have hx' : -sphereI ≠ -x := by rw [← hx]; exact fun h ↦ self_ne_neg sphereI h.symm
      refine ⟨{y : S² | -sphereI ≠ -y}, isOpen_ne_neg (-sphereI), hx',
        fun y ↦ if hy : -sphereI ≠ -y then
          Quaternion.sphereToSO3 (dihedralSphere (-sphereI) y hy * quatJSphere) else 1,
        ?_, fun y (hy : -sphereI ≠ -y) ↦ ?_⟩
      · refine (Matrix.contMDiffOn_specialOrthogonalGroup_iff (n := Fin 3) le_rfl).mpr ?_
        let mulJ : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
          (LinearMap.mulRight ℝ (Quaternion.sphereToSO3 quatJSphere).1).toContinuousLinearMap
        refine (mulJ.contMDiff.comp_contMDiffOn
          (contMDiffOn_dihedralSO3Section (-sphereI))).congr fun y (hy : -sphereI ≠ -y) ↦ ?_
        dsimp only [Function.comp_def, mulJ]; split_ifs
        exact congrArg Subtype.val (Quaternion.sphereToSO3_mul
          (dihedralSphere (-sphereI) y hy) quatJSphere
          (dihedralSphere (-sphereI) y hy * quatJSphere).2)
      · dsimp only; split_ifs; rw [so3Proj_sphereToSO3]
        exact hopfMap_dihedralSphere_mul hy hopfMap_quatJSphere
  exists_divMap U hU s hs hπs := by
    open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
    let VO : Opens SO3 := ⟨so3Proj ⁻¹' U, hU.preimage (contMDiff_so3Proj (k := ∞)).continuous⟩
    let R : VO → SO3 := fun q ↦ (s (so3Proj q.1))⁻¹ * q.1
    have hR_mat : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞ (fun q : VO ↦ (R q).1) :=
      (Matrix.contMDiff_subtypeVal (n := Fin 3) le_rfl).comp
        ((hs.comp_contMDiff (contMDiff_so3Proj.comp contMDiff_subtype_val) fun q ↦ q.2).inv.mul
          contMDiff_subtype_val)
    let mulI : ℂ →L[ℝ] ℂ := (LinearMap.mulRight ℝ Complex.I).toContinuousLinearMap
    let z : VO → ℂ := fun q ↦
      Complex.ofRealCLM ((R q).1 1 1) + mulI (Complex.ofRealCLM ((R q).1 2 1))
    have hz_smooth : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ z :=
      (Complex.ofRealCLM.contMDiff.comp (((contDiff_apply ℝ _ (1 : Fin 3)).comp
          (contDiff_apply ℝ _ (1 : Fin 3))).contMDiff.comp hR_mat)).add
        (mulI.contMDiff.comp (Complex.ofRealCLM.contMDiff.comp
          (((contDiff_apply ℝ _ (1 : Fin 3)).comp
            (contDiff_apply ℝ _ (2 : Fin 3))).contMDiff.comp hR_mat)))
    have hR_proj (q : VO) : so3Proj (R q) = sphereI :=
      so3Proj_inv_mul_eq_sphereI (hπs (so3Proj q.1) q.2)
    have hz_mem (q : VO) : z q ∈ sphere (0 : ℂ) 1 := mem_sphere_of_so3Proj_eq_sphereI (hR_proj q)
    let divVO : VO → Circle := Set.codRestrict z (sphere (0 : ℂ) 1) hz_mem
    have hdivVO : ContMDiff (𝓡 3) (𝓡 1) ∞ divVO := hz_smooth.codRestrict_sphere hz_mem
    refine ⟨Subtype.val.extend divVO (fun _ ↦ 1), fun P hP ↦
      (ContMDiffAt.extend_subtypeVal (x := (⟨P, hP⟩ : VO)) (hdivVO ⟨P, hP⟩)
        (fun _ ↦ 1)).contMDiffWithinAt, fun P hP ↦ ?_⟩
    let q : VO := ⟨P, hP⟩
    rw [Subtype.val_injective.extend_apply divVO (fun _ ↦ 1) q,
      show divVO q = ⟨((R q).1 1 1 : ℂ) + ((R q).1 2 1 : ℂ) * Complex.I, hz_mem q⟩ from
        Circle.ext rfl]
    change s (so3Proj P) * so3CircleEmbed _ = P
    rw [← eq_so3CircleEmbed_of_so3Proj_eq_sphereI (hR_proj q), mul_inv_cancel_left]

/-! ### 3. Connection `1`-form `η` on `SO(3)` and prequantization -/

section AmbientOneForm

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold

private noncomputable def matEntryCLM (i j : Fin 3) : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }

private noncomputable def so3AmbientTerm (k : Fin 3) :
    SmoothForm 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ) ℝ 1 :=
  SmoothForm.funSMulₗ ⟨fun M ↦ M k 2, (matEntryCLM k 2).contMDiff⟩
    (SmoothForm.const
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ 0 (matEntryCLM k 1)))

private lemma so3AmbientTerm_apply (k : Fin 3) (M : Matrix (Fin 3) (Fin 3) ℝ)
    (u : Fin 1 → TangentSpace 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) M) :
    (so3AmbientTerm k).1 M u = M k 2 * (NormedSpace.fromTangentSpace M (u 0)) k 1 := by
  rw [show (so3AmbientTerm k).1 = _ from SmoothForm.coe_funSMulₗ _ _]
  have hc :
      (SmoothForm.const
        (ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ 0
          (matEntryCLM k 1))).1 M u =
        (NormedSpace.fromTangentSpace M (u 0)) k 1 := by
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
    let clm : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] ℝ :=
      ⟨(matEntryCLM k 1).toLinearMap, (matEntryCLM k 1).continuous⟩
    exact SmoothForm.const_apply (V := Matrix (Fin 3) (Fin 3) ℝ) (F := ℝ)
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ 0 clm) M u
  change M k 2 * (SmoothForm.const _).1 M u = _
  rw [hc]

private noncomputable def so3AmbientOneForm :
    SmoothForm 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) (Matrix (Fin 3) (Fin 3) ℝ) ℝ 1 :=
  -(so3AmbientTerm 0 + so3AmbientTerm 1 + so3AmbientTerm 2)

end AmbientOneForm

/-- Smooth `1`-form `η` on `SO(3)` obtained by pulling back `(M, V) ↦ -(Mᵀ * V) 2 1` along the
matrix inclusion `SO(3) → Matrix (Fin 3) (Fin 3) ℝ`. -/
def so3OneForm : SmoothForm (𝓡 3) SO3 ℝ 1 :=
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  SmoothForm.mpullback Subtype.val (Matrix.contMDiff_subtypeVal (n := Fin 3) le_rfl)
    so3AmbientOneForm

section SO3OneFormMatrixEval

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold

@[simp, grind =]
theorem so3OneForm_apply (P : SO3) (v : TangentSpace (𝓡 3) P) :
    so3OneForm.1 P ![v] =
      -(P.1ᵀ * mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v) 2 1 := by
  change (SmoothForm.mpullback Subtype.val
    (Matrix.contMDiff_subtypeVal (n := Fin 3) le_rfl) so3AmbientOneForm).1 P ![v] = _
  rw [SmoothForm.mpullback_apply]
  simp only [so3AmbientOneForm, SmoothForm.neg_toRoughForm, SmoothForm.add_toRoughForm,
    Pi.neg_apply, Pi.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.add_apply, so3AmbientTerm_apply]
  change -(P.1 0 2 * mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v 0 1 +
      P.1 1 2 * mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v 1 1 +
      P.1 2 2 * mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v 2 1) = _
  rw [Matrix.mul_apply, Fin.sum_univ_three]
  simp [Matrix.transpose_apply, add_assoc]

/-- Left-translated Lie-algebra evaluation of `so3OneForm`: if `dι_P(v) = P * so3Hat w`, then
`so3OneForm.1 P ![v] = -w 0`. -/
theorem so3OneForm_apply_of_mvfderiv_eq_mul_so3Hat (P : SO3) (v : TangentSpace (𝓡 3) P)
    {w : EuclideanSpace ℝ (Fin 3)}
    (hv : mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v =
      P.1 * (Matrix.so3Hat w).1) :
    so3OneForm.1 P ![v] = -w 0 := by
  have horth : P.1ᵀ * P.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp P.2).1
  rw [so3OneForm_apply, hv, ← Matrix.mul_assoc, horth, Matrix.one_mul, Matrix.neg_so3Hat_two_one]

end SO3OneFormMatrixEval

/-- Quaternionic pullback formula for `so3OneForm` along `Quaternion.sphereToSO3`:
`(π₁^* η)_q(v) = 2 Re(i q̄ dι_q(v))`. -/
theorem so3OneForm_mpullback_sphereToSO3_apply (q : S³) (v : TangentSpace (𝓡 3) q) :
    (SmoothForm.mpullback Quaternion.sphereToSO3 Quaternion.contMDiff_sphereToSO3
      so3OneForm).1 q ![v] =
      2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * star q.1 *
        mvfderiv (𝓡 3) (Subtype.val : S³ → ℍ[ℝ]) q v).re := by
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  rw [SmoothForm.mpullback_apply, show (fun i : Fin 1 ↦
      mfderiv (𝓡 3) (𝓡 3) Quaternion.sphereToSO3 q (![v] i)) =
      ![mfderiv (𝓡 3) (𝓡 3) Quaternion.sphereToSO3 q v] from funext fun i ↦ by fin_cases i; rfl]
  set ξ : ℍ[ℝ] := star q.1 * mvfderiv (𝓡 3) (Subtype.val : S³ → ℍ[ℝ]) q v
  rw [so3OneForm_apply_of_mvfderiv_eq_mul_so3Hat _ _
    (Quaternion.mvfderiv_subtypeVal_mfderiv_sphereToSO3 q v), mul_assoc]
  change -(2 * ξ.imI) = 2 * ((⟨0, 1, 0, 0⟩ : ℍ[ℝ]) * ξ).re
  simp

section ConnectionLemmas

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold

private lemma mem_left_skewAdjoint_of_mvfderiv (P : SO3) (v : TangentSpace (𝓡 3) P) :
    ∃ w : EuclideanSpace ℝ (Fin 3),
      P.1 * (Matrix.so3Hat w).1 =
        mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v := by
  have hmem : mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v ∈
      LinearMap.range ((mvfderiv (𝓡 ((Fintype.card (Fin 3)).choose 2))
        (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P).toLinearMap) :=
    LinearMap.mem_range_self _ v
  rw [Matrix.range_mvfderiv_subtypeVal_specialOrthogonalGroup P, Submodule.mem_map] at hmem
  obtain ⟨W, hW, hPW⟩ := hmem
  refine ⟨Matrix.so3HatLinearEquiv.symm ⟨W, hW⟩, ?_⟩
  rw [← Matrix.so3HatLinearEquiv_apply, LinearEquiv.apply_symm_apply]
  exact hPW

private lemma mpullback_so3CircleAction_so3OneForm (u : Circle) :
    SmoothForm.mpullback (fun Q : SO3 ↦ so3CircleAction.smul u Q)
      (isSmoothPrincipalCircleBundle_so3Proj.contMDiff_smul.comp
        (contMDiff_const.prodMk contMDiff_id)) so3OneForm = so3OneForm := by
  let R := so3CircleEmbed u
  let f : SO3 → SO3 := fun Q ↦ so3CircleAction.smul u Q
  have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
    simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
  apply Subtype.ext; ext P w
  rw [show w = ![w 0] from funext fun i ↦ by fin_cases i; rfl, SmoothForm.mpullback_apply,
    show (fun i : Fin 1 ↦ mfderiv (𝓡 3) (𝓡 3) f P (![w 0] i)) = ![mfderiv (𝓡 3) (𝓡 3) f P (w 0)]
      from funext fun i ↦ by fin_cases i; rfl,
    so3OneForm_apply, so3OneForm_apply]
  have hmd_sub (Q : SO3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) Q :=
    (Matrix.contMDiff_subtypeVal (n := Fin 3) (by simp : (1 : ℕ∞ω) ≤ ∞) Q).mdifferentiableAt
      one_ne_zero
  have hmd_f : MDifferentiableAt (𝓡 3) (𝓡 3) f P :=
    (((isSmoothPrincipalCircleBundle_so3Proj.contMDiff_smul.comp
      (contMDiff_const.prodMk contMDiff_id)).of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) P).mdifferentiableAt
      one_ne_zero
  have hmv : mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) (f P)
      (mfderiv (𝓡 3) (𝓡 3) f P (w 0)) =
      mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P (w 0) * R.1 := by
    rw [← mvfderiv_comp_apply P (hmd_sub (f P)) hmd_f (w 0)]
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
    let mulR : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
      (LinearMap.mulRight ℝ R.1).toContinuousLinearMap
    have hm := TauCeti.mvfderiv_comp_apply_of_differentiableAt mulR.differentiableAt (hmd_sub P)
      (w 0)
    rw [show (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) ∘ f = mulR ∘ Subtype.val from rfl, hm]
    exact DFunLike.congr_fun mulR.fderiv _
  obtain ⟨ξ, hPξ⟩ := mem_left_skewAdjoint_of_mvfderiv P (w 0)
  have horthP : P.1ᵀ * P.1 = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp P.2).1
  rw [hmv, ← hPξ, show (f P).1ᵀ = R.1ᵀ * P.1ᵀ from Matrix.transpose_mul P.1 R.1,
    show R.1ᵀ * P.1ᵀ * (P.1 * (Matrix.so3Hat ξ).1 * R.1) = R.1ᵀ * (Matrix.so3Hat ξ).1 * R.1 by
      calc R.1ᵀ * P.1ᵀ * (P.1 * (Matrix.so3Hat ξ).1 * R.1)
          = R.1ᵀ * (P.1ᵀ * P.1) * (Matrix.so3Hat ξ).1 * R.1 := by simp only [Matrix.mul_assoc]
        _ = R.1ᵀ * (Matrix.so3Hat ξ).1 * R.1 := by rw [horthP, Matrix.mul_one],
    show P.1ᵀ * (P.1 * (Matrix.so3Hat ξ).1) = (Matrix.so3Hat ξ).1 by
      rw [← Matrix.mul_assoc, horthP, Matrix.one_mul]]
  simp only [R, coe_so3CircleEmbed, Matrix.coe_so3Hat_apply, Matrix.mul_apply, Fin.sum_univ_three,
    Matrix.transpose_apply, Fin.isValue, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  linear_combination -ξ 0 * hsq

private lemma so3OneForm_circleFundamentalField (P : SO3) :
    so3OneForm.1 P ![circleFundamentalField (𝓡 3) so3CircleAction P] = -1 := by
  let γ : ℝ → SO3 := fun θ ↦ so3CircleAction.smul (Circle.exp θ) P
  have hγ_smooth : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ :=
    contMDiff_circleExp_smul isSmoothPrincipalCircleBundle_so3Proj.contMDiff_smul P
  have hγ0 : γ 0 = P := by
    change P * so3CircleEmbed (Circle.exp 0) = P
    rw [Circle.exp_zero, so3CircleEmbed_one, mul_one]
  have hmd_sub : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) (γ 0) :=
    (Matrix.contMDiff_subtypeVal (n := Fin 3) (by simp : (1 : ℕ∞ω) ≤ ∞) (γ 0)).mdifferentiableAt
      one_ne_zero
  have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ 0 :=
    ((hγ_smooth.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)) 0).mdifferentiableAt one_ne_zero
  have hd1 := Manifold.hasDerivAt_comp_curve hmd_sub (Manifold.hasMFDerivAt_curveVelocity hmd_γ)
  have hd2 : HasDerivAt ((Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) ∘ γ)
      (P.1 * (Matrix.so3Hat (toLp 2 ![1, 0, 0])).1) 0 := by
    have hfn : ((Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) ∘ γ) =
        fun θ : ℝ ↦ P.1 * Matrix.of
          ![![1, 0, 0], ![0, Real.cos θ, -Real.sin θ], ![0, Real.sin θ, Real.cos θ]] := by
      ext θ i j; change (P.1 * (so3CircleEmbed (Circle.exp θ)).1) i j = _
      rw [so3CircleEmbed_exp]
    rw [hfn]
    have hc : HasDerivAt Real.cos 0 0 := by simpa using Real.hasDerivAt_cos 0
    have hs : HasDerivAt Real.sin 1 0 := by simpa using Real.hasDerivAt_sin 0
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.coe_so3Hat_apply, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
    · exact hasDerivAt_const 0 _
    · exact ((hc.const_mul (P.1 i 1)).add (hs.const_mul (P.1 i 2))).congr_deriv (by ring)
    · exact (((hs.const_mul (P.1 i 1)).neg).add (hc.const_mul (P.1 i 2))).congr_deriv (by ring)
  have hmv_eq := hd1.unique hd2
  have hmvP : mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P
      (circleFundamentalField (𝓡 3) so3CircleAction P) =
      P.1 * (Matrix.so3Hat (toLp 2 ![1, 0, 0])).1 := by
    rw [circleFundamentalField_def]
    change mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P
      (Manifold.curveVelocity (𝓡 3) γ 0) = _
    rwa [hγ0] at hmv_eq
  simpa using so3OneForm_apply_of_mvfderiv_eq_mul_so3Hat P _ hmvP

end ConnectionLemmas

/-- `(-1 : ℝ) • so3OneForm` is a normalized `Circle`-connection `1`-form for `so3CircleAction`. -/
theorem isCircleConnectionOneForm_neg_so3OneForm :
    IsCircleConnectionOneForm (𝓡 3) isSmoothPrincipalCircleBundle_so3Proj.contMDiff_smul
      ((-1 : ℝ) • so3OneForm) where
  mpullback_smul u := by rw [map_smul, mpullback_so3CircleAction_so3OneForm u]
  apply_circleFundamentalField P := by
    rw [SmoothForm.smul_toRoughForm, Pi.smul_apply, ContinuousAlternatingMap.smul_apply,
      so3OneForm_circleFundamentalField, smul_eq_mul]; norm_num

section AmbientCLM

open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold

private noncomputable def so3AmbientCLM :
    Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Matrix (Fin 3) (Fin 3) ℝ [⋀^Fin 1]→L[ℝ] ℝ) :=
  -((matEntryCLM 0 2).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ 0
        (matEntryCLM 0 1)) +
    (matEntryCLM 1 2).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ 0
        (matEntryCLM 1 1)) +
    (matEntryCLM 2 2).smulRight
      (ContinuousAlternatingMap.ofSubsingleton ℝ (Matrix (Fin 3) (Fin 3) ℝ) ℝ 0
        (matEntryCLM 2 1)))

private lemma so3AmbientOneForm_eq_clm :
    so3AmbientOneForm.1 =
      (so3AmbientCLM : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ [⋀^Fin 1]→L[ℝ] ℝ) := by
  funext M; ext V
  simp only [so3AmbientOneForm, so3AmbientCLM, SmoothForm.neg_toRoughForm,
    SmoothForm.add_toRoughForm, Pi.neg_apply, Pi.add_apply, ContinuousAlternatingMap.neg_apply,
    ContinuousAlternatingMap.add_apply, so3AmbientTerm_apply, neg_apply, add_apply,
    ContinuousLinearMap.smulRight_apply, matEntryCLM]
  rfl

end AmbientCLM

/-- Curvature identity `dη = π₂^* σ` on `SO(3)`. -/
theorem mextDeriv_so3OneForm :
    TauCeti.mextDeriv so3OneForm.1 =
      (SmoothForm.mpullback so3Proj contMDiff_so3Proj TauCeti.sphereAreaForm).1 := by
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  have hsub : ContMDiff (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) ∞
      (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) :=
    Matrix.contMDiff_subtypeVal (n := Fin 3) le_rfl
  have hnat : TauCeti.mextDeriv so3OneForm.1 =
      (SmoothForm.mpullback Subtype.val hsub
        (TauCeti.mextDerivₗ 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) 1 so3AmbientOneForm)).1 := by
    rw [← TauCeti.mextDerivₗ_apply (𝓡 3) 1 so3OneForm]
    exact congrArg Subtype.val
      (SmoothForm.mextDerivₗ_mpullback Subtype.val hsub 1 so3AmbientOneForm)
  rw [hnat]
  funext P; ext u
  rw [show u = ![u 0, u 1] from funext fun i ↦ by fin_cases i <;> rfl]
  set v := u 0
  set w := u 1
  set X := mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P v
  set Y := mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P w
  have hmext : TauCeti.mextDeriv so3AmbientOneForm.1 P.1 ![X, Y] =
      so3AmbientCLM X ![Y] - so3AmbientCLM Y ![X] := by
    let _ : TopologicalSpace (Matrix (Fin 3) (Fin 3) ℝ) :=
      Matrix.normedAddCommGroup.toUniformSpace.toTopologicalSpace
    let clm : Matrix (Fin 3) (Fin 3) ℝ →L[ℝ] (Matrix (Fin 3) (Fin 3) ℝ [⋀^Fin 1]→L[ℝ] ℝ) :=
      ⟨so3AmbientCLM.toLinearMap, so3AmbientCLM.continuous⟩
    have hclm : so3AmbientOneForm.1 =
        (clm : Matrix (Fin 3) (Fin 3) ℝ → Matrix (Fin 3) (Fin 3) ℝ [⋀^Fin 1]→L[ℝ] ℝ) :=
      so3AmbientOneForm_eq_clm
    have heq : TauCeti.mextDeriv (so3AmbientOneForm.1 : RoughForm _ _ _ _) P.1 =
        ContinuousAlternatingMap.alternatizeUncurryFin clm :=
      (TauCeti.mextDeriv_eq_extDeriv
        (φ := (so3AmbientOneForm.1 : RoughForm _ _ _ _)) P.1).trans
        (by rw [hclm, ContinuousLinearMap.extDeriv_eq])
    exact (DFunLike.congr_fun heq ![X, Y]).trans
      (ContinuousAlternatingMap.alternatizeUncurryFin_apply_pair clm X Y)
  rw [SmoothForm.mpullback_apply, SmoothForm.mpullback_apply,
    show (fun i : Fin 2 ↦ mfderiv (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ) Subtype.val P (![v, w] i)) =
      ![X, Y] from funext fun i ↦ by fin_cases i <;> rfl,
    show (fun i : Fin 2 ↦ mfderiv (𝓡 3) (𝓡 2) so3Proj P (![v, w] i)) =
      ![mfderiv (𝓡 3) (𝓡 2) so3Proj P v, mfderiv (𝓡 3) (𝓡 2) so3Proj P w] from
      funext fun i ↦ by fin_cases i <;> rfl,
    mextDerivₗ_apply]
  refine hmext.trans ?_
  rw [← SmoothBundleForm.eval₂_apply, TauCeti.eval₂_sphereAreaForm]
  have hproj_deriv (z : TangentSpace (𝓡 3) P) :
      mvfderiv (𝓡 2) ((↑) : S² → EuclideanSpace ℝ (Fin 3)) (so3Proj P)
        (mfderiv (𝓡 3) (𝓡 2) so3Proj P z) =
        toLp 2 ((mvfderiv (𝓡 3) (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) P z).col 0) := by
    have hmd_sph :=
      (contMDiff_coe_sphere (n := 2) (m := 1) (so3Proj P)).mdifferentiableAt one_ne_zero
    have hmd_proj := ((contMDiff_so3Proj (k := 1)) P).mdifferentiableAt one_ne_zero
    have hmd_sub := (Matrix.contMDiff_subtypeVal (n := Fin 3)
      (by simp : (1 : ℕ∞ω) ≤ ∞) P).mdifferentiableAt one_ne_zero
    rw [← mvfderiv_comp_apply P hmd_sph hmd_proj z,
      show ((↑) : S² → EuclideanSpace ℝ (Fin 3)) ∘ so3Proj = matColCLM 0 ∘ Subtype.val from rfl]
    exact (matColCLM 0).mvfderiv_comp_apply hmd_sub z
  rw [hproj_deriv v, hproj_deriv w, coe_so3Proj, ofLp_toLp, ofLp_toLp, ofLp_toLp]
  obtain ⟨a, hXA⟩ := mem_left_skewAdjoint_of_mvfderiv P v
  obtain ⟨b, hYB⟩ := mem_left_skewAdjoint_of_mvfderiv P w
  let A := (Matrix.so3Hat a).1
  let B := (Matrix.so3Hat b).1
  have horth := (Matrix.mem_specialOrthogonalGroup_iff.mp P.2).1
  have horth_mul : P.1ᵀ * P.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp horth
  have hcolP0 : P.1.col 0 = P.1 *ᵥ ![1, 0, 0] := by
    ext i; rw [Matrix.col_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; simp
  rw [show X = P.1 * A from hXA.symm, show Y = P.1 * B from hYB.symm, ← hXA, ← hYB, hcolP0,
    Matrix.col_mul_eq_mulVec_col, Matrix.col_mul_eq_mulVec_col,
    Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup P.2,
    Matrix.mem_orthogonalGroup_iff_dotProduct_mulVec.mp horth]
  have hskewA : Aᵀ = -A := Matrix.mem_skewAdjoint_matrix_iff.mp (Matrix.so3Hat a).2
  have hskewB : Bᵀ = -B := Matrix.mem_skewAdjoint_matrix_iff.mp (Matrix.so3Hat b).2
  have hform (M V : Matrix (Fin 3) (Fin 3) ℝ) :
      so3AmbientCLM M ![V] = -(Mᵀ * V) 2 1 := by
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    change -(M 0 2 * V 0 1 + M 1 2 * V 1 1 + M 2 2 * V 2 1) = _
    simp [Matrix.transpose_apply, add_assoc]
  have hBA : (P.1 * B)ᵀ * (P.1 * A) = -(B * A) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.1ᵀ, horth_mul,
      Matrix.one_mul, hskewB, Matrix.neg_mul]
  have hAB : (P.1 * A)ᵀ * (P.1 * B) = -(A * B) := by
    rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc P.1ᵀ, horth_mul,
      Matrix.one_mul, hskewA, Matrix.neg_mul]
  rw [hform, hform, hAB, hBA]
  simp only [A, B, Matrix.coe_so3Hat_apply, Matrix.neg_apply, Matrix.mul_apply,
    dotProduct, Fin.sum_univ_three, cross_apply, Matrix.col_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- `(SO(3), η)` is a prequantum bundle over `(S², σ)`. -/
theorem isPrequantumBundle_so3 :
    IsPrequantumBundle (𝓡 3) (𝓡 2) so3CircleAction so3Proj so3OneForm TauCeti.sphereAreaForm where
  isClosed_base := TauCeti.isSymplectic_sphereAreaForm.1
  principal := isSmoothPrincipalCircleBundle_so3Proj
  exists_connection_smul := ⟨-1, isCircleConnectionOneForm_neg_so3OneForm⟩
  mextDeriv_eq_mpullback := mextDeriv_so3OneForm

/-! ### 4. Exterior angle, Darboux geodesic frame lift, and classical polygon integral -/

/-- Normalized cross product `(p × q) / ‖p × q‖` of two points on `S²`. -/
def unitCross (p q : S²) : EuclideanSpace ℝ (Fin 3) :=
  ‖toLp 2 (ofLp p.1 ⨯₃ ofLp q.1)‖⁻¹ • toLp 2 (ofLp p.1 ⨯₃ ofLp q.1)

/-- Unfolding identity for `unitCross`. -/
theorem unitCross_def (p q : S²) :
    unitCross p q = ‖toLp 2 (ofLp p.1 ⨯₃ ofLp q.1)‖⁻¹ • toLp 2 (ofLp p.1 ⨯₃ ofLp q.1) := by rfl

/-- Signed exterior angle `sign(det(pPrev, p, pNext)) * arccos ⟪unitCross pPrev p, ...⟫`
between consecutive spherical polygon edges `(pPrev, p)` and `(p, pNext)`. -/
def exteriorAngle (pPrev p pNext : S²) : ℝ :=
  Real.sign (det3 pPrev.1 p.1 pNext.1) * Real.arccos ⟪unitCross pPrev p, unitCross p pNext⟫_ℝ

/-- Unfolding identity for `exteriorAngle`. -/
theorem exteriorAngle_def (pPrev p pNext : S²) :
    exteriorAngle pPrev p pNext =
      Real.sign (det3 pPrev.1 p.1 pNext.1) *
        Real.arccos ⟪unitCross pPrev p, unitCross p pNext⟫_ℝ := by rfl

private lemma inner_fin3_eq (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫_ℝ = ofLp u 0 * ofLp v 0 + ofLp u 1 * ofLp v 1 + ofLp u 2 * ofLp v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp [mul_comm, add_assoc]

private lemma sphere_coord_sq_sum (p : S²) :
    ofLp p.1 0 ^ 2 + ofLp p.1 1 ^ 2 + ofLp p.1 2 ^ 2 = 1 := by
  have h1 : ⟪p.1, p.1⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, mem_sphere_zero_iff_norm.mp p.2, one_pow]
  rw [inner_fin3_eq] at h1; linarith

private lemma norm_cross_eq_sin_arccos (p q : S²) :
    ‖toLp 2 (ofLp p.1 ⨯₃ ofLp q.1)‖ = Real.sin (Real.arccos ⟪p.1, q.1⟫_ℝ) := by
  rw [Real.sin_arccos, norm_eq_sqrt_real_inner]
  congr 1
  calc ⟪toLp 2 (ofLp p.1 ⨯₃ ofLp q.1), toLp 2 (ofLp p.1 ⨯₃ ofLp q.1)⟫_ℝ
      = (ofLp p.1 0 ^ 2 + ofLp p.1 1 ^ 2 + ofLp p.1 2 ^ 2) *
          (ofLp q.1 0 ^ 2 + ofLp q.1 1 ^ 2 + ofLp q.1 2 ^ 2) - ⟪p.1, q.1⟫_ℝ ^ 2 := by
        rw [inner_fin3_eq, inner_fin3_eq]; simp [cross_apply]; ring
    _ = 1 - ⟪p.1, q.1⟫_ℝ ^ 2 := by rw [sphere_coord_sq_sum p, sphere_coord_sq_sum q, one_mul]

private lemma inner_lt_one_of_ne {p₀ p₁ : S²} (hp : p₀ ≠ p₁) : ⟪p₀.1, p₁.1⟫_ℝ < 1 := by
  by_contra hge
  have hsum : (ofLp p₀.1 0 - ofLp p₁.1 0) ^ 2 + (ofLp p₀.1 1 - ofLp p₁.1 1) ^ 2 +
      (ofLp p₀.1 2 - ofLp p₁.1 2) ^ 2 = 2 - 2 * ⟪p₀.1, p₁.1⟫_ℝ := by
    have hp₀ := sphere_coord_sq_sum p₀; have hp₁ := sphere_coord_sq_sum p₁
    rw [inner_fin3_eq]; linarith
  have h0 : ofLp p₀.1 0 = ofLp p₁.1 0 := by
    nlinarith [sq_nonneg (ofLp p₀.1 1 - ofLp p₁.1 1), sq_nonneg (ofLp p₀.1 2 - ofLp p₁.1 2)]
  have h1 : ofLp p₀.1 1 = ofLp p₁.1 1 := by
    nlinarith [sq_nonneg (ofLp p₀.1 0 - ofLp p₁.1 0), sq_nonneg (ofLp p₀.1 2 - ofLp p₁.1 2)]
  have h2 : ofLp p₀.1 2 = ofLp p₁.1 2 := by
    nlinarith [sq_nonneg (ofLp p₀.1 0 - ofLp p₁.1 0), sq_nonneg (ofLp p₀.1 1 - ofLp p₁.1 1)]
  exact hp (Subtype.ext (by ext i; fin_cases i <;> assumption))

private lemma cos_arccos_inner (p₀ p₁ : S²) :
    Real.cos (Real.arccos ⟪p₀.1, p₁.1⟫_ℝ) = ⟪p₀.1, p₁.1⟫_ℝ := by
  have hb : |⟪p₀.1, p₁.1⟫_ℝ| ≤ 1 := by
    simpa [mem_sphere_zero_iff_norm.mp p₀.2, mem_sphere_zero_iff_norm.mp p₁.2] using
      abs_real_inner_le_norm p₀.1 p₁.1
  exact Real.cos_arccos (abs_le.mp hb).1 (abs_le.mp hb).2

private lemma sin_arccos_inner_pos {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) :
    0 < Real.sin (Real.arccos ⟪p₀.1, p₁.1⟫_ℝ) := by
  rw [Real.sin_arccos]
  exact Real.sqrt_pos.mpr (by nlinarith [inner_lt_one_of_ne hp, one_add_inner_pos_of_ne_neg h])

private lemma geodesicFrameMatrix_mem (p₀ p₁ : S²) (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (t : ℝ) :
    let θ := Real.arccos ⟪p₀.1, p₁.1⟫_ℝ
    let T₀ := (Real.sin θ)⁻¹ • (p₁.1 - Real.cos θ • p₀.1)
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
      (ofLp (Real.cos (t * θ) • p₀.1 + Real.sin (t * θ) • T₀))
      (ofLp (-Real.sin (t * θ) • p₀.1 + Real.cos (t * θ) • T₀)) ∈ SO3 := by
  intro θ T₀
  have hs : 0 < Real.sin θ := sin_arccos_inner_pos hp h
  have hc : Real.cos θ = ⟪p₀.1, p₁.1⟫_ℝ := cos_arccos_inner p₀ p₁
  have hsin_sq : Real.sin θ ^ 2 = 1 - ⟪p₀.1, p₁.1⟫_ℝ ^ 2 := by
    rw [show θ = Real.arccos ⟪p₀.1, p₁.1⟫_ℝ from rfl, Real.sin_arccos, Real.sq_sqrt]
    nlinarith [inner_lt_one_of_ne hp, one_add_inner_pos_of_ne_neg h]
  have hp00 : ⟪p₀.1, p₀.1⟫_ℝ = 1 := by rw [inner_fin3_eq]; linarith [sphere_coord_sq_sum p₀]
  have hp11 : ⟪p₁.1, p₁.1⟫_ℝ = 1 := by rw [inner_fin3_eq]; linarith [sphere_coord_sq_sum p₁]
  have hp0T : ⟪p₀.1, T₀⟫_ℝ = 0 := by
    simp only [T₀, real_inner_smul_right, inner_sub_right, hp00, hc]; ring
  have hTT : ⟪T₀, T₀⟫_ℝ = 1 := by
    have hdiff : ⟪p₁.1 - Real.cos θ • p₀.1, p₁.1 - Real.cos θ • p₀.1⟫_ℝ = Real.sin θ ^ 2 := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_comm p₀.1 p₁.1, hp00, hp11, hc, hsin_sq]; ring
    rw [show T₀ = (Real.sin θ)⁻¹ • (p₁.1 - Real.cos θ • p₀.1) from rfl,
      real_inner_smul_left, real_inner_smul_right, hdiff]
    field_simp [hs.ne']
  have hdot (u v : EuclideanSpace ℝ (Fin 3)) : ofLp u ⬝ᵥ ofLp v = ⟪u, v⟫_ℝ := by
    rw [dotProduct, Fin.sum_univ_three, inner_fin3_eq]
  rw [TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff, hdot, hdot, hdot]
  have hcs := Real.cos_sq_add_sin_sq (t * θ)
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, real_inner_comm p₀.1 T₀, hp00, hTT, hp0T]
  · linear_combination hcs
  · linear_combination hcs
  · ring

/-- Darboux geodesic frame curve `ℝ → SO(3)` along the great-circle arc from `p₀` to `p₁` for
distinct non-antipodal points `p₀, p₁ : S²`. -/
def geodesicSO3Frame (p₀ p₁ : S²) (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (t : ℝ) : SO3 :=
  ⟨let θ := Real.arccos ⟪p₀.1, p₁.1⟫_ℝ
    let T₀ := (Real.sin θ)⁻¹ • (p₁.1 - Real.cos θ • p₀.1)
    TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
      (ofLp (Real.cos (t * θ) • p₀.1 + Real.sin (t * θ) • T₀))
      (ofLp (-Real.sin (t * θ) • p₀.1 + Real.cos (t * θ) • T₀)),
    geodesicFrameMatrix_mem p₀ p₁ hp h t⟩

/-- Ambient $3 \times 3$ matrix formula for `geodesicSO3Frame p₀ p₁ hp h t`. -/
theorem coe_geodesicSO3Frame (p₀ p₁ : S²) (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (t : ℝ) :
    (geodesicSO3Frame p₀ p₁ hp h t).1 =
      let θ := Real.arccos ⟪p₀.1, p₁.1⟫_ℝ
      let T₀ := (Real.sin θ)⁻¹ • (p₁.1 - Real.cos θ • p₀.1)
      TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
        (ofLp (Real.cos (t * θ) • p₀.1 + Real.sin (t * θ) • T₀))
        (ofLp (-Real.sin (t * θ) • p₀.1 + Real.cos (t * θ) • T₀)) := by
  rfl

/-- Right-multiplication formula `geodesicSO3Frame ... t = F₀ * rotZ(t θ)`. -/
theorem geodesicSO3Frame_coe_mul_rotZ (p₀ p₁ : S²) (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (t : ℝ) :
    (geodesicSO3Frame p₀ p₁ hp h t).1 = (geodesicSO3Frame p₀ p₁ hp h 0).1 *
      Matrix.of ![![Real.cos (t * Real.arccos ⟪p₀.1, p₁.1⟫_ℝ),
          -Real.sin (t * Real.arccos ⟪p₀.1, p₁.1⟫_ℝ), 0],
        ![Real.sin (t * Real.arccos ⟪p₀.1, p₁.1⟫_ℝ),
          Real.cos (t * Real.arccos ⟪p₀.1, p₁.1⟫_ℝ), 0],
        ![0, 0, 1]] := by
  let θ := Real.arccos ⟪p₀.1, p₁.1⟫_ℝ
  let T₀ := (Real.sin θ)⁻¹ • (p₁.1 - Real.cos θ • p₀.1)
  have hcs := Real.cos_sq_add_sin_sq (t * θ)
  ext i j
  change TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
      (ofLp (Real.cos (t * θ) • p₀.1 + Real.sin (t * θ) • T₀))
      (ofLp (-Real.sin (t * θ) • p₀.1 + Real.cos (t * θ) • T₀)) i j =
    (TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame
      (ofLp (Real.cos (0 * θ) • p₀.1 + Real.sin (0 * θ) • T₀))
      (ofLp (-Real.sin (0 * θ) • p₀.1 + Real.cos (0 * θ) • T₀)) *
      Matrix.of ![![Real.cos (t * θ), -Real.sin (t * θ), 0],
        ![Real.sin (t * θ), Real.cos (t * θ), 0], ![0, 0, 1]]) i j
  simp only [zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero, neg_zero,
    zero_add, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_apply, Matrix.mul_apply,
    Fin.sum_univ_three]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, cross_apply,
      Pi.add_apply, Pi.smul_apply, ofLp_add, ofLp_smul, smul_eq_mul]
  · ring
  · ring
  · linear_combination (ofLp p₀.1 1 * ofLp T₀ 2 - ofLp p₀.1 2 * ofLp T₀ 1) * hcs
  · ring
  · ring
  · linear_combination (ofLp p₀.1 2 * ofLp T₀ 0 - ofLp p₀.1 0 * ofLp T₀ 2) * hcs
  · ring
  · ring
  · linear_combination (ofLp p₀.1 0 * ofLp T₀ 1 - ofLp p₀.1 1 * ofLp T₀ 0) * hcs

/-- Smoothness (`C^k` for every `k : ℕ∞ω`) of `geodesicSO3Frame p₀ p₁ hp h`. -/
theorem contMDiff_geodesicSO3Frame {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) {k : ℕ∞ω} :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) k (geodesicSO3Frame p₀ p₁ hp h) := by
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  let F₀ := (geodesicSO3Frame p₀ p₁ hp h 0).1
  let θ := Real.arccos ⟪p₀.1, p₁.1⟫_ℝ
  refine contMDiff_so3_of_coe (contMDiff_pi_module_iff.mpr fun i ↦
    contMDiff_pi_module_iff.mpr fun j ↦ ?_)
  have hfn : (fun t ↦ (geodesicSO3Frame p₀ p₁ hp h t : Matrix (Fin 3) (Fin 3) ℝ) i j) =
      fun t ↦ (F₀ * Matrix.of ![![Real.cos (t * θ), -Real.sin (t * θ), 0],
        ![Real.sin (t * θ), Real.cos (t * θ), 0], ![0, 0, 1]]) i j :=
    funext fun t ↦ congrFun₂ (geodesicSO3Frame_coe_mul_rotZ p₀ p₁ hp h t) i j
  rw [hfn]
  simp only [Matrix.mul_apply, Fin.sum_univ_three]
  have hθ : ContDiff ℝ k (fun t : ℝ ↦ t * θ) := contDiff_id.mul contDiff_const
  have hc : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k (fun t ↦ Real.cos (t * θ)) :=
    (Real.contDiff_cos.comp hθ).contMDiff
  have hs : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) k (fun t ↦ Real.sin (t * θ)) :=
    (Real.contDiff_sin.comp hθ).contMDiff
  fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, mul_zero,
      mul_one, mul_neg, add_zero, zero_add]
  · exact (contMDiff_const.mul hc).add (contMDiff_const.mul hs)
  · exact (contMDiff_const.mul hs).neg.add (contMDiff_const.mul hc)
  · exact contMDiff_const

@[simp, grind =]
theorem so3Proj_geodesicSO3Frame_zero {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) :
    so3Proj (geodesicSO3Frame p₀ p₁ hp h 0) = p₀ := by
  apply Subtype.ext
  rw [coe_so3Proj]
  simp [geodesicSO3Frame, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero]

@[simp, grind =]
theorem so3Proj_geodesicSO3Frame_one {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) :
    so3Proj (geodesicSO3Frame p₀ p₁ hp h 1) = p₁ := by
  have hs : (Real.sin (Real.arccos ⟪p₀.1, p₁.1⟫_ℝ)) ≠ 0 := (sin_arccos_inner_pos hp h).ne'
  apply Subtype.ext
  rw [coe_so3Proj]
  simp only [geodesicSO3Frame, one_mul, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero,
    toLp_ofLp, smul_smul, mul_inv_cancel₀ hs, one_smul]
  abel

/-- `geodesicSO3Frame p₀ p₁ hp h` is `so3OneForm`-horizontal on every interval `[[a, b]]`. -/
theorem isHorizontalCurve_geodesicSO3Frame {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁)
    (a b : ℝ) : IsHorizontalCurve (𝓡 3) so3OneForm (geodesicSO3Frame p₀ p₁ hp h) a b := by
  open scoped Matrix.Norms.Elementwise Matrix.SpecialOrthogonalGroup.CayleyManifold in
  rw [isHorizontalCurve_def]
  intro t _
  let γ := geodesicSO3Frame p₀ p₁ hp h
  set θ := Real.arccos ⟪p₀.1, p₁.1⟫_ℝ
  let F₀ := (γ 0).1
  have hmd_sub : MDifferentiableAt (𝓡 3) 𝓘(ℝ, Matrix (Fin 3) (Fin 3) ℝ)
      (Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) (γ t) :=
    (Matrix.contMDiff_subtypeVal (n := Fin 3) (by simp : (1 : ℕ∞ω) ≤ ∞) (γ t)).mdifferentiableAt
      one_ne_zero
  have hmd_γ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) γ t :=
    ((contMDiff_geodesicSO3Frame hp h (k := 1)) t).mdifferentiableAt one_ne_zero
  have hd1 := Manifold.hasDerivAt_comp_curve hmd_sub (Manifold.hasMFDerivAt_curveVelocity hmd_γ)
  have hd2 : HasDerivAt ((Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) ∘ γ)
      ((γ t).1 * (Matrix.so3Hat (toLp 2 ![0, 0, θ])).1) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ s * θ) θ t := by
      simpa using (hasDerivAt_id t).mul_const θ
    have hc := hlin.cos
    have hs := hlin.sin
    have hfn : ((Subtype.val : SO3 → Matrix (Fin 3) (Fin 3) ℝ) ∘ γ) = fun s ↦ F₀ *
        Matrix.of ![![Real.cos (s * θ), -Real.sin (s * θ), 0],
          ![Real.sin (s * θ), Real.cos (s * θ), 0], ![0, 0, 1]] :=
      funext fun s ↦ geodesicSO3Frame_coe_mul_rotZ p₀ p₁ hp h s
    rw [hfn, geodesicSO3Frame_coe_mul_rotZ p₀ p₁ hp h t, Matrix.mul_assoc]
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    simp only [Matrix.mul_apply, Fin.sum_univ_three]
    fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Matrix.coe_so3Hat_apply, mul_zero, mul_one, mul_neg, add_zero, zero_add, neg_zero]
    · exact ((hc.const_mul (F₀ i 0)).add (hs.const_mul (F₀ i 1))).congr_deriv (by ring)
    · exact (((hs.const_mul (F₀ i 0)).neg).add (hc.const_mul (F₀ i 1))).congr_deriv (by ring)
    · exact hasDerivAt_const t _
  simpa using so3OneForm_apply_of_mvfderiv_eq_mul_so3Hat (γ t) _ (hd1.unique hd2)

/-- The line integral of `so3OneForm` along `geodesicSO3Frame p₀ p₁ hp h` over `a..b` vanishes. -/
@[simp, grind =]
theorem pathIntegral_so3OneForm_geodesicSO3Frame {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁)
    (a b : ℝ) :
    TauCeti.pathIntegral so3OneForm.1 (geodesicSO3Frame p₀ p₁ hp h) a b = 0 :=
  (isHorizontalCurve_geodesicSO3Frame hp h a b).pathIntegral_eq_zero

/-- The third column (`col 2`, unit binormal) of `geodesicSO3Frame p₀ p₁ hp h t` equals
`unitCross p₀ p₁`. -/
theorem geodesicSO3Frame_col_two {p₀ p₁ : S²} (hp : p₀ ≠ p₁) (h : p₀ ≠ -p₁) (t : ℝ) :
    (geodesicSO3Frame p₀ p₁ hp h t).1.col 2 = ofLp (unitCross p₀ p₁) := by
  rw [geodesicSO3Frame_coe_mul_rotZ p₀ p₁ hp h t]
  have hcol0 : (geodesicSO3Frame p₀ p₁ hp h 0).1.col 2 = ofLp (unitCross p₀ p₁) := by
    simp only [geodesicSO3Frame, zero_mul, Real.cos_zero, Real.sin_zero, one_smul, zero_smul,
      add_zero, neg_zero, zero_add, TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two,
      unitCross_def, norm_cross_eq_sin_arccos, cos_arccos_inner]
    ext i; fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
        Pi.smul_apply, Pi.sub_apply, ofLp_smul, ofLp_sub, smul_eq_mul] <;> ring
  ext i
  rw [Matrix.col_apply, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons, mul_zero, mul_one, zero_add]
  exact congrFun hcol0 i

private lemma col_one_eq_col_two_cross_col_zero (P : SO3) :
    P.1.col 1 = P.1.col 2 ⨯₃ P.1.col 0 := by
  have hfr := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_zero_col_one P.2
  have hmem : TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame (P.1.col 0) (P.1.col 1) ∈ SO3 := by
    rw [hfr]; exact P.2
  obtain ⟨hu, -, huv⟩ := TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_mem_iff.mp hmem
  have hc2 : P.1.col 2 = P.1.col 0 ⨯₃ P.1.col 1 := by
    conv_lhs => rw [← hfr]
    exact TauCeti.Matrix.SpecialOrthogonalGroup.ofFrame_col_two _ _
  rw [hc2]
  rw [dotProduct, Fin.sum_univ_three] at hu huv
  ext i; fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  · linear_combination -P.1.col 1 0 * hu + P.1.col 0 0 * huv
  · linear_combination -P.1.col 1 1 * hu + P.1.col 0 1 * huv
  · linear_combination -P.1.col 1 2 * hu + P.1.col 0 2 * huv

/-- Two rotations in `SO(3)` agree whenever their first (`col 0`) and third (`col 2`) columns
coincide. -/
theorem so3_eq_of_col_zero_eq_of_col_two_eq {P Q : SO3}
    (h0 : P.1.col 0 = Q.1.col 0) (h2 : P.1.col 2 = Q.1.col 2) : P = Q := by
  apply Subtype.ext; ext i j
  have h1 : P.1.col 1 = Q.1.col 1 := by
    rw [col_one_eq_col_two_cross_col_zero P, col_one_eq_col_two_cross_col_zero Q, h0, h2]
  fin_cases j
  · exact congrFun h0 i
  · exact congrFun h1 i
  · exact congrFun h2 i

/-- At a non-folding vertex `(pPrev, p, pNext)` with distinct non-antipodal incident edges,
rotating the incoming frame `geodesicSO3Frame pPrev p hp₁ h₁ 1` by `exteriorAngle pPrev p pNext`
yields the outgoing frame `geodesicSO3Frame p pNext hp₂ h₂ 0`. -/
theorem geodesicSO3Frame_corner_transition {pPrev p pNext : S²}
    (hp₁ : pPrev ≠ p) (h₁ : pPrev ≠ -p) (hp₂ : p ≠ pNext) (h₂ : p ≠ -pNext)
    (hfold : unitCross pPrev p ≠ -unitCross p pNext) :
    so3CircleAction.smul (Circle.exp (exteriorAngle pPrev p pNext))
      (geodesicSO3Frame pPrev p hp₁ h₁ 1) = geodesicSO3Frame p pNext hp₂ h₂ 0 := by
  let F₁ := geodesicSO3Frame pPrev p hp₁ h₁ 1
  let F₂ := geodesicSO3Frame p pNext hp₂ h₂ 0
  let R := F₁⁻¹ * F₂
  have hR_proj : so3Proj R = sphereI := so3Proj_inv_mul_eq_sphereI
    ((so3Proj_geodesicSO3Frame_one hp₁ h₁).trans (so3Proj_geodesicSO3Frame_zero hp₂ h₂).symm)
  let u : Circle := ⟨(R.1 1 1 : ℂ) + (R.1 2 1 : ℂ) * Complex.I,
    mem_sphere_of_so3Proj_eq_sphereI hR_proj⟩
  have hR_eq : R = so3CircleEmbed u := eq_so3CircleEmbed_of_so3Proj_eq_sphereI hR_proj
  have hu_re : (u : ℂ).re = R.1 2 2 := by
    simpa using (congrFun₂ (congrArg Subtype.val hR_eq) 2 2).symm
  have hu_im : (u : ℂ).im = -R.1 1 2 := by
    have h := congrFun₂ (congrArg Subtype.val hR_eq) 1 2
    simp at h; linarith
  set n₁ := unitCross pPrev p
  set n₂ := unitCross p pNext
  have hc2_1 : F₁.1.col 2 = ofLp n₁ := geodesicSO3Frame_col_two hp₁ h₁ 1
  have hc2_2 : F₂.1.col 2 = ofLp n₂ := geodesicSO3Frame_col_two hp₂ h₂ 0
  have hc0_1 : F₁.1.col 0 = ofLp p.1 := by
    have h := congrArg (fun x : S² ↦ ofLp x.1) (so3Proj_geodesicSO3Frame_one hp₁ h₁)
    rwa [coe_so3Proj, ofLp_toLp] at h
  have hc1_1 : F₁.1.col 1 = ofLp n₁ ⨯₃ ofLp p.1 := by
    rw [col_one_eq_col_two_cross_col_zero F₁, hc2_1, hc0_1]
  have hR22 : R.1 2 2 = ⟪n₁, n₂⟫_ℝ := by
    change (F₁.1ᵀ * F₂.1) 2 2 = _
    rw [Matrix.mul_apply, Fin.sum_univ_three, inner_fin3_eq]
    have h1 := congrFun hc2_1; have h2 := congrFun hc2_2
    simp [← Matrix.col_apply, h1, h2]
  set s₁ := Real.sin (Real.arccos ⟪pPrev.1, p.1⟫_ℝ)
  set s₂ := Real.sin (Real.arccos ⟪p.1, pNext.1⟫_ℝ)
  have hs₁ : 0 < s₁ := sin_arccos_inner_pos hp₁ h₁
  have hs₂ : 0 < s₂ := sin_arccos_inner_pos hp₂ h₂
  have hR12 : -R.1 1 2 = s₁⁻¹ * s₂⁻¹ * det3 pPrev.1 p.1 pNext.1 := by
    change -(F₁.1ᵀ * F₂.1) 1 2 = _
    have h1 := congrFun hc1_1; have h2 := congrFun hc2_2
    have hdot : (F₁.1ᵀ * F₂.1) 1 2 = (ofLp n₁ ⨯₃ ofLp p.1) ⬝ᵥ ofLp n₂ := by
      rw [Matrix.mul_apply, Fin.sum_univ_three, dotProduct, Fin.sum_univ_three]
      simp [← Matrix.col_apply, h1, h2]
    have hn1_eq : n₁ = s₁⁻¹ • toLp 2 (ofLp pPrev.1 ⨯₃ ofLp p.1) := by
      rw [show n₁ = unitCross pPrev p from rfl, unitCross_def, norm_cross_eq_sin_arccos]
    have hn2_eq : n₂ = s₂⁻¹ • toLp 2 (ofLp p.1 ⨯₃ ofLp pNext.1) := by
      rw [show n₂ = unitCross p pNext from rfl, unitCross_def, norm_cross_eq_sin_arccos]
    have hp_sq := sphere_coord_sq_sum p
    rw [hdot, hn1_eq, hn2_eq, det3_def, inner_fin3_eq]
    simp only [dotProduct, Fin.sum_univ_three, cross_apply, ofLp_smul, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    linear_combination (s₁⁻¹ * s₂⁻¹ *
      (ofLp pPrev.1 0 * (ofLp p.1 1 * ofLp pNext.1 2 - ofLp p.1 2 * ofLp pNext.1 1) +
        ofLp pPrev.1 1 * (ofLp p.1 2 * ofLp pNext.1 0 - ofLp p.1 0 * ofLp pNext.1 2) +
        ofLp pPrev.1 2 * (ofLp p.1 0 * ofLp pNext.1 1 - ofLp p.1 1 * ofLp pNext.1 0))) * hp_sq
  rw [hR22] at hu_re
  rw [hR12] at hu_im
  set c := ⟪n₁, n₂⟫_ℝ
  set d := det3 pPrev.1 p.1 pNext.1
  set s := s₁⁻¹ * s₂⁻¹ * d
  set ϑ := exteriorAngle pPrev p pNext
  have hϑ : ϑ = Real.sign d * Real.arccos c := rfl
  have hcs : c ^ 2 + s ^ 2 = 1 := by
    have hsq : (u : ℂ).re ^ 2 + (u : ℂ).im ^ 2 = 1 := by
      simpa [Complex.normSq_apply, sq] using Circle.normSq_coe u
    rwa [hu_re, hu_im] at hsq
  have hc1 : -1 ≤ c := by nlinarith [sq_nonneg s]
  have hc2 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have hs_sq : 1 - c ^ 2 = s ^ 2 := by linarith
  have hsinv : 0 < s₁⁻¹ * s₂⁻¹ := mul_pos (inv_pos.mpr hs₁) (inv_pos.mpr hs₂)
  have hu_exp : u = Circle.exp ϑ := by
    apply Circle.ext; apply Complex.ext <;>
      simp only [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im,
        hu_re, hu_im, hϑ]
    · rcases lt_trichotomy d 0 with hd | hd | hd
      · rw [Real.sign_of_neg hd, neg_one_mul, Real.cos_neg, Real.cos_arccos hc1 hc2]
      · have hs0 : s = 0 := by simp [s, hd]
        have hc_sq : c ^ 2 = 1 := by rw [hs0] at hcs; linarith
        have hc_eq : c = 1 := by
          rcases sq_eq_one_iff.mp hc_sq with hc_one | hc_neg
          · exact hc_one
          · exfalso; apply hfold
            have hn1 : ⟪n₁, n₁⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, show n₁ = unitCross pPrev p from rfl,
                unitCross_def, norm_smul, norm_cross_eq_sin_arccos, Real.norm_eq_abs, abs_inv,
                abs_of_pos hs₁, inv_mul_cancel₀ hs₁.ne', one_pow]
            have hn2 : ⟪n₂, n₂⟫_ℝ = 1 := by
              rw [real_inner_self_eq_norm_sq, show n₂ = unitCross p pNext from rfl,
                unitCross_def, norm_smul, norm_cross_eq_sin_arccos, Real.norm_eq_abs, abs_inv,
                abs_of_pos hs₂, inv_mul_cancel₀ hs₂.ne', one_pow]
            have hadd : ⟪n₁ + n₂, n₁ + n₂⟫_ℝ = 0 := by
              rw [inner_add_left, inner_add_right, inner_add_right, real_inner_comm n₁ n₂,
                hn1, hn2, show ⟪n₁, n₂⟫_ℝ = -1 from hc_neg]; ring
            exact eq_neg_of_add_eq_zero_left (inner_self_eq_zero.mp hadd)
        rw [hd, Real.sign_zero, zero_mul, Real.cos_zero, hc_eq]
      · rw [Real.sign_of_pos hd, one_mul, Real.cos_arccos hc1 hc2]
    · rcases lt_trichotomy d 0 with hd | hd | hd
      · have hs_neg : s < 0 := mul_neg_of_pos_of_neg hsinv hd
        rw [Real.sign_of_neg hd, neg_one_mul, Real.sin_neg, Real.sin_arccos, hs_sq, ← neg_sq,
          Real.sqrt_sq (neg_nonneg.mpr hs_neg.le), neg_neg]
      · simp [s, hd]
      · have hs_pos : 0 < s := mul_pos hsinv hd
        rw [Real.sign_of_pos hd, one_mul, Real.sin_arccos, hs_sq, Real.sqrt_sq hs_pos.le]
  rw [hu_exp] at hR_eq
  change F₁ * so3CircleEmbed (Circle.exp ϑ) = F₂
  rw [← hR_eq, mul_inv_cancel_left]

/-- Integrating `so3OneForm` along the fiber orbit `θ ↦ so3CircleAction.smul (Circle.exp θ) P`
over `a..b` yields `a - b`. -/
@[simp]
theorem pathIntegral_so3OneForm_circleExp_smul (P : SO3) (a b : ℝ) :
    TauCeti.pathIntegral so3OneForm.1 (fun θ : ℝ ↦ so3CircleAction.smul (Circle.exp θ) P) a b =
      a - b := by
  have h := isCircleConnectionOneForm_neg_so3OneForm.pathIntegral_of_smul P a b
  linarith

/-- Integrating `so3OneForm` along the vertex fiber transition over
`0..exteriorAngle pPrev p pNext` yields `-exteriorAngle pPrev p pNext`. -/
theorem pathIntegral_so3OneForm_corner {pPrev p pNext : S²}
    (hp₁ : pPrev ≠ p) (h₁ : pPrev ≠ -p) :
    TauCeti.pathIntegral so3OneForm.1
      (fun θ : ℝ ↦ so3CircleAction.smul (Circle.exp θ) (geodesicSO3Frame pPrev p hp₁ h₁ 1))
      0 (exteriorAngle pPrev p pNext) = -exteriorAngle pPrev p pNext := by
  simp

/-- Cyclic frame junction around a non-folding spherical `n`-gon: at each vertex, the fiber
rotation by the exterior angle sends the incoming edge's terminal frame to the outgoing edge's
initial frame. -/
theorem geodesicSO3Frame_cyclic_transition {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i))
    (hfold : ∀ i, unitCross (p i) (p (finRotate n i)) ≠
      -unitCross (p (finRotate n i)) (p (finRotate n (finRotate n i))))
    (i : Fin n) :
    so3CircleAction.smul
      (Circle.exp (exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i)))))
      (geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) 1) =
    geodesicSO3Frame (p (finRotate n i)) (p (finRotate n (finRotate n i)))
      (hne (finRotate n i)) (hanti (finRotate n i)) 0 :=
  geodesicSO3Frame_corner_transition (hne i) (hanti i)
    (hne (finRotate n i)) (hanti (finRotate n i)) (hfold i)

/-- For any cyclic spherical `n`-gon with distinct non-antipodal consecutive vertices, the sum of
the `so3OneForm` line integrals over the `n` geodesic frame segments and `n` vertex fiber
transitions equals minus the sum of the vertex exterior angles. -/
theorem sum_pathIntegral_so3OneForm_eq_neg_sum_exteriorAngle {n : ℕ} (p : Fin n → S²)
    (hne : ∀ i, p i ≠ p (finRotate n i)) (hanti : ∀ i, p i ≠ -p (finRotate n i)) :
    ∑ i : Fin n,
        (TauCeti.pathIntegral so3OneForm.1
            (geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i)) 0 1 +
          TauCeti.pathIntegral so3OneForm.1
            (fun θ : ℝ ↦ so3CircleAction.smul (Circle.exp θ)
              (geodesicSO3Frame (p i) (p (finRotate n i)) (hne i) (hanti i) 1))
            0 (exteriorAngle (p i) (p (finRotate n i)) (p (finRotate n (finRotate n i))))) =
      -∑ i : Fin n, exteriorAngle (p ((finRotate n).symm i)) (p i) (p (finRotate n i)) := by
  simp only [pathIntegral_so3OneForm_geodesicSO3Frame, zero_add, pathIntegral_so3OneForm_corner,
    Finset.sum_neg_distrib, neg_inj]
  rw [← Equiv.sum_comp (finRotate n) fun j ↦
    exteriorAngle (p ((finRotate n).symm j)) (p j) (p (finRotate n j))]
  simp only [Equiv.symm_apply_apply]

private lemma unitCross_basis_pair {a b c : S²}
    (hcross : ofLp a.1 ⨯₃ ofLp b.1 = ofLp c.1) : unitCross a b = c.1 := by
  rw [unitCross_def, hcross, toLp_ofLp, mem_sphere_zero_iff_norm.mp c.2, inv_one, one_smul]

/-- Exterior angle at `sphereJ` of the positive octant triangle `(sphereI, sphereJ, sphereK)`. -/
@[simp]
theorem exteriorAngle_sphereI_sphereJ_sphereK :
    exteriorAngle sphereI sphereJ sphereK = Real.pi / 2 := by
  have hc1 : unitCross sphereI sphereJ = sphereK.1 := unitCross_basis_pair
    (by ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply])
  have hc2 : unitCross sphereJ sphereK = sphereI.1 := unitCross_basis_pair
    (by ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply])
  have hdet : det3 sphereI.1 sphereJ.1 sphereK.1 = 1 := by
    rw [det3_def, inner_fin3_eq]
    simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
  have hin : ⟪sphereK.1, sphereI.1⟫_ℝ = 0 := by
    rw [inner_fin3_eq]; simp [coe_sphereI, coe_sphereK]
  rw [exteriorAngle_def, hc1, hc2, hdet, hin, Real.sign_of_pos one_pos, one_mul, Real.arccos_zero]

/-- Exterior angle at `sphereK` of the positive octant triangle `(sphereI, sphereJ, sphereK)`. -/
@[simp]
theorem exteriorAngle_sphereJ_sphereK_sphereI :
    exteriorAngle sphereJ sphereK sphereI = Real.pi / 2 := by
  have hc1 : unitCross sphereJ sphereK = sphereI.1 := unitCross_basis_pair
    (by ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply])
  have hc2 : unitCross sphereK sphereI = sphereJ.1 := unitCross_basis_pair
    (by ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply])
  have hdet : det3 sphereJ.1 sphereK.1 sphereI.1 = 1 := by
    rw [det3_def, inner_fin3_eq]
    simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
  have hin : ⟪sphereI.1, sphereJ.1⟫_ℝ = 0 := by
    rw [inner_fin3_eq]; simp [coe_sphereI, coe_sphereJ]
  rw [exteriorAngle_def, hc1, hc2, hdet, hin, Real.sign_of_pos one_pos, one_mul, Real.arccos_zero]

/-- Exterior angle at `sphereI` of the positive octant triangle `(sphereI, sphereJ, sphereK)`. -/
@[simp]
theorem exteriorAngle_sphereK_sphereI_sphereJ :
    exteriorAngle sphereK sphereI sphereJ = Real.pi / 2 := by
  have hc1 : unitCross sphereK sphereI = sphereJ.1 := unitCross_basis_pair
    (by ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply])
  have hc2 : unitCross sphereI sphereJ = sphereK.1 := unitCross_basis_pair
    (by ext i; fin_cases i <;> simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply])
  have hdet : det3 sphereK.1 sphereI.1 sphereJ.1 = 1 := by
    rw [det3_def, inner_fin3_eq]
    simp [coe_sphereI, coe_sphereJ, coe_sphereK, cross_apply]
  have hin : ⟪sphereJ.1, sphereK.1⟫_ℝ = 0 := by
    rw [inner_fin3_eq]; simp [coe_sphereJ, coe_sphereK]
  rw [exteriorAngle_def, hc1, hc2, hdet, hin, Real.sign_of_pos one_pos, one_mul, Real.arccos_zero]

/-- Distinctness of consecutive vertices of `![sphereI, sphereJ, sphereK]`. -/
theorem octant_vertices_ne (i : Fin 3) :
    (![sphereI, sphereJ, sphereK] : Fin 3 → S²) i ≠
      (![sphereI, sphereJ, sphereK] : Fin 3 → S²) (finRotate 3 i) := by
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  fin_cases i
  · change sphereI ≠ ![sphereI, sphereJ, sphereK] (finRotate 3 0)
    rw [r0]; intro h
    have hc := congrFun (congrArg (fun p : S² ↦ ofLp p.1) h) 0
    simp [coe_sphereI, coe_sphereJ] at hc
  · change sphereJ ≠ ![sphereI, sphereJ, sphereK] (finRotate 3 1)
    rw [r1]; intro h
    have hc := congrFun (congrArg (fun p : S² ↦ ofLp p.1) h) 1
    simp [coe_sphereJ, coe_sphereK] at hc
  · change sphereK ≠ ![sphereI, sphereJ, sphereK] (finRotate 3 2)
    rw [r2]; intro h
    have hc := congrFun (congrArg (fun p : S² ↦ ofLp p.1) h) 0
    simp [coe_sphereK, coe_sphereI] at hc

/-- Non-antipodality of consecutive vertices of `![sphereI, sphereJ, sphereK]`. -/
theorem octant_vertices_ne_neg (i : Fin 3) :
    (![sphereI, sphereJ, sphereK] : Fin 3 → S²) i ≠
      -(![sphereI, sphereJ, sphereK] : Fin 3 → S²) (finRotate 3 i) := by
  fin_cases i
  · exact sphereI_ne_neg_sphereJ
  · exact sphereJ_ne_neg_sphereK
  · exact sphereK_ne_neg_sphereI

/-- Total `so3OneForm` line integral around the Darboux geodesic frame lift of the positive octant
triangle `![sphereI, sphereJ, sphereK]` equals `-3 * (Real.pi / 2)`. -/
theorem octant_sum_pathIntegral_so3OneForm :
    let p : Fin 3 → S² := ![sphereI, sphereJ, sphereK]
    ∑ i : Fin 3,
        (TauCeti.pathIntegral so3OneForm.1
            (geodesicSO3Frame (p i) (p (finRotate 3 i))
              (octant_vertices_ne i) (octant_vertices_ne_neg i)) 0 1 +
          TauCeti.pathIntegral so3OneForm.1
            (fun θ : ℝ ↦ so3CircleAction.smul (Circle.exp θ)
              (geodesicSO3Frame (p i) (p (finRotate 3 i))
                (octant_vertices_ne i) (octant_vertices_ne_neg i) 1))
            0 (exteriorAngle (p i) (p (finRotate 3 i)) (p (finRotate 3 (finRotate 3 i))))) =
      -3 * (Real.pi / 2) := by
  intro p
  rw [sum_pathIntegral_so3OneForm_eq_neg_sum_exteriorAngle p octant_vertices_ne
    octant_vertices_ne_neg, Fin.sum_univ_three]
  have h0 : (finRotate 3).symm 0 = 2 := by decide
  have h1 : (finRotate 3).symm 1 = 0 := by decide
  have h2 : (finRotate 3).symm 2 = 1 := by decide
  have r0 : finRotate 3 0 = 1 := by decide
  have r1 : finRotate 3 1 = 2 := by decide
  have r2 : finRotate 3 2 = 0 := by decide
  rw [h0, h1, h2, r0, r1, r2]
  simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, exteriorAngle_sphereK_sphereI_sphereJ, exteriorAngle_sphereI_sphereJ_sphereK,
    exteriorAngle_sphereJ_sphereK_sphereI]
  ring

end Papers.arxiv_2303_14555
