module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongqian Han, "Symplectic Representation
   and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\R^3$",
   arXiv:2311.18308 (arXiv:2311.18308v2), https://arxiv.org/abs/2311.18308. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2311_18308.SymplecticRep
public import TauCeti.Analysis.PDE.HeatKernel.Basic

import PaperLib.Analysis.PDE.LinearizedConvection
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Convolution.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.PDE.HeatKernel.ApproximateIdentity
import TauCeti.Analysis.PDE.HeatKernel.HeatEquation

/-!
# Cylindrical Geometry and $x_3$-Independent Flows ($\mathbb{X}_E^{2R}$, $\mathbb{X}_{NS}^{2R}$)

Formalization of the cylindrical coordinate setup and the $x_3$-independent radial solution
classes $\mathbb{X}_E^{2R}$ and $\mathbb{X}_{NS}^{2R}$ from Section 3 (and their explicit planar
Gaussian heat-kernel representation used in Section 4) of Yongqian Han, *Symplectic Representation
and Turbulent Global Solutions of Incompressible Navier-Stokes Equations in $\mathbb{R}^3$*
(`arXiv:2311.18308v2`), under standard Lean axioms.

## Main declarations

* Cylindrical geometry and $O(2)$ radiality:
  `planarProj`, `planarLift`, `cylLift`, `cylAxis`, `IsPlanarRadial`, `planarRadialLift`,
  `isPlanarRadial_iff_exists_profile`, `laplacian_comp_planarProj`.
* $x_3$-independent steady Euler class $\mathbb{X}_E^{2R}$:
  `cyl2RField`, `cyl2REulerClass`, `cyl2RCentrifugalPressure`,
  `isSteadyEulerFlow_cyl2RField`, `isSteadyEulerFlow_of_mem_cyl2REulerClass`.
* $x_3$-independent Navier–Stokes heat class $\mathbb{X}_{NS}^{2R}$:
  `IsBoundedMeasurableProfile`, `cyl2RHeatPotential`, `cyl2RHeatPotential_eq_integral`,
  `cyl2RNSFlow`, `cyl2RNSClass`, `isClassicalNavierStokesOn_cyl2RNSFlow`,
  `isClassicalNavierStokesOn_of_mem_cyl2RNSClass`,
  `cyl2RField_heatKernel_mem_cyl2REulerClass`, `cyl2RGaussianProfile`,
  `cyl2RHeatPotential_gaussianProfile`, `backward_heat_mode_not_heat_eq`.

## Source correspondence

* Section 3 (`main.tex`, lines 408–441) and Section 4 (lines
  633–659):
  * Cylindrical radius $r^2 = x_1^2 + x_2^2$ and axis $A = a e_3$:
    `planarProj`, `norm_planarProj_sq`, `cylAxis`.
  * Equation (3.1), static Euler class $\mathbb{X}_E^{2R}$:
    `cyl2RField`, `cyl2REulerClass`, `cyl2RCentrifugalPressure`, `isSteadyEulerFlow_cyl2RField`,
    `isSteadyEulerFlow_of_mem_cyl2REulerClass`.
  * Equation (3.2) and Section 4 heat-kernel formula:
    `cyl2RHeatPotential`, `cyl2RHeatPotential_eq_integral`, `cyl2RNSFlow`, `cyl2RNSClass`,
    `isClassicalNavierStokesOn_cyl2RNSFlow`, `cyl2RField_heatKernel_mem_cyl2REulerClass`.

## Formalization notes

* Equation (3.2) writes $e^{-t \nu \Delta} \Phi(r)$ with $\Delta = \partial_1^2 + \partial_2^2$,
  whereas the forward heat equation $\partial_t \varphi - \nu \Delta \varphi = 0$ ($\nu, t > 0$)
  generates $e^{+t \nu \Delta}$, matching the explicit forward Gaussian heat-kernel integral in
  Section 4 (lines 637–644). Evaluating $e^{-t \nu \Delta}$ on the eigenmode $\cos(x_1)$ of
  $-\Delta$ gives $e^{+t \nu} \cos(x_1)$, whose forward heat residual is
  $2 \nu e^{t \nu} \cos(x_1) \neq 0$ (`backward_heat_mode_not_heat_eq`).
-/

public section

noncomputable section

namespace Papers.arxiv_2311_18308

open ContinuousLinearMap EuclideanSpace Filter InnerProductSpace Laplacian MeasureTheory Metric
  PaperLib.Analysis.PDE Set TauCeti TauCeti.PDE TopologicalSpace
open IncompressibleNavierStokes (Vec3)
open scoped ContDiff Convolution Gradient Matrix Real Topology

private lemma vec2_ext {u v : EuclideanSpace ℝ (Fin 2)} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) :
    u = v := by ext i; fin_cases i <;> assumption

private lemma contDiffAt_norm_of_ne_zero' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    ContDiffAt ℝ ∞ (norm : E → ℝ) x :=
  ((contDiff_norm_sq ℝ).contDiffAt.sqrt
    (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx)).ne').congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ (Real.sqrt_sq (norm_nonneg y)).symm)

/-! ### 1. Cylindrical Geometry, Axis `A = a e₃`, and Planar Radiality -/

/-- Horizontal planar projection `(x₁, x₂, x₃) ↦ (x₁, x₂)` from `ℝ³` to `ℝ²`. -/
def planarProj (x : Vec3) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x 0, x 1]

/-- Unapplied definitional unfolding of `planarProj`. -/
theorem planarProj_def : planarProj = fun x : Vec3 ↦ WithLp.toLp 2 ![x 0, x 1] := by rfl

/-- First coordinate of `planarProj x`. -/
@[simp, grind =] theorem planarProj_apply_zero (x : Vec3) : planarProj x 0 = x 0 := by rfl

/-- Second coordinate of `planarProj x`. -/
@[simp, grind =] theorem planarProj_apply_one (x : Vec3) : planarProj x 1 = x 1 := by rfl

/-- Horizontal inclusion `(y₁, y₂) ↦ (y₁, y₂, 0)` from `ℝ²` into `ℝ³`. -/
def planarLift (y : EuclideanSpace ℝ (Fin 2)) : Vec3 := WithLp.toLp 2 ![y 0, y 1, 0]

/-- Unapplied definitional unfolding of `planarLift`. -/
theorem planarLift_def :
    planarLift = fun y : EuclideanSpace ℝ (Fin 2) ↦ WithLp.toLp 2 ![y 0, y 1, 0] := by rfl

/-- First coordinate of `planarLift y`. -/
@[simp, grind =]
theorem planarLift_apply_zero (y : EuclideanSpace ℝ (Fin 2)) : planarLift y 0 = y 0 := by rfl

/-- Second coordinate of `planarLift y`. -/
@[simp, grind =]
theorem planarLift_apply_one (y : EuclideanSpace ℝ (Fin 2)) : planarLift y 1 = y 1 := by rfl

/-- Third coordinate of `planarLift y`. -/
@[simp, grind =]
theorem planarLift_apply_two (y : EuclideanSpace ℝ (Fin 2)) : planarLift y 2 = 0 := by rfl

/-- Projecting `planarLift y` recovers `y`. -/
@[simp, grind =]
theorem planarProj_planarLift (y : EuclideanSpace ℝ (Fin 2)) :
    planarProj (planarLift y) = y := by apply vec2_ext <;> simp

private def planarProjCLM : Vec3 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 2 ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1])

private lemma planarProjCLM_eq :
    (planarProjCLM : Vec3 → EuclideanSpace ℝ (Fin 2)) = planarProj := by
  ext x i; fin_cases i <;> rfl

private def planarLiftCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] Vec3 :=
  (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![EuclideanSpace.proj 0, EuclideanSpace.proj 1, 0])

private lemma planarLiftCLM_eq :
    (planarLiftCLM : EuclideanSpace ℝ (Fin 2) → Vec3) = planarLift := by
  ext y i; fin_cases i <;> rfl

/-- Smoothness of `planarProj` of arbitrary order. -/
theorem contDiff_planarProj {n : WithTop ℕ∞} : ContDiff ℝ n planarProj := by
  rw [← planarProjCLM_eq]; exact planarProjCLM.contDiff

/-- Smoothness of `planarLift` of arbitrary order. -/
theorem contDiff_planarLift {n : WithTop ℕ∞} : ContDiff ℝ n planarLift := by
  rw [← planarLiftCLM_eq]; exact planarLiftCLM.contDiff

/-- Cylindrical radius identity `‖planarProj x‖² = x₁² + x₂²`. -/
theorem norm_planarProj_sq (x : Vec3) : ‖planarProj x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]

/-- Cylindrical domain `U × ℝ = {x ∈ ℝ³ | planarProj x ∈ U}` over a planar set `U ⊆ ℝ²`. -/
def cylLift (U : Set (EuclideanSpace ℝ (Fin 2))) : Set Vec3 := {x : Vec3 | planarProj x ∈ U}

/-- Definitional unfolding of `cylLift`. -/
theorem cylLift_def (U : Set (EuclideanSpace ℝ (Fin 2))) :
    cylLift U = {x : Vec3 | planarProj x ∈ U} := by rfl

/-- Membership in `cylLift U`. -/
@[simp, grind =]
theorem mem_cylLift {U : Set (EuclideanSpace ℝ (Fin 2))} {x : Vec3} :
    x ∈ cylLift U ↔ planarProj x ∈ U := by rfl

/-- Openness of `cylLift U` for open `U ⊆ ℝ²`. -/
theorem isOpen_cylLift {U : Set (EuclideanSpace ℝ (Fin 2))} (hU : IsOpen U) :
    IsOpen (cylLift U) :=
  hU.preimage (contDiff_planarProj (n := 0)).continuous

/-- Vertical symplectic axis vector `A = (0, 0, a) = a e₃`. -/
def cylAxis (a : ℝ) : Vec3 := WithLp.toLp 2 ![0, 0, a]

/-- Definitional unfolding of `cylAxis`. -/
theorem cylAxis_def (a : ℝ) : cylAxis a = WithLp.toLp 2 ![0, 0, a] := by rfl

/-- First coordinate of `cylAxis a`. -/
@[simp, grind =] theorem cylAxis_apply_zero (a : ℝ) : cylAxis a 0 = 0 := by rfl

/-- Second coordinate of `cylAxis a`. -/
@[simp, grind =] theorem cylAxis_apply_one (a : ℝ) : cylAxis a 1 = 0 := by rfl

/-- Third coordinate of `cylAxis a`. -/
@[simp, grind =] theorem cylAxis_apply_two (a : ℝ) : cylAxis a 2 = a := by rfl

/-- Representation `cylAxis a = a • e₃`. -/
theorem cylAxis_eq_smul_single (a : ℝ) : cylAxis a = a • EuclideanSpace.single 2 1 := by
  apply vec3_ext <;> simp

/-- Squared Euclidean norm `‖cylAxis a‖² = a²`. -/
@[simp, grind =]
theorem norm_cylAxis_sq (a : ℝ) : ‖cylAxis a‖ ^ 2 = a ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs]

/-- Orthogonal `O(2)` radiality predicate on `ℝ²`. -/
def IsPlanarRadial (F : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ∀ ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ y, F (ρ y) = F y

/-- Definitional unfolding of `IsPlanarRadial`. -/
theorem isPlanarRadial_def (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPlanarRadial F =
      (∀ ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ y, F (ρ y) = F y) := by
  rfl

/-- Equivalence characterization of `IsPlanarRadial`. -/
@[grind =]
theorem isPlanarRadial_iff {F : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPlanarRadial F ↔
      ∀ ρ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2), ∀ y, F (ρ y) = F y := by
  rfl

/-- Lift of a one-variable radial profile `Φ : ℝ → ℝ` to `y ↦ Φ ‖y‖` on `ℝ²`. -/
def planarRadialLift (Φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ := Φ ‖y‖

/-- Unapplied definitional unfolding of `planarRadialLift`. -/
theorem planarRadialLift_def (Φ : ℝ → ℝ) :
    planarRadialLift Φ = fun y : EuclideanSpace ℝ (Fin 2) ↦ Φ ‖y‖ := by rfl

/-- Pointwise evaluation of `planarRadialLift`. -/
@[grind =]
theorem planarRadialLift_apply (Φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    planarRadialLift Φ y = Φ ‖y‖ := by rfl

/-- Every `planarRadialLift Φ` is `O(2)`-invariant. -/
theorem isPlanarRadial_planarRadialLift (Φ : ℝ → ℝ) :
    IsPlanarRadial (planarRadialLift Φ) := fun ρ y ↦ by simp [planarRadialLift_apply, ρ.norm_map]

private def rotToVec2 (y : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  if hy : y = 0 then LinearIsometryEquiv.refl ℝ _
  else
    let c := y 0 / ‖y‖
    let s := y 1 / ‖y‖
    have hcs : c ^ 2 + s ^ 2 = 1 := by
      have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
      have hsq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      dsimp only [c, s]; field_simp; linarith
    { toFun := fun z ↦ WithLp.toLp 2 ![c * z 0 - s * z 1, s * z 0 + c * z 1]
      map_add' := fun z w ↦ by apply vec2_ext <;> simp <;> ring
      map_smul' := fun r z ↦ by apply vec2_ext <;> simp <;> ring
      invFun := fun z ↦ WithLp.toLp 2 ![c * z 0 + s * z 1, -s * z 0 + c * z 1]
      left_inv := fun z ↦ by
        apply vec2_ext <;> simp
        · linear_combination z 0 * hcs
        · linear_combination z 1 * hcs
      right_inv := fun z ↦ by
        apply vec2_ext <;> simp
        · linear_combination z 0 * hcs
        · linear_combination z 1 * hcs
      norm_map' := fun z ↦ by
        have h1 : ‖WithLp.toLp 2 ![c * z 0 - s * z 1, s * z 0 + c * z 1]‖ ^ 2 = ‖z‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two,
            Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
            Real.norm_eq_abs, sq_abs]
          linear_combination (z 0 ^ 2 + z 1 ^ 2) * hcs
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h1 }

private lemma rotToVec2_apply_axis (y : EuclideanSpace ℝ (Fin 2)) :
    rotToVec2 y (WithLp.toLp 2 ![‖y‖, 0]) = y := by
  dsimp only [rotToVec2]
  split_ifs with hy
  · subst hy; apply vec2_ext <;> simp
  · have hn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    apply vec2_ext <;> simp [div_mul_cancel₀ _ hn]

private def reflectUnitVec2 (u : EuclideanSpace ℝ (Fin 2)) (hu : ‖u‖ = 1) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun z := z - (2 * ⟪u, z⟫_ℝ) • u
  map_add' z w := by simp [inner_add_right, mul_add, add_smul]; abel
  map_smul' r z := by simp [inner_smul_right, mul_left_comm, smul_sub, mul_smul]
  invFun z := z - (2 * ⟪u, z⟫_ℝ) • u
  left_inv z := by
    have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [inner_sub_right, inner_smul_right, hu2, mul_one]; ext i; simp; ring
  right_inv z := by
    have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    simp only [inner_sub_right, inner_smul_right, hu2, mul_one]; ext i; simp; ring
  norm_map' z := by
    have hu2 : ⟪u, u⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hu, one_pow]
    have hsq : ‖z - (2 * ⟪u, z⟫_ℝ) • u‖ ^ 2 = ‖z‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_sub_left,
        inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, real_inner_comm z u, hu2]; simp; ring
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- `F : ℝ² → ℝ` is `O(2)`-invariant iff `F y = f ‖y‖` for some `f : ℝ → ℝ`. -/
theorem isPlanarRadial_iff_exists_profile {F : EuclideanSpace ℝ (Fin 2) → ℝ} :
    IsPlanarRadial F ↔ ∃ f : ℝ → ℝ, ∀ y, F y = f ‖y‖ := by
  refine ⟨fun hF ↦ ⟨fun r ↦ F (WithLp.toLp 2 ![r, 0]), fun y ↦ ?_⟩, fun ⟨f, hf⟩ ρ y ↦ ?_⟩
  · conv_lhs => rw [← rotToVec2_apply_axis y]
    exact hF (rotToVec2 y) _
  · rw [hf (ρ y), hf y, ρ.norm_map]

/-- Evaluation of an `O(2)`-invariant function `F` via its axis profile `r ↦ F(r, 0)`. -/
theorem IsPlanarRadial.eq_axis_profile {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : IsPlanarRadial F) (y : EuclideanSpace ℝ (Fin 2)) :
    F y = F (WithLp.toLp 2 ![‖y‖, 0]) := by
  conv_lhs => rw [← rotToVec2_apply_axis y]
  exact hF (rotToVec2 y) _

/-- Orthogonal invariance is preserved by the 2D Laplacian. -/
theorem IsPlanarRadial.laplacian {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarRadial F) :
    IsPlanarRadial (Δ F) := fun ρ y ↦ by
  have hcomp : F ∘ ρ = F := funext (hF ρ)
  rw [← Function.comp_apply (f := Δ F), ← laplacian_comp_linearIsometryEquiv_right ρ F, hcomp]

private lemma IsPlanarRadial.fderiv_apply_eq_zero_of_inner_eq_zero
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : IsPlanarRadial F)
    {y v : EuclideanSpace ℝ (Fin 2)} (hd : DifferentiableAt ℝ F y) (horth : ⟪y, v⟫_ℝ = 0) :
    fderiv ℝ F y v = 0 := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp
  · have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin 2) := (‖v‖)⁻¹ • v
    have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvn]
    let ρ := reflectUnitVec2 u hu
    have hρy : ρ y = y := by
      have huy : ⟪u, y⟫_ℝ = 0 := by
        rw [real_inner_smul_left, real_inner_comm y v, horth, mul_zero]
      simp [ρ, reflectUnitVec2, huy]
    have hρv : ρ v = -v := by
      have huv : ⟪u, v⟫_ℝ = ‖v‖ := by
        rw [real_inner_smul_left, real_inner_self_eq_norm_sq]; field_simp
      change v - (2 * ⟪u, v⟫_ℝ) • (‖v‖⁻¹ • v) = -v
      rw [huv, smul_smul, mul_assoc, mul_inv_cancel₀ hvn, mul_one]; ext i; simp; ring
    have hcomp : F ∘ ρ = F := funext (hF ρ)
    have hfd_comp : HasFDerivAt (F ∘ ρ) ((fderiv ℝ F (ρ y)).comp ρ.toContinuousLinearMap) y :=
      (hρy ▸ hd).hasFDerivAt.comp y ρ.hasFDerivAt
    have hdf : fderiv ℝ F y v = fderiv ℝ F (ρ y) (ρ v) := by
      conv_lhs => rw [← hcomp]
      rw [hfd_comp.fderiv, ContinuousLinearMap.comp_apply]; rfl
    rw [hρy, hρv, map_neg] at hdf; linarith

private lemma IsPlanarRadial.spatialGrad_eq_dslope_smul {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : IsPlanarRadial F) (hd : Differentiable ℝ F) (y : EuclideanSpace ℝ (Fin 2)) :
    let f : ℝ → ℝ := fun r ↦ F (WithLp.toLp 2 ![r, 0])
    spatialGrad F y = dslope (deriv f) 0 ‖y‖ • y := by
  intro f
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have he0_eq : ∀ r : ℝ, WithLp.toLp 2 ![r, (0 : ℝ)] = r • e0 := fun r ↦ by
    apply vec2_ext <;> simp [e0]
  have hf_deriv : ∀ r : ℝ, HasDerivAt f (fderiv ℝ F (r • e0) e0) r := fun r ↦
    ((hd (r • e0)).hasFDerivAt.comp_hasDerivAt r
      (by simpa using (hasDerivAt_id' r).smul_const e0)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp [f]; rw [he0_eq])
  have hf0 : deriv f 0 = 0 := by
    rw [(hf_deriv 0).deriv, zero_smul]
    exact hF.fderiv_apply_eq_zero_of_inner_eq_zero (hd 0) (by simp)
  rcases eq_or_ne y 0 with rfl | hy
  · apply vec2_ext <;> simp [spatialGrad_apply, partialDeriv_apply,
      hF.fderiv_apply_eq_zero_of_inner_eq_zero (hd 0)]
  · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    let yperp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-y 1, y 0]
    have horth : ⟪y, yperp⟫_ℝ = 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [yperp]; ring
    have hperp0 : -(y 1) * partialDeriv 0 F y + y 0 * partialDeriv 1 F y = 0 := by
      have hz := hF.fderiv_apply_eq_zero_of_inner_eq_zero (hd y) horth
      have hy_eq : yperp = (-y 1) • EuclideanSpace.single 0 1 +
          y 0 • EuclideanSpace.single 1 1 := by apply vec2_ext <;> simp [yperp]
      rw [hy_eq, map_add, map_smul, map_smul] at hz
      simpa [partialDeriv_apply, smul_eq_mul] using hz
    let ρ := rotToVec2 y
    have hρ_smul : ∀ s : ℝ, ρ (s • e0) = (s / ‖y‖) • y := fun s ↦ by
      rw [show s • e0 = (s / ‖y‖) • WithLp.toLp 2 ![‖y‖, (0 : ℝ)] from
        by apply vec2_ext <;> simp [e0, div_mul_cancel₀ _ hyn], map_smul, rotToVec2_apply_axis]
    have hfy : fderiv ℝ F y y = y 0 * partialDeriv 0 F y + y 1 * partialDeriv 1 F y := by
      simpa [partialDeriv_apply] using congrArg (fderiv ℝ F y)
        (show y = y 0 • EuclideanSpace.single 0 1 + y 1 • EuclideanSpace.single 1 1 from
          by apply vec2_ext <;> simp)
    have hrad : y 0 * partialDeriv 0 F y + y 1 * partialDeriv 1 F y = ‖y‖ * deriv f ‖y‖ := by
      have hfeq : ∀ s : ℝ, f s = F ((s / ‖y‖) • y) := fun s ↦ by
        dsimp [f]; rw [he0_eq, ← hF ρ (s • e0), hρ_smul]
      have hlin : HasDerivAt (fun s : ℝ ↦ (s / ‖y‖) • y) ((‖y‖)⁻¹ • y) ‖y‖ := by
        simpa [div_eq_inv_mul, mul_comm] using
          ((hasDerivAt_id' ‖y‖).const_mul (‖y‖)⁻¹).smul_const y
      have hcomp :=
        ((hd ((‖y‖ / ‖y‖) • y)).hasFDerivAt.comp_hasDerivAt ‖y‖ hlin).congr_of_eventuallyEq
          (Eventually.of_forall hfeq)
      rw [div_self hyn, one_smul] at hcomp
      have hd_eq : fderiv ℝ F y ((‖y‖)⁻¹ • y) = deriv f ‖y‖ := hcomp.deriv.symm
      rw [map_smul, smul_eq_mul, hfy] at hd_eq
      calc y 0 * partialDeriv 0 F y + y 1 * partialDeriv 1 F y
          = ‖y‖ * (‖y‖⁻¹ * (y 0 * partialDeriv 0 F y + y 1 * partialDeriv 1 F y)) := by field_simp
        _ = ‖y‖ * deriv f ‖y‖ := by rw [hd_eq]
    have hsq : y 0 ^ 2 + y 1 ^ 2 = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have hds : dslope (deriv f) 0 ‖y‖ = deriv f ‖y‖ / ‖y‖ := by
      rw [dslope_of_ne _ hyn, slope_def_field, hf0, sub_zero, sub_zero]
    apply vec2_ext <;> simp only [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul, hds]
    · have h0 : (y 0 ^ 2 + y 1 ^ 2) * partialDeriv 0 F y = y 0 * (‖y‖ * deriv f ‖y‖) := by
        linear_combination y 0 * hrad - y 1 * hperp0
      rw [hsq] at h0
      calc partialDeriv 0 F y = (‖y‖ ^ 2 * partialDeriv 0 F y) / ‖y‖ ^ 2 := by field_simp
        _ = (y 0 * (‖y‖ * deriv f ‖y‖)) / ‖y‖ ^ 2 := by rw [h0]
        _ = deriv f ‖y‖ / ‖y‖ * y 0 := by field_simp
    · have h1 : (y 0 ^ 2 + y 1 ^ 2) * partialDeriv 1 F y = y 1 * (‖y‖ * deriv f ‖y‖) := by
        linear_combination y 1 * hrad + y 0 * hperp0
      rw [hsq] at h1
      calc partialDeriv 1 F y = (‖y‖ ^ 2 * partialDeriv 1 F y) / ‖y‖ ^ 2 := by field_simp
        _ = (y 1 * (‖y‖ * deriv f ‖y‖)) / ‖y‖ ^ 2 := by rw [h1]
        _ = deriv f ‖y‖ / ‖y‖ * y 1 := by field_simp

/-! ### 2. Planar Lift Calculus and $x_3$-Independent Flows $\mathbb{X}_E^{2R}$ -/

/-- First horizontal partial derivative of `F ∘ planarProj`. -/
theorem partialDeriv_comp_planarProj_zero {F : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (planarProj x)) :
    partialDeriv 0 (F ∘ planarProj) x = partialDeriv 0 F (planarProj x) := by
  have hfd : HasFDerivAt (F ∘ planarProj) ((fderiv ℝ F (planarProj x)).comp planarProjCLM) x := by
    rw [← planarProjCLM_eq]
    exact (planarProjCLM_eq.symm ▸ hF).hasFDerivAt.comp x planarProjCLM.hasFDerivAt
  rw [partialDeriv_apply, hfd.fderiv, ContinuousLinearMap.comp_apply,
    show planarProjCLM (EuclideanSpace.single 0 1) = EuclideanSpace.single 0 1 from
      by rw [planarProjCLM_eq]; apply vec2_ext <;> simp]; rfl

/-- Second horizontal partial derivative of `F ∘ planarProj`. -/
theorem partialDeriv_comp_planarProj_one {F : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (planarProj x)) :
    partialDeriv 1 (F ∘ planarProj) x = partialDeriv 1 F (planarProj x) := by
  have hfd : HasFDerivAt (F ∘ planarProj) ((fderiv ℝ F (planarProj x)).comp planarProjCLM) x := by
    rw [← planarProjCLM_eq]
    exact (planarProjCLM_eq.symm ▸ hF).hasFDerivAt.comp x planarProjCLM.hasFDerivAt
  rw [partialDeriv_apply, hfd.fderiv, ContinuousLinearMap.comp_apply,
    show planarProjCLM (EuclideanSpace.single 1 1) = EuclideanSpace.single 1 1 from
      by rw [planarProjCLM_eq]; apply vec2_ext <;> simp]; rfl

/-- Vertical partial derivative of `F ∘ planarProj` vanishes identically. -/
theorem partialDeriv_comp_planarProj_two {F : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (planarProj x)) :
    partialDeriv 2 (F ∘ planarProj) x = 0 := by
  have hfd : HasFDerivAt (F ∘ planarProj) ((fderiv ℝ F (planarProj x)).comp planarProjCLM) x := by
    rw [← planarProjCLM_eq]
    exact (planarProjCLM_eq.symm ▸ hF).hasFDerivAt.comp x planarProjCLM.hasFDerivAt
  rw [partialDeriv_apply, hfd.fderiv, ContinuousLinearMap.comp_apply,
    show planarProjCLM (EuclideanSpace.single 2 1) = 0 from
      by rw [planarProjCLM_eq]; apply vec2_ext <;> simp, map_zero]

/-- The 3D Laplacian of a lifted planar function `F ∘ planarProj` equals the 2D Laplacian `Δ F`. -/
theorem laplacian_comp_planarProj {F : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hF : ContDiffAt ℝ 2 F (planarProj x)) :
    Δ (F ∘ planarProj) x = Δ F (planarProj x) := by
  have hcomp : ContDiffAt ℝ 2 (F ∘ planarProj) x :=
    hF.comp x contDiff_planarProj.contDiffAt
  have hev : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 F (planarProj z) :=
    (contDiff_planarProj (n := 0)).continuous.continuousAt.eventually (hF.eventually (by simp))
  have hp0 : partialDeriv 0 (F ∘ planarProj) =ᶠ[𝓝 x] (partialDeriv 0 F) ∘ planarProj :=
    hev.mono fun z hz ↦ partialDeriv_comp_planarProj_zero (hz.differentiableAt (by norm_num))
  have hp1 : partialDeriv 1 (F ∘ planarProj) =ᶠ[𝓝 x] (partialDeriv 1 F) ∘ planarProj :=
    hev.mono fun z hz ↦ partialDeriv_comp_planarProj_one (hz.differentiableAt (by norm_num))
  have hp2 : partialDeriv 2 (F ∘ planarProj) =ᶠ[𝓝 x] 0 :=
    hev.mono fun z hz ↦ partialDeriv_comp_planarProj_two (hz.differentiableAt (by norm_num))
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hcomp,
    laplacian_eq_sum_partialDeriv_of_contDiffAt hF, Fin.sum_univ_three, Fin.sum_univ_two,
    partialDeriv_congr_nhds 0 hp0, partialDeriv_congr_nhds 1 hp1, partialDeriv_congr_nhds 2 hp2,
    partialDeriv_zero, add_zero,
    partialDeriv_comp_planarProj_zero ((hF.partialDeriv (m := 1) (by norm_num) 0).differentiableAt
      one_ne_zero),
    partialDeriv_comp_planarProj_one ((hF.partialDeriv (m := 1) (by norm_num) 1).differentiableAt
      one_ne_zero)]

/-- Explicit coordinates of `{cylAxis a × ∇}(F ∘ planarProj)` on `ℝ³`. -/
theorem symplecticOp1_cylAxis_comp_planarProj (a : ℝ) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : Vec3} (hF : DifferentiableAt ℝ F (planarProj x)) :
    symplecticOp1 (cylAxis a) (F ∘ planarProj) x =
      WithLp.toLp 2
        ![-a * partialDeriv 1 F (planarProj x), a * partialDeriv 0 F (planarProj x), 0] := by
  apply vec3_ext <;>
    simp [symplecticOp1_apply, partialDeriv_comp_planarProj_zero hF,
      partialDeriv_comp_planarProj_one hF, partialDeriv_comp_planarProj_two hF]

/-- Explicit coordinates of `{(cylAxis a × ∇) × ∇}(G ∘ planarProj)` on `ℝ³`. -/
theorem symplecticOp2_cylAxis_comp_planarProj (a : ℝ) {G : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : Vec3} (hG : ContDiffAt ℝ 2 G (planarProj x)) :
    symplecticOp2 (cylAxis a) (G ∘ planarProj) x =
      WithLp.toLp 2 ![0, 0, -a * Δ G (planarProj x)] := by
  have hcomp : ContDiffAt ℝ 2 (G ∘ planarProj) x :=
    hG.comp x contDiff_planarProj.contDiffAt
  have hev : (fun z ↦ ⟪cylAxis a, spatialGrad (G ∘ planarProj) z⟫_ℝ) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [(contDiff_planarProj (n := 0)).continuous.continuousAt.eventually
      (hG.eventually (by simp))] with z hz
    rw [PiLp.inner_apply, Fin.sum_univ_three]
    simp [spatialGrad_apply, partialDeriv_comp_planarProj_two (hz.differentiableAt (by norm_num))]
  rw [symplecticOp2_eq_spatialGrad_sub_laplacian (cylAxis a) hcomp,
    spatialGrad_congr_nhds hev, spatialGrad_const, zero_sub, laplacian_comp_planarProj hG]
  apply vec3_ext <;> simp [mul_comm]

/-- Velocity field `{cylAxis a × ∇}(F ∘ planarProj) + {(cylAxis a × ∇) × ∇}(G ∘ planarProj)`
associated with planar potentials `F, G : ℝ² → ℝ`. -/
def cyl2RField (a : ℝ) (F G : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) : Vec3 :=
  symplecticOp1 (cylAxis a) (F ∘ planarProj) x + symplecticOp2 (cylAxis a) (G ∘ planarProj) x

/-- Definitional unfolding of `cyl2RField`. -/
theorem cyl2RField_def (a : ℝ) (F G : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    cyl2RField a F G x =
      symplecticOp1 (cylAxis a) (F ∘ planarProj) x +
        symplecticOp2 (cylAxis a) (G ∘ planarProj) x := by rfl

/-- Explicit coordinate formula for `cyl2RField a F G x`. -/
theorem cyl2RField_eq_coords (a : ℝ) {F G : EuclideanSpace ℝ (Fin 2) → ℝ} {x : Vec3}
    (hF : DifferentiableAt ℝ F (planarProj x)) (hG : ContDiffAt ℝ 2 G (planarProj x)) :
    cyl2RField a F G x =
      WithLp.toLp 2
        ![-a * partialDeriv 1 F (planarProj x),
          a * partialDeriv 0 F (planarProj x),
          -a * Δ G (planarProj x)] := by
  rw [cyl2RField_def, symplecticOp1_cylAxis_comp_planarProj a hF,
    symplecticOp2_cylAxis_comp_planarProj a hG]
  apply vec3_ext <;> simp

/-- Smoothness of `cyl2RField a F G` when `F` is `C^{m+1}` and `G` is `C^{m+2}` on `ℝ²`. -/
theorem contDiff_cyl2RField {m : WithTop ℕ∞} (a : ℝ) {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ (m + 1) F) (hG : ContDiff ℝ (m + 2) G) :
    ContDiff ℝ m (cyl2RField a F G) := by
  have heq : cyl2RField a F G = fun x ↦ WithLp.toLp 2
      ![-a * partialDeriv 1 F (planarProj x),
        a * partialDeriv 0 F (planarProj x),
        -a * Δ G (planarProj x)] :=
    funext fun x ↦ cyl2RField_eq_coords a
      ((hF.of_le (le_add_of_nonneg_left zero_le)).differentiable one_ne_zero (planarProj x))
      ((hG.of_le (le_add_of_nonneg_left zero_le)).contDiffAt)
  rw [heq]
  have hΔG : ContDiff ℝ m (Δ G) := by
    rw [show Δ G = fun y ↦ ∑ j : Fin 2, partialDeriv j (partialDeriv j G) y from funext fun y ↦
      laplacian_eq_sum_partialDeriv_of_contDiffAt
        ((hG.of_le (le_add_of_nonneg_left zero_le)).contDiffAt)]
    refine ContDiff.sum fun j _ ↦ ?_
    have hm1 : (m + 1) + 1 ≤ m + 2 := by rw [add_assoc]; rfl
    exact (hG.partialDeriv hm1 j).partialDeriv le_rfl j
  refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact contDiff_const.mul ((hF.partialDeriv le_rfl 1).comp contDiff_planarProj)
  · exact contDiff_const.mul ((hF.partialDeriv le_rfl 0).comp contDiff_planarProj)
  · exact contDiff_const.mul (hΔG.comp contDiff_planarProj)

/-- Centrifugal pressure balancing the azimuthal swirl of `cyl2RField a F G`. -/
def cyl2RCentrifugalPressure (a : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) : ℝ :=
  let f : ℝ → ℝ := fun r ↦ F (WithLp.toLp 2 ![r, 0])
  a ^ 2 * ∫ s in (0 : ℝ)..‖planarProj x‖, s * dslope (deriv f) 0 s ^ 2

/-- Definitional unfolding of `cyl2RCentrifugalPressure`. -/
theorem cyl2RCentrifugalPressure_def (a : ℝ) (F : EuclideanSpace ℝ (Fin 2) → ℝ) (x : Vec3) :
    cyl2RCentrifugalPressure a F x =
      a ^ 2 * ∫ s in (0 : ℝ)..‖planarProj x‖,
        s * dslope (deriv (fun r ↦ F (WithLp.toLp 2 ![r, 0]))) 0 s ^ 2 := by rfl

private lemma hasFDerivAt_radial_centrifugal_integral {α : ℝ → ℝ} (hα : Continuous α)
    (y : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ ∫ s in (0 : ℝ)..‖z‖, s * α s ^ 2)
      ((α ‖y‖ ^ 2) • innerSL ℝ y) y := by
  let g : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, s * α s ^ 2
  have hg_cont : Continuous fun s : ℝ ↦ s * α s ^ 2 := continuous_id.mul (hα.pow 2)
  have hg_deriv : ∀ r : ℝ, HasDerivAt g (r * α r ^ 2) r := fun r ↦
    (hg_cont.integral_hasStrictDerivAt 0 r).hasDerivAt
  rcases eq_or_ne y 0 with rfl | hy
  · simp only [norm_zero, map_zero, smul_zero]
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro ε hε
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hα.pow 2).continuousOn
    let M : ℝ := max C 1
    have hMpos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
    filter_upwards [Metric.ball_mem_nhds (0 : EuclideanSpace ℝ (Fin 2))
      (lt_min zero_lt_one (div_pos hε hMpos))] with z hz
    rw [mem_ball_zero_iff] at hz
    have hz1 : ‖z‖ < 1 := (lt_min_iff.mp hz).1
    have hzε : ‖z‖ < ε / M := (lt_min_iff.mp hz).2
    have hg0 : ∫ s in (0 : ℝ)..‖(0 : EuclideanSpace ℝ (Fin 2))‖, s * α s ^ 2 = 0 := by simp
    simp only [zero_add, hg0, sub_zero, zero_apply]
    have hbound : ∀ s ∈ Set.uIoc 0 ‖z‖, ‖s * α s ^ 2‖ ≤ ‖z‖ * M := fun s hs ↦ by
      rw [Set.uIoc_of_le (norm_nonneg z)] at hs
      have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.trans hz1.le⟩
      rw [norm_mul, Real.norm_of_nonneg hs.1.le]
      exact mul_le_mul hs.2 ((hC s hsIcc).trans (le_max_left C 1)) (norm_nonneg _) (norm_nonneg _)
    have hint := intervalIntegral.norm_integral_le_of_norm_le_const hbound
    rw [sub_zero, abs_of_nonneg (norm_nonneg z)] at hint
    have hMz : M * ‖z‖ ≤ ε := by have := (lt_div_iff₀ hMpos).mp hzε; linarith
    calc ‖∫ s in (0 : ℝ)..‖z‖, s * α s ^ 2‖ ≤ ‖z‖ * M * ‖z‖ := hint
      _ = (M * ‖z‖) * ‖z‖ := by ring
      _ ≤ ε * ‖z‖ := mul_le_mul_of_nonneg_right hMz (norm_nonneg z)
  · have hypos : 0 < ‖y‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hy)
    have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    have hfd_norm : HasFDerivAt (norm : EuclideanSpace ℝ (Fin 2) → ℝ)
        ((2 * ‖y‖)⁻¹ • (2 • innerSL ℝ y)) y := by
      have hcomp := (Real.hasDerivAt_sqrt hypos.ne').comp_hasFDerivAt y
        (hasStrictFDerivAt_norm_sq y).hasFDerivAt
      rw [Real.sqrt_sq (norm_nonneg y), one_div] at hcomp
      exact hcomp.congr_of_eventuallyEq
        (Eventually.of_forall fun z ↦ (Real.sqrt_sq (norm_nonneg z)).symm)
    refine ((hg_deriv ‖y‖).comp_hasFDerivAt y hfd_norm).congr_fderiv ?_
    ext v; simp only [smul_apply, smul_eq_mul]; field_simp; ring

private lemma contDiff_axis_profile {n : WithTop ℕ∞} {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ n F) :
    ContDiff ℝ n (fun r : ℝ ↦ F (WithLp.toLp 2 ![r, 0])) := by
  have hlin : (fun r : ℝ ↦ F (WithLp.toLp 2 ![r, 0])) =
      F ∘ fun r : ℝ ↦ r • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    funext fun r ↦ congrArg F (by apply vec2_ext <;> simp)
  rw [hlin]
  exact hF.comp (contDiff_id.smul contDiff_const)

private lemma differentiable_and_gradient_cyl2RCentrifugalPressure (a : ℝ)
    {F : EuclideanSpace ℝ (Fin 2) → ℝ} (hF : ContDiff ℝ 2 F) :
    let f : ℝ → ℝ := fun r ↦ F (WithLp.toLp 2 ![r, 0])
    Differentiable ℝ (cyl2RCentrifugalPressure a F) ∧
      ∀ x : Vec3, ∇ (cyl2RCentrifugalPressure a F) x =
        (a ^ 2 * dslope (deriv f) 0 ‖planarProj x‖ ^ 2) • planarLift (planarProj x) := by
  intro f
  have hf_cd : ContDiff ℝ (1 + 1) f := by
    change ContDiff ℝ 2 (fun r ↦ F (WithLp.toLp 2 ![r, 0]))
    exact contDiff_axis_profile hF
  have hdf_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf_cd).2.2
  have hα_cont : Continuous (dslope (deriv f) 0) :=
    continuousOn_univ.mp
      ((continuousOn_dslope univ_mem).mpr
        ⟨hdf_cd.continuous.continuousOn, hdf_cd.differentiable one_ne_zero 0⟩)
  have hfd_P : ∀ x : Vec3, HasFDerivAt (cyl2RCentrifugalPressure a F)
      ((a ^ 2 * dslope (deriv f) 0 ‖planarProj x‖ ^ 2) •
        (innerSL ℝ (planarProj x)).comp planarProjCLM) x := fun x ↦ by
    have h1 := (hasFDerivAt_radial_centrifugal_integral hα_cont (planarProj x)).const_mul (a ^ 2)
    have h2 : HasFDerivAt (cyl2RCentrifugalPressure a F)
        (((a ^ 2) • (dslope (deriv f) 0 ‖planarProjCLM x‖ ^ 2 •
          innerSL ℝ (planarProjCLM x))).comp planarProjCLM) x := by
      have hc := (planarProjCLM_eq.symm ▸ h1).comp x planarProjCLM.hasFDerivAt
      exact hc.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
        simp [cyl2RCentrifugalPressure_def, planarProjCLM_eq, f])
    exact h2.congr_fderiv (by ext v; simp [planarProjCLM_eq, mul_assoc])
  refine ⟨fun x ↦ (hfd_P x).differentiableAt, fun x ↦ ext_inner_right ℝ fun v ↦ ?_⟩
  rw [gradient, InnerProductSpace.toDual_symm_apply, (hfd_P x).fderiv]
  simp only [smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    planarProjCLM_eq, smul_eq_mul, real_inner_smul_left]
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_three]
  simp

private lemma directionalConvection_cyl2RField_self (a : ℝ)
    {F G : EuclideanSpace ℝ (Fin 2) → ℝ} (hFrad : IsPlanarRadial F) (hGrad : IsPlanarRadial G)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 3 G) (x : Vec3) :
    let f : ℝ → ℝ := fun r ↦ F (WithLp.toLp 2 ![r, 0])
    directionalConvection (cyl2RField a F G) (cyl2RField a F G) x =
      -((a ^ 2 * dslope (deriv f) 0 ‖planarProj x‖ ^ 2) • planarLift (planarProj x)) := by
  intro f
  let u := cyl2RField a F G
  have hu_cd : ContDiff ℝ 1 u :=
    contDiff_cyl2RField (m := 1) a (hF.of_le (by norm_num)) (hG.of_le (by norm_num))
  have hu_diff : DifferentiableAt ℝ u x := hu_cd.differentiable one_ne_zero x
  let y := planarProj x
  have hF_diff : Differentiable ℝ F := hF.differentiable (by norm_num)
  have hΔG_cd : ContDiff ℝ 1 (Δ G) := by
    rw [show Δ G = fun w ↦ ∑ j : Fin 2, partialDeriv j (partialDeriv j G) w from funext fun w ↦
      laplacian_eq_sum_partialDeriv_of_contDiffAt ((hG.of_le (by norm_num)).contDiffAt)]
    exact ContDiff.sum fun j _ ↦ (hG.partialDeriv (m := 2) (by norm_num) j).partialDeriv le_rfl j
  have hu_eq : ∀ z : Vec3, u z = WithLp.toLp 2
      ![-a * partialDeriv 1 F (planarProj z),
        a * partialDeriv 0 F (planarProj z),
        -a * Δ G (planarProj z)] := fun z ↦
    cyl2RField_eq_coords a (hF_diff (planarProj z)) ((hG.of_le (by norm_num)).contDiffAt)
  have hp2_zero : ∀ i : Fin 3, partialDeriv 2 (fun z ↦ u z i) x = 0 := fun i ↦ by
    fin_cases i
    · change partialDeriv 2 (fun z ↦ u z 0) x = 0
      rw [show (fun z ↦ u z 0) = (fun w ↦ -a * partialDeriv 1 F w) ∘ planarProj from
        funext fun z ↦ by rw [hu_eq z]; rfl]
      exact partialDeriv_comp_planarProj_two
        (((hF.partialDeriv (m := 1) (by norm_num) 1).differentiable one_ne_zero y).const_mul (-a))
    · change partialDeriv 2 (fun z ↦ u z 1) x = 0
      rw [show (fun z ↦ u z 1) = (fun w ↦ a * partialDeriv 0 F w) ∘ planarProj from
        funext fun z ↦ by rw [hu_eq z]; rfl]
      exact partialDeriv_comp_planarProj_two
        (((hF.partialDeriv (m := 1) (by norm_num) 0).differentiable one_ne_zero y).const_mul a)
    · change partialDeriv 2 (fun z ↦ u z 2) x = 0
      rw [show (fun z ↦ u z 2) = (fun w ↦ -a * Δ G w) ∘ planarProj from
        funext fun z ↦ by rw [hu_eq z]; rfl]
      exact partialDeriv_comp_planarProj_two ((hΔG_cd.differentiable one_ne_zero y).const_mul (-a))
  rcases eq_or_ne y 0 with hy0 | hy
  · have hgrad0 := hFrad.spatialGrad_eq_dslope_smul hF_diff 0
    have hpF0 : partialDeriv 0 F 0 = 0 := by
      dsimp only at hgrad0; simpa [spatialGrad_apply] using congrArg (· 0) hgrad0
    have hpF1 : partialDeriv 1 F 0 = 0 := by
      dsimp only at hgrad0; simpa [spatialGrad_apply] using congrArg (· 1) hgrad0
    have hu0 : u x 0 = 0 := by rw [hu_eq x]; change -a * partialDeriv 1 F y = 0; simp [hy0, hpF1]
    have hu1 : u x 1 = 0 := by rw [hu_eq x]; change a * partialDeriv 0 F y = 0; simp [hy0, hpF0]
    apply vec3_ext
    · rw [directionalConvection_coord_apply hu_diff, Fin.sum_univ_three, hu0, hu1, hp2_zero 0]
      change _ = -((a ^ 2 * dslope (deriv f) 0 ‖y‖ ^ 2) • planarLift y) 0; simp [hy0]
    · rw [directionalConvection_coord_apply hu_diff, Fin.sum_univ_three, hu0, hu1, hp2_zero 1]
      change _ = -((a ^ 2 * dslope (deriv f) 0 ‖y‖ ^ 2) • planarLift y) 1; simp [hy0]
    · rw [directionalConvection_coord_apply hu_diff, Fin.sum_univ_three, hu0, hu1, hp2_zero 2]
      change _ = -((a ^ 2 * dslope (deriv f) 0 ‖y‖ ^ 2) • planarLift y) 2; simp
  · have hyn : ‖y‖ ≠ 0 := norm_ne_zero_iff.mpr hy
    let α : ℝ → ℝ := dslope (deriv f) 0
    let β : EuclideanSpace ℝ (Fin 2) → ℝ := fun w ↦ deriv f ‖w‖ / ‖w‖
    have hf_cd : ContDiff ℝ (1 + 1) f := by
      change ContDiff ℝ 2 (fun r ↦ F (WithLp.toLp 2 ![r, 0]))
      exact contDiff_axis_profile hF
    have hdf_cd : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf_cd).2.2
    have hf0 : deriv f 0 = 0 := by
      let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
      have h0 := hFrad.fderiv_apply_eq_zero_of_inner_eq_zero (hF_diff 0) (v := e0) (by simp)
      have hl : HasDerivAt (fun r : ℝ ↦ r • e0) e0 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).smul_const e0
      have hd0 : HasDerivAt f (fderiv ℝ F 0 e0) 0 := by
        have hc := (hF_diff (0 • e0)).hasFDerivAt.comp_hasDerivAt 0 hl
        rw [zero_smul] at hc
        exact hc.congr_of_eventuallyEq
          (Eventually.of_forall fun r ↦ by dsimp [f]; congr 1; apply vec2_ext <;> simp [e0])
      rw [hd0.deriv, h0]
    have hβ_diff : DifferentiableAt ℝ β y := by
      have hnorm_cd := (contDiffAt_norm_of_ne_zero' hy).of_le (m := 1) (by simp)
      exact ((hdf_cd.contDiffAt.comp y hnorm_cd).div hnorm_cd hyn).differentiableAt one_ne_zero
    have hβ_rad : IsPlanarRadial β := fun ρ w ↦ by dsimp [β]; rw [ρ.norm_map]
    have hβ_perp : -(y 1) * partialDeriv 0 β y + y 0 * partialDeriv 1 β y = 0 := by
      let yperp : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-y 1, y 0]
      have horth : ⟪y, yperp⟫_ℝ = 0 := by
        rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [yperp]; ring
      have hz := hβ_rad.fderiv_apply_eq_zero_of_inner_eq_zero hβ_diff horth
      rw [show yperp = (-y 1) • EuclideanSpace.single 0 1 + y 0 • EuclideanSpace.single 1 1 from
        by apply vec2_ext <;> simp [yperp], map_add, map_smul, map_smul] at hz
      simpa [partialDeriv_apply, smul_eq_mul] using hz
    have hα_eq_β : (fun w ↦ α ‖w‖) =ᶠ[𝓝 y] β := by
      filter_upwards [eventually_ne_nhds hy] with w hw
      dsimp [α, β]
      rw [dslope_of_ne _ (norm_ne_zero_iff.mpr hw), slope_def_field, hf0, sub_zero, sub_zero]
    have hpF0_ev : partialDeriv 0 F =ᶠ[𝓝 y] fun w ↦ β w * w 0 :=
      hα_eq_β.mono fun w hw ↦ by
        have hg := hFrad.spatialGrad_eq_dslope_smul hF_diff w
        dsimp only at hg
        have hg0 := congrArg (· 0) hg
        simp only [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul] at hg0
        exact hg0.trans (congrArg (· * w 0) hw)
    have hpF1_ev : partialDeriv 1 F =ᶠ[𝓝 y] fun w ↦ β w * w 1 :=
      hα_eq_β.mono fun w hw ↦ by
        have hg := hFrad.spatialGrad_eq_dslope_smul hF_diff w
        dsimp only at hg
        have hg1 := congrArg (· 1) hg
        simp only [spatialGrad_apply, PiLp.smul_apply, smul_eq_mul] at hg1
        exact hg1.trans (congrArg (· * w 1) hw)
    have hu0_val : u x 0 = -a * (β y * y 1) := by
      rw [hu_eq x]; change -a * partialDeriv 1 F y = _; rw [Filter.EventuallyEq.eq_of_nhds hpF1_ev]
    have hu1_val : u x 1 = a * (β y * y 0) := by
      rw [hu_eq x]; change a * partialDeriv 0 F y = _; rw [Filter.EventuallyEq.eq_of_nhds hpF0_ev]
    have hfn_u0 : (fun z ↦ u z 0) = (fun w ↦ -a * partialDeriv 1 F w) ∘ planarProj :=
      funext fun z ↦ by rw [hu_eq z]; rfl
    have hfn_u1 : (fun z ↦ u z 1) = (fun w ↦ a * partialDeriv 0 F w) ∘ planarProj :=
      funext fun z ↦ by rw [hu_eq z]; rfl
    have hev_u0 : (fun w ↦ -a * partialDeriv 1 F w) =ᶠ[𝓝 y] fun w ↦ -a * (β w * w 1) :=
      hpF1_ev.mono fun w hw ↦ congrArg (-a * ·) hw
    have hev_u1 : (fun w ↦ a * partialDeriv 0 F w) =ᶠ[𝓝 y] fun w ↦ a * (β w * w 0) :=
      hpF0_ev.mono fun w hw ↦ congrArg (a * ·) hw
    have hd1 :=
      ((hF.partialDeriv (m := 1) (by norm_num) 1).differentiable one_ne_zero y).const_mul (-a)
    have hd0 :=
      ((hF.partialDeriv (m := 1) (by norm_num) 0).differentiable one_ne_zero y).const_mul a
    have hd_0_0 : partialDeriv 0 (fun z ↦ u z 0) x =
        partialDeriv 0 (fun w ↦ -a * (β w * w 1)) y := by
      rw [hfn_u0, partialDeriv_comp_planarProj_zero hd1, partialDeriv_congr_nhds 0 hev_u0]
    have hd_1_0 : partialDeriv 1 (fun z ↦ u z 0) x =
        partialDeriv 1 (fun w ↦ -a * (β w * w 1)) y := by
      rw [hfn_u0, partialDeriv_comp_planarProj_one hd1, partialDeriv_congr_nhds 1 hev_u0]
    have hd_0_1 : partialDeriv 0 (fun z ↦ u z 1) x =
        partialDeriv 0 (fun w ↦ a * (β w * w 0)) y := by
      rw [hfn_u1, partialDeriv_comp_planarProj_zero hd0, partialDeriv_congr_nhds 0 hev_u1]
    have hd_1_1 : partialDeriv 1 (fun z ↦ u z 1) x =
        partialDeriv 1 (fun w ↦ a * (β w * w 0)) y := by
      rw [hfn_u1, partialDeriv_comp_planarProj_one hd0, partialDeriv_congr_nhds 1 hev_u1]
    have hw0_diff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
    have hw1_diff : DifferentiableAt ℝ (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
    have hp_prod : ∀ (j : Fin 2) (c : ℝ) (coord : EuclideanSpace ℝ (Fin 2) → ℝ),
        DifferentiableAt ℝ coord y →
        partialDeriv j (fun w ↦ c * (β w * coord w)) y =
          c * (partialDeriv j β y * coord y + β y * partialDeriv j coord y) :=
      fun j c coord hcd ↦ by
        rw [show (fun w ↦ c * (β w * coord w)) = fun w ↦ c • (β w * coord w) from rfl,
          partialDeriv_const_smul j c (hβ_diff.fun_mul hcd),
          show (fun w ↦ β w * coord w) = fun w ↦ β w • coord w from rfl,
          partialDeriv_fun_smul j hβ_diff hcd]
        simp [smul_eq_mul]
    have hp_w00 : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y = 1 := by
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y (EuclideanSpace.single 0 1) = 1
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv]; simp
    have hp_w10 : partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) y = 0 := by
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) y (EuclideanSpace.single 1 1) = 0
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).fderiv]; simp
    have hp_w01 : partialDeriv 0 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) y = 0 := by
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y (EuclideanSpace.single 0 1) = 0
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv]; simp
    have hp_w11 : partialDeriv 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) y = 1 := by
      change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y (EuclideanSpace.single 1 1) = 1
      rw [(EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).fderiv]; simp
    have hΔG_grad := hGrad.laplacian.spatialGrad_eq_dslope_smul
      (hΔG_cd.differentiable one_ne_zero) y
    dsimp only at hΔG_grad
    have hd_coord2_0 : partialDeriv 0 (fun z ↦ u z 2) x = -a * partialDeriv 0 (Δ G) y := by
      rw [show (fun z ↦ u z 2) = (fun w ↦ -a * Δ G w) ∘ planarProj from
          funext fun z ↦ by rw [hu_eq z]; rfl,
        partialDeriv_comp_planarProj_zero ((hΔG_cd.differentiable one_ne_zero y).const_mul (-a)),
        show (fun w ↦ -a * Δ G w) = fun w ↦ (-a) • Δ G w from rfl,
        partialDeriv_const_smul 0 (-a) (hΔG_cd.differentiable one_ne_zero y),
        smul_eq_mul]
    have hd_coord2_1 : partialDeriv 1 (fun z ↦ u z 2) x = -a * partialDeriv 1 (Δ G) y := by
      rw [show (fun z ↦ u z 2) = (fun w ↦ -a * Δ G w) ∘ planarProj from
          funext fun z ↦ by rw [hu_eq z]; rfl,
        partialDeriv_comp_planarProj_one ((hΔG_cd.differentiable one_ne_zero y).const_mul (-a)),
        show (fun w ↦ -a * Δ G w) = fun w ↦ (-a) • Δ G w from rfl,
        partialDeriv_const_smul 1 (-a) (hΔG_cd.differentiable one_ne_zero y),
        smul_eq_mul]
    have hΔG0 : partialDeriv 0 (Δ G) y =
        dslope (deriv fun r ↦ Δ G (WithLp.toLp 2 ![r, 0])) 0 ‖y‖ * y 0 := by
      simpa [spatialGrad_apply] using congrArg (· 0) hΔG_grad
    have hΔG1 : partialDeriv 1 (Δ G) y =
        dslope (deriv fun r ↦ Δ G (WithLp.toLp 2 ![r, 0])) 0 ‖y‖ * y 1 := by
      simpa [spatialGrad_apply] using congrArg (· 1) hΔG_grad
    have hα_at : α ‖y‖ = β y := Filter.EventuallyEq.eq_of_nhds hα_eq_β
    apply vec3_ext
    · rw [directionalConvection_coord_apply hu_diff, Fin.sum_univ_three, hu0_val, hu1_val,
        hp2_zero 0, mul_zero, add_zero, hd_0_0, hd_1_0,
        hp_prod 0 (-a) _ hw1_diff, hp_prod 1 (-a) _ hw1_diff, hp_w01, hp_w11]
      simp only [PiLp.neg_apply, PiLp.smul_apply, planarLift_apply_zero, smul_eq_mul]
      change _ = -(a ^ 2 * α ‖y‖ ^ 2 * y 0); rw [hα_at]
      linear_combination -(a ^ 2 * β y * y 1) * hβ_perp
    · rw [directionalConvection_coord_apply hu_diff, Fin.sum_univ_three, hu0_val, hu1_val,
        hp2_zero 1, mul_zero, add_zero, hd_0_1, hd_1_1,
        hp_prod 0 a _ hw0_diff, hp_prod 1 a _ hw0_diff, hp_w00, hp_w10]
      simp only [PiLp.neg_apply, PiLp.smul_apply, planarLift_apply_one, smul_eq_mul]
      change _ = -(a ^ 2 * α ‖y‖ ^ 2 * y 1); rw [hα_at]
      linear_combination (a ^ 2 * β y * y 0) * hβ_perp
    · rw [directionalConvection_coord_apply hu_diff, Fin.sum_univ_three, hu0_val, hu1_val,
        hp2_zero 2, mul_zero, add_zero, hd_coord2_0, hd_coord2_1, hΔG0, hΔG1]
      simp only [PiLp.neg_apply, PiLp.smul_apply, planarLift_apply_two, smul_eq_mul]
      ring

/-- Every `O(2)`-radial `C²`/`C³` pair `(F, G)` on `ℝ²` yields a global classical steady
incompressible Euler flow `(cyl2RField a F G, cyl2RCentrifugalPressure a F)` on all of `ℝ³`. -/
theorem isSteadyEulerFlow_cyl2RField (a : ℝ) {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hFrad : IsPlanarRadial F) (hGrad : IsPlanarRadial G)
    (hF : ContDiff ℝ 2 F) (hG : ContDiff ℝ 3 G) :
    IsSteadyEulerFlow (cyl2RField a F G) (cyl2RCentrifugalPressure a F) := by
  have hu_cd : ContDiff ℝ 1 (cyl2RField a F G) :=
    contDiff_cyl2RField (m := 1) a (hF.of_le (by norm_num)) (hG.of_le (by norm_num))
  have hu_diff : Differentiable ℝ (cyl2RField a F G) := hu_cd.differentiable one_ne_zero
  obtain ⟨hP_diff, hP_grad⟩ := differentiable_and_gradient_cyl2RCentrifugalPressure a hF
  rw [isSteadyEulerFlow_def, isSteadyEulerFlowOn_iff]
  refine ⟨hu_diff.differentiableOn, hP_diff.differentiableOn,
    ⟨hu_diff.differentiableOn, fun x _ ↦ ?_⟩, fun x _ ↦ ?_⟩
  · rw [← spatialDiv_eq_pointwiseDiv (hu_diff x)]
    exact spatialDiv_symplecticRep12 (cylAxis a)
      (hF.contDiffAt.comp x contDiff_planarProj.contDiffAt)
      (hG.contDiffAt.comp x contDiff_planarProj.contDiffAt)
  · rw [directionalConvection_cyl2RField_self a hFrad hGrad hF hG x, hP_grad x]

/-- Solution class `𝕏_E^{2R}` of `x₃`-independent cylindrical static Euler velocity fields. -/
def cyl2REulerClass (a : ℝ) : Set (Vec3 → Vec3) :=
  {u | ∃ Φ Ψ : ℝ → ℝ, ContDiff ℝ 2 (planarRadialLift Φ) ∧ ContDiff ℝ 3 (planarRadialLift Ψ) ∧
    u = cyl2RField a (planarRadialLift Φ) (planarRadialLift Ψ)}

/-- Definitional unfolding of `cyl2REulerClass`. -/
theorem cyl2REulerClass_def (a : ℝ) :
    cyl2REulerClass a = {u | ∃ Φ Ψ : ℝ → ℝ, ContDiff ℝ 2 (planarRadialLift Φ) ∧
      ContDiff ℝ 3 (planarRadialLift Ψ) ∧
      u = cyl2RField a (planarRadialLift Φ) (planarRadialLift Ψ)} := by rfl

/-- Membership characterization for `cyl2REulerClass`. -/
@[grind =]
theorem mem_cyl2REulerClass_iff {a : ℝ} {u : Vec3 → Vec3} :
    u ∈ cyl2REulerClass a ↔ ∃ Φ Ψ : ℝ → ℝ, ContDiff ℝ 2 (planarRadialLift Φ) ∧
      ContDiff ℝ 3 (planarRadialLift Ψ) ∧
      u = cyl2RField a (planarRadialLift Φ) (planarRadialLift Ψ) := by rfl

/-- Every `u ∈ cyl2REulerClass a` solves the global static Euler equations on `ℝ³`. -/
theorem isSteadyEulerFlow_of_mem_cyl2REulerClass {a : ℝ} {u : Vec3 → Vec3}
    (hu : u ∈ cyl2REulerClass a) :
    ∃ P : Vec3 → ℝ, IsSteadyEulerFlow u P := by
  rcases hu with ⟨Φ, Ψ, hΦ, hΨ, rfl⟩
  exact ⟨cyl2RCentrifugalPressure a (planarRadialLift Φ),
    isSteadyEulerFlow_cyl2RField a (isPlanarRadial_planarRadialLift Φ)
      (isPlanarRadial_planarRadialLift Ψ) hΦ hΨ⟩

/-! ### 3. Heat Evolution Class $\mathbb{X}_{NS}^{2R}$ and Semigroup Sign Note -/

/-- Bounded measurable radial profile hypothesis on `[0, ∞)` ensuring global existence and
smoothness of planar heat-kernel convolutions. -/
def IsBoundedMeasurableProfile (Φ : ℝ → ℝ) : Prop :=
  Measurable Φ ∧ ∃ M : ℝ, ∀ r ≥ 0, |Φ r| ≤ M

/-- Definitional unfolding of `IsBoundedMeasurableProfile`. -/
theorem isBoundedMeasurableProfile_def (Φ : ℝ → ℝ) :
    IsBoundedMeasurableProfile Φ = (Measurable Φ ∧ ∃ M : ℝ, ∀ r ≥ 0, |Φ r| ≤ M) := by rfl

/-- Equivalence characterization of `IsBoundedMeasurableProfile`. -/
@[grind =]
theorem isBoundedMeasurableProfile_iff {Φ : ℝ → ℝ} :
    IsBoundedMeasurableProfile Φ ↔ Measurable Φ ∧ ∃ M : ℝ, ∀ r ≥ 0, |Φ r| ≤ M := by rfl

/-- Strong measurability of `planarRadialLift Φ` for bounded measurable `Φ`. -/
theorem IsBoundedMeasurableProfile.aestronglyMeasurable_planarRadialLift {Φ : ℝ → ℝ}
    (hΦ : IsBoundedMeasurableProfile Φ) :
    AEStronglyMeasurable (planarRadialLift Φ) volume :=
  (hΦ.1.comp continuous_norm.measurable).aestronglyMeasurable

/-- Almost-everywhere uniform norm bound on `planarRadialLift Φ`. -/
theorem IsBoundedMeasurableProfile.exists_ae_norm_planarRadialLift_le {Φ : ℝ → ℝ}
    (hΦ : IsBoundedMeasurableProfile Φ) :
    ∃ M : ℝ, ∀ᵐ y : EuclideanSpace ℝ (Fin 2), ‖planarRadialLift Φ y‖ ≤ M := by
  obtain ⟨M, hM⟩ := hΦ.2
  exact ⟨M, ae_of_all _ fun y ↦ by
    simpa [planarRadialLift_apply, Real.norm_eq_abs] using hM ‖y‖ (norm_nonneg y)⟩

/-- Constant profiles satisfy `IsBoundedMeasurableProfile`. -/
theorem isBoundedMeasurableProfile_const (c : ℝ) :
    IsBoundedMeasurableProfile (fun _ ↦ c) :=
  ⟨measurable_const, |c|, fun _ _ ↦ le_rfl⟩

/-- Planar heat evolution `(K_{t ν} ⋆ Φ(‖·‖))(y)` on `ℝ²` at viscosity `ν` and time `t`. -/
def cyl2RHeatPotential (ν : ℝ) (Φ : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (TauCeti.heatKernel (t * ν) ⋆ planarRadialLift Φ) y

/-- Definitional unfolding of `cyl2RHeatPotential`. -/
theorem cyl2RHeatPotential_def (ν : ℝ) (Φ : ℝ → ℝ) (t : ℝ) :
    cyl2RHeatPotential ν Φ t = TauCeti.heatKernel (t * ν) ⋆ planarRadialLift Φ := by rfl

/-- Pointwise evaluation of `cyl2RHeatPotential`. -/
@[grind =]
theorem cyl2RHeatPotential_apply (ν : ℝ) (Φ : ℝ → ℝ) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cyl2RHeatPotential ν Φ t y = (TauCeti.heatKernel (t * ν) ⋆ planarRadialLift Φ) y := by rfl

/-- Along any hyperbolic path `t * ν = om`, `cyl2RHeatPotential ν Φ t` depends only on `om`. -/
theorem cyl2RHeatPotential_eq_of_mul_eq {ν t om : ℝ} (Φ : ℝ → ℝ) (hom : t * ν = om) :
    cyl2RHeatPotential ν Φ t = TauCeti.heatKernel om ⋆ planarRadialLift Φ := by
  rw [cyl2RHeatPotential_def, hom]

/-- Explicit 2D Gaussian integral formula
`(4 π t ν)⁻¹ ∫_{ℝ²} exp(-‖z‖² / (4 t ν)) Φ(‖y - z‖) dz`. -/
theorem cyl2RHeatPotential_eq_integral (ν t : ℝ) (Φ : ℝ → ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    cyl2RHeatPotential ν Φ t y =
      (1 / (4 * Real.pi * (t * ν))) *
        ∫ z : EuclideanSpace ℝ (Fin 2),
          Real.exp (-‖z‖ ^ 2 / (4 * (t * ν))) * Φ ‖y - z‖ := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hpow : (4 * Real.pi * (t * ν)) ^ (-(2 : ℝ) / 2) = 1 / (4 * Real.pi * (t * ν)) := by
    rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one, one_div]
  rw [cyl2RHeatPotential_apply, MeasureTheory.convolution_lsmul]
  simp only [smul_eq_mul, planarRadialLift_apply]
  have hcongr : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      TauCeti.heatKernel (t * ν) z * Φ ‖y - z‖) =
      fun z ↦ (1 / (4 * Real.pi * (t * ν))) *
        (Real.exp (-‖z‖ ^ 2 / (4 * (t * ν))) * Φ ‖y - z‖) := by
    ext z
    rw [TauCeti.heatKernel_apply, hfin, hpow]
    ring
  rw [hcongr, integral_const_mul]

/-- Orthogonal invariance is preserved by planar heat-kernel convolution. -/
theorem isPlanarRadial_heatKernel_convolution (τ : ℝ) {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : IsPlanarRadial F) :
    IsPlanarRadial (TauCeti.heatKernel τ ⋆ F) := fun ρ y ↦ by
  simp only [MeasureTheory.convolution_lsmul, smul_eq_mul]
  rw [← ρ.measurePreserving.integral_comp ρ.toHomeomorph.measurableEmbedding
    (fun z ↦ TauCeti.heatKernel τ z * F (ρ y - z))]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  have hnorm : TauCeti.heatKernel τ (ρ z) = TauCeti.heatKernel τ z := by
    simp [TauCeti.heatKernel_apply, ρ.norm_map]
  have hsub : F (ρ y - ρ z) = F (y - z) := by
    rw [← map_sub ρ y z, hF ρ (y - z)]
  rw [hnorm, hsub]

private lemma fderiv_heatKernel_convolution_right_apply {τ : ℝ} (hτ : 0 < τ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {M₀ M₁ : ℝ} (hh : ContDiff ℝ 1 h)
    (hM₀ : ∀ w, ‖h w‖ ≤ M₀) (hM₁ : ∀ w, ‖fderiv ℝ h w‖ ≤ M₁)
    (y v : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (TauCeti.heatKernel τ ⋆ h) y v =
      (TauCeti.heatKernel τ ⋆ fun w ↦ fderiv ℝ h w v) y := by
  have hdiff : ∀ x z : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun x' ↦ TauCeti.heatKernel τ z * h (x' - z))
        (TauCeti.heatKernel τ z • fderiv ℝ h (x - z)) x := fun x z ↦
    (((hh.differentiable one_ne_zero (x - z)).hasFDerivAt.comp x
      ((hasFDerivAt_id x).sub_const z)).const_mul
      (TauCeti.heatKernel τ z)).congr_fderiv (by ext w; simp)
  have hfd : HasFDerivAt (TauCeti.heatKernel τ ⋆ h)
      (∫ z, TauCeti.heatKernel τ z • fderiv ℝ h (y - z)) y := by
    rw [show (TauCeti.heatKernel τ ⋆ h) = fun x ↦ ∫ z, TauCeti.heatKernel τ z * h (x - z) from
      funext fun x ↦ by simp [MeasureTheory.convolution_lsmul]]
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds y zero_lt_one)
      (Eventually.of_forall fun x ↦ (((TauCeti.contDiff_heatKernel τ (k := 0)).continuous).mul
        (hh.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (((TauCeti.integrable_heatKernel hτ).mul_const M₀).mono'
        (((TauCeti.contDiff_heatKernel τ (k := 0)).continuous).mul
          (hh.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          change ‖TauCeti.heatKernel τ z * h (y - z)‖ ≤ _
          rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ z).le]
          exact mul_le_mul_of_nonneg_left (hM₀ (y - z)) (TauCeti.heatKernel_pos hτ z).le))
      (((TauCeti.contDiff_heatKernel τ (k := 0)).continuous).smul ((hh.continuous_fderiv
        one_ne_zero).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun z x _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ z).le]
        exact mul_le_mul_of_nonneg_left (hM₁ (x - z)) (TauCeti.heatKernel_pos hτ z).le)
      ((TauCeti.integrable_heatKernel hτ).mul_const M₁)
      (Eventually.of_forall fun z x _ ↦ hdiff x z)
  rw [hfd.fderiv]
  have hint : Integrable fun z ↦ TauCeti.heatKernel τ z • fderiv ℝ h (y - z) :=
    ((TauCeti.integrable_heatKernel hτ).mul_const M₁).mono'
      (((TauCeti.contDiff_heatKernel τ (k := 0)).continuous).smul ((hh.continuous_fderiv
        one_ne_zero).comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change ‖TauCeti.heatKernel τ z • fderiv ℝ h (y - z)‖ ≤ _
        rw [norm_smul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ z).le]
        exact mul_le_mul_of_nonneg_left (hM₁ (y - z)) (TauCeti.heatKernel_pos hτ z).le)
  let evL : (EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ v
  change evL (∫ z, TauCeti.heatKernel τ z • fderiv ℝ h (y - z)) = _
  rw [← evL.integral_comp_comm hint, MeasureTheory.convolution_lsmul]; rfl

private lemma laplacian_heatKernel_convolution_right_apply {τ : ℝ} (hτ : 0 < τ)
    {h : EuclideanSpace ℝ (Fin 2) → ℝ} {M₀ M₁ M₂ : ℝ} (hh : ContDiff ℝ ∞ h)
    (hM₀ : ∀ w, ‖h w‖ ≤ M₀) (hM₁ : ∀ w, ‖fderiv ℝ h w‖ ≤ M₁)
    (hM₂ : ∀ w, ‖iteratedFDeriv ℝ 2 h w‖ ≤ M₂) (y : EuclideanSpace ℝ (Fin 2)) :
    Δ (TauCeti.heatKernel τ ⋆ h) y = (TauCeti.heatKernel τ ⋆ Δ h) y := by
  let b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin 2))
  have h_conv_smooth : ContDiff ℝ ∞ (TauCeti.heatKernel τ ⋆ h) :=
    TauCeti.contDiff_heatKernel_convolution hτ (ae_of_all _ hM₀)
  have h_dir : ∀ v, (∀ w, ‖fderiv ℝ h w v‖ ≤ M₁ * ‖v‖) ∧
      ∀ w, ‖fderiv ℝ (fun z ↦ fderiv ℝ h z v) w‖ ≤ M₂ * ‖v‖ := fun v ↦ by
    refine ⟨fun w ↦ (fderiv ℝ h w).le_opNorm v |>.trans
      (mul_le_mul_of_nonneg_right (hM₁ w) (norm_nonneg v)), fun w ↦ ?_⟩
    have hfd : fderiv ℝ (fun z ↦ fderiv ℝ h z v) w =
        (ContinuousLinearMap.apply ℝ ℝ v).comp (fderiv ℝ (fderiv ℝ h) w) :=
      ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp w
        (((hh.fderiv_right (m := 2) (by simp)).differentiable (by norm_num) w).hasFDerivAt)).fderiv
    rw [hfd]
    refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg
      ((norm_nonneg (iteratedFDeriv ℝ 2 h w)).trans (hM₂ w)) (norm_nonneg v)) fun u ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    have h2 : ‖fderiv ℝ (fderiv ℝ h) w‖ = ‖iteratedFDeriv ℝ 2 h w‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    calc ‖fderiv ℝ (fderiv ℝ h) w u v‖ ≤ ‖fderiv ℝ (fderiv ℝ h) w u‖ * ‖v‖ :=
          (fderiv ℝ (fderiv ℝ h) w u).le_opNorm v
      _ ≤ ‖fderiv ℝ (fderiv ℝ h) w‖ * ‖u‖ * ‖v‖ :=
          mul_le_mul_of_nonneg_right ((fderiv ℝ (fderiv ℝ h) w).le_opNorm u) (norm_nonneg v)
      _ = ‖iteratedFDeriv ℝ 2 h w‖ * ‖v‖ * ‖u‖ := by rw [h2]; ring
      _ ≤ M₂ * ‖v‖ * ‖u‖ := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (hM₂ w) (norm_nonneg v)) (norm_nonneg u)
  have hterm : ∀ i, fderiv ℝ (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ ⋆ h) z (b i)) y (b i) =
      (TauCeti.heatKernel τ ⋆ fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ h w (b i)) z (b i)) y :=
    fun i ↦ by
      rw [show (fun z ↦ fderiv ℝ (TauCeti.heatKernel τ ⋆ h) z (b i)) =
          TauCeti.heatKernel τ ⋆ fun w ↦ fderiv ℝ h w (b i) from funext fun z ↦
        fderiv_heatKernel_convolution_right_apply hτ (hh.of_le (by simp)) hM₀ hM₁ z (b i)]
      exact fderiv_heatKernel_convolution_right_apply hτ
        ((hh.fderiv_right (m := 1) (by simp)).clm_apply contDiff_const)
        (h_dir (b i)).1 (h_dir (b i)).2 y (b i)
  have hint : ∀ i ∈ Finset.univ, Integrable fun z ↦
      TauCeti.heatKernel τ z * fderiv ℝ (fun w ↦ fderiv ℝ h w (b i)) (y - z) (b i) := fun i _ ↦ by
    have hcd2 : ContDiff ℝ 1 (fun z ↦ fderiv ℝ (fun w ↦ fderiv ℝ h w (b i)) z (b i)) :=
      (((hh.fderiv_right (m := 2) (by simp)).clm_apply contDiff_const).fderiv_right (m := 1)
        (by norm_num)).clm_apply contDiff_const
    exact ((TauCeti.integrable_heatKernel hτ).mul_const (M₂ * ‖b i‖ * ‖b i‖)).mono'
      (((TauCeti.contDiff_heatKernel τ (k := 0)).continuous).mul
        (hcd2.continuous.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        change ‖TauCeti.heatKernel τ z * fderiv ℝ (fun w ↦ fderiv ℝ h w (b i)) (y - z) (b i)‖ ≤ _
        rw [norm_mul, Real.norm_of_nonneg (TauCeti.heatKernel_pos hτ z).le]
        exact mul_le_mul_of_nonneg_left
          (((fderiv ℝ (fun w' ↦ fderiv ℝ h w' (b i)) (y - z)).le_opNorm (b i)).trans
            (mul_le_mul_of_nonneg_right ((h_dir (b i)).2 (y - z)) (norm_nonneg _)))
          (TauCeti.heatKernel_pos hτ z).le)
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((h_conv_smooth.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero y)]
  simp only [hterm, MeasureTheory.convolution_lsmul, smul_eq_mul]
  rw [← integral_finsetSum _ hint]
  refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
  dsimp only
  rw [← Finset.mul_sum, TauCeti.laplacian_eq_sum_fderiv_fderiv_apply b
    ((hh.fderiv_right (m := 1) (by simp)).differentiable one_ne_zero (y - z))]

private lemma heatKernel_convolution_shift {t δ M : ℝ} (hδ : 0 < δ) (hs : δ < t)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : AEStronglyMeasurable g) (hM : ∀ᵐ w, ‖g w‖ ≤ M) :
    TauCeti.heatKernel t ⋆ g = TauCeti.heatKernel (t - δ) ⋆ (TauCeti.heatKernel δ ⋆ g) := by
  have hsδ : 0 < t - δ := sub_pos.mpr hs
  conv_lhs => rw [← sub_add_cancel t δ, ← TauCeti.heatKernel_convolution_heatKernel hsδ hδ]
  exact MeasureTheory.convolution_assoc_of_integrable_of_ae_norm_le
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (ContinuousLinearMap.lsmul ℝ ℝ) (ContinuousLinearMap.lsmul ℝ ℝ)
    (fun _ _ _ ↦ by simp [mul_assoc])
    (TauCeti.integrable_heatKernel hsδ) (TauCeti.integrable_heatKernel hδ) hg hM

private lemma hasDerivAt_partialDeriv_heatKernel_convolution {t M : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : AEStronglyMeasurable g)
    (hM : ∀ᵐ w, ‖g w‖ ≤ M) (i : Fin 2) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ partialDeriv i (TauCeti.heatKernel s ⋆ g) y)
      (Δ (partialDeriv i (TauCeti.heatKernel t ⋆ g)) y) t := by
  let δ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hlt : δ < t := by dsimp [δ]; linarith
  let h := TauCeti.heatKernel δ ⋆ g
  have hh_smooth : ContDiff ℝ ∞ h := TauCeti.contDiff_heatKernel_convolution hδ hM
  have hMabs : ∀ᵐ w, ‖g w‖ ≤ |M| := hM.mono fun _ hw ↦ hw.trans (le_abs_self M)
  have hh_M0 : ∀ w, ‖h w‖ ≤ |M| := TauCeti.norm_heatKernel_convolution_le hδ hMabs
  let M₁ := (∫ z : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel δ) z‖) * |M|
  have hh_M1 : ∀ w, ‖fderiv ℝ h w‖ ≤ M₁ := fun w ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hδ hMabs 1 w
  let hi := partialDeriv i h
  have hhi_bdd : ∀ w, ‖hi w‖ ≤ M₁ := fun w ↦ by
    dsimp [hi]; rw [partialDeriv_apply]
    simpa using ((fderiv ℝ h w).le_opNorm (EuclideanSpace.single i (1 : ℝ))).trans
      (by simpa using hh_M1 w)
  have heq_fn : ∀ {s : ℝ}, δ < s →
      partialDeriv i (TauCeti.heatKernel s ⋆ g) = TauCeti.heatKernel (s - δ) ⋆ hi := fun {s} hs ↦ by
    ext w
    rw [heatKernel_convolution_shift hδ hs hg hM, partialDeriv_apply,
      fderiv_heatKernel_convolution_right_apply (sub_pos.mpr hs) (hh_smooth.of_le (by simp))
        hh_M0 hh_M1 w (EuclideanSpace.single i 1)]; rfl
  have hd := (TauCeti.hasDerivAt_heatKernel_convolution (sub_pos.mpr hlt)
    (ae_of_all _ hhi_bdd) y).comp t ((hasDerivAt_id' t).sub_const δ)
  simp only [mul_one] at hd; rw [← heq_fn hlt] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hlt)) fun s hs ↦
      congrFun (heq_fn hs) y)

private lemma hasDerivAt_laplacian_heatKernel_convolution {t M : ℝ} (ht : 0 < t)
    {g : EuclideanSpace ℝ (Fin 2) → ℝ} (hg : AEStronglyMeasurable g)
    (hM : ∀ᵐ w, ‖g w‖ ≤ M) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun s ↦ Δ (TauCeti.heatKernel s ⋆ g) y)
      (Δ (Δ (TauCeti.heatKernel t ⋆ g)) y) t := by
  let δ := t / 2
  have hδ : 0 < δ := half_pos ht
  have hlt : δ < t := by dsimp [δ]; linarith
  let h := TauCeti.heatKernel δ ⋆ g
  have hh_smooth : ContDiff ℝ ∞ h := TauCeti.contDiff_heatKernel_convolution hδ hM
  have hMabs : ∀ᵐ w, ‖g w‖ ≤ |M| := hM.mono fun _ hw ↦ hw.trans (le_abs_self M)
  have hh_M0 : ∀ w, ‖h w‖ ≤ |M| := TauCeti.norm_heatKernel_convolution_le hδ hMabs
  let M₁ := (∫ z : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ 1 (TauCeti.heatKernel δ) z‖) * |M|
  have hh_M1 : ∀ w, ‖fderiv ℝ h w‖ ≤ M₁ := fun w ↦ by
    rw [← norm_iteratedFDeriv_one]
    exact TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hδ hMabs 1 w
  let M₂ := (∫ z : EuclideanSpace ℝ (Fin 2), ‖iteratedFDeriv ℝ 2 (TauCeti.heatKernel δ) z‖) * |M|
  have hh_M2 : ∀ w, ‖iteratedFDeriv ℝ 2 h w‖ ≤ M₂ :=
    TauCeti.norm_iteratedFDeriv_heatKernel_convolution_le hδ hMabs 2
  have hΔh_bdd : ∀ w, ‖Δ h w‖ ≤ 2 * M₂ := fun w ↦ by
    have h3 : ‖fderiv ℝ (fderiv ℝ h) w‖ = ‖iteratedFDeriv ℝ 2 h w‖ := by
      rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
    refine (TauCeti.norm_laplacian_le h w).trans ?_
    rw [finrank_euclideanSpace_fin, Nat.cast_ofNat, h3]
    exact mul_le_mul_of_nonneg_left (hh_M2 w) zero_le_two
  have heq_fn : ∀ {s : ℝ}, δ < s →
      Δ (TauCeti.heatKernel s ⋆ g) = TauCeti.heatKernel (s - δ) ⋆ Δ h := fun {s} hs ↦ by
    ext w
    rw [heatKernel_convolution_shift hδ hs hg hM,
      laplacian_heatKernel_convolution_right_apply (sub_pos.mpr hs) hh_smooth hh_M0 hh_M1 hh_M2 w]
  have hd := (TauCeti.hasDerivAt_heatKernel_convolution (sub_pos.mpr hlt)
    (ae_of_all _ hΔh_bdd) y).comp t ((hasDerivAt_id' t).sub_const δ)
  simp only [mul_one] at hd; rw [← heq_fn hlt] at hd
  exact hd.congr_of_eventuallyEq
    (Filter.Eventually.mono (isOpen_Ioi.mem_nhds (mem_Ioi.mpr hlt)) fun s hs ↦
      congrFun (heq_fn hs) y)

/-- Time-dependent `x₃`-independent Navier–Stokes flow
`u(t, x) = {cylAxis a × ∇}(K_{t ν} ⋆ Φ)(x₁, x₂) + {(cylAxis a × ∇) × ∇}(K_{t ν} ⋆ Ψ)(x₁, x₂)`. -/
def cyl2RNSFlow (ν a : ℝ) (Φ Ψ : ℝ → ℝ) : ℝ × Vec3 → Vec3 :=
  fun p ↦ cyl2RField a (cyl2RHeatPotential ν Φ p.1) (cyl2RHeatPotential ν Ψ p.1) p.2

/-- Definitional unfolding of `cyl2RNSFlow`. -/
theorem cyl2RNSFlow_def (ν a : ℝ) (Φ Ψ : ℝ → ℝ) :
    cyl2RNSFlow ν a Φ Ψ =
      fun p ↦ cyl2RField a (cyl2RHeatPotential ν Φ p.1) (cyl2RHeatPotential ν Ψ p.1) p.2 := by
  rfl

/-- Pointwise evaluation of `cyl2RNSFlow`. -/
@[grind =]
theorem cyl2RNSFlow_apply (ν a : ℝ) (Φ Ψ : ℝ → ℝ) (t : ℝ) (x : Vec3) :
    cyl2RNSFlow ν a Φ Ψ (t, x) =
      cyl2RField a (cyl2RHeatPotential ν Φ t) (cyl2RHeatPotential ν Ψ t) x := by rfl

/-- Along any hyperbolic path `t * ν = om`, `cyl2RNSFlow ν a Φ Ψ (t, x)` equals the static Euler
velocity field generated by `K_{om} ⋆ Φ` and `K_{om} ⋆ Ψ`. -/
theorem cyl2RNSFlow_eq_of_mul_eq {ν t om : ℝ} (a : ℝ) (Φ Ψ : ℝ → ℝ) (hom : t * ν = om)
    (x : Vec3) :
    cyl2RNSFlow ν a Φ Ψ (t, x) =
      cyl2RField a (TauCeti.heatKernel om ⋆ planarRadialLift Φ)
        (TauCeti.heatKernel om ⋆ planarRadialLift Ψ) x := by
  rw [cyl2RNSFlow_apply, cyl2RHeatPotential_eq_of_mul_eq Φ hom,
    cyl2RHeatPotential_eq_of_mul_eq Ψ hom]

/-- For `om > 0` and bounded measurable `Φ, Ψ`, the path-limit field generated by `K_{om} ⋆ Φ` and
`K_{om} ⋆ Ψ` belongs to `cyl2REulerClass a` (`𝕏_E^{2R}`). -/
theorem cyl2RField_heatKernel_mem_cyl2REulerClass {om : ℝ} (hom : 0 < om) (a : ℝ) {Φ Ψ : ℝ → ℝ}
    (hΦ : IsBoundedMeasurableProfile Φ) (hΨ : IsBoundedMeasurableProfile Ψ) :
    cyl2RField a (TauCeti.heatKernel om ⋆ planarRadialLift Φ)
      (TauCeti.heatKernel om ⋆ planarRadialLift Ψ) ∈ cyl2REulerClass a := by
  obtain ⟨MΦ, hMΦ⟩ := hΦ.exists_ae_norm_planarRadialLift_le
  obtain ⟨MΨ, hMΨ⟩ := hΨ.exists_ae_norm_planarRadialLift_le
  let Fom := TauCeti.heatKernel om ⋆ planarRadialLift Φ
  let Gom := TauCeti.heatKernel om ⋆ planarRadialLift Ψ
  have hF_sm := TauCeti.contDiff_heatKernel_convolution hom hMΦ
  have hG_sm := TauCeti.contDiff_heatKernel_convolution hom hMΨ
  have hF_rad := isPlanarRadial_heatKernel_convolution om (isPlanarRadial_planarRadialLift Φ)
  have hG_rad := isPlanarRadial_heatKernel_convolution om (isPlanarRadial_planarRadialLift Ψ)
  let Φl : ℝ → ℝ := fun r ↦ Fom (WithLp.toLp 2 ![r, 0])
  let Ψl : ℝ → ℝ := fun r ↦ Gom (WithLp.toLp 2 ![r, 0])
  have hΦl : planarRadialLift Φl = Fom := funext fun y ↦ (hF_rad.eq_axis_profile y).symm
  have hΨl : planarRadialLift Ψl = Gom := funext fun y ↦ (hG_rad.eq_axis_profile y).symm
  rw [mem_cyl2REulerClass_iff]
  exact ⟨Φl, Ψl, hΦl.symm ▸ hF_sm.of_le (by simp), hΨl.symm ▸ hG_sm.of_le (by simp),
    by rw [hΦl, hΨl]⟩

private lemma laplacian_cyl2RField_smooth (a : ℝ) {F G : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) (x : Vec3) :
    Δ (cyl2RField a F G) x =
      WithLp.toLp 2
        ![-a * Δ (partialDeriv 1 F) (planarProj x),
          a * Δ (partialDeriv 0 F) (planarProj x),
          -a * Δ (Δ G) (planarProj x)] := by
  have hu_sm : ContDiff ℝ ∞ (cyl2RField a F G) :=
    contDiff_cyl2RField (m := ∞) a (hF.of_le (by simp)) (hG.of_le (by simp))
  have hu_eq : cyl2RField a F G = fun z ↦ WithLp.toLp 2
      ![-a * partialDeriv 1 F (planarProj z),
        a * partialDeriv 0 F (planarProj z),
        -a * Δ G (planarProj z)] :=
    funext fun z ↦ cyl2RField_eq_coords a (hF.differentiable (by simp) (planarProj z))
      ((hG.of_le (by simp)).contDiffAt)
  have hΔG_sm : ContDiff ℝ ∞ (Δ G) := by
    rw [show Δ G = fun w ↦ ∑ j : Fin 2, partialDeriv j (partialDeriv j G) w from funext fun w ↦
      laplacian_eq_sum_partialDeriv_of_contDiffAt ((hG.of_le (by simp)).contDiffAt)]
    exact ContDiff.sum fun j _ ↦
      (hG.partialDeriv (m := ∞) (by simp) j).partialDeriv (m := ∞) (by simp) j
  have hlap_smul : ∀ (c : ℝ) (H : EuclideanSpace ℝ (Fin 2) → ℝ), ContDiff ℝ ∞ H →
      Δ ((fun w ↦ c * H w) ∘ planarProj) x = c * Δ H (planarProj x) := fun c H hH ↦ by
    rw [laplacian_comp_planarProj ((contDiff_const.mul hH).of_le (by simp) |>.contDiffAt),
      show (fun w ↦ c * H w) = c • H from rfl,
      laplacian_smul c ((hH.of_le (by simp)).contDiffAt), smul_eq_mul]
  apply vec3_ext
  · rw [laplacian_vec_apply ((hu_sm.of_le (by simp)).contDiffAt) 0, hu_eq]
    exact hlap_smul (-a) _ (hF.partialDeriv (m := ∞) (by simp) 1)
  · rw [laplacian_vec_apply ((hu_sm.of_le (by simp)).contDiffAt) 1, hu_eq]
    exact hlap_smul a _ (hF.partialDeriv (m := ∞) (by simp) 0)
  · rw [laplacian_vec_apply ((hu_sm.of_le (by simp)).contDiffAt) 2, hu_eq]
    exact hlap_smul (-a) _ hΔG_sm

private lemma hasDerivAt_cyl2RNSFlow {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (a : ℝ)
    {Φ Ψ : ℝ → ℝ} (hΦ : IsBoundedMeasurableProfile Φ) (hΨ : IsBoundedMeasurableProfile Ψ)
    (x : Vec3) :
    HasDerivAt (fun s ↦ cyl2RNSFlow ν a Φ Ψ (s, x))
      (ν • Δ (cyl2RField a (cyl2RHeatPotential ν Φ t) (cyl2RHeatPotential ν Ψ t)) x) t := by
  obtain ⟨MΦ, hMΦ⟩ := hΦ.exists_ae_norm_planarRadialLift_le
  obtain ⟨MΨ, hMΨ⟩ := hΨ.exists_ae_norm_planarRadialLift_le
  have htν : 0 < t * ν := mul_pos ht hν
  have hFt_sm : ContDiff ℝ ∞ (cyl2RHeatPotential ν Φ t) := by
    rw [cyl2RHeatPotential_def]
    exact TauCeti.contDiff_heatKernel_convolution htν hMΦ
  have hGt_sm : ContDiff ℝ ∞ (cyl2RHeatPotential ν Ψ t) := by
    rw [cyl2RHeatPotential_def]
    exact TauCeti.contDiff_heatKernel_convolution htν hMΨ
  let y := planarProj x
  have hcoords_ev : ∀ᶠ s in 𝓝 t, cyl2RNSFlow ν a Φ Ψ (s, x) = WithLp.toLp 2
      ![-a * partialDeriv 1 (TauCeti.heatKernel (s * ν) ⋆ planarRadialLift Φ) y,
        a * partialDeriv 0 (TauCeti.heatKernel (s * ν) ⋆ planarRadialLift Φ) y,
        -a * Δ (TauCeti.heatKernel (s * ν) ⋆ planarRadialLift Ψ) y] := by
    filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
    have hsν : 0 < s * ν := mul_pos hs hν
    have hFs := TauCeti.contDiff_heatKernel_convolution hsν hMΦ
    have hGs := TauCeti.contDiff_heatKernel_convolution hsν hMΨ
    rw [cyl2RNSFlow_apply, cyl2RHeatPotential_def, cyl2RHeatPotential_def]
    exact cyl2RField_eq_coords a (hFs.differentiable (by simp) y)
      ((hGs.of_le (by simp)).contDiffAt)
  have hd_sν : HasDerivAt (fun s : ℝ ↦ s * ν) ν t := by simpa using (hasDerivAt_id' t).mul_const ν
  have hd0 : HasDerivAt
      (fun s ↦ -a * partialDeriv 1 (TauCeti.heatKernel (s * ν) ⋆ planarRadialLift Φ) y)
      (-a * (Δ (partialDeriv 1 (cyl2RHeatPotential ν Φ t)) y * ν)) t := by
    simpa [cyl2RHeatPotential_def] using ((hasDerivAt_partialDeriv_heatKernel_convolution htν
      hΦ.aestronglyMeasurable_planarRadialLift hMΦ 1 y).comp t hd_sν).const_mul (-a)
  have hd1 : HasDerivAt
      (fun s ↦ a * partialDeriv 0 (TauCeti.heatKernel (s * ν) ⋆ planarRadialLift Φ) y)
      (a * (Δ (partialDeriv 0 (cyl2RHeatPotential ν Φ t)) y * ν)) t := by
    simpa [cyl2RHeatPotential_def] using ((hasDerivAt_partialDeriv_heatKernel_convolution htν
      hΦ.aestronglyMeasurable_planarRadialLift hMΦ 0 y).comp t hd_sν).const_mul a
  have hd2 : HasDerivAt
      (fun s ↦ -a * Δ (TauCeti.heatKernel (s * ν) ⋆ planarRadialLift Ψ) y)
      (-a * (Δ (Δ (cyl2RHeatPotential ν Ψ t)) y * ν)) t := by
    simpa [cyl2RHeatPotential_def] using ((hasDerivAt_laplacian_heatKernel_convolution htν
      hΨ.aestronglyMeasurable_planarRadialLift hMΨ y).comp t hd_sν).const_mul (-a)
  have hsum := ((hd0.smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).add
    (hd1.smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ)))).add
    (hd2.smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)))
  rw [laplacian_cyl2RField_smooth a hFt_sm hGt_sm x]
  refine (hsum.congr_of_eventuallyEq (hcoords_ev.mono fun s hs ↦ ?_)).congr_deriv ?_
  · rw [hs]; apply vec3_ext <;> simp
  · apply vec3_ext <;> simp [y] <;> ring

/-- Global classical Navier–Stokes solution theorem for `cyl2RNSFlow` on `(0, ∞) × ℝ³`. -/
theorem isClassicalNavierStokesOn_cyl2RNSFlow {ν : ℝ} (hν : 0 < ν) (a : ℝ) {Φ Ψ : ℝ → ℝ}
    (hΦ : IsBoundedMeasurableProfile Φ) (hΨ : IsBoundedMeasurableProfile Ψ) :
    ∃ P : ℝ × Vec3 → ℝ,
      IsClassicalNavierStokesOn ν 0 (Set.Ioi 0) Set.univ (cyl2RNSFlow ν a Φ Ψ) P := by
  obtain ⟨MΦ, hMΦ⟩ := hΦ.exists_ae_norm_planarRadialLift_le
  obtain ⟨MΨ, hMΨ⟩ := hΨ.exists_ae_norm_planarRadialLift_le
  refine ⟨fun p ↦ cyl2RCentrifugalPressure a (cyl2RHeatPotential ν Φ p.1) p.2, ?_⟩
  rw [isClassicalNavierStokesOn_iff]
  intro t ht
  have htν : 0 < t * ν := mul_pos ht hν
  have hFt_sm : ContDiff ℝ ∞ (cyl2RHeatPotential ν Φ t) := by
    rw [cyl2RHeatPotential_def]
    exact TauCeti.contDiff_heatKernel_convolution htν hMΦ
  have hGt_sm : ContDiff ℝ ∞ (cyl2RHeatPotential ν Ψ t) := by
    rw [cyl2RHeatPotential_def]
    exact TauCeti.contDiff_heatKernel_convolution htν hMΨ
  have hFt_rad : IsPlanarRadial (cyl2RHeatPotential ν Φ t) := by
    rw [cyl2RHeatPotential_def]
    exact isPlanarRadial_heatKernel_convolution (t * ν) (isPlanarRadial_planarRadialLift Φ)
  have hGt_rad : IsPlanarRadial (cyl2RHeatPotential ν Ψ t) := by
    rw [cyl2RHeatPotential_def]
    exact isPlanarRadial_heatKernel_convolution (t * ν) (isPlanarRadial_planarRadialLift Ψ)
  have hu_sm : ContDiff ℝ ∞ (cyl2RField a (cyl2RHeatPotential ν Φ t) (cyl2RHeatPotential ν Ψ t)) :=
    contDiff_cyl2RField (m := ∞) a (hFt_sm.of_le (by simp)) (hGt_sm.of_le (by simp))
  have heuler := isSteadyEulerFlow_cyl2RField a hFt_rad hGt_rad
    (hFt_sm.of_le (by simp)) (hGt_sm.of_le (by simp))
  rw [isSteadyEulerFlow_def, isSteadyEulerFlowOn_iff] at heuler
  rw [funext (cyl2RNSFlow_apply ν a Φ Ψ t)]
  refine ⟨(hu_sm.of_le (by simp)).contDiffOn, heuler.2.2.1, heuler.2.1, fun x hx ↦ ?_⟩
  have hd := hasDerivAt_cyl2RNSFlow hν ht a hΦ hΨ x
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv, heuler.2.2.2 x hx]; simp only [Pi.zero_apply]; abel

/-- Solution class `𝕏_NS^{2R}` of `x₃`-independent cylindrical Navier–Stokes flows. -/
def cyl2RNSClass (ν a : ℝ) : Set (ℝ × Vec3 → Vec3) :=
  {u | ∃ Φ Ψ : ℝ → ℝ,
    IsBoundedMeasurableProfile Φ ∧ IsBoundedMeasurableProfile Ψ ∧ u = cyl2RNSFlow ν a Φ Ψ}

/-- Definitional unfolding of `cyl2RNSClass`. -/
theorem cyl2RNSClass_def (ν a : ℝ) :
    cyl2RNSClass ν a =
      {u | ∃ Φ Ψ : ℝ → ℝ,
        IsBoundedMeasurableProfile Φ ∧ IsBoundedMeasurableProfile Ψ ∧ u = cyl2RNSFlow ν a Φ Ψ} := by
  rfl

/-- Membership characterization for `cyl2RNSClass`. -/
@[grind =]
theorem mem_cyl2RNSClass_iff {ν a : ℝ} {u : ℝ × Vec3 → Vec3} :
    u ∈ cyl2RNSClass ν a ↔
      ∃ Φ Ψ : ℝ → ℝ,
        IsBoundedMeasurableProfile Φ ∧ IsBoundedMeasurableProfile Ψ ∧ u = cyl2RNSFlow ν a Φ Ψ := by
  rfl

/-- Every `u ∈ cyl2RNSClass ν a` (`0 < ν`) solves the classical Navier–Stokes equations on
`(0, ∞) × ℝ³`. -/
theorem isClassicalNavierStokesOn_of_mem_cyl2RNSClass {ν : ℝ} (hν : 0 < ν) {a : ℝ}
    {u : ℝ × Vec3 → Vec3} (hu : u ∈ cyl2RNSClass ν a) :
    ∃ P : ℝ × Vec3 → ℝ, IsClassicalNavierStokesOn ν 0 (Set.Ioi 0) Set.univ u P := by
  rcases hu with ⟨Φ, Ψ, hΦ, hΨ, rfl⟩
  exact isClassicalNavierStokesOn_cyl2RNSFlow hν a hΦ hΨ

/-- Explicit radial Gaussian profile `Φ_gauss(r) = (4 π)⁻¹ exp(-r² / 4)` whose planar lift is
`TauCeti.heatKernel 1` on `ℝ²`. -/
def cyl2RGaussianProfile (r : ℝ) : ℝ := (4 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 4)

/-- Definitional unfolding of `cyl2RGaussianProfile`. -/
theorem cyl2RGaussianProfile_def (r : ℝ) :
    cyl2RGaussianProfile r = (4 * Real.pi)⁻¹ * Real.exp (-r ^ 2 / 4) := by rfl

/-- The planar radial lift of `cyl2RGaussianProfile` equals `TauCeti.heatKernel 1` on `ℝ²`. -/
theorem planarRadialLift_cyl2RGaussianProfile :
    planarRadialLift cyl2RGaussianProfile =
      (TauCeti.heatKernel 1 : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  ext y
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  have hpow : (4 * Real.pi * 1) ^ (-(2 : ℝ) / 2) = (4 * Real.pi)⁻¹ := by
    rw [mul_one, show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
  rw [planarRadialLift_apply, cyl2RGaussianProfile_def, TauCeti.heatKernel_apply, hfin, hpow]
  ring_nf

/-- `cyl2RGaussianProfile` satisfies `IsBoundedMeasurableProfile`. -/
theorem isBoundedMeasurableProfile_cyl2RGaussianProfile :
    IsBoundedMeasurableProfile cyl2RGaussianProfile := by
  rw [isBoundedMeasurableProfile_iff]
  refine ⟨by rw [funext cyl2RGaussianProfile_def]; fun_prop, (4 * Real.pi)⁻¹, fun r _ ↦ ?_⟩
  rw [cyl2RGaussianProfile_def, abs_of_pos (by positivity)]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r]))

/-- Exact semigroup evaluation
`cyl2RHeatPotential ν cyl2RGaussianProfile t = heatKernel (t * ν + 1)` for `0 < t * ν`. -/
theorem cyl2RHeatPotential_gaussianProfile {ν t : ℝ} (htν : 0 < t * ν) :
    cyl2RHeatPotential ν cyl2RGaussianProfile t =
      (TauCeti.heatKernel (t * ν + 1) : EuclideanSpace ℝ (Fin 2) → ℝ) := by
  rw [cyl2RHeatPotential_def, planarRadialLift_cyl2RGaussianProfile,
    TauCeti.heatKernel_convolution_heatKernel htν zero_lt_one]

/-- First spatial partial derivative of `TauCeti.heatKernel τ` on `ℝ²` (`τ > 0`):
`partialDeriv 0 (heatKernel τ) y = -(y 0 / (2 * τ)) * heatKernel τ y`. -/
theorem partialDeriv_zero_heatKernel_2d {τ : ℝ} (hτ : 0 < τ) (y : EuclideanSpace ℝ (Fin 2)) :
    partialDeriv 0 (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin 2) → ℝ) y =
      -(y 0 / (2 * τ)) * TauCeti.heatKernel τ y := by
  have hfin : (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) : ℝ) = 2 := by simp
  let c := (4 * Real.pi * τ) ^ (-1 : ℝ)
  have heq : (TauCeti.heatKernel τ : EuclideanSpace ℝ (Fin 2) → ℝ) =
      fun z ↦ c * Real.exp (-(z 0 ^ 2 + z 1 ^ 2) / (4 * τ)) := by
    ext z
    rw [TauCeti.heatKernel_apply, hfin, show -(2 : ℝ) / 2 = -1 by norm_num,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [c, Real.norm_eq_abs, sq_abs]
  let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hd_lin : HasDerivAt (fun s : ℝ ↦ y + s • e0) e0 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e0).const_add y
  have hd_comp := (((TauCeti.contDiff_heatKernel τ (k := 1)).differentiable one_ne_zero
    (y + (0 : ℝ) • e0)).hasFDerivAt.comp_hasDerivAt 0 hd_lin)
  simp only [zero_smul, add_zero] at hd_comp
  have hd_exp : HasDerivAt
      (fun s : ℝ ↦ c * Real.exp (-((y 0 + s) ^ 2 + y 1 ^ 2) / (4 * τ)))
      (c * (Real.exp (-((y 0 + 0) ^ 2 + y 1 ^ 2) / (4 * τ)) *
        (-(2 * (y 0 + 0)) / (4 * τ)))) 0 := by
    have hp : HasDerivAt (fun s : ℝ ↦ (y 0 + s) ^ 2 + y 1 ^ 2) (2 * (y 0 + 0)) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_add (y 0)).fun_pow 2).fun_add
        (hasDerivAt_const 0 (y 1 ^ 2))
    have hq : HasDerivAt (fun s : ℝ ↦ -((y 0 + s) ^ 2 + y 1 ^ 2) / (4 * τ))
        (-(2 * (y 0 + 0)) / (4 * τ)) 0 := by simpa [neg_div] using hp.neg.div_const (4 * τ)
    exact hq.exp.const_mul c
  have hfn_eq : (fun s : ℝ ↦ TauCeti.heatKernel τ (y + s • e0)) =
      fun s ↦ c * Real.exp (-((y 0 + s) ^ 2 + y 1 ^ 2) / (4 * τ)) := by
    ext s; rw [heq]; simp [e0]
  rw [partialDeriv_apply, show fderiv ℝ (TauCeti.heatKernel τ) y (EuclideanSpace.single 0 1) =
    fderiv ℝ (TauCeti.heatKernel τ) y e0 from rfl, ← hd_comp.deriv]
  change deriv (fun s : ℝ ↦ TauCeti.heatKernel τ (y + s • e0)) 0 = _
  rw [hfn_eq, hd_exp.deriv, heq]
  have hτ0 : τ ≠ 0 := hτ.ne'
  simp only [add_zero]; field_simp; ring

/-- Counterexample to the backward semigroup sign `e^{-t ν Δ}`: for the harmonic eigenmode
`Φ_mode(y) = cos(y 0)` of `-Δ` with eigenvalue `1`, the backward evolution
`φ_bad(t, y) = e^{t ν} cos(y 0)` has forward heat residual
`∂_t φ_bad - ν Δ φ_bad = 2 ν e^{t ν} cos(y 0)`, which is nonzero at `y = 0` for all `ν ≠ 0`. -/
theorem backward_heat_mode_not_heat_eq {ν : ℝ} (hν : ν ≠ 0) (t : ℝ) :
    let Φ_mode : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ Real.cos (y 0)
    let φ_bad : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun s y ↦ Real.exp (s * ν) * Φ_mode y
    (-Δ Φ_mode 0 = Φ_mode 0) ∧
      deriv (fun s ↦ φ_bad s 0) t - ν * Δ (φ_bad t) 0 = 2 * ν * Real.exp (t * ν) ∧
      deriv (fun s ↦ φ_bad s 0) t - ν * Δ (φ_bad t) 0 ≠ 0 := by
  intro Φ_mode φ_bad
  let pr0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)
  have hΦ_cd : ContDiff ℝ ∞ Φ_mode := Real.contDiff_cos.comp pr0.contDiff
  have hfd_Φ : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt Φ_mode ((-Real.sin (y 0)) • pr0) y := fun y ↦ by
    simpa [Φ_mode, pr0] using (pr0.hasFDerivAt (x := y)).cos
  have hp0 : ∀ y, partialDeriv 0 Φ_mode y = -Real.sin (y 0) := fun y ↦ by
    rw [partialDeriv_apply, (hfd_Φ y).fderiv]; simp [pr0]
  have hp00 : partialDeriv 0 (partialDeriv 0 Φ_mode) 0 = -1 := by
    have hd_sin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (y 0))
        (Real.cos ((0 : EuclideanSpace ℝ (Fin 2)) 0) • pr0) 0 := by
      simpa [pr0] using (pr0.hasFDerivAt (x := 0)).sin
    rw [funext hp0, partialDeriv_neg, partialDeriv_apply, hd_sin.fderiv]; simp [pr0]
  have hp1 : ∀ y, partialDeriv 1 Φ_mode y = 0 := fun y ↦ by
    rw [partialDeriv_apply, (hfd_Φ y).fderiv]; simp [pr0]
  have hp11 : partialDeriv 1 (partialDeriv 1 Φ_mode) 0 = 0 := by
    rw [show partialDeriv 1 Φ_mode = 0 from funext hp1, partialDeriv_zero]
  have hΔ0 : Δ Φ_mode 0 = -1 := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt ((hΦ_cd.of_le (by simp)).contDiffAt),
      Fin.sum_univ_two, hp00, hp11, add_zero]
  have hΔ_bad : Δ (φ_bad t) 0 = -Real.exp (t * ν) := by
    rw [show φ_bad t = Real.exp (t * ν) • Φ_mode from rfl,
      laplacian_smul (Real.exp (t * ν)) ((hΦ_cd.of_le (by simp)).contDiffAt),
      smul_eq_mul, hΔ0, mul_neg_one]
  have hdt : deriv (fun s ↦ φ_bad s 0) t = ν * Real.exp (t * ν) := by
    rw [((((hasDerivAt_id' t).mul_const ν).exp).mul_const (Φ_mode 0)).deriv]
    dsimp [Φ_mode]; simp [mul_comm]
  have hres : deriv (fun s ↦ φ_bad s 0) t - ν * Δ (φ_bad t) 0 = 2 * ν * Real.exp (t * ν) := by
    rw [hdt, hΔ_bad]; ring
  exact ⟨by dsimp [Φ_mode]; rw [hΔ0]; simp, hres,
    hres ▸ mul_ne_zero (mul_ne_zero two_ne_zero hν) (Real.exp_ne_zero _)⟩

end Papers.arxiv_2311_18308
end
