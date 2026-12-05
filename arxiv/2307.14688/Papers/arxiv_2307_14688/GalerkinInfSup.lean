module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Christian Helanow and Josefin Ahlkrona,
"Theoretical results on a block preconditioner used in ice-sheet modeling: eigenvalue bounds for
singular power-law fluids", arXiv:2307.14688 (v1), https://arxiv.org/abs/2307.14688. Original
paper copyright (c) 2023 Christian Helanow and Josefin Ahlkrona, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors or
copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.PDE.SteadyNavierStokes.SobolevVelocity
public import Papers.arxiv_2307_14688.PowerLawViscosity
public import Papers.arxiv_2307_14688.SchurPreconditioner

/-!
# Conforming Mixed Stokes Galerkin Assembly and Discrete Inf--Sup Eigenproblems

Formalizes in Lean with standard axioms the conforming mixed finite-element Galerkin assembly,
discrete Babuška--Brezzi and viscosity-weighted inf--sup constants, and Qin--Malkus variational
generalized eigenproblem characterizations from `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`,
Sections 2.3, 3, and 4.1):

1. **Conforming mixed Stokes Galerkin assembly (`stokesViscousMatrix`, `stokesDivMatrix`,
   `pressureMassMatrix`, `weightedPressureMassMatrix`, `stokesSchurMatrix`)**:
   stiffness, divergence, pressure mass, viscosity-weighted pressure mass, and Schur complement
   matrices on conforming subspaces `V_h ≤ H¹₀(Ω; ℝ^d)` and `Q_h ≤ L²(Ω)`, positive definiteness,
   saddle-point and block-preconditioner invertibility, and quadratic-form identities.
2. **Discrete inf--sup constants and Qin--Malkus variational generalized eigenproblems
   (`discreteLbbConst`, `discreteWeightedInfSupConst`,
   `sqrt_precondSchurMinEig_lbb_eq_discreteLbbConst`,
   `sqrt_precondSchurMinEig_weighted_eq_discreteWeightedInfSupConst`)**:
   basis-independent variational definitions of `c₀` (`\label{eq:lbb}`) and `c_ν`
   (`\label{eq:nu_infsup}`), algebraic equivalence with `Matrix.algInfSup`, strict positivity under
   full row rank of `B`, and square-root equivalence with the smallest generalized eigenvalue of
   Section 4.1 (`\label{sec:infsupbounds}`).

## Main declarations

* Galerkin assembly: `Papers.«arxiv-2307.14688».weightedStrainBilin`,
  `Papers.«arxiv-2307.14688».l2PressureBilin`,
  `Papers.«arxiv-2307.14688».invWeightedPressureBilin`,
  `Papers.«arxiv-2307.14688».stokesViscousMatrix`,
  `Papers.«arxiv-2307.14688».stokesDivMatrix`,
  `Papers.«arxiv-2307.14688».pressureMassMatrix`,
  `Papers.«arxiv-2307.14688».weightedPressureMassMatrix`,
  `Papers.«arxiv-2307.14688».stokesSchurMatrix`,
  `Papers.«arxiv-2307.14688».posDef_stokesViscousMatrix`,
  `Papers.«arxiv-2307.14688».posDef_pressureMassMatrix`,
  `Papers.«arxiv-2307.14688».posDef_weightedPressureMassMatrix`,
  `Papers.«arxiv-2307.14688».isUnit_stokesSaddleAndPreconditioners`.
* Discrete inf--sup constants and Section 4.1 eigenproblems:
  `Papers.«arxiv-2307.14688».discreteLbbConst`,
  `Papers.«arxiv-2307.14688».discreteWeightedInfSupConst`,
  `Papers.«arxiv-2307.14688».discreteLbbConst_eq_algInfSup`,
  `Papers.«arxiv-2307.14688».discreteWeightedInfSupConst_eq_algInfSup`,
  `Papers.«arxiv-2307.14688».discreteLbbConst_pos`,
  `Papers.«arxiv-2307.14688».discreteWeightedInfSupConst_pos`,
  `Papers.«arxiv-2307.14688».sqrt_precondSchurMinEig_lbb_eq_discreteLbbConst`,
  `Papers.«arxiv-2307.14688».sqrt_precondSchurMinEig_weighted_eq_discreteWeightedInfSupConst`.

## Source correspondence

Formalizes `arXiv:2307.14688v1` (`HelanowAhlkrona2023.tex`):
* Section 2.3 (`\label{eq:lbb}`, `\label{eq:linearsystem}`, `\label{eq:Amatrix}`,
  lines 220--256) and Section 3 (`\label{eq:blockpreconditioner}`, `\label{eq:Mmatrix}`,
  `\label{eq:Mnumatrix}`, `\label{eq:nu_infsup}`, lines 269--327): `stokesViscousMatrix`,
  `stokesDivMatrix`, `pressureMassMatrix`, `weightedPressureMassMatrix`, `stokesSchurMatrix`,
  `discreteLbbConst`, `discreteWeightedInfSupConst`.
* Section 4.1 (`\label{sec:infsupbounds}`, lines 486--500):
  `sqrt_precondSchurMinEig_lbb_eq_discreteLbbConst`,
  `sqrt_precondSchurMinEig_weighted_eq_discreteWeightedInfSupConst`.

## Formalization notes

* Section 2.3 (`HelanowAhlkrona2023.tex`, line 252): the paper prints the subscript typo
  `B_{i,j} := -(∇ · φ_i, ψ_i)` instead of `-(∇ · φ_j, ψ_i)`; `stokesDivMatrix` uses the
  consistent Galerkin indexing `-⟪sobolevDivH10L (φ j), ψ i⟫_ℝ` matching `(B u)_i` in the
  linear system.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_14688

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti TauCeti.PDE
open scoped ENNReal InnerProductSpace Matrix NNReal

attribute [local instance] TauCeti.W1p0.instNormedAddCommGroup TauCeti.W1p0.instInnerProductSpace

/-! ### Section 1: Conforming Mixed Stokes Galerkin Assembly -/

section GalerkinStokesAssembly

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private theorem sobolevH10VecInclL_add (v₁ v₂ : SobolevH10Vec Ω) :
    sobolevH10VecInclL (v₁ + v₂) = sobolevH10VecInclL v₁ + sobolevH10VecInclL v₂ :=
  PiLp.ext fun i ↦ by
    simp only [sobolevH10VecInclL_apply, PiLp.add_apply]
    rfl

private theorem sobolevH10VecInclL_smul (c : ℝ) (v : SobolevH10Vec Ω) :
    sobolevH10VecInclL (c • v) = c • sobolevH10VecInclL v :=
  PiLp.ext fun i ↦ by
    simp only [sobolevH10VecInclL_apply, PiLp.smul_apply]
    rfl

private theorem velocityGradForm_eq_inner (u v : SobolevH10Vec Ω) :
    velocityGradForm Ω u v =
      ⟪sobolevGradL (sobolevH10VecInclL u), sobolevGradL (sobolevH10VecInclL v)⟫_ℝ := by
  rw [velocityGradForm_apply]
  simp only [sobolevH10VecGradL_def, ContinuousLinearMap.comp_apply]

/-- Scalar-weighted strain inner form `(u, v) ↦ ∫_Ω w(x) (Du : Dv)(x) dx` on `H¹(Ω; ℝ^d)`. -/
def weightedStrainForm (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : SobolevH1Vec Ω) : ℝ :=
  ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * strainColon u v x

@[simp, grind =]
theorem weightedStrainForm_apply (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : SobolevH1Vec Ω) :
    weightedStrainForm w u v =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), w x * strainColon u v x := by
  rfl

theorem weightedStrainForm_symm (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (u v : SobolevH1Vec Ω) :
    weightedStrainForm w u v = weightedStrainForm w v u := by
  simp only [weightedStrainForm_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [strainColon_comm]

theorem weightedStrainForm_self (w : EuclideanSpace ℝ (Fin d) → ℝ)
    (u : SobolevH1Vec Ω) :
    weightedStrainForm w u u = weightedStrainNormSq w u := by
  simp only [weightedStrainForm_apply, weightedStrainNormSq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  dsimp only
  rw [strainNormSq_eq_strainColon_self]

theorem weightedStrainForm_add_right {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u v₁ v₂ : SobolevH1Vec Ω) :
    weightedStrainForm w u (v₁ + v₂) =
      weightedStrainForm w u v₁ + weightedStrainForm w u v₂ := by
  simp only [weightedStrainForm_apply]
  have hint1 := (integrable_strainColon u v₁).bdd_mul (c := C) hw_meas hw_bd
  have hint2 := (integrable_strainColon u v₂).bdd_mul (c := C) hw_meas hw_bd
  rw [← integral_add hint1 hint2]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_add_right u v₁ v₂] with x hx
  rw [hx, mul_add]

theorem weightedStrainForm_smul_right {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (u v : SobolevH1Vec Ω) :
    weightedStrainForm w u (c • v) = c * weightedStrainForm w u v := by
  simp only [weightedStrainForm_apply, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [ae_strainColon_smul_right c u v] with x hx
  rw [hx]
  ring

theorem weightedStrainForm_add_left {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u₁ u₂ v : SobolevH1Vec Ω) :
    weightedStrainForm w (u₁ + u₂) v =
      weightedStrainForm w u₁ v + weightedStrainForm w u₂ v := by
  rw [weightedStrainForm_symm, weightedStrainForm_add_right hw_meas hw_bd,
    weightedStrainForm_symm w v u₁, weightedStrainForm_symm w v u₂]

theorem weightedStrainForm_smul_left {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (c : ℝ) (u v : SobolevH1Vec Ω) :
    weightedStrainForm w (c • u) v = c * weightedStrainForm w u v := by
  rw [weightedStrainForm_symm, weightedStrainForm_smul_right, weightedStrainForm_symm]

private def weightedStrainRight {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u : SobolevH10Vec Ω) :
    SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun v := weightedStrainForm w (sobolevH10VecInclL u) (sobolevH10VecInclL v)
  map_add' v₁ v₂ :=
    (congrArg (weightedStrainForm w (sobolevH10VecInclL u)) (sobolevH10VecInclL_add v₁ v₂)).trans
      (weightedStrainForm_add_right hw_meas hw_bd _ _ _)
  map_smul' c v :=
    (congrArg (weightedStrainForm w (sobolevH10VecInclL u)) (sobolevH10VecInclL_smul c v)).trans
      (weightedStrainForm_smul_right c _ _)

private theorem weightedStrainRight_add {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u₁ u₂ : SobolevH10Vec Ω) :
    weightedStrainRight hw_meas hw_bd (u₁ + u₂) =
      weightedStrainRight hw_meas hw_bd u₁ + weightedStrainRight hw_meas hw_bd u₂ :=
  LinearMap.ext fun v ↦
    (congrArg (fun z ↦ weightedStrainForm w z (sobolevH10VecInclL v))
      (sobolevH10VecInclL_add u₁ u₂)).trans
      (weightedStrainForm_add_left hw_meas hw_bd _ _ _)

private theorem weightedStrainRight_smul {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (c : ℝ) (u : SobolevH10Vec Ω) :
    weightedStrainRight hw_meas hw_bd (c • u) =
      (RingHom.id ℝ) c • weightedStrainRight hw_meas hw_bd u :=
  LinearMap.ext fun v ↦
    (congrArg (fun z ↦ weightedStrainForm w z (sobolevH10VecInclL v))
      (sobolevH10VecInclL_smul c u)).trans
      (weightedStrainForm_smul_left c _ _)

/-- Viscosity-weighted strain inner product `(u, v) ↦ ∫_Ω w(x) (Du : Dv)(x) dx` on
`H¹₀(Ω; ℝ^d)` inducing the norm `‖w^{1/2} Du‖` in the weighted inf--sup condition
(`\label{eq:nu_infsup}`, line 308). -/
def weightedStrainBilin {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C) :
    SobolevH10Vec Ω →ₗ[ℝ] SobolevH10Vec Ω →ₗ[ℝ] ℝ where
  toFun := weightedStrainRight hw_meas hw_bd
  map_add' := weightedStrainRight_add hw_meas hw_bd
  map_smul' := weightedStrainRight_smul hw_meas hw_bd

@[simp, grind =]
theorem weightedStrainBilin_apply {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u v : SobolevH10Vec Ω) :
    weightedStrainBilin hw_meas hw_bd u v =
      weightedStrainForm w (sobolevH10VecInclL u) (sobolevH10VecInclL v) := by
  rfl

theorem weightedStrainBilin_symm {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u v : SobolevH10Vec Ω) :
    weightedStrainBilin hw_meas hw_bd u v = weightedStrainBilin hw_meas hw_bd v u :=
  (weightedStrainBilin_apply hw_meas hw_bd u v).trans
    ((weightedStrainForm_symm w _ _).trans (weightedStrainBilin_apply hw_meas hw_bd v u).symm)

theorem weightedStrainBilin_self {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    (u : SobolevH10Vec Ω) :
    weightedStrainBilin hw_meas hw_bd u u = weightedStrainNormSq w (sobolevH10VecInclL u) :=
  (weightedStrainBilin_apply hw_meas hw_bd u u).trans
    (weightedStrainForm_self w (sobolevH10VecInclL u))

theorem weightedStrainBilin_pos
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m M : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    {C : ℝ} (hw_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖w x‖ ≤ C)
    {u : SobolevH10Vec Ω} (hu : u ≠ 0) :
    0 < weightedStrainBilin hw_meas hw_bd u u := by
  rw [weightedStrainBilin_self]
  have hstrain_ne : sobolevSymmStrainL (sobolevH10VecInclL u) ≠ 0 :=
    fun h0 ↦ hu (eq_zero_of_sobolevSymmStrainL_eq_zero hb h0)
  have hpos : 0 < m * ‖sobolevSymmStrainL (sobolevH10VecInclL u)‖ ^ 2 :=
    mul_pos hm (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hstrain_ne))
  exact lt_of_lt_of_le hpos
    (mul_norm_symmStrain_sq_le_weightedStrainNormSq hw_meas hm.le hw_lo hw_hi _)

/-- Standard `L²(Ω)` pressure inner product `(p, q) ↦ ⟪p, q⟫_{L²(Ω)}` inducing the pressure
mass matrix `M` (`\label{eq:Mmatrix}`, line 282). -/
def l2PressureBilin (Ω : Opens (EuclideanSpace ℝ (Fin d))) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ] ℝ where
  toFun p :=
    { toFun := fun q ↦ ⟪p, q⟫_ℝ
      map_add' := fun q₁ q₂ ↦ inner_add_right p q₁ q₂
      map_smul' := fun c q ↦ by rw [real_inner_smul_right, RingHom.id_apply, smul_eq_mul] }
  map_add' p₁ p₂ := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, inner_add_left]
  map_smul' c p := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      real_inner_smul_left, smul_eq_mul]

@[simp, grind =]
theorem l2PressureBilin_apply
    (p q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    l2PressureBilin Ω p q = ⟪p, q⟫_ℝ := by
  rfl

theorem l2PressureBilin_symm
    (p q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    l2PressureBilin Ω p q = l2PressureBilin Ω q p :=
  real_inner_comm q p

theorem l2PressureBilin_self
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    l2PressureBilin Ω p p = ‖p‖ ^ 2 :=
  real_inner_self_eq_norm_sq p

/-- Inverse-viscosity-weighted `L²(Ω)` pressure inner product `(p, q) ↦ ∫_Ω w(x)⁻¹ p(x) q(x) dx`
inducing the viscosity-scaled pressure mass matrix `M_ν` (`\label{eq:Mnumatrix}`, line 293). -/
def invWeightedPressureBilin {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x) :
    Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ]
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →ₗ[ℝ] ℝ where
  toFun p :=
    have hinv_meas : AEStronglyMeasurable (fun x ↦ (w x)⁻¹)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      hw_meas.aemeasurable.inv.aestronglyMeasurable
    have hinv_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖(w x)⁻¹‖ ≤ m⁻¹ := by
      filter_upwards [hw_lo] with x hx
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans hx))]
      exact inv_anti₀ hm hx
    { toFun := fun q ↦ ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (w x)⁻¹ * (p x * q x)
      map_add' := fun q₁ q₂ ↦ by
        have hint1 := (((Lp.memLp p).integrable_mul (Lp.memLp q₁)).bdd_mul
          (c := m⁻¹) hinv_meas hinv_bd)
        have hint2 := (((Lp.memLp p).integrable_mul (Lp.memLp q₂)).bdd_mul
          (c := m⁻¹) hinv_meas hinv_bd)
        have hadd := integral_add hint1 hint2
        simp only [Pi.mul_apply] at hadd
        rw [← hadd]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add q₁ q₂] with x hx
        rw [hx, Pi.add_apply]
        ring
      map_smul' := fun c q ↦ by
        rw [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c q] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
  map_add' p₁ p₂ := by
    have hinv_meas : AEStronglyMeasurable (fun x ↦ (w x)⁻¹)
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) :=
      hw_meas.aemeasurable.inv.aestronglyMeasurable
    have hinv_bd : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), ‖(w x)⁻¹‖ ≤ m⁻¹ := by
      filter_upwards [hw_lo] with x hx
      rw [Real.norm_of_nonneg (inv_nonneg.mpr (hm.le.trans hx))]
      exact inv_anti₀ hm hx
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    have hint1 := (((Lp.memLp p₁).integrable_mul (Lp.memLp q)).bdd_mul
      (c := m⁻¹) hinv_meas hinv_bd)
    have hint2 := (((Lp.memLp p₂).integrable_mul (Lp.memLp q)).bdd_mul
      (c := m⁻¹) hinv_meas hinv_bd)
    have hadd := integral_add hint1 hint2
    simp only [Pi.mul_apply] at hadd
    rw [← hadd]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_add p₁ p₂] with x hx
    rw [hx, Pi.add_apply]
    ring
  map_smul' c p := by
    ext q
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      smul_eq_mul, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_smul c p] with x hx
    rw [hx, Pi.smul_apply, smul_eq_mul]
    ring

@[simp, grind =]
theorem invWeightedPressureBilin_apply {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (p q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    invWeightedPressureBilin hw_meas hm hw_lo p q =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))), (w x)⁻¹ * (p x * q x) := by
  rfl

theorem invWeightedPressureBilin_symm {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (p q : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    invWeightedPressureBilin hw_meas hm hw_lo p q =
      invWeightedPressureBilin hw_meas hm hw_lo q p := by
  rw [invWeightedPressureBilin_apply, invWeightedPressureBilin_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

theorem invWeightedPressureBilin_self {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    invWeightedPressureBilin hw_meas hm hw_lo p p = invWeightedL2NormSq w p := by
  rw [invWeightedPressureBilin_apply, invWeightedL2NormSq_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

theorem invWeightedPressureBilin_pos {w : EuclideanSpace ℝ (Fin d) → ℝ}
    (hw_meas : AEStronglyMeasurable w
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {m M : ℝ} (hm : 0 < m)
    (hw_lo : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), m ≤ w x)
    (hw_hi : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), w x ≤ M)
    {p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))} (hp : p ≠ 0) :
    0 < invWeightedPressureBilin hw_meas hm hw_lo p p := by
  rw [invWeightedPressureBilin_self]
  have hne : NeBot (ae (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) := by
    rw [Filter.neBot_iff]
    intro hbot
    have h0 : ‖p‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_eq_zero_of_ae (by rw [hbot]; trivial)
    exact hp (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))
  have hM_pos : 0 < M := by
    obtain ⟨x, hlo, hhi⟩ := (hw_lo.and hw_hi).exists
    exact lt_of_lt_of_le (hm.trans_le hlo) hhi
  have hpos : 0 < M⁻¹ * ‖p‖ ^ 2 :=
    mul_pos (inv_pos.mpr hM_pos) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hp))
  exact lt_of_lt_of_le hpos (inv_mul_norm_sq_le_invWeightedL2NormSq hw_meas hm hw_lo hw_hi p)

section DiscreteMatrices

variable {ι κ : Type*}

private theorem incl_finset_sum_smul (s : Finset ι) (v : ι → ℝ) (φ : ι → SobolevH10Vec Ω) :
    ∑ i ∈ s, v i • sobolevH10VecInclL (φ i) =
      sobolevH10VecInclL (∑ i ∈ s, v i • φ i) := by
  classical
  refine PiLp.ext fun k ↦ ?_
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha, PiLp.add_apply, PiLp.smul_apply,
      sobolevH10VecInclL_apply] at ih ⊢
    rw [ih]
    rfl

private theorem div_finset_sum_smul (s : Finset ι) (v : ι → ℝ) (φ : ι → SobolevH10Vec Ω) :
    ∑ i ∈ s, v i • sobolevDivH10L (φ i) =
      sobolevDivH10L (∑ i ∈ s, v i • φ i) := by
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]

private theorem sobolevH1_bilin_sum_right {F : SobolevH1Vec Ω → SobolevH1Vec Ω → ℝ}
    (hsymm : ∀ u w, F u w = F w u)
    (hadd : ∀ u₁ u₂ w, F (u₁ + u₂) w = F u₁ w + F u₂ w)
    (hzero : ∀ w, F 0 w = 0)
    (hsmul : ∀ (c : ℝ) u w, F (c • u) w = c * F u w)
    (u : SobolevH1Vec Ω) {t : Finset ι} (v : ι → ℝ) (e : ι → SobolevH1Vec Ω) :
    F u (∑ j ∈ t, v j • e j) = ∑ j ∈ t, F u (e j) * v j := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, hsymm u 0, hzero, Finset.sum_empty]
  | insert j t hj iht =>
    rw [Finset.sum_insert hj, hsymm u (v j • e j + ∑ x ∈ t, v x • e x), hadd, hsmul,
      hsymm (e j) u, hsymm (∑ x ∈ t, v x • e x) u, iht, Finset.sum_insert hj]
    ring

private theorem sobolevH1_symm_bilin_sum_pair {F : SobolevH1Vec Ω → SobolevH1Vec Ω → ℝ}
    (hsymm : ∀ u w, F u w = F w u)
    (hadd : ∀ u₁ u₂ w, F (u₁ + u₂) w = F u₁ w + F u₂ w)
    (hzero : ∀ w, F 0 w = 0)
    (hsmul : ∀ (c : ℝ) u w, F (c • u) w = c * F u w)
    {s t : Finset ι} (v : ι → ℝ) (e : ι → SobolevH1Vec Ω) :
    F (∑ i ∈ s, v i • e i) (∑ j ∈ t, v j • e j) =
      ∑ i ∈ s, v i * ∑ j ∈ t, F (e i) (e j) * v j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hadd, hsmul, ih, Finset.sum_insert hi,
      sobolevH1_bilin_sum_right hsymm hadd hzero hsmul]

private theorem l2_bilin_sum_right
    {F : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → ℝ}
    (hsymm : ∀ p q, F p q = F q p)
    (hadd : ∀ p₁ p₂ q, F (p₁ + p₂) q = F p₁ q + F p₂ q)
    (hzero : ∀ q, F 0 q = 0)
    (hsmul : ∀ (c : ℝ) p q, F (c • p) q = c * F p q)
    (p : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    {t : Finset κ} (q : κ → ℝ)
    (e : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    F p (∑ j ∈ t, q j • e j) = ∑ j ∈ t, F p (e j) * q j := by
  classical
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, hsymm p 0, hzero, Finset.sum_empty]
  | insert j t hj iht =>
    rw [Finset.sum_insert hj, hsymm p (q j • e j + ∑ x ∈ t, q x • e x), hadd, hsmul,
      hsymm (e j) p, hsymm (∑ x ∈ t, q x • e x) p, iht, Finset.sum_insert hj]
    ring

private theorem l2_symm_bilin_sum_pair
    {F : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) →
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))) → ℝ}
    (hsymm : ∀ p q, F p q = F q p)
    (hadd : ∀ p₁ p₂ q, F (p₁ + p₂) q = F p₁ q + F p₂ q)
    (hzero : ∀ q, F 0 q = 0)
    (hsmul : ∀ (c : ℝ) p q, F (c • p) q = c * F p q)
    {s t : Finset κ} (q : κ → ℝ)
    (e : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    F (∑ i ∈ s, q i • e i) (∑ j ∈ t, q j • e j) =
      ∑ i ∈ s, q i * ∑ j ∈ t, F (e i) (e j) * q j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hzero]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, hadd, hsmul, ih, Finset.sum_insert hi,
      l2_bilin_sum_right hsymm hadd hzero hsmul]

private theorem l2_inner_sum_right {s : Finset κ}
    (f : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : κ → ℝ) (g : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪f, ∑ i ∈ s, q i • g i⟫_ℝ = ∑ i ∈ s, ⟪f, g i⟫_ℝ * q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, inner_add_right, real_inner_smul_right, ih, Finset.sum_insert hi]
    ring

private theorem l2_inner_sum_pair {s : Finset ι} {t : Finset κ}
    (v : ι → ℝ) (f : ι → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (q : κ → ℝ) (g : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    ⟪∑ j ∈ s, v j • f j, ∑ i ∈ t, q i • g i⟫_ℝ =
      ∑ j ∈ s, v j * ∑ i ∈ t, ⟪f j, g i⟫_ℝ * q i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, inner_add_left, real_inner_smul_left, ih, Finset.sum_insert hj,
      l2_inner_sum_right]

/-- Discrete linearized viscous stiffness matrix `A_{i,j} = a'(u^k)(φ_j, φ_i) = a'(u^k)(φ_i, φ_j)`
(`\label{eq:Amatrix}`, line 251) on a velocity basis family `φ : ι → SobolevH10Vec Ω`. -/
def stokesViscousMatrix (ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    linearizedViscousForm ν₀ ε p γ u_k
      (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j))

@[simp, grind =]
theorem stokesViscousMatrix_apply (ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) (i j : ι) :
    stokesViscousMatrix ν₀ ε p γ u_k φ i j =
      linearizedViscousForm ν₀ ε p γ u_k
        (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j)) := by
  rfl

/-- Symmetry of `stokesViscousMatrix`. -/
theorem isSymm_stokesViscousMatrix (ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) :
    (stokesViscousMatrix ν₀ ε p γ u_k φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stokesViscousMatrix_apply]
  exact linearizedViscousForm_symm ν₀ ε p γ u_k _ _

/-- Quadratic-form evaluation `v ⬝ᵥ (A *ᵥ v) = a'(u^k)(v_h, v_h)` for `v_h = ∑ i, v i • φ i`. -/
theorem dotProduct_stokesViscousMatrix_mulVec [Fintype ι] {ν₀ ε p : ℝ} (hν : 0 ≤ ν₀) (hε : 0 < ε)
    (hp : p ≤ 2) (γ : ℝ) (u_k : SobolevH1Vec Ω) (φ : ι → SobolevH10Vec Ω) (v : ι → ℝ) :
    v ⬝ᵥ (stokesViscousMatrix ν₀ ε p γ u_k φ *ᵥ v) =
      linearizedViscousForm ν₀ ε p γ u_k
        (sobolevH10VecInclL (∑ i, v i • φ i)) (sobolevH10VecInclL (∑ i, v i • φ i)) := by
  rw [← incl_finset_sum_smul Finset.univ v φ,
    sobolevH1_symm_bilin_sum_pair
      (linearizedViscousForm_symm ν₀ ε p γ u_k)
      (linearizedViscousForm_add_left hν hε hp γ u_k)
      (linearizedViscousForm_zero_left ν₀ ε p γ u_k)
      (fun c u w ↦ linearizedViscousForm_smul_left ν₀ ε p γ c u_k u w)]
  simp only [dotProduct, Matrix.mulVec, stokesViscousMatrix_apply]

/-- Positive definiteness of `stokesViscousMatrix` on bounded domains under `HasBoundedStrain u_k`
and linear independence of `φ` when `0 < ν₀`, `0 < ε`, `p ≤ 2`, `0 ≤ γ`, and `0 < 1 + γ(p - 2)`. -/
theorem posDef_stokesViscousMatrix [Finite ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2)) {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (stokesViscousMatrix ν₀ ε p γ u_k φ).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_stokesViscousMatrix ν₀ ε p γ u_k φ))
    fun v hv ↦ ?_
  rw [star_trivial, dotProduct_stokesViscousMatrix_mulVec hν.le hε hp γ u_k φ v,
    ← linearizedViscousBilin_apply hν.le hε hp γ u_k]
  have hu_ne : (∑ i, v i • φ i) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ Fintype.linearIndependent_iff.mp hφ v h0 i)
  exact linearizedViscousBilin_pos hb hν hε hp hγ hγp hu_k hu_ne

/-- Discrete divergence–pressure coupling matrix `B_{i,j} = -(∇ · φ_j, ψ_i)_Ω` (line 252) on
velocity and pressure basis families `φ` and `ψ`. -/
def stokesDivMatrix (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ -⟪sobolevDivH10L (φ j), ψ i⟫_ℝ

@[simp, grind =]
theorem stokesDivMatrix_apply (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (i : κ) (j : ι) :
    stokesDivMatrix φ ψ i j = -⟪sobolevDivH10L (φ j), ψ i⟫_ℝ := by
  rfl

/-- Coordinate pairing `v ⬝ᵥ ((-B)ᵀ *ᵥ q) = ⟪∇ · v_h, q_h⟫_{L²(Ω)}`. -/
theorem dotProduct_neg_stokesDivMatrix_transpose_mulVec [Fintype ι] [Fintype κ]
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))
    (v : ι → ℝ) (q : κ → ℝ) :
    v ⬝ᵥ ((-(stokesDivMatrix φ ψ))ᵀ *ᵥ q) =
      ⟪sobolevDivH10L (∑ j, v j • φ j), ∑ i, q i • ψ i⟫_ℝ := by
  rw [← div_finset_sum_smul Finset.univ v φ, l2_inner_sum_pair]
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.neg_apply,
    stokesDivMatrix_apply, neg_neg]

/-- Discrete pressure mass matrix `M_{i,j} = (ψ_i, ψ_j)_Ω` (`\label{eq:Mmatrix}`, line 282). -/
def pressureMassMatrix
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦ ⟪ψ i, ψ j⟫_ℝ

@[simp, grind =]
theorem pressureMassMatrix_apply
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (i j : κ) :
    pressureMassMatrix ψ i j = ⟪ψ i, ψ j⟫_ℝ := by
  rfl

/-- Symmetry of `pressureMassMatrix`. -/
theorem isSymm_pressureMassMatrix
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (pressureMassMatrix ψ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, pressureMassMatrix_apply]
  exact real_inner_comm _ _

/-- Quadratic-form evaluation `q ⬝ᵥ (M *ᵥ q) = ‖∑ i, q i • ψ i‖²`. -/
theorem dotProduct_pressureMassMatrix_mulVec [Fintype κ]
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (q : κ → ℝ) :
    q ⬝ᵥ (pressureMassMatrix ψ *ᵥ q) = ‖∑ i, q i • ψ i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq (∑ i, q i • ψ i),
    l2_symm_bilin_sum_pair (F := fun p₁ p₂ ↦ ⟪p₁, p₂⟫_ℝ)
      (fun p₁ p₂ ↦ real_inner_comm p₂ p₁)
      (fun p₁ p₂ r ↦ inner_add_left p₁ p₂ r)
      (fun r ↦ inner_zero_left r)
      (fun c p r ↦ real_inner_smul_left p r c)]
  simp only [dotProduct, Matrix.mulVec, pressureMassMatrix_apply]

/-- Positive definiteness of `pressureMassMatrix ψ` for linearly independent `ψ`. -/
theorem posDef_pressureMassMatrix [Finite κ]
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    (pressureMassMatrix ψ).PosDef := by
  let _ : Fintype κ := Fintype.ofFinite κ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans (isSymm_pressureMassMatrix ψ))
    fun q hq ↦ ?_
  rw [star_trivial, dotProduct_pressureMassMatrix_mulVec]
  have hq_ne : (∑ i, q i • ψ i) ≠ 0 := fun h0 ↦
    hq (funext fun i ↦ Fintype.linearIndependent_iff.mp hψ q h0 i)
  exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq_ne)

/-- Discrete viscosity-scaled pressure mass matrix `M_{ν, i, j} = (ν_k⁻¹ ψ_i, ψ_j)_Ω`
(`\label{eq:Mnumatrix}`, line 293). -/
def weightedPressureMassMatrix (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Matrix κ κ ℝ :=
  Matrix.of fun i j ↦
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      (powerLawViscosity ν₀ ε p u_k x)⁻¹ * (ψ i x * ψ j x)

@[simp, grind =]
theorem weightedPressureMassMatrix_apply (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (i j : κ) :
    weightedPressureMassMatrix ν₀ ε p u_k ψ i j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        (powerLawViscosity ν₀ ε p u_k x)⁻¹ * (ψ i x * ψ j x) := by
  rfl

/-- Symmetry of `weightedPressureMassMatrix`. -/
theorem isSymm_weightedPressureMassMatrix (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (weightedPressureMassMatrix ν₀ ε p u_k ψ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, weightedPressureMassMatrix_apply]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  ring

/-- Quadratic-form evaluation `q ⬝ᵥ (M_ν *ᵥ q) = ‖ν_k^{-1/2} (∑ i, q i • ψ i)‖²`. -/
theorem dotProduct_weightedPressureMassMatrix_mulVec [Fintype κ] {ν₀ ε p : ℝ}
    (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) (q : κ → ℝ) :
    q ⬝ᵥ (weightedPressureMassMatrix ν₀ ε p u_k ψ *ᵥ q) =
      invWeightedL2NormSq (powerLawViscosity ν₀ ε p u_k) (∑ i, q i • ψ i) := by
  let b := invWeightedPressureBilin (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
    (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
    (hu_k.ae_le_powerLawViscosity hν.le hε hp)
  rw [← invWeightedPressureBilin_self (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
      (hu_k.ae_le_powerLawViscosity hν.le hε hp),
    l2_symm_bilin_sum_pair (F := fun p₁ p₂ ↦ b p₁ p₂)
      (fun p₁ p₂ ↦ invWeightedPressureBilin_symm _ _ _ p₁ p₂)
      (fun p₁ p₂ r ↦ by rw [map_add, LinearMap.add_apply])
      (fun r ↦ by rw [map_zero, LinearMap.zero_apply])
      (fun c p r ↦ by rw [map_smul, LinearMap.smul_apply, smul_eq_mul])]
  simp only [dotProduct, Matrix.mulVec, weightedPressureMassMatrix_apply, b,
    invWeightedPressureBilin_apply]

/-- Positive definiteness of `weightedPressureMassMatrix` under `HasBoundedStrain u_k` and linear
independence of `ψ` (`0 < ν₀`, `0 < ε`, `p ≤ 2`). -/
theorem posDef_weightedPressureMassMatrix [Finite κ] {ν₀ ε p : ℝ}
    (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    (weightedPressureMassMatrix ν₀ ε p u_k ψ).PosDef := by
  let _ : Fintype κ := Fintype.ofFinite κ
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_weightedPressureMassMatrix ν₀ ε p u_k ψ))
    fun q hq ↦ ?_
  rw [star_trivial, dotProduct_weightedPressureMassMatrix_mulVec hν hε hp hu_k ψ q,
    ← invWeightedPressureBilin_self (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
      (hu_k.ae_le_powerLawViscosity hν.le hε hp)]
  have hq_ne : (∑ i, q i • ψ i) ≠ 0 := fun h0 ↦
    hq (funext fun i ↦ Fintype.linearIndependent_iff.mp hψ q h0 i)
  exact invWeightedPressureBilin_pos
    (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
    (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
    (hu_k.ae_le_powerLawViscosity hν.le hε hp)
    (Filter.Eventually.of_forall (powerLawViscosity_le_nuMax hν.le hε hp u_k)) hq_ne

/-- Discrete Stokes Schur complement `S = B A⁻¹ Bᵀ` (line 277). -/
def stokesSchurMatrix [Fintype ι] [DecidableEq ι] (ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) : Matrix κ κ ℝ :=
  schurMatrix (stokesViscousMatrix ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ)

theorem stokesSchurMatrix_def [Fintype ι] [DecidableEq ι] (ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    stokesSchurMatrix ν₀ ε p γ u_k φ ψ =
      schurMatrix (stokesViscousMatrix ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ) := by
  rfl

/-- Symmetry of `stokesSchurMatrix`. -/
theorem isSymm_stokesSchurMatrix [Fintype ι] [DecidableEq ι] (ν₀ ε p γ : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω)
    (ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) :
    (stokesSchurMatrix ν₀ ε p γ u_k φ ψ).IsSymm :=
  isSymm_schurMatrix (isSymm_stokesViscousMatrix ν₀ ε p γ u_k φ) _

/-- Invertibility of the discrete saddle-point system (`\label{eq:linearsystem}`) and ideal
left/right block preconditioners (`\label{eq:blockpreconditioner}`) with `S̃ = M` or `S̃ = M_ν`. -/
theorem isUnit_stokesSaddleAndPreconditioners
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p γ : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2) (hγ : 0 ≤ γ)
    (hγp : 0 < 1 + γ * (p - 2)) {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    IsUnit (saddleBlockMatrix (stokesViscousMatrix ν₀ ε p γ u_k φ) (stokesDivMatrix φ ψ)) ∧
      IsUnit (leftBlockPreconditioner (stokesViscousMatrix ν₀ ε p γ u_k φ)
        (stokesDivMatrix φ ψ) (pressureMassMatrix ψ)) ∧
      IsUnit (leftBlockPreconditioner (stokesViscousMatrix ν₀ ε p γ u_k φ)
        (stokesDivMatrix φ ψ) (weightedPressureMassMatrix ν₀ ε p u_k ψ)) ∧
      IsUnit (rightBlockPreconditioner (stokesViscousMatrix ν₀ ε p γ u_k φ)
        (stokesDivMatrix φ ψ) (weightedPressureMassMatrix ν₀ ε p u_k ψ)) := by
  have hA := (posDef_stokesViscousMatrix hb hν hε hp hγ hγp hu_k hφ).isUnit
  have hM := (posDef_pressureMassMatrix hψ).isUnit
  have hMnu := (posDef_weightedPressureMassMatrix hν hε hp hu_k hψ).isUnit
  exact ⟨(isUnit_saddleBlockMatrix_iff (posDef_stokesViscousMatrix hb hν hε hp hγ hγp hu_k hφ)).mpr
      hB,
    isUnit_leftBlockPreconditioner_iff.mpr ⟨hA, hM⟩,
    isUnit_leftBlockPreconditioner_iff.mpr ⟨hA, hMnu⟩,
    isUnit_rightBlockPreconditioner_iff.mpr ⟨hA, hMnu⟩⟩

end DiscreteMatrices

end GalerkinStokesAssembly

/-! ### Section 2: Discrete Inf--Sup Constants `c₀`, `c_ν` and Qin--Malkus Eigenproblems -/

section DiscreteInfSupAndMalkus

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- Basis-independent discrete Babuška--Brezzi (LBB) inf--sup constant `c₀` (`\label{eq:lbb}`,
line 222) on conforming finite-element subspaces `V_h ≤ H¹₀(Ω; ℝ^d)` and `Q_h ≤ L²(Ω)` equipped
with the `H¹₀` gradient norm `‖∇u_h‖` and `L²(Ω)` norm `‖q_h‖`. -/
def discreteLbbConst
    (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) : ℝ :=
  sInf (Set.range fun q : {q : Q_h // q ≠ 0} ↦
    sSup (Set.range fun u : {u : V_h // u ≠ 0} ↦
      ⟪sobolevDivH10L (u.1 : SobolevH10Vec Ω),
        (q.1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ /
        (‖sobolevGradL (sobolevH10VecInclL (u.1 : SobolevH10Vec Ω))‖ *
          ‖(q.1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))‖)))

/-- Basis-independent discrete viscosity-weighted inf--sup constant `c_ν` (`\label{eq:nu_infsup}`,
line 308) on conforming subspaces `V_h ≤ H¹₀(Ω; ℝ^d)` and `Q_h ≤ L²(Ω)` equipped with the
viscosity-weighted norms `‖ν_k^{1/2} Du_h‖` and `‖ν_k^{-1/2} q_h‖`. -/
def discreteWeightedInfSupConst (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (V_h : Submodule ℝ (SobolevH10Vec Ω))
    (Q_h : Submodule ℝ (Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))) : ℝ :=
  sInf (Set.range fun q : {q : Q_h // q ≠ 0} ↦
    sSup (Set.range fun u : {u : V_h // u ≠ 0} ↦
      ⟪sobolevDivH10L (u.1 : SobolevH10Vec Ω),
        (q.1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))⟫_ℝ /
        (Real.sqrt (weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k)
            (sobolevH10VecInclL (u.1 : SobolevH10Vec Ω))) *
          Real.sqrt (invWeightedL2NormSq (powerLawViscosity ν₀ ε p u_k)
            (q.1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d)))))))))

section BasisFormulas

variable {ι κ : Type*}

/-- Discrete `H¹₀(Ω; ℝ^d)` gradient Gram matrix on a velocity basis family `φ`. -/
def stokesGradInnerMatrix (φ : ι → SobolevH10Vec Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ⟪sobolevGradL (sobolevH10VecInclL (φ i)), sobolevGradL (sobolevH10VecInclL (φ j))⟫_ℝ

@[simp, grind =]
theorem stokesGradInnerMatrix_apply (φ : ι → SobolevH10Vec Ω) (i j : ι) :
    stokesGradInnerMatrix φ i j =
      ⟪sobolevGradL (sobolevH10VecInclL (φ i)), sobolevGradL (sobolevH10VecInclL (φ j))⟫_ℝ := by
  rfl

/-- Symmetry of `stokesGradInnerMatrix`. -/
theorem isSymm_stokesGradInnerMatrix (φ : ι → SobolevH10Vec Ω) :
    (stokesGradInnerMatrix φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stokesGradInnerMatrix_apply]
  exact real_inner_comm _ _

/-- Quadratic-form evaluation `v ⬝ᵥ (G *ᵥ v) = ‖∇ v_h‖²` for `stokesGradInnerMatrix φ`. -/
theorem dotProduct_stokesGradInnerMatrix_mulVec [Fintype ι]
    (φ : ι → SobolevH10Vec Ω) (v : ι → ℝ) :
    v ⬝ᵥ (stokesGradInnerMatrix φ *ᵥ v) =
      ‖sobolevGradL (sobolevH10VecInclL (∑ i, v i • φ i))‖ ^ 2 := by
  have hmat : Matrix.galerkinStiffness (velocityGradForm Ω) φ = stokesGradInnerMatrix φ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, velocityGradForm_eq_inner,
      stokesGradInnerMatrix_apply]
    exact real_inner_comm _ _
  have h1 := Matrix.dotProduct_mulVec_galerkinStiffness (velocityGradForm Ω) φ v v
  rw [hmat] at h1
  refine h1.trans ?_
  exact (velocityGradForm_eq_inner _ _).trans (real_inner_self_eq_norm_sq _)

/-- Positive definiteness of `stokesGradInnerMatrix φ` on a bounded open domain `Ω` for linearly
independent `φ`. -/
theorem posDef_stokesGradInnerMatrix [Finite ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (stokesGradInnerMatrix φ).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_stokesGradInnerMatrix φ)) fun v hv ↦ ?_
  rw [star_trivial, dotProduct_stokesGradInnerMatrix_mulVec,
    ← real_inner_self_eq_norm_sq (sobolevGradL (sobolevH10VecInclL (∑ i, v i • φ i))),
    ← velocityGradForm_eq_inner]
  have hu_ne : (∑ i, v i • φ i) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ Fintype.linearIndependent_iff.mp hφ v h0 i)
  exact (isInnerProductForm_velocityGradForm hb).apply_self_pos hu_ne

/-- Discrete viscosity-weighted strain Gram matrix `A_{ν, D, i, j} = (ν_k Dφ_i, Dφ_j)_Ω` on a
velocity basis family `φ`. -/
def stokesWeightedStrainInnerMatrix (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦
    ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
      powerLawViscosity ν₀ ε p u_k x *
        strainColon (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j)) x

@[simp, grind =]
theorem stokesWeightedStrainInnerMatrix_apply (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) (i j : ι) :
    stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ i j =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin d))),
        powerLawViscosity ν₀ ε p u_k x *
          strainColon (sobolevH10VecInclL (φ i)) (sobolevH10VecInclL (φ j)) x := by
  rfl

/-- Symmetry of `stokesWeightedStrainInnerMatrix`. -/
theorem isSymm_stokesWeightedStrainInnerMatrix (ν₀ ε p : ℝ) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) :
    (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, stokesWeightedStrainInnerMatrix_apply]
  exact weightedStrainForm_symm _ _ _

private theorem ae_norm_powerLawViscosity_le_nuMax {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k : SobolevH1Vec Ω) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))),
      ‖powerLawViscosity ν₀ ε p u_k x‖ ≤ nuMax ν₀ ε p :=
  Filter.Eventually.of_forall fun x ↦ by
    rw [Real.norm_of_nonneg (powerLawViscosity_nonneg hν hε p u_k x)]
    exact powerLawViscosity_le_nuMax hν hε hp u_k x

/-- Quadratic-form evaluation `v ⬝ᵥ (A_{ν, D} *ᵥ v) = ‖ν_k^{1/2} D v_h‖²` for
`stokesWeightedStrainInnerMatrix`. -/
theorem dotProduct_stokesWeightedStrainInnerMatrix_mulVec [Fintype ι] {ν₀ ε p : ℝ}
    (hν : 0 ≤ ν₀) (hε : 0 < ε) (hp : p ≤ 2) (u_k : SobolevH1Vec Ω)
    (φ : ι → SobolevH10Vec Ω) (v : ι → ℝ) :
    v ⬝ᵥ (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ *ᵥ v) =
      weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k)
        (sobolevH10VecInclL (∑ i, v i • φ i)) := by
  have hbd := ae_norm_powerLawViscosity_le_nuMax hν hε hp u_k
  rw [← incl_finset_sum_smul Finset.univ v φ, ← weightedStrainForm_self,
    sobolevH1_symm_bilin_sum_pair
      (weightedStrainForm_symm (powerLawViscosity ν₀ ε p u_k))
      (weightedStrainForm_add_left (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k) hbd)
      (fun w ↦ by
        simpa using weightedStrainForm_smul_left (w := powerLawViscosity ν₀ ε p u_k) 0 0 w)
      (weightedStrainForm_smul_left (w := powerLawViscosity ν₀ ε p u_k))]
  simp only [dotProduct, Matrix.mulVec, stokesWeightedStrainInnerMatrix_apply,
    weightedStrainForm_apply]

/-- Positive definiteness of `stokesWeightedStrainInnerMatrix` on bounded domains under
`HasBoundedStrain u_k` and linear independence of `φ` (`0 < ν₀`, `0 < ε`, `p ≤ 2`). -/
theorem posDef_stokesWeightedStrainInnerMatrix [Finite ι]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ).PosDef := by
  let _ : Fintype ι := Fintype.ofFinite ι
  have hbd := ae_norm_powerLawViscosity_le_nuMax hν.le hε hp u_k
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    ((Matrix.conjTranspose_eq_transpose_of_trivial _).trans
      (isSymm_stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ))
    fun v hv ↦ ?_
  rw [star_trivial, dotProduct_stokesWeightedStrainInnerMatrix_mulVec hν.le hε hp u_k φ v,
    ← weightedStrainBilin_self (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k) hbd]
  have hu_ne : (∑ i, v i • φ i) ≠ 0 := fun h0 ↦
    hv (funext fun i ↦ Fintype.linearIndependent_iff.mp hφ v h0 i)
  exact weightedStrainBilin_pos hb
    (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
    (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
    (hu_k.ae_le_powerLawViscosity hν.le hε hp)
    (Filter.Eventually.of_forall (powerLawViscosity_le_nuMax hν.le hε hp u_k))
    hbd hu_ne

private def velSpanEquiv [Fintype ι] {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ) :
    (ι → ℝ) ≃ Submodule.span ℝ (Set.range φ) :=
  Equiv.ofBijective
    (fun v ↦ ⟨∑ i, v i • φ i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩)
    ⟨fun v₁ v₂ h ↦ by
      have heq : ∑ i, v₁ i • φ i = ∑ i, v₂ i • φ i := congrArg Subtype.val h
      have hsub : ∑ i, (v₁ i - v₂ i) • φ i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        exact heq
      ext i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hφ (fun i ↦ v₁ i - v₂ i) hsub i),
     fun u ↦ by
      obtain ⟨v, hv⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.2
      exact ⟨v, Subtype.ext hv⟩⟩

private theorem velSpanEquiv_apply [Fintype ι] {φ : ι → SobolevH10Vec Ω}
    (hφ : LinearIndependent ℝ φ) (v : ι → ℝ) :
    ((velSpanEquiv hφ v : Submodule.span ℝ (Set.range φ)) : SobolevH10Vec Ω) =
      ∑ i, v i • φ i :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ v)

private theorem velSpanEquiv_eq_zero_iff [Fintype ι] {φ : ι → SobolevH10Vec Ω}
    (hφ : LinearIndependent ℝ φ) (v : ι → ℝ) :
    velSpanEquiv hφ v = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hsum : ∑ i, v i • φ i = 0 := (velSpanEquiv_apply hφ v).symm.trans (congrArg Subtype.val h0)
    ext i
    exact Fintype.linearIndependent_iff.mp hφ v hsum i
  · rintro rfl
    apply Subtype.ext
    rw [velSpanEquiv_apply]
    simp

private def pressSpanEquiv [Fintype κ]
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    (κ → ℝ) ≃ Submodule.span ℝ (Set.range ψ) :=
  Equiv.ofBijective
    (fun q ↦ ⟨∑ i, q i • ψ i,
      Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩)
    ⟨fun q₁ q₂ h ↦ by
      have heq : ∑ i, q₁ i • ψ i = ∑ i, q₂ i • ψ i := congrArg Subtype.val h
      have hsub : ∑ i, (q₁ i - q₂ i) • ψ i = 0 := by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        exact heq
      ext i
      exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hψ (fun i ↦ q₁ i - q₂ i) hsub i),
     fun u ↦ by
      obtain ⟨q, hq⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp u.2
      exact ⟨q, Subtype.ext hq⟩⟩

private theorem pressSpanEquiv_apply [Fintype κ]
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) (q : κ → ℝ) :
    ((pressSpanEquiv hψ q : Submodule.span ℝ (Set.range ψ)) :
      Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∑ i, q i • ψ i :=
  congrArg Subtype.val (Equiv.ofBijective_apply _ _ q)

private theorem pressSpanEquiv_eq_zero_iff [Fintype κ]
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) (q : κ → ℝ) :
    pressSpanEquiv hψ q = 0 ↔ q = 0 := by
  constructor
  · intro h0
    have hsum : ∑ i, q i • ψ i = 0 :=
      (pressSpanEquiv_apply hψ q).symm.trans (congrArg Subtype.val h0)
    ext i
    exact Fintype.linearIndependent_iff.mp hψ q hsum i
  · rintro rfl
    apply Subtype.ext
    rw [pressSpanEquiv_apply]
    simp

private theorem sSup_range_comp_equiv {α β : Type*} (e : α ≃ β) (f : β → ℝ) :
    sSup (Set.range fun a ↦ f (e a)) = sSup (Set.range f) := by
  congr 1
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm b, by simp⟩

private theorem sInf_range_comp_equiv {α β : Type*} (e : α ≃ β) (f : β → ℝ) :
    sInf (Set.range fun a ↦ f (e a)) = sInf (Set.range f) := by
  congr 1
  ext y
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨e a, rfl⟩
  · rintro ⟨b, rfl⟩
    exact ⟨e.symm b, by simp⟩

/-- **Basis representation of `discreteLbbConst`**: on the spans of any finite linearly
independent families `φ` in `H¹₀(Ω; ℝ^d)` and `ψ` in `L²(Ω)`,
`discreteLbbConst (span φ) (span ψ) = Matrix.algInfSup (stokesDivMatrix φ ψ)
(stokesGradInnerMatrix φ) (pressureMassMatrix ψ)`. -/
theorem discreteLbbConst_eq_algInfSup [Fintype ι] [Fintype κ]
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) =
      Matrix.algInfSup (stokesDivMatrix φ ψ) (stokesGradInnerMatrix φ) (pressureMassMatrix ψ) := by
  rw [← algInfSup_neg_left (stokesDivMatrix φ ψ) (stokesGradInnerMatrix φ) (pressureMassMatrix ψ)]
  conv_lhs => rw [discreteLbbConst]
  conv_rhs =>
    rw [Matrix.algInfSup_def (-stokesDivMatrix φ ψ) (stokesGradInnerMatrix φ)
      (pressureMassMatrix ψ)]
  let eQ : {q : κ → ℝ // q ≠ 0} ≃ {q : Submodule.span ℝ (Set.range ψ) // q ≠ 0} :=
    Equiv.subtypeEquiv (pressSpanEquiv hψ) fun q ↦
      not_congr (pressSpanEquiv_eq_zero_iff hψ q).symm
  let eV : {v : ι → ℝ // v ≠ 0} ≃ {u : Submodule.span ℝ (Set.range φ) // u ≠ 0} :=
    Equiv.subtypeEquiv (velSpanEquiv hφ) fun v ↦
      not_congr (velSpanEquiv_eq_zero_iff hφ v).symm
  rw [← sInf_range_comp_equiv eQ]
  simp_rw [← sSup_range_comp_equiv eV]
  refine congrArg sInf (congrArg Set.range (funext fun q ↦
    congrArg sSup (congrArg Set.range (funext fun v ↦ ?_))))
  have heV : ((eV v).1 : SobolevH10Vec Ω) = ∑ i, v.1 i • φ i :=
    velSpanEquiv_apply hφ v.1
  have heQ : ((eQ q).1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∑ i, q.1 i • ψ i :=
    pressSpanEquiv_apply hψ q.1
  simp only [heV, heQ]
  have hnum : v.1 ⬝ᵥ ((-(stokesDivMatrix φ ψ))ᵀ *ᵥ q.1) =
      ⟪sobolevDivH10L (∑ i, v.1 i • φ i), ∑ i, q.1 i • ψ i⟫_ℝ :=
    dotProduct_neg_stokesDivMatrix_transpose_mulVec φ ψ v.1 q.1
  have hV_norm : Real.sqrt (v.1 ⬝ᵥ (stokesGradInnerMatrix φ *ᵥ v.1)) =
      ‖sobolevGradL (sobolevH10VecInclL (∑ i, v.1 i • φ i))‖ := by
    rw [dotProduct_stokesGradInnerMatrix_mulVec φ v.1, Real.sqrt_sq (norm_nonneg _)]
  have hQ_norm : Real.sqrt (q.1 ⬝ᵥ (pressureMassMatrix ψ *ᵥ q.1)) =
      ‖∑ i, q.1 i • ψ i‖ := by
    rw [dotProduct_pressureMassMatrix_mulVec ψ q.1, Real.sqrt_sq (norm_nonneg _)]
  simp only [hnum, hV_norm, hQ_norm]

/-- **Basis representation of `discreteWeightedInfSupConst`**: on the spans of any finite linearly
independent families `φ` in `H¹₀(Ω; ℝ^d)` and `ψ` in `L²(Ω)` under `HasBoundedStrain u_k`
(`0 < ν₀`, `0 < ε`, `p ≤ 2`),
`discreteWeightedInfSupConst ν₀ ε p u_k (span φ) (span ψ) = Matrix.algInfSup (stokesDivMatrix φ ψ)
(stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ) (weightedPressureMassMatrix ν₀ ε p u_k ψ)`. -/
theorem discreteWeightedInfSupConst_eq_algInfSup [Fintype ι] [Fintype κ] {ν₀ ε p : ℝ}
    (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ) :
    discreteWeightedInfSupConst ν₀ ε p u_k
        (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) =
      Matrix.algInfSup (stokesDivMatrix φ ψ)
        (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ)
        (weightedPressureMassMatrix ν₀ ε p u_k ψ) := by
  rw [← algInfSup_neg_left (stokesDivMatrix φ ψ)
      (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ)
      (weightedPressureMassMatrix ν₀ ε p u_k ψ)]
  conv_lhs => rw [discreteWeightedInfSupConst]
  conv_rhs =>
    rw [Matrix.algInfSup_def (-stokesDivMatrix φ ψ)
      (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ)
      (weightedPressureMassMatrix ν₀ ε p u_k ψ)]
  let eQ : {q : κ → ℝ // q ≠ 0} ≃ {q : Submodule.span ℝ (Set.range ψ) // q ≠ 0} :=
    Equiv.subtypeEquiv (pressSpanEquiv hψ) fun q ↦
      not_congr (pressSpanEquiv_eq_zero_iff hψ q).symm
  let eV : {v : ι → ℝ // v ≠ 0} ≃ {u : Submodule.span ℝ (Set.range φ) // u ≠ 0} :=
    Equiv.subtypeEquiv (velSpanEquiv hφ) fun v ↦
      not_congr (velSpanEquiv_eq_zero_iff hφ v).symm
  rw [← sInf_range_comp_equiv eQ]
  simp_rw [← sSup_range_comp_equiv eV]
  refine congrArg sInf (congrArg Set.range (funext fun q ↦
    congrArg sSup (congrArg Set.range (funext fun v ↦ ?_))))
  have heV : ((eV v).1 : SobolevH10Vec Ω) = ∑ i, v.1 i • φ i :=
    velSpanEquiv_apply hφ v.1
  have heQ : ((eQ q).1 : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) =
      ∑ i, q.1 i • ψ i :=
    pressSpanEquiv_apply hψ q.1
  simp only [heV, heQ]
  have hnum : v.1 ⬝ᵥ ((-(stokesDivMatrix φ ψ))ᵀ *ᵥ q.1) =
      ⟪sobolevDivH10L (∑ i, v.1 i • φ i), ∑ i, q.1 i • ψ i⟫_ℝ :=
    dotProduct_neg_stokesDivMatrix_transpose_mulVec φ ψ v.1 q.1
  have hV_norm : v.1 ⬝ᵥ (stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ *ᵥ v.1) =
      weightedStrainNormSq (powerLawViscosity ν₀ ε p u_k)
        (sobolevH10VecInclL (∑ i, v.1 i • φ i)) :=
    dotProduct_stokesWeightedStrainInnerMatrix_mulVec hν.le hε hp u_k φ v.1
  have hQ_norm : q.1 ⬝ᵥ (weightedPressureMassMatrix ν₀ ε p u_k ψ *ᵥ q.1) =
      invWeightedL2NormSq (powerLawViscosity ν₀ ε p u_k) (∑ i, q.1 i • ψ i) :=
    dotProduct_weightedPressureMassMatrix_mulVec hν hε hp hu_k ψ q.1
  simp only [hnum, hV_norm, hQ_norm]

/-- Positivity `0 < discreteLbbConst (span φ) (span ψ)` on bounded domains whenever `κ` is
nonempty, `φ` and `ψ` are linearly independent, and `stokesDivMatrix φ ψ` has full row rank. -/
theorem discreteLbbConst_pos [Fintype ι] [Finite κ] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    0 < discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [discreteLbbConst_eq_algInfSup hφ hψ]
  exact Matrix.algInfSup_pos hB (posDef_stokesGradInnerMatrix hb hφ) (posDef_pressureMassMatrix hψ)

/-- Positivity `0 < discreteWeightedInfSupConst ν₀ ε p u_k (span φ) (span ψ)` on bounded domains
under `HasBoundedStrain u_k` whenever `κ` is nonempty, `φ` and `ψ` are linearly independent, and
`stokesDivMatrix φ ψ` has full row rank. -/
theorem discreteWeightedInfSupConst_pos [Fintype ι] [Finite κ] [Nonempty κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    0 < discreteWeightedInfSupConst ν₀ ε p u_k
      (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) := by
  let _ : Fintype κ := Fintype.ofFinite κ
  rw [discreteWeightedInfSupConst_eq_algInfSup hν hε hp hu_k hφ hψ]
  exact Matrix.algInfSup_pos hB
    (posDef_stokesWeightedStrainInnerMatrix hb hν hε hp hu_k hφ)
    (posDef_weightedPressureMassMatrix hν hε hp hu_k hψ)

/-- **Section 4.1 Qin--Malkus variational generalized eigenproblem for `c₀`**
(`\label{sec:infsupbounds}`, line 492): on `V_h = span φ` and `Q_h = span ψ` (`dim Q_h > 0`) over
a bounded domain `Ω`, `c₀ = discreteLbbConst V_h Q_h` equals the square root of the smallest
eigenvalue of the variational generalized eigenproblem
`⟪∇ u_h, ∇ v_h⟫ + b(v_h, π_h) + b(u_h, q) = -λ ⟪π_h, q⟫` on `V_h × Q_h`. -/
theorem sqrt_precondSchurMinEig_lbb_eq_discreteLbbConst
    [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let hAV := posDef_stokesGradInnerMatrix hb hφ
    let hMQ := posDef_pressureMassMatrix hψ
    let hS := isSymm_schurMatrix hAV.isHermitian.isSymm (stokesDivMatrix φ ψ)
    Real.sqrt (precondSchurMinEig hMQ hS) =
      discreteLbbConst (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) := by
  let V_h := Submodule.span ℝ (Set.range φ)
  let Q_h := Submodule.span ℝ (Set.range ψ)
  let bφ : Module.Basis ι ℝ V_h := Module.Basis.span hφ
  let bψ : Module.Basis κ ℝ Q_h := Module.Basis.span hψ
  have hbφ (i : ι) : (bφ i : SobolevH10Vec Ω) = φ i :=
    congrArg Subtype.val (Module.Basis.span_apply hφ i)
  have hbψ (i : κ) :
      (bψ i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = ψ i :=
    congrArg Subtype.val (Module.Basis.span_apply hψ i)
  have hV_mat : Matrix.galerkinStiffness ((velocityGradForm Ω).domRestrict₁₂ V_h V_h) bφ =
      stokesGradInnerMatrix φ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, LinearMap.domRestrict₁₂_apply,
      velocityGradForm_eq_inner, stokesGradInnerMatrix_apply, hbφ]
    exact real_inner_comm _ _
  have hQ_mat : Matrix.galerkinStiffness ((l2PressureBilin Ω).domRestrict₁₂ Q_h Q_h) bψ =
      pressureMassMatrix ψ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, LinearMap.domRestrict₁₂_apply, l2PressureBilin_apply,
      pressureMassMatrix_apply, hbψ]
    exact real_inner_comm _ _
  have hdiv_eq : (Matrix.of fun i j ↦
      ((divPressureBilin Ω).domRestrict₁₂ V_h Q_h) (bφ j) (bψ i)) = stokesDivMatrix φ ψ := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.domRestrict₁₂_apply, divPressureBilin_apply,
      divPressureForm_def, sobolevDivH10L_apply, stokesDivMatrix_apply, hbφ, hbψ]
  have hB' : (Matrix.of fun i j ↦
      ((divPressureBilin Ω).domRestrict₁₂ V_h Q_h) (bφ j) (bψ i)).HasFullRowRank := by
    rwa [hdiv_eq]
  rw [discreteLbbConst_eq_algInfSup hφ hψ]
  dsimp only
  simp_rw [← hV_mat, ← hQ_mat, ← hdiv_eq]
  have hgrad_ip := isInnerProductForm_velocityGradForm hb
  exact sqrt_precondSchurMinEig_eq_algInfSup
    (innerV := (velocityGradForm Ω).domRestrict₁₂ V_h V_h)
    (innerQ := (l2PressureBilin Ω).domRestrict₁₂ Q_h Q_h)
    (b := (divPressureBilin Ω).domRestrict₁₂ V_h Q_h) bφ bψ
    (fun u v ↦ hgrad_ip.symm u.1 v.1)
    (fun v hv ↦ hgrad_ip.apply_self_pos (Subtype.coe_ne_coe.mpr hv))
    (fun p q ↦ l2PressureBilin_symm p.1 q.1)
    (fun q hq ↦ by
      rw [LinearMap.domRestrict₁₂_apply, l2PressureBilin_self]
      exact sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hq)))
    hB'

/-- **Section 4.1 Qin--Malkus variational generalized eigenproblem for `c_ν`**
(`\label{sec:infsupbounds}`, line 492): on `V_h = span φ` and `Q_h = span ψ` (`dim Q_h > 0`) over
a bounded domain `Ω` under `HasBoundedStrain u_k`,
`c_ν = discreteWeightedInfSupConst ν₀ ε p u_k V_h Q_h` equals the square root of the smallest
eigenvalue of the viscosity-weighted variational generalized eigenproblem
`⟪ν_k^{1/2} Du_h, ν_k^{1/2} Dv_h⟫ + b(v_h, π_h) + b(u_h, q) = -λ ⟪ν_k^{-1/2} π_h, ν_k^{-1/2} q⟫`. -/
theorem sqrt_precondSchurMinEig_weighted_eq_discreteWeightedInfSupConst
    [Fintype ι] [Fintype κ] [Nonempty κ] [DecidableEq ι] [DecidableEq κ]
    (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {ν₀ ε p : ℝ} (hν : 0 < ν₀) (hε : 0 < ε) (hp : p ≤ 2)
    {u_k : SobolevH1Vec Ω} (hu_k : HasBoundedStrain u_k)
    {φ : ι → SobolevH10Vec Ω} (hφ : LinearIndependent ℝ φ)
    {ψ : κ → Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))}
    (hψ : LinearIndependent ℝ ψ)
    (hB : (stokesDivMatrix φ ψ).HasFullRowRank) :
    let hAV := posDef_stokesWeightedStrainInnerMatrix hb hν hε hp hu_k hφ
    let hMQ := posDef_weightedPressureMassMatrix hν hε hp hu_k hψ
    let hS := isSymm_schurMatrix hAV.isHermitian.isSymm (stokesDivMatrix φ ψ)
    Real.sqrt (precondSchurMinEig hMQ hS) =
      discreteWeightedInfSupConst ν₀ ε p u_k
        (Submodule.span ℝ (Set.range φ)) (Submodule.span ℝ (Set.range ψ)) := by
  let V_h := Submodule.span ℝ (Set.range φ)
  let Q_h := Submodule.span ℝ (Set.range ψ)
  let bφ : Module.Basis ι ℝ V_h := Module.Basis.span hφ
  let bψ : Module.Basis κ ℝ Q_h := Module.Basis.span hψ
  have hbφ (i : ι) : (bφ i : SobolevH10Vec Ω) = φ i :=
    congrArg Subtype.val (Module.Basis.span_apply hφ i)
  have hbψ (i : κ) :
      (bψ i : Lp ℝ 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))) = ψ i :=
    congrArg Subtype.val (Module.Basis.span_apply hψ i)
  have hbd := ae_norm_powerLawViscosity_le_nuMax hν.le hε hp u_k
  have hV_mat : Matrix.galerkinStiffness
      ((weightedStrainBilin (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
        hbd).domRestrict₁₂ V_h V_h) bφ =
      stokesWeightedStrainInnerMatrix ν₀ ε p u_k φ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, LinearMap.domRestrict₁₂_apply,
      weightedStrainBilin_apply, stokesWeightedStrainInnerMatrix_apply, hbφ]
    exact weightedStrainForm_symm _ _ _
  have hQ_mat : Matrix.galerkinStiffness
      ((invWeightedPressureBilin (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
        (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
        (hu_k.ae_le_powerLawViscosity hν.le hε hp)).domRestrict₁₂ Q_h Q_h) bψ =
      weightedPressureMassMatrix ν₀ ε p u_k ψ := by
    ext i j
    simp only [Matrix.galerkinStiffness_apply, LinearMap.domRestrict₁₂_apply,
      invWeightedPressureBilin_apply, weightedPressureMassMatrix_apply, hbψ]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    ring
  have hdiv_eq : (Matrix.of fun i j ↦
      ((divPressureBilin Ω).domRestrict₁₂ V_h Q_h) (bφ j) (bψ i)) = stokesDivMatrix φ ψ := by
    ext i j
    simp only [Matrix.of_apply, LinearMap.domRestrict₁₂_apply, divPressureBilin_apply,
      divPressureForm_def, sobolevDivH10L_apply, stokesDivMatrix_apply, hbφ, hbψ]
  have hB' : (Matrix.of fun i j ↦
      ((divPressureBilin Ω).domRestrict₁₂ V_h Q_h) (bφ j) (bψ i)).HasFullRowRank := by
    rwa [hdiv_eq]
  rw [discreteWeightedInfSupConst_eq_algInfSup hν hε hp hu_k hφ hψ]
  dsimp only
  simp_rw [← hV_mat, ← hQ_mat, ← hdiv_eq]
  exact sqrt_precondSchurMinEig_eq_algInfSup
    (innerV := (weightedStrainBilin (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      hbd).domRestrict₁₂ V_h V_h)
    (innerQ := (invWeightedPressureBilin (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
      (hu_k.ae_le_powerLawViscosity hν.le hε hp)).domRestrict₁₂ Q_h Q_h)
    (b := (divPressureBilin Ω).domRestrict₁₂ V_h Q_h) bφ bψ
    (fun u v ↦ weightedStrainBilin_symm
      (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k) hbd u.1 v.1)
    (fun v hv ↦ weightedStrainBilin_pos hb
      (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
      (hu_k.ae_le_powerLawViscosity hν.le hε hp)
      (Filter.Eventually.of_forall (powerLawViscosity_le_nuMax hν.le hε hp u_k))
      hbd (Subtype.coe_ne_coe.mpr hv))
    (fun p₁ q₁ ↦ invWeightedPressureBilin_symm
      (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
      (hu_k.ae_le_powerLawViscosity hν.le hε hp) p₁.1 q₁.1)
    (fun q hq ↦ invWeightedPressureBilin_pos
      (aestronglyMeasurable_powerLawViscosity ν₀ ε p u_k)
      (powerLawViscosityScalar_pos hν hε (sq_nonneg _) p)
      (hu_k.ae_le_powerLawViscosity hν.le hε hp)
      (Filter.Eventually.of_forall (powerLawViscosity_le_nuMax hν.le hε hp u_k))
      (Subtype.coe_ne_coe.mpr hq))
    hB'

end BasisFormulas

end DiscreteInfSupAndMalkus

end Papers.arxiv_2307_14688
