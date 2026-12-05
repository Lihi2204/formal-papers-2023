module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathis Kelm, Carina Bringedal, Bernd
   Flemisch, "Upscaling and Effective Behavior for Two-Phase Porous-Medium Flow using a Diffuse
   Interface Model", arXiv:2306.17644, https://arxiv.org/abs/2306.17644. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_17644.FlowUpscaling
public import Papers.arxiv_2306_17644.PhaseFieldSolvability

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Effective Tensors, Coupled Two-Scale Model, and Analytical Parameter Properties

Formalizes Section 3.3 (`\label{eq:twoscale_sat}`–`\label{eq:two_scale_cell_interface}`) and the
analytical effective-parameter properties investigated in Section 4.3 of Kelm, Bringedal, and
Flemisch (`arXiv:2306.17644`, 2023-06-30 preprint) under standard Lean axioms.

## Main declarations

- **Effective tensors & coupled two-scale model (Section 3.3)**: `effectivePerm`,
  `effectiveSurfTen`, `relativePerm`, `effectivePerm_eq_intrinsic_smul_relativePerm`,
  `macroAvgPhaseVel_eq_effectiveDarcy`, `IsTwoScaleModelSol`.
- **Analytical effective-parameter properties (Section 4.3)**: `singlePhasePerm`,
  `effectivePerm_const_one`, `effectivePerm_const_zero`, `effectivePerm_add`,
  `isPressureCellSol_equal_fluid_properties_iff`, `relativePerm_add_eq_one_of_isotropic`,
  `phaseSaturation_mono`, `phaseSaturation_strictMono_of_lt`,
  `phaseSaturation_strictMono_of_le_of_lt`, `effectivePerm_zero_mono`,
  `effectivePerm_one_antimono`, `relativePerm_mono`, `effectiveSurfTen_zero_of_w₀_zero`,
  `effectiveSurfTen_apply_eq_zero_of_measurePreserving`, `effectiveSurfTen_eq_zero_of_neg_symm`,
  `effectiveSurfTen_eq_zero_of_centralInv`, `radialInitProfile`, `radialInitProfile_mem_Ioo`,
  `radialInitProfile_zero`, `radialInitProfile_antitone`, `radialInitProfile_strictAnti`,
  `radialInitProfile_radius_strictMono`.

## Source correspondence

- `preprint_kelm_20230630.tex` (`arXiv:2306.17644`, 2023-06-30):
  - `\label{eq:twoscale_sat}`,
    `\label{eq:two_scale_cell_interface}` (lines 1025–1146).
  - `\label{sec:numerics_cell}`, equal-fluid-properties sum-to-one,
    nested-distribution monotonicity, and symmetric surface-tension cancellation (lines 1243–1536).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter Function InnerProductSpace MeasureTheory Set
open PaperLib.Analysis.PDE
open scoped ContDiff Matrix RealInnerProductSpace Topology

local notation3 "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Section 3.3 Effective Tensors and Coupled Two-Scale Model -/

section EffectiveParametersAndTwoScaleModel

variable {d : ℕ}

private lemma vec_sum_apply_twoScale {ι : Type*} (s : Finset ι) (f : ι → ℝ^d) (i : Fin d) :
    (∑ j ∈ s, f j) i = ∑ j ∈ s, f j i :=
  map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) f s

/-- Phase-specific effective permeability / mobility tensor
$\mathcal{K}^{(k)}_{ij} = \varphi^{-1} \int_{\mathcal{P}} u^{(k)} (\mathbf{w}_j)_i \, dy$. -/
@[expose] def effectivePerm (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ)
    (w : Fin d → ℝ^d → ℝ^d) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y) * w j y i

theorem effectivePerm_def (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ) (w : Fin d → ℝ^d → ℝ^d) :
    effectivePerm C k u₀ w = Matrix.of fun i j ↦
      C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y) * w j y i := rfl

@[simp, grind =]
theorem effectivePerm_apply (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ)
    (w : Fin d → ℝ^d → ℝ^d) (i j : Fin d) :
    effectivePerm C k u₀ w i j = C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y) * w j y i :=
  rfl

/-- Effective surface-tension velocity tensor / vector
$\mathcal{M}^{(k)}_i = \varphi^{-1} \int_{\mathcal{P}} u^{(k)} (\mathbf{w}_0)_i \, dy$. -/
@[expose] def effectiveSurfTen (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ) (w₀ : ℝ^d → ℝ^d) :
    ℝ^d :=
  WithLp.toLp 2 fun i ↦ C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y) * w₀ y i

theorem effectiveSurfTen_def (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ) (w₀ : ℝ^d → ℝ^d) :
    effectiveSurfTen C k u₀ w₀ =
      WithLp.toLp 2 fun i ↦ C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y) * w₀ y i := rfl

@[simp, grind =]
theorem effectiveSurfTen_apply (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ)
    (w₀ : ℝ^d → ℝ^d) (i : Fin d) :
    effectiveSurfTen C k u₀ w₀ i = C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y) * w₀ y i :=
  rfl

/-- Relative permeability tensor extracted for an isotropic pore geometry with intrinsic
permeability `κAbs` and phase viscosity `μₖ`:
$\mathcal{K}^{(k)}_{\mathrm{rel}} = (\mu_k / \kappa_{\mathrm{abs}}) \mathcal{K}^{(k)}$. -/
@[expose] def relativePerm (κAbs μₖ : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (μₖ / κAbs) • K

theorem relativePerm_def (κAbs μₖ : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) :
    relativePerm κAbs μₖ K = (μₖ / κAbs) • K := rfl

@[simp, grind =]
theorem relativePerm_apply (κAbs μₖ : ℝ) (K : Matrix (Fin d) (Fin d) ℝ) (i j : Fin d) :
    relativePerm κAbs μₖ K i j = (μₖ / κAbs) * K i j := rfl

/-- Reconstruction identity $\mathcal{K}^{(k)} = \frac{\kappa_{\mathrm{abs}}}{\mu_k}
\mathcal{K}^{(k)}_{\mathrm{rel}}$ for `κAbs ≠ 0` and `μₖ ≠ 0`. -/
theorem effectivePerm_eq_intrinsic_smul_relativePerm {κAbs μₖ : ℝ} (hκ : κAbs ≠ 0) (hμ : μₖ ≠ 0)
    (K : Matrix (Fin d) (Fin d) ℝ) :
    K = (κAbs / μₖ) • relativePerm κAbs μₖ K := by
  rw [relativePerm_def, smul_smul, div_mul_div_cancel₀ hμ, div_self hκ, one_smul]

/-- **Macroscopic two-scale Darcy velocity law**: substituting
`v₀ y = -(∑ j, gradP₀ j • w j y) - w₀ y` into `macroAvgPhaseVel C k u₀ v₀` produces
$-\mathcal{K}^{(k)} \nabla_x p_0 - \mathcal{M}^{(k)}$. -/
theorem macroAvgPhaseVel_eq_effectiveDarcy (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ)
    (w : Fin d → ℝ^d → ℝ^d) (w₀ : ℝ^d → ℝ^d) (gradP₀ : ℝ^d)
    (hw_int : ∀ j : Fin d, IntegrableOn (fun y ↦ phaseIndicator k (u₀ y) • w j y) C.pore)
    (hw₀_int : IntegrableOn (fun y ↦ phaseIndicator k (u₀ y) • w₀ y) C.pore) :
    let v₀ : ℝ^d → ℝ^d := fun y ↦ -(∑ j : Fin d, gradP₀ j • w j y) - w₀ y
    macroAvgPhaseVel C k u₀ v₀ =
      -((effectivePerm C k u₀ w).toEuclideanLin gradP₀) - effectiveSurfTen C k u₀ w₀ := by
  intro v₀
  have hv_int : IntegrableOn (fun y ↦ phaseIndicator k (u₀ y) • v₀ y) C.pore := by
    have hfun : (fun y ↦ phaseIndicator k (u₀ y) • v₀ y) =
        fun y ↦ -(∑ j : Fin d, gradP₀ j • (phaseIndicator k (u₀ y) • w j y)) -
          phaseIndicator k (u₀ y) • w₀ y := by
      funext y
      simp only [v₀, smul_sub, smul_neg, Finset.smul_sum, smul_comm (phaseIndicator k (u₀ y))]
    rw [hfun]
    exact ((integrable_finsetSum _ fun j _ ↦ (hw_int j).smul (gradP₀ j)).fun_neg).sub hw₀_int
  ext i
  have hproj_v : (∫ y in C.pore, phaseIndicator k (u₀ y) • v₀ y) i =
      ∫ y in C.pore, (phaseIndicator k (u₀ y) • v₀ y) i :=
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hv_int).symm
  have hcoord : (∫ y in C.pore, (phaseIndicator k (u₀ y) • v₀ y) i) =
      -(∑ j : Fin d, gradP₀ j * ∫ y in C.pore, phaseIndicator k (u₀ y) * w j y i) -
        ∫ y in C.pore, phaseIndicator k (u₀ y) * w₀ y i := by
    have hfun_i : (fun y ↦ (phaseIndicator k (u₀ y) • v₀ y) i) =
        fun y ↦ -(∑ j : Fin d, gradP₀ j * (phaseIndicator k (u₀ y) * w j y i)) -
          phaseIndicator k (u₀ y) * w₀ y i := by
      funext y
      simp only [v₀, PiLp.smul_apply, PiLp.sub_apply, PiLp.neg_apply, smul_eq_mul,
        vec_sum_apply_twoScale]
      rw [mul_sub, mul_neg, Finset.mul_sum]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hw_i_int : ∀ j : Fin d,
        IntegrableOn (fun y ↦ phaseIndicator k (u₀ y) * w j y i) C.pore := fun j ↦
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (hw_int j)
    have hw₀_i_int : IntegrableOn (fun y ↦ phaseIndicator k (u₀ y) * w₀ y i) C.pore :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hw₀_int
    rw [hfun_i,
      integral_sub ((integrable_finsetSum _ fun j _ ↦ (hw_i_int j).const_mul _).fun_neg)
        hw₀_i_int,
      integral_neg, integral_finsetSum _ fun j _ ↦ (hw_i_int j).const_mul _]
    simp_rw [integral_const_mul]
  rw [macroAvgPhaseVel_def, PiLp.smul_apply, smul_eq_mul, hproj_v, hcoord,
    PiLp.sub_apply, PiLp.neg_apply, effectiveSurfTen_apply]
  change C.porosity⁻¹ * _ =
    -((effectivePerm C k u₀ w *ᵥ WithLp.ofLp gradP₀) i) - _
  rw [Matrix.mulVec, dotProduct]
  simp only [effectivePerm_apply, mul_sub, mul_neg, Finset.mul_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Coupled two-scale macro–micro model. -/
@[expose] def IsTwoScaleModelSol (C : PoreCell d) (R M euBar re ca xi slipBar sNum thetaEq : ℝ)
    (I : Set ℝ) (Ω : Set (ℝ^d))
    (p₀ S₁ S₂ : ℝ → ℝ^d → ℝ) (vBar₁ vBar₂ : ℝ → ℝ^d → ℝ^d)
    (u₀ : ℝ → ℝ^d → ℝ^d → ℝ) (w : ℝ → ℝ^d → Fin d → ℝ^d → ℝ^d)
    (Pi : ℝ → ℝ^d → Fin d → ℝ^d → ℝ) (w₀ : ℝ → ℝ^d → ℝ^d → ℝ^d) (Pi₀ : ℝ → ℝ^d → ℝ^d → ℝ)
    (effK : Fin 2 → ℝ → ℝ^d → Matrix (Fin d) (Fin d) ℝ)
    (effM : Fin 2 → ℝ → ℝ^d → ℝ^d) : Prop :=
  IsAdmissiblePoreCell C ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    S₁ t x = phaseSaturation C 0 (u₀ t x) ∧ S₂ t x = phaseSaturation C 1 (u₀ t x) ∧
    S₁ t x + S₂ t x = 1 ∧ DifferentiableAt ℝ (p₀ t) x ∧
    vBar₁ t x = -((effK 0 t x).toEuclideanLin (spatialGrad (p₀ t) x)) - effM 0 t x ∧
    vBar₂ t x = -((effK 1 t x).toEuclideanLin (spatialGrad (p₀ t) x)) - effM 1 t x ∧
    effK 0 t x = effectivePerm C 0 (u₀ t x) (w t x) ∧
    effK 1 t x = effectivePerm C 1 (u₀ t x) (w t x) ∧
    effM 0 t x = effectiveSurfTen C 0 (u₀ t x) (w₀ t x) ∧
    effM 1 t x = effectiveSurfTen C 1 (u₀ t x) (w₀ t x) ∧
    IsPhaseFieldCellSol C sNum xi thetaEq (S₁ t x) (u₀ t x)
      (fun y ↦ -(∑ j : Fin d, spatialGrad (p₀ t) x j • w t x j y) - w₀ t x y) ∧
    (∀ j : Fin d, IsPressureCellSol C R M euBar re slipBar (u₀ t x) j (w t x j) (Pi t x j)) ∧
    IsSurfaceTensionCellSol C R M euBar re ca xi slipBar (u₀ t x) (w₀ t x) (Pi₀ t x)) ∧
  (∀ t ∈ I, ∀ x ∈ Ω,
    DifferentiableAt ℝ (fun s ↦ S₁ s x) t ∧ DifferentiableAt ℝ (vBar₁ t) x ∧
    deriv (fun s ↦ S₁ s x) t + spatialDiv (vBar₁ t) x = 0 ∧
    DifferentiableAt ℝ (fun s ↦ S₂ s x) t ∧ DifferentiableAt ℝ (vBar₂ t) x ∧
    deriv (fun s ↦ S₂ s x) t + spatialDiv (vBar₂ t) x = 0)

theorem isTwoScaleModelSol_def (C : PoreCell d) (R M euBar re ca xi slipBar sNum thetaEq : ℝ)
    (I : Set ℝ) (Ω : Set (ℝ^d)) (p₀ S₁ S₂ : ℝ → ℝ^d → ℝ) (vBar₁ vBar₂ : ℝ → ℝ^d → ℝ^d)
    (u₀ : ℝ → ℝ^d → ℝ^d → ℝ) (w : ℝ → ℝ^d → Fin d → ℝ^d → ℝ^d)
    (Pi : ℝ → ℝ^d → Fin d → ℝ^d → ℝ) (w₀ : ℝ → ℝ^d → ℝ^d → ℝ^d) (Pi₀ : ℝ → ℝ^d → ℝ^d → ℝ)
    (effK : Fin 2 → ℝ → ℝ^d → Matrix (Fin d) (Fin d) ℝ) (effM : Fin 2 → ℝ → ℝ^d → ℝ^d) :
    IsTwoScaleModelSol C R M euBar re ca xi slipBar sNum thetaEq I Ω p₀ S₁ S₂ vBar₁ vBar₂
        u₀ w Pi w₀ Pi₀ effK effM =
      (IsAdmissiblePoreCell C ∧
        (∀ t ∈ I, ∀ x ∈ Ω,
          S₁ t x = phaseSaturation C 0 (u₀ t x) ∧ S₂ t x = phaseSaturation C 1 (u₀ t x) ∧
          S₁ t x + S₂ t x = 1 ∧ DifferentiableAt ℝ (p₀ t) x ∧
          vBar₁ t x = -((effK 0 t x).toEuclideanLin (spatialGrad (p₀ t) x)) -
            effM 0 t x ∧
          vBar₂ t x = -((effK 1 t x).toEuclideanLin (spatialGrad (p₀ t) x)) -
            effM 1 t x ∧
          effK 0 t x = effectivePerm C 0 (u₀ t x) (w t x) ∧
          effK 1 t x = effectivePerm C 1 (u₀ t x) (w t x) ∧
          effM 0 t x = effectiveSurfTen C 0 (u₀ t x) (w₀ t x) ∧
          effM 1 t x = effectiveSurfTen C 1 (u₀ t x) (w₀ t x) ∧
          IsPhaseFieldCellSol C sNum xi thetaEq (S₁ t x) (u₀ t x)
            (fun y ↦ -(∑ j : Fin d, spatialGrad (p₀ t) x j • w t x j y) -
              w₀ t x y) ∧
          (∀ j : Fin d,
            IsPressureCellSol C R M euBar re slipBar (u₀ t x) j (w t x j) (Pi t x j)) ∧
          IsSurfaceTensionCellSol C R M euBar re ca xi slipBar (u₀ t x) (w₀ t x) (Pi₀ t x)) ∧
        (∀ t ∈ I, ∀ x ∈ Ω,
          DifferentiableAt ℝ (fun s ↦ S₁ s x) t ∧ DifferentiableAt ℝ (vBar₁ t) x ∧
          deriv (fun s ↦ S₁ s x) t + spatialDiv (vBar₁ t) x = 0 ∧
          DifferentiableAt ℝ (fun s ↦ S₂ s x) t ∧ DifferentiableAt ℝ (vBar₂ t) x ∧
          deriv (fun s ↦ S₂ s x) t + spatialDiv (vBar₂ t) x = 0)) := rfl

@[simp, grind =]
theorem isTwoScaleModelSol_iff {C : PoreCell d} {R M euBar re ca xi slipBar sNum thetaEq : ℝ}
    {I : Set ℝ} {Ω : Set (ℝ^d)} {p₀ S₁ S₂ : ℝ → ℝ^d → ℝ} {vBar₁ vBar₂ : ℝ → ℝ^d → ℝ^d}
    {u₀ : ℝ → ℝ^d → ℝ^d → ℝ} {w : ℝ → ℝ^d → Fin d → ℝ^d → ℝ^d}
    {Pi : ℝ → ℝ^d → Fin d → ℝ^d → ℝ} {w₀ : ℝ → ℝ^d → ℝ^d → ℝ^d} {Pi₀ : ℝ → ℝ^d → ℝ^d → ℝ}
    {effK : Fin 2 → ℝ → ℝ^d → Matrix (Fin d) (Fin d) ℝ} {effM : Fin 2 → ℝ → ℝ^d → ℝ^d} :
    IsTwoScaleModelSol C R M euBar re ca xi slipBar sNum thetaEq I Ω p₀ S₁ S₂ vBar₁ vBar₂
        u₀ w Pi w₀ Pi₀ effK effM ↔
      IsAdmissiblePoreCell C ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        S₁ t x = phaseSaturation C 0 (u₀ t x) ∧ S₂ t x = phaseSaturation C 1 (u₀ t x) ∧
        S₁ t x + S₂ t x = 1 ∧ DifferentiableAt ℝ (p₀ t) x ∧
        vBar₁ t x = -((effK 0 t x).toEuclideanLin (spatialGrad (p₀ t) x)) -
          effM 0 t x ∧
        vBar₂ t x = -((effK 1 t x).toEuclideanLin (spatialGrad (p₀ t) x)) -
          effM 1 t x ∧
        effK 0 t x = effectivePerm C 0 (u₀ t x) (w t x) ∧
        effK 1 t x = effectivePerm C 1 (u₀ t x) (w t x) ∧
        effM 0 t x = effectiveSurfTen C 0 (u₀ t x) (w₀ t x) ∧
        effM 1 t x = effectiveSurfTen C 1 (u₀ t x) (w₀ t x) ∧
        IsPhaseFieldCellSol C sNum xi thetaEq (S₁ t x) (u₀ t x)
          (fun y ↦ -(∑ j : Fin d, spatialGrad (p₀ t) x j • w t x j y) -
            w₀ t x y) ∧
        (∀ j : Fin d,
          IsPressureCellSol C R M euBar re slipBar (u₀ t x) j (w t x j) (Pi t x j)) ∧
        IsSurfaceTensionCellSol C R M euBar re ca xi slipBar (u₀ t x) (w₀ t x) (Pi₀ t x)) ∧
      (∀ t ∈ I, ∀ x ∈ Ω,
        DifferentiableAt ℝ (fun s ↦ S₁ s x) t ∧ DifferentiableAt ℝ (vBar₁ t) x ∧
        deriv (fun s ↦ S₁ s x) t + spatialDiv (vBar₁ t) x = 0 ∧
        DifferentiableAt ℝ (fun s ↦ S₂ s x) t ∧ DifferentiableAt ℝ (vBar₂ t) x ∧
        deriv (fun s ↦ S₂ s x) t + spatialDiv (vBar₂ t) x = 0) := Iff.rfl

end EffectiveParametersAndTwoScaleModel

/-! ### 2. Section 4.3 Analytical Effective-Parameter Properties -/

section NumericsCellProperties

variable {d : ℕ}

/-- Single-phase effective permeability / mobility tensor
$\mathcal{K}_{\mathrm{abs}} = \varphi^{-1} \int_{\mathcal{P}} \mathbf{w}_j \, dy$ obtained at
pure phase 1 (`u₀ ≡ 1`). -/
@[expose] def singlePhasePerm (C : PoreCell d) (w : Fin d → ℝ^d → ℝ^d) :
    Matrix (Fin d) (Fin d) ℝ :=
  effectivePerm C 0 (fun _ ↦ 1) w

theorem singlePhasePerm_def (C : PoreCell d) (w : Fin d → ℝ^d → ℝ^d) :
    singlePhasePerm C w = effectivePerm C 0 (fun _ ↦ 1) w := rfl

@[simp, grind =]
theorem singlePhasePerm_apply (C : PoreCell d) (w : Fin d → ℝ^d → ℝ^d) (i j : Fin d) :
    singlePhasePerm C w i j = C.porosity⁻¹ * ∫ y in C.pore, w j y i := by
  simp [singlePhasePerm]

/-- At pure phase 1 (`u₀ ≡ 1`), `effectivePerm C 0` equals `singlePhasePerm C w` and
`effectivePerm C 1` vanishes. -/
theorem effectivePerm_const_one (C : PoreCell d) (w : Fin d → ℝ^d → ℝ^d) :
    effectivePerm C 0 (fun _ ↦ 1) w = singlePhasePerm C w ∧
      effectivePerm C 1 (fun _ ↦ 1) w = 0 := by
  refine ⟨rfl, ?_⟩
  ext i j
  simp

/-- At pure phase 2 (`u₀ ≡ 0`), `effectivePerm C 0` vanishes and `effectivePerm C 1` equals
`singlePhasePerm C w`. -/
theorem effectivePerm_const_zero (C : PoreCell d) (w : Fin d → ℝ^d → ℝ^d) :
    effectivePerm C 0 (fun _ ↦ 0) w = 0 ∧
      effectivePerm C 1 (fun _ ↦ 0) w = singlePhasePerm C w := by
  refine ⟨?_, ?_⟩
  · ext i j; simp
  · ext i j; simp

/-- For equal fluid properties (`R = 1`, `M = 1`), the pressure-driven cell problem
`IsPressureCellSol` is independent of the phase-field function `u₀`, reducing to single-phase
Stokes flow. -/
theorem isPressureCellSol_equal_fluid_properties_iff {C : PoreCell d} {euBar re slip : ℝ}
    {u₀ u₀' : ℝ^d → ℝ}
    (hu₀ : ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hu₀' : ContDiffOn ℝ 2 u₀' (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    {j : Fin d} {w : ℝ^d → ℝ^d} {Pi : ℝ^d → ℝ} :
    IsPressureCellSol C 1 1 euBar re slip u₀ j w Pi ↔
      IsPressureCellSol C 1 1 euBar re slip u₀' j w Pi := by
  simp only [isPressureCellSol_iff, hu₀, hu₀', dimlessLinearProp_def, sub_self, mul_zero,
    add_zero, true_and]

/-- For fixed cell velocities `w`, the two phase-specific effective permeability tensors sum to
`singlePhasePerm C w`. -/
theorem effectivePerm_add {C : PoreCell d} (u₀ : ℝ^d → ℝ) (w : Fin d → ℝ^d → ℝ^d)
    (hw : ∀ i j : Fin d, IntegrableOn (fun y ↦ w j y i) C.pore)
    (huw : ∀ i j : Fin d, IntegrableOn (fun y ↦ u₀ y * w j y i) C.pore) :
    effectivePerm C 0 u₀ w + effectivePerm C 1 u₀ w = singlePhasePerm C w := by
  ext i j
  have h1u : IntegrableOn (fun y ↦ (1 - u₀ y) * w j y i) C.pore :=
    ((hw i j).sub (huw i j)).congr_fun_ae (Eventually.of_forall fun y ↦ by dsimp; ring)
  simp only [Matrix.add_apply, effectivePerm_apply, phaseIndicator_zero, phaseIndicator_one,
    singlePhasePerm_apply, ← mul_add]
  rw [← integral_add (huw i j) h1u]
  congr 2; ext y; ring

/-- In an isotropic geometry (`singlePhasePerm C w = (κAbs / μ) • 1`) with equal fluid viscosities
`μ`, the phase relative permeabilities `relativePerm κAbs μ (effectivePerm C k u₀ w)` sum to
the identity matrix `1`. -/
theorem relativePerm_add_eq_one_of_isotropic {C : PoreCell d} {κAbs μ : ℝ}
    (hκ : κAbs ≠ 0) (hμ : μ ≠ 0) {u₀ : ℝ^d → ℝ} {w : Fin d → ℝ^d → ℝ^d}
    (hw : ∀ i j : Fin d, IntegrableOn (fun y ↦ w j y i) C.pore)
    (huw : ∀ i j : Fin d, IntegrableOn (fun y ↦ u₀ y * w j y i) C.pore)
    (hiso : singlePhasePerm C w = (κAbs / μ) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    relativePerm κAbs μ (effectivePerm C 0 u₀ w) +
      relativePerm κAbs μ (effectivePerm C 1 u₀ w) = 1 := by
  rw [relativePerm_def, relativePerm_def, ← smul_add, effectivePerm_add u₀ w hw huw, hiso,
    smul_smul, div_mul_div_cancel₀ hκ, div_self hμ, one_smul]

/-- Pointwise monotonicity of macroscopic phase-1 saturation `u₁ ≤ u₂ → S₁(u₁) ≤ S₁(u₂)`. -/
theorem phaseSaturation_mono {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {u₁ u₂ : ℝ^d → ℝ} (hu₁ : IntegrableOn u₁ C.pore) (hu₂ : IntegrableOn u₂ C.pore)
    (hle : ∀ y ∈ C.pore, u₁ y ≤ u₂ y) :
    phaseSaturation C 0 u₁ ≤ phaseSaturation C 0 u₂ := by
  rw [phaseSaturation_zero, phaseSaturation_zero]
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_on hu₁ hu₂ hC.measurableSet_pore hle)
    (inv_nonneg.mpr (porosity_pos hC).le)

/-- Strict monotonicity of phase-1 saturation under `u₁ < u₂` pointwise on `C.pore`. -/
theorem phaseSaturation_strictMono_of_lt {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {u₁ u₂ : ℝ^d → ℝ} (hu₁ : IntegrableOn u₁ C.pore) (hu₂ : IntegrableOn u₂ C.pore)
    (hlt : ∀ y ∈ C.pore, u₁ y < u₂ y) :
    phaseSaturation C 0 u₁ < phaseSaturation C 0 u₂ := by
  have hdiff_pos : 0 < ∫ y in C.pore, (u₂ y - u₁ y) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hu₂.sub hu₁)).2 ?_
    · refine (ae_restrict_iff' hC.measurableSet_pore).mpr (Eventually.of_forall fun y hy ↦ ?_)
      exact sub_nonneg.mpr (hlt y hy).le
    · have hsupp : C.pore ⊆ Function.support (fun y ↦ u₂ y - u₁ y) ∩ C.pore :=
        fun y hy ↦ ⟨Function.mem_support.mpr (sub_ne_zero.mpr (hlt y hy).ne'), hy⟩
      have hvol_ne : MeasureTheory.volume C.pore ≠ 0 := fun hz ↦ (porosity_pos hC).ne' <| by
        rw [PoreCell.porosity_def, MeasureTheory.measureReal_def, hz, ENNReal.toReal_zero]
      exact pos_iff_ne_zero.mpr fun hs ↦ hvol_ne (measure_mono_null hsupp hs)
  rw [integral_sub hu₂ hu₁, sub_pos] at hdiff_pos
  rw [phaseSaturation_zero, phaseSaturation_zero]
  exact mul_lt_mul_of_pos_left hdiff_pos (inv_pos.mpr (porosity_pos hC))

/-- Strict monotonicity of phase-1 saturation when `u₁ ≤ u₂` on `C.pore` and `u₁ < u₂` at some
interior pore point where `u₁, u₂` are continuous. -/
theorem phaseSaturation_strictMono_of_le_of_lt {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {u₁ u₂ : ℝ^d → ℝ} (hu₁ : IntegrableOn u₁ C.pore) (hu₂ : IntegrableOn u₂ C.pore)
    (hle : ∀ y ∈ C.pore, u₁ y ≤ u₂ y)
    (hc₁ : ContinuousOn u₁ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    (hc₂ : ContinuousOn u₂ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)))
    {y₀ : ℝ^d} (hy₀ : y₀ ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d))
    (hlt : u₁ y₀ < u₂ y₀) :
    phaseSaturation C 0 u₁ < phaseSaturation C 0 u₂ := by
  let Ω := C.pore ∩ interior (MeasureTheory.unitCubeIcc d)
  let U := {y ∈ Ω | 0 < u₂ y - u₁ y}
  have hU_open : IsOpen U :=
    (hc₂.sub hc₁).isOpen_inter_preimage hC.isOpen_pore_inter_interior isOpen_Ioi
  have hy₀_U : y₀ ∈ U := ⟨hy₀, sub_pos.mpr hlt⟩
  have hU_pos : 0 < MeasureTheory.volume U := hU_open.measure_pos MeasureTheory.volume ⟨y₀, hy₀_U⟩
  have hU_sub : U ⊆ Function.support (fun y ↦ u₂ y - u₁ y) ∩ C.pore := fun y hy ↦
    ⟨Function.mem_support.mpr (ne_of_gt hy.2), hy.1.1⟩
  have hdiff_pos : 0 < ∫ y in C.pore, (u₂ y - u₁ y) := by
    refine (setIntegral_pos_iff_support_of_nonneg_ae ?_ (hu₂.sub hu₁)).2 ?_
    · refine (ae_restrict_iff' hC.measurableSet_pore).mpr (Eventually.of_forall fun y hy ↦ ?_)
      exact sub_nonneg.mpr (hle y hy)
    · exact lt_of_lt_of_le hU_pos (measure_mono hU_sub)
  rw [integral_sub hu₂ hu₁, sub_pos] at hdiff_pos
  rw [phaseSaturation_zero, phaseSaturation_zero]
  exact mul_lt_mul_of_pos_left hdiff_pos (inv_pos.mpr (porosity_pos hC))

/-- Monotonicity of phase-1 effective permeability entries with respect to pointwise-ordered
phase fields under nonnegative velocity kernel `0 ≤ w j y i`. -/
theorem effectivePerm_zero_mono {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {u₁ u₂ : ℝ^d → ℝ} {w : Fin d → ℝ^d → ℝ^d} {i j : Fin d}
    (hu₁w : IntegrableOn (fun y ↦ u₁ y * w j y i) C.pore)
    (hu₂w : IntegrableOn (fun y ↦ u₂ y * w j y i) C.pore)
    (hle : ∀ y ∈ C.pore, u₁ y ≤ u₂ y) (hw_nn : ∀ y ∈ C.pore, 0 ≤ w j y i) :
    effectivePerm C 0 u₁ w i j ≤ effectivePerm C 0 u₂ w i j := by
  simp only [effectivePerm_apply, phaseIndicator_zero]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hu₁w hu₂w hC.measurableSet_pore fun y hy ↦
      mul_le_mul_of_nonneg_right (hle y hy) (hw_nn y hy))
    (inv_nonneg.mpr (porosity_pos hC).le)

/-- Antitonicity of phase-2 effective permeability entries with respect to pointwise-ordered
phase fields under nonnegative velocity kernel `0 ≤ w j y i`. -/
theorem effectivePerm_one_antimono {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {u₁ u₂ : ℝ^d → ℝ} {w : Fin d → ℝ^d → ℝ^d} {i j : Fin d}
    (hu₁w : IntegrableOn (fun y ↦ (1 - u₁ y) * w j y i) C.pore)
    (hu₂w : IntegrableOn (fun y ↦ (1 - u₂ y) * w j y i) C.pore)
    (hle : ∀ y ∈ C.pore, u₁ y ≤ u₂ y) (hw_nn : ∀ y ∈ C.pore, 0 ≤ w j y i) :
    effectivePerm C 1 u₂ w i j ≤ effectivePerm C 1 u₁ w i j := by
  simp only [effectivePerm_apply, phaseIndicator_one]
  exact mul_le_mul_of_nonneg_left
    (setIntegral_mono_on hu₂w hu₁w hC.measurableSet_pore fun y hy ↦
      mul_le_mul_of_nonneg_right (sub_le_sub_left (hle y hy) 1) (hw_nn y hy))
    (inv_nonneg.mpr (porosity_pos hC).le)

/-- Monotonicity of `relativePerm` entries when `0 ≤ κAbs` and `0 ≤ μₖ`. -/
theorem relativePerm_mono {κAbs μₖ : ℝ} (hκ : 0 ≤ κAbs) (hμ : 0 ≤ μₖ)
    {A B : Matrix (Fin d) (Fin d) ℝ} {i j : Fin d} (hle : A i j ≤ B i j) :
    relativePerm κAbs μₖ A i j ≤ relativePerm κAbs μₖ B i j := by
  simp only [relativePerm_apply]
  exact mul_le_mul_of_nonneg_left hle (div_nonneg hμ hκ)

/-- Vanishing of the effective surface-tension vector when `w₀ ≡ 0`. -/
theorem effectiveSurfTen_zero_of_w₀_zero (C : PoreCell d) (k : Fin 2) (u₀ : ℝ^d → ℝ) :
    effectiveSurfTen C k u₀ 0 = 0 := by
  ext i; simp [effectiveSurfTen_apply]

/-- Coordinatewise symmetry cancellation of `effectiveSurfTen`: if a measure-preserving
measurable equivalence `T` maps `C.pore` onto itself, leaves `u₀` invariant, and reverses
`w₀ · i` on `C.pore`, then `effectiveSurfTen C k u₀ w₀ i = 0`. -/
theorem effectiveSurfTen_apply_eq_zero_of_measurePreserving {C : PoreCell d}
    (hC : IsAdmissiblePoreCell C) (k : Fin 2) {u₀ : ℝ^d → ℝ} {w₀ : ℝ^d → ℝ^d}
    (T : ℝ^d ≃ᵐ ℝ^d) (hT : MeasurePreserving T volume volume)
    (hP : ∀ y, T y ∈ C.pore ↔ y ∈ C.pore) (hu : ∀ y ∈ C.pore, u₀ (T y) = u₀ y)
    {i : Fin d} (hw : ∀ y ∈ C.pore, w₀ (T y) i = -w₀ y i) :
    effectiveSurfTen C k u₀ w₀ i = 0 := by
  let f : ℝ^d → ℝ := fun y ↦ phaseIndicator k (u₀ y) * w₀ y i
  have hpre : T ⁻¹' C.pore = C.pore := Set.ext hP
  have h1 : ∫ y in C.pore, f (T y) = ∫ y in C.pore, f y := by
    conv_lhs => rw [← hpre]
    exact hT.setIntegral_preimage_emb T.measurableEmbedding f C.pore
  have hf_neg : ∀ y ∈ C.pore, f (T y) = -f y := fun y hy ↦ by
    simp only [f, hu y hy, hw y hy, mul_neg]
  have h2 : ∫ y in C.pore, f (T y) = -∫ y in C.pore, f y := by
    rw [setIntegral_congr_fun hC.measurableSet_pore hf_neg, integral_neg]
  have hint0 : ∫ y in C.pore, f y = 0 := by linarith
  rw [effectiveSurfTen_apply]
  change C.porosity⁻¹ * ∫ y in C.pore, f y = 0
  rw [hint0, mul_zero]

/-- Vector symmetry cancellation of `effectiveSurfTen` (`\label{sec:numerics_cell}`, Section 4.3.4):
if `T` preserves volume, `C.pore`, and `u₀`, and flips `w₀ (T y) = -w₀ y`, then
`effectiveSurfTen C k u₀ w₀ = 0`. -/
theorem effectiveSurfTen_eq_zero_of_neg_symm {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    (k : Fin 2) {u₀ : ℝ^d → ℝ} {w₀ : ℝ^d → ℝ^d}
    (T : ℝ^d ≃ᵐ ℝ^d) (hT : MeasurePreserving T volume volume)
    (hP : ∀ y, T y ∈ C.pore ↔ y ∈ C.pore) (hu : ∀ y ∈ C.pore, u₀ (T y) = u₀ y)
    (hw : ∀ y ∈ C.pore, w₀ (T y) = -w₀ y) :
    effectiveSurfTen C k u₀ w₀ = 0 := by
  ext i
  exact effectiveSurfTen_apply_eq_zero_of_measurePreserving hC k T hT hP hu
    (fun y hy ↦ congrArg (fun v : ℝ^d ↦ v i) (hw y hy))

private def unitCubeNegIsom (d : ℕ) : ℝ^d ≃ₗᵢ[ℝ] ℝ^d :=
  LinearIsometryEquiv.neg ℝ (E := ℝ^d)

private noncomputable def centralInvMeasEquiv (d : ℕ) : ℝ^d ≃ᵐ ℝ^d :=
  (unitCubeNegIsom d).toHomeomorph.toMeasurableEquiv.trans
    (MeasurableEquiv.addLeft (WithLp.toLp 2 fun _ : Fin d ↦ (1 : ℝ)))

private lemma centralInvMeasEquiv_apply (d : ℕ) (y : ℝ^d) (i : Fin d) :
    centralInvMeasEquiv d y i = 1 - y i := by
  simp [centralInvMeasEquiv, unitCubeNegIsom, sub_eq_add_neg]

private lemma measurePreserving_centralInv (d : ℕ) :
    MeasurePreserving (centralInvMeasEquiv d) volume volume :=
  (MeasureTheory.measurePreserving_add_left volume _).comp (unitCubeNegIsom d).measurePreserving

/-- Cancellation of `effectiveSurfTen` under central inversion `y ↦ 1 - y` about the center of
`unitCubeIcc d` whenever `C.pore` and `u₀` are centrally symmetric and `w₀ (1 - y) = -w₀ y`. -/
theorem effectiveSurfTen_eq_zero_of_centralInv {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    (k : Fin 2) {u₀ : ℝ^d → ℝ} {w₀ : ℝ^d → ℝ^d}
    (hP : ∀ y, (WithLp.toLp 2 fun i ↦ 1 - y i) ∈ C.pore ↔ y ∈ C.pore)
    (hu : ∀ y ∈ C.pore, u₀ (WithLp.toLp 2 fun i ↦ 1 - y i) = u₀ y)
    (hw : ∀ y ∈ C.pore, w₀ (WithLp.toLp 2 fun i ↦ 1 - y i) = -w₀ y) :
    effectiveSurfTen C k u₀ w₀ = 0 := by
  have hT_eq : ∀ y : ℝ^d, centralInvMeasEquiv d y = WithLp.toLp 2 fun i ↦ 1 - y i := fun y ↦ by
    ext i; exact centralInvMeasEquiv_apply d y i
  exact effectiveSurfTen_eq_zero_of_neg_symm hC k (centralInvMeasEquiv d)
    (measurePreserving_centralInv d) (fun y ↦ by rw [hT_eq y]; exact hP y)
    (fun y hy ↦ by rw [hT_eq y]; exact hu y hy) (fun y hy ↦ by rw [hT_eq y]; exact hw y hy)

/-- Radial diffuse-interface initialization profile `\label{eq:pf_profile}`:
$u(r) = (1 + \exp((5 / \xi) \cdot r))^{-1}$. -/
@[expose] def radialInitProfile (ξ r : ℝ) : ℝ :=
  (1 + Real.exp (5 / ξ * r))⁻¹

theorem radialInitProfile_def (ξ r : ℝ) :
    radialInitProfile ξ r = (1 + Real.exp (5 / ξ * r))⁻¹ := rfl

@[simp, grind =]
theorem radialInitProfile_apply (ξ r : ℝ) :
    radialInitProfile ξ r = (1 + Real.exp (5 / ξ * r))⁻¹ := rfl

/-- `radialInitProfile ξ r` strictly lies in `(0, 1)` for all `ξ, r : ℝ`. -/
theorem radialInitProfile_mem_Ioo (ξ r : ℝ) : radialInitProfile ξ r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [radialInitProfile_apply, Set.mem_Ioo]
  have hexp := Real.exp_pos (5 / ξ * r)
  have hden : 1 < 1 + Real.exp (5 / ξ * r) := by linarith
  exact ⟨inv_pos.mpr (by linarith), inv_lt_one_of_one_lt₀ hden⟩

/-- At `r = 0` (on the circle boundary), `radialInitProfile ξ 0 = 1 / 2`. -/
theorem radialInitProfile_zero (ξ : ℝ) : radialInitProfile ξ 0 = 1 / 2 := by
  rw [radialInitProfile_apply, mul_zero, Real.exp_zero]; norm_num

/-- `radialInitProfile ξ` is antitone in signed radial distance `r` whenever `0 < ξ`. -/
theorem radialInitProfile_antitone {ξ : ℝ} (hξ : 0 < ξ) : Antitone (radialInitProfile ξ) := by
  intro r₁ r₂ hr
  have hpos : 0 < 5 / ξ := div_pos (by norm_num) hξ
  have hexp : 1 + Real.exp (5 / ξ * r₁) ≤ 1 + Real.exp (5 / ξ * r₂) :=
    add_le_add_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr hpos.le)) 1
  exact inv_anti₀ (by linarith [Real.exp_pos (5 / ξ * r₁)]) hexp

/-- `radialInitProfile ξ` is strictly antitone in signed radial distance `r` whenever `0 < ξ`. -/
theorem radialInitProfile_strictAnti {ξ : ℝ} (hξ : 0 < ξ) : StrictAnti (radialInitProfile ξ) := by
  intro r₁ r₂ hr
  have hpos : 0 < 5 / ξ := div_pos (by norm_num) hξ
  have hexp : 1 + Real.exp (5 / ξ * r₁) < 1 + Real.exp (5 / ξ * r₂) :=
    add_lt_add_right (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hr hpos)) 1
  exact inv_strictAnti₀ (by linarith [Real.exp_pos (5 / ξ * r₁)]) hexp

/-- For fixed circle center `c` and `0 < ξ`, increasing radius `R₁ < R₂` strictly increases the
radial phase-field value `radialInitProfile ξ (dist y c - R)` at every point `y`. -/
theorem radialInitProfile_radius_strictMono {ξ R₁ R₂ : ℝ} (hξ : 0 < ξ) (hR : R₁ < R₂)
    (c y : ℝ^d) :
    radialInitProfile ξ (dist y c - R₁) < radialInitProfile ξ (dist y c - R₂) :=
  radialInitProfile_strictAnti hξ (sub_lt_sub_left hR (dist y c))

end NumericsCellProperties

end Papers.arxiv_2306_17644
