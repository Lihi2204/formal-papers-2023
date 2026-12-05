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

public import Papers.arxiv_2306_17644.Defs

import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Phase-Field Upscaling, Macroscopic Saturation Equations, and Cell Problems

Formalizes Section 3.2.1, Eq. (48), and Eq. (51) of Kelm, Bringedal, and Flemisch
(`arXiv:2306.17644`, 2023-06-30 preprint): averaged saturations, phase velocities, specific
interfacial area, macroscopic total-velocity incompressibility and complementary saturation
balance, the phase-field cell problem, periodic and boundary Gauss–Green reductions, the
conservative Allen–Cahn cell PDE, and discrepancy witnesses.

## Main declarations

- **Averaged quantities**: `phaseSaturation`, `macroAvgPhaseVel`, `macroAvgTotalVel`,
  `specificInterfacialArea`, `phaseSaturation_zero_const`, `phaseSaturation_add_eq_one`,
  `phaseSaturation_mem_Icc`, `macroAvgPhaseVel_add_eq_macroAvgTotalVel`,
  `specificInterfacialArea_const_zero`, `specificInterfacialArea_const_one`,
  `specificInterfacialArea_nonneg_of_mem_Icc`, `specificInterfacialArea_centerSquarePoreCell_half`.
- **Macroscopic equations**: `IsMacroSaturationEq`, `IsIntegratedMassBalance`,
  `isIntegratedMassBalance_iff_averaged`, `spatialDiv_macroAvgTotalVel_eq_zero`,
  `isMacroSaturationEq_one_of_zero`, `macroSaturation_nonvacuity_witness`.
- **Phase-field cell problem**: `IsPhaseFieldCellSol`,
  `normalDeriv_eq_zero_of_isPhaseFieldCellSol_pi_div_two`, `integral_unitCube_laplacian_eq_zero`,
  `integral_unitCube_doubleWellDeriv_eq_zero`, `isPhaseFieldCellSol_const_zero`,
  `isPhaseFieldCellSol_const_one`, `isPhaseFieldCellSol_centerSquarePoreCell_one`,
  `literalEq22_ne_cellPhaseField`, `literalEq22_ne_cellPhaseField_witness`,
  `eq48_missing_porosity_counterexample`, `eq29_nonneutral_boundary_flux_witness`,
  `eq29_contactAngle_zero_boundary_flux_witness`.
- **Conservative Allen–Cahn**: `IsConservativeAllenCahnPDE`,
  `conservativeAllenCahn_potential_cancellation`, `conservativeAllenCahn_mass_ode`,
  `conservativeAllenCahn_mass_conserved`, `conservativeAllenCahn_periodicCube_mass_ode`,
  `isConservativeAllenCahnPDE_centerSquarePoreCell_witness`,
  `eq39_missing_porosity_inv_counterexample`.

## Source correspondence

- `preprint_kelm_20230630.tex`: `\label{eq:saturation_1}`, and
  `\label{sec:numerics_cell}` (Eq. (51), `specificInterfacialArea`).

## Formalization Notes

1. `\label{eq:cell_pf}` prints `+ S \xi^{-1} P'(u_0)` instead of `- S \xi^{-1} P'(u_0)` as in
   `\label{eq:expansions_pf_-1}` and `\label{eq:cell_phasefield}` (`literalEq22_ne_cellPhaseField`).
2. `\label{eq:mass_averaged:saturation}` omits `= 0`.
3. `\label{eq:p'_int}` sets the pore integral of `-S\xi \nabla_y^2 u_0 + \nabla_y \cdot (v_0 u_0)`
   to `0`, valid under periodicity and `\theta_{\mathrm{eq}} = \pi / 2`, whereas non-neutral contact
   angles yield nonzero wall flux via `\label{eq:cell_pf_bc}`
   (`eq29_nonneutral_boundary_flux_witness`, `eq29_contactAngle_zero_boundary_flux_witness`).
4. `\label{eq:two_scale_cell_phasefield}` omits `\varphi` in `\int_{\mathcal{P}} u_0 = S^{(1)}`,
   and `\label{eq:cell_phasefield_instationary}` omits `\varphi^{-1}` in
   `\int_{\mathcal{P}} u_0 - S^{(1)}`
   (`eq48_missing_porosity_counterexample`, `eq39_missing_porosity_inv_counterexample`).
5. Line 746 (following `\label{rem:scaling_diff}`) prints `u_1 = 1` instead of `u_0 = 1` for the
   constant phase-1 solution of `\label{eq:cell_pf}` (`isPhaseFieldCellSol_const_one`).
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2306_17644

open Filter InnerProductSpace Laplacian MeasureTheory Set
open PaperLib.Analysis.PDE
open scoped ContDiff RealInnerProductSpace Topology

/-! ### 1. Averaged Saturations and Phase Velocities -/

section AveragedQuantities
variable {d : ℕ}

/-- Macroscopic averaged saturation $S^{(k)} = \varphi^{-1} \int_{\mathcal{P}} u^{(k)} \, dy$. -/
def phaseSaturation (C : PoreCell d) (k : Fin 2) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y)
theorem phaseSaturation_def (C : PoreCell d) (k : Fin 2) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSaturation C k u₀ = C.porosity⁻¹ * ∫ y in C.pore, phaseIndicator k (u₀ y) := rfl
theorem phaseSaturation_zero (C : PoreCell d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSaturation C 0 u₀ = C.porosity⁻¹ * ∫ y in C.pore, u₀ y := by simp [phaseSaturation_def]
theorem phaseSaturation_one (C : PoreCell d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    phaseSaturation C 1 u₀ = C.porosity⁻¹ * ∫ y in C.pore, (1 - u₀ y) := by
  simp [phaseSaturation_def]

/-- Macroscopic averaged phase velocity
$\bar{\mathbf{v}}^{(k)} = \varphi^{-1} \int_{\mathcal{P}} u^{(k)} \mathbf{v}_0 \, dy$. -/
def macroAvgPhaseVel (C : PoreCell d) (k : Fin 2) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  C.porosity⁻¹ • ∫ y in C.pore, phaseIndicator k (u₀ y) • v₀ y
theorem macroAvgPhaseVel_def (C : PoreCell d) (k : Fin 2) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : macroAvgPhaseVel C k u₀ v₀ =
      C.porosity⁻¹ • ∫ y in C.pore, phaseIndicator k (u₀ y) • v₀ y := rfl
theorem macroAvgPhaseVel_zero (C : PoreCell d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    macroAvgPhaseVel C 0 u₀ v₀ = C.porosity⁻¹ • ∫ y in C.pore, u₀ y • v₀ y := by
  simp [macroAvgPhaseVel_def]
theorem macroAvgPhaseVel_one (C : PoreCell d) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    macroAvgPhaseVel C 1 u₀ v₀ = C.porosity⁻¹ • ∫ y in C.pore, (1 - u₀ y) • v₀ y := by
  simp [macroAvgPhaseVel_def]

/-- Macroscopic averaged total velocity
$\bar{\mathbf{v}} = \varphi^{-1} \int_{\mathcal{P}} \mathbf{v}_0 \, dy$. -/
def macroAvgTotalVel (C : PoreCell d)
    (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  C.porosity⁻¹ • ∫ y in C.pore, v₀ y
theorem macroAvgTotalVel_def (C : PoreCell d)
    (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    macroAvgTotalVel C v₀ = C.porosity⁻¹ • ∫ y in C.pore, v₀ y := rfl

private lemma volume_pore_ne_top {C : PoreCell d} (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) :
    MeasureTheory.volume C.pore ≠ ⊤ :=
  ((MeasureTheory.measure_mono hsub).trans_lt
    (by rw [MeasureTheory.volume_unitCubeIcc]; exact ENNReal.one_lt_top)).ne

private lemma integrableOn_const_pore {E : Type*} [NormedAddCommGroup E]
    {C : PoreCell d} (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) (c : E) :
    IntegrableOn (fun _ ↦ c) C.pore := integrableOn_const (volume_pore_ne_top hsub)

/-- On an admissible pore cell, the averaged saturation of a constant field `c` equals `c`. -/
theorem phaseSaturation_zero_const {C : PoreCell d} (hC : IsAdmissiblePoreCell C) (c : ℝ) :
    phaseSaturation C 0 (fun _ ↦ c) = c := by
  rw [phaseSaturation_zero, setIntegral_const, smul_eq_mul, ← PoreCell.porosity_def,
    inv_mul_cancel_left₀ (porosity_ne_zero hC)]

/-- On an admissible pore cell, the averaged saturations of the two phases sum to `1`. -/
theorem phaseSaturation_add_eq_one {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IntegrableOn u₀ C.pore) :
    phaseSaturation C 0 u₀ + phaseSaturation C 1 u₀ = 1 := by
  have h1u : IntegrableOn (fun y ↦ 1 - u₀ y) C.pore :=
    (integrableOn_const_pore hC.pore_subset (1 : ℝ)).sub hu
  rw [phaseSaturation_zero, phaseSaturation_one, ← mul_add, ← integral_add hu h1u]
  simp_rw [add_sub_cancel]
  rw [setIntegral_const, smul_eq_mul, mul_one, ← PoreCell.porosity_def,
    inv_mul_cancel₀ (porosity_ne_zero hC)]

/-- If `u₀` takes values in `[0, 1]` on an admissible pore cell `C.pore`, then each phase
saturation lies in `[0, 1]`. -/
theorem phaseSaturation_mem_Icc {C : PoreCell d} (hC : IsAdmissiblePoreCell C) (k : Fin 2)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} (hu : IntegrableOn u₀ C.pore)
    (hu_mem : ∀ y ∈ C.pore, u₀ y ∈ Set.Icc 0 1) : phaseSaturation C k u₀ ∈ Set.Icc 0 1 := by
  have hnonneg : ∀ j : Fin 2, 0 ≤ phaseSaturation C j u₀ := fun j ↦ by
    rw [phaseSaturation_def]
    exact mul_nonneg (inv_nonneg.mpr (porosity_pos hC).le) <|
      setIntegral_nonneg hC.measurableSet_pore fun y hy ↦
        phaseIndicator_nonneg_of_mem_Icc (hu_mem y hy) j
  have hsum := phaseSaturation_add_eq_one hC hu
  fin_cases k <;> exact ⟨hnonneg _, by dsimp; linarith [hnonneg 0, hnonneg 1]⟩

/-- The two macroscopic averaged phase velocities sum to the macroscopic averaged total velocity. -/
theorem macroAvgPhaseVel_add_eq_macroAvgTotalVel (C : PoreCell d)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (huv : IntegrableOn (fun y ↦ u₀ y • v₀ y) C.pore) (hv : IntegrableOn v₀ C.pore) :
    macroAvgPhaseVel C 0 u₀ v₀ + macroAvgPhaseVel C 1 u₀ v₀ = macroAvgTotalVel C v₀ := by
  have h1 : IntegrableOn (fun y ↦ (1 - u₀ y) • v₀ y) C.pore :=
    (hv.sub huv).congr_fun_ae (Eventually.of_forall fun y ↦ by simp [sub_smul])
  rw [macroAvgPhaseVel_zero, macroAvgPhaseVel_one, macroAvgTotalVel_def, ← smul_add,
    ← integral_add huv h1]
  congr 1; congr 1 with y; rw [← add_smul, add_sub_cancel, one_smul]

/-- Diffuse-interface approximation of specific interfacial area
$A = \varphi^{-1} \int_{\mathcal{P}} \delta_\xi(u_0) \, dy$. -/
def specificInterfacialArea (C : PoreCell d) (ξ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ :=
  C.porosity⁻¹ * ∫ y in C.pore, interfaceIndicator ξ (u₀ y)
theorem specificInterfacialArea_def (C : PoreCell d) (ξ : ℝ) :
    specificInterfacialArea C ξ =
      fun u₀ ↦ C.porosity⁻¹ * ∫ y in C.pore, interfaceIndicator ξ (u₀ y) := rfl
@[simp, grind =] theorem specificInterfacialArea_apply (C : PoreCell d) (ξ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) :
    specificInterfacialArea C ξ u₀ = C.porosity⁻¹ * ∫ y in C.pore, interfaceIndicator ξ (u₀ y) :=
  rfl
/-- Pure phase-2 state `u₀ ≡ 0` has zero specific interfacial area. -/
theorem specificInterfacialArea_const_zero (C : PoreCell d) (ξ : ℝ) :
    specificInterfacialArea C ξ (fun _ ↦ 0) = 0 := by simp [interfaceIndicator_def]
/-- Pure phase-1 state `u₀ ≡ 1` has zero specific interfacial area. -/
theorem specificInterfacialArea_const_one (C : PoreCell d) (ξ : ℝ) :
    specificInterfacialArea C ξ (fun _ ↦ 1) = 0 := by simp [interfaceIndicator_def]
/-- On an admissible pore cell with `0 ≤ ξ`, any `[0, 1]`-valued phase field `u₀` has
nonnegative specific interfacial area. -/
theorem specificInterfacialArea_nonneg_of_mem_Icc {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {ξ : ℝ} (hξ : 0 ≤ ξ) {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ∀ y ∈ C.pore, u₀ y ∈ Set.Icc 0 1) : 0 ≤ specificInterfacialArea C ξ u₀ := by
  rw [specificInterfacialArea_apply]
  refine mul_nonneg (inv_nonneg.mpr (porosity_pos hC).le) <|
    setIntegral_nonneg hC.measurableSet_pore fun y hy ↦ ?_
  rw [interfaceIndicator_def]
  exact mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (inv_nonneg.mpr hξ)) (hu y hy).1)
    (sub_nonneg.mpr (hu y hy).2)
/-- On `centerSquarePoreCell`, the uniform mid-interface field `u₀ ≡ 1 / 2` has specific
interfacial area `ξ⁻¹`. -/
theorem specificInterfacialArea_centerSquarePoreCell_half (ξ : ℝ) :
    specificInterfacialArea centerSquarePoreCell ξ (fun _ ↦ 1 / 2) = ξ⁻¹ := by
  have hind : interfaceIndicator ξ (1 / 2) = ξ⁻¹ := by rw [interfaceIndicator_def]; ring
  rw [specificInterfacialArea_apply,
    show (fun _ : EuclideanSpace ℝ (Fin 2) ↦ interfaceIndicator ξ (1 / 2)) = fun _ ↦ ξ⁻¹ from
      funext fun _ ↦ hind, setIntegral_const, smul_eq_mul, ← PoreCell.porosity_def,
    inv_mul_cancel_left₀ (porosity_ne_zero isAdmissiblePoreCell_centerSquarePoreCell)]
end AveragedQuantities

/-! ### 2. Macroscopic Saturation and Mass-Balance Equations -/

section MacroscopicEquations
variable {d : ℕ}

/-- Macroscopic saturation balance equation
$\partial_t S^{(k)} + \nabla_x \cdot \bar{\mathbf{v}}^{(k)} = 0$ on `I × Ω`. -/
def IsMacroSaturationEq (C : PoreCell d) (k : Fin 2) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop := ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun s ↦ phaseSaturation C k (u₀ s x)) t ∧
  DifferentiableAt ℝ (fun z ↦ macroAvgPhaseVel C k (u₀ t z) (v₀ t z)) x ∧
  deriv (fun s ↦ phaseSaturation C k (u₀ s x)) t +
    spatialDiv (fun z ↦ macroAvgPhaseVel C k (u₀ t z) (v₀ t z)) x = 0

@[simp, grind =] theorem isMacroSaturationEq_iff (C : PoreCell d) (k : Fin 2) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsMacroSaturationEq C k I Ω u₀ v₀ ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun s ↦ phaseSaturation C k (u₀ s x)) t ∧
      DifferentiableAt ℝ (fun z ↦ macroAvgPhaseVel C k (u₀ t z) (v₀ t z)) x ∧
      deriv (fun s ↦ phaseSaturation C k (u₀ s x)) t +
        spatialDiv (fun z ↦ macroAvgPhaseVel C k (u₀ t z) (v₀ t z)) x = 0 := Iff.rfl

/-- Integrated macroscopic mass-conservation equation for density ratio `R` on `I × Ω`. -/
def IsIntegratedMassBalance (C : PoreCell d) (R : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    Prop := ∀ t ∈ I, ∀ x ∈ Ω, DifferentiableAt ℝ (fun z ↦ ∫ y in C.pore, v₀ t z y) x ∧
  (R - 1) * deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) t +
    (R - 1) * spatialDiv (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x +
    spatialDiv (fun z ↦ ∫ y in C.pore, v₀ t z y) x = 0

@[simp, grind =] theorem isIntegratedMassBalance_iff (C : PoreCell d) (R : ℝ) (I : Set ℝ)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsIntegratedMassBalance C R I Ω u₀ v₀ ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun z ↦ ∫ y in C.pore, v₀ t z y) x ∧
      (R - 1) * deriv (fun s ↦ ∫ y in C.pore, u₀ s x y) t +
        (R - 1) * spatialDiv (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) x +
        spatialDiv (fun z ↦ ∫ y in C.pore, v₀ t z y) x = 0 := Iff.rfl

private lemma spatialDiv_const_smul_uncond {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : c ≠ 0) :
    spatialDiv (fun y ↦ c • F y) x = c * spatialDiv F x := by
  rw [spatialDiv_apply, spatialDiv_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hfun : (fun y ↦ (c • F y) i) = fun y ↦ c * F y i := funext fun _ ↦ rfl
  rw [hfun]
  by_cases hf : DifferentiableAt ℝ (fun y ↦ F y i) x
  · simpa only [smul_eq_mul] using partialDeriv_const_smul i c hf
  · have hcf : ¬ DifferentiableAt ℝ (fun y ↦ c * F y i) x := fun h ↦ hf <| by
      rw [show (fun y ↦ F y i) = fun y ↦ c⁻¹ * (c * F y i) from
        funext fun y ↦ by rw [inv_mul_cancel_left₀ hc]]
      exact h.const_mul c⁻¹
    rw [partialDeriv_apply, partialDeriv_apply,
      fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hcf]; simp

private lemma differentiableAt_const_smul_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : EuclideanSpace ℝ (Fin d) → E} {x : EuclideanSpace ℝ (Fin d)} {c : ℝ} (hc : c ≠ 0) :
    DifferentiableAt ℝ (fun y ↦ c • F y) x ↔ DifferentiableAt ℝ F x :=
  ⟨fun h ↦ by
    rw [show F = fun y ↦ c⁻¹ • (c • F y) from funext fun y ↦ by rw [inv_smul_smul₀ hc]]
    exact h.const_smul c⁻¹, fun h ↦ h.const_smul c⟩

/-- Equivalence expressing `IsIntegratedMassBalance` in terms of `phaseSaturation`,
`macroAvgPhaseVel`, and `macroAvgTotalVel` on an admissible pore cell. -/
theorem isIntegratedMassBalance_iff_averaged {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    (R : ℝ) (I : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsIntegratedMassBalance C R I Ω u₀ v₀ ↔ ∀ t ∈ I, ∀ x ∈ Ω,
      DifferentiableAt ℝ (fun z ↦ macroAvgTotalVel C (v₀ t z)) x ∧
      (R - 1) * (deriv (fun s ↦ phaseSaturation C 0 (u₀ s x)) t +
        spatialDiv (fun z ↦ macroAvgPhaseVel C 0 (u₀ t z) (v₀ t z)) x) +
        spatialDiv (fun z ↦ macroAvgTotalVel C (v₀ t z)) x = 0 := by
  have hφ := porosity_ne_zero hC; rw [isIntegratedMassBalance_iff]
  refine forall₄_congr fun t _ x _ ↦ ?_
  have hu : (fun s ↦ ∫ y in C.pore, u₀ s x y) =
      fun s ↦ C.porosity * phaseSaturation C 0 (u₀ s x) :=
    funext fun s ↦ by rw [phaseSaturation_zero, mul_inv_cancel_left₀ hφ]
  have huv : (fun z ↦ ∫ y in C.pore, u₀ t z y • v₀ t z y) =
      fun z ↦ C.porosity • macroAvgPhaseVel C 0 (u₀ t z) (v₀ t z) :=
    funext fun z ↦ by rw [macroAvgPhaseVel_zero, smul_inv_smul₀ hφ]
  have hv : (fun z ↦ ∫ y in C.pore, v₀ t z y) =
      fun z ↦ C.porosity • macroAvgTotalVel C (v₀ t z) :=
    funext fun z ↦ by rw [macroAvgTotalVel_def, smul_inv_smul₀ hφ]
  rw [hv, differentiableAt_const_smul_iff hφ, hu, huv, deriv_const_mul_field,
    spatialDiv_const_smul_uncond hφ, spatialDiv_const_smul_uncond hφ]
  refine and_congr Iff.rfl ⟨fun heq ↦ ?_, fun heq ↦ by linear_combination C.porosity * heq⟩
  have hfac : C.porosity * ((R - 1) * (deriv (fun s ↦ phaseSaturation C 0 (u₀ s x)) t +
      spatialDiv (fun z ↦ macroAvgPhaseVel C 0 (u₀ t z) (v₀ t z)) x) +
      spatialDiv (fun z ↦ macroAvgTotalVel C (v₀ t z)) x) = 0 := by linarith
  exact (mul_eq_zero.mp hfac).resolve_left hφ

/-- **Macroscopic incompressibility of total averaged velocity**: from `IsAdmissiblePoreCell C`,
`IsMacroSaturationEq C 0`, and `IsIntegratedMassBalance C R`, $\bar{\mathbf{v}}$ is
divergence-free on `I × Ω` for every density ratio `R : ℝ`. -/
theorem spatialDiv_macroAvgTotalVel_eq_zero {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {R : ℝ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsat0 : IsMacroSaturationEq C 0 I Ω u₀ v₀)
    (hmass : IsIntegratedMassBalance C R I Ω u₀ v₀) :
    ∀ t ∈ I, ∀ x ∈ Ω, spatialDiv (fun z ↦ macroAvgTotalVel C (v₀ t z)) x = 0 := by
  have havg := (isIntegratedMassBalance_iff_averaged hC R I Ω u₀ v₀).mp hmass
  intro t ht x hx
  have hm := (havg t ht x hx).2
  rwa [((isMacroSaturationEq_iff C 0 I Ω u₀ v₀).mp hsat0 t ht x hx).2.2, mul_zero,
    zero_add] at hm

/-- **Complementary phase saturation equation**: from `IsAdmissiblePoreCell C`,
`IsMacroSaturationEq C 0`, and `IsIntegratedMassBalance C R` (with local integrability in `y`),
phase 2 satisfies `IsMacroSaturationEq C 1 I Ω u₀ v₀`. -/
theorem isMacroSaturationEq_one_of_zero {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {R : ℝ} {I : Set ℝ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {u₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {v₀ : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsat0 : IsMacroSaturationEq C 0 I Ω u₀ v₀)
    (hmass : IsIntegratedMassBalance C R I Ω u₀ v₀)
    (hu_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ᶠ s in 𝓝 t, IntegrableOn (u₀ s x) C.pore)
    (huv_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ᶠ z in 𝓝 x, IntegrableOn (fun y ↦ u₀ t z y • v₀ t z y) C.pore)
    (hv_int : ∀ t ∈ I, ∀ x ∈ Ω, ∀ᶠ z in 𝓝 x, IntegrableOn (v₀ t z) C.pore) :
    IsMacroSaturationEq C 1 I Ω u₀ v₀ := by
  have havg := (isIntegratedMassBalance_iff_averaged hC R I Ω u₀ v₀).mp hmass
  have hdiv_tot := spatialDiv_macroAvgTotalVel_eq_zero hC hsat0 hmass
  rw [isMacroSaturationEq_iff]; intro t ht x hx
  obtain ⟨hdS0, hdv0, _⟩ := (isMacroSaturationEq_iff C 0 I Ω u₀ v₀).mp hsat0 t ht x hx
  obtain ⟨hdv_tot, _⟩ := havg t ht x hx
  have hS_ev : (fun s ↦ phaseSaturation C 1 (u₀ s x)) =ᶠ[𝓝 t]
      fun s ↦ 1 - phaseSaturation C 0 (u₀ s x) :=
    (hu_int t ht x hx).mono fun s hs ↦ eq_sub_of_add_eq' (phaseSaturation_add_eq_one hC hs)
  have hv_ev : (fun z ↦ macroAvgPhaseVel C 1 (u₀ t z) (v₀ t z)) =ᶠ[𝓝 x]
      fun z ↦ macroAvgTotalVel C (v₀ t z) - macroAvgPhaseVel C 0 (u₀ t z) (v₀ t z) :=
    ((huv_int t ht x hx).and (hv_int t ht x hx)).mono fun z ⟨hz1, hz2⟩ ↦
      eq_sub_of_add_eq' (macroAvgPhaseVel_add_eq_macroAvgTotalVel C hz1 hz2)
  refine ⟨((differentiableAt_const (1 : ℝ)).sub hdS0).congr_of_eventuallyEq hS_ev,
    (hdv_tot.sub hdv0).congr_of_eventuallyEq hv_ev, ?_⟩
  rw [hS_ev.deriv_eq, deriv_const_sub, TauCeti.PDE.spatialDiv_congr_nhds hv_ev,
    TauCeti.PDE.spatialDiv_sub hdv_tot hdv0, hdiv_tot t ht x hx]; linarith

private lemma spatialDiv_smul_single_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (fun z ↦ f z • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) y =
      partialDeriv 0 f y := by
  rw [spatialDiv_apply, Fin.sum_univ_two]
  rw [show (fun z ↦ (f z • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) = f from
      funext fun _ ↦ by simp,
    show (fun z ↦ (f z • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) = fun _ ↦ 0 from
      funext fun _ ↦ by simp, partialDeriv_const, add_zero]

/-- Non-vacuity witness for macroscopic saturation conservation on `centerSquarePoreCell` (`d = 2`,
porosity `3 / 4`, `R = 10`). -/
theorem macroSaturation_nonvacuity_witness :
    let C := centerSquarePoreCell
    let u₀ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun t x _ ↦ 1 / 2 + (1 / 4 : ℝ) * Real.sin (x 0 - t)
    let v₀ : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun _ _ _ ↦ EuclideanSpace.single 0 (1 : ℝ)
    IsMacroSaturationEq C 0 Set.univ Set.univ u₀ v₀ ∧
      IsIntegratedMassBalance C 10 Set.univ Set.univ u₀ v₀ ∧
      IsMacroSaturationEq C 1 Set.univ Set.univ u₀ v₀ ∧
      (∀ t x y, u₀ t x y ∈ Set.Icc 0 1) ∧
      (∀ t x, phaseSaturation C 0 (u₀ t x) = 1 / 2 + (1 / 4 : ℝ) * Real.sin (x 0 - t)) := by
  intro C u₀ v₀
  have hC := isAdmissiblePoreCell_centerSquarePoreCell; have hφ := porosity_ne_zero hC
  have hS0 : ∀ t x, phaseSaturation C 0 (u₀ t x) = 1 / 2 + (1 / 4 : ℝ) * Real.sin (x 0 - t) :=
    fun t x ↦ phaseSaturation_zero_const hC _
  have hv0_eq : ∀ t z, macroAvgPhaseVel C 0 (u₀ t z) (v₀ t z) =
      (1 / 2 + (1 / 4 : ℝ) * Real.sin (z 0 - t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    intro t z; rw [macroAvgPhaseVel_zero, show (fun y ↦ u₀ t z y • v₀ t z y) = fun _ ↦
        (1 / 2 + (1 / 4 : ℝ) * Real.sin (z 0 - t)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
      from rfl, setIntegral_const, ← PoreCell.porosity_def, smul_smul, inv_mul_cancel₀ hφ,
      one_smul]
  have htot_eq : ∀ t z,
      macroAvgTotalVel C (v₀ t z) = EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    intro t z; rw [macroAvgTotalVel_def, show (fun y ↦ v₀ t z y) =
        fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from rfl,
      setIntegral_const, ← PoreCell.porosity_def, smul_smul, inv_mul_cancel₀ hφ, one_smul]
  have hsat0 : IsMacroSaturationEq C 0 Set.univ Set.univ u₀ v₀ := by
    rw [isMacroSaturationEq_iff]; intro t _ x _
    have hS0_der : HasDerivAt (fun s ↦ phaseSaturation C 0 (u₀ s x))
        (-(1 / 4 : ℝ) * Real.cos (x 0 - t)) t := by
      simp_rw [hS0]
      exact ((((hasDerivAt_const t (x 0)).sub (hasDerivAt_id t)).sin.const_mul
        (1 / 4 : ℝ)).const_add (1 / 2 : ℝ)).congr_deriv (by dsimp; ring)
    have hscal_x : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦
        1 / 2 + (1 / 4 : ℝ) * Real.sin (z 0 - t))
        (((1 / 4 : ℝ) * Real.cos (x 0 - t)) • EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) x := by
      have hx := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)).sub_const t
      simpa [smul_smul] using
        (((Real.hasDerivAt_sin (x 0 - t)).comp_hasFDerivAt x hx).const_mul (1 / 4 : ℝ)).const_add
          (1 / 2 : ℝ)
    have hv0_der := (hscal_x.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)))
    have hdiv_v0 : spatialDiv (fun z ↦ macroAvgPhaseVel C 0 (u₀ t z) (v₀ t z)) x =
        (1 / 4 : ℝ) * Real.cos (x 0 - t) := by
      simp_rw [hv0_eq, spatialDiv_smul_single_zero, partialDeriv_apply, hscal_x.fderiv]
      simp
    refine ⟨hS0_der.differentiableAt, ?_, ?_⟩
    · simp_rw [hv0_eq]; exact hv0_der.differentiableAt
    · rw [hS0_der.deriv, hdiv_v0]; ring
  have hmass : IsIntegratedMassBalance C 10 Set.univ Set.univ u₀ v₀ := by
    rw [isIntegratedMassBalance_iff_averaged hC]; intro t _ x _
    have h0 := (isMacroSaturationEq_iff C 0 Set.univ Set.univ u₀ v₀).mp hsat0 t trivial x trivial
    rw [show (fun z ↦ macroAvgTotalVel C (v₀ t z)) =
        fun _ ↦ EuclideanSpace.single (0 : Fin 2) (1 : ℝ) from funext (htot_eq t),
      h0.2.2, TauCeti.PDE.spatialDiv_const]
    exact ⟨differentiableAt_const _, by ring⟩
  have hsat1 := isMacroSaturationEq_one_of_zero hC hsat0 hmass
    (fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ integrableOn_const_pore hC.pore_subset _)
    (fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ by
      dsimp [u₀, v₀]; exact integrableOn_const_pore hC.pore_subset _)
    (fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ integrableOn_const_pore hC.pore_subset _)
  refine ⟨hsat0, hmass, hsat1, fun t x _ ↦ ?_, hS0⟩
  have hsin := Real.sin_mem_Icc (x 0 - t); dsimp [u₀]
  exact ⟨by linarith [hsin.1], by linarith [hsin.2]⟩

end MacroscopicEquations

/-! ### 3. Phase-Field Cell Problem, Boundary Gauss–Green, and Erratum Witnesses -/

section PhaseFieldCellProblem
variable {d : ℕ}

/-- Solution predicate for the stationary pore-scale phase-field cell problem. -/
def IsPhaseFieldCellSol (C : PoreCell d) (S ξ θ_eq S₁ : ℝ) (u₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  MeasureTheory.IsZPeriodic u₀ ∧ ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc
    d)) ∧
  (∀ y ∈ C.pore, 0 ≤ u₀ y ∧ u₀ y ≤ 1) ∧
  (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
    DifferentiableAt ℝ v₀ y ∧
    spatialDiv (fun z ↦ u₀ z • v₀ z) y =
      S * ξ * Δ u₀ y - S * ξ⁻¹ * doubleWellDeriv (u₀ y)) ∧
  (∀ y ∈ C.wall, DifferentiableAt ℝ u₀ y ∧
    TauCeti.Manifold.normalDeriv C.normal u₀ y =
      -Real.cos θ_eq * ξ⁻¹ * Real.sqrt (2 * doubleWell (u₀ y))) ∧
  ∫ y in C.pore, u₀ y = C.porosity * S₁

@[simp, grind =] theorem isPhaseFieldCellSol_iff (C : PoreCell d) (S ξ θ_eq S₁ : ℝ)
    (u₀ : EuclideanSpace ℝ (Fin d) → ℝ) (v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsPhaseFieldCellSol C S ξ θ_eq S₁ u₀ v₀ ↔
      MeasureTheory.IsZPeriodic u₀ ∧
      ContDiffOn ℝ 2 u₀ (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      (∀ y ∈ C.pore, 0 ≤ u₀ y ∧ u₀ y ≤ 1) ∧
      (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
        DifferentiableAt ℝ v₀ y ∧
        spatialDiv (fun z ↦ u₀ z • v₀ z) y =
          S * ξ * Δ u₀ y - S * ξ⁻¹ * doubleWellDeriv (u₀ y)) ∧
      (∀ y ∈ C.wall, DifferentiableAt ℝ u₀ y ∧
        TauCeti.Manifold.normalDeriv C.normal u₀ y =
          -Real.cos θ_eq * ξ⁻¹ * Real.sqrt (2 * doubleWell (u₀ y))) ∧
      ∫ y in C.pore, u₀ y = C.porosity * S₁ := Iff.rfl

/-- Under neutral contact angle $\theta_{\mathrm{eq}} = \pi / 2$, the wall boundary condition of
`IsPhaseFieldCellSol` reduces to the homogeneous Neumann condition $\partial_{\mathbf{n}} u_0 = 0$.
-/
theorem normalDeriv_eq_zero_of_isPhaseFieldCellSol_pi_div_two {C : PoreCell d}
    {S ξ S₁ : ℝ} {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    {v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hsol : IsPhaseFieldCellSol C S ξ (Real.pi / 2) S₁ u₀ v₀) :
    ∀ y ∈ C.wall, TauCeti.Manifold.normalDeriv C.normal u₀ y = 0 := fun y hy ↦ by
  simpa [Real.cos_pi_div_two] using (hsol.2.2.2.2.1 y hy).2

private lemma interior_unitCube_ae_eq_unitCube (d : ℕ) :
    interior (MeasureTheory.unitCubeIcc d) =ᵐ[MeasureTheory.volume] MeasureTheory.unitCubeIcc d :=
      by
  have hcube : MeasureTheory.unitCubeIcc d =
      euclideanBox 0 (WithLp.toLp 2 fun _ ↦ (1 : ℝ)) := by
    ext x; simp [mem_euclideanBox_iff, MeasureTheory.mem_unitCubeIcc_iff]
  have heq : interior (MeasureTheory.unitCubeIcc d) =
      {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Ioo (0 : ℝ) 1} := by
    rw [hcube, interior_euclideanBox]; rfl
  have hvol_int : MeasureTheory.volume (interior (MeasureTheory.unitCubeIcc d)) = 1 := by
    have hpre : interior (MeasureTheory.unitCubeIcc d) =
      (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm ⁻¹'
        (Set.univ.pi fun _ : Fin d ↦ Set.Ioo (0 : ℝ) 1) := by
      rw [heq]; ext x; simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_univ_pi]; rfl
    rw [hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).measure_preimage
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo).nullMeasurableSet, volume_pi_pi]; simp
  rw [ae_eq_set]
  exact ⟨by simp [Set.sdiff_eq_empty.mpr interior_subset], by
    rw [measure_sdiff interior_subset isOpen_interior.measurableSet.nullMeasurableSet
      (by rw [hvol_int]; exact ENNReal.one_ne_top), MeasureTheory.volume_unitCubeIcc,
        hvol_int]; simp⟩

private lemma continuous_laplacian_of_contDiff {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu : ContDiff ℝ 2 u) : Continuous (Δ u) := by
  rw [show Δ u = fun y ↦ ∑ i : Fin d, partialDeriv i (partialDeriv i u) y
    from funext fun _ ↦ laplacian_eq_sum_partialDeriv_of_contDiffAt hu.contDiffAt]
  exact continuous_finsetSum Finset.univ fun i _ ↦
    (ContDiff.partialDeriv (ContDiff.partialDeriv hu (m := 1) (by norm_num) i)
      (m := 0) (by norm_num) i).continuous

private lemma integrableOn_unitCube_of_continuous {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Continuous f) : IntegrableOn f (MeasureTheory.unitCubeIcc d) :=
  hf.continuousOn.integrableOn_compact (MeasureTheory.isCompact_unitCubeIcc d)

private lemma integral_unitCube_spatialDiv_eq_zero
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiff ℝ 1 F) (hFp : MeasureTheory.IsZPeriodic F) :
    ∫ y in MeasureTheory.unitCubeIcc d, spatialDiv F y = 0 := by
  have h0 := MeasureTheory.integral_unitCube_div_eq_zero hF hFp
  have hpt : (fun y ↦ ∑ k : Fin d, fderiv ℝ F y (EuclideanSpace.single k 1) k) =
      spatialDiv F := funext fun y ↦ by
    rw [spatialDiv_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← partialDeriv_apply,
      ← partialDeriv_proj k k (hF.differentiable one_ne_zero y)]
  rwa [hpt] at h0

/-- For any `C²` $\mathbb{Z}^d$-periodic scalar field `u₀`, $\int_{Y} \Delta u_0 \, dy = 0$ by the
periodic divergence theorem. -/
theorem integral_unitCube_laplacian_eq_zero {u₀ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hu_cd : ContDiff ℝ 2 u₀) (hu_per : MeasureTheory.IsZPeriodic u₀) :
    ∫ y in MeasureTheory.unitCubeIcc d, Δ u₀ y = 0 := by
  rw [show Δ u₀ = spatialDiv (spatialGrad u₀) from
    funext fun _ ↦ (spatialDiv_spatialGrad hu_cd.contDiffAt).symm]
  have hgrad_cd : ContDiff ℝ 1 (spatialGrad u₀) := by
    rw [show spatialGrad u₀ =
        ((InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap) ∘
          fderiv ℝ u₀ from funext fun y ↦ spatialGrad_eq_gradient u₀ y]
    exact ((InnerProductSpace.toDual ℝ
      (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.contDiff).comp
      (hu_cd.fderiv_right (by norm_num))
  have hgrad_per : MeasureTheory.IsZPeriodic (spatialGrad u₀) := fun x k ↦ by
    ext i; simp only [spatialGrad_apply, partialDeriv_apply,
      hu_per.fderiv x k]
  exact integral_unitCube_spatialDiv_eq_zero hgrad_cd hgrad_per

/-- Under global $\mathbb{Z}^d$-periodicity and `C²`/`C¹` regularity on the whole unit cube
(without internal solid boundaries), the periodic divergence theorem gives
$\int_{Y} P'(u_0) \, dy = 0$ from the stationary phase-field PDE. -/
theorem integral_unitCube_doubleWellDeriv_eq_zero {S ξ : ℝ} (hS : S ≠ 0) (hξ : ξ ≠ 0)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_cd : ContDiff ℝ 2 u₀) (hu_per : MeasureTheory.IsZPeriodic u₀)
    (hv_cd : ContDiff ℝ 1 v₀) (hv_per : MeasureTheory.IsZPeriodic v₀)
    (hpde : ∀ y ∈ interior (MeasureTheory.unitCubeIcc d),
      spatialDiv (fun z ↦ u₀ z • v₀ z) y =
        S * ξ * Δ u₀ y - S * ξ⁻¹ * doubleWellDeriv (u₀ y)) :
    ∫ y in MeasureTheory.unitCubeIcc d, doubleWellDeriv (u₀ y) = 0 := by
  have huv_cd : ContDiff ℝ 1 (fun z ↦ u₀ z • v₀ z) := (hu_cd.of_le (by norm_num)).smul hv_cd
  have hdiv_zero := integral_unitCube_spatialDiv_eq_zero huv_cd (hu_per.smul hv_per)
  have hΔ_zero : ∫ y in MeasureTheory.unitCubeIcc d, S * ξ * Δ u₀ y = 0 := by
    rw [integral_const_mul, integral_unitCube_laplacian_eq_zero hu_cd hu_per, mul_zero]
  have hp_int : IntegrableOn (fun y ↦ doubleWellDeriv (u₀ y)) (MeasureTheory.unitCubeIcc d) :=
    integrableOn_unitCube_of_continuous
      ((contDiff_doubleWellDeriv.of_le (by simp)).comp hu_cd).continuous
  have hΔ_int : IntegrableOn (fun y ↦ S * ξ * Δ u₀ y) (MeasureTheory.unitCubeIcc d) :=
    integrableOn_unitCube_of_continuous
      (continuous_const.mul (continuous_laplacian_of_contDiff hu_cd))
  have hpde_ae : (fun y ↦ spatialDiv (fun z ↦ u₀ z • v₀ z) y)
      =ᵐ[MeasureTheory.volume.restrict (MeasureTheory.unitCubeIcc d)]
      fun y ↦ S * ξ * Δ u₀ y - S * ξ⁻¹ * doubleWellDeriv (u₀ y) := by
    rw [← Measure.restrict_congr_set (interior_unitCube_ae_eq_unitCube d)]
    exact (ae_restrict_iff' isOpen_interior.measurableSet).mpr (Eventually.of_forall hpde)
  rw [integral_congr_ae hpde_ae, integral_sub hΔ_int (hp_int.const_mul _), hΔ_zero, zero_sub,
    integral_const_mul, neg_eq_zero, mul_eq_zero] at hdiv_zero
  exact hdiv_zero.resolve_left (mul_ne_zero hS (inv_ne_zero hξ))

/-- Constant pure phase-2 field `u₀ ≡ 0` solves the phase-field cell problem with saturation
`S₁ = 0` for any velocity field `v₀` differentiable on `C.pore ∩ interior (unitCubeIcc d)`. -/
theorem isPhaseFieldCellSol_const_zero (C : PoreCell d) (S ξ θ_eq : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv₀ : ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d), DifferentiableAt ℝ v₀ y) :
    IsPhaseFieldCellSol C S ξ θ_eq 0 (fun _ ↦ 0) v₀ := by
  rw [isPhaseFieldCellSol_iff]
  refine ⟨MeasureTheory.isZPeriodic_const 0, contDiffOn_const,
    fun _ _ ↦ ⟨le_rfl, zero_le_one⟩, fun y hy ↦ ⟨hv₀ y hy, ?_⟩,
    fun _ _ ↦ ⟨differentiableAt_const _, by simp [TauCeti.Manifold.normalDeriv_def]⟩, by simp⟩
  rw [show (fun z ↦ (0 : ℝ) • v₀ z) = 0 from funext fun _ ↦ zero_smul _ _,
    TauCeti.PDE.spatialDiv_zero, laplacian_const, Pi.zero_apply, doubleWellDeriv_zero]
  ring

/-- Constant pure phase-1 field `u₀ ≡ 1` solves the phase-field cell problem with saturation
`S₁ = 1` for any velocity field `v₀` that is differentiable and divergence-free on
`C.pore ∩ interior (unitCubeIcc d)`. -/
theorem isPhaseFieldCellSol_const_one (C : PoreCell d) (S ξ θ_eq : ℝ)
    {v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv₀_diff : ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d), DifferentiableAt ℝ v₀ y)
    (hv₀ : ∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d), spatialDiv v₀ y = 0) :
    IsPhaseFieldCellSol C S ξ θ_eq 1 (fun _ ↦ 1) v₀ := by
  rw [isPhaseFieldCellSol_iff]
  refine ⟨MeasureTheory.isZPeriodic_const 1, contDiffOn_const,
    fun _ _ ↦ ⟨zero_le_one, le_rfl⟩, fun y hy ↦ ⟨hv₀_diff y hy, ?_⟩,
    fun _ _ ↦ ⟨differentiableAt_const _, by simp [TauCeti.Manifold.normalDeriv_def]⟩,
    by rw [setIntegral_const, smul_eq_mul, mul_one, ← PoreCell.porosity_def, mul_one]⟩
  rw [show (fun z ↦ (1 : ℝ) • v₀ z) = v₀ from funext fun _ ↦ one_smul _ _, hv₀ y hy,
    laplacian_const, Pi.zero_apply, doubleWellDeriv_one]
  ring

/-- Non-vacuity witness for `IsPhaseFieldCellSol` on `centerSquarePoreCell` (`d = 2`) with a
nonconstant divergence-free shear flow `v₀` and non-neutral contact angle `π / 3`. -/
theorem isPhaseFieldCellSol_centerSquarePoreCell_one :
    IsPhaseFieldCellSol centerSquarePoreCell 1 1 (Real.pi / 3) 1 (fun _ ↦ 1)
      (fun y ↦ EuclideanSpace.single 0 (Real.sin (2 * Real.pi * y 1))) := by
  have hsin_fderiv : ∀ y : EuclideanSpace ℝ (Fin 2),
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (2 * Real.pi * z 1))
        ((Real.cos (2 * Real.pi * y 1) * (2 * Real.pi)) •
          EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) y := fun y ↦ by
    have hd := (Real.hasDerivAt_sin (2 * Real.pi * y 1)).comp_hasFDerivAt y
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := y)).const_mul (2 * Real.pi))
    exact hd.congr_fderiv (by ext w; simp [mul_assoc])
  have hv_eq : (fun z : EuclideanSpace ℝ (Fin 2) ↦
      EuclideanSpace.single (0 : Fin 2) (Real.sin (2 * Real.pi * z 1))) =
      fun z ↦ Real.sin (2 * Real.pi * z 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext z; ext i; fin_cases i <;> simp
  refine isPhaseFieldCellSol_const_one centerSquarePoreCell 1 1 (Real.pi / 3)
    (fun y _ ↦ ?_) (fun y _ ↦ ?_)
  · rw [hv_eq]
    exact (hsin_fderiv y).differentiableAt.smul_const _
  · rw [hv_eq, spatialDiv_smul_single_zero, partialDeriv_apply, (hsin_fderiv y).fderiv]
    simp

/-- **Sign discrepancy in leading-order phase-field equation**: whenever `0 < S`, `0 < ξ`, and
`doubleWellDeriv (u₀ y) ≠ 0`, `-S * ξ * Δ u₀ + div (u₀ v₀) = S * ξ⁻¹ * P'(u₀)` contradicts
`div (u₀ v₀) = S * ξ * Δ u₀ - S * ξ⁻¹ * P'(u₀)`. -/
theorem literalEq22_ne_cellPhaseField {S ξ : ℝ} (hS : 0 < S) (hξ : 0 < ξ)
    {u₀ : EuclideanSpace ℝ (Fin d) → ℝ} {v₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {y : EuclideanSpace ℝ (Fin d)} (hP : doubleWellDeriv (u₀ y) ≠ 0) :
    ¬ (-S * ξ * Δ u₀ y + spatialDiv (fun z ↦ u₀ z • v₀ z) y =
        S * ξ⁻¹ * doubleWellDeriv (u₀ y) ∧
      spatialDiv (fun z ↦ u₀ z • v₀ z) y =
        S * ξ * Δ u₀ y - S * ξ⁻¹ * doubleWellDeriv (u₀ y)) := by
  rintro ⟨h22, h38⟩
  have hzero : (2 : ℝ) * S * ξ⁻¹ * doubleWellDeriv (u₀ y) = 0 := by linarith
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hS.ne') (inv_ne_zero hξ.ne')) hP
    hzero

/-- Concrete smooth witness at `u₀ ≡ 1/4`, `S = 1`, `ξ = 1` (`P'(1/4) = 3/2 ≠ 0`) with both
`v₀ = 0` and `v₁(y) = -6 y₀ e₀`. -/
theorem literalEq22_ne_cellPhaseField_witness :
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 4
    let v₁ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun y ↦ EuclideanSpace.single 0 (-6 * y 0)
    (∀ y, doubleWellDeriv (u₀ y) = 3 / 2 ∧
      ¬ (-(1 : ℝ) * 1 * Δ u₀ y + spatialDiv (fun z ↦ u₀ z • (0 : _)) y =
          1 * 1⁻¹ * doubleWellDeriv (u₀ y) ∧
        spatialDiv (fun z ↦ u₀ z • (0 : _)) y =
          1 * 1 * Δ u₀ y - 1 * 1⁻¹ * doubleWellDeriv (u₀ y))) ∧
    (∀ y, spatialDiv (fun z ↦ u₀ z • v₁ z) y =
        1 * 1 * Δ u₀ y - 1 * 1⁻¹ * doubleWellDeriv (u₀ y) ∧
      -(1 : ℝ) * 1 * Δ u₀ y + spatialDiv (fun z ↦ u₀ z • v₁ z) y ≠
        1 * 1⁻¹ * doubleWellDeriv (u₀ y)) := by
  intro u₀ v₁
  have hP : ∀ y, doubleWellDeriv (u₀ y) = 3 / 2 := fun _ ↦ by
    rw [doubleWellDeriv_def]; norm_num [u₀]
  refine ⟨fun y ↦ ⟨hP y, literalEq22_ne_cellPhaseField zero_lt_one zero_lt_one
    (by rw [hP y]; norm_num)⟩, fun y ↦ ?_⟩
  have hsmul : (fun z : EuclideanSpace ℝ (Fin 2) ↦ u₀ z • v₁ z) =
      fun z ↦ (-(3 / 2 : ℝ) * z 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
    funext z; ext i; fin_cases i <;> simp [u₀, v₁]; ring
  have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := y)).const_mul
    (-(3 / 2 : ℝ))
  have hdiv : spatialDiv (fun z ↦ u₀ z • v₁ z) y = -(3 / 2 : ℝ) := by
    rw [hsmul, spatialDiv_smul_single_zero, partialDeriv_apply,
      show (fun z : EuclideanSpace ℝ (Fin 2) ↦ -(3 / 2 : ℝ) * z 0) =
        fun z ↦ -(3 / 2 : ℝ) * (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) z from rfl,
      hd.fderiv]; simp
  rw [hdiv, congrFun (laplacian_const (c := (1 / 4 : ℝ))) y, hP y]; constructor <;> norm_num

/-- **Omitted-porosity counterexample**: on `centerSquarePoreCell` (`porosity = 3 / 4 ≠ 1`) with
`u₀ ≡ 1` and `S₁ = 1`, `u₀` solves `IsPhaseFieldCellSol` with saturation `1` and pore integral
`3 / 4 = φ * S₁`, refuting `∫_P u₀ = S₁`. -/
theorem eq48_missing_porosity_counterexample :
    IsAdmissiblePoreCell centerSquarePoreCell ∧
    IsPhaseFieldCellSol centerSquarePoreCell 1 1 0 1 (fun _ ↦ 1) 0 ∧
    phaseSaturation centerSquarePoreCell 0 (fun _ ↦ 1) = 1 ∧
    ∫ _ in centerSquarePoreCell.pore, (1 : ℝ) = centerSquarePoreCell.porosity * 1 ∧
    ∫ _ in centerSquarePoreCell.pore, (1 : ℝ) ≠ 1 := by
  have hint : ∫ _ in centerSquarePoreCell.pore, (1 : ℝ) = 3 / 4 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, ← PoreCell.porosity_def,
      porosity_centerSquarePoreCell]
  refine ⟨isAdmissiblePoreCell_centerSquarePoreCell,
    isPhaseFieldCellSol_const_one centerSquarePoreCell 1 1 0
      (fun _ _ ↦ differentiableAt_const 0) (fun _ _ ↦ TauCeti.PDE.spatialDiv_zero _),
    phaseSaturation_zero_const isAdmissiblePoreCell_centerSquarePoreCell 1,
    by rw [hint, porosity_centerSquarePoreCell, mul_one], by rw [hint]; norm_num⟩

private lemma unitCube1_quad_props (a b c : ℝ) :
    let f : EuclideanSpace ℝ (Fin 1) → ℝ := fun z ↦ a + b * z 0 + c * (z 0) ^ 2
    ContDiff ℝ ∞ f ∧ (∀ y, Δ f y = 2 * c) ∧
    TauCeti.Manifold.normalDeriv (fun _ ↦ EuclideanSpace.single 0 (-1)) f 0 = -b ∧
    TauCeti.Manifold.normalDeriv (fun _ ↦ EuclideanSpace.single 0 1) f
      (EuclideanSpace.single 0 1) = b + 2 * c ∧
    (∀ K : ℝ, ∫ y in MeasureTheory.unitCubeIcc 1, K * Δ f y = 2 * K * c) := by
  intro f
  have hproj : ContDiff ℝ ∞ (fun z : EuclideanSpace ℝ (Fin 1) ↦ z 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).contDiff
  have hcd : ContDiff ℝ ∞ f :=
    (contDiff_const.add (contDiff_const.mul hproj)).add (contDiff_const.mul (hproj.pow 2))
  have hpd_gen : ∀ a' b' c' (y : EuclideanSpace ℝ (Fin 1)),
      partialDeriv 0 (fun z ↦ a' + b' * z 0 + c' * (z 0) ^ 2) y =
        b' + 2 * c' * y 0 := fun a' b' c' y ↦ by
    have hfd := (((hasDerivAt_const (y 0) a').add ((hasDerivAt_id' (y 0)).const_mul b')).add
      ((hasDerivAt_pow 2 (y 0)).const_mul c')).comp_hasFDerivAt y
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt (x := y))
    rw [partialDeriv_apply, show (fun z : EuclideanSpace ℝ (Fin 1) ↦
        a' + b' * z 0 + c' * (z 0) ^ 2) =
      (((fun x ↦ a') + fun y ↦ b' * y) + fun y ↦ c' * y ^ 2) ∘
        ⇑(EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)) from rfl, hfd.fderiv]
    simp; ring
  have hpd0 : partialDeriv 0 f = fun z ↦ b + (2 * c) * z 0 + 0 * (z 0) ^ 2 :=
    funext fun z ↦ by dsimp [f]; rw [hpd_gen]; ring
  have hΔ : ∀ y, Δ f y = 2 * c := fun y ↦ by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hcd.contDiffAt.of_le (by simp)),
      Fin.sum_univ_one, hpd0, hpd_gen]; ring
  refine ⟨hcd, hΔ,
    by rw [TauCeti.Manifold.normalDeriv_eq_inner_gradient, ← spatialGrad_eq_gradient,
      EuclideanSpace.inner_single_right]; simp [hpd0],
    by rw [TauCeti.Manifold.normalDeriv_eq_inner_gradient, ← spatialGrad_eq_gradient,
      EuclideanSpace.inner_single_right]; simp [hpd0],
    fun K ↦ ?_⟩
  simp_rw [hΔ]; rw [setIntegral_const, smul_eq_mul, MeasureTheory.measureReal_def,
    MeasureTheory.volume_unitCubeIcc, ENNReal.toReal_one]; ring

/-- **Boundary-flux witness on `unitCubeIcc 1`**: `u₀(y) = y₀ (1 - y₀)` has `Δ u₀ = -2`, nonzero
boundary fluxes `TauCeti.Manifold.normalDeriv = -1 ≠ 0` at `{0, 1}`, and integral `2 * S * ξ`. -/
theorem eq29_nonneutral_boundary_flux_witness :
    let u₀ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ y 0 * (1 - y 0)
    ContDiff ℝ ∞ u₀ ∧ (∀ y, Δ u₀ y = -2) ∧
    TauCeti.Manifold.normalDeriv (fun _ ↦ EuclideanSpace.single 0 (-1)) u₀ 0 = -1 ∧
    TauCeti.Manifold.normalDeriv (fun _ ↦ EuclideanSpace.single 0 1) u₀
      (EuclideanSpace.single 0 1) = -1 ∧
    (∀ S ξ : ℝ, ∫ y in MeasureTheory.unitCubeIcc 1, -(S * ξ) * Δ u₀ y = 2 * S * ξ) := by
  intro u₀
  have hu_eq : u₀ = fun z : EuclideanSpace ℝ (Fin 1) ↦ 0 + 1 * z 0 + (-1) * (z 0) ^ 2 :=
    funext fun z ↦ by dsimp [u₀]; ring
  obtain ⟨hcd, hΔ, hn0, hn1, hint⟩ := unitCube1_quad_props 0 1 (-1)
  rw [← hu_eq] at hcd hΔ hn0 hn1 hint
  exact ⟨hcd, fun y ↦ by rw [hΔ y]; ring, hn0, by rw [hn1]; ring, fun S ξ ↦ by rw [hint]; ring⟩

/-- **Non-neutral contact-angle witness (`θ_eq = 0`)**: on `unitCubeIcc 1`,
`u₁(y) = 1 / 4 + 3 / 4 * y₀ (1 - y₀)` takes values in `[0, 1]`, satisfies the exact contact-angle
Neumann condition $\partial_{\mathbf{n}} u_1 = -\cos(0)\,\xi^{-1}\sqrt{2 P(u_1)}$ with `ξ = 1`
at both faces `0` and `e₀`, yet has $\int_{[0, 1]} (-S \xi \Delta u_1) = 3 S / 2 \ne 0$. -/
theorem eq29_contactAngle_zero_boundary_flux_witness :
    let u₁ : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ 1 / 4 + (3 / 4 : ℝ) * (y 0 * (1 - y 0))
    (∀ y ∈ MeasureTheory.unitCubeIcc 1, u₁ y ∈ Set.Icc 0 1) ∧
    TauCeti.Manifold.normalDeriv (fun _ ↦ EuclideanSpace.single 0 (-1)) u₁ 0 =
      -Real.cos 0 * (1 : ℝ)⁻¹ * Real.sqrt (2 * doubleWell (u₁ 0)) ∧
    TauCeti.Manifold.normalDeriv (fun _ ↦ EuclideanSpace.single 0 1) u₁
        (EuclideanSpace.single 0 1) =
      -Real.cos 0 * (1 : ℝ)⁻¹ * Real.sqrt (2 * doubleWell (u₁ (EuclideanSpace.single 0 1))) ∧
    (∀ S : ℝ, ∫ y in MeasureTheory.unitCubeIcc 1, -(S * 1) * Δ u₁ y = (3 / 2 : ℝ) * S) := by
  intro u₁
  have hu_eq : u₁ = fun z : EuclideanSpace ℝ (Fin 1) ↦
      (1 / 4 : ℝ) + (3 / 4 : ℝ) * z 0 + (-(3 / 4 : ℝ)) * (z 0) ^ 2 :=
    funext fun z ↦ by dsimp [u₁]; ring
  obtain ⟨_, _, hn0, hn1, hint⟩ := unitCube1_quad_props (1 / 4) (3 / 4) (-(3 / 4))
  rw [← hu_eq] at hn0 hn1 hint
  have hsqrt : Real.sqrt (2 * doubleWell (1 / 4 : ℝ)) = 3 / 4 := by
    rw [sqrt_two_mul_doubleWell_eq ⟨by norm_num, by norm_num⟩]; norm_num
  refine ⟨fun y hy ↦ ?_,
    by rw [show u₁ 0 = 1 / 4 by simp [u₁], hsqrt, Real.cos_zero, hn0]; norm_num,
    by rw [show u₁ (EuclideanSpace.single 0 1) = 1 / 4 by simp [u₁], hsqrt, Real.cos_zero, hn1]
       norm_num, fun S ↦ by rw [hint]; ring⟩
  have hy0 := (MeasureTheory.mem_unitCubeIcc_iff.mp hy) 0
  have hq_nn : 0 ≤ y 0 * (1 - y 0) := mul_nonneg hy0.1 (sub_nonneg.mpr hy0.2)
  have hq_le : y 0 * (1 - y 0) ≤ 1 / 4 := by nlinarith [sq_nonneg (y 0 - 1 / 2)]
  exact ⟨by dsimp [u₁]; linarith, by dsimp [u₁]; linarith⟩

end PhaseFieldCellProblem

/-! ### 4. Conservative Allen–Cahn Evolution and Mass Conservation -/

section ConservativeAllenCahn
variable {d : ℕ}

/-- Repaired artificial-time conservative Allen–Cahn cell PDE on $\mathcal{P} \cap \mathrm{int}(Y)$
with phase-field bounds $u \in [0, 1]$ on $\mathcal{P}$ and contact-angle boundary condition
$\partial_{\mathbf{n}} u = -\cos(\theta_{\mathrm{eq}})\,\xi^{-1}\sqrt{2 P(u)}$ on $\Gamma$. -/
def IsConservativeAllenCahnPDE (C : PoreCell d) (S ξ thetaEq S₁ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ τ : ℝ, MeasureTheory.IsZPeriodic (u τ) ∧
    ContDiffOn ℝ 2 (u τ) (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
    (∀ y ∈ C.pore, 0 ≤ u τ y ∧ u τ y ≤ 1) ∧
    (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
      DifferentiableAt ℝ (v τ) y ∧
      DifferentiableAt ℝ (fun r ↦ u r y) τ ∧
      deriv (fun r ↦ u r y) τ + spatialDiv (fun z ↦ u τ z • v τ z) y =
        S * ξ * Δ (u τ) y - S * ξ⁻¹ * doubleWellDeriv (u τ y) +
          (S * ξ⁻¹ / C.porosity) * (∫ z in C.pore, doubleWellDeriv (u τ z)) -
          interfaceIndicator ξ (u τ y) * (C.porosity⁻¹ * (∫ z in C.pore, u τ z) - S₁)) ∧
    (∀ y ∈ C.wall, DifferentiableAt ℝ (u τ) y ∧
      TauCeti.Manifold.normalDeriv C.normal (u τ) y =
        -Real.cos thetaEq * ξ⁻¹ * Real.sqrt (2 * doubleWell (u τ y)))

@[simp, grind =] theorem isConservativeAllenCahnPDE_iff (C : PoreCell d) (S ξ thetaEq S₁ : ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) :
    IsConservativeAllenCahnPDE C S ξ thetaEq S₁ u v ↔ ∀ τ : ℝ, MeasureTheory.IsZPeriodic (u τ) ∧
      ContDiffOn ℝ 2 (u τ) (C.pore ∩ interior (MeasureTheory.unitCubeIcc d)) ∧
      (∀ y ∈ C.pore, 0 ≤ u τ y ∧ u τ y ≤ 1) ∧
      (∀ y ∈ C.pore ∩ interior (MeasureTheory.unitCubeIcc d),
        DifferentiableAt ℝ (v τ) y ∧
        DifferentiableAt ℝ (fun r ↦ u r y) τ ∧
        deriv (fun r ↦ u r y) τ + spatialDiv (fun z ↦ u τ z • v τ z) y =
          S * ξ * Δ (u τ) y - S * ξ⁻¹ * doubleWellDeriv (u τ y) +
            (S * ξ⁻¹ / C.porosity) * (∫ z in C.pore, doubleWellDeriv (u τ z)) -
            interfaceIndicator ξ (u τ y) * (C.porosity⁻¹ * (∫ z in C.pore, u τ z) - S₁)) ∧
      (∀ y ∈ C.wall, DifferentiableAt ℝ (u τ) y ∧
        TauCeti.Manifold.normalDeriv C.normal (u τ) y =
          -Real.cos thetaEq * ξ⁻¹ * Real.sqrt (2 * doubleWell (u τ y))) :=
  Iff.rfl

private lemma volume_ne_top_of_porosity_ne_zero {C : PoreCell d} (hporo : C.porosity ≠ 0) :
    MeasureTheory.volume C.pore ≠ ⊤ := fun htop ↦ hporo <| by
  rw [PoreCell.porosity_def, MeasureTheory.measureReal_def, htop, ENNReal.toReal_top]

/-- Exact cancellation of the conservative Allen–Cahn potential source term and its pore-averaged
Lagrange multiplier when `C.porosity ≠ 0`. -/
theorem conservativeAllenCahn_potential_cancellation {C : PoreCell d} (hporo : C.porosity ≠ 0)
    (S ξ : ℝ) {u : EuclideanSpace ℝ (Fin d) → ℝ}
    (hp_int : IntegrableOn (fun y ↦ doubleWellDeriv (u y)) C.pore) :
    ∫ y in C.pore, (-(S * ξ⁻¹) * doubleWellDeriv (u y) +
      (S * ξ⁻¹ / C.porosity) * ∫ z in C.pore, doubleWellDeriv (u z)) = 0 := by
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin d) ↦
      (S * ξ⁻¹ / C.porosity) * ∫ z in C.pore, doubleWellDeriv (u z)) C.pore :=
    integrableOn_const (volume_ne_top_of_porosity_ne_zero hporo)
  rw [integral_add (hp_int.const_mul _) hconst, integral_const_mul, setIntegral_const, smul_eq_mul,
    ← PoreCell.porosity_def]
  field_simp; ring

private lemma pore_inter_interior_ae_eq_pore {C : PoreCell d}
    (hsub : C.pore ⊆ MeasureTheory.unitCubeIcc d) :
    C.pore ∩ interior (MeasureTheory.unitCubeIcc d) =ᵐ[MeasureTheory.volume] C.pore := by
  have h1 : (interior (MeasureTheory.unitCubeIcc d) ∩ C.pore : Set (EuclideanSpace ℝ (Fin d)))
      =ᵐ[MeasureTheory.volume] MeasureTheory.unitCubeIcc d ∩ C.pore :=
    (interior_unitCube_ae_eq_unitCube d).inter .rfl
  rwa [Set.inter_comm (interior (MeasureTheory.unitCubeIcc d)),
    Set.inter_eq_right.mpr hsub] at h1

/-- **Mass-evolution ODE for the conservative Allen–Cahn equation**: when the spatial divergence and
Laplacian terms integrate to `0` over `C.pore`, the time derivative of total phase mass
$\int_{\mathcal{P}} u \, dy$ equals
$-(\int_{\mathcal{P}} \delta_\xi(u) \, dy)(\varphi^{-1} \int_{\mathcal{P}} u \, dy - S^{(1)})$. -/
theorem conservativeAllenCahn_mass_ode {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {S ξ thetaEq S₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hpde : IsConservativeAllenCahnPDE C S ξ thetaEq S₁ u v) (s : ℝ)
    (hdt_int : deriv (fun τ ↦ ∫ y in C.pore, u τ y) s = ∫ y in C.pore, deriv (fun r ↦ u r y) s)
    (hdiv_int : IntegrableOn
      (fun y ↦ S * ξ * Δ (u s) y - spatialDiv (fun z ↦ u s z • v s z) y) C.pore)
    (hdiv_zero : ∫ y in C.pore,
      (S * ξ * Δ (u s) y - spatialDiv (fun z ↦ u s z • v s z) y) = 0)
    (hp_int : IntegrableOn (fun y ↦ doubleWellDeriv (u s y)) C.pore)
    (hind_int : IntegrableOn (fun y ↦ interfaceIndicator ξ (u s y)) C.pore) :
    deriv (fun τ ↦ ∫ y in C.pore, u τ y) s =
      -(∫ y in C.pore, interfaceIndicator ξ (u s y)) *
        (C.porosity⁻¹ * (∫ y in C.pore, u s y) - S₁) := by
  have hpot_int : IntegrableOn (fun y ↦ -(S * ξ⁻¹) * doubleWellDeriv (u s y) +
      (S * ξ⁻¹ / C.porosity) * ∫ z in C.pore, doubleWellDeriv (u s z)) C.pore :=
    (hp_int.const_mul _).add (integrableOn_const_pore hC.pore_subset _)
  have hpen_int : IntegrableOn (fun y ↦
      interfaceIndicator ξ (u s y) * (C.porosity⁻¹ * (∫ z in C.pore, u s z) - S₁)) C.pore :=
    hind_int.mul_const _
  have hdiv_pot_int : IntegrableOn (fun y ↦
      (S * ξ * Δ (u s) y - spatialDiv (fun z ↦ u s z • v s z) y) +
        (-(S * ξ⁻¹) * doubleWellDeriv (u s y) +
          (S * ξ⁻¹ / C.porosity) * ∫ z in C.pore, doubleWellDeriv (u s z))) C.pore :=
    hdiv_int.add hpot_int
  have hsub_ae : (fun y ↦ deriv (fun r ↦ u r y) s)
      =ᵐ[MeasureTheory.volume.restrict (C.pore ∩ interior (MeasureTheory.unitCubeIcc d))]
      fun y ↦ (S * ξ * Δ (u s) y - spatialDiv (fun z ↦ u s z • v s z) y) +
        (-(S * ξ⁻¹) * doubleWellDeriv (u s y) +
          (S * ξ⁻¹ / C.porosity) * ∫ z in C.pore, doubleWellDeriv (u s z)) -
        interfaceIndicator ξ (u s y) * (C.porosity⁻¹ * (∫ z in C.pore, u s z) - S₁) := by
    refine (ae_restrict_iff' (hC.measurableSet_pore.inter isOpen_interior.measurableSet)).mpr ?_
    filter_upwards with y hy; linarith [((hpde s).2.2.2.1 y hy).2.2]
  have hdt_ae := hsub_ae.filter_mono
    (le_of_eq (congrArg ae
      (Measure.restrict_congr_set (pore_inter_interior_ae_eq_pore hC.pore_subset).symm)))
  rw [hdt_int, integral_congr_ae hdt_ae, integral_sub hdiv_pot_int hpen_int,
    integral_add hdiv_int hpot_int, hdiv_zero,
    conservativeAllenCahn_potential_cancellation (porosity_ne_zero hC) S ξ hp_int,
    add_zero, zero_sub, integral_mul_const, neg_mul]

/-- **Exact mass conservation** at the target saturation: if
`C.porosity⁻¹ * (∫ y in C.pore, u s y) = S₁`, the mass rate of change vanishes identically. -/
theorem conservativeAllenCahn_mass_conserved {C : PoreCell d} (hC : IsAdmissiblePoreCell C)
    {S ξ thetaEq S₁ : ℝ} {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hpde : IsConservativeAllenCahnPDE C S ξ thetaEq S₁ u v) {s : ℝ}
    (hdt_int : deriv (fun τ ↦ ∫ y in C.pore, u τ y) s = ∫ y in C.pore, deriv (fun r ↦ u r y) s)
    (hdiv_int : IntegrableOn
      (fun y ↦ S * ξ * Δ (u s) y - spatialDiv (fun z ↦ u s z • v s z) y) C.pore)
    (hdiv_zero : ∫ y in C.pore,
      (S * ξ * Δ (u s) y - spatialDiv (fun z ↦ u s z • v s z) y) = 0)
    (hp_int : IntegrableOn (fun y ↦ doubleWellDeriv (u s y)) C.pore)
    (hind_int : IntegrableOn (fun y ↦ interfaceIndicator ξ (u s y)) C.pore)
    (hsat : C.porosity⁻¹ * (∫ y in C.pore, u s y) = S₁) :
    deriv (fun τ ↦ ∫ y in C.pore, u τ y) s = 0 := by
  rw [conservativeAllenCahn_mass_ode hC hpde s hdt_int hdiv_int hdiv_zero hp_int hind_int,
    hsat, sub_self, mul_zero]

/-- On the full periodic unit cube (`pore = unitCubeIcc d`, `solid = ∅`, `wall = ∅`), spacetime `C¹`
and spatial `C²` regularity plus `IsZPeriodic` automatically discharge both the time-derivative
interchange and the divergence integral vanishing in `conservativeAllenCahn_mass_ode`. -/
theorem conservativeAllenCahn_periodicCube_mass_ode (d : ℕ) {S ξ thetaEq S₁ : ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {v : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu_st : ContDiff ℝ 1 (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2))
    (hu_sp : ∀ τ : ℝ, ContDiff ℝ 2 (u τ)) (hv_sp : ∀ τ : ℝ, ContDiff ℝ 1 (v τ))
    (hv_per : ∀ τ : ℝ, MeasureTheory.IsZPeriodic (v τ))
    (hpde : IsConservativeAllenCahnPDE ⟨MeasureTheory.unitCubeIcc d, ∅, ∅, 0⟩ S ξ thetaEq S₁ u v)
    (s : ℝ) :
    deriv (fun τ ↦ ∫ y in MeasureTheory.unitCubeIcc d, u τ y) s =
      -(∫ y in MeasureTheory.unitCubeIcc d, interfaceIndicator ξ (u s y)) *
        ((∫ y in MeasureTheory.unitCubeIcc d, u s y) - S₁) := by
  let C : PoreCell d := ⟨MeasureTheory.unitCubeIcc d, ∅, ∅, 0⟩
  have hporo : C.porosity = 1 := by
    rw [PoreCell.porosity_def, MeasureTheory.measureReal_def, MeasureTheory.volume_unitCubeIcc,
      ENNReal.toReal_one]
  have hC : IsAdmissiblePoreCell C := by
    rw [isAdmissiblePoreCell_iff]
    refine ⟨Subset.rfl, Set.empty_subset _,
      by simpa only [C, Set.inter_eq_right.mpr interior_subset] using isOpen_interior,
      MeasureTheory.measurableSet_unitCubeIcc d, by rw [hporo]; norm_num,
      Set.disjoint_iff.mpr fun _ h ↦ h.2.elim, Set.union_empty _, by simp [C],
      fun _ hy ↦ False.elim hy⟩
  let g : ℝ → ℝ := fun t ↦ ∫ y in MeasureTheory.unitCubeIcc d, deriv (fun r ↦ u r y) t
  have hg_cont : Continuous g := by
    have hγ : ∀ (t : ℝ) (y : EuclideanSpace ℝ (Fin d)),
        HasDerivAt (fun r : ℝ ↦ (r, y)) (1, 0) t := fun t y ↦
      HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t y)
    have hdeq : ∀ t y, deriv (fun r ↦ u r y) t =
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2) (t, y) (1, 0) :=
      fun t y ↦ by
        simpa only [Function.comp_def] using
          ((hu_st.differentiable one_ne_zero (t, y)).hasFDerivAt.comp_hasDerivAt t (hγ t y)).deriv
    rw [show g = fun t ↦ ∫ y in MeasureTheory.unitCubeIcc d,
        fderiv ℝ (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ u p.1 p.2) (t, y) (1, 0) from
      funext fun t ↦ by simp only [g, hdeq]]
    exact _root_.continuous_parametric_integral_of_continuous
      ((hu_st.continuous_fderiv one_ne_zero).clm_apply (continuous_const (y := (1, 0))))
      (MeasureTheory.isCompact_unitCubeIcc d)
  have hdt_int : deriv (fun τ ↦ ∫ y in MeasureTheory.unitCubeIcc d, u τ y) s = g s := by
    rw [show (fun τ ↦ ∫ y in MeasureTheory.unitCubeIcc d, u τ y) =
        fun τ ↦ (∫ y in MeasureTheory.unitCubeIcc d, u 0 y) + ∫ t in (0 : ℝ)..τ, g t from
      funext fun τ ↦ by
        linarith [MeasureTheory.intervalIntegral_integral_unitCube_deriv_eq_sub hu_st 0 τ]]
    exact ((intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 s)
      hg_cont.aestronglyMeasurable.stronglyMeasurableAtFilter
      hg_cont.continuousAt).const_add _).deriv
  have huv_cd : ContDiff ℝ 1 (fun z ↦ u s z • v s z) :=
    ((hu_sp s).of_le (by norm_num)).smul (hv_sp s)
  have hΔ_int : IntegrableOn (fun y ↦ S * ξ * Δ (u s) y) (MeasureTheory.unitCubeIcc d) :=
    integrableOn_unitCube_of_continuous
      (continuous_const.mul (continuous_laplacian_of_contDiff (hu_sp s)))
  have hadv_int : IntegrableOn (fun y ↦ spatialDiv (fun z ↦ u s z • v s z) y)
      (MeasureTheory.unitCubeIcc d) := by
    refine integrableOn_unitCube_of_continuous ?_
    rw [show (fun y ↦ spatialDiv (fun z ↦ u s z • v s z) y) =
        fun y ↦ ∑ i : Fin d, partialDeriv i (fun z ↦ (u s z • v s z) i) y from rfl]
    exact continuous_finsetSum Finset.univ fun i _ ↦
      (ContDiff.partialDeriv ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp huv_cd) (m := 0)
        (by norm_num) i).continuous
  have hdiv_zero : ∫ y in C.pore,
      (S * ξ * Δ (u s) y - spatialDiv (fun z ↦ u s z • v s z) y) = 0 := by
    change ∫ y in MeasureTheory.unitCubeIcc d, _ = 0
    rw [integral_sub hΔ_int hadv_int, integral_const_mul,
      integral_unitCube_laplacian_eq_zero (hu_sp s) (hpde s).1, mul_zero,
      integral_unitCube_spatialDiv_eq_zero huv_cd ((hpde s).1.smul (hv_per s)), sub_zero]
  have hp_int : IntegrableOn (fun y ↦ doubleWellDeriv (u s y)) C.pore :=
    integrableOn_unitCube_of_continuous
      ((contDiff_doubleWellDeriv.of_le (by simp)).comp (hu_sp s)).continuous
  have hind_int : IntegrableOn (fun y ↦ interfaceIndicator ξ (u s y)) C.pore := by
    refine integrableOn_unitCube_of_continuous ?_
    simp_rw [interfaceIndicator_def]
    exact (continuous_const.mul (hu_sp s).continuous).mul
      (continuous_const.sub (hu_sp s).continuous)
  simpa [C, hporo] using
    conservativeAllenCahn_mass_ode hC hpde s hdt_int (hΔ_int.sub hadv_int) hdiv_zero hp_int hind_int

/-- Non-vacuity witness for `IsConservativeAllenCahnPDE` on `centerSquarePoreCell` (`d = 2`,
porosity `3 / 4`, neutral contact angle `π / 2`): steady state `u ≡ 1 / 2` with `S₁ = 1 / 2`,
`v = 0` solves the PDE and contact-angle wall BC. -/
theorem isConservativeAllenCahnPDE_centerSquarePoreCell_witness :
    let u : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ := fun _ _ ↦ 1 / 2
    IsConservativeAllenCahnPDE centerSquarePoreCell 1 1 (Real.pi / 2) (1 / 2) u 0 ∧
      deriv (fun τ ↦ ∫ y in centerSquarePoreCell.pore, u τ y) 0 = 0 := by
  intro u
  have hint : ∀ τ, ∫ z in centerSquarePoreCell.pore, u τ z = (3 / 4 : ℝ) * (1 / 2 : ℝ) :=
    fun _ ↦ by
      rw [setIntegral_const, smul_eq_mul, ← PoreCell.porosity_def, porosity_centerSquarePoreCell]
  refine ⟨fun τ ↦ ⟨MeasureTheory.isZPeriodic_const _, contDiffOn_const,
      fun _ _ ↦ ⟨by norm_num, by norm_num⟩, fun y _ ↦ ?_,
      fun _ _ ↦ ⟨differentiableAt_const _,
        by simp [u, TauCeti.Manifold.normalDeriv_def, Real.cos_pi_div_two]⟩⟩,
    by simp_rw [hint]; simp⟩
  refine ⟨differentiableAt_const 0, differentiableAt_const _, ?_⟩
  have hdiv : spatialDiv (fun z ↦
      u τ z • (0 : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) τ z) y = 0 := by
    rw [show (fun z ↦ u τ z • (0 : ℝ → EuclideanSpace ℝ (Fin 2) →
        EuclideanSpace ℝ (Fin 2)) τ z) = 0 from funext fun _ ↦ smul_zero _,
      TauCeti.PDE.spatialDiv_zero]
  have hu_fun : ∀ s, u s = fun _ ↦ (1 / 2 : ℝ) := fun _ ↦ rfl
  rw [hdiv]
  simp_rw [hu_fun, deriv_const', zero_add, laplacian_const, Pi.zero_apply, mul_zero,
    doubleWellDeriv_half, setIntegral_const, smul_eq_mul, ← PoreCell.porosity_def,
    porosity_centerSquarePoreCell]
  norm_num

/-- **Omitted-porosity-inverse counterexample**: at `u ≡ 1 / 2` and target saturation `S₁ = 1 / 2`
on `centerSquarePoreCell` (`porosity = 3 / 4`), the saturation already matches `S₁`, yet the
penalty `-\delta(u) (\int_{\mathcal{P}} u - S₁)` omitting `\varphi^{-1}` equals `1 / 8 ≠ 0`. -/
theorem eq39_missing_porosity_inv_counterexample :
    let u₀ : EuclideanSpace ℝ (Fin 2) → ℝ := fun _ ↦ 1 / 2
    phaseSaturation centerSquarePoreCell 0 u₀ = 1 / 2 ∧
      -interfaceIndicator 1 (u₀ 0) * ((∫ z in centerSquarePoreCell.pore, u₀ z) - 1 / 2) =
        1 / 8 ∧
      -interfaceIndicator 1 (u₀ 0) *
        (centerSquarePoreCell.porosity⁻¹ * (∫ z in centerSquarePoreCell.pore, u₀ z) - 1 / 2) =
        0 := by
  intro u₀
  have hint : ∫ z in centerSquarePoreCell.pore, u₀ z = 3 / 8 := by
    rw [setIntegral_const, smul_eq_mul, ← PoreCell.porosity_def, porosity_centerSquarePoreCell]
    norm_num [u₀]
  have hind : interfaceIndicator 1 (u₀ 0) = 1 := by
    rw [interfaceIndicator_def]; norm_num [u₀]
  refine ⟨phaseSaturation_zero_const isAdmissiblePoreCell_centerSquarePoreCell (1 / 2),
    by rw [hind, hint]; norm_num, by rw [hind, hint, porosity_centerSquarePoreCell]; norm_num⟩

end ConservativeAllenCahn
end Papers.arxiv_2306_17644
