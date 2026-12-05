module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.NumericalAnalysis.TimeIntegration.VariationalIntegrator
public import Papers.arxiv_2308_05082.ContinuousWaveAndHamiltonian
public import Papers.arxiv_2308_05082.DiscreteWaveAndSEStencils
public import Papers.arxiv_2308_05082.SpatialSliceDEL
public import TauCeti.Geometry.Symplectic.StandardCompatible

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Midpoint Velocity Initialization, Stability Degeneracy, and ROM Two-Point DEL

This module formalizes discrete Legendre velocity initialization (`eq:initVelocityProfile`),
velocity degeneracy and affine-linearity for the discrete Schrödinger midpoint slice Lagrangian
(`rem:Stability`), free-kinetic and degenerate-Hamiltonian erratum witnesses against the printed
`eq:initVelocityProfile`, and the reduced-order model (ROM) 2-point DEL bridge (`eq:DELLd2pt`):

## Main declarations

- `Papers.arxiv_2308_05082.midpointSliceLagrangian`,
  `Papers.arxiv_2308_05082.fderiv_midpointSliceLagrangian_velocity`,
  `Papers.arxiv_2308_05082.IsDiscreteVelocityInit`,
  `Papers.arxiv_2308_05082.initVelocityProfile_independent_of_velocity_when_linear`:
  midpoint semi-discrete Lagrangian and corrected Marsden--West initialization (`rem:comp34Ld`).
- `Papers.arxiv_2308_05082.discreteSE_midpointSlice_affine_in_velocity`: affine-linearity,
  vanishing velocity Hessian, and velocity independence for `discreteSELd` (`rem:Stability`).
- `Papers.arxiv_2308_05082.freeKineticSliceLd`,
  `Papers.arxiv_2308_05082.isDiscreteVelocityInit_freeKineticSliceLd_iff`,
  `Papers.arxiv_2308_05082.printedInitVelocityProfile_freeKineticSliceLd_iff`,
  `Papers.arxiv_2308_05082.degenerateMidpointSliceLd`,
  `Papers.arxiv_2308_05082.isDiscreteVelocityInit_degenerateMidpointSliceLd_iff`,
  `Papers.arxiv_2308_05082.initVelocityProfile_printed_no_solution`: exact comparison with
  the printed `eq:initVelocityProfile` formula on free kinetic and degenerate Hamiltonian models.
- `Papers.arxiv_2308_05082.romDELStencil`,
  `Papers.arxiv_2308_05082.romDEL_iff_isDiscreteEulerLagrange`,
  `Papers.arxiv_2308_05082.romDEL_iff_isStationary_discreteActionSum`: ROM 2-point DEL bridge
  (`eq:DELLd2pt`).

## Source correspondence

* `VariationalPrinciples.tex`: Section 2.2.3 (`rem:comp34Ld`, `eq:initVelocityProfile`,
  lines 338–360).
* `Appendix.tex`: `rem:Stability` (lines 32–34).
* `NumericalExperiments.tex`: Section 6.3 (`eq:DELLd2pt`, lines 155–165).

## Formalization Notes

* `VariationalPrinciples.tex` `rem:comp34Ld` `eq:initVelocityProfile` (line 346) prints
  `∇_{Udot} L_{Δx}(U^0, Udot^0) = -∇_{U^1} L_{Δx}^{Δt}(U^0, U^1)`. Because `eq:DiscreteS1` places
  `Δt` outside `L_{Δx}^{Δt}`, the Marsden--West left discrete conjugate momentum at `t = t^0` is
  `-Δt • ∇_{U^0} L_{Δx}^{Δt}(U^0, U^1)` (`IsDiscreteVelocityInit`); see
  `printedInitVelocityProfile_freeKineticSliceLd_iff` and `initVelocityProfile_printed_no_solution`.
-/

@[expose] public section

open ContinuousLinearMap
open scoped InnerProductSpace

namespace Papers.arxiv_2308_05082

/-! ### 1. Midpoint Slice Lagrangian and Velocity Init (`rem:comp34Ld`, `rem:Stability`) -/

section MidpointVelocityInit

section GeneralMidpoint

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Midpoint semi-discrete Lagrangian `L_{Δx}(U, Udot) = L_{Δx}^{Δt}(U - (Δt/2) • Udot,
U + (Δt/2) • Udot)` (`rem:comp34Ld`, line 342). -/
noncomputable def midpointSliceLagrangian (Δt : ℝ) (Ldx : F → F → ℝ) (U Udot : F) : ℝ :=
  Ldx (U - (Δt / 2) • Udot) (U + (Δt / 2) • Udot)

theorem midpointSliceLagrangian_def (Δt : ℝ) (Ldx : F → F → ℝ) (U Udot : F) :
    midpointSliceLagrangian Δt Ldx U Udot = Ldx (U - (Δt / 2) • Udot) (U + (Δt / 2) • Udot) := rfl

/-- Exact chain-rule formula for the velocity Fréchet derivative of `midpointSliceLagrangian`:
`D_{Udot} L_{Δx}(U, Udot) = (Δt / 2) • (D₂ Ldx(Uminus, Uplus) - D₁ Ldx(Uminus, Uplus))`. -/
theorem fderiv_midpointSliceLagrangian_velocity (Δt : ℝ) {Ldx : F → F → ℝ} {U Udot : F}
    (hLdx : DifferentiableAt ℝ (Function.uncurry Ldx)
      (U - (Δt / 2) • Udot, U + (Δt / 2) • Udot)) :
    fderiv ℝ (midpointSliceLagrangian Δt Ldx U) Udot =
      (Δt / 2) • (fderiv ℝ (fun Y ↦ Ldx (U - (Δt / 2) • Udot) Y) (U + (Δt / 2) • Udot) -
        fderiv ℝ (fun X ↦ Ldx X (U + (Δt / 2) • Udot)) (U - (Δt / 2) • Udot)) := by
  let Uminus := U - (Δt / 2) • Udot
  let Uplus := U + (Δt / 2) • Udot
  have hm : HasFDerivAt (fun W : F ↦ U - (Δt / 2) • W)
      (-(Δt / 2) • ContinuousLinearMap.id ℝ F) Udot :=
    ((hasFDerivAt_const U Udot).sub ((hasFDerivAt_id (𝕜 := ℝ) Udot).const_smul (Δt / 2)))
      |>.congr_fderiv (by ext; simp)
  have hp : HasFDerivAt (fun W : F ↦ U + (Δt / 2) • W)
      ((Δt / 2) • ContinuousLinearMap.id ℝ F) Udot :=
    ((hasFDerivAt_const U Udot).add ((hasFDerivAt_id (𝕜 := ℝ) Udot).const_smul (Δt / 2)))
      |>.congr_fderiv (zero_add _)
  have hmid : HasFDerivAt (midpointSliceLagrangian Δt Ldx U)
      ((fderiv ℝ (Function.uncurry Ldx) (Uminus, Uplus)).comp
        ((-(Δt / 2) • ContinuousLinearMap.id ℝ F).prod
          ((Δt / 2) • ContinuousLinearMap.id ℝ F))) Udot :=
    HasFDerivAt.comp (g := Function.uncurry Ldx) Udot hLdx.hasFDerivAt (hm.prodMk hp)
  have hd1 : HasFDerivAt (fun X ↦ Ldx X Uplus)
      ((fderiv ℝ (Function.uncurry Ldx) (Uminus, Uplus)).comp
        ((ContinuousLinearMap.id ℝ F).prod 0)) Uminus :=
    HasFDerivAt.comp (g := Function.uncurry Ldx) (f := fun X : F ↦ (X, Uplus)) Uminus
      hLdx.hasFDerivAt ((hasFDerivAt_id (𝕜 := ℝ) Uminus).prodMk (hasFDerivAt_const Uplus Uminus))
  have hd2 : HasFDerivAt (fun Y ↦ Ldx Uminus Y)
      ((fderiv ℝ (Function.uncurry Ldx) (Uminus, Uplus)).comp
        ((0 : F →L[ℝ] F).prod (ContinuousLinearMap.id ℝ F))) Uplus :=
    HasFDerivAt.comp (g := Function.uncurry Ldx) (f := fun Y : F ↦ (Uminus, Y)) Uplus
      hLdx.hasFDerivAt ((hasFDerivAt_const Uminus Uplus).prodMk (hasFDerivAt_id (𝕜 := ℝ) Uplus))
  rw [hmid.fderiv, hd1.fderiv, hd2.fderiv]
  ext V
  simp only [comp_apply, ContinuousLinearMap.prod_apply, smul_apply, sub_apply]
  have hvec : (-(Δt / 2) • V, (Δt / 2) • V) = (Δt / 2) • (((0 : F), V) - (V, (0 : F))) := by
    ext <;> simp
  change fderiv ℝ (Function.uncurry Ldx) (Uminus, Uplus) (-(Δt / 2) • V, (Δt / 2) • V) =
    (Δt / 2) • (fderiv ℝ (Function.uncurry Ldx) (Uminus, Uplus) (0, V) -
      fderiv ℝ (Function.uncurry Ldx) (Uminus, Uplus) (V, 0))
  rw [hvec, map_smul, map_sub]

/-- Marsden--West discrete Legendre initialization equation matching the initial continuous
conjugate momentum `D_{Udot} L_{Δx}(U₀, Udot₀)` to `-Δt • D₁ Ldx(U₀, U₁)` (accounting for the
step factor `Δt` placed outside `Ldx` in `eq:DiscreteS1`). -/
def IsDiscreteVelocityInit (Δt : ℝ) (Ldx : F → F → ℝ) (U₀ Udot₀ U₁ : F) : Prop :=
  fderiv ℝ (midpointSliceLagrangian Δt Ldx U₀) Udot₀ = (-Δt) • fderiv ℝ (fun X ↦ Ldx X U₁) U₀

theorem isDiscreteVelocityInit_def (Δt : ℝ) (Ldx : F → F → ℝ) (U₀ Udot₀ U₁ : F) :
    IsDiscreteVelocityInit Δt Ldx U₀ Udot₀ U₁ =
      (fderiv ℝ (midpointSliceLagrangian Δt Ldx U₀) Udot₀ =
        (-Δt) • fderiv ℝ (fun X ↦ Ldx X U₁) U₀) := rfl

@[simp, grind =]
theorem isDiscreteVelocityInit_iff {Δt : ℝ} {Ldx : F → F → ℝ} {U₀ Udot₀ U₁ : F} :
    IsDiscreteVelocityInit Δt Ldx U₀ Udot₀ U₁ ↔
      fderiv ℝ (midpointSliceLagrangian Δt Ldx U₀) Udot₀ =
        (-Δt) • fderiv ℝ (fun X ↦ Ldx X U₁) U₀ := Iff.rfl

/-- `IsDiscreteVelocityInit` is equivalent to matching `D_{Udot} L_{Δx}(U₀, Udot₀)` with
`Δt • VariationalIntegrator.discreteMomentumMinus Ldx U₀ U₁`. -/
theorem isDiscreteVelocityInit_iff_discreteMomentumMinus (Δt : ℝ) (Ldx : F → F → ℝ)
    (U₀ Udot₀ U₁ : F) :
    IsDiscreteVelocityInit Δt Ldx U₀ Udot₀ U₁ ↔
      fderiv ℝ (midpointSliceLagrangian Δt Ldx U₀) Udot₀ =
        Δt • VariationalIntegrator.discreteMomentumMinus Ldx U₀ U₁ := by
  rw [isDiscreteVelocityInit_iff, VariationalIntegrator.discreteMomentumMinus_def, smul_neg,
    neg_smul]

/-- When `midpointSliceLagrangian Δt Ldx U` is affine-linear in `Udot` (`rem:comp34Ld` line 358),
its velocity derivative is constant, its velocity Hessian vanishes identically, and
`IsDiscreteVelocityInit` is independent of `Udot`. -/
theorem initVelocityProfile_independent_of_velocity_when_linear (Δt : ℝ) (Ldx : F → F → ℝ)
    (U : F) {c : ℝ} {ℓ : StrongDual ℝ F}
    (haff : ∀ W : F, midpointSliceLagrangian Δt Ldx U W = c + ℓ W) :
    (∀ Udot : F, fderiv ℝ (midpointSliceLagrangian Δt Ldx U) Udot = ℓ) ∧
    (∀ Udot : F, fderiv ℝ (fun W ↦ fderiv ℝ (midpointSliceLagrangian Δt Ldx U) W) Udot = 0) ∧
    (∀ Udot₁ Udot₂ U₁ : F,
      IsDiscreteVelocityInit Δt Ldx U Udot₁ U₁ ↔ IsDiscreteVelocityInit Δt Ldx U Udot₂ U₁) := by
  have hfderiv : ∀ Udot : F, fderiv ℝ (midpointSliceLagrangian Δt Ldx U) Udot = ℓ := fun Udot ↦ by
    rw [show midpointSliceLagrangian Δt Ldx U = fun W ↦ c + ℓ W from funext haff]
    exact (((hasFDerivAt_const c Udot).add ℓ.hasFDerivAt).congr_fderiv (zero_add ℓ)).fderiv
  refine ⟨hfderiv, fun Udot ↦ ?_,
    fun Udot₁ Udot₂ U₁ ↦ by simp [isDiscreteVelocityInit_iff, hfderiv]⟩
  rw [show (fun W ↦ fderiv ℝ (midpointSliceLagrangian Δt Ldx U) W) = fun _ ↦ ℓ from funext hfderiv,
    fderiv_const_apply]

end GeneralMidpoint

section DiscreteSchrodingerStability

/-- **Stability / Degeneracy of the Discrete Schrödinger Midpoint Slice Lagrangian (`rem:Stability`,
`Appendix.tex` lines 32–34):**
For `Δt ≠ 0`, `midpointSliceLagrangian Δt (spatialSliceLd4pt N₁ u₀ uN (discreteSELd hbar Δt Δx V))`
at `U` is affine-linear in `Udot : Fin (N₁ - 1) → ℂ`, has identically vanishing velocity Hessian,
and yields velocity-independent initialization. -/
theorem discreteSE_midpointSlice_affine_in_velocity (N₁ : ℕ) (u₀ uN : ℂ) (hbar Δt Δx : ℝ)
    (hΔt : Δt ≠ 0) (V : ℝ → ℝ) (U : Fin (N₁ - 1) → ℂ) :
    let SliceSE := spatialSliceLd4pt N₁ u₀ uN (discreteSELd hbar Δt Δx V)
    let a : ℕ → ℂ := spatialGridExt N₁ u₀ uN U
    let mCell : ℕ → ℂ := fun j ↦ (a j + a (j + 1)) / 2
    let dxCell : ℕ → ℂ := fun j ↦ (a (j + 1) - a j) / (Δx : ℂ)
    let c : ℝ := ∑ j ∈ Finset.range N₁, (-(‖dxCell j‖ ^ 2) - V (‖mCell j‖ ^ 2))
    let ℓ : StrongDual ℝ (Fin (N₁ - 1) → ℂ) := ∑ j ∈ Finset.range N₁, (hbar / 2) •
      ((mCell j).im •
          (Complex.reCLM.comp (spatialGridProjCLM N₁ j + spatialGridProjCLM N₁ (j + 1))) -
       (mCell j).re •
          (Complex.imCLM.comp (spatialGridProjCLM N₁ j + spatialGridProjCLM N₁ (j + 1))))
    (∀ Udot : Fin (N₁ - 1) → ℂ, midpointSliceLagrangian Δt SliceSE U Udot = c + ℓ Udot) ∧
    (∀ Udot : Fin (N₁ - 1) → ℂ, fderiv ℝ (midpointSliceLagrangian Δt SliceSE U) Udot = ℓ) ∧
    (∀ Udot : Fin (N₁ - 1) → ℂ,
      fderiv ℝ (fun W ↦ fderiv ℝ (midpointSliceLagrangian Δt SliceSE U) W) Udot = 0) ∧
    (∀ Udot₁ Udot₂ U₁ : Fin (N₁ - 1) → ℂ,
      IsDiscreteVelocityInit Δt SliceSE U Udot₁ U₁ ↔
        IsDiscreteVelocityInit Δt SliceSE U Udot₂ U₁) := by
  intro SliceSE a mCell dxCell c ℓ
  have hΔtC : (Δt : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hΔt
  have haff : ∀ Udot : Fin (N₁ - 1) → ℂ,
      midpointSliceLagrangian Δt SliceSE U Udot = c + ℓ Udot := by
    intro Udot; dsimp only [SliceSE]
    rw [midpointSliceLagrangian_def, spatialSliceLd4pt_def]
    simp only [c, ℓ, sum_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let b : ℕ → ℂ := fun m ↦ spatialGridProjCLM N₁ m Udot
    have hminus : ∀ m : ℕ, spatialGridExt N₁ u₀ uN (U - (Δt / 2) • Udot) m =
        a m - ((Δt / 2 : ℝ) : ℂ) * b m := fun m ↦ by
      rw [spatialGridExt_eq_const_add_proj, map_sub, map_smul,
        show a m = spatialGridConst N₁ u₀ uN m + spatialGridProjCLM N₁ m U from
          spatialGridExt_eq_const_add_proj N₁ u₀ uN U m, Complex.real_smul]; ring
    have hplus : ∀ m : ℕ, spatialGridExt N₁ u₀ uN (U + (Δt / 2) • Udot) m =
        a m + ((Δt / 2 : ℝ) : ℂ) * b m := fun m ↦ by
      rw [spatialGridExt_eq_const_add_proj, map_add, map_smul,
        show a m = spatialGridConst N₁ u₀ uN m + spatialGridProjCLM N₁ m U from
          spatialGridExt_eq_const_add_proj N₁ u₀ uN U m, Complex.real_smul]; ring
    rw [hminus j, hplus j, hminus (j + 1), hplus (j + 1), discreteSELd_def,
      schrodingerContLagrangian_def]
    have hm_eq : ((a j - ((Δt / 2 : ℝ) : ℂ) * b j) + (a j + ((Δt / 2 : ℝ) : ℂ) * b j) +
          (a (j + 1) - ((Δt / 2 : ℝ) : ℂ) * b (j + 1)) +
          (a (j + 1) + ((Δt / 2 : ℝ) : ℂ) * b (j + 1))) / 4 = mCell j := by dsimp [mCell]; ring
    have hdt_eq : (((a j + ((Δt / 2 : ℝ) : ℂ) * b j) - (a j - ((Δt / 2 : ℝ) : ℂ) * b j)) +
          ((a (j + 1) + ((Δt / 2 : ℝ) : ℂ) * b (j + 1)) -
            (a (j + 1) - ((Δt / 2 : ℝ) : ℂ) * b (j + 1)))) / (2 * (Δt : ℂ)) =
        (b j + b (j + 1)) / 2 := by push_cast; field_simp [hΔtC]; ring
    have hdx_eq : (((a (j + 1) - ((Δt / 2 : ℝ) : ℂ) * b (j + 1)) -
            (a j - ((Δt / 2 : ℝ) : ℂ) * b j)) +
          ((a (j + 1) + ((Δt / 2 : ℝ) : ℂ) * b (j + 1)) -
            (a j + ((Δt / 2 : ℝ) : ℂ) * b j))) / (2 * (Δx : ℂ)) = dxCell j := by
      dsimp [dxCell]
      by_cases hΔx : (Δx : ℂ) = 0
      · simp [hΔx]
      · field_simp [hΔx]; ring
    rw [hm_eq, hdt_eq, hdx_eq]
    let d : ℂ := (b j + b (j + 1)) / 2
    have hd_re : d.re = ((b j).re + (b (j + 1)).re) / 2 := by
      dsimp [d]; simp [Complex.div_ofNat_re]
    have hd_im : d.im = ((b j).im + (b (j + 1)).im) / 2 := by
      dsimp [d]; simp [Complex.div_ofNat_im]
    have hre : ((Complex.I * (hbar : ℂ) / 2) *
        (starRingEnd ℂ (mCell j) * d - mCell j * starRingEnd ℂ d)).re =
        hbar * ((mCell j).im * d.re - (mCell j).re * d.im) := by
      simp [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]; ring
    change ((Complex.I * (hbar : ℂ) / 2) *
        (starRingEnd ℂ (mCell j) * d - mCell j * starRingEnd ℂ d)).re -
      ‖dxCell j‖ ^ 2 - V (‖mCell j‖ ^ 2) = _
    rw [hre, hd_re, hd_im]
    simp only [smul_apply, sub_apply, comp_apply, add_apply, Complex.reCLM_apply,
      Complex.imCLM_apply, Complex.add_re, Complex.add_im, smul_eq_mul, b]
    ring
  obtain ⟨hfderiv, hhess, hindep⟩ :=
    initVelocityProfile_independent_of_velocity_when_linear Δt SliceSE U haff
  exact ⟨haff, hfderiv, hhess, hindep⟩

end DiscreteSchrodingerStability

section FreeKineticVsPrintedInit

/-- Free kinetic two-slice discrete Lagrangian `L_{Δx}^{Δt}(U₀, U₁) = (1 / (2 Δt^2)) (U₁ - U₀)^2`
(`rem:comp34Ld`). -/
noncomputable def freeKineticSliceLd (Δt : ℝ) (U₀ U₁ : ℝ) : ℝ :=
  (1 / (2 * Δt ^ 2)) * (U₁ - U₀) ^ 2

theorem freeKineticSliceLd_def (Δt : ℝ) (U₀ U₁ : ℝ) :
    freeKineticSliceLd Δt U₀ U₁ = (1 / (2 * Δt ^ 2)) * (U₁ - U₀) ^ 2 := rfl

private lemma fderiv_midpoint_freeKineticSliceLd {Δt : ℝ} (hΔt : Δt ≠ 0) (U₀ Udot₀ : ℝ) :
    fderiv ℝ (midpointSliceLagrangian Δt (freeKineticSliceLd Δt) U₀) Udot₀ 1 = Udot₀ := by
  have hfn : midpointSliceLagrangian Δt (freeKineticSliceLd Δt) U₀ =
      fun W : ℝ ↦ (1 / 2 : ℝ) * W ^ 2 := by
    ext W; rw [midpointSliceLagrangian_def, freeKineticSliceLd_def, smul_eq_mul]
    field_simp [hΔt]; ring
  rw [hfn,
    (((hasDerivAt_pow 2 Udot₀).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)).hasFDerivAt.fderiv]
  simp

/-- On `freeKineticSliceLd Δt` (`Δt ≠ 0`), `IsDiscreteVelocityInit` yields the exact forward step
`U₁ = U₀ + Δt * Udot₀`. -/
theorem isDiscreteVelocityInit_freeKineticSliceLd_iff {Δt : ℝ} (hΔt : Δt ≠ 0) (U₀ Udot₀ U₁ : ℝ) :
    IsDiscreteVelocityInit Δt (freeKineticSliceLd Δt) U₀ Udot₀ U₁ ↔
      U₁ = U₀ + Δt * Udot₀ := by
  rw [isDiscreteVelocityInit_iff]
  have hsub : HasDerivAt (fun X : ℝ ↦ U₁ - X) (-1) U₀ :=
    ((hasDerivAt_const U₀ U₁).fun_sub (hasDerivAt_id U₀)).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun X : ℝ ↦ freeKineticSliceLd Δt X U₁) (-(U₁ - U₀) / Δt ^ 2) U₀ :=
    ((hsub.pow 2).const_mul (1 / (2 * Δt ^ 2))).congr_deriv (by field_simp [hΔt]; ring)
  have hlhs := fderiv_midpoint_freeKineticSliceLd hΔt U₀ Udot₀
  have hrhs : ((-Δt) • fderiv ℝ (fun X : ℝ ↦ freeKineticSliceLd Δt X U₁) U₀) 1 =
      (U₁ - U₀) / Δt := by
    rw [smul_apply, hd1.hasFDerivAt.fderiv]
    simp only [toSpanSingleton_apply, smul_eq_mul]; field_simp [hΔt]
  refine ⟨fun h ↦ ?_, fun hU1 ↦ ?_⟩
  · have h1 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) h
    rw [hlhs, hrhs] at h1; field_simp [hΔt] at h1; linarith
  · apply ContinuousLinearMap.ext; intro v
    rw [show v = v • (1 : ℝ) by simp, map_smul, map_smul, hlhs, hrhs, hU1]
    simp only [smul_eq_mul]; field_simp [hΔt]; ring

/-- **Erratum witness (a) (`VariationalPrinciples.tex` `eq:initVelocityProfile`, line 346):**
On `freeKineticSliceLd Δt` (`Δt ≠ 0`), the printed formula
`D_{Udot} L_{Δx}(U₀, Udot₀) = -D₂ Ldx(U₀, U₁)` yields `U₁ = U₀ - Δt^2 * Udot₀`. -/
theorem printedInitVelocityProfile_freeKineticSliceLd_iff {Δt : ℝ} (hΔt : Δt ≠ 0)
    (U₀ Udot₀ U₁ : ℝ) :
    (fderiv ℝ (midpointSliceLagrangian Δt (freeKineticSliceLd Δt) U₀) Udot₀ =
        -fderiv ℝ (fun Y : ℝ ↦ freeKineticSliceLd Δt U₀ Y) U₁) ↔
      U₁ = U₀ - Δt ^ 2 * Udot₀ := by
  have hsub : HasDerivAt (fun Y : ℝ ↦ Y - U₀) 1 U₁ :=
    ((hasDerivAt_id U₁).sub_const U₀).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun Y : ℝ ↦ freeKineticSliceLd Δt U₀ Y) ((U₁ - U₀) / Δt ^ 2) U₁ :=
    ((hsub.pow 2).const_mul (1 / (2 * Δt ^ 2))).congr_deriv (by field_simp [hΔt]; ring)
  have hlhs := fderiv_midpoint_freeKineticSliceLd hΔt U₀ Udot₀
  have hrhs : (-fderiv ℝ (fun Y : ℝ ↦ freeKineticSliceLd Δt U₀ Y) U₁) 1 =
      -((U₁ - U₀) / Δt ^ 2) := by rw [neg_apply, hd2.hasFDerivAt.fderiv]; simp
  refine ⟨fun h ↦ ?_, fun hU1 ↦ ?_⟩
  · have h1 := congrArg (fun L : StrongDual ℝ ℝ ↦ L 1) h
    rw [hlhs, hrhs] at h1; field_simp [hΔt] at h1; linarith
  · apply ContinuousLinearMap.ext; intro v
    rw [show v = v • (1 : ℝ) by simp, map_smul, map_smul, hlhs, hrhs, hU1]
    simp only [smul_eq_mul]; field_simp [hΔt]; ring

end FreeKineticVsPrintedInit

section DegenerateHamiltonianInit

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Midpoint two-slice discretization of the degenerate first-order Hamiltonian Lagrangian
`eq:DegenerateL` (`ex:DegenerateL`, `rem:comp34Ld` line 358, `rem:Stability`):
`L_{Δx}^{Δt}(U₀, U₁) = -(1 / (2 Δt)) ω₀(U₀, U₁) - H((1/2) • (U₀ + U₁))`. -/
noncomputable def degenerateMidpointSliceLd (Δt : ℝ) (H : V × V → ℝ) (U₀ U₁ : V × V) : ℝ :=
  -(1 / (2 * Δt)) * TauCeti.stdSymplecticForm U₀ U₁ - H ((1 / 2 : ℝ) • (U₀ + U₁))

theorem degenerateMidpointSliceLd_def (Δt : ℝ) (H : V × V → ℝ) (U₀ U₁ : V × V) :
    degenerateMidpointSliceLd Δt H U₀ U₁ =
      -(1 / (2 * Δt)) * TauCeti.stdSymplecticForm U₀ U₁ - H ((1 / 2 : ℝ) • (U₀ + U₁)) := rfl

private noncomputable def sympRightCLM (u : V × V) : StrongDual ℝ (V × V) :=
  ((innerSL ℝ u.1).comp (snd ℝ V V)) - ((innerSL ℝ u.2).comp (fst ℝ V V))

private lemma sympRightCLM_apply (u v : V × V) :
    sympRightCLM u v = TauCeti.stdSymplecticForm u v := by
  simp [sympRightCLM, TauCeti.stdSymplecticForm_apply]

/-- For `Δt ≠ 0`, `midpointSliceLagrangian` applied to `degenerateMidpointSliceLd Δt H` recovers
`degenerateHamLagrangian H` identically. -/
theorem midpointSliceLagrangian_degenerateMidpointSliceLd {Δt : ℝ} (hΔt : Δt ≠ 0)
    (H : V × V → ℝ) (U Udot : V × V) :
    midpointSliceLagrangian Δt (degenerateMidpointSliceLd Δt H) U Udot =
      degenerateHamLagrangian H 0 (U, Udot) := by
  rw [midpointSliceLagrangian_def, degenerateMidpointSliceLd_def, degenerateHamLagrangian_def]
  have havg : (1 / 2 : ℝ) • (U - (Δt / 2) • Udot + (U + (Δt / 2) • Udot)) = U := by
    ext <;> simp <;> module
  have hsymp : TauCeti.stdSymplecticForm (U - (Δt / 2) • Udot) (U + (Δt / 2) • Udot) =
      Δt * TauCeti.stdSymplecticForm U Udot := by
    simp only [TauCeti.stdSymplecticForm_apply, Prod.fst_sub, Prod.snd_sub, Prod.fst_add,
      Prod.snd_add, Prod.smul_fst, Prod.smul_snd, inner_sub_left, inner_add_right,
      inner_smul_left, inner_smul_right, RCLike.conj_to_real]
    rw [real_inner_comm U.2 U.1, real_inner_comm Udot.2 Udot.1,
      real_inner_comm Udot.1 U.2, real_inner_comm Udot.2 U.1]; ring
  rw [havg, hsymp]; congr 1; field_simp [hΔt]

/-- On `degenerateMidpointSliceLd Δt H` (`Δt ≠ 0`), `IsDiscreteVelocityInit` is independent of
`Udot₀` and reduces identically to the first step of the implicit midpoint rule for Hamilton's
equation `J ((U₁ - U₀) / Δt) = ∇H((U₀ + U₁) / 2)`. -/
theorem isDiscreteVelocityInit_degenerateMidpointSliceLd_iff {Δt : ℝ} (hΔt : Δt ≠ 0)
    {H : V × V → ℝ} {U₀ U₁ : V × V} (Udot₀ : V × V)
    (hH : DifferentiableAt ℝ H ((1 / 2 : ℝ) • (U₀ + U₁))) :
    IsDiscreteVelocityInit Δt (degenerateMidpointSliceLd Δt H) U₀ Udot₀ U₁ ↔
      ∀ v : V × V, TauCeti.stdSymplecticForm ((1 / Δt) • (U₁ - U₀)) v =
        fderiv ℝ H ((1 / 2 : ℝ) • (U₀ + U₁)) v := by
  rw [isDiscreteVelocityInit_iff]
  have hlhs : fderiv ℝ (midpointSliceLagrangian Δt (degenerateMidpointSliceLd Δt H) U₀) Udot₀ =
      (-(1 / 2 : ℝ)) • sympRightCLM U₀ := by
    have hlhs_fn : midpointSliceLagrangian Δt (degenerateMidpointSliceLd Δt H) U₀ =
        fun W : V × V ↦ -(1 / 2 : ℝ) * sympRightCLM U₀ W - H U₀ := funext fun W ↦ by
      rw [midpointSliceLagrangian_degenerateMidpointSliceLd hΔt, degenerateHamLagrangian_def,
        sympRightCLM_apply]
    rw [hlhs_fn]
    exact ((((sympRightCLM U₀).hasFDerivAt.const_smul (-(1 / 2 : ℝ))).sub
      (hasFDerivAt_const (H U₀) Udot₀)).congr_fderiv (sub_zero _)).fderiv
  have hrhs_fn : (fun X : V × V ↦ degenerateMidpointSliceLd Δt H X U₁) =
      fun X : V × V ↦ (1 / (2 * Δt)) * sympRightCLM U₁ X - H ((1 / 2 : ℝ) • (X + U₁)) := by
    ext X
    rw [degenerateMidpointSliceLd_def, sympRightCLM_apply, TauCeti.stdSymplecticForm_apply,
      TauCeti.stdSymplecticForm_apply, real_inner_comm X.1 U₁.2, real_inner_comm X.2 U₁.1]; ring
  have hH_comp : HasFDerivAt (fun X : V × V ↦ H ((1 / 2 : ℝ) • (X + U₁)))
      ((1 / 2 : ℝ) • fderiv ℝ H ((1 / 2 : ℝ) • (U₀ + U₁))) U₀ := by
    have hlin : HasFDerivAt (fun X : V × V ↦ (1 / 2 : ℝ) • (X + U₁))
        ((1 / 2 : ℝ) • ContinuousLinearMap.id ℝ (V × V)) U₀ :=
      (((hasFDerivAt_id (𝕜 := ℝ) U₀).add (hasFDerivAt_const U₁ U₀)).const_smul (1 / 2 : ℝ))
        |>.congr_fderiv (by simp)
    refine (hH.hasFDerivAt.comp U₀ hlin).congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro w; simp
  have hd1 : fderiv ℝ (fun X : V × V ↦ degenerateMidpointSliceLd Δt H X U₁) U₀ =
      (1 / (2 * Δt)) • sympRightCLM U₁ - (1 / 2 : ℝ) • fderiv ℝ H ((1 / 2 : ℝ) • (U₀ + U₁)) := by
    rw [hrhs_fn]
    exact (((sympRightCLM U₁).hasFDerivAt.const_smul (1 / (2 * Δt))).sub hH_comp).fderiv
  rw [hlhs, hd1]
  have hsymp_sub : ∀ v : V × V, TauCeti.stdSymplecticForm ((1 / Δt) • (U₁ - U₀)) v =
      (1 / Δt) * (sympRightCLM U₁ v - sympRightCLM U₀ v) := fun v ↦ by
    simp only [sympRightCLM_apply, TauCeti.stdSymplecticForm_apply, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, inner_smul_left, inner_sub_left, RCLike.conj_to_real]; ring
  refine ⟨fun heq v ↦ ?_, fun hmid ↦ ?_⟩
  · have hv := congrArg (fun L : StrongDual ℝ (V × V) ↦ L v) heq
    simp only [smul_apply, sub_apply, smul_eq_mul] at hv
    rw [hsymp_sub v]; field_simp [hΔt] at hv ⊢; linarith
  · apply ContinuousLinearMap.ext; intro v
    have hv := hmid v; rw [hsymp_sub v] at hv
    simp only [smul_apply, sub_apply, smul_eq_mul]; field_simp [hΔt] at hv ⊢; linarith

/-- **Erratum witness (b) (`VariationalPrinciples.tex` `eq:initVelocityProfile`, line 346):**
For `H = 0`, `Δt > 0`, any `U₀ ≠ 0` in `V × V`, and any `Udot₀`, the printed equation
`D_{Udot} L_{Δx}(U₀, Udot₀) = -D₂ Ldx(U₀, U₁)` on `degenerateMidpointSliceLd Δt 0` has **no
solution `U₁` at all**, whereas `IsDiscreteVelocityInit` is solved by `U₁ = U₀`. -/
theorem initVelocityProfile_printed_no_solution {Δt : ℝ} (hΔt : 0 < Δt) {U₀ : V × V}
    (hU₀ : U₀ ≠ 0) (Udot₀ : V × V) :
    (¬ ∃ U₁ : V × V,
        fderiv ℝ (midpointSliceLagrangian Δt (degenerateMidpointSliceLd Δt 0) U₀) Udot₀ =
          -fderiv ℝ (fun Y : V × V ↦ degenerateMidpointSliceLd Δt 0 U₀ Y) U₁) ∧
      IsDiscreteVelocityInit Δt (degenerateMidpointSliceLd Δt 0) U₀ Udot₀ U₀ := by
  refine ⟨?_, ?_⟩
  · rintro ⟨U₁, hprint⟩
    have hlhs : fderiv ℝ (midpointSliceLagrangian Δt (degenerateMidpointSliceLd Δt 0) U₀) Udot₀ =
        (-(1 / 2 : ℝ)) • sympRightCLM U₀ := by
      have hfn : midpointSliceLagrangian Δt (degenerateMidpointSliceLd Δt 0) U₀ =
          fun W : V × V ↦ -(1 / 2 : ℝ) * sympRightCLM U₀ W := funext fun W ↦ by
        rw [midpointSliceLagrangian_degenerateMidpointSliceLd hΔt.ne', degenerateHamLagrangian_def,
          sympRightCLM_apply]; simp
      rw [hfn]; exact ((sympRightCLM U₀).hasFDerivAt.const_smul (-(1 / 2 : ℝ))).fderiv
    have hrhs : fderiv ℝ (fun Y : V × V ↦ degenerateMidpointSliceLd Δt 0 U₀ Y) U₁ =
        (-(1 / (2 * Δt))) • sympRightCLM U₀ := by
      have hfn : (fun Y : V × V ↦ degenerateMidpointSliceLd Δt 0 U₀ Y) =
          fun Y : V × V ↦ -(1 / (2 * Δt)) * sympRightCLM U₀ Y := funext fun Y ↦ by
        rw [degenerateMidpointSliceLd_def, sympRightCLM_apply]; simp
      rw [hfn]; exact ((sympRightCLM U₀).hasFDerivAt.const_smul (-(1 / (2 * Δt)))).fderiv
    rw [hlhs, hrhs] at hprint
    have hv := congrArg (fun L : StrongDual ℝ (V × V) ↦ L (-U₀.2, U₀.1)) hprint
    simp only [neg_apply, smul_apply, smul_eq_mul, sympRightCLM_apply,
      TauCeti.stdSymplecticForm_apply, inner_neg_right, real_inner_self_eq_norm_sq] at hv
    have hcoeff_pos : 0 < (1 / 2 : ℝ) + 1 / (2 * Δt) := by positivity
    have hnorm_zero : ‖U₀.1‖ ^ 2 + ‖U₀.2‖ ^ 2 = 0 := by nlinarith
    have h1 : ‖U₀.1‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U₀.1‖, sq_nonneg ‖U₀.2‖]
    have h2 : ‖U₀.2‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖U₀.1‖, sq_nonneg ‖U₀.2‖]
    exact hU₀ (Prod.ext (norm_eq_zero.mp (sq_eq_zero_iff.mp h1))
      (norm_eq_zero.mp (sq_eq_zero_iff.mp h2)))
  · change IsDiscreteVelocityInit Δt (degenerateMidpointSliceLd Δt (fun _ ↦ 0)) U₀ Udot₀ U₀
    rw [isDiscreteVelocityInit_degenerateMidpointSliceLd_iff hΔt.ne' Udot₀
      (differentiableAt_const (0 : ℝ))]
    intro v; simp

end DegenerateHamiltonianInit

end MidpointVelocityInit

/-! ### 2. ROM Two-Point Discrete Euler--Lagrange Bridge (`eq:DELLd2pt`) -/

section ROMTwoPointDEL

variable {Q : Type*} [NormedAddCommGroup Q] [NormedSpace ℝ Q]

/-- Latent-space 2-point discrete Euler--Lagrange stencil
`DEL(L_d^Q)(q^{i-1}, q^i, q^{i+1}) = ∂_{q^i} (L_d^Q(q^{i-1}, q^i) + L_d^Q(q^i, q^{i+1}))`
(`NumericalExperiments.tex`, `eq:DELLd2pt`). -/
noncomputable def romDELStencil (LdQ : Q → Q → ℝ) (qPrev qCurr qNext : Q) : StrongDual ℝ Q :=
  fderiv ℝ (fun y ↦ LdQ qPrev y + LdQ y qNext) qCurr

theorem romDELStencil_def (LdQ : Q → Q → ℝ) (qPrev qCurr qNext : Q) :
    romDELStencil LdQ qPrev qCurr qNext = fderiv ℝ (fun y ↦ LdQ qPrev y + LdQ y qNext) qCurr := rfl

/-- **ROM 2-Point Discrete Euler--Lagrange Bridge (`NumericalExperiments.tex`, `eq:DELLd2pt`):**
For a panelwise differentiable latent discrete Lagrangian `LdQ : Q → Q → ℝ`, vanishing of the
combined derivative `fderiv ℝ (fun y ↦ LdQ (q j.castSucc) y + LdQ y (q ⟨j.1 + 2, _⟩)) (q j.succ)` at
all interior time steps is equivalent to `VariationalIntegrator.IsDiscreteEulerLagrange LdQ q`. -/
theorem romDEL_iff_isDiscreteEulerLagrange {LdQ : Q → Q → ℝ} {N : ℕ} {q : Fin (N + 1) → Q}
    (hLdQ : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry LdQ) (q j.castSucc, q j.succ)) :
    (∀ (j : Fin N) (hj : j.1 + 1 < N),
      fderiv ℝ (fun y ↦ LdQ (q j.castSucc) y + LdQ y (q ⟨j.1 + 2, by omega⟩)) (q j.succ) = 0) ↔
      VariationalIntegrator.IsDiscreteEulerLagrange LdQ q := by
  rw [VariationalIntegrator.isDiscreteEulerLagrange_iff]
  refine forall₂_congr fun j hj ↦ ?_
  have hd1 : DifferentiableAt ℝ (fun y : Q ↦ LdQ (q j.castSucc) y) (q j.succ) :=
    DifferentiableAt.comp (g := Function.uncurry LdQ) (f := fun y : Q ↦ (q j.castSucc, y))
      (q j.succ) (hLdQ j) ((differentiableAt_const (q j.castSucc)).prodMk differentiableAt_id)
  let j' : Fin N := ⟨j.1 + 1, hj⟩
  have hd2_raw : DifferentiableAt ℝ (Function.uncurry LdQ) (q j.succ, q ⟨j.1 + 2, by omega⟩) := by
    simpa [show j'.castSucc = j.succ from Fin.ext rfl,
      show j'.succ = ⟨j.1 + 2, by omega⟩ from Fin.ext rfl] using hLdQ j'
  have hd2 : DifferentiableAt ℝ (fun x : Q ↦ LdQ x (q ⟨j.1 + 2, by omega⟩)) (q j.succ) :=
    DifferentiableAt.comp (g := Function.uncurry LdQ)
      (f := fun x : Q ↦ (x, q ⟨j.1 + 2, by omega⟩)) (q j.succ) hd2_raw
      (differentiableAt_id.prodMk (differentiableAt_const (q ⟨j.1 + 2, by omega⟩)))
  rw [(hd1.hasFDerivAt.fun_add hd2.hasFDerivAt).fderiv]

/-- Chaining `romDEL_iff_isDiscreteEulerLagrange` with discrete Hamilton's principle characterizes
vanishing of `romDELStencil` along `q` as fixed-endpoint stationarity of
`VariationalIntegrator.discreteActionSum LdQ`. -/
theorem romDEL_iff_isStationary_discreteActionSum {LdQ : Q → Q → ℝ} {N : ℕ} {q : Fin (N + 1) → Q}
    (hLdQ : ∀ j : Fin N, DifferentiableAt ℝ (Function.uncurry LdQ) (q j.castSucc, q j.succ)) :
    (∀ (j : Fin N) (hj : j.1 + 1 < N),
      romDELStencil LdQ (q j.castSucc) (q j.succ) (q ⟨j.1 + 2, by omega⟩) = 0) ↔
      (∀ δq : Fin (N + 1) → Q, VariationalIntegrator.IsFixedEndpointVariation δq →
        HasDerivAt (fun ε : ℝ ↦ VariationalIntegrator.discreteActionSum LdQ
          (fun i ↦ q i + ε • δq i)) 0 0) :=
  (romDEL_iff_isDiscreteEulerLagrange hLdQ).trans
    (VariationalIntegrator.isStationary_discreteActionSum_iff_isDiscreteEulerLagrange hLdQ).symm

end ROMTwoPointDEL

end Papers.arxiv_2308_05082
