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

public import Papers.arxiv_2306_17644.TwoScaleCalculus

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Mass, Phase-Field, and Boundary-Condition Two-Scale Asymptotic Expansions

Formalizes two-scale asymptotic expansions for the non-dimensional mass conservation equation,
advective Allen–Cahn phase-field equation, Navier-slip and contact-angle boundary conditions,
and Remark 1 advection-dominated scaling from Section 3.2 and Appendix C of Kelm, Bringedal, and
Flemisch (`arXiv:2306.17644`, 2023-06-30 preprint), together with discrepancy witnesses.

## Main declarations

- **Residuals**: `massResidual`, `phaseFieldResidual`, `slipBCResidual`, `contactAngleBCResidual`.
- **Mass & phase-field expansions**: `mass_asymptotic_expansion`, `mass_formal_hasDerivAt`,
  `phaseFieldHigherOrder`, `phaseField_asymptotic_expansion`,
  `phaseField_asymptotic_expansion_divGrad`, `phaseField_formal_hasDerivAt`,
  `phaseField_eq21_printed_ne_actual`, `phaseField_eq21_erratum_witness`.
- **Boundary condition expansions**: `slipBC_asymptotic_expansion`,
  `contactAngleBC_asymptotic_expansion`.
- **Remark 1 advection-dominated scaling**: `phaseFieldAdvDomHigherOrder`,
  `phaseField_advection_dominated_expansion`, `spatialDiv_v₀_eq_zero_of_mass_and_advection`,
  `inner_v₀_spatialGrad_u₀_eq_zero`, `inner_v₀_spatialGrad_u₀_eq_zero_of_mass_and_advection`,
  `remark1_order_shift_witness`.

## Source correspondence

- `preprint_kelm_20230630.tex`:
  `\label{sec:homogenization}`,
  `\label{app:homogenization}`.

## Formalization Notes

1. `\label{eq:expansions_pf_-1}` (line 682, `arXiv:2306.17644`, 2023-06-30 preprint) prints
   `\nabla_y^2 u_0` inside the `ε⁰` bracket instead of `\nabla_y^2 u_1`
   (`phaseField_eq21_erratum_witness`).
2. `\label{rem:scaling_diff}` (lines 714–744) cites `\eqref{eq:expansions_bc_pf}` and assigns
   `\label{eq:dominant_advection}` / `\label{eq:mixed_derivatives}` to `O(ε⁻²)` and `O(ε⁻¹)`
   (omitting `∂_t u_0` and leaving `S` unrescaled), whereas under `S = ε S₁` the `ε⁻²` term
   vanishes and leading orders are `ε⁻¹` and `ε⁰` (`remark1_order_shift_witness`).
3. `\label{app:homogenization}` (lines 2389–2392) reverses the slip sign relative to
   `\label{eq:non-dim_bc_slip}` and `\label{eq:expansions_bc_slip}`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_17644

open Filter Function Laplacian TauCeti.PDE
open PaperLib.Analysis.PDE
open scoped ContDiff InnerProductSpace RealInnerProductSpace Topology

local notation3 "ℝ^" d:max => EuclideanSpace ℝ (Fin d)

/-! ### 1. Non-Dimensional Residuals -/

section Residuals

/-- Non-dimensional mass balance residual `∂_t ρ(u) + div (ρ(u) v)`. -/
@[expose] def massResidual {d : ℕ} (R : ℝ) (u : ℝ → ℝ^d → ℝ) (v : ℝ → ℝ^d → ℝ^d)
    (t : ℝ) (x : ℝ^d) : ℝ :=
  deriv (fun s ↦ dimlessLinearProp R (u s x)) t +
    spatialDiv (fun z ↦ dimlessLinearProp R (u t z) • v t z) x

theorem massResidual_def {d : ℕ} (R : ℝ) (u : ℝ → ℝ^d → ℝ) (v : ℝ → ℝ^d → ℝ^d)
    (t : ℝ) (x : ℝ^d) :
    massResidual R u v t x = deriv (fun s ↦ dimlessLinearProp R (u s x)) t +
      spatialDiv (fun z ↦ dimlessLinearProp R (u t z) • v t z) x := rfl

/-- Non-dimensional phase-field residual `∂_t u + div(u v) - S ε ξ Δ u + S ε⁻¹ ξ⁻¹ P'(u)`. -/
@[expose] def phaseFieldResidual {d : ℕ} (S xi ε : ℝ) (u : ℝ → ℝ^d → ℝ) (v : ℝ → ℝ^d → ℝ^d)
    (t : ℝ) (x : ℝ^d) : ℝ :=
  deriv (fun s ↦ u s x) t + spatialDiv (fun z ↦ u t z • v t z) x -
    (S * ε * xi) * Δ (u t) x + (S * ε⁻¹ * xi⁻¹) * doubleWellDeriv (u t x)

theorem phaseFieldResidual_def {d : ℕ} (S xi ε : ℝ) (u : ℝ → ℝ^d → ℝ) (v : ℝ → ℝ^d → ℝ^d)
    (t : ℝ) (x : ℝ^d) : phaseFieldResidual S xi ε u v t x =
      deriv (fun s ↦ u s x) t + spatialDiv (fun z ↦ u t z • v t z) x -
        (S * ε * xi) * Δ (u t) x + (S * ε⁻¹ * xi⁻¹) * doubleWellDeriv (u t x) := rfl

/-- Non-dimensional Navier-slip boundary residual `v + ε λ ∂_n v_t`. -/
@[expose] def slipBCResidual {d : ℕ} (slip ε : ℝ) (v : ℝ^d → ℝ^d) (n x : ℝ^d) : ℝ^d :=
  v x + (ε * slip) • tangentialNormalDeriv v n x

theorem slipBCResidual_def {d : ℕ} (slip ε : ℝ) (v : ℝ^d → ℝ^d) (n x : ℝ^d) :
    slipBCResidual slip ε v n x = v x + (ε * slip) • tangentialNormalDeriv v n x := rfl

/-- Non-dimensional contact-angle boundary residual `∂_n u + ε⁻¹ ξ⁻¹ cos θ_eq √(2 P(u))`. -/
@[expose] def contactAngleBCResidual {d : ℕ} (xi thetaEq ε : ℝ) (u : ℝ^d → ℝ) (n x : ℝ^d) :
    ℝ :=
  TauCeti.Manifold.normalDeriv (fun _ ↦ n) u x +
    ε⁻¹ * xi⁻¹ * Real.cos thetaEq * Real.sqrt (2 * doubleWell (u x))

theorem contactAngleBCResidual_def {d : ℕ} (xi thetaEq ε : ℝ) (u : ℝ^d → ℝ) (n x : ℝ^d) :
    contactAngleBCResidual xi thetaEq ε u n x =
      TauCeti.Manifold.normalDeriv (fun _ ↦ n) u x +
        ε⁻¹ * xi⁻¹ * Real.cos thetaEq * Real.sqrt (2 * doubleWell (u x)) := rfl

end Residuals

/-! ### 2. Mass Balance Asymptotic Expansion -/

section MassExpansion
variable {d : ℕ}

/-- Exact Laurent-polynomial expansion of the non-dimensional mass balance evaluated along
`(twoScaleField ε u₀ u₁, twoScaleField ε v₀ v₁)` for `ε ≠ 0`. -/
theorem mass_asymptotic_expansion {R ε : ℝ} (hε : ε ≠ 0) {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ}
    {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x : ℝ^d}
    (hu₀ : DifferentiableAt ℝ (uncurry (u₀ t)) (x, ε⁻¹ • x))
    (hu₁ : DifferentiableAt ℝ (uncurry (u₁ t)) (x, ε⁻¹ • x))
    (hv₀ : DifferentiableAt ℝ (uncurry (v₀ t)) (x, ε⁻¹ • x))
    (hv₁ : DifferentiableAt ℝ (uncurry (v₁ t)) (x, ε⁻¹ • x))
    (hu₀t : DifferentiableAt ℝ (fun s ↦ u₀ s x (ε⁻¹ • x)) t)
    (hu₁t : DifferentiableAt ℝ (fun s ↦ u₁ s x (ε⁻¹ • x)) t) : let y := ε⁻¹ • x
    massResidual R (twoScaleField ε u₀ u₁) (twoScaleField ε v₀ v₁) t x =
      ε⁻¹ * spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₀ t x z) y +
      (deriv (fun s ↦ dimlessLinearProp R (u₀ s x y)) t +
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₁ t x z +
          (u₁ t x z * (R - 1)) • v₀ t x z) y +
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t z y) • v₀ t z y) x) +
      ε * (deriv (fun s ↦ u₁ s x y * (R - 1)) t +
        spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t z y) • v₁ t z y +
          (u₁ t z y * (R - 1)) • v₀ t z y) x +
        spatialDiv (fun z ↦ (u₁ t x z * (R - 1)) • v₁ t x z) y) +
      ε ^ 2 * spatialDiv (fun z ↦ (u₁ t z y * (R - 1)) • v₁ t z y) x := by
  intro y; rw [massResidual_def]
  have hdt : deriv (fun s ↦ dimlessLinearProp R (twoScaleField ε u₀ u₁ s x)) t =
      deriv (fun s ↦ dimlessLinearProp R (u₀ s x y)) t +
        ε * deriv (fun s ↦ u₁ s x y * (R - 1)) t := by
    have h1 := (hasDerivAt_dimlessLinearProp R (u₀ t x y)).scomp t hu₀t.hasDerivAt
    have hs := (hasDerivAt_dimlessLinearProp R (u₀ t x y + ε * u₁ t x y)).scomp t
      (hu₀t.hasDerivAt.fun_add (hu₁t.hasDerivAt.const_mul ε))
    simp only [twoScaleField_apply, smul_eq_mul, Function.comp_def] at h1 hs ⊢
    rw [hs.deriv, h1.deriv, (hu₁t.hasDerivAt.mul_const (R - 1)).deriv]; ring
  let F₀ : ℝ^d → ℝ^d → ℝ^d := fun z w ↦ dimlessLinearProp R (u₀ t z w) • v₀ t z w
  let F₁ : ℝ^d → ℝ^d → ℝ^d :=
    fun z w ↦ dimlessLinearProp R (u₀ t z w) • v₁ t z w + (u₁ t z w * (R - 1)) • v₀ t z w
  let F₂ : ℝ^d → ℝ^d → ℝ^d := fun z w ↦ (u₁ t z w * (R - 1)) • v₁ t z w
  have hdρ₀ : DifferentiableAt ℝ (uncurry fun z w ↦ dimlessLinearProp R (u₀ t z w)) (x, y) :=
    ((contDiff_dimlessLinearProp R).differentiable (by simp) _).comp (x, y) hu₀
  have hdρ₁ := hu₁.mul_const (R - 1)
  have hflux : (fun z ↦ dimlessLinearProp R (twoScaleField ε u₀ u₁ t z) •
        twoScaleField ε v₀ v₁ t z) =
      fun z ↦ twoScaleEval ε F₀ z + (ε • twoScaleEval ε F₁ z + ε ^ 2 • twoScaleEval ε F₂ z) := by
    funext z; ext i; simp only [twoScaleField_apply, twoScaleEval_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, F₀, F₁, F₂]
    rw [show dimlessLinearProp R (u₀ t z (ε⁻¹ • z) + ε * u₁ t z (ε⁻¹ • z)) =
      dimlessLinearProp R (u₀ t z (ε⁻¹ • z)) + ε * (u₁ t z (ε⁻¹ • z) * (R - 1)) by
      simpa [twoTermExpand_real] using dimlessLinearProp_twoTermExpand R _ _ ε]; ring
  rw [hdt, hflux, spatialDiv_twoScale_poly3 hε (hdρ₀.smul hv₀)
    ((hdρ₀.smul hv₁).fun_add (hdρ₁.smul hv₀)) (hdρ₁.smul hv₁)]; simp only [F₀, F₁, F₂]; ring

/-- `HasDerivAt` coefficient extraction at `δ = 0` for the `δ`-rescaled formal two-scale mass
expansion at fixed `(t, x, y)`. -/
theorem mass_formal_hasDerivAt (R : ℝ) (u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ)
    (v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d) (t : ℝ) (x y : ℝ^d) :
    let cNeg1 := spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₀ t x z) y
    let c0 := deriv (fun s ↦ dimlessLinearProp R (u₀ s x y)) t +
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₁ t x z +
        (u₁ t x z * (R - 1)) • v₀ t x z) y +
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t z y) • v₀ t z y) x
    let c1 := deriv (fun s ↦ u₁ s x y * (R - 1)) t +
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t z y) • v₁ t z y +
        (u₁ t z y * (R - 1)) • v₀ t z y) x +
      spatialDiv (fun z ↦ (u₁ t x z * (R - 1)) • v₁ t x z) y
    let c2 := spatialDiv (fun z ↦ (u₁ t z y * (R - 1)) • v₁ t z y) x
    let P : ℝ → ℝ := fun δ ↦ cNeg1 + δ * c0 + δ ^ 2 * c1 + δ ^ 3 * c2
    P 0 = cNeg1 ∧ HasDerivAt P c0 0 := by
  intro cNeg1 c0 c1 c2 P; refine ⟨by simp [P], ?_⟩
  rw [show P = fun δ ↦ cNeg1 + δ • c0 + δ ^ 2 • (c1 + δ * c2) from
    funext fun δ ↦ by simp only [P, smul_eq_mul]; ring]
  exact hasDerivAt_twoTerm_add_sq_smul cNeg1 c0 (by fun_prop)

end MassExpansion

/-! ### 3. Phase-Field Asymptotic Expansion and Eq. (21c) Erratum Witness -/

section PhaseFieldExpansion
variable {d : ℕ}

/-- Explicit higher-order (`O(ε¹)` after factoring `ε`) remainder of the two-scale phase-field
expansion along `(u₀ + ε u₁, v₀ + ε v₁)`. -/
@[expose] def phaseFieldHigherOrder (S xi : ℝ) (u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ)
    (v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d) (ε t : ℝ) (x y : ℝ^d) : ℝ :=
  (deriv (fun s ↦ u₁ s x y) t +
    spatialDiv (fun z ↦ u₀ t z y • v₁ t z y + u₁ t z y • v₀ t z y) x +
    spatialDiv (fun z ↦ u₁ t x z • v₁ t x z) y -
    (S * xi) * (Δ (fun z ↦ u₀ t z y) x + 2 * mixedLaplacian (u₁ t) x y) +
    (S * xi⁻¹) * (48 * (2 * u₀ t x y - 1) * u₁ t x y ^ 2)) +
  ε * (spatialDiv (fun z ↦ u₁ t z y • v₁ t z y) x -
    (S * xi) * Δ (fun z ↦ u₁ t z y) x + (S * xi⁻¹) * (32 * u₁ t x y ^ 3))

/-- Exact Laurent-polynomial expansion of the non-dimensional phase-field equation evaluated along
`(twoScaleField ε u₀ u₁, twoScaleField ε v₀ v₁)` for `ε ≠ 0`. -/
theorem phaseField_asymptotic_expansion {S xi ε : ℝ} (hε : ε ≠ 0)
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x : ℝ^d}
    (hu₀ : ContDiffAt ℝ 2 (uncurry (u₀ t)) (x, ε⁻¹ • x))
    (hu₁ : ContDiffAt ℝ 2 (uncurry (u₁ t)) (x, ε⁻¹ • x))
    (hv₀ : DifferentiableAt ℝ (uncurry (v₀ t)) (x, ε⁻¹ • x))
    (hv₁ : DifferentiableAt ℝ (uncurry (v₁ t)) (x, ε⁻¹ • x))
    (hu₀t : DifferentiableAt ℝ (fun s ↦ u₀ s x (ε⁻¹ • x)) t)
    (hu₁t : DifferentiableAt ℝ (fun s ↦ u₁ s x (ε⁻¹ • x)) t) : let y := ε⁻¹ • x
    phaseFieldResidual S xi ε (twoScaleField ε u₀ u₁) (twoScaleField ε v₀ v₁) t x =
      ε⁻¹ * (spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y -
        (S * xi) * Δ (u₀ t x) y + (S * xi⁻¹) * doubleWellDeriv (u₀ t x y)) +
      (deriv (fun s ↦ u₀ s x y) t +
        spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
        spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
        (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
        (S * xi) * (2 * mixedLaplacian (u₀ t) x y + Δ (u₁ t x) y)) +
      ε * phaseFieldHigherOrder S xi u₀ u₁ v₀ v₁ ε t x y := by
  intro y; rw [phaseFieldResidual_def]
  have hdt : deriv (fun s ↦ twoScaleField ε u₀ u₁ s x) t =
      deriv (fun s ↦ u₀ s x y) t + ε * deriv (fun s ↦ u₁ s x y) t := by
    rw [show (fun s ↦ twoScaleField ε u₀ u₁ s x) = fun s ↦ u₀ s x y + ε * u₁ s x y from rfl,
      (hu₀t.hasDerivAt.fun_add (hu₁t.hasDerivAt.const_mul ε)).deriv]
  let F₀ : ℝ^d → ℝ^d → ℝ^d := fun z w ↦ u₀ t z w • v₀ t z w
  let F₁ : ℝ^d → ℝ^d → ℝ^d := fun z w ↦ u₀ t z w • v₁ t z w + u₁ t z w • v₀ t z w
  let F₂ : ℝ^d → ℝ^d → ℝ^d := fun z w ↦ u₁ t z w • v₁ t z w
  have hu₀d := hu₀.differentiableAt (by norm_num); have hu₁d := hu₁.differentiableAt (by norm_num)
  have hadv : (fun z ↦ twoScaleField ε u₀ u₁ t z • twoScaleField ε v₀ v₁ t z) =
      fun z ↦ twoScaleEval ε F₀ z + (ε • twoScaleEval ε F₁ z + ε ^ 2 • twoScaleEval ε F₂ z) := by
    funext z; ext i; simp only [twoScaleField_apply, twoScaleEval_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, F₀, F₁, F₂]; ring
  have hdiag_cd : ContDiffAt ℝ ∞ (fun z : ℝ^d ↦ (z, ε⁻¹ • z)) x :=
    contDiffAt_id.prodMk (contDiffAt_id.const_smul ε⁻¹)
  have hU₀_cd : ContDiffAt ℝ 2 (twoScaleEval ε (u₀ t)) x := by
    change ContDiffAt ℝ 2 (uncurry (u₀ t) ∘ fun z ↦ (z, ε⁻¹ • z)) x
    exact hu₀.comp x (hdiag_cd.of_le (by simp))
  have hU₁_cd : ContDiffAt ℝ 2 (twoScaleEval ε (u₁ t)) x := by
    change ContDiffAt ℝ 2 (uncurry (u₁ t) ∘ fun z ↦ (z, ε⁻¹ • z)) x
    exact hu₁.comp x (hdiag_cd.of_le (by simp))
  have hU_lap : Δ (twoScaleField ε u₀ u₁ t) x =
      Δ (twoScaleEval ε (u₀ t)) x + ε * Δ (twoScaleEval ε (u₁ t)) x := by
    have heq : twoScaleField ε u₀ u₁ t =
        twoScaleEval ε (u₀ t) + fun z ↦ ε • twoScaleEval ε (u₁ t) z := rfl
    have hU1s : ContDiffAt ℝ 2 (fun z ↦ ε • twoScaleEval ε (u₁ t) z) x := hU₁_cd.const_smul ε
    have hsm : Δ (fun z ↦ ε • twoScaleEval ε (u₁ t) z) x = ε * Δ (twoScaleEval ε (u₁ t)) x :=
      InnerProductSpace.laplacian_smul ε hU₁_cd
    rw [heq, hU₀_cd.laplacian_add hU1s, hsm]
  have hdw : doubleWellDeriv (twoScaleField ε u₀ u₁ t x) =
      doubleWellDeriv (u₀ t x y) + ε * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) +
        ε ^ 2 * (48 * (2 * u₀ t x y - 1) * u₁ t x y ^ 2 + 32 * ε * u₁ t x y ^ 3) := by
    simpa only [twoScaleField_apply, smul_eq_mul, twoTermExpand_real] using
      doubleWellDeriv_twoTermExpand (u₀ t x y) (u₁ t x y) ε
  rw [hdt, hadv, spatialDiv_twoScale_poly3 hε (hu₀d.smul hv₀)
      ((hu₀d.smul hv₁).fun_add (hu₁d.smul hv₀)) (hu₁d.smul hv₁),
    hU_lap, laplacian_twoScaleEval ε hu₀, laplacian_twoScaleEval ε hu₁, hdw]
  dsimp only [y, F₀, F₁, F₂]; simp only [smul_eq_mul, phaseFieldHigherOrder]; field_simp; ring

/-- Variant of `phaseField_asymptotic_expansion` writing `2 * mixedLaplacian` as
`∇_x · (∇_y u₀) + ∇_y · (∇_x u₀)`. -/
theorem phaseField_asymptotic_expansion_divGrad {S xi ε : ℝ} (hε : ε ≠ 0)
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x : ℝ^d}
    (hu₀ : ContDiffAt ℝ 2 (uncurry (u₀ t)) (x, ε⁻¹ • x))
    (hu₁ : ContDiffAt ℝ 2 (uncurry (u₁ t)) (x, ε⁻¹ • x))
    (hv₀ : DifferentiableAt ℝ (uncurry (v₀ t)) (x, ε⁻¹ • x))
    (hv₁ : DifferentiableAt ℝ (uncurry (v₁ t)) (x, ε⁻¹ • x))
    (hu₀t : DifferentiableAt ℝ (fun s ↦ u₀ s x (ε⁻¹ • x)) t)
    (hu₁t : DifferentiableAt ℝ (fun s ↦ u₁ s x (ε⁻¹ • x)) t) : let y := ε⁻¹ • x
    phaseFieldResidual S xi ε (twoScaleField ε u₀ u₁) (twoScaleField ε v₀ v₁) t x =
      ε⁻¹ * (spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y -
        (S * xi) * Δ (u₀ t x) y + (S * xi⁻¹) * doubleWellDeriv (u₀ t x y)) +
      (deriv (fun s ↦ u₀ s x y) t +
        spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
        spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
        (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
        (S * xi) * (spatialDiv (fun z ↦ spatialGrad (fun w ↦ u₀ t z w) y) x +
          spatialDiv (fun w ↦ spatialGrad (fun z ↦ u₀ t z w) x) y + Δ (u₁ t x) y)) +
      ε * phaseFieldHigherOrder S xi u₀ u₁ v₀ v₁ ε t x y := by
  intro y; rw [phaseField_asymptotic_expansion hε hu₀ hu₁ hv₀ hv₁ hu₀t hu₁t,
    two_mul_mixedLaplacian_eq_spatialDiv_spatialGrad hu₀]

/-- `HasDerivAt` coefficient extraction at `δ = 0` for the `δ`-rescaled formal two-scale
phase-field expansion at fixed `(t, x, y)`. -/
theorem phaseField_formal_hasDerivAt (S xi : ℝ) (u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ)
    (v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d) (t : ℝ) (x y : ℝ^d) :
    let cNeg1 := spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y -
      (S * xi) * Δ (u₀ t x) y + (S * xi⁻¹) * doubleWellDeriv (u₀ t x y)
    let c0 := deriv (fun s ↦ u₀ s x y) t +
      spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
      spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
      (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
      (S * xi) * (2 * mixedLaplacian (u₀ t) x y + Δ (u₁ t x) y)
    let P : ℝ → ℝ := fun δ ↦ cNeg1 + δ * c0 +
      δ ^ 2 * phaseFieldHigherOrder S xi u₀ u₁ v₀ v₁ δ t x y
    P 0 = cNeg1 ∧ HasDerivAt P c0 0 := by
  intro cNeg1 c0 P; refine ⟨by simp [P], ?_⟩
  rw [show P = fun δ ↦ cNeg1 + δ • c0 + δ ^ 2 • phaseFieldHigherOrder S xi u₀ u₁ v₀ v₁ δ t x y from
    funext fun δ ↦ by simp only [P, smul_eq_mul]]
  exact hasDerivAt_twoTerm_add_sq_smul cNeg1 c0 (by unfold phaseFieldHigherOrder; fun_prop)

/-- Erratum discrepancy for Eq. (21c) (`\label{eq:expansions_pf_-1}`, line 682): the printed
`ε⁰` bracket using `∇_y^2 u_0` differs from the actual `ε⁰` term using `∇_y^2 u_1` whenever
`S ≠ 0`, `xi ≠ 0`, and `Δ (u₁ t x) y ≠ Δ (u₀ t x) y`. -/
theorem phaseField_eq21_printed_ne_actual {S xi : ℝ} (hS : S ≠ 0) (hxi : xi ≠ 0)
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x y : ℝ^d}
    (hΔ : Δ (u₁ t x) y ≠ Δ (u₀ t x) y) :
    let actualZero := deriv (fun s ↦ u₀ s x y) t +
      spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
      spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
      (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
      (S * xi) * (2 * mixedLaplacian (u₀ t) x y + Δ (u₁ t x) y)
    let printedZero := deriv (fun s ↦ u₀ s x y) t +
      spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
      spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x +
      (S * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y)) -
      (S * xi) * (2 * mixedLaplacian (u₀ t) x y + Δ (u₀ t x) y)
    printedZero ≠ actualZero := by
  intro actualZero printedZero heq; apply hΔ
  have hsub : printedZero - actualZero = (S * xi) * (Δ (u₁ t x) y - Δ (u₀ t x) y) := by
    simp only [printedZero, actualZero]; ring
  rw [heq, sub_self, eq_comm, mul_eq_zero] at hsub
  exact sub_eq_zero.mp (hsub.resolve_left (mul_ne_zero hS hxi))

/-- Concrete `d = 2` non-degenerate witness using `benchmarkFluidProperties` showing the printed
Eq. (21c) `ε⁰` expression differs from the true `ε⁰` phase-field coefficient. -/
theorem phaseField_eq21_erratum_witness :
    let S := (benchmarkFluidProperties).σ; let xi := (benchmarkFluidProperties).ξ
    let u₀ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun _ _ _ ↦ 0
    let u₁ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun _ _ y ↦ (1 / 2 : ℝ) * ‖y‖ ^ 2
    let v₀ : ℝ → ℝ^2 → ℝ^2 → ℝ^2 := fun _ _ _ ↦ 0
    let v₁ : ℝ → ℝ^2 → ℝ^2 → ℝ^2 := fun _ _ _ ↦ 0
    let x : ℝ^2 := 0; let y : ℝ^2 := 0
    let actualZero := deriv (fun s ↦ u₀ s x y) 0 +
      spatialDiv (fun z ↦ u₀ 0 x z • v₁ 0 x z + u₁ 0 x z • v₀ 0 x z) y +
      spatialDiv (fun z ↦ u₀ 0 z y • v₀ 0 z y) x +
      (S * xi⁻¹) * (u₁ 0 x y * doubleWellSecondDeriv (u₀ 0 x y)) -
      (S * xi) * (2 * mixedLaplacian (u₀ 0) x y + Δ (u₁ 0 x) y)
    let printedZero := deriv (fun s ↦ u₀ s x y) 0 +
      spatialDiv (fun z ↦ u₀ 0 x z • v₁ 0 x z + u₁ 0 x z • v₀ 0 x z) y +
      spatialDiv (fun z ↦ u₀ 0 z y • v₀ 0 z y) x +
      (S * xi⁻¹) * (u₁ 0 x y * doubleWellSecondDeriv (u₀ 0 x y)) -
      (S * xi) * (2 * mixedLaplacian (u₀ 0) x y + Δ (u₀ 0 x) y)
    actualZero = -(1 / 5 : ℝ) ∧ printedZero = 0 ∧ printedZero ≠ actualZero := by
  intro S xi u₀ u₁ v₀ v₁ x y actualZero printedZero
  have hS : S = 1 := rfl; have hxi : xi = 1 / 10 := rfl
  have hΔ0 : Δ (u₀ 0 x) y = 0 := by
    rw [show u₀ 0 x = fun _ ↦ 0 from rfl]; exact congrFun InnerProductSpace.laplacian_const y
  have hΔ1 : Δ (u₁ 0 x) y = 2 := by
    rw [show u₁ 0 x = (1 / 2 : ℝ) • fun z : ℝ^2 ↦ ‖z‖ ^ 2 from rfl,
      InnerProductSpace.laplacian_smul (1 / 2 : ℝ) ((contDiff_norm_sq ℝ).contDiffAt.of_le le_top),
      TauCeti.laplacian_norm_sq, finrank_euclideanSpace_fin]; norm_num
  have hd0 : deriv (fun s ↦ u₀ s x y) 0 = 0 := by
    rw [show (fun s ↦ u₀ s x y) = fun _ ↦ 0 from rfl]; exact deriv_const 0 0
  have hdiv1 : spatialDiv (fun z ↦ u₀ 0 x z • v₁ 0 x z + u₁ 0 x z • v₀ 0 x z) y = 0 := by
    rw [show (fun z ↦ u₀ 0 x z • v₁ 0 x z + u₁ 0 x z • v₀ 0 x z) = 0 from by
      funext z; simp [u₀, v₀, v₁]]; simp [spatialDiv_apply]
  have hdiv2 : spatialDiv (fun z ↦ u₀ 0 z y • v₀ 0 z y) x = 0 := by
    rw [show (fun z ↦ u₀ 0 z y • v₀ 0 z y) = 0 from by funext z; simp [u₀, v₀]]
    simp [spatialDiv_apply]
  have hmix : mixedLaplacian (u₀ 0) x y = 0 := by
    rw [mixedLaplacian_apply]; simp_rw [show ∀ (i : Fin 2) (z : ℝ^2),
      partialDeriv i (fun w ↦ u₀ 0 z w) y = 0 from fun i _ ↦ partialDeriv_const i 0 y]
    exact Finset.sum_eq_zero fun i _ ↦ partialDeriv_const i 0 x
  have hu1 : u₁ 0 x y = 0 := by simp [u₁, y]
  have ha : actualZero = -(1 / 5 : ℝ) := by
    dsimp only [actualZero]; rw [hd0, hdiv1, hdiv2, hu1, hmix, hΔ1, hS, hxi]; norm_num
  have hp : printedZero = 0 := by
    dsimp only [printedZero]; rw [hd0, hdiv1, hdiv2, hu1, hmix, hΔ0, hS, hxi]; norm_num
  exact ⟨ha, hp, by rw [ha, hp]; norm_num⟩

end PhaseFieldExpansion

/-! ### 4. Boundary Condition Asymptotic Expansions -/

section BoundaryExpansions
variable {d : ℕ}

/-- Exact asymptotic expansion of the non-dimensional Navier-slip boundary condition. -/
theorem slipBC_asymptotic_expansion {slip ε : ℝ} (hε : ε ≠ 0) {v₀ v₁ : ℝ^d → ℝ^d → ℝ^d}
    {n x : ℝ^d} (hv₀ : DifferentiableAt ℝ (uncurry v₀) (x, ε⁻¹ • x))
    (hv₁ : DifferentiableAt ℝ (uncurry v₁) (x, ε⁻¹ • x)) : let y := ε⁻¹ • x
    slipBCResidual slip ε (twoScaleEval ε (fun z w ↦ twoTermExpand ε (v₀ z w) (v₁ z w))) n x =
      (v₀ x y + slip • tangentialNormalDeriv (v₀ x) n y) +
      ε • (v₁ x y + slip • (tangentialNormalDeriv (fun z ↦ v₀ z y) n x +
        tangentialNormalDeriv (v₁ x) n y)) +
      ε ^ 2 • (slip • tangentialNormalDeriv (fun z ↦ v₁ z y) n x) := by
  intro y; rw [slipBCResidual_def]
  have hV : twoScaleEval ε (fun z w ↦ twoTermExpand ε (v₀ z w) (v₁ z w)) =
      fun z ↦ twoScaleEval ε v₀ z + ε • twoScaleEval ε v₁ z := rfl
  have hd0 := differentiableAt_twoScaleEval hv₀
  have hd1 := differentiableAt_twoScaleEval hv₁
  have hadd : tangentialNormalDeriv (fun z ↦ twoScaleEval ε v₀ z + ε • twoScaleEval ε v₁ z) n x =
      tangentialNormalDeriv (twoScaleEval ε v₀) n x +
        ε • tangentialNormalDeriv (twoScaleEval ε v₁) n x := by
    have hsm : DifferentiableAt ℝ (fun z ↦ ε • twoScaleEval ε v₁ z) x := hd1.const_smul ε
    have hfd : fderiv ℝ (fun z ↦ ε • twoScaleEval ε v₁ z) x = ε • fderiv ℝ (twoScaleEval ε v₁) x :=
      (hd1.hasFDerivAt.const_smul ε).fderiv
    rw [tangentialNormalDeriv_eq_tangentialVel_normalDerivVec (hd0.fun_add hsm),
      tangentialNormalDeriv_eq_tangentialVel_normalDerivVec hd0,
      tangentialNormalDeriv_eq_tangentialVel_normalDerivVec hd1, normalDerivVec_def,
      normalDerivVec_def, normalDerivVec_def, fderiv_fun_add hd0 hsm, hfd, add_apply, smul_apply,
      tangentialVel_add, tangentialVel_smul]
  rw [hV, hadd, tangentialNormalDeriv_twoScaleEval ε hv₀, tangentialNormalDeriv_twoScaleEval ε hv₁]
  dsimp only [y]; ext i
  simp only [twoScaleEval_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; field_simp; ring

/-- Asymptotic expansion of the non-dimensional contact-angle boundary condition on `[0, 1]`. -/
theorem contactAngleBC_asymptotic_expansion {xi thetaEq ε : ℝ} (hε : ε ≠ 0)
    {u₀ u₁ : ℝ^d → ℝ^d → ℝ} {n x : ℝ^d}
    (hu₀ : DifferentiableAt ℝ (uncurry u₀) (x, ε⁻¹ • x))
    (hu₁ : DifferentiableAt ℝ (uncurry u₁) (x, ε⁻¹ • x))
    (hu₀_mem : u₀ x (ε⁻¹ • x) ∈ Set.Icc 0 1)
    (hu_mem : twoTermExpand ε (u₀ x (ε⁻¹ • x)) (u₁ x (ε⁻¹ • x)) ∈ Set.Icc 0 1) : let y := ε⁻¹ • x
    contactAngleBCResidual xi thetaEq ε
        (twoScaleEval ε (fun z w ↦ twoTermExpand ε (u₀ z w) (u₁ z w))) n x =
      ε⁻¹ * (TauCeti.Manifold.normalDeriv (fun _ ↦ n) (u₀ x) y +
        xi⁻¹ * Real.cos thetaEq * Real.sqrt (2 * doubleWell (u₀ x y))) +
      (TauCeti.Manifold.normalDeriv (fun _ ↦ n) (fun z ↦ u₀ z y) x +
        TauCeti.Manifold.normalDeriv (fun _ ↦ n) (u₁ x) y +
        xi⁻¹ * Real.cos thetaEq * (4 * u₁ x y * (1 - 2 * u₀ x y))) +
      ε * (TauCeti.Manifold.normalDeriv (fun _ ↦ n) (fun z ↦ u₁ z y) x -
        xi⁻¹ * Real.cos thetaEq * (4 * u₁ x y ^ 2)) := by
  intro y; rw [contactAngleBCResidual_def]
  have hU : twoScaleEval ε (fun z w ↦ twoTermExpand ε (u₀ z w) (u₁ z w)) =
      fun z ↦ twoScaleEval ε u₀ z + ε * twoScaleEval ε u₁ z := rfl
  have hd0 := differentiableAt_twoScaleEval hu₀
  have hd1 := differentiableAt_twoScaleEval hu₁
  have hnd : TauCeti.Manifold.normalDeriv (fun _ ↦ n)
        (fun z ↦ twoScaleEval ε u₀ z + ε * twoScaleEval ε u₁ z) x =
      TauCeti.Manifold.normalDeriv (fun _ ↦ n) (twoScaleEval ε u₀) x +
        ε * TauCeti.Manifold.normalDeriv (fun _ ↦ n) (twoScaleEval ε u₁) x := by
    simp only [TauCeti.Manifold.normalDeriv_eq_inner_gradient, ← spatialGrad_eq_gradient,
      twoScale_spatialGrad_add hd0 (hd1.const_mul ε),
      twoScale_spatialGrad_const_smul ε hd1, inner_add_left, real_inner_smul_left]
  have hsqrt : Real.sqrt (2 * doubleWell (twoScaleEval ε u₀ x + ε * twoScaleEval ε u₁ x)) =
      Real.sqrt (2 * doubleWell (u₀ x y)) +
        ε * (4 * u₁ x y * (1 - 2 * u₀ x y)) - ε ^ 2 * (4 * u₁ x y ^ 2) := by
    simpa only [twoScaleEval_apply, twoTermExpand_real] using
      sqrt_two_mul_doubleWell_twoTermExpand hu₀_mem hu_mem
  rw [hU, hnd, normalDeriv_twoScaleEval ε hu₀, normalDeriv_twoScaleEval ε hu₁, hsqrt]
  dsimp only [y]; field_simp; ring

end BoundaryExpansions

/-! ### 5. Remark 1: Advection-Dominated Scaling (`S = ε * S₁`) -/

section RemarkOne
variable {d : ℕ}

/-- Remainder of the phase-field expansion under the advection-dominated scaling `S = ε * S₁`. -/
@[expose] def phaseFieldAdvDomHigherOrder (S₁ xi : ℝ) (u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ)
    (v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d) (ε t : ℝ) (x y : ℝ^d) : ℝ :=
  (deriv (fun s ↦ u₁ s x y) t +
    spatialDiv (fun z ↦ u₀ t z y • v₁ t z y + u₁ t z y • v₀ t z y) x +
    spatialDiv (fun z ↦ u₁ t x z • v₁ t x z) y -
    (S₁ * xi) * (2 * mixedLaplacian (u₀ t) x y + Δ (u₁ t x) y) +
    (S₁ * xi⁻¹) * (u₁ t x y * doubleWellSecondDeriv (u₀ t x y))) +
  ε * (-(S₁ * xi) * (Δ (fun z ↦ u₀ t z y) x + 2 * mixedLaplacian (u₁ t) x y) +
    spatialDiv (fun z ↦ u₁ t z y • v₁ t z y) x +
    (S₁ * xi⁻¹) * (48 * (2 * u₀ t x y - 1) * u₁ t x y ^ 2)) +
  ε ^ 2 * (-(S₁ * xi) * Δ (fun z ↦ u₁ t z y) x + (S₁ * xi⁻¹) * (32 * u₁ t x y ^ 3))

/-- Under `S = ε * S₁`, the phase-field expansion has vanishing `ε⁻²` term, leading `ε⁻¹` term
`div_y (u₀ v₀)` (Eq. 24), and `ε⁰` term combining advection, `∂_t u₀`, and diffusion/reaction. -/
theorem phaseField_advection_dominated_expansion {S₁ xi ε : ℝ} (hε : ε ≠ 0)
    {u₀ u₁ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ v₁ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x : ℝ^d}
    (hu₀ : ContDiffAt ℝ 2 (uncurry (u₀ t)) (x, ε⁻¹ • x))
    (hu₁ : ContDiffAt ℝ 2 (uncurry (u₁ t)) (x, ε⁻¹ • x))
    (hv₀ : DifferentiableAt ℝ (uncurry (v₀ t)) (x, ε⁻¹ • x))
    (hv₁ : DifferentiableAt ℝ (uncurry (v₁ t)) (x, ε⁻¹ • x))
    (hu₀t : DifferentiableAt ℝ (fun s ↦ u₀ s x (ε⁻¹ • x)) t)
    (hu₁t : DifferentiableAt ℝ (fun s ↦ u₁ s x (ε⁻¹ • x)) t) : let y := ε⁻¹ • x
    phaseFieldResidual (ε * S₁) xi ε (twoScaleField ε u₀ u₁) (twoScaleField ε v₀ v₁) t x =
      ε⁻¹ * spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y + (deriv (fun s ↦ u₀ s x y) t +
        spatialDiv (fun z ↦ u₀ t x z • v₁ t x z + u₁ t x z • v₀ t x z) y +
        spatialDiv (fun z ↦ u₀ t z y • v₀ t z y) x -
        (S₁ * xi) * Δ (u₀ t x) y + (S₁ * xi⁻¹) * doubleWellDeriv (u₀ t x y)) +
      ε * phaseFieldAdvDomHigherOrder S₁ xi u₀ u₁ v₀ v₁ ε t x y := by
  intro y; rw [phaseField_asymptotic_expansion hε hu₀ hu₁ hv₀ hv₁ hu₀t hu₁t]
  dsimp only [y]; simp only [phaseFieldHigherOrder, phaseFieldAdvDomHigherOrder]
  have h1 : ε⁻¹ * (spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) (ε⁻¹ • x) -
      (ε * S₁ * xi) * Δ (u₀ t x) (ε⁻¹ • x) +
      (ε * S₁ * xi⁻¹) * doubleWellDeriv (u₀ t x (ε⁻¹ • x))) =
      ε⁻¹ * spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) (ε⁻¹ • x) -
        (S₁ * xi) * Δ (u₀ t x) (ε⁻¹ • x) + (S₁ * xi⁻¹) * doubleWellDeriv (u₀ t x (ε⁻¹ • x)) := by
    calc _ = ε⁻¹ * spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) (ε⁻¹ • x) -
          (ε⁻¹ * ε) * (S₁ * xi) * Δ (u₀ t x) (ε⁻¹ • x) +
          (ε⁻¹ * ε) * (S₁ * xi⁻¹) * doubleWellDeriv (u₀ t x (ε⁻¹ • x)) := by ring
      _ = _ := by rw [inv_mul_cancel₀ hε, one_mul, one_mul]
  rw [h1]; ring

/-- Combining leading (`ε⁻¹`) mass balance with Eq. (24) `div_y (u₀ v₀) = 0` yields `div_y v₀ = 0`
for every density ratio `R : ℝ`. -/
theorem spatialDiv_v₀_eq_zero_of_mass_and_advection {R : ℝ} {u₀ : ℝ → ℝ^d → ℝ^d → ℝ}
    {v₀ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x y : ℝ^d}
    (hu₀ : DifferentiableAt ℝ (u₀ t x) y) (hv₀ : DifferentiableAt ℝ (v₀ t x) y)
    (hmass : spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₀ t x z) y = 0)
    (hadv : spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y = 0) : spatialDiv (v₀ t x) y = 0 := by
  have h1 : DifferentiableAt ℝ (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₀ t x z) y :=
    (((contDiff_dimlessLinearProp R).differentiable (by simp) _).comp y hu₀).smul hv₀
  have h2 : DifferentiableAt ℝ (fun z ↦ u₀ t x z • v₀ t x z) y := hu₀.smul hv₀
  have heq : v₀ t x = fun z ↦
      dimlessLinearProp R (u₀ t x z) • v₀ t x z - (R - 1) • (u₀ t x z • v₀ t x z) := by
    funext z; ext i; simp only [dimlessLinearProp_def, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have hsub : spatialDiv (v₀ t x) y =
      spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₀ t x z) y -
        (R - 1) * spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y := by
    conv_lhs => rw [heq]
    simp only [spatialDiv_apply, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have h1i : DifferentiableAt ℝ (fun z ↦ (dimlessLinearProp R (u₀ t x z) • v₀ t x z) i) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y h1
    have h2i : DifferentiableAt ℝ (fun z ↦ (u₀ t x z • v₀ t x z) i) y :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp y h2
    have hc : partialDeriv i ((R - 1) • fun z ↦ (u₀ t x z • v₀ t x z) i) y =
        (R - 1) * partialDeriv i (fun z ↦ (u₀ t x z • v₀ t x z) i) y := by
      change partialDeriv i (fun z ↦ (R - 1) • (u₀ t x z • v₀ t x z) i) y = _
      simpa only [smul_eq_mul] using partialDeriv_const_smul i (R - 1) h2i
    rw [show (fun z ↦ (dimlessLinearProp R (u₀ t x z) • v₀ t x z -
          (R - 1) • (u₀ t x z • v₀ t x z)) i) =
        fun z ↦ (dimlessLinearProp R (u₀ t x z) • v₀ t x z) i -
          ((R - 1) • fun z ↦ (u₀ t x z • v₀ t x z) i) z from rfl,
      partialDeriv_sub i h1i (h2i.const_smul (R - 1)), hc]
  rw [hsub, hmass, hadv, mul_zero, sub_zero]

/-- Flowline restriction (Eq. 25): when `div_y (u₀ v₀) = 0` and `div_y v₀ = 0`,
`⟪v₀ t x y, spatialGrad (u₀ t x) y⟫_ℝ = 0`. -/
theorem inner_v₀_spatialGrad_u₀_eq_zero {u₀ : ℝ → ℝ^d → ℝ^d → ℝ} {v₀ : ℝ → ℝ^d → ℝ^d → ℝ^d}
    {t : ℝ} {x y : ℝ^d} (hu₀ : DifferentiableAt ℝ (u₀ t x) y) (hv₀ : DifferentiableAt ℝ (v₀ t x) y)
    (hadv : spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y = 0) (hdiv : spatialDiv (v₀ t x) y = 0) :
    ⟪v₀ t x y, spatialGrad (u₀ t x) y⟫_ℝ = 0 := by
  have hprod := spatialDiv_smul hu₀ hv₀
  rw [hadv, hdiv, mul_zero, add_zero, real_inner_comm] at hprod; exact hprod.symm

/-- Flowline restriction (Eq. 25) derived jointly from leading mass and Eq. (24). -/
theorem inner_v₀_spatialGrad_u₀_eq_zero_of_mass_and_advection {R : ℝ} {u₀ : ℝ → ℝ^d → ℝ^d → ℝ}
    {v₀ : ℝ → ℝ^d → ℝ^d → ℝ^d} {t : ℝ} {x y : ℝ^d}
    (hu₀ : DifferentiableAt ℝ (u₀ t x) y) (hv₀ : DifferentiableAt ℝ (v₀ t x) y)
    (hmass : spatialDiv (fun z ↦ dimlessLinearProp R (u₀ t x z) • v₀ t x z) y = 0)
    (hadv : spatialDiv (fun z ↦ u₀ t x z • v₀ t x z) y = 0) :
    ⟪v₀ t x y, spatialGrad (u₀ t x) y⟫_ℝ = 0 :=
  inner_v₀_spatialGrad_u₀_eq_zero hu₀ hv₀ hadv
    (spatialDiv_v₀_eq_zero_of_mass_and_advection hu₀ hv₀ hmass hadv)

/-- Concrete `d = 2` witness demonstrating the Remark 1 order shift:
under `S = ε * S₁`, the `ε⁻²` coefficient vanishes identically (`0`), while the `ε⁻¹` coefficient
`div_y (u₀ v₀)` is nonzero (`2`), contradicting the printed `O(ε⁻²)` and `O(ε⁻¹)` orders. -/
theorem remark1_order_shift_witness : let S₁ : ℝ := 1; let xi := (benchmarkFluidProperties).ξ
    let u₀ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun _ _ _ ↦ 1; let u₁ : ℝ → ℝ^2 → ℝ^2 → ℝ := fun _ _ _ ↦ 0
    let v₀ : ℝ → ℝ^2 → ℝ^2 → ℝ^2 := fun _ _ y ↦ y; let v₁ : ℝ → ℝ^2 → ℝ^2 → ℝ^2 := fun _ _ _ ↦ 0
    let x : ℝ^2 := 0; ∀ ε : ℝ, ε ≠ 0 → ε ^ 2 * phaseFieldResidual (ε * S₁) xi ε
          (twoScaleField ε u₀ u₁) (twoScaleField ε v₀ v₁) 0 x = 2 * ε ∧
        ε * phaseFieldResidual (ε * S₁) xi ε
          (twoScaleField ε u₀ u₁) (twoScaleField ε v₀ v₁) 0 x = 2 ∧
        spatialDiv (fun z ↦ u₀ 0 x z • v₀ 0 x z) (ε⁻¹ • x) = 2 := by
  intro S₁ xi u₀ u₁ v₀ v₁ x ε hε
  have hdiv_u₀v₀ : spatialDiv (fun z ↦ u₀ 0 x z • v₀ 0 x z) (ε⁻¹ • x) = 2 := by
    have hc : ∀ i : Fin 2, partialDeriv i (fun z : ℝ^2 ↦ z i) (ε⁻¹ • x) = 1 := fun i ↦ by
      change partialDeriv i (EuclideanSpace.proj (𝕜 := ℝ) i) (ε⁻¹ • x) = 1
      rw [partialDeriv_clm]; simp
    simpa [u₀, v₀, spatialDiv_apply] using congrArg (fun s ↦ s)
      (by simp [spatialDiv_apply, hc] : spatialDiv (fun z : ℝ^2 ↦ z) (ε⁻¹ • x) = 2)
  have hu₀s : ContDiffAt ℝ 2 (uncurry (u₀ 0)) (x, ε⁻¹ • x) := contDiffAt_const
  have hu₁s : ContDiffAt ℝ 2 (uncurry (u₁ 0)) (x, ε⁻¹ • x) := contDiffAt_const
  have hv₀s : DifferentiableAt ℝ (uncurry (v₀ 0)) (x, ε⁻¹ • x) := differentiableAt_snd
  have hv₁s : DifferentiableAt ℝ (uncurry (v₁ 0)) (x, ε⁻¹ • x) := differentiableAt_const (0 : ℝ^2)
  have hu₀t : DifferentiableAt ℝ (fun s ↦ u₀ s x (ε⁻¹ • x)) 0 := differentiableAt_const (1 : ℝ)
  have hu₁t : DifferentiableAt ℝ (fun s ↦ u₁ s x (ε⁻¹ • x)) 0 := differentiableAt_const (0 : ℝ)
  have hexp := phaseField_advection_dominated_expansion (S₁ := S₁) (xi := xi) hε
    hu₀s hu₁s hv₀s hv₁s hu₀t hu₁t
  have hrest : deriv (fun s ↦ u₀ s x (ε⁻¹ • x)) 0 +
      spatialDiv (fun z ↦ u₀ 0 x z • v₁ 0 x z + u₁ 0 x z • v₀ 0 x z) (ε⁻¹ • x) +
      spatialDiv (fun z ↦ u₀ 0 z (ε⁻¹ • x) • v₀ 0 z (ε⁻¹ • x)) x -
      (S₁ * xi) * Δ (u₀ 0 x) (ε⁻¹ • x) + (S₁ * xi⁻¹) * doubleWellDeriv (u₀ 0 x (ε⁻¹ • x)) = 0 := by
    have hΔ0 : Δ (u₀ 0 x) (ε⁻¹ • x) = 0 := by
      rw [show u₀ 0 x = fun _ ↦ (1 : ℝ) from rfl]
      exact congrFun InnerProductSpace.laplacian_const _
    have hd : deriv (fun s ↦ u₀ s x (ε⁻¹ • x)) 0 = 0 := by
      rw [show (fun s ↦ u₀ s x (ε⁻¹ • x)) = fun _ ↦ 1 from rfl]; simp
    have h1 : spatialDiv (fun z ↦ u₀ 0 x z • v₁ 0 x z + u₁ 0 x z • v₀ 0 x z) (ε⁻¹ • x) = 0 := by
      rw [show (fun z ↦ u₀ 0 x z • v₁ 0 x z + u₁ 0 x z • v₀ 0 x z) = 0 from by
        funext z; simp [u₁, v₁]]; simp [spatialDiv_apply]
    have h2 : spatialDiv (fun z ↦ u₀ 0 z (ε⁻¹ • x) • v₀ 0 z (ε⁻¹ • x)) x = 0 := by
      rw [show (fun z ↦ u₀ 0 z (ε⁻¹ • x) • v₀ 0 z (ε⁻¹ • x)) = 0 from by
        funext z; simp [v₀, x]]; simp [spatialDiv_apply]
    rw [hd, h1, h2, hΔ0]; simp [u₀]
  have hho : phaseFieldAdvDomHigherOrder S₁ xi u₀ u₁ v₀ v₁ ε 0 x (ε⁻¹ • x) = 0 := by
    have hΔ1 : Δ (fun _ : ℝ^2 ↦ (1 : ℝ)) (0 : ℝ^2) = 0 :=
      congrFun InnerProductSpace.laplacian_const _
    have hΔ0 : Δ (fun _ : ℝ^2 ↦ (0 : ℝ)) (0 : ℝ^2) = 0 :=
      congrFun InnerProductSpace.laplacian_const _
    simp only [phaseFieldAdvDomHigherOrder, u₀, u₁, v₀, v₁, x]
    simp [spatialDiv_apply, mixedLaplacian_apply, hΔ1, hΔ0]
  rw [hexp, hdiv_u₀v₀, hrest, hho]; refine ⟨?_, ?_, rfl⟩ <;> [field_simp; field_simp] <;> ring

end RemarkOne

end Papers.arxiv_2306_17644
