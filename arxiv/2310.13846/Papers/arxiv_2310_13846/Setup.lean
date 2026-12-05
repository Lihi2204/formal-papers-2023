module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, "A stabilizing effect of
   advection on planar interfaces in singularly perturbed reaction-diffusion equations",
   arXiv:2310.13846, https://arxiv.org/abs/2310.13846v1, DOI: https://doi.org/10.1137/23m1610872.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.ParametricFDeriv

/-!
# Reaction-Diffusion-Advection Setup, Traveling-Wave Equations, and Nullcline Branches

Formalization of Sections 1 and 2.1 of Paul Carter, *A stabilizing effect of advection on planar
interfaces in singularly perturbed reaction-diffusion equations* (`arXiv:2310.13846`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* Partial derivatives & bivariate chain rule: `partialU`, `partialU_def`, `partialV`,
  `partialV_def`, `hasDerivAt_comp_pair`, `deriv_comp_pair`.
* 2D reaction-diffusion-advection PDE, differential flow, and co-moving frame:
  `laplacianXY`, `IsReactionDiffusionAdvectionSol`, `IsTwoAdvectionReactionDiffusionSol`,
  `isTwoAdvectionReactionDiffusionSol_iff`, `IsCoMovingReactionDiffusionAdvectionSol`,
  `isCoMovingReactionDiffusionAdvectionSol_iff`, `IsHomogeneousSteadyState`,
  `isReactionDiffusionAdvectionSol_const_iff`.
* Traveling-wave ODE & 4D fast system: `IsTravelingWaveODESol`, `IsFastTravelingWaveSol`,
  `isTravelingWaveODESol_iff_isFastTravelingWaveSol`, `isFastTravelingWaveSol_const_iff`,
  `isCoMovingReactionDiffusionAdvectionSol_travelingWave_iff`,
  `isReactionDiffusionAdvectionSol_travelingWave_iff`.
* Bistable steady states & nullcline branches: `IsBistableSteadyState`, `IsNullclineBranch`,
  `IsBistableNullclineBranches`, `deriv_of_isNullclineBranch`, `reducedSlowSlope`,
  `deriv_reducedSlowG_eq`, `deriv_reducedSlowG_neg`.

## Source correspondence

* `main.tex`:
  * §1 (`\label{eq:grda}`, lines 87–111): `IsReactionDiffusionAdvectionSol`,
    `IsTwoAdvectionReactionDiffusionSol`, `isTwoAdvectionReactionDiffusionSol_iff`,
    `IsHomogeneousSteadyState`, `isReactionDiffusionAdvectionSol_const_iff`.
  * §2.1 (`\label{sec:travelingwave_setup}`, lines 115–188):
    `IsCoMovingReactionDiffusionAdvectionSol`, `isCoMovingReactionDiffusionAdvectionSol_iff`,
    `IsTravelingWaveODESol`, `IsFastTravelingWaveSol`,
    `isTravelingWaveODESol_iff_isFastTravelingWaveSol`, `isFastTravelingWaveSol_const_iff`,
    `isCoMovingReactionDiffusionAdvectionSol_travelingWave_iff`,
    `isReactionDiffusionAdvectionSol_travelingWave_iff`, `IsBistableSteadyState`,
    `IsNullclineBranch`, `IsBistableNullclineBranches`, `deriv_of_isNullclineBranch`,
    `reducedSlowSlope`, `deriv_reducedSlowG_eq`, `deriv_reducedSlowG_neg`.

## Formalization Notes

None in the equations proved in this module (note the minor typographical swap
`f^\pm(U^\pm) = V^\pm` for `U^\pm = f^\pm(V^\pm)` in `main.tex:154`;
`IsBistableNullclineBranches` uses `fMin VMin = UMin` and `fPlus VPlus = UPlus` matching
`main.tex:345, 779`).
-/

@[expose] public section

namespace Papers.arxiv_2310_13846

open Filter Set Topology
open scoped ContDiff

/-! ### 1. Bivariate partial derivatives and chain rule -/

/-- Partial derivative of `F : ℝ × ℝ → ℝ` with respect to its first argument at `(u, v)`. -/
noncomputable def partialU (F : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ := deriv (fun s ↦ F (s, v)) u

/-- Defining equation for `partialU`. -/
theorem partialU_def (F : ℝ × ℝ → ℝ) (u v : ℝ) : partialU F u v = deriv (fun s ↦ F (s, v)) u :=
  rfl

/-- Partial derivative of `F : ℝ × ℝ → ℝ` with respect to its second argument at `(u, v)`. -/
noncomputable def partialV (F : ℝ × ℝ → ℝ) (u v : ℝ) : ℝ := deriv (fun s ↦ F (u, s)) v

/-- Defining equation for `partialV`. -/
theorem partialV_def (F : ℝ × ℝ → ℝ) (u v : ℝ) : partialV F u v = deriv (fun s ↦ F (u, s)) v :=
  rfl

@[simp]
theorem partialU_const (c u v : ℝ) : partialU (fun _ ↦ c) u v = 0 := by
  simp [partialU_def]

@[simp]
theorem partialV_const (c u v : ℝ) : partialV (fun _ ↦ c) u v = 0 := by
  simp [partialV_def]

@[simp]
theorem partialU_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (u v : ℝ) :
    partialU (fun p ↦ c * F p) u v = c * partialU F u v := by
  simp [partialU_def, deriv_const_mul_field]

@[simp]
theorem partialV_const_mul (c : ℝ) (F : ℝ × ℝ → ℝ) (u v : ℝ) :
    partialV (fun p ↦ c * F p) u v = c * partialV F u v := by
  simp [partialV_def, deriv_const_mul_field]

/-- Chain rule for a `C¹` function `F : ℝ × ℝ → ℝ` composed with differentiable `(u, v)`. -/
theorem hasDerivAt_comp_pair {F : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {u' v' ξ : ℝ}
    (hF : ContDiff ℝ 1 F) (hu : HasDerivAt u u' ξ) (hv : HasDerivAt v v' ξ) :
    HasDerivAt (fun s ↦ F (u s, v s))
      (partialU F (u ξ) (v ξ) * u' + partialV F (u ξ) (v ξ) * v') ξ := by
  have hFd : DifferentiableAt ℝ F (u ξ, v ξ) := (hF.differentiable one_ne_zero).differentiableAt
  have hcomp : HasDerivAt (fun s ↦ F (u s, v s)) (fderiv ℝ F (u ξ, v ξ) (u', v')) ξ := by
    simpa [Function.comp_def] using
      hFd.hasFDerivAt.comp_hasDerivAt ξ (hu.hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt
  have hU : fderiv ℝ F (u ξ, v ξ) (1, 0) = partialU F (u ξ) (v ξ) := by
    simpa [partialU_def, Function.uncurry_def] using
      (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun s t ↦ F (s, t)) hFd).deriv.symm
  have hV : fderiv ℝ F (u ξ, v ξ) (0, 1) = partialV F (u ξ) (v ξ) := by
    simpa [partialV_def, Function.uncurry_def] using
      (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun s t ↦ F (s, t)) hFd).deriv.symm
  refine hcomp.congr_deriv ?_
  have hsplit : (u', v') = u' • ((1 : ℝ), (0 : ℝ)) + v' • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  rw [hsplit, map_add, map_smul, map_smul, hU, hV, smul_eq_mul, smul_eq_mul, mul_comm u',
    mul_comm v']

/-- Derivative formula for a `C¹` function `F : ℝ × ℝ → ℝ` composed with differentiable `(u, v)`. -/
theorem deriv_comp_pair {F : ℝ × ℝ → ℝ} {u v : ℝ → ℝ} {ξ : ℝ}
    (hF : ContDiff ℝ 1 F) (hu : DifferentiableAt ℝ u ξ) (hv : DifferentiableAt ℝ v ξ) :
    deriv (fun s ↦ F (u s, v s)) ξ =
      partialU F (u ξ) (v ξ) * deriv u ξ + partialV F (u ξ) (v ξ) * deriv v ξ :=
  (hasDerivAt_comp_pair hF hu.hasDerivAt hv.hasDerivAt).deriv

/-! ### 2. 2D reaction-diffusion-advection PDE, differential flow, and co-moving frame -/

/-- Planar spatial Laplacian `U_{xx} + U_{yy}` of `U : ℝ → ℝ → ℝ → ℝ` at `(x, y, t)`. -/
noncomputable def laplacianXY (U : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) : ℝ :=
  iteratedDeriv 2 (fun s ↦ U s y t) x + iteratedDeriv 2 (fun s ↦ U x s t) y

/-- Defining equation for `laplacianXY`. -/
theorem laplacianXY_def (U : ℝ → ℝ → ℝ → ℝ) (x y t : ℝ) :
    laplacianXY U x y t =
      iteratedDeriv 2 (fun s ↦ U s y t) x + iteratedDeriv 2 (fun s ↦ U x s t) y := rfl

@[simp]
theorem laplacianXY_const (c x y t : ℝ) : laplacianXY (fun _ _ _ ↦ c) x y t = 0 := by
  simp [laplacianXY_def, iteratedDeriv_const]

/-- Classical `C²` solution predicate for the two-component reaction-diffusion-advection system
`U_t = ΔU + F(U, V)`, `V_t = (1 / δ²) ΔV + G(U, V) + ν V_x`. -/
def IsReactionDiffusionAdvectionSol (F G : ℝ × ℝ → ℝ) (δ ν : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
    ∀ x y t : ℝ,
      deriv (fun τ ↦ U x y τ) t = laplacianXY U x y t + F (U x y t, V x y t) ∧
      deriv (fun τ ↦ V x y τ) t =
        (1 / δ ^ 2) * laplacianXY V x y t + G (U x y t, V x y t) + ν * deriv (fun s ↦ V s y t) x

/-- Defining equation for `IsReactionDiffusionAdvectionSol`. -/
theorem isReactionDiffusionAdvectionSol_def (F G : ℝ × ℝ → ℝ) (δ ν : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) :
    IsReactionDiffusionAdvectionSol F G δ ν U V =
      (ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
        ∀ x y t : ℝ,
          deriv (fun τ ↦ U x y τ) t = laplacianXY U x y t + F (U x y t, V x y t) ∧
          deriv (fun τ ↦ V x y τ) t =
            (1 / δ ^ 2) * laplacianXY V x y t + G (U x y t, V x y t) +
              ν * deriv (fun s ↦ V s y t) x) := rfl

@[simp, grind =]
theorem isReactionDiffusionAdvectionSol_iff (F G : ℝ × ℝ → ℝ) (δ ν : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) :
    IsReactionDiffusionAdvectionSol F G δ ν U V ↔
      ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
        ∀ x y t : ℝ,
          deriv (fun τ ↦ U x y τ) t = laplacianXY U x y t + F (U x y t, V x y t) ∧
          deriv (fun τ ↦ V x y τ) t =
            (1 / δ ^ 2) * laplacianXY V x y t + G (U x y t, V x y t) +
              ν * deriv (fun s ↦ V s y t) x := Iff.rfl

/-- Classical `C²` solution predicate for the two-advection reaction-diffusion PDE with advection
terms `ν₁ U_x` and `ν₂ V_x`. -/
def IsTwoAdvectionReactionDiffusionSol (F G : ℝ × ℝ → ℝ) (δ ν₁ ν₂ : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
    ∀ x y t : ℝ,
      deriv (fun τ ↦ U x y τ) t =
        laplacianXY U x y t + F (U x y t, V x y t) + ν₁ * deriv (fun s ↦ U s y t) x ∧
      deriv (fun τ ↦ V x y τ) t =
        (1 / δ ^ 2) * laplacianXY V x y t + G (U x y t, V x y t) + ν₂ * deriv (fun s ↦ V s y t) x

/-- Defining equation for `IsTwoAdvectionReactionDiffusionSol`. -/
theorem isTwoAdvectionReactionDiffusionSol_def (F G : ℝ × ℝ → ℝ) (δ ν₁ ν₂ : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) :
    IsTwoAdvectionReactionDiffusionSol F G δ ν₁ ν₂ U V =
      (ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
        ∀ x y t : ℝ,
          deriv (fun τ ↦ U x y τ) t =
            laplacianXY U x y t + F (U x y t, V x y t) + ν₁ * deriv (fun s ↦ U s y t) x ∧
          deriv (fun τ ↦ V x y τ) t =
            (1 / δ ^ 2) * laplacianXY V x y t + G (U x y t, V x y t) +
              ν₂ * deriv (fun s ↦ V s y t) x) := rfl

@[simp, grind =]
theorem isTwoAdvectionReactionDiffusionSol_iff_def (F G : ℝ × ℝ → ℝ) (δ ν₁ ν₂ : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) :
    IsTwoAdvectionReactionDiffusionSol F G δ ν₁ ν₂ U V ↔
      ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
        ∀ x y t : ℝ,
          deriv (fun τ ↦ U x y τ) t =
            laplacianXY U x y t + F (U x y t, V x y t) + ν₁ * deriv (fun s ↦ U s y t) x ∧
          deriv (fun τ ↦ V x y τ) t =
            (1 / δ ^ 2) * laplacianXY V x y t + G (U x y t, V x y t) +
              ν₂ * deriv (fun s ↦ V s y t) x := Iff.rfl

private lemma contDiff_slice_x {W : ℝ → ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2)) (y t : ℝ) :
    ContDiff ℝ 2 (fun s ↦ W s y t) :=
  hW.comp (contDiff_id.prodMk (contDiff_const.prodMk contDiff_const))

private lemma contDiff_linear_shift_x {W : ℝ → ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2)) (σ a : ℝ) :
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ W (σ * (p.1 + a * p.2.2)) p.2.1 p.2.2) :=
  hW.comp
    ((contDiff_const.mul (contDiff_fst.add (contDiff_const.mul contDiff_snd.snd))).prodMk
      (contDiff_snd.fst.prodMk contDiff_snd.snd))

private lemma shift_x_pde_derivs {W : ℝ → ℝ → ℝ → ℝ}
    (hW : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ W p.1 p.2.1 p.2.2))
    {σ : ℝ} (hσ : σ ^ 2 = 1) (a : ℝ) {Worig : ℝ → ℝ → ℝ → ℝ}
    (hrec : ∀ x y t, Worig x y t = W (σ * (x + a * t)) y t) (x y t : ℝ) :
    deriv (fun τ ↦ Worig x y τ) t =
        σ * a * deriv (fun s ↦ W s y t) (σ * (x + a * t)) +
          deriv (fun τ ↦ W (σ * (x + a * t)) y τ) t ∧
      deriv (fun s ↦ Worig s y t) x = σ * deriv (fun s ↦ W s y t) (σ * (x + a * t)) ∧
      laplacianXY Worig x y t = laplacianXY W (σ * (x + a * t)) y t := by
  have hsl := contDiff_slice_x hW y t
  have hderiv1 : ∀ s y' t',
      deriv (fun r ↦ W (σ * (r + a * t')) y' t') s =
        σ * deriv (fun r ↦ W r y' t') (σ * (s + a * t')) := fun s y' t' ↦ by
    have hd := ((contDiff_slice_x hW y' t').differentiable (by norm_num)).differentiableAt
      (x := σ * (s + a * t'))
    have harg : HasDerivAt (fun r ↦ σ * (r + a * t')) σ s := by
      simpa [mul_one] using (((hasDerivAt_id' s).add_const (a * t')).const_mul σ)
    simpa [Function.comp_def, mul_comm σ] using (hd.hasDerivAt.comp s harg).deriv
  have heqW : Worig = fun s y' t' ↦ W (σ * (s + a * t')) y' t' :=
    funext fun s ↦ funext fun y' ↦ funext (hrec s y')
  refine ⟨?_, ?_, ?_⟩
  · let g : ℝ × ℝ → ℝ := fun q ↦ W q.1 y q.2
    have hgd : DifferentiableAt ℝ g (σ * (x + a * t), t) :=
      ((hW.comp (contDiff_fst.prodMk
        ((contDiff_const (c := y)).prodMk contDiff_snd))).differentiable
        (by norm_num)).differentiableAt
    have h1 : HasDerivAt (fun τ ↦ σ * (x + a * τ)) (σ * a) t := by
      simpa using ((hasDerivAt_const_mul a (x := t)).const_add x).const_mul σ
    have hcomp := hgd.hasFDerivAt.comp_hasDerivAt (f := fun τ ↦ (σ * (x + a * τ), τ)) t
      (h1.prodMk (hasDerivAt_id t))
    have hU : fderiv ℝ g (σ * (x + a * t), t) (1, 0) =
        deriv (fun s ↦ W s y t) (σ * (x + a * t)) := by
      simpa [g, Function.uncurry_def] using
        (TauCeti.hasDerivAt_parameterCurve_uncurry (u := fun s τ ↦ W s y τ) hgd).deriv.symm
    have hV : fderiv ℝ g (σ * (x + a * t), t) (0, 1) =
        deriv (fun τ ↦ W (σ * (x + a * t)) y τ) t := by
      simpa [g, Function.uncurry_def] using
        (TauCeti.hasDerivAt_timeSlice_uncurry (u := fun s τ ↦ W s y τ) hgd).deriv.symm
    have hsplit : (σ * a, (1 : ℝ)) =
        (σ * a) • ((1 : ℝ), (0 : ℝ)) + (1 : ℝ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    have hdt : HasDerivAt (fun τ ↦ W (σ * (x + a * τ)) y τ)
        (σ * a * deriv (fun s ↦ W s y t) (σ * (x + a * t)) +
          deriv (fun τ ↦ W (σ * (x + a * t)) y τ) t) t := by
      refine hcomp.congr_deriv ?_
      rw [hsplit, map_add, map_smul, map_smul, hU, hV, smul_eq_mul, smul_eq_mul, one_mul]
    rw [show (fun τ ↦ Worig x y τ) = fun τ ↦ W (σ * (x + a * τ)) y τ from
        funext fun τ ↦ hrec x y τ,
      hdt.deriv]
  · rw [heqW]; exact hderiv1 x y t
  · have h2 : iteratedDeriv 2 (fun s ↦ W (σ * (s + a * t)) y t) x =
        σ ^ 2 * iteratedDeriv 2 (fun r ↦ W r y t) (σ * (x + a * t)) := by
      rw [iteratedDeriv_succ, iteratedDeriv_one,
        show deriv (fun s ↦ W (σ * (s + a * t)) y t) =
          fun s ↦ σ * deriv (fun r ↦ W r y t) (σ * (s + a * t)) from funext fun s ↦ hderiv1 s y t,
        deriv_const_mul_field]
      have harg : HasDerivAt (fun s ↦ σ * (s + a * t)) σ x := by
        simpa [mul_one] using (((hasDerivAt_id' x).add_const (a * t)).const_mul σ)
      have hc := ((hsl.differentiable_deriv_two _).hasDerivAt.comp x harg).deriv
      rw [Function.comp_def] at hc; rw [hc, iteratedDeriv_succ, iteratedDeriv_one]; ring
    rw [heqW]; simp only [laplacianXY_def, h2, hσ, one_mul]

/-- Differential-flow reduction: for `0 < δ`, `(U, V)` solves `IsTwoAdvectionReactionDiffusionSol`
with advection speeds `(ν₁, ν₂)` if and only if `(Ũ, Ṽ)` obtained by shifting into the `ν₁` frame
and reflecting `x` when `ν₂ < ν₁` solves `IsReactionDiffusionAdvectionSol` with differential flow
`ν = |ν₁ - ν₂|`. -/
theorem isTwoAdvectionReactionDiffusionSol_iff (F G : ℝ × ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ν₁ ν₂ : ℝ) (U V : ℝ → ℝ → ℝ → ℝ) :
    IsTwoAdvectionReactionDiffusionSol F G δ ν₁ ν₂ U V ↔
      IsReactionDiffusionAdvectionSol F G δ |ν₁ - ν₂|
        (fun xt y t ↦ U ((if ν₁ ≤ ν₂ then (1 : ℝ) else -1) * xt - ν₁ * t) y t)
        (fun xt y t ↦ V ((if ν₁ ≤ ν₂ then (1 : ℝ) else -1) * xt - ν₁ * t) y t) := by
  have hδpos : 0 < δ := hδ
  let σ : ℝ := if ν₁ ≤ ν₂ then 1 else -1
  let Utilde : ℝ → ℝ → ℝ → ℝ := fun xt y t ↦ U (σ * xt - ν₁ * t) y t
  let Vtilde : ℝ → ℝ → ℝ → ℝ := fun xt y t ↦ V (σ * xt - ν₁ * t) y t
  have hσsq : σ ^ 2 = 1 := by dsimp [σ]; split_ifs <;> norm_num
  have hσabs : σ * (ν₂ - ν₁) = |ν₁ - ν₂| := by
    dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]; ring
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge h))]; ring
  have hrec : ∀ (W Wt : ℝ → ℝ → ℝ → ℝ), (∀ xt y t, Wt xt y t = W (σ * xt - ν₁ * t) y t) →
      ∀ x y t, W x y t = Wt (σ * (x + ν₁ * t)) y t := fun W Wt hWt x y t ↦ by
    rw [hWt, show σ * (σ * (x + ν₁ * t)) - ν₁ * t = x by
      calc σ * (σ * (x + ν₁ * t)) - ν₁ * t = σ ^ 2 * (x + ν₁ * t) - ν₁ * t := by ring
        _ = x := by rw [hσsq]; ring]
  have hU_rec := hrec U Utilde fun _ _ _ ↦ rfl
  have hV_rec := hrec V Vtilde fun _ _ _ ↦ rfl
  constructor
  · rintro ⟨hU_cd, hV_cd, hsol⟩
    have hUt_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Utilde p.1 p.2.1 p.2.2) :=
      hU_cd.comp (((contDiff_const.mul contDiff_fst).sub
        (contDiff_const.mul contDiff_snd.snd)).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd))
    have hVt_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Vtilde p.1 p.2.1 p.2.2) :=
      hV_cd.comp (((contDiff_const.mul contDiff_fst).sub
        (contDiff_const.mul contDiff_snd.snd)).prodMk (contDiff_snd.fst.prodMk contDiff_snd.snd))
    refine ⟨hUt_cd, hVt_cd, fun xt y t ↦ ?_⟩
    set x : ℝ := σ * xt - ν₁ * t
    have hx_eq : σ * (x + ν₁ * t) = xt := by
      calc σ * (σ * xt - ν₁ * t + ν₁ * t) = σ ^ 2 * xt := by ring
        _ = xt := by rw [hσsq, one_mul]
    obtain ⟨hUt, hUx, hUl⟩ := shift_x_pde_derivs hUt_cd hσsq ν₁ hU_rec x y t
    obtain ⟨hVt, hVx, hVl⟩ := shift_x_pde_derivs hVt_cd hσsq ν₁ hV_rec x y t
    rw [hx_eq] at hUt hUx hUl hVt hVx hVl
    obtain ⟨h1, h2⟩ := hsol x y t
    dsimp [Utilde, Vtilde, x, σ] at hUt hUx hUl hVt hVx hVl ⊢
    constructor
    · rw [hUt, hUx, hUl] at h1; linarith
    · rw [hVt, hVx, hVl] at h2
      have hdiff : ν₂ * σ - ν₁ * σ = |ν₁ - ν₂| := by
        calc ν₂ * σ - ν₁ * σ = σ * (ν₂ - ν₁) := by ring
          _ = |ν₁ - ν₂| := hσabs
      dsimp [σ] at hdiff; rw [← hdiff]; linarith
  · rintro ⟨hUt_cd, hVt_cd, hsol⟩
    change ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Utilde p.1 p.2.1 p.2.2) at hUt_cd
    change ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Vtilde p.1 p.2.1 p.2.2) at hVt_cd
    have hU_eq : U = fun x y t ↦ Utilde (σ * (x + ν₁ * t)) y t :=
      funext fun x ↦ funext fun y ↦ funext (hU_rec x y)
    have hV_eq : V = fun x y t ↦ Vtilde (σ * (x + ν₁ * t)) y t :=
      funext fun x ↦ funext fun y ↦ funext (hV_rec x y)
    have hU_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) := by
      rw [hU_eq]; exact contDiff_linear_shift_x (W := Utilde) hUt_cd σ ν₁
    have hV_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) := by
      rw [hV_eq]; exact contDiff_linear_shift_x (W := Vtilde) hVt_cd σ ν₁
    refine ⟨hU_cd, hV_cd, fun x y t ↦ ?_⟩
    set xt : ℝ := σ * (x + ν₁ * t)
    obtain ⟨hUt, hUx, hUl⟩ := shift_x_pde_derivs hUt_cd hσsq ν₁ hU_rec x y t
    obtain ⟨hVt, hVx, hVl⟩ := shift_x_pde_derivs hVt_cd hσsq ν₁ hV_rec x y t
    obtain ⟨h1, h2⟩ := hsol xt y t
    have hx_val : σ * xt - ν₁ * t = x := by
      dsimp [xt]
      calc σ * (σ * (x + ν₁ * t)) - ν₁ * t = σ ^ 2 * (x + ν₁ * t) - ν₁ * t := by ring
        _ = x := by rw [hσsq]; ring
    dsimp [Utilde, Vtilde] at h1 h2; rw [hx_val] at h1 h2
    constructor
    · rw [hUt, hUl, hUx, h1]; linarith [hδpos]
    · rw [hVt, hVl, hVx, h2, ← hσabs]; linarith [hδpos]

/-- Classical `C²` solution predicate for the co-moving reaction-diffusion-advection PDE in the
traveling coordinate `ξ = x - c * t`. -/
def IsCoMovingReactionDiffusionAdvectionSol (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
    ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
    ∀ ξ y t : ℝ,
      deriv (fun τ ↦ U ξ y τ) t =
        laplacianXY U ξ y t + c * deriv (fun s ↦ U s y t) ξ + F (U ξ y t, V ξ y t) ∧
      deriv (fun τ ↦ V ξ y τ) t =
        (1 / δ ^ 2) * laplacianXY V ξ y t + (ν + c) * deriv (fun s ↦ V s y t) ξ +
          G (U ξ y t, V ξ y t)

/-- Defining equation for `IsCoMovingReactionDiffusionAdvectionSol`. -/
theorem isCoMovingReactionDiffusionAdvectionSol_def (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) :
    IsCoMovingReactionDiffusionAdvectionSol F G δ ν c U V =
      (ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
        ∀ ξ y t : ℝ,
          deriv (fun τ ↦ U ξ y τ) t =
            laplacianXY U ξ y t + c * deriv (fun s ↦ U s y t) ξ + F (U ξ y t, V ξ y t) ∧
          deriv (fun τ ↦ V ξ y τ) t =
            (1 / δ ^ 2) * laplacianXY V ξ y t + (ν + c) * deriv (fun s ↦ V s y t) ξ +
              G (U ξ y t, V ξ y t)) := rfl

@[simp, grind =]
theorem isCoMovingReactionDiffusionAdvectionSol_iff_def (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ)
    (U V : ℝ → ℝ → ℝ → ℝ) :
    IsCoMovingReactionDiffusionAdvectionSol F G δ ν c U V ↔
      ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) ∧
        ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) ∧
        ∀ ξ y t : ℝ,
          deriv (fun τ ↦ U ξ y τ) t =
            laplacianXY U ξ y t + c * deriv (fun s ↦ U s y t) ξ + F (U ξ y t, V ξ y t) ∧
          deriv (fun τ ↦ V ξ y τ) t =
            (1 / δ ^ 2) * laplacianXY V ξ y t + (ν + c) * deriv (fun s ↦ V s y t) ξ +
              G (U ξ y t, V ξ y t) := Iff.rfl

/-- Co-moving frame equivalence: for `0 < δ`, `(U, V)` solves `IsReactionDiffusionAdvectionSol`
if and only if `(ξ, y, t) ↦ (U (ξ + c * t) y t, V (ξ + c * t) y t)` solves
`IsCoMovingReactionDiffusionAdvectionSol`. -/
theorem isCoMovingReactionDiffusionAdvectionSol_iff (F G : ℝ × ℝ → ℝ) {δ : ℝ} (hδ : 0 < δ)
    (ν c : ℝ) (U V : ℝ → ℝ → ℝ → ℝ) :
    IsReactionDiffusionAdvectionSol F G δ ν U V ↔
      IsCoMovingReactionDiffusionAdvectionSol F G δ ν c
        (fun ξ y t ↦ U (ξ + c * t) y t) (fun ξ y t ↦ V (ξ + c * t) y t) := by
  have hδpos : 0 < δ := hδ
  let Utilde : ℝ → ℝ → ℝ → ℝ := fun ξ y t ↦ U (ξ + c * t) y t
  let Vtilde : ℝ → ℝ → ℝ → ℝ := fun ξ y t ↦ V (ξ + c * t) y t
  have hU_rec : ∀ x y t, U x y t = Utilde (1 * (x + (-c) * t)) y t := fun x y t ↦ by
    dsimp [Utilde]; ring_nf
  have hV_rec : ∀ x y t, V x y t = Vtilde (1 * (x + (-c) * t)) y t := fun x y t ↦ by
    dsimp [Vtilde]; ring_nf
  have hU_forw : ∀ ξ y t, Utilde ξ y t = U (1 * (ξ + c * t)) y t := fun ξ y t ↦ by
    dsimp [Utilde]; ring_nf
  have hV_forw : ∀ ξ y t, Vtilde ξ y t = V (1 * (ξ + c * t)) y t := fun ξ y t ↦ by
    dsimp [Vtilde]; ring_nf
  constructor
  · rintro ⟨hU_cd, hV_cd, hsol⟩
    have hUt_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Utilde p.1 p.2.1 p.2.2) :=
      hU_cd.comp ((contDiff_fst.add (contDiff_const.mul contDiff_snd.snd)).prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd))
    have hVt_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ Vtilde p.1 p.2.1 p.2.2) :=
      hV_cd.comp ((contDiff_fst.add (contDiff_const.mul contDiff_snd.snd)).prodMk
        (contDiff_snd.fst.prodMk contDiff_snd.snd))
    refine ⟨hUt_cd, hVt_cd, fun ξ y t ↦ ?_⟩
    obtain ⟨hUt, hUx, hUl⟩ := shift_x_pde_derivs hU_cd (by norm_num) c hU_forw ξ y t
    obtain ⟨hVt, hVx, hVl⟩ := shift_x_pde_derivs hV_cd (by norm_num) c hV_forw ξ y t
    simp only [one_mul] at hUt hUx hUl hVt hVx hVl
    obtain ⟨h1, h2⟩ := hsol (ξ + c * t) y t
    dsimp [Utilde, Vtilde] at hUt hUx hUl hVt hVx hVl ⊢
    rw [hUt, hVt, hUl, hVl, hUx, hVx, h1, h2]; constructor <;> linarith [hδpos]
  · rintro ⟨hUt_cd, hVt_cd, hsol⟩
    have hU_eq : U = fun x y t ↦ Utilde (1 * (x + (-c) * t)) y t :=
      funext fun x ↦ funext fun y ↦ funext (hU_rec x y)
    have hV_eq : V = fun x y t ↦ Vtilde (1 * (x + (-c) * t)) y t :=
      funext fun x ↦ funext fun y ↦ funext (hV_rec x y)
    have hU_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ U p.1 p.2.1 p.2.2) := by
      rw [hU_eq]; exact contDiff_linear_shift_x (W := Utilde) hUt_cd 1 (-c)
    have hV_cd : ContDiff ℝ 2 (fun p : ℝ × ℝ × ℝ ↦ V p.1 p.2.1 p.2.2) := by
      rw [hV_eq]; exact contDiff_linear_shift_x (W := Vtilde) hVt_cd 1 (-c)
    refine ⟨hU_cd, hV_cd, fun x y t ↦ ?_⟩
    obtain ⟨hUt, hUx, hUl⟩ := shift_x_pde_derivs hUt_cd (by norm_num) (-c) hU_rec x y t
    obtain ⟨hVt, hVx, hVl⟩ := shift_x_pde_derivs hVt_cd (by norm_num) (-c) hV_rec x y t
    simp only [one_mul, ← sub_eq_add_neg, neg_mul] at hUt hUx hUl hVt hVx hVl
    obtain ⟨h1, h2⟩ := hsol (x - c * t) y t
    have h1' : deriv (fun τ ↦ Utilde (x - c * t) y τ) t =
        laplacianXY Utilde (x - c * t) y t +
          c * deriv (fun s ↦ Utilde s y t) (x - c * t) + F (U x y t, V x y t) := by
      simpa [Utilde, Vtilde, sub_add_cancel] using h1
    have h2' : deriv (fun τ ↦ Vtilde (x - c * t) y τ) t =
        (1 / δ ^ 2) * laplacianXY Vtilde (x - c * t) y t +
          (ν + c) * deriv (fun s ↦ Vtilde s y t) (x - c * t) + G (U x y t, V x y t) := by
      simpa [Utilde, Vtilde, sub_add_cancel] using h2
    rw [hUt, hVt, hUl, hVl, hVx, h1', h2']; constructor <;> linarith [hδpos]

/-- Spatially homogeneous steady-state predicate `F (U₀, V₀) = 0 ∧ G (U₀, V₀) = 0`. -/
def IsHomogeneousSteadyState (F G : ℝ × ℝ → ℝ) (U₀ V₀ : ℝ) : Prop :=
  F (U₀, V₀) = 0 ∧ G (U₀, V₀) = 0

/-- Defining equation for `IsHomogeneousSteadyState`. -/
theorem isHomogeneousSteadyState_def (F G : ℝ × ℝ → ℝ) (U₀ V₀ : ℝ) :
    IsHomogeneousSteadyState F G U₀ V₀ = (F (U₀, V₀) = 0 ∧ G (U₀, V₀) = 0) := rfl

@[simp, grind =]
theorem isHomogeneousSteadyState_iff (F G : ℝ × ℝ → ℝ) (U₀ V₀ : ℝ) :
    IsHomogeneousSteadyState F G U₀ V₀ ↔ F (U₀, V₀) = 0 ∧ G (U₀, V₀) = 0 := Iff.rfl

/-- Constant spacetime fields `(x, y, t) ↦ (U₀, V₀)` solve `IsReactionDiffusionAdvectionSol`
if and only if `(U₀, V₀)` is a homogeneous steady state. -/
theorem isReactionDiffusionAdvectionSol_const_iff (F G : ℝ × ℝ → ℝ) (δ ν U₀ V₀ : ℝ) :
    IsReactionDiffusionAdvectionSol F G δ ν (fun _ _ _ ↦ U₀) (fun _ _ _ ↦ V₀) ↔
      IsHomogeneousSteadyState F G U₀ V₀ := by
  constructor
  · rintro ⟨_, _, hsol⟩
    obtain ⟨h1, h2⟩ := hsol 0 0 0
    simp only [deriv_const', laplacianXY_const, zero_add, mul_zero, add_zero] at h1 h2
    exact ⟨h1.symm, h2.symm⟩
  · intro ⟨hF, hG⟩
    refine ⟨contDiff_const, contDiff_const, fun _ _ _ ↦ ?_⟩; simp [hF, hG]

/-! ### 3. Traveling-wave ODE and first-order 4D fast system -/

/-- Second-order traveling-wave ODE system `u'' + c u' + F(u, v) = 0` and
`v'' + δ² (ν + c) v' + δ² G(u, v) = 0`. -/
def IsTravelingWaveODESol (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u v : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
    ∀ ξ : ℝ,
      iteratedDeriv 2 u ξ + c * deriv u ξ + F (u ξ, v ξ) = 0 ∧
      iteratedDeriv 2 v ξ + δ ^ 2 * (ν + c) * deriv v ξ + δ ^ 2 * G (u ξ, v ξ) = 0

/-- Defining equation for `IsTravelingWaveODESol`. -/
theorem isTravelingWaveODESol_def (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u v : ℝ → ℝ) :
    IsTravelingWaveODESol F G δ ν c u v =
      (ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
        ∀ ξ : ℝ,
          iteratedDeriv 2 u ξ + c * deriv u ξ + F (u ξ, v ξ) = 0 ∧
          iteratedDeriv 2 v ξ + δ ^ 2 * (ν + c) * deriv v ξ + δ ^ 2 * G (u ξ, v ξ) = 0) := rfl

@[simp, grind =]
theorem isTravelingWaveODESol_iff (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u v : ℝ → ℝ) :
    IsTravelingWaveODESol F G δ ν c u v ↔
      ContDiff ℝ 2 u ∧ ContDiff ℝ 2 v ∧
        ∀ ξ : ℝ,
          iteratedDeriv 2 u ξ + c * deriv u ξ + F (u ξ, v ξ) = 0 ∧
          iteratedDeriv 2 v ξ + δ ^ 2 * (ν + c) * deriv v ξ + δ ^ 2 * G (u ξ, v ξ) = 0 := Iff.rfl

/-- First-order 4D fast-scale traveling-wave ODE system in `(u, p, v, q)`. -/
def IsFastTravelingWaveSol (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u p v q : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧
    ∀ ξ : ℝ,
      deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧
      deriv v ξ = δ * q ξ ∧ deriv q ξ = -δ ^ 2 * (ν + c) * q ξ - δ * G (u ξ, v ξ)

/-- Defining equation for `IsFastTravelingWaveSol`. -/
theorem isFastTravelingWaveSol_def (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u p v q : ℝ → ℝ) :
    IsFastTravelingWaveSol F G δ ν c u p v q =
      (ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧
        ∀ ξ : ℝ,
          deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧
          deriv v ξ = δ * q ξ ∧ deriv q ξ = -δ ^ 2 * (ν + c) * q ξ - δ * G (u ξ, v ξ)) := rfl

@[simp, grind =]
theorem isFastTravelingWaveSol_iff (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u p v q : ℝ → ℝ) :
    IsFastTravelingWaveSol F G δ ν c u p v q ↔
      ContDiff ℝ 1 u ∧ ContDiff ℝ 1 p ∧ ContDiff ℝ 1 v ∧ ContDiff ℝ 1 q ∧
        ∀ ξ : ℝ,
          deriv u ξ = p ξ ∧ deriv p ξ = -c * p ξ - F (u ξ, v ξ) ∧
          deriv v ξ = δ * q ξ ∧ deriv q ξ = -δ ^ 2 * (ν + c) * q ξ - δ * G (u ξ, v ξ) := Iff.rfl

/-- For `δ ≠ 0`, `(u, v)` solves `IsTravelingWaveODESol` if and only if
`(u, u', v, (1 / δ) v')` solves `IsFastTravelingWaveSol`. -/
theorem isTravelingWaveODESol_iff_isFastTravelingWaveSol (F G : ℝ × ℝ → ℝ)
    {δ : ℝ} (hδ : δ ≠ 0) (ν c : ℝ) (u v : ℝ → ℝ) :
    IsTravelingWaveODESol F G δ ν c u v ↔
      IsFastTravelingWaveSol F G δ ν c u (deriv u) v (fun ξ ↦ (1 / δ) * deriv v ξ) := by
  constructor
  · rintro ⟨hu, hv, hode⟩
    refine ⟨hu.of_le one_le_two, hu.deriv' (n := 1), hv.of_le one_le_two,
      contDiff_const.mul (hv.deriv' (n := 1)), fun ξ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hode ξ
    have hv2 : iteratedDeriv 2 v ξ = deriv (deriv v) ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    refine ⟨rfl, by rw [iteratedDeriv_succ, iteratedDeriv_one] at h1; linarith, by field_simp, ?_⟩
    rw [deriv_const_mul_field, ← hv2,
      show iteratedDeriv 2 v ξ = -(δ ^ 2 * (ν + c) * deriv v ξ + δ ^ 2 * G (u ξ, v ξ)) by
        linarith]
    field_simp; ring
  · rintro ⟨hu, hp, hv, hq, hode⟩
    have hu2 : ContDiff ℝ 2 u := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
      exact ⟨hu.differentiable one_ne_zero, fun h ↦ by simp at h, hp⟩
    have hv2 : ContDiff ℝ 2 v := by
      rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiff_succ_iff_deriv]
      refine ⟨hv.differentiable one_ne_zero, fun h ↦ by simp at h, ?_⟩
      rw [show deriv v = fun ξ ↦ δ * ((1 / δ) * deriv v ξ) from funext fun ξ ↦ by field_simp]
      exact contDiff_const.mul hq
    refine ⟨hu2, hv2, fun ξ ↦ ?_⟩
    obtain ⟨_, h2, _, h4⟩ := hode ξ
    refine ⟨by rw [iteratedDeriv_succ, iteratedDeriv_one]; linarith, ?_⟩
    rw [deriv_const_mul_field, one_div] at h4
    have hmul := congrArg (fun z ↦ δ * z) h4
    have hdiv : δ * (δ⁻¹ * deriv (deriv v) ξ) = deriv (deriv v) ξ := by field_simp
    have hrhs : δ * (-δ ^ 2 * (ν + c) * (δ⁻¹ * deriv v ξ) - δ * G (u ξ, v ξ)) =
        -(δ ^ 2 * (ν + c) * deriv v ξ + δ ^ 2 * G (u ξ, v ξ)) := by field_simp; ring
    rw [hdiv, hrhs] at hmul; rw [iteratedDeriv_succ, iteratedDeriv_one]; linarith

/-- For `δ ≠ 0`, the constant state `(U₀, 0, V₀, 0)` solves `IsFastTravelingWaveSol` if and only if
`(U₀, V₀)` is a homogeneous steady state. -/
theorem isFastTravelingWaveSol_const_iff (F G : ℝ × ℝ → ℝ) {δ : ℝ} (hδ : δ ≠ 0)
    (ν c U₀ V₀ : ℝ) :
    IsFastTravelingWaveSol F G δ ν c
        (fun _ ↦ U₀) (fun _ ↦ 0) (fun _ ↦ V₀) (fun _ ↦ 0) ↔
      IsHomogeneousSteadyState F G U₀ V₀ := by
  constructor
  · rintro ⟨_, _, _, _, hode⟩
    obtain ⟨_, h2, _, h4⟩ := hode 0
    simp only [deriv_const', mul_zero, zero_sub, zero_eq_neg] at h2 h4
    exact ⟨h2, (mul_eq_zero.mp h4).resolve_left hδ⟩
  · intro ⟨hF, hG⟩
    refine ⟨contDiff_const, contDiff_const, contDiff_const, contDiff_const, fun _ ↦ ?_⟩
    simp [hF, hG]

/-- A `y`-independent stationary profile `(ξ, y, t) ↦ (u ξ, v ξ)` solves
`IsCoMovingReactionDiffusionAdvectionSol` (for `0 < δ`) if and only if `(u, v)` solves
`IsTravelingWaveODESol`. -/
theorem isCoMovingReactionDiffusionAdvectionSol_travelingWave_iff (F G : ℝ × ℝ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (ν c : ℝ) (u v : ℝ → ℝ) :
    IsCoMovingReactionDiffusionAdvectionSol F G δ ν c (fun ξ _ _ ↦ u ξ) (fun ξ _ _ ↦ v ξ) ↔
      IsTravelingWaveODESol F G δ ν c u v := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  constructor
  · rintro ⟨hU, hV, hsol⟩
    refine ⟨contDiff_slice_x (W := fun ξ _ _ ↦ u ξ) hU 0 0,
      contDiff_slice_x (W := fun ξ _ _ ↦ v ξ) hV 0 0, fun ξ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hsol ξ 0 0
    simp only [deriv_const', laplacianXY_def, iteratedDeriv_const, one_div] at h1 h2
    norm_num at h1 h2
    have h2' : (1 / δ ^ 2) * iteratedDeriv 2 v ξ + (ν + c) * deriv v ξ + G (u ξ, v ξ) = 0 := by
      rw [one_div]; linarith
    refine ⟨by linarith, ?_⟩
    calc iteratedDeriv 2 v ξ + δ ^ 2 * (ν + c) * deriv v ξ + δ ^ 2 * G (u ξ, v ξ)
        = δ ^ 2 * ((1 / δ ^ 2) * iteratedDeriv 2 v ξ + (ν + c) * deriv v ξ + G (u ξ, v ξ)) := by
          field_simp
      _ = 0 := by rw [h2', mul_zero]
  · rintro ⟨hu, hv, hode⟩
    refine ⟨hu.comp contDiff_fst, hv.comp contDiff_fst, fun ξ _ _ ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hode ξ
    simp only [deriv_const', laplacianXY_def, iteratedDeriv_const]; norm_num
    refine ⟨h1.symm, ?_⟩
    calc (0 : ℝ) = (δ ^ 2)⁻¹ * (iteratedDeriv 2 v ξ + δ ^ 2 * (ν + c) * deriv v ξ +
          δ ^ 2 * G (u ξ, v ξ)) := by rw [h2, mul_zero]
      _ = (δ ^ 2)⁻¹ * iteratedDeriv 2 v ξ + (ν + c) * deriv v ξ + G (u ξ, v ξ) := by field_simp

/-- A planar traveling-wave ansatz `(x, y, t) ↦ (u (x - c * t), v (x - c * t))` solves
`IsReactionDiffusionAdvectionSol` (for `0 < δ`) if and only if `(u, v)` solves
`IsTravelingWaveODESol`. -/
theorem isReactionDiffusionAdvectionSol_travelingWave_iff (F G : ℝ × ℝ → ℝ)
    {δ : ℝ} (hδ : 0 < δ) (ν c : ℝ) (u v : ℝ → ℝ) :
    IsReactionDiffusionAdvectionSol F G δ ν
        (fun x _ t ↦ u (x - c * t)) (fun x _ t ↦ v (x - c * t)) ↔
      IsTravelingWaveODESol F G δ ν c u v := by
  rw [isCoMovingReactionDiffusionAdvectionSol_iff F G hδ ν c]
  have heq1 : (fun (ξ : ℝ) (_ : ℝ) (t : ℝ) ↦ u (ξ + c * t - c * t)) = fun ξ _ _ ↦ u ξ := by
    funext ξ _ t; ring_nf
  have heq2 : (fun (ξ : ℝ) (_ : ℝ) (t : ℝ) ↦ v (ξ + c * t - c * t)) = fun ξ _ _ ↦ v ξ := by
    funext ξ _ t; ring_nf
  rw [heq1, heq2, isCoMovingReactionDiffusionAdvectionSol_travelingWave_iff F G hδ ν c]

/-! ### 4. Bistable steady states, nullcline branches, and reduced slow slope -/

/-- Bistable steady-state conditions: homogeneous steady state `(U₀, V₀)` satisfying `F_u < 0`,
`G_v < 0`, and `F_u G_v - F_v G_u > 0`. -/
def IsBistableSteadyState (F G : ℝ × ℝ → ℝ) (U₀ V₀ : ℝ) : Prop :=
  IsHomogeneousSteadyState F G U₀ V₀ ∧
    partialU F U₀ V₀ < 0 ∧ partialV G U₀ V₀ < 0 ∧
    0 < partialU F U₀ V₀ * partialV G U₀ V₀ - partialV F U₀ V₀ * partialU G U₀ V₀

/-- Defining equation for `IsBistableSteadyState`. -/
theorem isBistableSteadyState_def (F G : ℝ × ℝ → ℝ) (U₀ V₀ : ℝ) :
    IsBistableSteadyState F G U₀ V₀ =
      (IsHomogeneousSteadyState F G U₀ V₀ ∧
        partialU F U₀ V₀ < 0 ∧ partialV G U₀ V₀ < 0 ∧
        0 < partialU F U₀ V₀ * partialV G U₀ V₀ - partialV F U₀ V₀ * partialU G U₀ V₀) := rfl

@[simp, grind =]
theorem isBistableSteadyState_iff (F G : ℝ × ℝ → ℝ) (U₀ V₀ : ℝ) :
    IsBistableSteadyState F G U₀ V₀ ↔
      IsHomogeneousSteadyState F G U₀ V₀ ∧
        partialU F U₀ V₀ < 0 ∧ partialV G U₀ V₀ < 0 ∧
        0 < partialU F U₀ V₀ * partialV G U₀ V₀ - partialV F U₀ V₀ * partialU G U₀ V₀ := Iff.rfl

/-- `C¹` graph branch `u = f(v)` on `I` of the nullcline `{F(u, v) = 0}` with `F_u(f(v), v) < 0`. -/
def IsNullclineBranch (F : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ContDiffOn ℝ 1 f I ∧ ∀ v ∈ I, F (f v, v) = 0 ∧ partialU F (f v) v < 0

/-- Defining equation for `IsNullclineBranch`. -/
theorem isNullclineBranch_def (F : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (I : Set ℝ) :
    IsNullclineBranch F f I =
      (ContDiffOn ℝ 1 f I ∧ ∀ v ∈ I, F (f v, v) = 0 ∧ partialU F (f v) v < 0) := rfl

@[simp, grind =]
theorem isNullclineBranch_iff (F : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (I : Set ℝ) :
    IsNullclineBranch F f I ↔
      ContDiffOn ℝ 1 f I ∧ ∀ v ∈ I, F (f v, v) = 0 ∧ partialU F (f v) v < 0 := Iff.rfl

/-- Two-branch bistable steady-state configuration: two bistable steady states `(UMin, VMin)` and
`(UPlus, VPlus)` lying on distinct `C¹` nullcline branches `fMin` and `fPlus`. -/
def IsBistableNullclineBranches (F G : ℝ × ℝ → ℝ)
    (UMin VMin UPlus VPlus : ℝ) (fMin fPlus : ℝ → ℝ) (IMin IPlus : Set ℝ) : Prop :=
  IsBistableSteadyState F G UMin VMin ∧ IsBistableSteadyState F G UPlus VPlus ∧
    IsNullclineBranch F fMin IMin ∧ IsNullclineBranch F fPlus IPlus ∧
    VMin ∈ IMin ∧ VPlus ∈ IPlus ∧ fMin VMin = UMin ∧ fPlus VPlus = UPlus ∧
    ∃ v ∈ IMin ∩ IPlus, fMin v ≠ fPlus v

/-- Defining equation for `IsBistableNullclineBranches`. -/
theorem isBistableNullclineBranches_def (F G : ℝ × ℝ → ℝ)
    (UMin VMin UPlus VPlus : ℝ) (fMin fPlus : ℝ → ℝ) (IMin IPlus : Set ℝ) :
    IsBistableNullclineBranches F G UMin VMin UPlus VPlus fMin fPlus IMin IPlus =
      (IsBistableSteadyState F G UMin VMin ∧ IsBistableSteadyState F G UPlus VPlus ∧
        IsNullclineBranch F fMin IMin ∧ IsNullclineBranch F fPlus IPlus ∧
        VMin ∈ IMin ∧ VPlus ∈ IPlus ∧ fMin VMin = UMin ∧ fPlus VPlus = UPlus ∧
        ∃ v ∈ IMin ∩ IPlus, fMin v ≠ fPlus v) := rfl

@[simp, grind =]
theorem isBistableNullclineBranches_iff (F G : ℝ × ℝ → ℝ)
    (UMin VMin UPlus VPlus : ℝ) (fMin fPlus : ℝ → ℝ) (IMin IPlus : Set ℝ) :
    IsBistableNullclineBranches F G UMin VMin UPlus VPlus fMin fPlus IMin IPlus ↔
      IsBistableSteadyState F G UMin VMin ∧ IsBistableSteadyState F G UPlus VPlus ∧
        IsNullclineBranch F fMin IMin ∧ IsNullclineBranch F fPlus IPlus ∧
        VMin ∈ IMin ∧ VPlus ∈ IPlus ∧ fMin VMin = UMin ∧ fPlus VPlus = UPlus ∧
        ∃ v ∈ IMin ∩ IPlus, fMin v ≠ fPlus v := Iff.rfl

/-- Implicit differentiation along a nullcline branch: `f'(v) = -F_v(f(v), v) / F_u(f(v), v)`. -/
theorem deriv_of_isNullclineBranch {F : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} {v : ℝ}
    (hF : ContDiff ℝ 1 F) (hf : IsNullclineBranch F f I) (hv : I ∈ 𝓝 v) :
    deriv f v = -partialV F (f v) v / partialU F (f v) v := by
  have hf_at : DifferentiableAt ℝ f v := (hf.1.contDiffAt hv).differentiableAt one_ne_zero
  have hcomp := hasDerivAt_comp_pair hF hf_at.hasDerivAt (hasDerivAt_id' v)
  have hzero : (fun s ↦ F (f s, s)) =ᶠ[𝓝 v] fun _ ↦ (0 : ℝ) :=
    Filter.eventually_of_mem hv fun s hs ↦ (hf.2 s hs).1
  have h0 := hcomp.unique ((hasDerivAt_const v (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hFu_ne : partialU F (f v) v ≠ 0 := (hf.2 v (mem_of_mem_nhds hv)).2.ne
  field_simp; linarith

/-- Effective reduced slow Jacobian coefficient
`κ(v) := G_v(f(v), v) - F_v(f(v), v) * G_u(f(v), v) / F_u(f(v), v)` along a nullcline branch. -/
noncomputable def reducedSlowSlope (F G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) : ℝ :=
  partialV G (f v) v - partialV F (f v) v * (partialU G (f v) v / partialU F (f v) v)

/-- Defining equation for `reducedSlowSlope`. -/
theorem reducedSlowSlope_def (F G : ℝ × ℝ → ℝ) (f : ℝ → ℝ) (v : ℝ) :
    reducedSlowSlope F G f v =
      partialV G (f v) v - partialV F (f v) v * (partialU G (f v) v / partialU F (f v) v) := rfl

/-- Along a `C¹` nullcline branch `u = f(v)`, the derivative of `v ↦ G(f(v), v)` equals
`reducedSlowSlope F G f v`. -/
theorem deriv_reducedSlowG_eq {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} {v : ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hf : IsNullclineBranch F f I) (hv : I ∈ 𝓝 v) :
    deriv (fun s ↦ G (f s, s)) v = reducedSlowSlope F G f v := by
  have hf_at : DifferentiableAt ℝ f v := (hf.1.contDiffAt hv).differentiableAt one_ne_zero
  have hdf := deriv_of_isNullclineBranch hF hf hv
  have hcomp : deriv (fun s ↦ G (f s, s)) v =
      partialU G (f v) v * deriv f v + partialV G (f v) v := by
    simpa [mul_one] using (hasDerivAt_comp_pair hG hf_at.hasDerivAt (hasDerivAt_id' v)).deriv
  rw [hcomp, hdf, reducedSlowSlope_def]; ring

/-- At a bistable steady state `(U₀, V₀)` on a nullcline branch, the reduced slow derivative
`d/dv [G(f(v), v)]` equals `(F_u G_v - F_v G_u) / F_u` and is strictly negative (`κ < 0`). -/
theorem deriv_reducedSlowG_neg {F G : ℝ × ℝ → ℝ} {f : ℝ → ℝ} {I : Set ℝ} {U₀ V₀ : ℝ}
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hf : IsNullclineBranch F f I)
    (hI : I ∈ 𝓝 V₀) (hfV : f V₀ = U₀) (hbs : IsBistableSteadyState F G U₀ V₀) :
    deriv (fun v ↦ G (f v, v)) V₀ =
        (partialU F U₀ V₀ * partialV G U₀ V₀ - partialV F U₀ V₀ * partialU G U₀ V₀) /
          partialU F U₀ V₀ ∧
      deriv (fun v ↦ G (f v, v)) V₀ < 0 := by
  have hslope := deriv_reducedSlowG_eq hF hG hf hI
  rw [reducedSlowSlope_def, hfV] at hslope
  have hFu_ne : partialU F U₀ V₀ ≠ 0 := hbs.2.1.ne
  have heq : deriv (fun v ↦ G (f v, v)) V₀ =
      (partialU F U₀ V₀ * partialV G U₀ V₀ - partialV F U₀ V₀ * partialU G U₀ V₀) /
        partialU F U₀ V₀ := by
    rw [hslope]; field_simp
  exact ⟨heq, heq ▸ div_neg_of_pos_of_neg hbs.2.2.2 hbs.2.1⟩

end Papers.arxiv_2310_13846
