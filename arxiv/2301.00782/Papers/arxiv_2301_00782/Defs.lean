module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga S. Rozanova, Maria I. Delova, "On
   Multidimensional Axisymmetric Oscillations of a Collisional Cold Plasma", arXiv:2301.00782,
   https://arxiv.org/abs/2301.00782. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.MatrixRadon
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Trace

import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Definitions, Radial Calculus, and Riccati–Hill Reductions for Collisional Cold Plasma

Core definitions and structural reductions for Olga S. Rozanova and Maria I. Delova,
*On Radially Symmetric Oscillations of a Collisional Cold Plasma* (`arXiv:2301.00782`).

## Main declarations

* **Spatial radial calculus (`EuclideanSpace ℝ (Fin d)`)**: `radialField`, `euclidDiv`,
  `hasFDerivAt_radialField_of_ne`, `hasFDerivAt_radialField_zero`,
  `euclidDiv_radialField_of_ne`, `euclidDiv_radialField_zero`,
  `fderiv_radialField_self_of_ne`.
* **Euler–Poisson and reduced cold-plasma PDE systems (`\eqref{EP}`, `\eqref{4}`, `\eqref{FGr}`)**:
  `IsEulerPoissonSol`, `IsColdPlasmaSol`, `IsRadialColdPlasmaSol`,
  `isColdPlasmaSol_radialField_of_ne`.
* **Characteristic, divergence, Riccati, and Hill ODEs (`\eqref{FG4}`, `\eqref{Dlam}`, `\eqref{uv}`,
  `\eqref{LinQ4}`, `\eqref{H}`, `\eqref{J}`)**: `IsCharacteristicFG`, `IsDivergenceODE`,
  `IsPerturbedDivODE`, `plasmaRiccatiM22`, `isPerturbedDivODE_iff_isRectRiccatiSolOn`,
  `hillPotentialJ`, `IsHillSol`.
* **Lyapunov integrals and threshold functionals (`\eqref{Int_d}`, `\eqref{Int_2}`,
  `\eqref{suffcond1}`, `\eqref{suffcond2}`, `\eqref{suffcond3}`)**: `lyapunovPhi`,
  `phiIntegrand`, `radonWeightS`, `h0Val`, `h1Val`, `maxFSqBound`, `jPlusSharp`, `jPlusPaper`,
  `mFactor`, `f1Functional`, `f2Functional`, `f3FunctionalPaper`.

## Source correspondence

- `Radial_EP_friction_corr3.tex`, Sections 1–2 (`\eqref{EP}`,
  `\eqref{n}`, `\eqref{4}`, `\eqref{sol_form}`, `\eqref{CD1}`, `\eqref{FGr}`, `\eqref{FG4}`,
  `\eqref{Int_d}`, `\eqref{Int_2}`, `\eqref{Dlam}`, `\eqref{uvdef}`, `\eqref{uv}`, `\eqref{LinQ4}`,
  `\eqref{H}`, `\eqref{J}`, `\eqref{QQQ}`, `\eqref{H0}`).

## Source notes

- In `\eqref{Fp}` (Section 4, line 676), solving `-G = (2 G - 1)/(d - 2) + (1 - d G)^{2/d} C_d`
  for `d > 2` yields `(1 - d G)^{(d - 2)/d} = (d - 2) C_d`, so `1 - d G = ((d - 2) C_d)^{d/(d - 2)}`
  and `max F^2 = -G = (((d - 2) C_d)^{d/(d - 2)} - 1) / d` (with exponent `d/(d - 2)` rather than
  `(d - 2)/d`, and `F_+ = √(max F^2)`). For `d = 3`, `jPlusPaper` holds along every Lyapunov
  sublevel curve while `jPlusSharp` provides the box-wise upper bound over `G ≥ G_-`, `F^2 ≤ F_+^2`.
-/

@[expose] public section

open Filter Set
open scoped Matrix Topology InnerProductSpace

namespace Papers.arxiv_2301_00782

/-! ### 1. Radial Vector Fields and Euclidean Divergence on `EuclideanSpace ℝ (Fin d)` -/

section RadialCalculus

/-- Radially symmetric vector field `x ↦ H(‖x‖) • x` on `EuclideanSpace ℝ (Fin d)`
(`\eqref{sol_form}`). -/
noncomputable def radialField {d : ℕ} (H : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin d) :=
  H ‖x‖ • x

theorem radialField_def {d : ℕ} (H : ℝ → ℝ) :
    radialField (d := d) H = fun x ↦ H ‖x‖ • x := rfl

@[simp, grind =]
theorem radialField_apply {d : ℕ} (H : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    radialField H x = H ‖x‖ • x := rfl

theorem radialField_zero {d : ℕ} (H : ℝ → ℝ) :
    radialField (d := d) H 0 = 0 := by
  simp [radialField]

/-- Euclidean divergence `div W(x) = tr(Df(x))` of a vector field on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def euclidDiv {d : ℕ}
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
    (fderiv ℝ W x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))

theorem euclidDiv_def {d : ℕ}
    (W : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    euclidDiv W x = LinearMap.trace ℝ (EuclideanSpace ℝ (Fin d))
      (fderiv ℝ W x : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) := rfl

/-- Fréchet derivative of a radial field `x ↦ H(‖x‖) • x` at `x ≠ 0`. -/
theorem hasFDerivAt_radialField_of_ne {d : ℕ} {H : ℝ → ℝ} {H' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hH : HasDerivAt H H' ‖x‖) :
    HasFDerivAt (radialField H)
      (H ‖x‖ • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) +
        (H' * ‖x‖⁻¹) • ((ContinuousLinearMap.toSpanSingleton ℝ x).comp (innerSL ℝ x))) x := by
  have hnorm : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ ‖y‖) (‖x‖⁻¹ • innerSL ℝ x) x :=
    TauCeti.hasFDerivAt_norm_of_ne hx
  have hcomp : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ H ‖y‖)
      (H' • (‖x‖⁻¹ • innerSL ℝ x)) x :=
    hH.comp_hasFDerivAt x hnorm
  have hsmul := hcomp.smul (hasFDerivAt_id x)
  refine hsmul.congr_fderiv (ContinuousLinearMap.ext fun v ↦ ?_)
  simp only [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, innerSL_apply_apply, id_eq, add_apply, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul]
  congr 1

/-- Fréchet derivative of a radial field `x ↦ H(‖x‖) • x` at `x = 0` assuming continuity of `H` at
`0`. -/
theorem hasFDerivAt_radialField_zero {d : ℕ} {H : ℝ → ℝ} (hH : ContinuousAt H 0) :
    HasFDerivAt (radialField (d := d) H)
      (H 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) 0 := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero]
  simp only [zero_add, radialField_zero, sub_zero]
  have hH0 : ContinuousAt H ‖(0 : EuclideanSpace ℝ (Fin d))‖ := by simpa using hH
  have hc : ContinuousAt (fun x : EuclideanSpace ℝ (Fin d) ↦ H ‖x‖) 0 :=
    hH0.comp (x := (0 : EuclideanSpace ℝ (Fin d))) continuous_norm.continuousAt
  have hlim : Tendsto (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖H ‖x‖ - H 0‖) (𝓝 0) (𝓝 0) := by
    simpa [tendsto_iff_norm_sub_tendsto_zero] using hc.tendsto
  rw [Asymptotics.isLittleO_iff]
  intro c hc_pos
  filter_upwards [Metric.tendsto_nhds.mp hlim c hc_pos] with x hx
  have hsub : radialField H x - (H 0 • ContinuousLinearMap.id ℝ _) x = (H ‖x‖ - H 0) • x := by
    simp [radialField, sub_smul]
  rw [hsub, norm_smul]
  have hx' : ‖H ‖x‖ - H 0‖ ≤ c := by
    simpa [Real.dist_eq, sub_zero, abs_norm] using hx.le
  exact mul_le_mul_of_nonneg_right hx' (norm_nonneg x)

/-- Divergence of a radial field `x ↦ H(‖x‖) • x` at `x ≠ 0`:
`div(H(r) x) = d * H(r) + r * H'(r)` (`\eqref{n}`). -/
theorem euclidDiv_radialField_of_ne {d : ℕ} {H : ℝ → ℝ} {H' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hH : HasDerivAt H H' ‖x‖) :
    euclidDiv (radialField H) x = (d : ℝ) * H ‖x‖ + ‖x‖ * H' := by
  rw [euclidDiv_def, (hasFDerivAt_radialField_of_ne hx hH).fderiv]
  let E := EuclideanSpace ℝ (Fin d)
  have h1 : ((H ‖x‖ • ContinuousLinearMap.id ℝ E +
      (H' * ‖x‖⁻¹) • ((ContinuousLinearMap.toSpanSingleton ℝ x).comp (innerSL ℝ x)) :
      E →L[ℝ] E) : E →ₗ[ℝ] E) =
      H ‖x‖ • LinearMap.id +
      (H' * ‖x‖⁻¹) • ((LinearMap.toSpanSingleton ℝ E x).comp (innerSL ℝ x : E →ₗ[ℝ] ℝ)) := by
    ext v
    simp
  rw [h1, map_add, map_smul, map_smul, LinearMap.trace_id, finrank_euclideanSpace,
    Fintype.card_fin, LinearMap.trace_comp_comm']
  have h2 : LinearMap.trace ℝ ℝ
      ((innerSL ℝ x : E →ₗ[ℝ] ℝ).comp (LinearMap.toSpanSingleton ℝ E x)) = ‖x‖ ^ 2 := by
    have hmap : ((innerSL ℝ x : E →ₗ[ℝ] ℝ).comp (LinearMap.toSpanSingleton ℝ E x)) =
        ‖x‖ ^ 2 • LinearMap.id :=
      LinearMap.ext fun c ↦ by simp [inner_smul_right, mul_comm]
    rw [hmap, map_smul, LinearMap.trace_id, Module.finrank_self, Nat.cast_one, smul_eq_mul,
      mul_one]
  rw [h2, smul_eq_mul, smul_eq_mul]
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hne]

/-- Divergence of a radial field `x ↦ H(‖x‖) • x` at the origin `x = 0`:
`div(H(r) x)|_{x=0} = d H(0)`. -/
theorem euclidDiv_radialField_zero {d : ℕ} {H : ℝ → ℝ} (hH : ContinuousAt H 0) :
    euclidDiv (radialField (d := d) H) 0 = (d : ℝ) * H 0 := by
  rw [euclidDiv_def, (hasFDerivAt_radialField_zero hH).fderiv]
  have h1 : ((H 0 • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)) =
      H 0 • LinearMap.id := by
    ext v
    simp
  rw [h1, map_smul, LinearMap.trace_id, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul,
    mul_comm]

/-- Convective derivative `(V · ∇) V` for a radial field `V(x) = F(‖x‖) • x` at `x ≠ 0`:
`(V · ∇) V(x) = (F(r)^2 + F(r) r F'(r)) • x`. -/
theorem fderiv_radialField_self_of_ne {d : ℕ} {F : ℝ → ℝ} {F' : ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ≠ 0) (hF : HasDerivAt F F' ‖x‖) :
    fderiv ℝ (radialField F) x (radialField F x) =
      (F ‖x‖ ^ 2 + F ‖x‖ * ‖x‖ * F') • x := by
  rw [(hasFDerivAt_radialField_of_ne hx hF).fderiv]
  simp only [radialField_apply, add_apply, smul_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq, smul_smul, ← add_smul]
  congr 1
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  field_simp [hne]

end RadialCalculus

/-! ### 2. Euler–Poisson and Radial Cold Plasma PDE Systems (`\eqref{EP}`, `\eqref{4}`,
`\eqref{FGr}`) -/

section PDESystems

/-- Classical solution `(n, V, Φ, ∇Φ)` of the repulsive Euler–Poisson system with linear friction
(`n₀ = 1`, `k = 1`, `\eqref{EP}`): `∂_t n + div(n V) = 0`,
`∂_t V + (V · ∇) V = ∇Φ - ν V`, `ΔΦ = n - 1`, with genuine scalar force potential
`HasFDerivAt (Φ t) (innerSL ℝ (gradPhi t x)) x` and spatial differentiability guards on `S × Ω`. -/
def IsEulerPoissonSol {d : ℕ} (ν : ℝ)
    (n : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (V : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (Φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradPhi : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ t ∈ S, ∀ x ∈ Ω,
    HasFDerivAt (Φ t) (innerSL ℝ (gradPhi t x)) x ∧
    DifferentiableAt ℝ (V t) x ∧
    DifferentiableAt ℝ (gradPhi t) x ∧
    DifferentiableAt ℝ (fun y ↦ n t y • V t y) x) ∧
  (∀ t ∈ S, ∀ x ∈ Ω,
    HasDerivAt (fun τ ↦ n τ x) (-euclidDiv (fun y ↦ n t y • V t y) x) t) ∧
  (∀ t ∈ S, ∀ x ∈ Ω,
    HasDerivAt (fun τ ↦ V τ x)
      (gradPhi t x - ν • V t x - fderiv ℝ (V t) x (V t x)) t) ∧
  (∀ t ∈ S, ∀ x ∈ Ω,
    euclidDiv (gradPhi t) x = n t x - 1)

/-- Classical solution `(V, E)` of the reduced cold-plasma PDE system (`\eqref{4}`, `\eqref{n}`):
`∂_t V + (V · ∇) V = -E - ν V`, `∂_t E + (div E) V = V`, with density `n = 1 - div E` and
spatial differentiability guards on `S × Ω`. -/
def IsColdPlasmaSol {d : ℕ} (ν : ℝ)
    (V E : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (S : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ t ∈ S, ∀ x ∈ Ω,
    DifferentiableAt ℝ (V t) x ∧ DifferentiableAt ℝ (E t) x) ∧
  (∀ t ∈ S, ∀ x ∈ Ω,
    HasDerivAt (fun τ ↦ V τ x)
      (-E t x - ν • V t x - fderiv ℝ (V t) x (V t x)) t) ∧
  (∀ t ∈ S, ∀ x ∈ Ω,
    HasDerivAt (fun τ ↦ E τ x)
      (V t x - euclidDiv (E t) x • V t x) t)

/-- Radial cold-plasma PDE system for `(F(t, r), G(t, r))` (`\eqref{FGr}`):
`∂_t F + F r ∂_r F = -F^2 - G - ν F`, `∂_t G + F r ∂_r G = F - d F G`. -/
def IsRadialColdPlasmaSol (d : ℕ) (ν : ℝ)
    (F G F_r G_r : ℝ → ℝ → ℝ) (S R : Set ℝ) : Prop :=
  (∀ t ∈ S, ∀ r ∈ R,
    HasDerivAt (F t) (F_r t r) r ∧
    HasDerivAt (fun τ ↦ F τ r)
      (-F t r * r * F_r t r - F t r ^ 2 - G t r - ν * F t r) t) ∧
  (∀ t ∈ S, ∀ r ∈ R,
    HasDerivAt (G t) (G_r t r) r ∧
    HasDerivAt (fun τ ↦ G τ r)
      (-F t r * r * G_r t r + F t r - (d : ℝ) * F t r * G t r) t)

/-- Any radial solution `(F, G)` of `IsRadialColdPlasmaSol` generates a classical radial solution
`V(t, x) = F(t, ‖x‖) x`, `E(t, x) = G(t, ‖x‖) x` of `IsColdPlasmaSol` away from the origin. -/
theorem isColdPlasmaSol_radialField_of_ne {d : ℕ} {ν : ℝ}
    {F G F_r G_r : ℝ → ℝ → ℝ} {S R : Set ℝ}
    (hR : ∀ x : EuclideanSpace ℝ (Fin d), x ≠ 0 → ‖x‖ ∈ R)
    (hsol : IsRadialColdPlasmaSol d ν F G F_r G_r S R) :
    IsColdPlasmaSol ν (fun t ↦ radialField (F t)) (fun t ↦ radialField (G t))
      S {x : EuclideanSpace ℝ (Fin d) | x ≠ 0} := by
  refine ⟨fun t ht x hx ↦
    ⟨(hasFDerivAt_radialField_of_ne hx (hsol.1 t ht ‖x‖ (hR x hx)).1).differentiableAt,
     (hasFDerivAt_radialField_of_ne hx (hsol.2 t ht ‖x‖ (hR x hx)).1).differentiableAt⟩,
    fun t ht x hx ↦ ?_, fun t ht x hx ↦ ?_⟩
  · obtain ⟨hFr, hFt⟩ := hsol.1 t ht ‖x‖ (hR x hx)
    have h1 : HasDerivAt (fun τ ↦ radialField (F τ) x)
        ((-F t ‖x‖ * ‖x‖ * F_r t ‖x‖ - F t ‖x‖ ^ 2 - G t ‖x‖ - ν * F t ‖x‖) • x) t :=
      hFt.smul_const x
    refine h1.congr_deriv ?_
    rw [fderiv_radialField_self_of_ne hx hFr]
    simp only [radialField_apply]
    module
  · obtain ⟨hGr, hGt⟩ := hsol.2 t ht ‖x‖ (hR x hx)
    have h1 : HasDerivAt (fun τ ↦ radialField (G τ) x)
        ((-F t ‖x‖ * ‖x‖ * G_r t ‖x‖ + F t ‖x‖ - (d : ℝ) * F t ‖x‖ * G t ‖x‖) • x) t :=
      hGt.smul_const x
    refine h1.congr_deriv ?_
    rw [euclidDiv_radialField_of_ne hx hGr]
    simp only [radialField_apply]
    module

end PDESystems

/-! ### 3. Characteristic, Divergence, Riccati, and Hill ODEs (`\eqref{FG4}`, `\eqref{uv}`,
`\eqref{H}`) -/

section CharacteristicODEs

/-- Characteristic ODE system `\eqref{FG4}`:
`F' = -F^2 - G - ν F` and `G' = F - d F G` on `J ⊆ ℝ`. -/
def IsCharacteristicFG (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    HasDerivWithinAt F (-F t ^ 2 - G t - ν * F t) J t ∧
    HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) J t

theorem isCharacteristicFG_def (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (J : Set ℝ) :
    IsCharacteristicFG d ν F G J =
      (∀ t ∈ J,
        HasDerivWithinAt F (-F t ^ 2 - G t - ν * F t) J t ∧
        HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) J t) := rfl

@[grind =]
theorem isCharacteristicFG_iff {d : ℕ} {ν : ℝ} {F G : ℝ → ℝ} {J : Set ℝ} :
    IsCharacteristicFG d ν F G J ↔
      ∀ t ∈ J,
        HasDerivWithinAt F (-F t ^ 2 - G t - ν * F t) J t ∧
        HasDerivWithinAt G (F t - (d : ℝ) * F t * G t) J t := Iff.rfl

/-- Characteristic ODE system `\eqref{Dlam}` for `D = div V` and `λ = div E`:
`D' = -D^2 + 2(d - 1) F D - d(d - 1) F^2 - λ - ν D`, `λ' = D (1 - λ)`. -/
def IsDivergenceODE (d : ℕ) (ν : ℝ) (F D lam : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    HasDerivWithinAt D
      (-D t ^ 2 + 2 * ((d : ℝ) - 1) * F t * D t -
        (d : ℝ) * ((d : ℝ) - 1) * F t ^ 2 - lam t - ν * D t) J t ∧
    HasDerivWithinAt lam (D t * (1 - lam t)) J t

/-- Characteristic Riccati ODE system `\eqref{uv}` for `u = D - d F` and `v = λ - d G`:
`u' = -u^2 - 2 u F - v - ν u`, `v' = -u v + (1 - d G) u - d F v`. -/
def IsPerturbedDivODE (d : ℕ) (ν : ℝ) (F G u v : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    HasDerivWithinAt u (-u t ^ 2 - 2 * u t * F t - v t - ν * u t) J t ∧
    HasDerivWithinAt v (-u t * v t + (1 - (d : ℝ) * G t) * u t - (d : ℝ) * F t * v t) J t

/-- Equivalence between the `(D, λ)` divergence ODE `\eqref{Dlam}` and the `(u, v)` perturbed
Riccati ODE `\eqref{uv}` under `u = D - d F`, `v = λ - d G`. -/
theorem isDivergenceODE_iff_isPerturbedDivODE {d : ℕ} {ν : ℝ}
    {F G D lam : ℝ → ℝ} {J : Set ℝ} (hFG : IsCharacteristicFG d ν F G J) :
    IsDivergenceODE d ν F D lam J ↔
      IsPerturbedDivODE d ν F G
        (fun t ↦ D t - (d : ℝ) * F t) (fun t ↦ lam t - (d : ℝ) * G t) J := by
  refine ⟨fun hDL t ht ↦ ?_, fun huv t ht ↦ ?_⟩
  · obtain ⟨hFt, hGt⟩ := hFG t ht
    obtain ⟨hDt, hlt⟩ := hDL t ht
    refine ⟨(hDt.sub (hFt.const_mul (d : ℝ))).congr_deriv ?_,
      (hlt.sub (hGt.const_mul (d : ℝ))).congr_deriv ?_⟩ <;> dsimp only <;> ring
  · obtain ⟨hFt, hGt⟩ := hFG t ht
    obtain ⟨hut, hvt⟩ := huv t ht
    have hD : D = fun t ↦ (D t - (d : ℝ) * F t) + (d : ℝ) * F t := by ext s; ring
    have hL : lam = fun t ↦ (lam t - (d : ℝ) * G t) + (d : ℝ) * G t := by ext s; ring
    refine ⟨?_, ?_⟩
    · rw [hD]
      refine (hut.add (hFt.const_mul (d : ℝ))).congr_deriv ?_
      dsimp only
      ring
    · rw [hL]
      refine (hvt.add (hGt.const_mul (d : ℝ))).congr_deriv ?_
      dsimp only
      ring

/-- Lower-right `2 × 2` block `M₂₂(t) = [[-2 F(t) - ν, -1], [1 - d G(t), -d F(t)]]` in the Radon
linearization `\eqref{M}` of `\eqref{uv}`. -/
def plasmaRiccatiM22 (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then -2 * F t - ν else -1)
    else (if j = 0 then 1 - (d : ℝ) * G t else -(d : ℝ) * F t)

@[simp, grind =]
theorem plasmaRiccatiM22_apply (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) (i j : Fin 2) :
    plasmaRiccatiM22 d ν F G t i j =
      if i = 0 then (if j = 0 then -2 * F t - ν else -1)
      else (if j = 0 then 1 - (d : ℝ) * G t else -(d : ℝ) * F t) := rfl

/-- Column vector `W(t) = (u(t), v(t))ᵀ : Matrix (Fin 2) (Fin 1) ℝ` in `\eqref{M}`. -/
def uvMatrix (u v : ℝ → ℝ) (t : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  Matrix.of fun i _ ↦ if i = 0 then u t else v t

@[simp, grind =]
theorem uvMatrix_apply (u v : ℝ → ℝ) (t : ℝ) (i : Fin 2) (j : Fin 1) :
    uvMatrix u v t i j = if i = 0 then u t else v t := rfl

/-- Exact equivalence between the scalar system `IsPerturbedDivODE` (`\eqref{uv}`) and the `2 × 1`
rectangular matrix Riccati ODE `Matrix.IsRectRiccatiSolOn` (`\eqref{Ric}`, `\eqref{M}`). -/
theorem isPerturbedDivODE_iff_isRectRiccatiSolOn {d : ℕ} {ν : ℝ}
    {F G u v : ℝ → ℝ} {J : Set ℝ} :
    IsPerturbedDivODE d ν F G u v J ↔
      Matrix.IsRectRiccatiSolOn (fun _ ↦ 0) (fun _ ↦ Matrix.radonCouplingRow)
        (fun _ ↦ 0) (plasmaRiccatiM22 d ν F G) (uvMatrix u v) J := by
  simp only [IsPerturbedDivODE, Matrix.isRectRiccatiSolOn_iff,
    Matrix.hasDerivWithinAt_iff_entry, Matrix.riccatiRHS_apply]
  refine ⟨fun h t ht i j ↦ ?_, fun h t ht ↦ ?_⟩
  · obtain ⟨hu, hv⟩ := h t ht
    fin_cases i <;> fin_cases j
    · refine hu.congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · refine hv.congr_deriv ?_
      simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
  · refine ⟨(h t ht 0 0).congr_deriv ?_, (h t ht 1 0).congr_deriv ?_⟩
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring
    · simp [Matrix.mul_apply, Fin.sum_univ_two]
      ring

/-- Hill/Sturm–Liouville coefficient `J(t)` in `\eqref{J}`:
`J = 1 - ν^2 / 4 - ((d - 2)(d - 4) / 4) F^2 + (d - 2) ν F - ((d + 2) / 2) G`. -/
noncomputable def hillPotentialJ (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  1 - ν ^ 2 / 4 - (((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F t ^ 2 +
    ((d : ℝ) - 2) * ν * F t - (((d : ℝ) + 2) / 2) * G t

theorem hillPotentialJ_def (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) :
    hillPotentialJ d ν F G t =
      1 - ν ^ 2 / 4 - (((d : ℝ) - 2) * ((d : ℝ) - 4) / 4) * F t ^ 2 +
        ((d : ℝ) - 2) * ν * F t - (((d : ℝ) + 2) / 2) * G t := rfl

/-- First-order system form of the scalar Hill ODE `\eqref{H}`: `H' = Z`, `Z' = -J H`. -/
def IsHillSol (d : ℕ) (ν : ℝ) (F G H Z : ℝ → ℝ) (J : Set ℝ) : Prop :=
  ∀ t ∈ J,
    HasDerivWithinAt H (Z t) J t ∧
    HasDerivWithinAt Z (-hillPotentialJ d ν F G t * H t) J t

end CharacteristicODEs

/-! ### 4. Lyapunov Integrals and Threshold Functionals (`\eqref{Int_d}`, `\eqref{suffcond1}`) -/

section Functionals

/-- Conserved energy / Lyapunov function `Φ(G, F)` in `{G < 1 / d}` (`\eqref{Int_d}` for `d ≠ 2`,
`\eqref{Int_2}` for `d = 2`). -/
noncomputable def lyapunovPhi (d : ℕ) (G F : ℝ) : ℝ :=
  if d = 2 then
    (2 * F ^ 2 + Real.log (1 - 2 * G) * (1 - 2 * G) + 1) / (2 * (1 - 2 * G))
  else
    (((d : ℝ) - 2) * F ^ 2 - 2 * G + 1) /
      (((d : ℝ) - 2) * (1 - (d : ℝ) * G) ^ ((2 : ℝ) / (d : ℝ)))

/-- Damping exponential factor `S(t) = exp(-((d + 2) / 2) ∫₀ᵗ F(ξ) dξ)` (`\eqref{SG}`). -/
noncomputable def radonWeightS (d : ℕ) (intF : ℝ → ℝ) (t : ℝ) : ℝ :=
  Real.exp (-(((d : ℝ) + 2) / 2) * intF t)

theorem radonWeightS_def (d : ℕ) (intF : ℝ → ℝ) (t : ℝ) :
    radonWeightS d intF t = Real.exp (-(((d : ℝ) + 2) / 2) * intF t) := rfl

/-- Perturbation integrand `ϕ(t)` in `\eqref{H1}`:
`ϕ = -((d + 2) / 2) G + (d - 2) ν F - ((d - 2)(d - 4) / 2) F^2`. -/
noncomputable def phiIntegrand (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(((d : ℝ) + 2) / 2) * G t + ((d : ℝ) - 2) * ν * F t -
    (((d : ℝ) - 2) * ((d : ℝ) - 4) / 2) * F t ^ 2

theorem phiIntegrand_def (d : ℕ) (ν : ℝ) (F G : ℝ → ℝ) (t : ℝ) :
    phiIntegrand d ν F G t =
      -(((d : ℝ) + 2) / 2) * G t + ((d : ℝ) - 2) * ν * F t -
        (((d : ℝ) - 2) * ((d : ℝ) - 4) / 2) * F t ^ 2 := rfl

/-- Initial Hill value `H₀ = u₀` (`\eqref{H0}`). -/
def h0Val (u₀ : ℝ) : ℝ := u₀

theorem h0Val_def (u₀ : ℝ) : h0Val u₀ = u₀ := rfl

/-- Initial Hill derivative `H₁ = ((d - 2)/2 * F₀ - ν/2) * u₀ - v₀` (`\eqref{H0}`). -/
noncomputable def h1Val (d : ℕ) (ν F₀ u₀ v₀ : ℝ) : ℝ :=
  (((d : ℝ) - 2) / 2 * F₀ - ν / 2) * u₀ - v₀

theorem h1Val_def (d : ℕ) (ν F₀ u₀ v₀ : ℝ) :
    h1Val d ν F₀ u₀ v₀ = (((d : ℝ) - 2) / 2 * F₀ - ν / 2) * u₀ - v₀ := rfl

/-- Exact maximum value of `F^2` along the level curve `Φ(G, F) = Φ(G₀, F₀)` for `d > 2`:
`max F^2 = (((d - 2) C_d)^{d / (d - 2)} - 1) / d` (and `0` for `d ≤ 2`). -/
noncomputable def maxFSqBound (d : ℕ) (G₀ F₀ : ℝ) : ℝ :=
  if 2 < d then
    ((((d : ℝ) - 2) * lyapunovPhi d G₀ F₀) ^ ((d : ℝ) / ((d : ℝ) - 2)) - 1) / (d : ℝ)
  else
    0

/-- Sharp upper bound `J_+` on `hillPotentialJ` along a trajectory bounded by `G ≥ G_-` and
`F^2 ≤ F_max^2` (valid for all `d ≥ 2`, including `d = 3`). -/
noncomputable def jPlusSharp (d : ℕ) (ν GMinus fMaxSq : ℝ) : ℝ :=
  1 - ν ^ 2 / 4 - (((d : ℝ) + 2) / 2) * GMinus +
    ((d : ℝ) - 2) * ν * Real.sqrt fMaxSq +
    (if d = 3 then fMaxSq / 4 else 0)

theorem jPlusSharp_def (d : ℕ) (ν GMinus fMaxSq : ℝ) :
    jPlusSharp d ν GMinus fMaxSq =
      1 - ν ^ 2 / 4 - (((d : ℝ) + 2) / 2) * GMinus +
        ((d : ℝ) - 2) * ν * Real.sqrt fMaxSq +
        (if d = 3 then fMaxSq / 4 else 0) := rfl

/-- Literal formula for `J_+` from Section 1 (line 208) of `arXiv:2301.00782`. -/
noncomputable def jPlusPaper (d : ℕ) (ν GMinus FPlus : ℝ) : ℝ :=
  let delta : ℝ := if d = 3 then 1 else 0
  1 - ν ^ 2 / 4 - (((d : ℝ) + 2) / 2) * GMinus +
    ν * ((d : ℝ) - 2) * FPlus +
    (1 - delta) * (((d : ℝ) - 2) * ((d : ℝ) - 4) / 2) * FPlus ^ 2

theorem jPlusPaper_def (d : ℕ) (ν GMinus FPlus : ℝ) :
    jPlusPaper d ν GMinus FPlus =
      let delta : ℝ := if d = 3 then 1 else 0
      1 - ν ^ 2 / 4 - (((d : ℝ) + 2) / 2) * GMinus +
        ν * ((d : ℝ) - 2) * FPlus +
        (1 - delta) * (((d : ℝ) - 2) * ((d : ℝ) - 4) / 2) * FPlus ^ 2 := rfl

/-- Boundary amplification factor `M(G_b, G₀) = ((1 - d G_b) / (1 - d G₀))^{(d + 2) / (2 d)}`
(`\eqref{M1}`). -/
noncomputable def mFactor (d : ℕ) (Gb G₀ : ℝ) : ℝ :=
  ((1 - (d : ℝ) * Gb) / (1 - (d : ℝ) * G₀)) ^ (((d : ℝ) + 2) / (2 * (d : ℝ)))

theorem mFactor_def (d : ℕ) (Gb G₀ : ℝ) :
    mFactor d Gb G₀ =
      ((1 - (d : ℝ) * Gb) / (1 - (d : ℝ) * G₀)) ^ (((d : ℝ) + 2) / (2 * (d : ℝ))) := rfl

/-- Functional `ℱ₁` from Theorem 2(a) (`\eqref{suffcond1}`). -/
noncomputable def f1Functional (ν MPlus H₀ H₁ intPhi : ℝ) : ℝ :=
  (2 / ν) * MPlus * Real.sqrt (H₀ ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * H₁ ^ 2) * Real.exp intPhi

theorem f1Functional_def (ν MPlus H₀ H₁ intPhi : ℝ) :
    f1Functional ν MPlus H₀ H₁ intPhi =
      (2 / ν) * MPlus * Real.sqrt (H₀ ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * H₁ ^ 2) * Real.exp intPhi := rfl

/-- Functional `ℱ₂` from Theorem 2(b) (`\eqref{suffcond2}`). -/
noncomputable def f2Functional (T ν MPlus JPlus H₀ H₁ : ℝ) : ℝ :=
  (2 / ν) * MPlus * Real.sqrt (H₀ ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * H₁ ^ 2) *
    Real.exp ((JPlus - 1 + ν ^ 2 / 4) * T)

theorem f2Functional_def (T ν MPlus JPlus H₀ H₁ : ℝ) :
    f2Functional T ν MPlus JPlus H₀ H₁ =
      (2 / ν) * MPlus * Real.sqrt (H₀ ^ 2 + (1 - ν ^ 2 / 4)⁻¹ * H₁ ^ 2) *
        Real.exp ((JPlus - 1 + ν ^ 2 / 4) * T) := rfl

/-- Literal functional `ℱ₃` from Theorem 2(c) (`\eqref{suffcond3}`). -/
noncomputable def f3FunctionalPaper (ν MMinus JPlus H₀ H₁ : ℝ) : ℝ :=
  (2 / ν) * MMinus * Real.sqrt (H₀ ^ 2 + JPlus⁻¹ * H₁ ^ 2)

theorem f3FunctionalPaper_def (ν MMinus JPlus H₀ H₁ : ℝ) :
    f3FunctionalPaper ν MMinus JPlus H₀ H₁ =
      (2 / ν) * MMinus * Real.sqrt (H₀ ^ 2 + JPlus⁻¹ * H₁ ^ 2) := rfl

end Functionals

end Papers.arxiv_2301_00782

end
