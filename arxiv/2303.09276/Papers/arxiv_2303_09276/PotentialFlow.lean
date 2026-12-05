module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Li, "On coupled envelope evolution
   equations in the Hamiltonian theory of nonlinear surface gravity waves", arXiv:2303.09276
   (v1), https://arxiv.org/abs/2303.09276v1, DOI: https://doi.org/10.1017/jfm.2023.205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09276.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Order.Interval.Finset.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Potential Flow Formulation and High-Order Spectral Expansion

Formalization of the potential-flow boundary value problem, Zakharov free-surface reformulation,
modal potential vertical structure, and High-Order Spectral (HOS) perturbation recursion from
Yan Li's *On coupled envelope evolution equations in the Hamiltonian theory of nonlinear surface
gravity waves* (`arXiv:2303.09276v1`).

## Main declarations
- `surfacePsi`, `surfaceW`, `surfacePsi_hasDerivAt_t`, `surfacePsi_partialVec2`,
  `kinematic_bc_surface`, `dynamic_bc_surface`: free-surface chain rules and Zakharov boundary
  conditions (`eq:defs_psiW`, `eq:gvn_sf`, `eq:bcnew_sf`).
- `hasDerivAt_verticalProfile`, `deriv_verticalProfile_seabed`, `deriv_verticalProfile_zero`,
  `hasDerivAt_deriv_verticalProfile`, `iteratedDeriv_verticalProfile_even`,
  `iteratedDeriv_verticalProfile_odd`: vertical hyperbolic mode tower.
- `mode3D`, `mode3D_seabed_deriv`, `mode3D_laplace`, `modalPotential_zero`,
  `modalPotential_seabed_deriv`, `modalPotential_surface_deriv`, `modalPotential_laplace`:
  three-dimensional Laplace equation and seabed/surface boundary conditions for `eq:phij_ifft`,
  `eq:B11_def`, and `eq:Bmj`.
- `hosPhi0Rec`, `hosWDef`, `hosPhi0_taylor_cancellation`, `hosW_taylor_expansion`,
  `hosScriptW`, `hosScriptT`, `hos_series_matches_bcnew_sf`: HOS Taylor recursion (`eq:phim0_def`,
  `eq:Wm_hos`) and nonlinear forcing terms (`eq:ode_zetapsi`, `eq:mw_mt`, `eq:mwm_hdef`,
  `eq:mtm_hdef`, Appendix B.2 forcing formulas).

## Source correspondence
- `production.tex`: §2.1–2.3 (`sec:problem_Def`, lines 282–373),
  §3.1 (`sec:reviewHOS`, lines 473–578), §4.3 (`eq:B11_def`, `eq:Bmj`), Appendix B.2 (lines
  2553–2561).

## Formalization Notes
- Line 545 prints `\mt_1 \equiv \mw^{(1)} = 0`; the intended identity is `\mt_1 \equiv \mt^{(1)}
  = 0` (both equal `0`, formalized in `hosScriptT_one` and `hosScriptTM_one`).
- Line 2561 prints `\sum_{n=1}^{m-3} W^{(n)} W^{(m-n)}` in the `(∇ζ)²` contribution to `\mt^{(m)}`,
  where the second index should be `W^{(m-2-n)}` since `(∇ζ)²` already carries `O(ε²)`. This
  repair agrees with `eq:mtm_hdef` at `m = 4, 5` (lines 568, 570) and with
  `hos_series_matches_bcnew_sf`.
-/

namespace Papers.arxiv_2303_09276

open MeasureTheory
open scoped InnerProductSpace Topology

public section

/-! ### 1. Free-surface potential, vertical velocity, and Zakharov chain rules -/

/-- Free-surface velocity potential `ψ(x, t) = Φ(x, ζ(x, t), t)`. -/
def surfacePsi (Φ : Vec2 → ℝ → ℝ → ℝ) (ζ : Vec2 → ℝ → ℝ) (x : Vec2) (t : ℝ) : ℝ :=
  Φ x (ζ x t) t

theorem surfacePsi_def : surfacePsi = fun Φ ζ x t ↦ Φ x (ζ x t) t := by
  funext Φ ζ x t; unfold surfacePsi; rfl

@[simp] theorem surfacePsi_apply (Φ : Vec2 → ℝ → ℝ → ℝ) (ζ : Vec2 → ℝ → ℝ) (x : Vec2) (t : ℝ) :
    surfacePsi Φ ζ x t = Φ x (ζ x t) t := by rw [surfacePsi_def]

/-- Free-surface vertical velocity `W(x, t) = ∂_z Φ(x, z, t)|_{z = ζ(x, t)}`. -/
noncomputable def surfaceW (Φ : Vec2 → ℝ → ℝ → ℝ) (ζ : Vec2 → ℝ → ℝ) (x : Vec2) (t : ℝ) : ℝ :=
  deriv (fun z ↦ Φ x z t) (ζ x t)

theorem surfaceW_def : surfaceW = fun Φ ζ x t ↦ deriv (fun z ↦ Φ x z t) (ζ x t) := by
  funext Φ ζ x t; unfold surfaceW; rfl

@[simp] theorem surfaceW_apply (Φ : Vec2 → ℝ → ℝ → ℝ) (ζ : Vec2 → ℝ → ℝ) (x : Vec2) (t : ℝ) :
    surfaceW Φ ζ x t = deriv (fun z ↦ Φ x z t) (ζ x t) := by rw [surfaceW_def]

private lemma vec2_eq_basis_sum (v : Vec2) :
    v = v 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      v 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by ext i; fin_cases i <;> simp

/-- Squared operator norm of a linear functional on `Vec2` equals the sum of squared coordinate
values. -/
theorem clm_vec2_norm_sq (L : Vec2 →L[ℝ] ℝ) :
    ‖L‖ ^ 2 = (L (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 +
      (L (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 := by
  let e0 : Vec2 := EuclideanSpace.single 0 (1 : ℝ)
  let e1 : Vec2 := EuclideanSpace.single 1 (1 : ℝ)
  let g : Vec2 := L e0 • e0 + L e1 • e1
  have hL : L = innerSL ℝ g := by
    ext v; rw [innerSL_apply_apply]; conv_lhs => rw [vec2_eq_basis_sum v]
    simp only [g, e0, e1, map_add, map_smul, smul_eq_mul, inner_add_left, inner_smul_left,
      EuclideanSpace.inner_single_left, RCLike.conj_to_real, one_mul]; ring
  have hnorm : ‖L‖ ^ 2 = ‖g‖ ^ 2 := by rw [hL, innerSL_apply_norm]
  rw [hnorm, PiLp.norm_sq_eq_of_L2]
  simp [g, e0, e1, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PiLp.single_apply]

/-- Squared norm of the horizontal gradient `‖∇f(x)‖²` equals `(∂_0 f(x))² + (∂_1 f(x))²`. -/
theorem fderiv_vec2_norm_sq (f : Vec2 → ℝ) (x : Vec2) :
    ‖fderiv ℝ f x‖ ^ 2 = (fderiv ℝ f x (EuclideanSpace.single 0 (1 : ℝ))) ^ 2 +
      (fderiv ℝ f x (EuclideanSpace.single 1 (1 : ℝ))) ^ 2 := clm_vec2_norm_sq (fderiv ℝ f x)

/-- Casting a real scalar field `Vec2 → ℝ` to `ℂ` commutes with `partialVec2`. -/
theorem partialVec2_ofReal (l : Fin 2) (f : Vec2 → ℝ) (x : Vec2) :
    partialVec2 l (fun y ↦ (f y : ℂ)) x =
      (fderiv ℝ f x (EuclideanSpace.single l (1 : ℝ)) : ℂ) := by
  rw [partialVec2_apply]
  by_cases hf : DifferentiableAt ℝ f x
  · have hfd := (Complex.ofRealCLM.hasFDerivAt.comp x hf.hasFDerivAt).fderiv
    change (fderiv ℝ (Complex.ofRealCLM ∘ f) x) (EuclideanSpace.single l (1 : ℝ)) = _; rw [hfd]; rfl
  · have hnf : ¬DifferentiableAt ℝ (fun y ↦ (f y : ℂ)) x :=
      fun hc ↦ hf (Complex.reCLM.differentiableAt.comp x hc)
    rw [fderiv_zero_of_not_differentiableAt hf, fderiv_zero_of_not_differentiableAt hnf]; simp

/-- Time derivative chain rule `∂_t ψ = ∂_t Φ|_{z = ζ} + W ∂_t ζ`. -/
theorem surfacePsi_hasDerivAt_t
    {Φ : Vec2 → ℝ → ℝ → ℝ} {ζ : Vec2 → ℝ → ℝ} {x : Vec2} {t : ℝ}
    {Dzt : ℝ × ℝ →L[ℝ] ℝ} {dζt : ℝ}
    (hΦ : HasFDerivAt (fun p : ℝ × ℝ ↦ Φ x p.1 p.2) Dzt (ζ x t, t))
    (hζ : HasDerivAt (fun s ↦ ζ x s) dζt t) :
    HasDerivAt (fun s ↦ surfacePsi Φ ζ x s)
      (deriv (fun s ↦ Φ x (ζ x t) s) t + surfaceW Φ ζ x t * deriv (fun s ↦ ζ x s) t) t := by
  have hcomp : HasDerivAt ((fun p : ℝ × ℝ ↦ Φ x p.1 p.2) ∘ fun s ↦ (ζ x s, s))
      (Dzt (dζt, 1)) t :=
    hΦ.comp_hasDerivAt_of_eq t (hζ.prodMk (hasDerivAt_id t)) rfl
  have hz : HasDerivAt (fun z ↦ Φ x z t) (Dzt (1, 0)) (ζ x t) := by
    simpa [Function.comp_def] using
      hΦ.comp_hasDerivAt (ζ x t) ((hasDerivAt_id (ζ x t)).prodMk (hasDerivAt_const (ζ x t) t))
  have ht : HasDerivAt (fun s ↦ Φ x (ζ x t) s) (Dzt (0, 1)) t := by
    simpa [Function.comp_def] using
      hΦ.comp_hasDerivAt t ((hasDerivAt_const t (ζ x t)).prodMk (hasDerivAt_id t))
  have hpair : (dζt, (1 : ℝ)) = dζt • (1, (0 : ℝ)) + (0, (1 : ℝ)) := by ext <;> simp
  have hval : Dzt (dζt, 1) =
      deriv (fun s ↦ Φ x (ζ x t) s) t + surfaceW Φ ζ x t * deriv (fun s ↦ ζ x s) t := by
    rw [hpair, map_add, map_smul, smul_eq_mul, surfaceW_apply, hz.deriv, ht.deriv, hζ.deriv]; ring
  simpa only [Function.comp_def, surfacePsi_apply, hval] using hcomp

/-- Horizontal Fréchet derivative chain rule `∇ψ = ∇Φ|_{z = ζ} + W ∇ζ`. -/
theorem surfacePsi_hasFDerivAt_x
    {Φ : Vec2 → ℝ → ℝ → ℝ} {ζ : Vec2 → ℝ → ℝ} {x : Vec2} {t : ℝ}
    {Dxz : Vec2 × ℝ →L[ℝ] ℝ} {Dζx : Vec2 →L[ℝ] ℝ}
    (hΦ : HasFDerivAt (fun p : Vec2 × ℝ ↦ Φ p.1 p.2 t) Dxz (x, ζ x t))
    (hζ : HasFDerivAt (fun y ↦ ζ y t) Dζx x) :
    HasFDerivAt (fun y ↦ surfacePsi Φ ζ y t)
      (fderiv ℝ (fun y ↦ Φ y (ζ x t) t) x + surfaceW Φ ζ x t • fderiv ℝ (fun y ↦ ζ y t) x) x := by
  have hcomp : HasFDerivAt (fun y ↦ Φ y (ζ y t) t)
      (Dxz.comp ((ContinuousLinearMap.id ℝ Vec2).prod Dζx)) x := by
    simpa [Function.comp_def] using
      hΦ.comp x ((ContinuousLinearMap.id ℝ Vec2).hasFDerivAt.prodMk hζ)
  have hx : HasFDerivAt (fun y ↦ Φ y (ζ x t) t)
      (Dxz.comp (ContinuousLinearMap.inl ℝ Vec2 ℝ)) x := by
    simpa [Function.comp_def] using hΦ.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x (ζ x t))
  have hz : HasDerivAt (fun z ↦ Φ x z t) (Dxz (0, 1)) (ζ x t) := by
    simpa [Function.comp_def] using
      hΦ.comp_hasDerivAt (ζ x t) ((hasDerivAt_const (ζ x t) x).prodMk (hasDerivAt_id (ζ x t)))
  have hclm : Dxz.comp ((ContinuousLinearMap.id ℝ Vec2).prod Dζx) =
      fderiv ℝ (fun y ↦ Φ y (ζ x t) t) x + surfaceW Φ ζ x t • fderiv ℝ (fun y ↦ ζ y t) x := by
    ext v; rw [hx.fderiv, hζ.fderiv, surfaceW_apply, hz.deriv]
    have hv : (v, Dζx v) = (v, (0 : ℝ)) + Dζx v • ((0 : Vec2), (1 : ℝ)) := by ext <;> simp
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.id_apply, add_apply, smul_apply, ContinuousLinearMap.inl_apply,
      smul_eq_mul]
    rw [hv, map_add, map_smul, smul_eq_mul, mul_comm (Dζx v)]
  simpa only [surfacePsi_apply, hclm] using hcomp

/-- Componentwise horizontal chain rule `∂_{x_l} ψ = ∂_{x_l} Φ|_{z = ζ} + W ∂_{x_l} ζ`
expressed via `partialVec2`. -/
theorem surfacePsi_partialVec2
    {Φ : Vec2 → ℝ → ℝ → ℝ} {ζ : Vec2 → ℝ → ℝ} {x : Vec2} {t : ℝ} (l : Fin 2)
    {Dxz : Vec2 × ℝ →L[ℝ] ℝ} {Dζx : Vec2 →L[ℝ] ℝ}
    (hΦ : HasFDerivAt (fun p : Vec2 × ℝ ↦ Φ p.1 p.2 t) Dxz (x, ζ x t))
    (hζ : HasFDerivAt (fun y ↦ ζ y t) Dζx x) :
    partialVec2 l (fun y ↦ (surfacePsi Φ ζ y t : ℂ)) x =
      partialVec2 l (fun y ↦ (Φ y (ζ x t) t : ℂ)) x +
        (surfaceW Φ ζ x t : ℂ) * partialVec2 l (fun y ↦ (ζ y t : ℂ)) x := by
  simp only [partialVec2_ofReal, (surfacePsi_hasFDerivAt_x hΦ hζ).fderiv,
    add_apply, smul_apply, smul_eq_mul, Complex.ofReal_add, Complex.ofReal_mul]

/-- Free-surface kinematic boundary condition reformulated in `(ζ, ψ, W)`:
if `∂_t ζ + ∇Φ|_{z=ζ} · ∇ζ - W = 0`, then `∂_t ζ - W = -∇ψ · ∇ζ + W ‖∇ζ‖²`. -/
theorem kinematic_bc_surface
    {Φ : Vec2 → ℝ → ℝ → ℝ} {ζ : Vec2 → ℝ → ℝ} {x : Vec2} {t : ℝ}
    {Dxz : Vec2 × ℝ →L[ℝ] ℝ} {Dζx : Vec2 →L[ℝ] ℝ}
    (hΦ : HasFDerivAt (fun p : Vec2 × ℝ ↦ Φ p.1 p.2 t) Dxz (x, ζ x t))
    (hζ : HasFDerivAt (fun y ↦ ζ y t) Dζx x)
    (hkin : deriv (fun s ↦ ζ x s) t + (∑ l : Fin 2,
      fderiv ℝ (fun y ↦ Φ y (ζ x t) t) x (EuclideanSpace.single l 1) *
      fderiv ℝ (fun y ↦ ζ y t) x (EuclideanSpace.single l 1)) - surfaceW Φ ζ x t = 0) :
    deriv (fun s ↦ ζ x s) t - surfaceW Φ ζ x t = -(∑ l : Fin 2,
      fderiv ℝ (fun y ↦ surfacePsi Φ ζ y t) x (EuclideanSpace.single l 1) *
      fderiv ℝ (fun y ↦ ζ y t) x (EuclideanSpace.single l 1)) +
      surfaceW Φ ζ x t * ‖fderiv ℝ (fun y ↦ ζ y t) x‖ ^ 2 := by
  rw [(surfacePsi_hasFDerivAt_x hΦ hζ).fderiv, fderiv_vec2_norm_sq]
  simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul] at hkin ⊢; linarith

/-- Free-surface dynamic boundary condition reformulated in `(ζ, ψ, W)`:
given both surface boundary conditions, `∂_t ψ + g ζ = -(1/2) ‖∇ψ‖² + (1/2) W² (1 + ‖∇ζ‖²)`. -/
theorem dynamic_bc_surface
    {Φ : Vec2 → ℝ → ℝ → ℝ} {ζ : Vec2 → ℝ → ℝ} {g : ℝ} {x : Vec2} {t : ℝ}
    {Dxz : Vec2 × ℝ →L[ℝ] ℝ} {Dzt : ℝ × ℝ →L[ℝ] ℝ} {Dζx : Vec2 →L[ℝ] ℝ} {dζt : ℝ}
    (hΦx : HasFDerivAt (fun p : Vec2 × ℝ ↦ Φ p.1 p.2 t) Dxz (x, ζ x t))
    (hΦt : HasFDerivAt (fun p : ℝ × ℝ ↦ Φ x p.1 p.2) Dzt (ζ x t, t))
    (hζx : HasFDerivAt (fun y ↦ ζ y t) Dζx x)
    (hζt : HasDerivAt (fun s ↦ ζ x s) dζt t)
    (hkin : deriv (fun s ↦ ζ x s) t + (∑ l : Fin 2,
      fderiv ℝ (fun y ↦ Φ y (ζ x t) t) x (EuclideanSpace.single l 1) *
      fderiv ℝ (fun y ↦ ζ y t) x (EuclideanSpace.single l 1)) - surfaceW Φ ζ x t = 0)
    (hdyn : deriv (fun s ↦ Φ x (ζ x t) s) t + g * ζ x t +
      (1 / 2 : ℝ) * (‖fderiv ℝ (fun y ↦ Φ y (ζ x t) t) x‖ ^ 2 + surfaceW Φ ζ x t ^ 2) = 0) :
    deriv (fun s ↦ surfacePsi Φ ζ x s) t + g * ζ x t =
      -(1 / 2 : ℝ) * ‖fderiv ℝ (fun y ↦ surfacePsi Φ ζ y t) x‖ ^ 2 +
        (1 / 2 : ℝ) * surfaceW Φ ζ x t ^ 2 * (1 + ‖fderiv ℝ (fun y ↦ ζ y t) x‖ ^ 2) := by
  simp_rw [fderiv_vec2_norm_sq] at hdyn ⊢
  rw [(surfacePsi_hasDerivAt_t hΦt hζt).deriv, (surfacePsi_hasFDerivAt_x hΦx hζx).fderiv]
  simp only [Fin.sum_univ_two, add_apply, smul_apply, smul_eq_mul] at hkin hdyn ⊢
  linear_combination hdyn + surfaceW Φ ζ x t * hkin

/-! ### 2. Vertical profile derivative tower, 3D modes, and `modalPotential` -/

/-- Exact vertical derivative of `verticalProfile h κ`. -/
theorem hasDerivAt_verticalProfile (h : ℝ) (κ : Vec2) (z : ℝ) :
    HasDerivAt (verticalProfile h κ)
      (‖κ‖ * Real.sinh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h)) z := by
  have hlin : HasDerivAt (fun w ↦ ‖κ‖ * (w + h)) ‖κ‖ z := by
    simpa using ((hasDerivAt_id z).add_const h).const_mul ‖κ‖
  simpa [Function.comp_def, verticalProfile_def, mul_comm ‖κ‖] using
    ((Real.hasDerivAt_cosh (‖κ‖ * (z + h))).comp z hlin).div_const (Real.cosh (‖κ‖ * h))

/-- Pointwise formula for `deriv (verticalProfile h κ) z`. -/
theorem deriv_verticalProfile (h : ℝ) (κ : Vec2) (z : ℝ) :
    deriv (verticalProfile h κ) z =
      ‖κ‖ * Real.sinh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h) :=
  (hasDerivAt_verticalProfile h κ z).deriv

/-- Seabed zero normal-velocity boundary condition `∂_z verticalProfile h κ (-h) = 0`. -/
theorem deriv_verticalProfile_seabed (h : ℝ) (κ : Vec2) :
    deriv (verticalProfile h κ) (-h) = 0 := by simp [deriv_verticalProfile]

/-- Still-water surface vertical derivative `∂_z verticalProfile h κ 0 = ‖κ‖ tanh(‖κ‖ h)`. -/
theorem deriv_verticalProfile_zero (h : ℝ) (κ : Vec2) :
    deriv (verticalProfile h κ) 0 = ‖κ‖ * Real.tanh (‖κ‖ * h) := by
  rw [deriv_verticalProfile, zero_add, mul_div_assoc, Real.tanh_eq_sinh_div_cosh]

/-- Second derivative relation `∂_z (∂_z verticalProfile h κ) z = ‖κ‖² verticalProfile h κ z`. -/
theorem hasDerivAt_deriv_verticalProfile (h : ℝ) (κ : Vec2) (z : ℝ) :
    HasDerivAt (deriv (verticalProfile h κ)) (‖κ‖ ^ 2 * verticalProfile h κ z) z := by
  have hlin : HasDerivAt (fun w ↦ ‖κ‖ * (w + h)) ‖κ‖ z := by
    simpa using ((hasDerivAt_id z).add_const h).const_mul ‖κ‖
  have hquot := (((Real.hasDerivAt_sinh (‖κ‖ * (z + h))).comp z hlin).const_mul ‖κ‖).div_const
    (Real.cosh (‖κ‖ * h))
  have hfun : (fun x ↦ ‖κ‖ * (Real.sinh ∘ fun w ↦ ‖κ‖ * (w + h)) x / Real.cosh (‖κ‖ * h)) =
      deriv (verticalProfile h κ) := funext fun w ↦ (deriv_verticalProfile h κ w).symm
  have hval : ‖κ‖ * (Real.cosh (‖κ‖ * (z + h)) * ‖κ‖) / Real.cosh (‖κ‖ * h) =
      ‖κ‖ ^ 2 * verticalProfile h κ z := by rw [verticalProfile_apply]; ring
  rw [hfun, hval] at hquot; exact hquot

/-- Pointwise second vertical derivative of `verticalProfile`. -/
theorem deriv_deriv_verticalProfile (h : ℝ) (κ : Vec2) (z : ℝ) :
    deriv (deriv (verticalProfile h κ)) z = ‖κ‖ ^ 2 * verticalProfile h κ z :=
  (hasDerivAt_deriv_verticalProfile h κ z).deriv

/-- Even-order vertical iterated derivatives
`∂_z^{2k} verticalProfile = ‖κ‖^{2k} verticalProfile`. -/
theorem iteratedDeriv_verticalProfile_even (h : ℝ) (κ : Vec2) (k : ℕ) (z : ℝ) :
    iteratedDeriv (2 * k) (verticalProfile h κ) z = ‖κ‖ ^ (2 * k) * verticalProfile h κ z := by
  induction k generalizing z with
  | zero => simp
  | succ k ih =>
    have hd : deriv (deriv (verticalProfile h κ)) =
        fun w ↦ ‖κ‖ ^ 2 * verticalProfile h κ w := funext (deriv_deriv_verticalProfile h κ)
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, iteratedDeriv_succ', iteratedDeriv_succ']
    change iteratedDeriv (2 * k) (deriv (deriv (verticalProfile h κ))) z = _
    rw [hd, iteratedDeriv_const_mul_field, ih z]; ring

/-- Odd-order vertical iterated derivatives of `verticalProfile`. -/
theorem iteratedDeriv_verticalProfile_odd (h : ℝ) (κ : Vec2) (k : ℕ) (z : ℝ) :
    iteratedDeriv (2 * k + 1) (verticalProfile h κ) z =
      ‖κ‖ ^ (2 * k + 1) * Real.sinh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h) := by
  have hev : iteratedDeriv (2 * k) (verticalProfile h κ) =
      fun w ↦ ‖κ‖ ^ (2 * k) * verticalProfile h κ w :=
    funext (iteratedDeriv_verticalProfile_even h κ k)
  rw [iteratedDeriv_succ, hev, deriv_const_mul_field, deriv_verticalProfile]; ring

/-- Even-order vertical iterated derivatives at `z = 0`. -/
theorem iteratedDeriv_verticalProfile_even_zero (h : ℝ) (κ : Vec2) (k : ℕ) :
    iteratedDeriv (2 * k) (verticalProfile h κ) 0 = ‖κ‖ ^ (2 * k) := by
  rw [iteratedDeriv_verticalProfile_even, verticalProfile_zero, mul_one]

/-- Odd-order vertical iterated derivatives at `z = 0`. -/
theorem iteratedDeriv_verticalProfile_odd_zero (h : ℝ) (κ : Vec2) (k : ℕ) :
    iteratedDeriv (2 * k + 1) (verticalProfile h κ) 0 =
      ‖κ‖ ^ (2 * k + 1) * Real.tanh (‖κ‖ * h) := by
  rw [iteratedDeriv_verticalProfile_odd, zero_add, mul_div_assoc, Real.tanh_eq_sinh_div_cosh,
    pow_succ', mul_assoc]

private lemma abs_verticalProfile_le (h : ℝ) (κ : Vec2) (z : ℝ) :
    |verticalProfile h κ z| ≤ Real.exp (‖κ‖ * |z|) := by
  rw [verticalProfile_apply, abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _)),
    div_le_iff₀ (Real.cosh_pos _), Real.cosh_eq, Real.cosh_eq]
  have h1 : Real.exp (‖κ‖ * (z + h)) ≤ Real.exp (‖κ‖ * |z|) * Real.exp (‖κ‖ * h) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [le_abs_self z, norm_nonneg κ])
  have h2 : Real.exp (-(‖κ‖ * (z + h))) ≤ Real.exp (‖κ‖ * |z|) * Real.exp (-(‖κ‖ * h)) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by nlinarith [neg_le_abs z, norm_nonneg κ])
  linarith

private lemma abs_deriv_verticalProfile_le (h : ℝ) (κ : Vec2) (z : ℝ) :
    |deriv (verticalProfile h κ) z| ≤ ‖κ‖ * Real.exp (‖κ‖ * |z|) := by
  rw [deriv_verticalProfile, abs_div, abs_of_pos (Real.cosh_pos _), abs_mul,
    abs_of_nonneg (norm_nonneg κ)]
  have hsinh : |Real.sinh (‖κ‖ * (z + h))| ≤ Real.cosh (‖κ‖ * (z + h)) := by
    rw [Real.sinh_eq, Real.cosh_eq, abs_div, abs_two]
    have ht := abs_sub (Real.exp (‖κ‖ * (z + h))) (Real.exp (-(‖κ‖ * (z + h))))
    rw [abs_of_pos (Real.exp_pos _), abs_of_pos (Real.exp_pos _)] at ht; linarith
  have hcosh : Real.cosh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h) ≤ Real.exp (‖κ‖ * |z|) := by
    simpa [verticalProfile_apply, abs_of_pos (div_pos (Real.cosh_pos _) (Real.cosh_pos _))] using
      abs_verticalProfile_le h κ z
  calc ‖κ‖ * |Real.sinh (‖κ‖ * (z + h))| / Real.cosh (‖κ‖ * h)
    _ ≤ ‖κ‖ * (Real.cosh (‖κ‖ * (z + h)) / Real.cosh (‖κ‖ * h)) := by
        rw [← mul_div_assoc]; gcongr
    _ ≤ ‖κ‖ * Real.exp (‖κ‖ * |z|) := by gcongr

private lemma norm_vec2_sq_eq (u : Vec2) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]

/-- Complex Fourier-vertical 3D mode with envelope wavenumber shift `κ + j α k₀`. -/
noncomputable def mode3D (h : ℝ) (κ : Vec2) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) (x : Vec2) (z t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
    (verticalProfile h (κ + (j : ℝ) • (α • k₀)) z : ℂ) * carrierPhase k₀ ω₀ α β x t ^ j

theorem mode3D_def :
    mode3D = fun (h : ℝ) (κ : Vec2) (j : ℕ) (α : ℝ) (k₀ : Vec2) (ω₀ β : ℝ)
        (x : Vec2) (z t : ℝ) ↦
      Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
        (verticalProfile h (κ + (j : ℝ) • (α • k₀)) z : ℂ) * carrierPhase k₀ ω₀ α β x t ^ j := by
  funext h κ j α k₀ ω₀ β x z t; unfold mode3D; rfl

@[simp] theorem mode3D_apply (h : ℝ) (κ : Vec2) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) (x : Vec2) (z t : ℝ) :
    mode3D h κ j α k₀ ω₀ β x z t = Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
      (verticalProfile h (κ + (j : ℝ) • (α • k₀)) z : ℂ) * carrierPhase k₀ ω₀ α β x t ^ j := by
  rw [mode3D_def]

private lemma mode3D_eq_exp_shift (h : ℝ) (κ : Vec2) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) (x : Vec2) (z t : ℝ) :
    mode3D h κ j α k₀ ω₀ β x z t = (verticalProfile h (κ + (j : ℝ) • (α • k₀)) z : ℂ) *
      Complex.exp (-Complex.I * ((j : ℝ) * (β * ω₀ * t) : ℂ)) *
      Complex.exp (Complex.I * (⟪κ + (j : ℝ) • (α • k₀), x⟫_ℝ : ℂ)) := by
  rw [mode3D_apply, carrierPhase_apply, ← Complex.exp_nat_mul]
  have hexp : Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
      Complex.exp ((j : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ))) =
      Complex.exp (-Complex.I * ((j : ℝ) * (β * ω₀ * t) : ℂ)) *
        Complex.exp (Complex.I * (⟪κ + (j : ℝ) • (α • k₀), x⟫_ℝ : ℂ)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    simp only [inner_add_left, inner_smul_left, RCLike.conj_to_real]; push_cast; ring
  calc Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
        (verticalProfile h (κ + (j : ℝ) • (α • k₀)) z : ℂ) *
        Complex.exp ((j : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))
    _ = (verticalProfile h (κ + (j : ℝ) • (α • k₀)) z : ℂ) *
        (Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
          Complex.exp ((j : ℂ) * (Complex.I * ((α * ⟪k₀, x⟫_ℝ - β * ω₀ * t : ℝ) : ℂ)))) := by ring
    _ = _ := by rw [hexp]; ring

private lemma hasFDerivAt_exp_I_inner (u x : Vec2) :
    HasFDerivAt (fun y : Vec2 ↦ Complex.exp (Complex.I * (⟪u, y⟫_ℝ : ℂ)))
      ((innerSL ℝ u).smulRight (Complex.I * Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ)))) x := by
  have hi : HasFDerivAt (fun y : Vec2 ↦ (⟪u, y⟫_ℝ : ℂ))
      (Complex.ofRealCLM.comp (innerSL ℝ u)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ u).hasFDerivAt
  have he := (Complex.hasDerivAt_exp (Complex.I * (⟪u, x⟫_ℝ : ℂ))).comp_hasFDerivAt x
    (hi.const_mul Complex.I)
  have hclm : Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ)) •
      (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ u))) =
      (innerSL ℝ u).smulRight (Complex.I * Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ))) := by
    ext v; simp [Complex.real_smul]; ring
  change HasFDerivAt (Complex.exp ∘ fun y ↦ Complex.I * (⟪u, y⟫_ℝ : ℂ)) _ x; rwa [← hclm]

/-- Seabed zero vertical derivative for `mode3D`. -/
theorem mode3D_seabed_deriv (h : ℝ) (κ : Vec2) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) (x : Vec2) (t : ℝ) :
    deriv (fun w ↦ mode3D h κ j α k₀ ω₀ β x w t) (-h) = 0 := by
  have hv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt (-h)
    (hasDerivAt_verticalProfile h (κ + (j : ℝ) • (α • k₀)) (-h))
  have hfull := (hv.const_mul (Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)))).mul_const
    (carrierPhase k₀ ω₀ α β x t ^ j)
  have hfun : (fun w ↦ Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ)) *
      (verticalProfile h (κ + (j : ℝ) • (α • k₀)) w : ℂ) * carrierPhase k₀ ω₀ α β x t ^ j) =
      fun w ↦ mode3D h κ j α k₀ ω₀ β x w t := funext fun w ↦ (mode3D_apply ..).symm
  rw [show (Complex.ofRealCLM ∘ verticalProfile h (κ + (j : ℝ) • (α • k₀))) =
    fun w ↦ (verticalProfile h (κ + (j : ℝ) • (α • k₀)) w : ℂ) from rfl, hfun] at hfull
  rw [hfull.deriv, Complex.ofRealCLM_apply, ← deriv_verticalProfile, deriv_verticalProfile_seabed]
  simp

/-- Horizontal partial derivative of `mode3D` multiplies by `i (κ + j α k₀)_l`. -/
theorem mode3D_partialVec2 (l : Fin 2) (h : ℝ) (κ : Vec2) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) (x : Vec2) (z t : ℝ) :
    partialVec2 l (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t) x =
      Complex.I * ((κ + (j : ℝ) • (α • k₀)) l : ℂ) * mode3D h κ j α k₀ ω₀ β x z t := by
  rw [partialVec2_apply]
  let u := κ + (j : ℝ) • (α • k₀)
  let c : ℂ := (verticalProfile h u z : ℂ) *
    Complex.exp (-Complex.I * ((j : ℝ) * (β * ω₀ * t) : ℂ))
  have hfun : (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t) =
      fun y ↦ c * Complex.exp (Complex.I * (⟪u, y⟫_ℝ : ℂ)) :=
    funext fun y ↦ mode3D_eq_exp_shift h κ j α k₀ ω₀ β y z t
  rw [hfun, ((hasFDerivAt_exp_I_inner u x).const_mul c).fderiv]
  simp only [smul_apply, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, RCLike.conj_to_real, one_mul, Complex.real_smul, smul_eq_mul]
  rw [show c * ((u l : ℂ) * (Complex.I * Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ)))) =
    Complex.I * (u l : ℂ) * (c * Complex.exp (Complex.I * (⟪u, x⟫_ℝ : ℂ))) by ring,
    ← congrFun hfun x]

/-- Exact 3D Laplace equation `(∂²_{x₀} + ∂²_{x₁} + ∂²_z) mode3D = 0`. -/
theorem mode3D_laplace (h : ℝ) (κ : Vec2) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) (x : Vec2) (z t : ℝ) :
    partialVec2 0 (partialVec2 0 (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t)) x +
      partialVec2 1 (partialVec2 1 (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t)) x +
      iteratedDeriv 2 (fun w ↦ mode3D h κ j α k₀ ω₀ β x w t) z = 0 := by
  let u := κ + (j : ℝ) • (α • k₀)
  have hx : ∀ l : Fin 2,
      partialVec2 l (partialVec2 l (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t)) x =
        -((u l : ℂ) ^ 2) * mode3D h κ j α k₀ ω₀ β x z t := fun l ↦ by
    have hfun : partialVec2 l (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t) =
        fun y ↦ (Complex.I * (u l : ℂ)) * mode3D h κ j α k₀ ω₀ β y z t :=
      funext fun y ↦ mode3D_partialVec2 l h κ j α k₀ ω₀ β y z t
    have hd : DifferentiableAt ℝ (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t) x := by
      rw [show (fun y ↦ mode3D h κ j α k₀ ω₀ β y z t) = fun y ↦
        (verticalProfile h u z : ℂ) * Complex.exp (-Complex.I * ((j : ℝ) * (β * ω₀ * t) : ℂ)) *
          Complex.exp (Complex.I * (⟪u, y⟫_ℝ : ℂ)) from
        funext fun y ↦ mode3D_eq_exp_shift h κ j α k₀ ω₀ β y z t]
      exact (hasFDerivAt_exp_I_inner u x).differentiableAt.const_mul _
    rw [hfun, partialVec2_apply, fderiv_const_mul hd, smul_apply, smul_eq_mul,
      ← partialVec2_apply, mode3D_partialVec2]
    calc Complex.I * (u l : ℂ) * (Complex.I * (u l : ℂ) * mode3D h κ j α k₀ ω₀ β x z t)
      _ = (Complex.I ^ 2) * (u l : ℂ) ^ 2 * mode3D h κ j α k₀ ω₀ β x z t := by ring
      _ = -((u l : ℂ) ^ 2) * mode3D h κ j α k₀ ω₀ β x z t := by rw [Complex.I_sq]; ring
  have hz : iteratedDeriv 2 (fun w ↦ mode3D h κ j α k₀ ω₀ β x w t) z =
      ((‖u‖ ^ 2 : ℝ) : ℂ) * mode3D h κ j α k₀ ω₀ β x z t := by
    let c₁ := Complex.exp (Complex.I * (⟪κ, x⟫_ℝ : ℂ))
    let c₂ := carrierPhase k₀ ω₀ α β x t ^ j
    have hfun : (fun w ↦ mode3D h κ j α k₀ ω₀ β x w t) =
        fun w ↦ c₁ * (verticalProfile h u w : ℂ) * c₂ := funext fun w ↦ mode3D_apply ..
    have hd1 : deriv (fun w ↦ mode3D h κ j α k₀ ω₀ β x w t) =
        fun w ↦ c₁ * ((deriv (verticalProfile h u) w : ℝ) : ℂ) * c₂ := by
      funext w
      have hdv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w (hasDerivAt_verticalProfile h u w)
      have hdf := (hdv.const_mul c₁).mul_const c₂
      rw [hfun]; simpa [Function.comp_def, Complex.ofRealCLM_apply, deriv_verticalProfile] using
        hdf.deriv
    have hd2 : HasDerivAt (deriv (fun w ↦ mode3D h κ j α k₀ ω₀ β x w t))
        (c₁ * ((‖u‖ ^ 2 * verticalProfile h u z : ℝ) : ℂ) * c₂) z := by
      rw [hd1]
      have hdv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
        (hasDerivAt_deriv_verticalProfile h u z)
      simpa [Function.comp_def, Complex.ofRealCLM_apply] using (hdv.const_mul c₁).mul_const c₂
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd2.deriv, mode3D_apply]; push_cast; ring
  rw [hx 0, hx 1, hz, norm_vec2_sq_eq u]; push_cast; ring

/-- Still-water evaluation `modalPotential h j α k₀ b0Hat x 0 = physFourierInv b0Hat x`. -/
theorem modalPotential_zero (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (b0Hat : Vec2 → ℂ) (x : Vec2) :
    modalPotential h j α k₀ b0Hat x 0 = physFourierInv b0Hat x := by
  rw [modalPotential_apply, physFourierInv_apply]
  congr 1; funext k; rw [verticalProfile_zero]; simp [mul_comm]

private lemma norm_exp_I_inner_real (a : ℝ) :
    ‖Complex.exp (Complex.I * (a : ℂ))‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I a

private lemma aesm_exp_I_inner (u : Vec2 → Vec2) (hu : Continuous u) (x : Vec2) :
    AEStronglyMeasurable (fun k : Vec2 ↦ Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ))) :=
  (Complex.continuous_exp.comp (continuous_const.mul
    (Complex.continuous_ofReal.comp (hu.inner continuous_const)))).aestronglyMeasurable

private lemma aesm_verticalProfile (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2) (z : ℝ) :
    AEStronglyMeasurable (fun k : Vec2 ↦
      (verticalProfile h (k + (j : ℝ) • (α • k₀)) z : ℂ)) := by
  have hnorm : Continuous (fun k : Vec2 ↦ ‖k + (j : ℝ) • (α • k₀)‖) :=
    continuous_norm.comp (continuous_id.add continuous_const)
  refine (Complex.continuous_ofReal.comp ?_).aestronglyMeasurable
  simp only [verticalProfile_def]
  exact (Real.continuous_cosh.comp (hnorm.mul continuous_const)).div
    (Real.continuous_cosh.comp (hnorm.mul continuous_const)) fun k ↦ ne_of_gt (Real.cosh_pos _)

private lemma aesm_modalIntegrand (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    {b0Hat : Vec2 → ℂ} (hb : AEStronglyMeasurable b0Hat) (x : Vec2) (z : ℝ) :
    AEStronglyMeasurable (fun k : Vec2 ↦
      b0Hat k * (verticalProfile h (k + (j : ℝ) • (α • k₀)) z : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) :=
  (hb.mul (aesm_verticalProfile h j α k₀ z)).mul (aesm_exp_I_inner _ continuous_id x)

private lemma aesm_modalIntegrand_dz (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    {b0Hat : Vec2 → ℂ} (hb : AEStronglyMeasurable b0Hat) (x : Vec2) (z : ℝ) :
    AEStronglyMeasurable (fun k : Vec2 ↦
      b0Hat k * ((deriv (verticalProfile h (k + (j : ℝ) • (α • k₀))) z : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) := by
  have hnorm : Continuous (fun k : Vec2 ↦ ‖k + (j : ℝ) • (α • k₀)‖) :=
    continuous_norm.comp (continuous_id.add continuous_const)
  have hcont_v : Continuous (fun k : Vec2 ↦
      ((deriv (verticalProfile h (k + (j : ℝ) • (α • k₀))) z : ℝ) : ℂ)) := by
    refine Complex.continuous_ofReal.comp ?_; simp_rw [deriv_verticalProfile]
    exact (hnorm.mul (Real.continuous_sinh.comp (hnorm.mul continuous_const))).div
      (Real.continuous_cosh.comp (hnorm.mul continuous_const)) fun k ↦ ne_of_gt (Real.cosh_pos _)
  exact (hb.mul hcont_v.aestronglyMeasurable).mul (aesm_exp_I_inner _ continuous_id x)

private lemma modalPotential_hasDerivAt_z (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    {b0Hat : Vec2 → ℂ} {R z₀ : ℝ}
    (hb_meas : AEStronglyMeasurable b0Hat) (hz : |z₀| < R)
    (hb_int : Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)))
    (x : Vec2) :
    HasDerivAt (fun z ↦ modalPotential h j α k₀ b0Hat x z)
      (∫ k : Vec2, b0Hat k * ((deriv (verticalProfile h (k + (j : ℝ) • (α • k₀))) z₀ : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) z₀ := by
  let δ := R - |z₀|; have hδ : 0 < δ := sub_pos.mpr hz
  let u : Vec2 → Vec2 := fun k ↦ k + (j : ℝ) • (α • k₀)
  let F : ℝ → Vec2 → ℂ := fun z k ↦
    b0Hat k * (verticalProfile h (u k) z : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))
  let F' : ℝ → Vec2 → ℂ := fun z k ↦
    b0Hat k * ((deriv (verticalProfile h (u k)) z : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))
  have hF_int : Integrable (F z₀) := by
    refine hb_int.mono' (aesm_modalIntegrand h j α k₀ hb_meas x z₀)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have h1 : 1 ≤ 1 + ‖u k‖ := le_add_of_nonneg_right (norm_nonneg _)
    have hexp : Real.exp (‖u k‖ * |z₀|) ≤ Real.exp (‖u k‖ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
    calc ‖F z₀ k‖ = ‖b0Hat k‖ * |verticalProfile h (u k) z₀| := by
          simp only [F, norm_mul, norm_exp_I_inner_real, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ ‖b0Hat k‖ * Real.exp (‖u k‖ * |z₀|) := by gcongr; exact abs_verticalProfile_le h _ z₀
      _ ≤ ‖b0Hat k‖ * (1 + ‖u k‖) * Real.exp (‖u k‖ * R) := by
          rw [mul_assoc]; gcongr; exact (le_mul_of_one_le_left (Real.exp_pos _).le h1).trans
            (mul_le_mul_of_nonneg_left hexp (by positivity))
  have h_bound : ∀ᵐ k ∂volume, ∀ z ∈ Metric.ball z₀ δ,
      ‖F' z k‖ ≤ ‖b0Hat k‖ * (1 + ‖u k‖) * Real.exp (‖u k‖ * R) := by
    refine Filter.Eventually.of_forall fun k z hzball ↦ ?_
    have hzR : |z| ≤ R := by
      have hdist : |z - z₀| < R - |z₀| := by simpa [Real.dist_eq, δ] using hzball
      linarith [abs_sub_abs_le_abs_sub z z₀]
    have hle1 : ‖u k‖ ≤ 1 + ‖u k‖ := by linarith
    have hexp : Real.exp (‖u k‖ * |z|) ≤ Real.exp (‖u k‖ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzR (norm_nonneg _))
    calc ‖F' z k‖ = ‖b0Hat k‖ * |deriv (verticalProfile h (u k)) z| := by
          simp only [F', norm_mul, norm_exp_I_inner_real, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ ‖b0Hat k‖ * (‖u k‖ * Real.exp (‖u k‖ * |z|)) := by
          gcongr; exact abs_deriv_verticalProfile_le h _ z
      _ ≤ ‖b0Hat k‖ * ((1 + ‖u k‖) * Real.exp (‖u k‖ * R)) := by gcongr
      _ = _ := by ring
  have h_diff : ∀ᵐ k ∂volume, ∀ z ∈ Metric.ball z₀ δ, HasDerivAt (F · k) (F' z k) z :=
    Filter.Eventually.of_forall fun k z _ ↦ by
      have hdv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
        (hasDerivAt_verticalProfile h (u k) z)
      have hdf := (hdv.const_mul (b0Hat k)).mul_const (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))
      simpa [F, F', Function.comp_def, Complex.ofRealCLM_apply, deriv_verticalProfile] using hdf
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
    (Filter.Eventually.of_forall fun z ↦ aesm_modalIntegrand h j α k₀ hb_meas x z)
    hF_int (aesm_modalIntegrand_dz h j α k₀ hb_meas x z₀) h_bound hb_int h_diff).2
  simpa only [modalPotential_apply] using hres

/-- Seabed zero normal-velocity condition for `modalPotential` at `z = -h`. -/
theorem modalPotential_seabed_deriv (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    {b0Hat : Vec2 → ℂ} {R : ℝ} (hb_meas : AEStronglyMeasurable b0Hat) (hR : |h| < R)
    (hb_int : Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)))
    (x : Vec2) : deriv (fun z ↦ modalPotential h j α k₀ b0Hat x z) (-h) = 0 := by
  rw [(modalPotential_hasDerivAt_z h j α k₀ hb_meas (by simpa [abs_neg] using hR) hb_int x).deriv]
  simp [deriv_verticalProfile_seabed]

/-- Still-water surface vertical derivative of `modalPotential` at `z = 0`. -/
theorem modalPotential_surface_deriv (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    {b0Hat : Vec2 → ℂ} {R : ℝ} (hb_meas : AEStronglyMeasurable b0Hat) (hR : 0 < R)
    (hb_int : Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)))
    (x : Vec2) :
    deriv (fun z ↦ modalPotential h j α k₀ b0Hat x z) 0 =
      ∫ k : Vec2, b0Hat k * ((‖k + (j : ℝ) • (α • k₀)‖ *
        Real.tanh (‖k + (j : ℝ) • (α • k₀)‖ * h) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)) := by
  rw [(modalPotential_hasDerivAt_z h j α k₀ hb_meas (by simpa using hR) hb_int x).deriv]
  simp [deriv_verticalProfile_zero]

private lemma integrable_firstOrder_of_secondOrder (j : ℕ) (α : ℝ) (k₀ : Vec2)
    {b0Hat : Vec2 → ℂ} {R : ℝ} (hb_meas : AEStronglyMeasurable b0Hat)
    (hb_int : Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R))) :
    Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)) := by
  have hnorm : Continuous (fun k : Vec2 ↦ ‖k + (j : ℝ) • (α • k₀)‖) :=
    continuous_norm.comp (continuous_id.add continuous_const)
  have hm : AEStronglyMeasurable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)) :=
    (hb_meas.norm.mul (continuous_const.add hnorm).aestronglyMeasurable).mul
      (Real.continuous_exp.comp (hnorm.mul continuous_const)).aestronglyMeasurable
  refine (hb_int.const_mul 2).mono' hm (Filter.Eventually.of_forall fun k ↦ ?_)
  have h1u : 1 + ‖k + (j : ℝ) • (α • k₀)‖ ≤ 2 * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖k + (j : ℝ) • (α • k₀)‖ - 1)]
  rw [Real.norm_of_nonneg (by positivity)]
  calc ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)
    _ ≤ ‖b0Hat k‖ * (2 * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2)) *
          Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R) := by gcongr
    _ = _ := by ring

private lemma integral_exp_shift_partialVec2 {a : Vec2 → ℂ} {u : Vec2 → Vec2}
    (ha : AEStronglyMeasurable a) (hu : Continuous u)
    (ha_int : Integrable a) (hau_int : Integrable (fun k ↦ ‖a k‖ * ‖u k‖))
    (l : Fin 2) (y : Vec2) :
    partialVec2 l (fun w ↦ ∫ k : Vec2, a k * Complex.exp (Complex.I * (⟪u k, w⟫_ℝ : ℂ))) y =
      ∫ k : Vec2, Complex.I * (u k l : ℂ) * a k * Complex.exp (Complex.I * (⟪u k, y⟫_ℝ : ℂ)) := by
  let F : Vec2 → Vec2 → ℂ := fun w k ↦ a k * Complex.exp (Complex.I * (⟪u k, w⟫_ℝ : ℂ))
  let F' : Vec2 → Vec2 → Vec2 →L[ℝ] ℂ := fun w k ↦ (innerSL ℝ (u k)).smulRight (Complex.I * F w k)
  have hF_meas : ∀ w, AEStronglyMeasurable (F w) := fun w ↦ ha.mul (aesm_exp_I_inner u hu w)
  have hF_int : Integrable (F y) := ha_int.mono (hF_meas y) (Filter.Eventually.of_forall fun k ↦ by
    simp only [F, norm_mul, norm_exp_I_inner_real, mul_one, le_rfl])
  have hF'_meas : AEStronglyMeasurable (F' y) :=
    (ContinuousLinearMap.smulRightL ℝ Vec2 ℂ).continuous₂.comp_aestronglyMeasurable₂
      ((innerSL ℝ).continuous.comp hu).aestronglyMeasurable ((hF_meas y).const_mul _)
  have hF'_norm : ∀ w k, ‖F' w k‖ ≤ ‖a k‖ * ‖u k‖ := fun w k ↦ by
    rw [ContinuousLinearMap.norm_smulRight_apply, innerSL_apply_norm]
    simp only [F, norm_mul, Complex.norm_I, norm_exp_I_inner_real, mul_one, mul_comm]
    exact le_rfl
  have h_diff : ∀ᵐ k ∂volume, ∀ w ∈ Set.univ, HasFDerivAt (F · k) (F' w k) w :=
    Filter.Eventually.of_forall fun k w _ ↦ by
      have hd := (hasFDerivAt_exp_I_inner (u k) w).const_mul (a k)
      have hclm : a k • (innerSL ℝ (u k)).smulRight
          (Complex.I * Complex.exp (Complex.I * (⟪u k, w⟫_ℝ : ℂ))) = F' w k := by
        ext v; simp [F', F, smul_apply, ContinuousLinearMap.smulRight_apply,
          smul_eq_mul, Complex.real_smul]; ring
      rwa [hclm] at hd
  have hres := hasFDerivAt_integral_of_dominated_of_fderiv_le Filter.univ_mem
    (Filter.Eventually.of_forall hF_meas) hF_int hF'_meas
    (Filter.Eventually.of_forall fun k w _ ↦ hF'_norm w k) hau_int h_diff
  have hF'int : Integrable (F' y) :=
    hau_int.mono' hF'_meas (Filter.Eventually.of_forall fun k ↦ hF'_norm y k)
  rw [partialVec2_apply, hres.fderiv, ContinuousLinearMap.integral_apply hF'int]
  congr 1; funext k
  simp [F', F, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    EuclideanSpace.inner_single_right, Complex.real_smul]; ring

private lemma modalPotential_hasDerivAt_dz2 (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) {b0Hat : Vec2 → ℂ} {R z : ℝ}
    (hb_meas : AEStronglyMeasurable b0Hat) (hz : |z| < R)
    (hb_int : Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)))
    (x : Vec2) (t : ℝ) :
    iteratedDeriv 2 (fun w ↦
      modalPotential h j α k₀ b0Hat x w * carrierPhase k₀ ω₀ α β x t ^ j) z =
      ∫ k : Vec2, (‖k + (j : ℝ) • (α • k₀)‖ : ℂ) ^ 2 *
        (b0Hat k * (verticalProfile h (k + (j : ℝ) • (α • k₀)) z : ℂ) *
          Complex.exp (-Complex.I * ((j : ℝ) * (β * ω₀ * t) : ℂ))) *
        Complex.exp (Complex.I * (⟪k + (j : ℝ) • (α • k₀), x⟫_ℝ : ℂ)) := by
  let u : Vec2 → Vec2 := fun k ↦ k + (j : ℝ) • (α • k₀)
  let δ := R - |z|; have hδ : 0 < δ := sub_pos.mpr hz
  have hu : Continuous u := continuous_id.add continuous_const
  have hb1 := integrable_firstOrder_of_secondOrder j α k₀ hb_meas hb_int
  let F : ℝ → Vec2 → ℂ := fun w k ↦
    (b0Hat k * ((deriv (verticalProfile h (u k)) w : ℝ) : ℂ) *
      Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) * carrierPhase k₀ ω₀ α β x t ^ j
  let F' : ℝ → Vec2 → ℂ := fun w k ↦ (‖u k‖ : ℂ) ^ 2 * (b0Hat k * mode3D h k j α k₀ ω₀ β x w t)
  have hcp_norm : ∀ y, ‖carrierPhase k₀ ω₀ α β y t ^ j‖ = 1 := fun y ↦ by
    rw [norm_pow, carrierPhase_apply, norm_exp_I_inner_real, one_pow]
  have hw_bound : ∀ w ∈ Metric.ball z δ, |w| < R := fun w hw ↦ by
    have hdist : |w - z| < R - |z| := by simpa [Real.dist_eq, δ] using hw
    linarith [abs_sub_abs_le_abs_sub w z]
  have h1_ball : Set.EqOn
      (deriv (fun w' ↦ modalPotential h j α k₀ b0Hat x w' * carrierPhase k₀ ω₀ α β x t ^ j))
      (fun w ↦ ∫ k : Vec2, F w k) (Metric.ball z δ) := fun w hw ↦ by
    have hdz := (modalPotential_hasDerivAt_z h j α k₀ hb_meas (hw_bound w hw) hb1 x).mul_const
      (carrierPhase k₀ ω₀ α β x t ^ j)
    rw [hdz.deriv, ← integral_mul_const]
  have hF_int : Integrable (F z) := by
    refine hb_int.mono' ((aesm_modalIntegrand_dz h j α k₀ hb_meas x z).mul_const _)
      (Filter.Eventually.of_forall fun k ↦ ?_)
    have hu1 : ‖u k‖ ≤ 1 + ‖u k‖ ^ 2 := by nlinarith [sq_nonneg (‖u k‖ - 1)]
    have hexp : Real.exp (‖u k‖ * |z|) ≤ Real.exp (‖u k‖ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
    calc ‖F z k‖ = ‖b0Hat k‖ * |deriv (verticalProfile h (u k)) z| := by
          simp only [F, norm_mul, hcp_norm, norm_exp_I_inner_real, mul_one, Complex.norm_real,
            Real.norm_eq_abs]
      _ ≤ ‖b0Hat k‖ * (‖u k‖ * Real.exp (‖u k‖ * |z|)) := by
          gcongr; exact abs_deriv_verticalProfile_le h _ z
      _ ≤ ‖b0Hat k‖ * (1 + ‖u k‖ ^ 2) * Real.exp (‖u k‖ * R) := by rw [mul_assoc]; gcongr
  have hF'_meas : AEStronglyMeasurable (F' z) := by
    have hcu : Continuous (fun k : Vec2 ↦ (‖u k‖ : ℂ) ^ 2) :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp hu)).pow 2
    have hmul : (fun k : Vec2 ↦ b0Hat k * mode3D h k j α k₀ ω₀ β x z t) = fun k ↦
        (b0Hat k * (verticalProfile h (u k) z : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) * carrierPhase k₀ ω₀ α β x t ^ j := by
      funext k; rw [mode3D_apply]; ring
    exact hcu.aestronglyMeasurable.mul
      (hmul ▸ (aesm_modalIntegrand h j α k₀ hb_meas x z).mul_const _)
  have hF'_bound : ∀ᵐ k ∂volume, ∀ w ∈ Metric.ball z δ,
      ‖F' w k‖ ≤ ‖b0Hat k‖ * (1 + ‖u k‖ ^ 2) * Real.exp (‖u k‖ * R) := by
    refine Filter.Eventually.of_forall fun k w hw ↦ ?_
    have hle : ‖u k‖ ^ 2 ≤ 1 + ‖u k‖ ^ 2 := by linarith
    have hexp : Real.exp (‖u k‖ * |w|) ≤ Real.exp (‖u k‖ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hw_bound w hw).le (norm_nonneg _))
    calc ‖F' w k‖ = ‖u k‖ ^ 2 * (‖b0Hat k‖ * |verticalProfile h (u k) w|) := by
          simp only [F', mode3D_apply, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            abs_norm, norm_exp_I_inner_real, hcp_norm, mul_one]; ring
      _ ≤ (1 + ‖u k‖ ^ 2) * (‖b0Hat k‖ * Real.exp (‖u k‖ * R)) := by
          gcongr; exact (abs_verticalProfile_le h _ w).trans hexp
      _ = _ := by ring
  have hF'_diff : ∀ᵐ k ∂volume, ∀ w ∈ Metric.ball z δ, HasDerivAt (F · k) (F' w k) w :=
    Filter.Eventually.of_forall fun k w _ ↦ by
      have hdv := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt w
        (hasDerivAt_deriv_verticalProfile h (u k) w)
      have hdf := ((hdv.const_mul (b0Hat k)).mul_const
        (Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ)))).mul_const (carrierPhase k₀ ω₀ α β x t ^ j)
      have hval : (b0Hat k * ((‖u k‖ ^ 2 * verticalProfile h (u k) w : ℝ) : ℂ) *
          Complex.exp (Complex.I * (⟪k, x⟫_ℝ : ℂ))) * carrierPhase k₀ ω₀ α β x t ^ j = F' w k := by
        simp only [F', mode3D_apply]; push_cast; ring
      simpa only [F, Function.comp_def, Complex.ofRealCLM_apply, hval] using hdf
  have hres := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z hδ)
    (Filter.Eventually.of_forall fun w ↦ (aesm_modalIntegrand_dz h j α k₀ hb_meas x w).mul_const _)
    hF_int hF'_meas hF'_bound hb_int hF'_diff).2
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    (hres.congr_of_eventuallyEq (Filter.eventuallyEq_of_mem (Metric.ball_mem_nhds z hδ)
      h1_ball)).deriv]
  congr 1; funext k; simp only [F']; rw [mode3D_eq_exp_shift]; ring

/-- Exact 3D Laplace equation `(∂²_{x₀} + ∂²_{x₁} + ∂²_z) Φ = 0` for the modal envelope wave
`Φ(x, z, t) = modalPotential h j α k₀ b0Hat x z * carrierPhase k₀ ω₀ α β x t ^ j`. -/
theorem modalPotential_laplace (h : ℝ) (j : ℕ) (α : ℝ) (k₀ : Vec2)
    (ω₀ β : ℝ) {b0Hat : Vec2 → ℂ} {R z : ℝ}
    (hb_meas : AEStronglyMeasurable b0Hat) (hz : |z| < R)
    (hb_int : Integrable (fun k : Vec2 ↦
      ‖b0Hat k‖ * (1 + ‖k + (j : ℝ) • (α • k₀)‖ ^ 2) * Real.exp (‖k + (j : ℝ) • (α • k₀)‖ * R)))
    (x : Vec2) (t : ℝ) :
    partialVec2 0 (partialVec2 0 (fun y ↦
        modalPotential h j α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ j)) x +
      partialVec2 1 (partialVec2 1 (fun y ↦
        modalPotential h j α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ j)) x +
      iteratedDeriv 2 (fun w ↦
        modalPotential h j α k₀ b0Hat x w * carrierPhase k₀ ω₀ α β x t ^ j) z = 0 := by
  let u : Vec2 → Vec2 := fun k ↦ k + (j : ℝ) • (α • k₀)
  have hu : Continuous u := continuous_id.add continuous_const
  let a₀ : Vec2 → ℂ := fun k ↦ b0Hat k * (verticalProfile h (u k) z : ℂ) *
    Complex.exp (-Complex.I * ((j : ℝ) * (β * ω₀ * t) : ℂ))
  have ha₀_meas : AEStronglyMeasurable a₀ :=
    (hb_meas.mul (aesm_verticalProfile h j α k₀ z)).mul_const _
  have ha₀_bound : ∀ k, ‖a₀ k‖ ≤ ‖b0Hat k‖ * Real.exp (‖u k‖ * R) := fun k ↦ by
    have hexp : Real.exp (‖u k‖ * |z|) ≤ Real.exp (‖u k‖ * R) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
    have hcp : ‖Complex.exp (-Complex.I * ((j : ℝ) * (β * ω₀ * t) : ℂ))‖ = 1 := by
      simpa [neg_mul] using norm_exp_I_inner_real (-((j : ℝ) * (β * ω₀ * t)))
    rw [norm_mul, norm_mul, hcp, mul_one, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((abs_verticalProfile_le h _ z).trans hexp) (norm_nonneg _)
  have hint_dom : ∀ {E : Type} [NormedAddCommGroup E] {f : Vec2 → E}, AEStronglyMeasurable f →
      (∀ k, ‖f k‖ ≤ ‖b0Hat k‖ * (1 + ‖u k‖ ^ 2) * Real.exp (‖u k‖ * R)) → Integrable f :=
    fun hm hbd ↦ hb_int.mono' hm (Filter.Eventually.of_forall hbd)
  have ha₀_int : Integrable a₀ := hint_dom ha₀_meas fun k ↦ by
    have h1 : 1 ≤ 1 + ‖u k‖ ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
    calc ‖a₀ k‖ ≤ ‖b0Hat k‖ * Real.exp (‖u k‖ * R) := ha₀_bound k
      _ ≤ ‖b0Hat k‖ * (1 + ‖u k‖ ^ 2) * Real.exp (‖u k‖ * R) := by
          rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
            (le_mul_of_one_le_left (Real.exp_pos _).le h1) (norm_nonneg _)
  have ha₀u_int : Integrable (fun k ↦ ‖a₀ k‖ * ‖u k‖) :=
    hint_dom (ha₀_meas.norm.mul hu.norm.aestronglyMeasurable) fun k ↦ by
      have hu1 : ‖u k‖ ≤ 1 + ‖u k‖ ^ 2 := by nlinarith [sq_nonneg (‖u k‖ - 1)]
      rw [Real.norm_of_nonneg (by positivity)]
      calc ‖a₀ k‖ * ‖u k‖ ≤ (‖b0Hat k‖ * Real.exp (‖u k‖ * R)) * (1 + ‖u k‖ ^ 2) := by
            gcongr; exact ha₀_bound k
        _ = _ := by ring
  have hphi_eq : ∀ y, modalPotential h j α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ j =
      ∫ k : Vec2, a₀ k * Complex.exp (Complex.I * (⟪u k, y⟫_ℝ : ℂ)) := fun y ↦ by
    rw [modalPotential_apply, ← integral_mul_const]; congr 1; funext k
    have hm := mode3D_eq_exp_shift h k j α k₀ ω₀ β y z t; rw [mode3D_apply] at hm
    calc b0Hat k * (verticalProfile h (u k) z : ℂ) *
          Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) * carrierPhase k₀ ω₀ α β y t ^ j
      _ = b0Hat k * (Complex.exp (Complex.I * (⟪k, y⟫_ℝ : ℂ)) *
          (verticalProfile h (u k) z : ℂ) * carrierPhase k₀ ω₀ α β y t ^ j) := by ring
      _ = _ := by rw [hm]; simp only [a₀]; ring
  have hx_deriv2 : ∀ l : Fin 2,
      partialVec2 l (partialVec2 l (fun y ↦
        modalPotential h j α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ j)) x =
        ∫ k : Vec2, -((u k l : ℂ) ^ 2) * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ)) :=
    fun l ↦ by
      have hfun1 : partialVec2 l (fun y ↦
          modalPotential h j α k₀ b0Hat y z * carrierPhase k₀ ω₀ α β y t ^ j) =
          fun y ↦ ∫ k : Vec2, (Complex.I * (u k l : ℂ) * a₀ k) *
            Complex.exp (Complex.I * (⟪u k, y⟫_ℝ : ℂ)) := funext fun y ↦ by
        simp_rw [hphi_eq]; exact integral_exp_shift_partialVec2 ha₀_meas hu ha₀_int ha₀u_int l y
      let a₁ : Vec2 → ℂ := fun k ↦ Complex.I * (u k l : ℂ) * a₀ k
      have hcu : Continuous (fun k : Vec2 ↦ Complex.I * (u k l : ℂ)) :=
        continuous_const.mul (Complex.continuous_ofReal.comp
          ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).comp hu))
      have ha₁_meas : AEStronglyMeasurable a₁ := hcu.aestronglyMeasurable.mul ha₀_meas
      have hl_le : ∀ k, |(u k) l| ≤ ‖u k‖ := fun k ↦ by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u k) l
      have ha₁_int : Integrable a₁ := hint_dom ha₁_meas fun k ↦ by
        have hl1 : |(u k) l| ≤ 1 + ‖u k‖ ^ 2 := by nlinarith [hl_le k, sq_nonneg (‖u k‖ - 1)]
        calc ‖a₁ k‖ = |(u k) l| * ‖a₀ k‖ := by
              simp only [a₁, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
          _ ≤ (1 + ‖u k‖ ^ 2) * (‖b0Hat k‖ * Real.exp (‖u k‖ * R)) := by
              gcongr; exact ha₀_bound k
          _ = _ := by ring
      have ha₁u_int : Integrable (fun k ↦ ‖a₁ k‖ * ‖u k‖) :=
        hint_dom (ha₁_meas.norm.mul hu.norm.aestronglyMeasurable) fun k ↦ by
          have hprod : |(u k) l| * ‖u k‖ ≤ 1 + ‖u k‖ ^ 2 := by
            have := mul_le_mul_of_nonneg_right (hl_le k) (norm_nonneg (u k)); nlinarith
          rw [Real.norm_of_nonneg (by positivity)]
          calc ‖a₁ k‖ * ‖u k‖ = (|(u k) l| * ‖u k‖) * ‖a₀ k‖ := by
                simp only [a₁, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
                  Real.norm_eq_abs]; ring
            _ ≤ (1 + ‖u k‖ ^ 2) * (‖b0Hat k‖ * Real.exp (‖u k‖ * R)) := by
                gcongr; exact ha₀_bound k
            _ = _ := by ring
      rw [hfun1, integral_exp_shift_partialVec2 ha₁_meas hu ha₁_int ha₁u_int l x]
      congr 1; funext k
      calc Complex.I * (u k l : ℂ) * (Complex.I * (u k l : ℂ) * a₀ k) *
            Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ))
        _ = (Complex.I ^ 2) * (u k l : ℂ) ^ 2 * a₀ k *
              Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ)) := by ring
        _ = -((u k l : ℂ) ^ 2) * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ)) := by
            rw [Complex.I_sq]; ring
  have hz_deriv2 : iteratedDeriv 2 (fun w ↦
      modalPotential h j α k₀ b0Hat x w * carrierPhase k₀ ω₀ α β x t ^ j) z =
      ∫ k : Vec2, (‖u k‖ : ℂ) ^ 2 * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ)) :=
    modalPotential_hasDerivAt_dz2 h j α k₀ ω₀ β hb_meas hz hb_int x t
  have hint_t : ∀ l : Fin 2, Integrable (fun k : Vec2 ↦
      -((u k l : ℂ) ^ 2) * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ))) := fun l ↦
    hint_dom ((((Complex.continuous_ofReal.comp
      ((PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) l).comp
        hu)).pow 2).neg.aestronglyMeasurable.mul ha₀_meas).mul (aesm_exp_I_inner u hu x))
      fun k ↦ by
        have hl : |(u k) l| ≤ ‖u k‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u k) l
        have hlsq : (u k l) ^ 2 ≤ 1 + ‖u k‖ ^ 2 := by nlinarith [abs_le.mp hl]
        rw [norm_mul, norm_mul, norm_neg, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
          norm_exp_I_inner_real, mul_one]
        calc u k l ^ 2 * ‖a₀ k‖ ≤ (1 + ‖u k‖ ^ 2) * (‖b0Hat k‖ * Real.exp (‖u k‖ * R)) := by
              gcongr; exact ha₀_bound k
          _ = _ := by ring
  have hint_z : Integrable (fun k : Vec2 ↦
      (‖u k‖ : ℂ) ^ 2 * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ))) :=
    hint_dom ((((Complex.continuous_ofReal.comp (continuous_norm.comp hu)).pow
      2).aestronglyMeasurable.mul ha₀_meas).mul (aesm_exp_I_inner u hu x)) fun k ↦ by
      have hle : ‖u k‖ ^ 2 ≤ 1 + ‖u k‖ ^ 2 := by linarith
      rw [norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_norm,
        norm_exp_I_inner_real, mul_one]
      calc ‖u k‖ ^ 2 * ‖a₀ k‖ ≤ (1 + ‖u k‖ ^ 2) * (‖b0Hat k‖ * Real.exp (‖u k‖ * R)) := by
            gcongr; exact ha₀_bound k
        _ = _ := by ring
  have hint01 : Integrable (fun k : Vec2 ↦
      -((u k 0 : ℂ) ^ 2) * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ)) +
      -((u k 1 : ℂ) ^ 2) * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ))) :=
    (hint_t 0).add (hint_t 1)
  have hzero : (fun k : Vec2 ↦
      -((u k 0 : ℂ) ^ 2) * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ)) +
      -((u k 1 : ℂ) ^ 2) * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ)) +
      (‖u k‖ : ℂ) ^ 2 * a₀ k * Complex.exp (Complex.I * (⟪u k, x⟫_ℝ : ℂ))) =
      fun _ ↦ (0 : ℂ) := by
    funext k; have := norm_vec2_sq_eq (u k); push_cast [← Complex.ofReal_pow, this]; ring
  rw [hx_deriv2 0, hx_deriv2 1, hz_deriv2, ← integral_add (hint_t 0) (hint_t 1),
    ← integral_add hint01 hint_z, hzero, integral_zero]

/-! ### 3. HOS Taylor recursion and nonlinear forcing terms -/

/-- Recursive still-water velocity potential `Φ^{(m)}_0` in the HOS expansion. -/
noncomputable def hosPhi0Rec (Φ_series : ℕ → ℝ → ℝ) (ψ ζ : ℝ) (m : ℕ) : ℝ :=
  if m = 0 then 0 else if m = 1 then ψ
  else -∑ k ∈ Finset.Icc 1 (m - 1),
    (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series (m - k)) 0

theorem hosPhi0Rec_def : hosPhi0Rec = fun Φ_series ψ ζ m ↦
    if m = 0 then 0 else if m = 1 then ψ else -∑ k ∈ Finset.Icc 1 (m - 1),
      (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series (m - k)) 0 := by
  funext Φ_series ψ ζ m; unfold hosPhi0Rec; rfl

theorem hosPhi0Rec_apply (Φ_series : ℕ → ℝ → ℝ) (ψ ζ : ℝ) (m : ℕ) :
    hosPhi0Rec Φ_series ψ ζ m = if m = 0 then 0 else if m = 1 then ψ
      else -∑ k ∈ Finset.Icc 1 (m - 1),
        (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series (m - k)) 0 := by
  rw [hosPhi0Rec_def]

@[simp] theorem hosPhi0Rec_zero (Φ_series : ℕ → ℝ → ℝ) (ψ ζ : ℝ) :
    hosPhi0Rec Φ_series ψ ζ 0 = 0 := by simp [hosPhi0Rec_apply]

@[simp] theorem hosPhi0Rec_one (Φ_series : ℕ → ℝ → ℝ) (ψ ζ : ℝ) :
    hosPhi0Rec Φ_series ψ ζ 1 = ψ := by simp [hosPhi0Rec_apply]

theorem hosPhi0Rec_of_two_le (Φ_series : ℕ → ℝ → ℝ) (ψ ζ : ℝ) {m : ℕ} (hm : 2 ≤ m) :
    hosPhi0Rec Φ_series ψ ζ m = -∑ k ∈ Finset.Icc 1 (m - 1),
      (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series (m - k)) 0 := by
  rw [hosPhi0Rec_apply, ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]

/-- Order-`m` HOS vertical velocity `W^{(m)}` at the free surface. -/
noncomputable def hosWDef (Φ_series : ℕ → ℝ → ℝ) (ζ : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.range m, (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv (k + 1) (Φ_series (m - k)) 0

theorem hosWDef_def : hosWDef = fun Φ_series ζ m ↦ ∑ k ∈ Finset.range m,
    (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv (k + 1) (Φ_series (m - k)) 0 := by
  funext Φ_series ζ m; unfold hosWDef; rfl

theorem hosWDef_apply (Φ_series : ℕ → ℝ → ℝ) (ζ : ℝ) (m : ℕ) :
    hosWDef Φ_series ζ m = ∑ k ∈ Finset.range m,
      (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv (k + 1) (Φ_series (m - k)) 0 := by
  rw [hosWDef_def]

@[simp] theorem hosWDef_zero (Φ_series : ℕ → ℝ → ℝ) (ζ : ℝ) :
    hosWDef Φ_series ζ 0 = 0 := by simp [hosWDef_apply]

@[simp] theorem hosWDef_one (Φ_series : ℕ → ℝ → ℝ) (ζ : ℝ) :
    hosWDef Φ_series ζ 1 = deriv (Φ_series 1) 0 := by simp [hosWDef_apply]

private lemma double_sum_order_reindex (M : ℕ) (f : ℕ → ℕ → ℝ) (ε : ℝ) :
    (∑ m ∈ Finset.Icc 1 M, ε ^ m * ∑ k ∈ Finset.range (M - m + 1), ε ^ k * f m k) =
      ∑ n ∈ Finset.Icc 1 M, ε ^ n * ∑ k ∈ Finset.range n, f (n - k) k := by
  simp_rw [Finset.mul_sum]; rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun p ↦ ⟨p.1 + p.2, p.2⟩) (fun q ↦ ⟨q.1 - q.2, q.2⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨m, k⟩ hmk
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hmk ⊢; omega
  · rintro ⟨n, k⟩ hnk
    simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hnk ⊢; omega
  · rintro ⟨m, k⟩ _; simp
  · rintro ⟨n, k⟩ hnk; simp only [Finset.mem_sigma, Finset.mem_Icc, Finset.mem_range] at hnk
    ext
    · simp; omega
    · rfl
  · rintro ⟨m, k⟩ _; simp [pow_add, mul_assoc]

/-- Exact cancellation of higher-order Taylor terms in the HOS recursion:
when `Φ_series 1 0 = ψ` and `Φ_series m 0 = hosPhi0Rec Φ_series ψ ζ m` for `2 ≤ m ≤ M`, the
truncated Taylor expansion up to total order `M` collapses to `ε * ψ`. -/
theorem hosPhi0_taylor_cancellation (Φ_series : ℕ → ℝ → ℝ) (ψ ζ ε : ℝ)
    {M : ℕ} (_hM : 1 ≤ M) (h1 : Φ_series 1 0 = ψ)
    (hm : ∀ m ∈ Finset.Icc 2 M, Φ_series m 0 = hosPhi0Rec Φ_series ψ ζ m) :
    (∑ m ∈ Finset.Icc 1 M, ε ^ m *
      ∑ k ∈ Finset.range (M - m + 1),
        (Nat.factorial k : ℝ)⁻¹ * (ε * ζ) ^ k * iteratedDeriv k (Φ_series m) 0) = ε * ψ := by
  have hrew : (∑ m ∈ Finset.Icc 1 M, ε ^ m *
      ∑ k ∈ Finset.range (M - m + 1),
        (Nat.factorial k : ℝ)⁻¹ * (ε * ζ) ^ k * iteratedDeriv k (Φ_series m) 0) =
      ∑ n ∈ Finset.Icc 1 M, ε ^ n * ∑ k ∈ Finset.range n,
        (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series (n - k)) 0 := by
    have h0 : ∀ m k, (Nat.factorial k : ℝ)⁻¹ * (ε * ζ) ^ k * iteratedDeriv k (Φ_series m) 0 =
        ε ^ k * ((Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series m) 0) :=
      fun m k ↦ by rw [mul_pow]; ring
    simp_rw [h0]
    exact double_sum_order_reindex M
      (fun m k ↦ (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series m) 0) ε
  have hsplit : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext n; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  rw [hrew, hsplit, Finset.sum_insert (by simp)]
  have hrest : ∀ n ∈ Finset.Icc 2 M,
      ε ^ n * ∑ k ∈ Finset.range n,
        (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv k (Φ_series (n - k)) 0 = 0 := fun n hn ↦ by
    have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
    have hrange : Finset.range n = insert 0 (Finset.Icc 1 (n - 1)) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrange, Finset.sum_insert (by simp)]
    have h0 : (Nat.factorial 0 : ℝ)⁻¹ * ζ ^ 0 * iteratedDeriv 0 (Φ_series (n - 0)) 0 =
        Φ_series n 0 := by simp
    rw [h0, hm n hn, hosPhi0Rec_of_two_le _ _ _ hn2]; ring
  rw [Finset.sum_eq_zero hrest, add_zero]; simp [h1]

/-- Collecting total orders `n ∈ {1, ..., M}` in the vertical-derivative Taylor series produces
`∑ n ∈ Icc 1 M, ε^n W^{(n)}`. -/
theorem hosW_taylor_expansion (Φ_series : ℕ → ℝ → ℝ) (ζ ε : ℝ) (M : ℕ) :
    (∑ m ∈ Finset.Icc 1 M, ε ^ m *
      ∑ k ∈ Finset.range (M - m + 1),
        (Nat.factorial k : ℝ)⁻¹ * (ε * ζ) ^ k * iteratedDeriv (k + 1) (Φ_series m) 0) =
      ∑ n ∈ Finset.Icc 1 M, ε ^ n * hosWDef Φ_series ζ n := by
  have h0 : ∀ m k, (Nat.factorial k : ℝ)⁻¹ * (ε * ζ) ^ k * iteratedDeriv (k + 1) (Φ_series m) 0 =
      ε ^ k * ((Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv (k + 1) (Φ_series m) 0) :=
    fun m k ↦ by rw [mul_pow]; ring
  simp_rw [h0, hosWDef_apply]
  exact double_sum_order_reindex M
    (fun m k ↦ (Nat.factorial k : ℝ)⁻¹ * ζ ^ k * iteratedDeriv (k + 1) (Φ_series m) 0) ε

/-- Order-`m` HOS kinematic nonlinear forcing term `W^{(m)} - δ_{m,2} ∇ψ·∇ζ + W^{(m-2)}(∇ζ)²`. -/
noncomputable def hosScriptW (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) (m : ℕ) : ℝ :=
  (if 2 ≤ m then W_seq m else 0) - (if m = 2 then gradPsiDotZeta else 0) +
    (if 3 ≤ m then W_seq (m - 2) * gradZetaSq else 0)

theorem hosScriptW_def : hosScriptW = fun W_seq gradPsiDotZeta gradZetaSq m ↦
    (if 2 ≤ m then W_seq m else 0) - (if m = 2 then gradPsiDotZeta else 0) +
      (if 3 ≤ m then W_seq (m - 2) * gradZetaSq else 0) := by
  funext W_seq gradPsiDotZeta gradZetaSq m; unfold hosScriptW; rfl

theorem hosScriptW_apply (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) (m : ℕ) :
    hosScriptW W_seq gradPsiDotZeta gradZetaSq m = (if 2 ≤ m then W_seq m else 0) -
      (if m = 2 then gradPsiDotZeta else 0) +
      (if 3 ≤ m then W_seq (m - 2) * gradZetaSq else 0) := by
  rw [hosScriptW_def]

/-- Order-`m` HOS dynamic nonlinear forcing term `T^{(m)}` (with repaired index `m - 2 - n`). -/
noncomputable def hosScriptT (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) (m : ℕ) : ℝ :=
  -(if m = 2 then (1 / 2 : ℝ) * gradPsiSq else 0) +
    (if 2 ≤ m then (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (m - 1), W_seq n * W_seq (m - n) else 0) +
    (if 4 ≤ m then (1 / 2 : ℝ) * gradZetaSq *
      ∑ n ∈ Finset.Icc 1 (m - 3), W_seq n * W_seq (m - 2 - n) else 0)

theorem hosScriptT_def : hosScriptT = fun W_seq gradPsiSq gradZetaSq m ↦
    -(if m = 2 then (1 / 2 : ℝ) * gradPsiSq else 0) +
      (if 2 ≤ m then (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (m - 1), W_seq n * W_seq (m - n) else 0) +
      (if 4 ≤ m then (1 / 2 : ℝ) * gradZetaSq *
        ∑ n ∈ Finset.Icc 1 (m - 3), W_seq n * W_seq (m - 2 - n) else 0) := by
  funext W_seq gradPsiSq gradZetaSq m; unfold hosScriptT; rfl

theorem hosScriptT_apply (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) (m : ℕ) :
    hosScriptT W_seq gradPsiSq gradZetaSq m =
      -(if m = 2 then (1 / 2 : ℝ) * gradPsiSq else 0) +
        (if 2 ≤ m then (1 / 2 : ℝ) * ∑ n ∈ Finset.Icc 1 (m - 1), W_seq n * W_seq (m - n) else 0) +
        (if 4 ≤ m then (1 / 2 : ℝ) * gradZetaSq *
          ∑ n ∈ Finset.Icc 1 (m - 3), W_seq n * W_seq (m - 2 - n) else 0) := by rw [hosScriptT_def]

/-- `M`-th order cumulative HOS kinematic forcing `∑_{m=1}^M W^{(m)}`. -/
noncomputable def hosScriptWM (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, hosScriptW W_seq gradPsiDotZeta gradZetaSq m

theorem hosScriptWM_def : hosScriptWM = fun W_seq gradPsiDotZeta gradZetaSq M ↦
    ∑ m ∈ Finset.Icc 1 M, hosScriptW W_seq gradPsiDotZeta gradZetaSq m := by
  funext W_seq gradPsiDotZeta gradZetaSq M; unfold hosScriptWM; rfl

@[simp] theorem hosScriptWM_apply (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) (M : ℕ) :
    hosScriptWM W_seq gradPsiDotZeta gradZetaSq M =
      ∑ m ∈ Finset.Icc 1 M, hosScriptW W_seq gradPsiDotZeta gradZetaSq m := by rw [hosScriptWM_def]

/-- `M`-th order cumulative HOS dynamic forcing `∑_{m=1}^M T^{(m)}`. -/
noncomputable def hosScriptTM (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) (M : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 M, hosScriptT W_seq gradPsiSq gradZetaSq m

theorem hosScriptTM_def : hosScriptTM = fun W_seq gradPsiSq gradZetaSq M ↦
    ∑ m ∈ Finset.Icc 1 M, hosScriptT W_seq gradPsiSq gradZetaSq m := by
  funext W_seq gradPsiSq gradZetaSq M; unfold hosScriptTM; rfl

@[simp] theorem hosScriptTM_apply (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) (M : ℕ) :
    hosScriptTM W_seq gradPsiSq gradZetaSq M =
      ∑ m ∈ Finset.Icc 1 M, hosScriptT W_seq gradPsiSq gradZetaSq m := by rw [hosScriptTM_def]

private lemma heaviside_nat_sub_half (m k : ℕ) :
    heaviside ((m : ℝ) - ((k : ℝ) - 1 / 2)) = if k ≤ m then 1 else 0 := by
  split_ifs with h
  · refine heaviside_pos ?_; have hk : (k : ℝ) ≤ m := by exact_mod_cast h
    linarith
  · refine heaviside_nonpos ?_
    have hk : (m : ℝ) + 1 ≤ k := by exact_mod_cast (by omega : m + 1 ≤ k)
    linarith

/-- Heaviside-threshold form of `hosScriptW`. -/
theorem hosScriptW_eq_heaviside (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) (m : ℕ) :
    hosScriptW W_seq gradPsiDotZeta gradZetaSq m =
      heaviside ((m : ℝ) - 3 / 2) * W_seq m - (if m = 2 then gradPsiDotZeta else 0) +
        heaviside ((m : ℝ) - 5 / 2) * W_seq (m - 2) * gradZetaSq := by
  have h2 := heaviside_nat_sub_half m 2; have h3 := heaviside_nat_sub_half m 3
  rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h2
  rw [show ((3 : ℕ) : ℝ) - 1 / 2 = 5 / 2 by norm_num] at h3
  rw [hosScriptW_apply, h2, h3]; split_ifs <;> ring

/-- Heaviside-threshold form of `hosScriptT`. -/
theorem hosScriptT_eq_heaviside (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) (m : ℕ) :
    hosScriptT W_seq gradPsiSq gradZetaSq m =
      -(if m = 2 then (1 / 2 : ℝ) * gradPsiSq else 0) +
        (1 / 2 : ℝ) * heaviside ((m : ℝ) - 3 / 2) *
          ∑ n ∈ Finset.Icc 1 (m - 1), W_seq n * W_seq (m - n) +
        (1 / 2 : ℝ) * heaviside ((m : ℝ) - 7 / 2) * gradZetaSq *
          ∑ n ∈ Finset.Icc 1 (m - 3), W_seq n * W_seq (m - 2 - n) := by
  have h2 := heaviside_nat_sub_half m 2; have h4 := heaviside_nat_sub_half m 4
  rw [show ((2 : ℕ) : ℝ) - 1 / 2 = 3 / 2 by norm_num] at h2
  rw [show ((4 : ℕ) : ℝ) - 1 / 2 = 7 / 2 by norm_num] at h4
  rw [hosScriptT_apply, h2, h4]; split_ifs <;> ring

@[simp] theorem hosScriptW_one (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) :
    hosScriptW W_seq gradPsiDotZeta gradZetaSq 1 = 0 := by simp [hosScriptW_apply]

@[simp] theorem hosScriptT_one (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) :
    hosScriptT W_seq gradPsiSq gradZetaSq 1 = 0 := by simp [hosScriptT_apply]

theorem hosScriptWM_one (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) :
    hosScriptWM W_seq gradPsiDotZeta gradZetaSq 1 = 0 := by simp

theorem hosScriptTM_one (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) :
    hosScriptTM W_seq gradPsiSq gradZetaSq 1 = 0 := by simp

theorem hosScriptW_two (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) :
    hosScriptW W_seq gradPsiDotZeta gradZetaSq 2 = W_seq 2 - gradPsiDotZeta := by
  simp [hosScriptW_apply]

theorem hosScriptW_three (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) :
    hosScriptW W_seq gradPsiDotZeta gradZetaSq 3 = W_seq 3 + W_seq 1 * gradZetaSq := by
  simp [hosScriptW_apply]

theorem hosScriptW_four (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) :
    hosScriptW W_seq gradPsiDotZeta gradZetaSq 4 = W_seq 4 + W_seq 2 * gradZetaSq := by
  simp [hosScriptW_apply]

theorem hosScriptW_five (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ) :
    hosScriptW W_seq gradPsiDotZeta gradZetaSq 5 = W_seq 5 + W_seq 3 * gradZetaSq := by
  simp [hosScriptW_apply]

theorem hosScriptT_two (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) :
    hosScriptT W_seq gradPsiSq gradZetaSq 2 =
      (1 / 2 : ℝ) * W_seq 1 ^ 2 - (1 / 2 : ℝ) * gradPsiSq := by simp [hosScriptT_apply]; ring

theorem hosScriptT_three (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) :
    hosScriptT W_seq gradPsiSq gradZetaSq 3 = W_seq 1 * W_seq 2 := by
  simp [hosScriptT_apply, Finset.sum_Icc_succ_top]; ring

theorem hosScriptT_four (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) :
    hosScriptT W_seq gradPsiSq gradZetaSq 4 =
      (1 / 2 : ℝ) * W_seq 2 ^ 2 + W_seq 1 * W_seq 3 + (1 / 2 : ℝ) * W_seq 1 ^ 2 * gradZetaSq := by
  simp [hosScriptT_apply, Finset.sum_Icc_succ_top]; ring

theorem hosScriptT_five (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) :
    hosScriptT W_seq gradPsiSq gradZetaSq 5 =
      W_seq 2 * W_seq 3 + W_seq 1 * W_seq 4 + W_seq 1 * W_seq 2 * gradZetaSq := by
  simp [hosScriptT_apply, Finset.sum_Icc_succ_top]; ring

/-- Higher-order `O(ε^{M+1})` remainder polynomial factor for the HOS kinematic equation. -/
noncomputable def hosKinematicTail (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ)
    (M : ℕ) (ε : ℝ) : ℝ :=
  if M = 1 then -gradPsiDotZeta + ε * (W_seq 1 * gradZetaSq)
  else (W_seq (M - 1) + ε * W_seq M) * gradZetaSq

theorem hosKinematicTail_def : hosKinematicTail = fun W_seq gradPsiDotZeta gradZetaSq M ε ↦
    if M = 1 then -gradPsiDotZeta + ε * (W_seq 1 * gradZetaSq)
    else (W_seq (M - 1) + ε * W_seq M) * gradZetaSq := by
  funext W_seq gradPsiDotZeta gradZetaSq M ε; unfold hosKinematicTail; rfl

@[simp] theorem hosKinematicTail_apply (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq : ℝ)
    (M : ℕ) (ε : ℝ) :
    hosKinematicTail W_seq gradPsiDotZeta gradZetaSq M ε =
      if M = 1 then -gradPsiDotZeta + ε * (W_seq 1 * gradZetaSq)
      else (W_seq (M - 1) + ε * W_seq M) * gradZetaSq := by rw [hosKinematicTail_def]

/-- Degree-`m` convolution coefficient of `(∑_{n=1}^M ε^n W^{(n)})²`. -/
noncomputable def wSqCoeff (W_seq : ℕ → ℝ) (M m : ℕ) : ℝ :=
  ∑ i ∈ Finset.Icc 1 M, if i < m ∧ m - i ≤ M then W_seq i * W_seq (m - i) else 0

theorem wSqCoeff_def : wSqCoeff = fun W_seq M m ↦
    ∑ i ∈ Finset.Icc 1 M, if i < m ∧ m - i ≤ M then W_seq i * W_seq (m - i) else 0 := by
  funext W_seq M m; unfold wSqCoeff; rfl

@[simp] theorem wSqCoeff_apply (W_seq : ℕ → ℝ) (M m : ℕ) : wSqCoeff W_seq M m =
    ∑ i ∈ Finset.Icc 1 M, if i < m ∧ m - i ≤ M then W_seq i * W_seq (m - i) else 0 := by
  rw [wSqCoeff_def]

/-- Higher-order `O(ε^{M+1})` remainder polynomial factor for the HOS dynamic equation. -/
noncomputable def hosDynamicTail (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ)
    (M : ℕ) (ε : ℝ) : ℝ :=
  (if M = 1 then -(1 / 2 : ℝ) * gradPsiSq else 0) +
    (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (M + 1) (2 * M), ε ^ (m - (M + 1)) * wSqCoeff W_seq M m +
    (1 / 2 : ℝ) * gradZetaSq *
      ∑ m ∈ Finset.Icc (max 2 (M - 1)) (2 * M), ε ^ (m + 1 - M) * wSqCoeff W_seq M m

theorem hosDynamicTail_def : hosDynamicTail = fun W_seq gradPsiSq gradZetaSq M ε ↦
    (if M = 1 then -(1 / 2 : ℝ) * gradPsiSq else 0) +
      (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (M + 1) (2 * M), ε ^ (m - (M + 1)) * wSqCoeff W_seq M m +
      (1 / 2 : ℝ) * gradZetaSq *
        ∑ m ∈ Finset.Icc (max 2 (M - 1)) (2 * M), ε ^ (m + 1 - M) * wSqCoeff W_seq M m := by
  funext W_seq gradPsiSq gradZetaSq M ε; unfold hosDynamicTail; rfl

@[simp] theorem hosDynamicTail_apply (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq : ℝ) (M : ℕ) (ε : ℝ) :
    hosDynamicTail W_seq gradPsiSq gradZetaSq M ε =
      (if M = 1 then -(1 / 2 : ℝ) * gradPsiSq else 0) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc (M + 1) (2 * M), ε ^ (m - (M + 1)) * wSqCoeff W_seq M m +
        (1 / 2 : ℝ) * gradZetaSq *
          ∑ m ∈ Finset.Icc (max 2 (M - 1)) (2 * M), ε ^ (m + 1 - M) * wSqCoeff W_seq M m := by
  rw [hosDynamicTail_def]

private lemma wSqCoeff_eq_sum_of_le (W_seq : ℕ → ℝ) {M m : ℕ} (hm2 : 2 ≤ m) (hmM : m ≤ M) :
    wSqCoeff W_seq M m = ∑ n ∈ Finset.Icc 1 (m - 1), W_seq n * W_seq (m - n) := by
  rw [wSqCoeff_apply, ← Finset.sum_subset (Finset.Icc_subset_Icc_right (by omega : m - 1 ≤ M))]
  · refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_Icc] at hi
    exact ite_eq_left_iff.mpr fun h ↦ absurd ⟨by omega, by omega⟩ h
  · intro i hi hni; simp only [Finset.mem_Icc] at hi hni
    exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)

private lemma w_trunc_sq_eq (W_seq : ℕ → ℝ) (ε : ℝ) {M : ℕ} :
    (∑ n ∈ Finset.Icc 1 M, ε ^ n * W_seq n) ^ 2 =
      ∑ m ∈ Finset.Icc 2 (2 * M), ε ^ m * wSqCoeff W_seq M m := by
  rw [sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  have hinner : ∀ i ∈ Finset.Icc 1 M,
      (∑ j ∈ Finset.Icc 1 M, (ε ^ i * W_seq i) * (ε ^ j * W_seq j)) =
        ∑ m ∈ Finset.Icc 2 (2 * M),
          if i < m ∧ m - i ≤ M then ε ^ m * (W_seq i * W_seq (m - i)) else 0 := by
    intro i hi; simp only [Finset.mem_Icc] at hi; rw [← Finset.sum_filter]; symm
    refine Finset.sum_nbij' (fun m ↦ m - i) (fun j ↦ i + j) ?_ ?_ ?_ ?_ ?_
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢; omega
    · intro j hj; simp only [Finset.mem_filter, Finset.mem_Icc] at hj ⊢; omega
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm; omega
    · intro j _; exact Nat.add_sub_cancel_left i j
    · intro m hm; simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      calc ε ^ m * (W_seq i * W_seq (m - i))
        _ = ε ^ (i + (m - i)) * (W_seq i * W_seq (m - i)) := by rw [show i + (m - i) = m by omega]
        _ = _ := by rw [pow_add]; ring
  rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [wSqCoeff_apply, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> ring

private lemma sum_icc_mul_sq (a b : ℕ) (ε : ℝ) (f : ℕ → ℝ) :
    (∑ m ∈ Finset.Icc a b, ε ^ m * f m) * ε ^ 2 =
      ∑ m ∈ Finset.Icc (a + 2) (b + 2), ε ^ m * f (m - 2) := by
  rw [Finset.sum_mul]
  refine Finset.sum_nbij' (· + 2) (· - 2) ?_ ?_ ?_ ?_ ?_
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro m hm; simp only [Finset.mem_Icc] at hm ⊢; omega
  · intro m _; simp
  · intro m hm; simp only [Finset.mem_Icc] at hm; omega
  · intro m _; simp [pow_add]; ring

private lemma hos_kinematic_series_eq (W_seq : ℕ → ℝ) (gradPsiDotZeta gradZetaSq ε : ℝ)
    {M : ℕ} (hM : 1 ≤ M) :
    ((∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) - ε * W_seq 1) - ε ^ 2 * gradPsiDotZeta +
        (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) * (ε ^ 2 * gradZetaSq) =
      (∑ m ∈ Finset.Icc 1 M, ε ^ m * hosScriptW W_seq gradPsiDotZeta gradZetaSq m) +
        ε ^ (M + 1) * hosKinematicTail W_seq gradPsiDotZeta gradZetaSq M ε := by
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp [hosScriptW_apply, hosKinematicTail_apply]; ring
  have hI1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
    ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
  have hW_sub : (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) - ε * W_seq 1 =
      ∑ m ∈ Finset.Icc 2 M, ε ^ m * W_seq m := by rw [hI1, Finset.sum_insert (by simp)]; ring
  have hcubic : (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) * (ε ^ 2 * gradZetaSq) =
      (∑ m ∈ Finset.Icc 3 M, ε ^ m * (W_seq (m - 2) * gradZetaSq)) +
        ε ^ (M + 1) * ((W_seq (M - 1) + ε * W_seq M) * gradZetaSq) := by
    have hsplitM : Finset.Icc 1 M = insert (M - 1) (insert M (Finset.Icc 1 (M - 2))) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hsplitM, Finset.sum_insert (by simp only [Finset.mem_insert, Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    have hsh : ((∑ m ∈ Finset.Icc 1 (M - 2), ε ^ m * W_seq m) * ε ^ 2) * gradZetaSq =
        ∑ m ∈ Finset.Icc 3 M, ε ^ m * (W_seq (m - 2) * gradZetaSq) := by
      rw [sum_icc_mul_sq, Finset.sum_mul, show M - 2 + 2 = M by omega]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    have he1 : ε ^ (M - 1) * W_seq (M - 1) * (ε ^ 2 * gradZetaSq) =
        ε ^ (M + 1) * (W_seq (M - 1) * gradZetaSq) := by
      rw [show M + 1 = (M - 1) + 2 by omega, pow_add]; ring
    have he2 : ε ^ M * W_seq M * (ε ^ 2 * gradZetaSq) =
        ε ^ (M + 1) * (ε * W_seq M * gradZetaSq) := by
      calc ε ^ M * W_seq M * (ε ^ 2 * gradZetaSq)
        _ = ε ^ (M + 2) * (W_seq M * gradZetaSq) := by rw [pow_add]; ring
        _ = ε ^ (M + 1) * (ε * W_seq M * gradZetaSq) := by
            rw [show M + 2 = (M + 1) + 1 by omega, pow_add, pow_one]; ring
    calc (ε ^ (M - 1) * W_seq (M - 1) +
          (ε ^ M * W_seq M + ∑ m ∈ Finset.Icc 1 (M - 2), ε ^ m * W_seq m)) * (ε ^ 2 * gradZetaSq)
      _ = ε ^ (M - 1) * W_seq (M - 1) * (ε ^ 2 * gradZetaSq) +
            ε ^ M * W_seq M * (ε ^ 2 * gradZetaSq) +
            ((∑ m ∈ Finset.Icc 1 (M - 2), ε ^ m * W_seq m) * ε ^ 2) * gradZetaSq := by ring
      _ = _ := by rw [hsh, he1, he2]; ring
  have hRHS : (∑ m ∈ Finset.Icc 1 M, ε ^ m * hosScriptW W_seq gradPsiDotZeta gradZetaSq m) =
      (∑ m ∈ Finset.Icc 2 M, ε ^ m * W_seq m) - ε ^ 2 * gradPsiDotZeta +
        ∑ m ∈ Finset.Icc 3 M, ε ^ m * (W_seq (m - 2) * gradZetaSq) := by
    rw [hI1, Finset.sum_insert (by simp), hosScriptW_one, mul_zero, zero_add]
    have hp : ∀ m ∈ Finset.Icc 2 M, ε ^ m * hosScriptW W_seq gradPsiDotZeta gradZetaSq m =
        ε ^ m * W_seq m - (if m = 2 then ε ^ 2 * gradPsiDotZeta else 0) +
          (if 3 ≤ m then ε ^ m * (W_seq (m - 2) * gradZetaSq) else 0) := fun m hm ↦ by
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      rw [hosScriptW_apply]; split_ifs <;> first | omega | (try subst ‹m = 2›); ring
    have hmem2 : (2 : ℕ) ∈ Finset.Icc 2 M := by simp only [Finset.mem_Icc]; omega
    rw [Finset.sum_congr rfl hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hmem2 h]
    congr 1; rw [← Finset.sum_filter]; congr 1; ext m
    simp only [Finset.mem_filter, Finset.mem_Icc]; omega
  rw [hW_sub, hcubic, hRHS, hosKinematicTail_apply]; split_ifs <;> first | omega | ring

private lemma hos_dynamic_series_eq (W_seq : ℕ → ℝ) (gradPsiSq gradZetaSq ε : ℝ)
    {M : ℕ} (hM : 1 ≤ M) :
    -(1 / 2 : ℝ) * (ε ^ 2 * gradPsiSq) +
        (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) ^ 2 * (1 + ε ^ 2 * gradZetaSq) =
      (∑ m ∈ Finset.Icc 1 M, ε ^ m * hosScriptT W_seq gradPsiSq gradZetaSq m) +
        ε ^ (M + 1) * hosDynamicTail W_seq gradPsiSq gradZetaSq M ε := by
  rw [w_trunc_sq_eq W_seq ε]
  have hsplit1 : (∑ m ∈ Finset.Icc 2 (2 * M), ε ^ m * wSqCoeff W_seq M m) =
      (∑ m ∈ Finset.Icc 2 M, ε ^ m * wSqCoeff W_seq M m) +
        ε ^ (M + 1) * ∑ m ∈ Finset.Icc (M + 1) (2 * M),
          ε ^ (m - (M + 1)) * wSqCoeff W_seq M m := by
    have hpart : Finset.Icc 2 (2 * M) = Finset.Icc 2 M ∪ Finset.Icc (M + 1) (2 * M) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 2 M) (Finset.Icc (M + 1) (2 * M)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    rw [hpart, Finset.sum_union hdisj, Finset.mul_sum]; congr 1
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm1 : M + 1 ≤ m := (Finset.mem_Icc.mp hm).1
    rw [← mul_assoc, ← pow_add, show M + 1 + (m - (M + 1)) = m by omega]
  have hsplit2 : (∑ m ∈ Finset.Icc 2 (2 * M), ε ^ m * wSqCoeff W_seq M m) * (ε ^ 2 * gradZetaSq) =
      (∑ m ∈ Finset.Icc 4 M, ε ^ m * (gradZetaSq * wSqCoeff W_seq M (m - 2))) +
        ε ^ (M + 1) * (gradZetaSq * ∑ m ∈ Finset.Icc (max 2 (M - 1)) (2 * M),
          ε ^ (m + 1 - M) * wSqCoeff W_seq M m) := by
    have hpart : Finset.Icc 2 (2 * M) =
        Finset.Icc 2 (M - 2) ∪ Finset.Icc (max 2 (M - 1)) (2 * M) := by
      ext m; simp only [Finset.mem_union, Finset.mem_Icc]; omega
    have hdisj : Disjoint (Finset.Icc 2 (M - 2)) (Finset.Icc (max 2 (M - 1)) (2 * M)) := by
      rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
    have hsh : ((∑ m ∈ Finset.Icc 2 (M - 2), ε ^ m * wSqCoeff W_seq M m) * ε ^ 2) * gradZetaSq =
        ∑ m ∈ Finset.Icc 4 M, ε ^ m * (gradZetaSq * wSqCoeff W_seq M (m - 2)) := by
      rw [sum_icc_mul_sq, Finset.sum_mul]
      by_cases hM4 : 4 ≤ M
      · rw [show M - 2 + 2 = M by omega]; exact Finset.sum_congr rfl fun m _ ↦ by ring
      · simp [Finset.Icc_eq_empty_of_lt (by omega : M - 2 + 2 < 4),
          Finset.Icc_eq_empty_of_lt (by omega : M < 4)]
    rw [hpart, Finset.sum_union hdisj, add_mul]; congr 1
    · calc (∑ m ∈ Finset.Icc 2 (M - 2), ε ^ m * wSqCoeff W_seq M m) * (ε ^ 2 * gradZetaSq)
        _ = ((∑ m ∈ Finset.Icc 2 (M - 2), ε ^ m * wSqCoeff W_seq M m) * ε ^ 2) * gradZetaSq := by
            ring
        _ = _ := hsh
    · rw [Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hm1 : M - 1 ≤ m := le_trans (le_max_right 2 (M - 1)) (Finset.mem_Icc.mp hm).1
      calc ε ^ m * wSqCoeff W_seq M m * (ε ^ 2 * gradZetaSq)
        _ = ε ^ (m + 2) * (gradZetaSq * wSqCoeff W_seq M m) := by rw [pow_add]; ring
        _ = ε ^ (M + 1) * (gradZetaSq * (ε ^ (m + 1 - M) * wSqCoeff W_seq M m)) := by
            rw [← show M + 1 + (m + 1 - M) = m + 2 by omega, pow_add]; ring
  have hRHS : (∑ m ∈ Finset.Icc 1 M, ε ^ m * hosScriptT W_seq gradPsiSq gradZetaSq m) =
      -(if 2 ≤ M then (1 / 2 : ℝ) * ε ^ 2 * gradPsiSq else 0) +
        (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 2 M, ε ^ m * wSqCoeff W_seq M m) +
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 4 M, ε ^ m * (gradZetaSq * wSqCoeff W_seq M (m - 2)) := by
    have hI1 : Finset.Icc 1 M = insert 1 (Finset.Icc 2 M) := by
      ext m; simp only [Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hI1, Finset.sum_insert (by simp), hosScriptT_one, mul_zero, zero_add]
    have hterm : ∀ m ∈ Finset.Icc 2 M, ε ^ m * hosScriptT W_seq gradPsiSq gradZetaSq m =
        -(if m = 2 then (1 / 2 : ℝ) * ε ^ 2 * gradPsiSq else 0) +
          (1 / 2 : ℝ) * (ε ^ m * wSqCoeff W_seq M m) +
          (if 4 ≤ m then (1 / 2 : ℝ) * (ε ^ m * (gradZetaSq * wSqCoeff W_seq M (m - 2)))
            else 0) := fun m hm ↦ by
      have hm2 : 2 ≤ m := (Finset.mem_Icc.mp hm).1
      have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
      rw [hosScriptT_apply]; split_ifs with h2 h2le h4 <;> try omega
      · subst h2; rw [wSqCoeff_eq_sum_of_le W_seq hm2 hmM]; ring
      · rw [wSqCoeff_eq_sum_of_le W_seq hm2 hmM,
          wSqCoeff_eq_sum_of_le W_seq (by omega) (by omega), show m - 3 = m - 2 - 1 by omega]; ring
      · rw [wSqCoeff_eq_sum_of_le W_seq hm2 hmM]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    have hq : (∑ m ∈ Finset.Icc 2 M, if m = 2 then (1 / 2 : ℝ) * ε ^ 2 * gradPsiSq else 0) =
        if 2 ≤ M then (1 / 2 : ℝ) * ε ^ 2 * gradPsiSq else 0 := by
      split_ifs with hm2
      · have hmem2 : (2 : ℕ) ∈ Finset.Icc 2 M := by simp only [Finset.mem_Icc]; omega
        rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun h ↦ absurd hmem2 h]
      · exact Finset.sum_eq_zero fun m hm ↦ by simp only [Finset.mem_Icc] at hm; omega
    have h4 : (∑ m ∈ Finset.Icc 2 M,
        if 4 ≤ m then (1 / 2 : ℝ) * (ε ^ m * (gradZetaSq * wSqCoeff W_seq M (m - 2))) else 0) =
        (1 / 2 : ℝ) * ∑ m ∈ Finset.Icc 4 M, ε ^ m * (gradZetaSq * wSqCoeff W_seq M (m - 2)) := by
      rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 2; ext m
      simp only [Finset.mem_filter, Finset.mem_Icc]; omega
    rw [hq, h4]
  have hsep : -(1 / 2 : ℝ) * (ε ^ 2 * gradPsiSq) +
      (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 2 (2 * M), ε ^ m * wSqCoeff W_seq M m) *
        (1 + ε ^ 2 * gradZetaSq) = -(1 / 2 : ℝ) * (ε ^ 2 * gradPsiSq) +
        (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 2 (2 * M), ε ^ m * wSqCoeff W_seq M m) +
        (1 / 2 : ℝ) * ((∑ m ∈ Finset.Icc 2 (2 * M), ε ^ m * wSqCoeff W_seq M m) *
          (ε ^ 2 * gradZetaSq)) := by ring
  rw [hsep, hsplit2, hsplit1, hRHS, hosDynamicTail_apply]
  rcases eq_or_lt_of_le hM with rfl | hM2
  · simp; ring
  · split_ifs <;> first | omega | ring

/-- Expanding the Zakharov free-surface boundary conditions under the wave-steepness
scaling `ζ = ε ζ₁`, `ψ = ε ψ₁`, `W = ∑_{m=1}^M ε^m W_m` reproduces `hosScriptW` and
`hosScriptT` at orders `1 ≤ m ≤ M`, up to explicit `O(ε^{M+1})` remainders. -/
theorem hos_series_matches_bcnew_sf
    {ζ₁ ψ₁ : Vec2 → ℝ → ℝ} {W_seq : ℕ → ℝ} {g ε : ℝ} {x : Vec2} {t : ℝ} {M : ℕ}
    (hM : 1 ≤ M)
    (hζx : DifferentiableAt ℝ (fun y ↦ ζ₁ y t) x)
    (hψx : DifferentiableAt ℝ (fun y ↦ ψ₁ y t) x)
    (hbc_kin : deriv (fun s ↦ ε * ζ₁ x s) t - (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) =
      -(∑ l : Fin 2, fderiv ℝ (fun y ↦ ε * ψ₁ y t) x (EuclideanSpace.single l 1) *
          fderiv ℝ (fun y ↦ ε * ζ₁ y t) x (EuclideanSpace.single l 1)) +
        (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) * ‖fderiv ℝ (fun y ↦ ε * ζ₁ y t) x‖ ^ 2)
    (hbc_dyn : deriv (fun s ↦ ε * ψ₁ x s) t + g * (ε * ζ₁ x t) =
      -(1 / 2 : ℝ) * ‖fderiv ℝ (fun y ↦ ε * ψ₁ y t) x‖ ^ 2 +
        (1 / 2 : ℝ) * (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) ^ 2 *
          (1 + ‖fderiv ℝ (fun y ↦ ε * ζ₁ y t) x‖ ^ 2)) :
    let gradPsi1DotZeta1 := ∑ l : Fin 2,
      fderiv ℝ (fun y ↦ ψ₁ y t) x (EuclideanSpace.single l 1) *
      fderiv ℝ (fun y ↦ ζ₁ y t) x (EuclideanSpace.single l 1)
    let gradPsi1Sq := ‖fderiv ℝ (fun y ↦ ψ₁ y t) x‖ ^ 2
    let gradZeta1Sq := ‖fderiv ℝ (fun y ↦ ζ₁ y t) x‖ ^ 2
    deriv (fun s ↦ ε * ζ₁ x s) t - ε * W_seq 1 =
      (∑ m ∈ Finset.Icc 1 M, ε ^ m * hosScriptW W_seq gradPsi1DotZeta1 gradZeta1Sq m) +
        ε ^ (M + 1) * hosKinematicTail W_seq gradPsi1DotZeta1 gradZeta1Sq M ε ∧
    deriv (fun s ↦ ε * ψ₁ x s) t + g * (ε * ζ₁ x t) =
      (∑ m ∈ Finset.Icc 1 M, ε ^ m * hosScriptT W_seq gradPsi1Sq gradZeta1Sq m) +
        ε ^ (M + 1) * hosDynamicTail W_seq gradPsi1Sq gradZeta1Sq M ε := by
  intro gradPsi1DotZeta1 gradPsi1Sq gradZeta1Sq
  have hfd_ζ : fderiv ℝ (fun y ↦ ε * ζ₁ y t) x = ε • fderiv ℝ (fun y ↦ ζ₁ y t) x :=
    fderiv_const_mul hζx ε
  have hfd_ψ : fderiv ℝ (fun y ↦ ε * ψ₁ y t) x = ε • fderiv ℝ (fun y ↦ ψ₁ y t) x :=
    fderiv_const_mul hψx ε
  have hdot : (∑ l : Fin 2, fderiv ℝ (fun y ↦ ε * ψ₁ y t) x (EuclideanSpace.single l 1) *
      fderiv ℝ (fun y ↦ ε * ζ₁ y t) x (EuclideanSpace.single l 1)) = ε ^ 2 * gradPsi1DotZeta1 := by
    simp only [hfd_ψ, hfd_ζ, smul_apply, smul_eq_mul, gradPsi1DotZeta1, Fin.sum_univ_two]; ring
  have hψ_sq : ‖fderiv ℝ (fun y ↦ ε * ψ₁ y t) x‖ ^ 2 = ε ^ 2 * gradPsi1Sq := by
    rw [hfd_ψ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hζ_sq : ‖fderiv ℝ (fun y ↦ ε * ζ₁ y t) x‖ ^ 2 = ε ^ 2 * gradZeta1Sq := by
    rw [hfd_ζ, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  rw [hdot, hζ_sq] at hbc_kin; rw [hψ_sq, hζ_sq] at hbc_dyn
  constructor
  · have hkin_lhs : deriv (fun s ↦ ε * ζ₁ x s) t - ε * W_seq 1 =
        ((∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) - ε * W_seq 1) - ε ^ 2 * gradPsi1DotZeta1 +
          (∑ m ∈ Finset.Icc 1 M, ε ^ m * W_seq m) * (ε ^ 2 * gradZeta1Sq) := by linarith
    rw [hkin_lhs]; exact hos_kinematic_series_eq W_seq gradPsi1DotZeta1 gradZeta1Sq ε hM
  · rw [hbc_dyn]; exact hos_dynamic_series_eq W_seq gradPsi1Sq gradZeta1Sq ε hM

end

end Papers.arxiv_2303_09276
