module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Miller, Alexander K. Y. Tam, Robert
   Marangell, Martin Wechselberger, Bronwyn H. Bradshaw-Hajek, "Analytic shock-fronted solutions
   to a reaction-diffusion equation with negative diffusivity", arXiv:2309.00204 (v1),
   https://arxiv.org/abs/2309.00204. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2309_00204.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Analytic Time-Dependent Solutions and the Stefan-Like Moving-Boundary Condition

This module formalizes Section 2.2 of Miller, Tam, Marangell, Wechselberger, and Bradshaw-Hajek,
*Analytic shock-fronted solutions to a reaction--diffusion equation with negative diffusivity*
(`arXiv:2309.00204v1`), under standard Lean axioms.

## Main declarations

* `symmSolution`: single-valued shock-inserted nonclassical symmetry solution
  `u(x, t) = Φ⁻¹(e^{A t} Ψ(x))` with `A = k² D(0)` and `Ψ(x) = c₁ e^{k x} + c₂ e^{-k x}`.
* `symmSolution_solves_pde`: away from the shock, `symmSolution` solves the nonlinear
  reaction--diffusion PDE `u_t = (D(u) u_x)_x + R(u)`.
* `stefan_like_boundary_condition`, `moving_boundary_receding_of_neg_grad`: exact reciprocal
  Stefan-like moving-boundary law `u_x(L(t), t) = (-k²) Φ(0) / L'(t)` and its receding-front and
  flux-speed reciprocity consequences.
* `recedingBoundary`, `recedingShockPos`, `symmSolution_receding_zero`, `receding_shock_persists`,
  `symmSolution_receding_boundary`, `symmSolution_receding_nonneg`, `hasDerivAt_recedingBoundary`,
  `tendsto_recedingBoundary_atTop`, `tendsto_receding_speed_and_flux_atTop`,
  `receding_stefan_condition`: the receding time-dependent solution (`c₁ < 0`, `c₂ = -c₁`).
* `collidingCenter`, `collidingSmoothTime`, `collidingExtinctTime`, `collidingHalfWidth`,
  `collidingLeftBoundary`, `collidingRightBoundary`, `colliding_smooth_regime`,
  `colliding_extinct_regime`, `colliding_left_stefan_condition`,
  `colliding_right_stefan_condition`, `tendsto_colliding_speed_and_flux`: the colliding wave
  solution (`c₁ < 0`, `c₂ < 0`), its smooth sub-critical window, finite-time extinction,
  colliding sharp-front boundaries, and extinction-limit behavior.

## Source correspondence

* `ShockFrontedSolutions_R1.tex` (`arXiv:2309.00204v1`):
  - Section 2.2 (`subsection:Example_time_dependent_solutions`): eqs.
    `equation:StefanCondition`, `equation:StefanCondition_Specific`, Figure 3a (receding
    solution), and Figure 3b (colliding wave solution).
  - Section 2.3 (`subsection:An_example_TW`): Figure 5 (`figures:boundary_and_flux`) comparing
    boundary position and boundary flux asymptotics.

## Formalization Notes

None in this section.
-/

public section

noncomputable section

open Filter Set Topology
open scoped ContDiff

namespace Papers.arxiv_2309_00204

/-! ### General Nonclassical Symmetry Solution and PDE Verification -/

/-- The single-valued shock-inserted nonclassical symmetry solution
`u(x, t) = Φ⁻¹(e^{A t} Ψ(x))` with `A = k² D(0)` and `Ψ(x) = c₁ e^{k x} + c₂ e^{-k x}`. -/
def symmSolution (a b k c₁ c₂ x t : ℝ) : ℝ :=
  shockBranchInv a b (Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x)

theorem symmSolution_def (a b k c₁ c₂ x t : ℝ) :
    symmSolution a b k c₁ c₂ x t =
      shockBranchInv a b
        (Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x) := by rfl

/-- The Kirchhoff flux potential of `symmSolution` recovers `e^{k² D(0) t} Ψ(x)`. -/
theorem quadPhi_symmSolution {a b : ℝ} (hab : a < b) (k c₁ c₂ x t : ℝ) :
    quadPhi a b (symmSolution a b k c₁ c₂ x t) =
      Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x :=
  quadPhi_shockBranchInv hab

/-- Below the shock flux level, `symmSolution` follows the smooth lower branch inverse. -/
theorem symmSolution_of_lt_shock {a b k c₁ c₂ x t : ℝ}
    (hy : Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x <
      quadPhi a b (shockLeft a b)) :
    symmSolution a b k c₁ c₂ x t =
      lowerBranchInv a b (Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x) :=
  shockBranchInv_of_lt hy

/-- At or above the shock flux level, `symmSolution` follows the smooth upper branch inverse. -/
theorem symmSolution_of_ge_shock {a b k c₁ c₂ x t : ℝ}
    (hy : quadPhi a b (shockLeft a b) ≤
      Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x) :
    symmSolution a b k c₁ c₂ x t =
      upperBranchInv a b (Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x) :=
  shockBranchInv_of_ge hy

private theorem quadPhi_shockLeft_lt_left {a b : ℝ} (hab : a < b) :
    quadPhi a b (shockLeft a b) < quadPhi a b a :=
  strictMonoOn_quadPhi_Iic hab (shockLeft_lt_left hab).le le_rfl (shockLeft_lt_left hab)

private theorem quadPhi_right_lt_shockLeft {a b : ℝ} (hab : a < b) :
    quadPhi a b b < quadPhi a b (shockLeft a b) := by
  rw [quadPhi_shockLeft_eq_shockRight]
  exact strictMonoOn_quadPhi_Ici hab le_rfl (right_lt_shockRight hab).le (right_lt_shockRight hab)

private theorem symmRate_pos {a b k : ℝ} (ha : 0 < a) (hab : a < b) (hk : k ≠ 0) :
    0 < k ^ 2 * quadD a b 0 := by
  rw [quadD_zero]; have := ha.trans hab; have := sq_pos_of_ne_zero hk; positivity

private theorem contDiff_helmholtzExp (c₁ c₂ k : ℝ) : ContDiff ℝ ∞ (helmholtzExp c₁ c₂ k) := by
  have h : helmholtzExp c₁ c₂ k = fun x ↦ c₁ * Real.exp (k * x) + c₂ * Real.exp (-k * x) :=
    funext fun x ↦ helmholtzExp_def c₁ c₂ k x
  rw [h]; fun_prop

private theorem hasDerivAt_exp_rate (r t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (r * τ)) (r * Real.exp (r * t)) t :=
  (((Real.hasDerivAt_exp (r * t)).comp t ((hasDerivAt_id t).const_mul r)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv (by ring)

private theorem hasDerivAt_symmFlux_t (a b k c₁ c₂ x t : ℝ) :
    HasDerivAt (fun τ ↦ Real.exp (k ^ 2 * quadD a b 0 * τ) * helmholtzExp c₁ c₂ k x)
      (k ^ 2 * quadD a b 0 *
        (Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x)) t :=
  ((hasDerivAt_exp_rate (k ^ 2 * quadD a b 0) t).mul_const _).congr_deriv (by ring)

private theorem hasDerivAt_symmFlux_x (a b k c₁ c₂ x t : ℝ) :
    HasDerivAt (fun ξ ↦ Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k ξ)
      (Real.exp (k ^ 2 * quadD a b 0 * t) * deriv (helmholtzExp c₁ c₂ k) x) x := by
  rw [deriv_helmholtzExp]; exact (hasDerivAt_helmholtzExp c₁ c₂ k x).const_mul _

/-- Away from the shock level, `symmSolution` is smooth in the spatial variable `x`. -/
theorem contDiffAt_symmSolution_x {a b k c₁ c₂ x t : ℝ} (hab : a < b)
    (hne : Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x ≠
      quadPhi a b (shockLeft a b)) :
    ContDiffAt ℝ ∞ (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) x := by
  set F : ℝ → ℝ := fun ξ ↦ Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k ξ
  have hF_cd : ContDiff ℝ ∞ F := contDiff_const.mul (contDiff_helmholtzExp c₁ c₂ k)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact ((contDiffAt_lowerBranchInv hab (hlt.trans (quadPhi_shockLeft_lt_left hab))).comp x
      hF_cd.contDiffAt).congr_of_eventuallyEq
      ((hF_cd.continuous.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun _ hξ ↦
        symmSolution_of_lt_shock hξ)
  · exact ((contDiffAt_upperBranchInv hab ((quadPhi_right_lt_shockLeft hab).trans hgt)).comp x
      hF_cd.contDiffAt).congr_of_eventuallyEq
      ((hF_cd.continuous.continuousAt.eventually (Ioi_mem_nhds hgt)).mono fun _ hξ ↦
        symmSolution_of_ge_shock hξ.le)

/-- Away from the shock level `e^{k² D(0) t} Ψ(x) = Φ(u_l)`, the shock-inserted symmetry solution
is differentiable in `t` and `x`, its nonlinear flux `D(u) u_x` is differentiable in `x`, and `u`
solves the nonlinear reaction--diffusion PDE `u_t = (D(u) u_x)_x + R(u)`. -/
theorem symmSolution_solves_pde {a b k c₁ c₂ x t : ℝ} (hab : a < b)
    (hne : Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x ≠
      quadPhi a b (shockLeft a b)) :
    DifferentiableAt ℝ (fun τ ↦ symmSolution a b k c₁ c₂ x τ) t ∧
    DifferentiableAt ℝ (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) x ∧
    HasDerivAt (fun y ↦ quadD a b (symmSolution a b k c₁ c₂ y t) *
        deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) y)
      (k ^ 2 * quadPhi a b (symmSolution a b k c₁ c₂ x t)) x ∧
    deriv (fun τ ↦ symmSolution a b k c₁ c₂ x τ) t =
      deriv (fun y ↦ quadD a b (symmSolution a b k c₁ c₂ y t) *
        deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) y) x +
      quadR a b k (symmSolution a b k c₁ c₂ x t) := by
  set Ft : ℝ → ℝ := fun τ ↦ Real.exp (k ^ 2 * quadD a b 0 * τ) * helmholtzExp c₁ c₂ k x
  set Fx : ℝ → ℝ := fun ξ ↦ Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k ξ
  have hFt_cont : Continuous Ft := by dsimp only [Ft]; fun_prop
  have hFx_cont : Continuous Fx := continuous_const.mul (contDiff_helmholtzExp c₁ c₂ k).continuous
  have hdiff_t : DifferentiableAt ℝ (fun τ ↦ symmSolution a b k c₁ c₂ x τ) t := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact (((hasDerivAt_lowerBranchInv hab (hlt.trans (quadPhi_shockLeft_lt_left hab))).comp t
        (hasDerivAt_symmFlux_t a b k c₁ c₂ x t)).congr_of_eventuallyEq
        ((hFt_cont.continuousAt.eventually (Iio_mem_nhds hlt)).mono fun _ hτ ↦
          symmSolution_of_lt_shock hτ)).differentiableAt
    · exact (((hasDerivAt_upperBranchInv hab ((quadPhi_right_lt_shockLeft hab).trans hgt)).comp t
        (hasDerivAt_symmFlux_t a b k c₁ c₂ x t)).congr_of_eventuallyEq
        ((hFt_cont.continuousAt.eventually (Ioi_mem_nhds hgt)).mono fun _ hτ ↦
          symmSolution_of_ge_shock hτ.le)).differentiableAt
  have hdiff_x_ev : ∀ᶠ y in 𝓝 x,
      HasDerivAt (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t)
        (deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) y) y :=
    (hFx_cont.continuousAt.eventually (isOpen_ne.mem_nhds hne)).mono fun _ hy ↦
      ((contDiffAt_symmSolution_x hab hy).differentiableAt (by simp)).hasDerivAt
  have hDu : quadD a b (symmSolution a b k c₁ c₂ x t) ≠ 0 := by
    have hge : (b - a) ^ 2 / 2 ≤ quadD a b (symmSolution a b k c₁ c₂ x t) :=
      (shockBranchInv_mem_outside_shock hab (y := Ft t)).elim
        (fun hl ↦ quadD_ge_on_shock_domain (Or.inl hl.le))
        (fun hr ↦ quadD_ge_on_shock_domain (Or.inr hr))
    have hpos : 0 < (b - a) ^ 2 / 2 := by have := sub_pos.mpr hab; positivity
    linarith
  have hΨ_ev : ∀ᶠ y in 𝓝 x,
      HasDerivAt (helmholtzExp c₁ c₂ k) (deriv (helmholtzExp c₁ c₂ k) y) y :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [deriv_helmholtzExp]; exact hasDerivAt_helmholtzExp c₁ c₂ k y
  have hΨ'' : HasDerivAt (deriv (helmholtzExp c₁ c₂ k))
      (-(-k ^ 2) * helmholtzExp c₁ c₂ k x) x := by
    simpa [neg_neg] using hasDerivAt_deriv_helmholtzExp c₁ c₂ k x
  have hkirch_t : ∀ᶠ τ in 𝓝 t,
      kirchhoffPhi (quadD a b) 1 (symmSolution a b k c₁ c₂ x τ) =
        Real.exp (k ^ 2 * quadD a b 0 * τ) * helmholtzExp c₁ c₂ k x :=
    Filter.Eventually.of_forall fun τ ↦ by
      rw [← quadPhi_eq_kirchhoffPhi]; exact quadPhi_symmSolution hab k c₁ c₂ x τ
  have hkirch_x : ∀ᶠ y in 𝓝 x,
      kirchhoffPhi (quadD a b) 1 (symmSolution a b k c₁ c₂ y t) =
        Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k y :=
    Filter.Eventually.of_forall fun y ↦ by
      rw [← quadPhi_eq_kirchhoffPhi]; exact quadPhi_symmSolution hab k c₁ c₂ y t
  obtain ⟨_, _, hflux, hpde⟩ := nonclassical_symmetry_pde (continuous_quadD a b) hΨ_ev hΨ''
    hdiff_t.hasDerivAt hdiff_x_ev rfl hkirch_t hkirch_x hDu
  rw [← quadPhi_eq_kirchhoffPhi] at hflux hpde
  have hflux' : HasDerivAt (fun y ↦ quadD a b (symmSolution a b k c₁ c₂ y t) *
        deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) y)
      (k ^ 2 * quadPhi a b (symmSolution a b k c₁ c₂ x t)) x := by
    simpa [neg_neg] using hflux
  refine ⟨hdiff_t, hdiff_x_ev.self_of_nhds.differentiableAt, hflux', ?_⟩
  rw [hflux'.deriv, quadR_def]
  rw [symmetryReaction_def, ← quadPhi_eq_kirchhoffPhi] at hpde
  linarith

/-! ### Stefan-Like Moving-Boundary Condition -/

/-- **Stefan-like moving-boundary condition**: along any differentiable moving boundary `x = L(t)`
where `e^{k² D(0) τ} Ψ(L(τ)) = Φ(0)` locally around `t` with `L'(t) ≠ 0`, the solution vanishes
at `x = L(t)` and its spatial gradient satisfies `u_x(L(t), t) = (-k²) Φ(0) / L'(t)`. -/
theorem stefan_like_boundary_condition {a b k c₁ c₂ L' t : ℝ} {L : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hul : 0 < shockLeft a b)
    (hL : HasDerivAt L L' t) (hL' : L' ≠ 0)
    (hbdry : ∀ᶠ τ in 𝓝 t,
      Real.exp (k ^ 2 * quadD a b 0 * τ) * helmholtzExp c₁ c₂ k (L τ) = quadPhi a b 0) :
    symmSolution a b k c₁ c₂ (L t) t = 0 ∧
    HasDerivAt (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t)
      ((-k ^ 2) * quadPhi a b 0 / L') (L t) := by
  have hPhi0_lt_shock : quadPhi a b 0 < quadPhi a b (shockLeft a b) :=
    quadPhi_zero_lt_shockLeft hab hul
  have hAt : Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k (L t) = quadPhi a b 0 :=
    hbdry.self_of_nhds
  have hu0 : symmSolution a b k c₁ c₂ (L t) t = 0 := by
    rw [symmSolution_def, hAt, shockBranchInv_of_lt hPhi0_lt_shock,
      lowerBranchInv_quadPhi hab ha.le]
  have hΨL : HasDerivAt (fun τ ↦ helmholtzExp c₁ c₂ k (L τ))
      (deriv (helmholtzExp c₁ c₂ k) (L t) * L') t :=
    (by rw [deriv_helmholtzExp]; exact hasDerivAt_helmholtzExp c₁ c₂ k (L t) :
      HasDerivAt (helmholtzExp c₁ c₂ k) (deriv (helmholtzExp c₁ c₂ k) (L t)) (L t)).comp t hL
  have hzero :
      k ^ 2 * quadD a b 0 * Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k (L t) +
        Real.exp (k ^ 2 * quadD a b 0 * t) * (deriv (helmholtzExp c₁ c₂ k) (L t) * L') = 0 :=
    ((hasDerivAt_exp_rate (k ^ 2 * quadD a b 0) t).mul hΨL).unique
      ((hasDerivAt_const t (quadPhi a b 0)).congr_of_eventuallyEq hbdry)
  have hflux_val : Real.exp (k ^ 2 * quadD a b 0 * t) * deriv (helmholtzExp c₁ c₂ k) (L t) =
      -(k ^ 2 * quadD a b 0) * quadPhi a b 0 / L' :=
    (eq_div_iff hL').mpr (by linear_combination hzero - k ^ 2 * quadD a b 0 * hAt)
  set Fx : ℝ → ℝ := fun ξ ↦ Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k ξ
  have hFx_cont : Continuous Fx := continuous_const.mul (contDiff_helmholtzExp c₁ c₂ k).continuous
  have hFx_lt : Fx (L t) < quadPhi a b (shockLeft a b) := by dsimp only [Fx]; rwa [hAt]
  have hinv : HasDerivAt (lowerBranchInv a b) (quadD a b 0)⁻¹ (Fx (L t)) := by
    have h := hasDerivAt_lowerBranchInv hab (hFx_lt.trans (quadPhi_shockLeft_lt_left hab))
    have h0 : lowerBranchInv a b (Fx (L t)) = 0 := by
      dsimp only [Fx]; rw [hAt, lowerBranchInv_quadPhi hab ha.le]
    rwa [h0] at h
  have hcomp := (hinv.comp (L t) (hasDerivAt_symmFlux_x a b k c₁ c₂ (L t) t)).congr_of_eventuallyEq
    ((hFx_cont.continuousAt.eventually (Iio_mem_nhds hFx_lt)).mono fun _ hξ ↦
      symmSolution_of_lt_shock hξ)
  have hD0_ne : quadD a b 0 ≠ 0 := by
    rw [quadD_zero]; exact mul_ne_zero ha.ne' (ha.trans hab).ne'
  refine ⟨hu0, hcomp.congr_deriv ?_⟩
  rw [hflux_val]; field_simp

/-- When the boundary gradient `u_x(L(t), t)` is negative with `k ≠ 0` and `Φ(0) < 0`, the moving
boundary necessarily recedes (`L'(t) < 0`), and boundary speed and boundary flux `-D(0) u_x` satisfy
the exact inverse proportionality `L'(t) * (-D(0) u_x) = k² D(0) Φ(0)`. -/
theorem moving_boundary_receding_of_neg_grad {a b k c₁ c₂ L' t u_x : ℝ} {L : ℝ → ℝ}
    (ha : 0 < a) (hab : a < b) (hul : 0 < shockLeft a b) (hk : k ≠ 0)
    (hPhi0 : quadPhi a b 0 < 0) (hL : HasDerivAt L L' t) (hL' : L' ≠ 0)
    (hbdry : ∀ᶠ τ in 𝓝 t,
      Real.exp (k ^ 2 * quadD a b 0 * τ) * helmholtzExp c₁ c₂ k (L τ) = quadPhi a b 0)
    (hux : HasDerivAt (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) u_x (L t))
    (hux_neg : u_x < 0) :
    L' < 0 ∧ L' * (-quadD a b 0 * u_x) = k ^ 2 * quadD a b 0 * quadPhi a b 0 := by
  have hux_eq : u_x = (-k ^ 2) * quadPhi a b 0 / L' :=
    hux.unique (stefan_like_boundary_condition ha hab hul hL hL' hbdry).2
  have hnum_pos : 0 < (-k ^ 2) * quadPhi a b 0 := by
    have := sq_pos_of_ne_zero hk; nlinarith
  have hL'_neg : L' < 0 :=
    (lt_or_gt_of_ne hL').resolve_right fun hgt ↦ by have := div_pos hnum_pos hgt; linarith
  exact ⟨hL'_neg, by rw [hux_eq]; field_simp⟩

/-! ### Receding Time-Dependent Solution (`c₁ < 0`, `c₂ = -c₁`) -/

/-- When `c₂ = -c₁`, the Helmholtz exponential reduces to `2 c₁ sinh(k x)`. -/
theorem helmholtzExp_neg_eq_sinh (c₁ k x : ℝ) :
    helmholtzExp c₁ (-c₁) k x = 2 * c₁ * Real.sinh (k * x) := by
  rw [helmholtzExp_def, Real.sinh_eq, show -k * x = -(k * x) by ring]; ring

/-- Moving sharp-front boundary `x = L(t)` where `u(L(t), t) = 0` for the receding time-dependent
solution (`c₁ < 0`, `c₂ = -c₁`). -/
def recedingBoundary (a b k c₁ t : ℝ) : ℝ :=
  (1 / k) * Real.arsinh (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t))

theorem recedingBoundary_def (a b k c₁ t : ℝ) :
    recedingBoundary a b k c₁ t =
      (1 / k) * Real.arsinh
        (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)) := by rfl

/-- Moving shock location `x_s(t)` for the receding time-dependent solution (`c₁ < 0`,
`c₂ = -c₁`). -/
def recedingShockPos (a b k c₁ t : ℝ) : ℝ :=
  (1 / k) * Real.arsinh
    (quadPhi a b (shockLeft a b) / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t))

theorem recedingShockPos_def (a b k c₁ t : ℝ) :
    recedingShockPos a b k c₁ t =
      (1 / k) * Real.arsinh
        (quadPhi a b (shockLeft a b) / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)) := by rfl

/-- The receding time-dependent solution satisfies the left boundary condition `u(0, t) = 1` for
all `t`. -/
theorem symmSolution_receding_zero {a b k c₁ : ℝ} (hab : a < b) (hb : b < 1)
    (hur : shockRight a b < 1) (t : ℝ) :
    symmSolution a b k c₁ (-c₁) 0 t = 1 := by
  have hΨ0 : helmholtzExp c₁ (-c₁) k 0 = 0 := by rw [helmholtzExp_neg_eq_sinh]; simp
  rw [symmSolution_def, hΨ0, mul_zero,
    shockBranchInv_of_ge (quadPhi_shockLeft_neg_of_lt_one hab hur).le, ← quadPhi_one a b,
    upperBranchInv_quadPhi hab hb.le]

/-- Along `x = recedingBoundary a b k c₁ t`, the Kirchhoff flux equals `Φ(0)` identically in `t`. -/
theorem symmFlux_recedingBoundary {a b k c₁ : ℝ} (hk : k ≠ 0) (hc₁ : c₁ ≠ 0) (t : ℝ) :
    Real.exp (k ^ 2 * quadD a b 0 * t) *
        helmholtzExp c₁ (-c₁) k (recedingBoundary a b k c₁ t) =
      quadPhi a b 0 := by
  rw [helmholtzExp_neg_eq_sinh, recedingBoundary_def,
    show k * ((1 / k) * Real.arsinh
      (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t))) =
      Real.arsinh (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)) by field_simp,
    Real.sinh_arsinh]
  have hexp : Real.exp (k ^ 2 * quadD a b 0 * t) * Real.exp (-(k ^ 2 * quadD a b 0) * t) = 1 := by
    rw [← Real.exp_add, show k ^ 2 * quadD a b 0 * t + -(k ^ 2 * quadD a b 0) * t = 0 by ring,
      Real.exp_zero]
  have hc2 : (2 * c₁ : ℝ) ≠ 0 := mul_ne_zero (by norm_num) hc₁
  calc Real.exp (k ^ 2 * quadD a b 0 * t) *
        (2 * c₁ * (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)))
      = (Real.exp (k ^ 2 * quadD a b 0 * t) * Real.exp (-(k ^ 2 * quadD a b 0) * t)) *
          ((2 * c₁) * (quadPhi a b 0 / (2 * c₁))) := by ring
    _ = quadPhi a b 0 := by rw [hexp, mul_div_cancel₀ _ hc2, one_mul]

/-- For the receding time-dependent solution, the shock persists strictly inside `(0, L(t))` for
all time `t : ℝ`. -/
theorem receding_shock_persists {a b k c₁ : ℝ} (hab : a < b) (hul : 0 < shockLeft a b)
    (hur : shockRight a b < 1) (hk : 0 < k) (hc₁ : c₁ < 0) (t : ℝ) :
    0 < recedingShockPos a b k c₁ t ∧
    recedingShockPos a b k c₁ t < recedingBoundary a b k c₁ t := by
  have h2c₁_neg : 2 * c₁ < 0 := by linarith
  have hexp_pos : 0 < Real.exp (-(k ^ 2 * quadD a b 0) * t) := Real.exp_pos _
  have hdiv : quadPhi a b (shockLeft a b) / (2 * c₁) < quadPhi a b 0 / (2 * c₁) := by
    rw [div_eq_mul_inv, div_eq_mul_inv]
    exact mul_lt_mul_of_neg_right (quadPhi_zero_lt_shockLeft hab hul) (inv_neg''.mpr h2c₁_neg)
  rw [recedingShockPos_def, recedingBoundary_def]
  exact ⟨mul_pos (one_div_pos.mpr hk) (Real.arsinh_pos_iff.mpr
      (mul_pos (div_pos_of_neg_of_neg (quadPhi_shockLeft_neg_of_lt_one hab hur) h2c₁_neg)
        hexp_pos)),
    mul_lt_mul_of_pos_left (Real.arsinh_lt_arsinh.mpr (mul_lt_mul_of_pos_right hdiv hexp_pos))
      (one_div_pos.mpr hk)⟩

/-- The receding time-dependent solution vanishes at the moving boundary `x = recedingBoundary`. -/
theorem symmSolution_receding_boundary {a b k c₁ : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hk : k ≠ 0) (hc₁ : c₁ ≠ 0) (t : ℝ) :
    symmSolution a b k c₁ (-c₁) (recedingBoundary a b k c₁ t) t = 0 := by
  rw [symmSolution_def, symmFlux_recedingBoundary hk hc₁ t,
    shockBranchInv_of_lt (quadPhi_zero_lt_shockLeft hab hul), lowerBranchInv_quadPhi hab ha.le]

/-- On the moving interval `[0, L(t)]`, the receding time-dependent solution is non-negative and
bounded above by `1`. -/
theorem symmSolution_receding_nonneg {a b k c₁ x t : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (hul : 0 < shockLeft a b) (hk : 0 < k) (hc₁ : c₁ < 0)
    (hx : x ∈ Icc 0 (recedingBoundary a b k c₁ t)) :
    0 ≤ symmSolution a b k c₁ (-c₁) x t ∧ symmSolution a b k c₁ (-c₁) x t ≤ 1 := by
  set y := Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ (-c₁) k x
  have h2c₁_neg : 2 * c₁ < 0 := by linarith
  have hΨ_ge : helmholtzExp c₁ (-c₁) k (recedingBoundary a b k c₁ t) ≤
      helmholtzExp c₁ (-c₁) k x := by
    rw [helmholtzExp_neg_eq_sinh, helmholtzExp_neg_eq_sinh]
    exact mul_le_mul_of_nonpos_left
      (Real.sinh_strictMono.monotone (mul_le_mul_of_nonneg_left hx.2 hk.le)) h2c₁_neg.le
  have hy_ge : quadPhi a b 0 ≤ y :=
    (symmFlux_recedingBoundary hk.ne' hc₁.ne t) ▸
      mul_le_mul_of_nonneg_left hΨ_ge (Real.exp_pos _).le
  have hy_le : y ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by
      rw [helmholtzExp_neg_eq_sinh]
      exact mul_nonpos_of_nonpos_of_nonneg h2c₁_neg.le
        (Real.sinh_nonneg_iff.mpr (mul_nonneg hk.le hx.1)))
  have hPhi0_lt_a : quadPhi a b 0 < quadPhi a b a :=
    (quadPhi_zero_lt_shockLeft hab hul).trans (quadPhi_shockLeft_lt_left hab)
  rw [symmSolution_def]
  by_cases hy : y < quadPhi a b (shockLeft a b)
  · rw [shockBranchInv_of_lt hy]
    have hylt : y < quadPhi a b a := hy.trans (quadPhi_shockLeft_lt_left hab)
    have h0 : lowerBranchInv a b (quadPhi a b 0) = 0 := lowerBranchInv_quadPhi hab ha.le
    exact ⟨h0 ▸ (strictMonoOn_lowerBranchInv hab).monotoneOn hPhi0_lt_a.le hylt.le hy_ge,
      (lowerBranchInv_le hylt.le).trans (hab.trans hb).le⟩
  · push Not at hy
    rw [shockBranchInv_of_ge hy]
    have hy_ge_b : quadPhi a b b ≤ y := (quadPhi_right_lt_shockLeft hab).le.trans hy
    have hPhi1_ge_b : quadPhi a b b ≤ quadPhi a b 1 := by
      rw [quadPhi_one]; exact (quadPhi_at_right_neg hab hb).le
    exact ⟨(ha.trans hab).le.trans (le_upperBranchInv hy_ge_b), by
      rw [← upperBranchInv_quadPhi hab hb.le]
      exact (strictMonoOn_upperBranchInv hab).monotoneOn hy_ge_b hPhi1_ge_b (by rwa [quadPhi_one])⟩

/-- Exact derivative of `recedingBoundary a b k c₁`, together with strict negativity (`L'(t) < 0`)
showing that the sharp front monotonically recedes toward `x = 0`. -/
theorem hasDerivAt_recedingBoundary {a b k c₁ : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) (hc₁ : c₁ < 0) (t : ℝ) :
    let w := quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)
    HasDerivAt (recedingBoundary a b k c₁)
      (-(k * quadD a b 0 * w) / Real.sqrt (1 + w ^ 2)) t ∧
    -(k * quadD a b 0 * w) / Real.sqrt (1 + w ^ 2) < 0 := by
  intro w
  have hg : HasDerivAt (fun τ ↦ quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * τ))
      (-(k ^ 2 * quadD a b 0) * w) t :=
    ((hasDerivAt_exp_rate (-(k ^ 2 * quadD a b 0)) t).const_mul _).congr_deriv
      (by dsimp only [w]; ring)
  have hbd : HasDerivAt (recedingBoundary a b k c₁)
      (-(k * quadD a b 0 * w) / Real.sqrt (1 + w ^ 2)) t := by
    have hfun : recedingBoundary a b k c₁ = fun τ ↦ (1 / k) * Real.arsinh
        (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * τ)) :=
      funext fun τ ↦ recedingBoundary_def a b k c₁ τ
    rw [hfun]
    refine (hg.arsinh.const_mul (1 / k)).congr_deriv ?_
    simp only [smul_eq_mul]
    have hk_ne := hk.ne'
    dsimp only [w]
    field_simp
  have hw_pos : 0 < w :=
    mul_pos (div_pos_of_neg_of_neg (quadPhi_zero_neg_of_shock_bounds hab hul hur) (by linarith))
      (Real.exp_pos _)
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha (ha.trans hab)
  have hsqrt_pos : 0 < Real.sqrt (1 + w ^ 2) := Real.sqrt_pos.mpr (by positivity)
  exact ⟨hbd, div_neg_of_neg_of_pos (by nlinarith [mul_pos hk hD0_pos]) hsqrt_pos⟩

/-- As `t → +∞`, the receding moving boundary `L(t)` converges to `0`. -/
theorem tendsto_recedingBoundary_atTop {a b k c₁ : ℝ} (ha : 0 < a) (hab : a < b) (hk : 0 < k) :
    Tendsto (recedingBoundary a b k c₁) atTop (𝓝 0) := by
  have hlin : Tendsto (fun t : ℝ ↦ -(k ^ 2 * quadD a b 0) * t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (symmRate_pos ha hab hk.ne'))).congr
      fun t ↦ by simp only [Function.comp_apply, id_eq]; ring
  have hg : Tendsto (fun t : ℝ ↦
      quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)) atTop (𝓝 0) := by
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp hlin).const_mul (quadPhi a b 0 / (2 * c₁))
  have hars : Tendsto (fun t : ℝ ↦ Real.arsinh
      (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t))) atTop (𝓝 0) := by
    simpa [Real.arsinh_zero] using hg.arsinh
  have hfun : recedingBoundary a b k c₁ = fun t ↦ (1 / k) * Real.arsinh
      (quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)) :=
    funext fun t ↦ recedingBoundary_def a b k c₁ t
  rw [hfun]; simpa [mul_zero] using hars.const_mul (1 / k)

/-- The receding time-dependent solution satisfies the Stefan-like moving-boundary condition
`u_x(L(t), t) = (-k²) Φ(0) / L'(t)` with `L'(t) < 0` for all `t`. -/
theorem receding_stefan_condition {a b k c₁ : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) (hc₁ : c₁ < 0) (t : ℝ) :
    ∃ L' < 0,
      HasDerivAt (recedingBoundary a b k c₁) L' t ∧
      symmSolution a b k c₁ (-c₁) (recedingBoundary a b k c₁ t) t = 0 ∧
      HasDerivAt (fun ξ ↦ symmSolution a b k c₁ (-c₁) ξ t)
        ((-k ^ 2) * quadPhi a b 0 / L') (recedingBoundary a b k c₁ t) := by
  obtain ⟨hL, hL'_neg⟩ := hasDerivAt_recedingBoundary ha hab hul hur hk hc₁ t
  obtain ⟨hu0, hux⟩ := stefan_like_boundary_condition ha hab hul hL hL'_neg.ne
    (Filter.Eventually.of_forall fun τ ↦ symmFlux_recedingBoundary hk.ne' hc₁.ne τ)
  exact ⟨_, hL'_neg, hL, hu0, hux⟩

/-! ### Colliding Wave Solution (`c₁ < 0`, `c₂ < 0`) -/

/-- Spatial peak location `x₀ = (1 / (2 k)) log(c₂ / c₁)` of the colliding wave solution. -/
def collidingCenter (k c₁ c₂ : ℝ) : ℝ :=
  (1 / (2 * k)) * Real.log (c₂ / c₁)

theorem collidingCenter_def (k c₁ c₂ : ℝ) :
    collidingCenter k c₁ c₂ = (1 / (2 * k)) * Real.log (c₂ / c₁) := by rfl

/-- Centered hyperbolic-cosine identity for the colliding wave Helmholtz profile:
`Ψ(x₀ + s) = -2 √(c₁ c₂) cosh(k s)`. -/
theorem helmholtzExp_colliding_shift {k c₁ c₂ : ℝ} (hk : k ≠ 0) (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (s : ℝ) :
    helmholtzExp c₁ c₂ k (collidingCenter k c₁ c₂ + s) =
      -2 * Real.sqrt (c₁ * c₂) * Real.cosh (k * s) := by
  have hnc₁ : 0 < -c₁ := by linarith
  have hnc₂ : 0 < -c₂ := by linarith
  have hexp_eq : Real.exp (k * collidingCenter k c₁ c₂) = Real.sqrt (c₂ / c₁) := by
    have hsq : Real.exp (k * collidingCenter k c₁ c₂) ^ 2 = c₂ / c₁ := by
      rw [sq, ← Real.exp_add, ← two_mul,
        show 2 * (k * collidingCenter k c₁ c₂) = Real.log (c₂ / c₁) by
          rw [collidingCenter_def]; field_simp,
        Real.exp_log (div_pos_of_neg_of_neg hc₂ hc₁)]
    rw [← hsq, Real.sqrt_sq (Real.exp_pos _).le]
  have hsqrt_div : Real.sqrt (c₂ / c₁) = Real.sqrt (-c₂) / Real.sqrt (-c₁) := by
    rw [show c₂ / c₁ = (-c₂) / (-c₁) by field_simp [hc₁.ne], Real.sqrt_div hnc₂.le]
  have hsqrt_prod : Real.sqrt (c₁ * c₂) = Real.sqrt (-c₁) * Real.sqrt (-c₂) := by
    rw [show c₁ * c₂ = (-c₁) * (-c₂) by ring, Real.sqrt_mul hnc₁.le]
  have hs1_ne : Real.sqrt (-c₁) ≠ 0 := (Real.sqrt_pos.mpr hnc₁).ne'
  have hs2_ne : Real.sqrt (-c₂) ≠ 0 := (Real.sqrt_pos.mpr hnc₂).ne'
  have hc1_term : c₁ * Real.exp (k * collidingCenter k c₁ c₂) = -Real.sqrt (c₁ * c₂) := by
    rw [hexp_eq, hsqrt_div, hsqrt_prod]
    calc c₁ * (Real.sqrt (-c₂) / Real.sqrt (-c₁))
        = (-(Real.sqrt (-c₁) ^ 2)) * (Real.sqrt (-c₂) / Real.sqrt (-c₁)) := by
          rw [Real.sq_sqrt hnc₁.le, neg_neg]
      _ = -(Real.sqrt (-c₁) * Real.sqrt (-c₂)) := by field_simp
  have hc2_term : c₂ * Real.exp (-(k * collidingCenter k c₁ c₂)) = -Real.sqrt (c₁ * c₂) := by
    rw [Real.exp_neg, hexp_eq, hsqrt_div, hsqrt_prod, inv_div]
    calc c₂ * (Real.sqrt (-c₁) / Real.sqrt (-c₂))
        = (-(Real.sqrt (-c₂) ^ 2)) * (Real.sqrt (-c₁) / Real.sqrt (-c₂)) := by
          rw [Real.sq_sqrt hnc₂.le, neg_neg]
      _ = -(Real.sqrt (-c₁) * Real.sqrt (-c₂)) := by field_simp
  rw [helmholtzExp_def, Real.cosh_eq, mul_add, Real.exp_add,
    show -k * (collidingCenter k c₁ c₂ + s) = -(k * collidingCenter k c₁ c₂) + -(k * s) by ring,
    Real.exp_add, ← mul_assoc, hc1_term, ← mul_assoc, hc2_term]
  ring

/-- Peak value of `helmholtzExp c₁ c₂ k` at `collidingCenter k c₁ c₂`. -/
theorem helmholtzExp_collidingCenter {k c₁ c₂ : ℝ} (hk : k ≠ 0) (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) :
    helmholtzExp c₁ c₂ k (collidingCenter k c₁ c₂) = -2 * Real.sqrt (c₁ * c₂) ∧
    -2 * Real.sqrt (c₁ * c₂) < 0 := by
  have h := helmholtzExp_colliding_shift hk hc₁ hc₂ 0
  simp only [add_zero, mul_zero, Real.cosh_zero, mul_one] at h
  have := Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hc₁ hc₂)
  exact ⟨h, by linarith⟩

/-- `collidingCenter k c₁ c₂` is the global maximum of `helmholtzExp c₁ c₂ k` on `ℝ`. -/
theorem helmholtzExp_le_collidingCenter {k c₁ c₂ : ℝ} (hk : k ≠ 0) (hc₁ : c₁ < 0)
    (hc₂ : c₂ < 0) (x : ℝ) :
    helmholtzExp c₁ c₂ k x ≤ -2 * Real.sqrt (c₁ * c₂) := by
  have hshift := helmholtzExp_colliding_shift hk hc₁ hc₂ (x - collidingCenter k c₁ c₂)
  rw [add_sub_cancel] at hshift; rw [hshift]
  have := Real.one_le_cosh (k * (x - collidingCenter k c₁ c₂))
  have := Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hc₁ hc₂)
  nlinarith

/-- Critical time `t_smooth` at which the colliding wave drops completely below `u_l` and becomes
globally smooth. -/
def collidingSmoothTime (a b k c₁ c₂ : ℝ) : ℝ :=
  (1 / (k ^ 2 * quadD a b 0)) *
    Real.log (-quadPhi a b (shockLeft a b) / (2 * Real.sqrt (c₁ * c₂)))

theorem collidingSmoothTime_def (a b k c₁ c₂ : ℝ) :
    collidingSmoothTime a b k c₁ c₂ =
      (1 / (k ^ 2 * quadD a b 0)) *
        Real.log (-quadPhi a b (shockLeft a b) / (2 * Real.sqrt (c₁ * c₂))) := by rfl

/-- Extinction time `t_ext` after which the colliding wave is strictly negative everywhere. -/
def collidingExtinctTime (a b k c₁ c₂ : ℝ) : ℝ :=
  (1 / (k ^ 2 * quadD a b 0)) *
    Real.log (-quadPhi a b 0 / (2 * Real.sqrt (c₁ * c₂)))

theorem collidingExtinctTime_def (a b k c₁ c₂ : ℝ) :
    collidingExtinctTime a b k c₁ c₂ =
      (1 / (k ^ 2 * quadD a b 0)) *
        Real.log (-quadPhi a b 0 / (2 * Real.sqrt (c₁ * c₂))) := by rfl

/-- The smoothing time strictly precedes the extinction time: `t_smooth < t_ext`. -/
theorem collidingSmoothTime_lt_collidingExtinctTime {a b k c₁ c₂ : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : k ≠ 0)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) :
    collidingSmoothTime a b k c₁ c₂ < collidingExtinctTime a b k c₁ c₂ := by
  have hden : 0 < 2 * Real.sqrt (c₁ * c₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hc₁ hc₂))
  rw [collidingSmoothTime_def, collidingExtinctTime_def]
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos (neg_pos.mpr (quadPhi_shockLeft_neg_of_lt_one hab hur)) hden)
      (div_lt_div_of_pos_right (neg_lt_neg (quadPhi_zero_lt_shockLeft hab hul)) hden))
    (one_div_pos.mpr (symmRate_pos ha hab hk))

private theorem colliding_peak_lt_of_gt {A y c₁ c₂ t : ℝ} (hA : 0 < A) (hy : y < 0)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (ht : (1 / A) * Real.log (-y / (2 * Real.sqrt (c₁ * c₂))) < t) :
    Real.exp (A * t) * (-2 * Real.sqrt (c₁ * c₂)) < y := by
  have hden : 0 < 2 * Real.sqrt (c₁ * c₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hc₁ hc₂))
  have hAt : Real.log (-y / (2 * Real.sqrt (c₁ * c₂))) < A * t := by
    have h1 := mul_lt_mul_of_pos_left ht hA
    rwa [← mul_assoc, mul_one_div_cancel hA.ne', one_mul] at h1
  have hmul := mul_lt_mul_of_pos_right
    (Real.exp_log (div_pos (neg_pos.mpr hy) hden) ▸ Real.exp_strictMono hAt) hden
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

private theorem colliding_peak_gt_of_lt {A y c₁ c₂ t : ℝ} (hA : 0 < A) (hy : y < 0)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (ht : t < (1 / A) * Real.log (-y / (2 * Real.sqrt (c₁ * c₂)))) :
    y < Real.exp (A * t) * (-2 * Real.sqrt (c₁ * c₂)) := by
  have hden : 0 < 2 * Real.sqrt (c₁ * c₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hc₁ hc₂))
  have hAt : A * t < Real.log (-y / (2 * Real.sqrt (c₁ * c₂))) := by
    have h1 := mul_lt_mul_of_pos_left ht hA
    rwa [← mul_assoc, mul_one_div_cancel hA.ne', one_mul] at h1
  have hmul := mul_lt_mul_of_pos_right
    (Real.exp_log (div_pos (neg_pos.mpr hy) hden) ▸ Real.exp_strictMono hAt) hden
  rw [div_mul_cancel₀ _ hden.ne'] at hmul; linarith

/-- **Smooth sub-critical window for colliding waves**: for `t ∈ (t_smooth, t_ext)`, the Kirchhoff
flux stays strictly below `Φ(u_l)` everywhere, so the colliding wave lies strictly below `u_l`
(avoiding negative diffusivity), is `C^∞` smooth on all of `ℝ`, and remains strictly positive at
`collidingCenter k c₁ c₂`. -/
theorem colliding_smooth_regime {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : k ≠ 0)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0)
    (ht : t ∈ Ioo (collidingSmoothTime a b k c₁ c₂) (collidingExtinctTime a b k c₁ c₂)) :
    (∀ x : ℝ, Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x <
      quadPhi a b (shockLeft a b)) ∧
    (∀ x : ℝ, symmSolution a b k c₁ c₂ x t < shockLeft a b) ∧
    ContDiff ℝ ∞ (fun x ↦ symmSolution a b k c₁ c₂ x t) ∧
    0 < symmSolution a b k c₁ c₂ (collidingCenter k c₁ c₂) t := by
  have hA_pos := symmRate_pos ha hab hk
  have hpeak_lt := colliding_peak_lt_of_gt hA_pos (quadPhi_shockLeft_neg_of_lt_one hab hur)
    hc₁ hc₂ ht.1
  have hflux_lt : ∀ x : ℝ, Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x <
      quadPhi a b (shockLeft a b) := fun x ↦
    (mul_le_mul_of_nonneg_left (helmholtzExp_le_collidingCenter hk hc₁ hc₂ x)
      (Real.exp_pos (k ^ 2 * quadD a b 0 * t)).le).trans_lt hpeak_lt
  have hpeak_gt : quadPhi a b 0 <
      Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k (collidingCenter k c₁ c₂) := by
    rw [(helmholtzExp_collidingCenter hk hc₁ hc₂).1]
    exact colliding_peak_gt_of_lt hA_pos (quadPhi_zero_neg_of_shock_bounds hab hul hur) hc₁ hc₂ ht.2
  refine ⟨hflux_lt, fun x ↦ ?_,
    contDiff_iff_contDiffAt.mpr fun x ↦ contDiffAt_symmSolution_x hab (hflux_lt x).ne, ?_⟩
  · rw [symmSolution_of_lt_shock (hflux_lt x),
      ← lowerBranchInv_quadPhi hab (shockLeft_lt_left hab).le]
    exact strictMonoOn_lowerBranchInv hab
      ((hflux_lt x).trans (quadPhi_shockLeft_lt_left hab)).le
      (quadPhi_shockLeft_lt_left hab).le (hflux_lt x)
  · rw [symmSolution_of_lt_shock (hflux_lt _)]
    calc (0 : ℝ) = lowerBranchInv a b (quadPhi a b 0) := (lowerBranchInv_quadPhi hab ha.le).symm
      _ < lowerBranchInv a b (Real.exp (k ^ 2 * quadD a b 0 * t) *
            helmholtzExp c₁ c₂ k (collidingCenter k c₁ c₂)) :=
          strictMonoOn_lowerBranchInv hab
            ((quadPhi_zero_lt_shockLeft hab hul).trans (quadPhi_shockLeft_lt_left hab)).le
            ((hflux_lt _).trans (quadPhi_shockLeft_lt_left hab)).le hpeak_gt

/-- **Finite-time extinction of colliding waves**: for all `t > t_ext`, `symmSolution` is strictly
negative everywhere on `ℝ`, so the non-negative density profile vanishes identically. -/
theorem colliding_extinct_regime {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : k ≠ 0)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (ht : collidingExtinctTime a b k c₁ c₂ < t) :
    ∀ x : ℝ, symmSolution a b k c₁ c₂ x t < 0 := by
  have hpeak_lt := colliding_peak_lt_of_gt (symmRate_pos ha hab hk)
    (quadPhi_zero_neg_of_shock_bounds hab hul hur) hc₁ hc₂ ht
  have hPhi0_lt_ul := quadPhi_zero_lt_shockLeft hab hul
  have hPhi0_lt_a := hPhi0_lt_ul.trans (quadPhi_shockLeft_lt_left hab)
  intro x
  have hflux_lt0 : Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x < quadPhi a b 0 :=
    (mul_le_mul_of_nonneg_left (helmholtzExp_le_collidingCenter hk hc₁ hc₂ x)
      (Real.exp_pos (k ^ 2 * quadD a b 0 * t)).le).trans_lt hpeak_lt
  rw [symmSolution_of_lt_shock (hflux_lt0.trans hPhi0_lt_ul)]
  calc lowerBranchInv a b (Real.exp (k ^ 2 * quadD a b 0 * t) * helmholtzExp c₁ c₂ k x)
      < lowerBranchInv a b (quadPhi a b 0) :=
        strictMonoOn_lowerBranchInv hab (hflux_lt0.trans hPhi0_lt_a).le hPhi0_lt_a.le hflux_lt0
    _ = 0 := lowerBranchInv_quadPhi hab ha.le

/-- Half-width `δ(t)` separating the two symmetric colliding sharp-front boundaries from
`collidingCenter k c₁ c₂` for `t < collidingExtinctTime a b k c₁ c₂`. -/
def collidingHalfWidth (a b k c₁ c₂ t : ℝ) : ℝ :=
  let r := Real.exp (k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - t))
  (1 / k) * Real.log (r + Real.sqrt (r ^ 2 - 1))

theorem collidingHalfWidth_def (a b k c₁ c₂ t : ℝ) :
    collidingHalfWidth a b k c₁ c₂ t =
      let r := Real.exp (k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - t))
      (1 / k) * Real.log (r + Real.sqrt (r ^ 2 - 1)) := by rfl

/-- Left moving sharp-front boundary `L_-(t) = x₀ - δ(t)` of the colliding wave solution. -/
def collidingLeftBoundary (a b k c₁ c₂ t : ℝ) : ℝ :=
  collidingCenter k c₁ c₂ - collidingHalfWidth a b k c₁ c₂ t

theorem collidingLeftBoundary_def (a b k c₁ c₂ t : ℝ) :
    collidingLeftBoundary a b k c₁ c₂ t =
      collidingCenter k c₁ c₂ - collidingHalfWidth a b k c₁ c₂ t := by rfl

/-- Right moving sharp-front boundary `L_+(t) = x₀ + δ(t)` of the colliding wave solution. -/
def collidingRightBoundary (a b k c₁ c₂ t : ℝ) : ℝ :=
  collidingCenter k c₁ c₂ + collidingHalfWidth a b k c₁ c₂ t

theorem collidingRightBoundary_def (a b k c₁ c₂ t : ℝ) :
    collidingRightBoundary a b k c₁ c₂ t =
      collidingCenter k c₁ c₂ + collidingHalfWidth a b k c₁ c₂ t := by rfl

private theorem collidingRatio_gt_one {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b) (hk : k ≠ 0)
    (ht : t < collidingExtinctTime a b k c₁ c₂) :
    1 < Real.exp (k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - t)) := by
  rw [← Real.exp_zero]
  exact Real.exp_strictMono (mul_pos (symmRate_pos ha hab hk) (sub_pos.mpr ht))

private theorem cosh_log_add_sqrt {r : ℝ} (hr : 1 ≤ r) :
    Real.cosh (Real.log (r + Real.sqrt (r ^ 2 - 1))) = r := by
  have hsq : Real.sqrt (r ^ 2 - 1) ^ 2 = r ^ 2 - 1 := Real.sq_sqrt (by nlinarith)
  have hw_pos : 0 < r + Real.sqrt (r ^ 2 - 1) := by have := Real.sqrt_nonneg (r ^ 2 - 1); linarith
  have hinv : (r + Real.sqrt (r ^ 2 - 1))⁻¹ = r - Real.sqrt (r ^ 2 - 1) :=
    inv_eq_of_mul_eq_one_right (by linear_combination -hsq)
  rw [Real.cosh_eq, Real.exp_neg, Real.exp_log hw_pos, hinv]; ring

private theorem symmFlux_colliding_boundaries {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (ht : t < collidingExtinctTime a b k c₁ c₂) :
    Real.exp (k ^ 2 * quadD a b 0 * t) *
        helmholtzExp c₁ c₂ k (collidingLeftBoundary a b k c₁ c₂ t) = quadPhi a b 0 ∧
    Real.exp (k ^ 2 * quadD a b 0 * t) *
        helmholtzExp c₁ c₂ k (collidingRightBoundary a b k c₁ c₂ t) = quadPhi a b 0 := by
  have hA_pos := symmRate_pos ha hab hk.ne'
  have hden_pos : 0 < 2 * Real.sqrt (c₁ * c₂) :=
    mul_pos (by norm_num) (Real.sqrt_pos.mpr (mul_pos_of_neg_of_neg hc₁ hc₂))
  set r := Real.exp (k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - t))
  have hr_gt : 1 < r := collidingRatio_gt_one ha hab hk.ne' ht
  have hexp_r : Real.exp (k ^ 2 * quadD a b 0 * t) * r =
      -quadPhi a b 0 / (2 * Real.sqrt (c₁ * c₂)) := by
    dsimp only [r]
    rw [← Real.exp_add,
      show k ^ 2 * quadD a b 0 * t +
        k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - t) =
        k ^ 2 * quadD a b 0 * collidingExtinctTime a b k c₁ c₂ by ring,
      collidingExtinctTime_def, ← mul_assoc, mul_one_div_cancel hA_pos.ne', one_mul,
      Real.exp_log (div_pos (neg_pos.mpr (quadPhi_zero_neg_of_shock_bounds hab hul hur)) hden_pos)]
  have hcosh_d : Real.cosh (k * collidingHalfWidth a b k c₁ c₂ t) = r := by
    rw [show k * collidingHalfWidth a b k c₁ c₂ t = Real.log (r + Real.sqrt (r ^ 2 - 1)) by
      rw [collidingHalfWidth_def]; dsimp only [r]; have := hk.ne'; field_simp]
    exact cosh_log_add_sqrt hr_gt.le
  have hmain : Real.exp (k ^ 2 * quadD a b 0 * t) * (-2 * Real.sqrt (c₁ * c₂) * r) =
      quadPhi a b 0 := by
    calc Real.exp (k ^ 2 * quadD a b 0 * t) * (-2 * Real.sqrt (c₁ * c₂) * r)
        = -(Real.exp (k ^ 2 * quadD a b 0 * t) * r) * (2 * Real.sqrt (c₁ * c₂)) := by ring
      _ = quadPhi a b 0 := by
          rw [hexp_r, neg_div, neg_neg, div_mul_cancel₀ _ hden_pos.ne']
  exact ⟨by rw [collidingLeftBoundary_def, sub_eq_add_neg,
      helmholtzExp_colliding_shift hk.ne' hc₁ hc₂, mul_neg, Real.cosh_neg, hcosh_d]; exact hmain,
    by rw [collidingRightBoundary_def,
      helmholtzExp_colliding_shift hk.ne' hc₁ hc₂, hcosh_d]; exact hmain⟩

/-- Before extinction (`t < t_ext`), the two colliding sharp-front boundaries strictly bracket
`collidingCenter k c₁ c₂` and `symmSolution` vanishes on both. -/
theorem colliding_boundaries_ordering_and_zero {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (ht : t < collidingExtinctTime a b k c₁ c₂) :
    collidingLeftBoundary a b k c₁ c₂ t < collidingCenter k c₁ c₂ ∧
    collidingCenter k c₁ c₂ < collidingRightBoundary a b k c₁ c₂ t ∧
    symmSolution a b k c₁ c₂ (collidingLeftBoundary a b k c₁ c₂ t) t = 0 ∧
    symmSolution a b k c₁ c₂ (collidingRightBoundary a b k c₁ c₂ t) t = 0 := by
  have hr_gt := collidingRatio_gt_one ha hab hk.ne' ht
  have hhw_pos : 0 < collidingHalfWidth a b k c₁ c₂ t := by
    rw [collidingHalfWidth_def]; dsimp only
    have := Real.sqrt_nonneg
      (Real.exp (k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - t)) ^ 2 - 1)
    exact mul_pos (one_div_pos.mpr hk) (Real.log_pos (by linarith))
  obtain ⟨hfl, hfr⟩ := symmFlux_colliding_boundaries ha hab hul hur hk hc₁ hc₂ ht
  have hPhi0_lt_ul := quadPhi_zero_lt_shockLeft hab hul
  exact ⟨by rw [collidingLeftBoundary_def]; linarith,
    by rw [collidingRightBoundary_def]; linarith,
    by rw [symmSolution_def, hfl, shockBranchInv_of_lt hPhi0_lt_ul,
        lowerBranchInv_quadPhi hab ha.le],
    by rw [symmSolution_def, hfr, shockBranchInv_of_lt hPhi0_lt_ul,
        lowerBranchInv_quadPhi hab ha.le]⟩

private theorem hasDerivAt_collidingHalfWidth {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b)
    (hk : 0 < k) (ht : t < collidingExtinctTime a b k c₁ c₂) :
    let r := Real.exp (k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - t))
    HasDerivAt (collidingHalfWidth a b k c₁ c₂)
      (-(k * quadD a b 0 * r) / Real.sqrt (r ^ 2 - 1)) t ∧
    -(k * quadD a b 0 * r) / Real.sqrt (r ^ 2 - 1) < 0 := by
  intro r
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha (ha.trans hab)
  have hr_gt : 1 < r := collidingRatio_gt_one ha hab hk.ne' ht
  have hr2_pos : 0 < r ^ 2 - 1 := by nlinarith
  have hsqrt_pos : 0 < Real.sqrt (r ^ 2 - 1) := Real.sqrt_pos.mpr hr2_pos
  have hw_pos : 0 < r + Real.sqrt (r ^ 2 - 1) := by linarith
  have hsqrt_u : HasDerivAt Real.sqrt (2 * Real.sqrt (r ^ 2 - 1))⁻¹ (r ^ 2 - 1) := by
    refine HasDerivAt.of_local_left_inverse Real.continuous_sqrt.continuousAt
      ((hasDerivAt_pow 2 (Real.sqrt (r ^ 2 - 1))).congr_deriv (by ring))
      (mul_ne_zero (by norm_num) hsqrt_pos.ne') ?_
    filter_upwards [Ioi_mem_nhds hr2_pos] with z hz
    exact Real.sq_sqrt hz.le
  have hsqrt_deriv : HasDerivAt (fun w : ℝ ↦ Real.sqrt (w ^ 2 - 1))
      ((2 * Real.sqrt (r ^ 2 - 1))⁻¹ * (2 * r)) r :=
    hsqrt_u.comp r (by simpa using (hasDerivAt_pow 2 r).sub_const 1)
  have hlog_deriv : HasDerivAt (fun w : ℝ ↦ Real.log (w + Real.sqrt (w ^ 2 - 1)))
      (1 / Real.sqrt (r ^ 2 - 1)) r := by
    refine (((hasDerivAt_id r).add hsqrt_deriv).log hw_pos.ne').congr_deriv ?_
    simp only [Pi.add_apply, id_eq]
    have hsqrt_ne := hsqrt_pos.ne'; have hw_ne := hw_pos.ne'; field_simp; ring
  have hr_deriv : HasDerivAt
      (fun τ ↦ Real.exp (k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - τ)))
      (-(k ^ 2 * quadD a b 0) * r) t := by
    have hlin : HasDerivAt
        (fun τ ↦ k ^ 2 * quadD a b 0 * (collidingExtinctTime a b k c₁ c₂ - τ))
        (-(k ^ 2 * quadD a b 0)) t :=
      (((hasDerivAt_id t).const_sub _).const_mul _).congr_deriv (by ring)
    exact ((Real.hasDerivAt_exp _).comp t hlin).congr_deriv (by dsimp only [r]; ring)
  have hcomp : HasDerivAt (collidingHalfWidth a b k c₁ c₂)
      ((1 / k) * (1 / Real.sqrt (r ^ 2 - 1) * (-(k ^ 2 * quadD a b 0) * r))) t :=
    ((hlog_deriv.comp t hr_deriv).const_mul (1 / k)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun τ ↦ by rw [collidingHalfWidth_def]; rfl)
  exact ⟨hcomp.congr_deriv (by have := hk.ne'; have := hsqrt_pos.ne'; field_simp),
    div_neg_of_neg_of_pos (by nlinarith [mul_pos hk hD0_pos]) hsqrt_pos⟩

/-- Before extinction (`t < t_ext`), the left colliding sharp-front boundary moves rightward
(`L_-'(t) > 0`) toward `collidingCenter` and satisfies the Stefan-like boundary condition. -/
theorem colliding_left_stefan_condition {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (ht : t < collidingExtinctTime a b k c₁ c₂) :
    ∃ L' > 0,
      HasDerivAt (collidingLeftBoundary a b k c₁ c₂) L' t ∧
      symmSolution a b k c₁ c₂ (collidingLeftBoundary a b k c₁ c₂ t) t = 0 ∧
      HasDerivAt (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t)
        ((-k ^ 2) * quadPhi a b 0 / L') (collidingLeftBoundary a b k c₁ c₂ t) := by
  obtain ⟨hd, hd_neg⟩ := hasDerivAt_collidingHalfWidth ha hab hk ht
  have hL := (hd.const_sub (collidingCenter k c₁ c₂)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (collidingLeftBoundary_def a b k c₁ c₂ τ).symm)
  have hL'_pos := neg_pos.mpr hd_neg
  have hbdry : ∀ᶠ τ in 𝓝 t,
      Real.exp (k ^ 2 * quadD a b 0 * τ) *
        helmholtzExp c₁ c₂ k (collidingLeftBoundary a b k c₁ c₂ τ) = quadPhi a b 0 := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    exact (symmFlux_colliding_boundaries ha hab hul hur hk hc₁ hc₂ hτ).1
  obtain ⟨hu0, hux⟩ := stefan_like_boundary_condition ha hab hul hL hL'_pos.ne' hbdry
  exact ⟨_, hL'_pos, hL, hu0, hux⟩

/-- Before extinction (`t < t_ext`), the right colliding sharp-front boundary moves leftward
(`L_+'(t) < 0`) toward `collidingCenter` and satisfies the Stefan-like boundary condition. -/
theorem colliding_right_stefan_condition {a b k c₁ c₂ t : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) (ht : t < collidingExtinctTime a b k c₁ c₂) :
    ∃ L' < 0,
      HasDerivAt (collidingRightBoundary a b k c₁ c₂) L' t ∧
      symmSolution a b k c₁ c₂ (collidingRightBoundary a b k c₁ c₂ t) t = 0 ∧
      HasDerivAt (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t)
        ((-k ^ 2) * quadPhi a b 0 / L') (collidingRightBoundary a b k c₁ c₂ t) := by
  obtain ⟨hd, hd_neg⟩ := hasDerivAt_collidingHalfWidth ha hab hk ht
  have hL := (hd.const_add (collidingCenter k c₁ c₂)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun τ ↦ (collidingRightBoundary_def a b k c₁ c₂ τ).symm)
  have hbdry : ∀ᶠ τ in 𝓝 t,
      Real.exp (k ^ 2 * quadD a b 0 * τ) *
        helmholtzExp c₁ c₂ k (collidingRightBoundary a b k c₁ c₂ τ) = quadPhi a b 0 := by
    filter_upwards [Iio_mem_nhds ht] with τ hτ
    exact (symmFlux_colliding_boundaries ha hab hul hur hk hc₁ hc₂ hτ).2
  obtain ⟨hu0, hux⟩ := stefan_like_boundary_condition ha hab hul hL hd_neg.ne hbdry
  exact ⟨_, hd_neg, hL, hu0, hux⟩

/-- For the receding time-dependent solution (`c₁ < 0`, `c₂ = -c₁`), as `t → +∞` the boundary
velocity `L'(t) → 0` while the boundary flux `-D(0) u_x(L(t), t) → +∞` (Figure 5). -/
theorem tendsto_receding_speed_and_flux_atTop {a b k c₁ : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k) (hc₁ : c₁ < 0) :
    Tendsto (deriv (recedingBoundary a b k c₁)) atTop (𝓝 0) ∧
    Tendsto (fun t ↦ -quadD a b 0 *
      deriv (fun ξ ↦ symmSolution a b k c₁ (-c₁) ξ t) (recedingBoundary a b k c₁ t))
      atTop atTop := by
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha (ha.trans hab)
  have hPhi0_neg : quadPhi a b 0 < 0 := quadPhi_zero_neg_of_shock_bounds hab hul hur
  let w : ℝ → ℝ := fun t ↦ quadPhi a b 0 / (2 * c₁) * Real.exp (-(k ^ 2 * quadD a b 0) * t)
  have hw_pos : ∀ t, 0 < w t := fun t ↦
    mul_pos (div_pos_of_neg_of_neg hPhi0_neg (by linarith)) (Real.exp_pos _)
  have hlin : Tendsto (fun t : ℝ ↦ -(k ^ 2 * quadD a b 0) * t) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop (symmRate_pos ha hab hk.ne'))).congr
      fun t ↦ by simp only [Function.comp_apply, id_eq]; ring
  have hw_tend : Tendsto w atTop (𝓝 0) := by
    simpa [w, mul_zero] using
      (Real.tendsto_exp_atBot.comp hlin).const_mul (quadPhi a b 0 / (2 * c₁))
  have hL'_eq : deriv (recedingBoundary a b k c₁) =
      fun t ↦ -(k * quadD a b 0 * w t) / Real.sqrt (1 + w t ^ 2) := by
    ext t; exact (hasDerivAt_recedingBoundary ha hab hul hur hk hc₁ t).1.deriv
  have hL'_tend : Tendsto (deriv (recedingBoundary a b k c₁)) atTop (𝓝 0) := by
    rw [hL'_eq]
    have hnum : Tendsto (fun t ↦ -(k * quadD a b 0 * w t)) atTop (𝓝 0) := by
      simpa [mul_zero, neg_zero] using (hw_tend.const_mul (k * quadD a b 0)).neg
    have hden : Tendsto (fun t ↦ Real.sqrt (1 + w t ^ 2)) atTop (𝓝 1) := by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), add_zero, Real.sqrt_one] using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (hw_tend.pow 2)).sqrt
    have hd := hnum.div hden one_ne_zero
    rw [zero_div] at hd
    exact hd
  have hflux_eq : (fun t ↦ -quadD a b 0 *
        deriv (fun ξ ↦ symmSolution a b k c₁ (-c₁) ξ t) (recedingBoundary a b k c₁ t)) =
      fun t ↦ (-k * quadPhi a b 0) * Real.sqrt (1 + w t ^ 2) / w t := by
    ext t
    obtain ⟨L', hL'_neg, hL_d, _, hux⟩ := receding_stefan_condition ha hab hul hur hk hc₁ t
    have hL'_d : L' = -(k * quadD a b 0 * w t) / Real.sqrt (1 + w t ^ 2) :=
      hL_d.unique (hasDerivAt_recedingBoundary ha hab hul hur hk hc₁ t).1
    rw [hux.deriv, hL'_d]
    have hk_ne : k ≠ 0 := hk.ne'
    have hD0_ne : quadD a b 0 ≠ 0 := hD0_pos.ne'
    have hw_ne : w t ≠ 0 := (hw_pos t).ne'
    have hsq_ne : Real.sqrt (1 + w t ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp
  refine ⟨hL'_tend, ?_⟩
  rw [hflux_eq, tendsto_atTop]
  intro M
  set C : ℝ := -k * quadPhi a b 0
  have hC_pos : 0 < C := mul_pos_of_neg_of_neg (neg_lt_zero.mpr hk) hPhi0_neg
  set M₀ : ℝ := max M 1
  have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  filter_upwards [hw_tend.eventually (gt_mem_nhds (div_pos hC_pos hM₀_pos))] with t hwt
  have hsqrt_ge : 1 ≤ Real.sqrt (1 + w t ^ 2) := by
    simpa using Real.sqrt_le_sqrt (by linarith [sq_nonneg (w t)] : (1 : ℝ) ≤ 1 + w t ^ 2)
  have hdiv_gt : M₀ < C / w t := (lt_div_iff₀ (hw_pos t)).mpr <| by
    have := (lt_div_iff₀ hM₀_pos).mp hwt
    nlinarith
  have hmul : C / w t ≤ C * Real.sqrt (1 + w t ^ 2) / w t := by
    rw [div_le_div_iff_of_pos_right (hw_pos t)]
    exact le_mul_of_one_le_right hC_pos.le hsqrt_ge
  exact (le_max_left M 1).trans (hdiv_gt.le.trans hmul)

/-- For the colliding wave solution (`c₁ < 0`, `c₂ < 0`), as `t → t_ext⁻` the two sharp-front
boundaries move infinitely fast (`L_-'(t) → +∞`, `L_+'(t) → -∞`) while the boundary flux at
both fronts vanishes (`-D(0) u_x(L_±(t), t) → 0`, Figure 5). -/
theorem tendsto_colliding_speed_and_flux {a b k c₁ c₂ : ℝ} (ha : 0 < a) (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) (hk : 0 < k)
    (hc₁ : c₁ < 0) (hc₂ : c₂ < 0) :
    let t_ext := collidingExtinctTime a b k c₁ c₂
    Tendsto (deriv (collidingLeftBoundary a b k c₁ c₂)) (𝓝[<] t_ext) atTop ∧
    Tendsto (deriv (collidingRightBoundary a b k c₁ c₂)) (𝓝[<] t_ext) atBot ∧
    Tendsto (fun t ↦ -quadD a b 0 *
      deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) (collidingLeftBoundary a b k c₁ c₂ t))
      (𝓝[<] t_ext) (𝓝 0) ∧
    Tendsto (fun t ↦ -quadD a b 0 *
      deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) (collidingRightBoundary a b k c₁ c₂ t))
      (𝓝[<] t_ext) (𝓝 0) := by
  intro t_ext
  have hD0_pos : 0 < quadD a b 0 := by rw [quadD_zero]; exact mul_pos ha (ha.trans hab)
  let r : ℝ → ℝ := fun t ↦ Real.exp (k ^ 2 * quadD a b 0 * (t_ext - t))
  have hr_tend : Tendsto r (𝓝[<] t_ext) (𝓝 1) := by
    have hsub : Tendsto (fun t ↦ k ^ 2 * quadD a b 0 * (t_ext - t)) (𝓝[<] t_ext) (𝓝 0) := by
      have h0 : Tendsto (fun t : ℝ ↦ t_ext - t) (𝓝 t_ext) (𝓝 0) := by
        simpa only [id_eq, sub_self] using
          (tendsto_const_nhds (x := t_ext)).sub (tendsto_id : Tendsto id (𝓝 t_ext) (𝓝 t_ext))
      simpa only [mul_zero] using
        (h0.mono_left nhdsWithin_le_nhds).const_mul (k ^ 2 * quadD a b 0)
    simpa only [r, Function.comp_def, Real.exp_zero] using
      Real.continuous_exp.continuousAt.tendsto.comp hsub
  have hsqrt_tend : Tendsto (fun t ↦ Real.sqrt (r t ^ 2 - 1)) (𝓝[<] t_ext) (𝓝 0) := by
    simpa only [one_pow, sub_self, Real.sqrt_zero] using ((hr_tend.pow 2).sub_const 1).sqrt
  have hl_ev : deriv (collidingLeftBoundary a b k c₁ c₂) =ᶠ[𝓝[<] t_ext]
      fun t ↦ k * quadD a b 0 * r t / Real.sqrt (r t ^ 2 - 1) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨hd, _⟩ := hasDerivAt_collidingHalfWidth ha hab hk ht
    have hd_sub : HasDerivAt (collidingLeftBoundary a b k c₁ c₂)
        (-(-(k * quadD a b 0 * r t) / Real.sqrt (r t ^ 2 - 1))) t :=
      (hd.const_sub (collidingCenter k c₁ c₂)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ collidingLeftBoundary_def a b k c₁ c₂ τ)
    rw [hd_sub.deriv]; ring
  have hr_ev : deriv (collidingRightBoundary a b k c₁ c₂) =ᶠ[𝓝[<] t_ext]
      fun t ↦ -(k * quadD a b 0 * r t / Real.sqrt (r t ^ 2 - 1)) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨hd, _⟩ := hasDerivAt_collidingHalfWidth ha hab hk ht
    have hd_add : HasDerivAt (collidingRightBoundary a b k c₁ c₂)
        (-(k * quadD a b 0 * r t) / Real.sqrt (r t ^ 2 - 1)) t :=
      (hd.const_add (collidingCenter k c₁ c₂)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ collidingRightBoundary_def a b k c₁ c₂ τ)
    rw [hd_add.deriv]; ring
  have hfluxL_ev : (fun t ↦ -quadD a b 0 *
        deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) (collidingLeftBoundary a b k c₁ c₂ t)) =ᶠ[
        𝓝[<] t_ext]
      fun t ↦ k * quadPhi a b 0 * Real.sqrt (r t ^ 2 - 1) / r t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨L', _, hL_d, _, hux⟩ := colliding_left_stefan_condition ha hab hul hur hk hc₁ hc₂ ht
    obtain ⟨hd, _⟩ := hasDerivAt_collidingHalfWidth ha hab hk ht
    have hd_sub : HasDerivAt (collidingLeftBoundary a b k c₁ c₂)
        (-(-(k * quadD a b 0 * r t) / Real.sqrt (r t ^ 2 - 1))) t :=
      (hd.const_sub (collidingCenter k c₁ c₂)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ collidingLeftBoundary_def a b k c₁ c₂ τ)
    have hL_eq : L' = k * quadD a b 0 * r t / Real.sqrt (r t ^ 2 - 1) := by
      rw [hL_d.unique hd_sub]; ring
    rw [hux.deriv, hL_eq]
    have hk_ne : k ≠ 0 := hk.ne'
    have hD0_ne : quadD a b 0 ≠ 0 := hD0_pos.ne'
    have hr_gt : 1 < r t := collidingRatio_gt_one ha hab hk.ne' ht
    have hr_ne : r t ≠ 0 := (by linarith : 0 < r t).ne'
    have hsq_ne : Real.sqrt (r t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
    field_simp
  have hfluxR_ev : (fun t ↦ -quadD a b 0 *
        deriv (fun ξ ↦ symmSolution a b k c₁ c₂ ξ t) (collidingRightBoundary a b k c₁ c₂ t)) =ᶠ[
        𝓝[<] t_ext]
      fun t ↦ -(k * quadPhi a b 0 * Real.sqrt (r t ^ 2 - 1) / r t) := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    obtain ⟨L', _, hL_d, _, hux⟩ := colliding_right_stefan_condition ha hab hul hur hk hc₁ hc₂ ht
    obtain ⟨hd, _⟩ := hasDerivAt_collidingHalfWidth ha hab hk ht
    have hd_add : HasDerivAt (collidingRightBoundary a b k c₁ c₂)
        (-(k * quadD a b 0 * r t) / Real.sqrt (r t ^ 2 - 1)) t :=
      (hd.const_add (collidingCenter k c₁ c₂)).congr_of_eventuallyEq
        (Eventually.of_forall fun τ ↦ collidingRightBoundary_def a b k c₁ c₂ τ)
    have hL_eq : L' = -(k * quadD a b 0 * r t / Real.sqrt (r t ^ 2 - 1)) := by
      rw [hL_d.unique hd_add]; ring
    rw [hux.deriv, hL_eq]
    have hk_ne : k ≠ 0 := hk.ne'
    have hD0_ne : quadD a b 0 ≠ 0 := hD0_pos.ne'
    have hr_gt : 1 < r t := collidingRatio_gt_one ha hab hk.ne' ht
    have hr_ne : r t ≠ 0 := (by linarith : 0 < r t).ne'
    have hsq_ne : Real.sqrt (r t ^ 2 - 1) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
    field_simp
  have hspeedL : Tendsto (fun t ↦ k * quadD a b 0 * r t / Real.sqrt (r t ^ 2 - 1))
      (𝓝[<] t_ext) atTop := by
    rw [tendsto_atTop]
    intro M
    set M₀ : ℝ := max M 1
    have hM₀_pos : 0 < M₀ := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
    have hC_pos : 0 < k * quadD a b 0 := mul_pos hk hD0_pos
    filter_upwards [self_mem_nhdsWithin,
      hsqrt_tend.eventually (gt_mem_nhds (div_pos hC_pos hM₀_pos))] with t ht hsq_lt
    have hr_gt : 1 < r t := collidingRatio_gt_one ha hab hk.ne' ht
    have hsq_pos : 0 < Real.sqrt (r t ^ 2 - 1) := Real.sqrt_pos.mpr (by nlinarith)
    have hsq_mul : M₀ * Real.sqrt (r t ^ 2 - 1) < k * quadD a b 0 := by
      have h1 := (lt_div_iff₀ hM₀_pos).mp hsq_lt
      nlinarith
    have hdiv_gt : M₀ < k * quadD a b 0 / Real.sqrt (r t ^ 2 - 1) :=
      (lt_div_iff₀ hsq_pos).mpr hsq_mul
    have hmul : k * quadD a b 0 / Real.sqrt (r t ^ 2 - 1) ≤
        k * quadD a b 0 * r t / Real.sqrt (r t ^ 2 - 1) := by
      rw [div_le_div_iff_of_pos_right hsq_pos]
      exact le_mul_of_one_le_right hC_pos.le hr_gt.le
    exact (le_max_left M 1).trans (hdiv_gt.le.trans hmul)
  have hfluxL_tend : Tendsto (fun t ↦ k * quadPhi a b 0 * Real.sqrt (r t ^ 2 - 1) / r t)
      (𝓝[<] t_ext) (𝓝 0) := by
    have hfl := (hsqrt_tend.const_mul (k * quadPhi a b 0)).div hr_tend one_ne_zero
    rw [mul_zero, zero_div] at hfl
    exact hfl
  have hfluxR_tend : Tendsto (fun t ↦ -(k * quadPhi a b 0 * Real.sqrt (r t ^ 2 - 1) / r t))
      (𝓝[<] t_ext) (𝓝 0) := by
    have hfl_neg := hfluxL_tend.neg
    rw [neg_zero] at hfl_neg
    exact hfl_neg
  exact ⟨hspeedL.congr' hl_ev.symm,
    (tendsto_neg_atTop_atBot.comp hspeedL).congr' hr_ev.symm,
    hfluxL_tend.congr' hfluxL_ev.symm,
    hfluxR_tend.congr' hfluxR_ev.symm⟩

end Papers.arxiv_2309_00204
