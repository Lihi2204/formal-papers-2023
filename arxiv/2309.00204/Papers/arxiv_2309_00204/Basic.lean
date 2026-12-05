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

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Nonclassical Symmetry, Quadratic Diffusivity, and Shock Insertion

This module formalizes Sections 1, 2, and 2.1 of Miller, Tam, Marangell, Wechselberger, and
Bradshaw-Hajek, *Analytic shock-fronted solutions to a reaction--diffusion equation with negative
diffusivity* (`arXiv:2309.00204v1`).

## Main declarations

* `kirchhoffPhi`, `symmetryReaction`, `helmholtzExp`, `nonclassical_symmetry_pde`: the Kirchhoff
  transformation, special reaction relation, exponential Helmholtz solutions, and verification of
  the nonlinear reaction--diffusion PDE (Section 1).
* `quadD`, `quadDDeriv`, `quadPhi`, `quadR`: the quadratic diffusivity `D(u) = (u - a)(u - b)`,
  its derivative, the cubic flux potential `Φ(u)`, and the associated reaction term `R(u)`
  (Section 2).
* `forall_quadPhi_neg_Ico_iff`, `quadPhi_multivalued_three_roots`: negativity of `Φ` on `[0, 1)`
  iff `b < (a + 2) / 3`, and characterization of the three-branch multi-valued region
  `[(3a - b)/2, (3b - a)/2]`.
* `shockLeft`, `shockRight`, `shock_endpoints_unique`, `shockLeft_pos_iff`,
  `quadR_shockLeft_eq_shockRight`, `shock_derivatives_preserved`: the unique shock endpoints
  satisfying continuity of `Φ` and `Φ' = D`, positivity criterion `b < a (2 + √3)`, and
  preservation of `D`, `R`, `u_x`, and `u_t` across the shock (Section 2.1).
* `lowerBranchInv`, `upperBranchInv`, `shockBranchInv`: the smooth branch inverses of `quadPhi`
  on `(-∞, a]` and `[b, ∞)` and the single-valued shock-inserted inverse.

## Source correspondence

* `ShockFrontedSolutions_R1.tex` (`arXiv:2309.00204v1`):
  - Section 1 (`section:Introduction`): eqs. `equation:Reaction_diffusion`, `equation:Reaction`,
    `equation:Helmholtz`, `equation:Transformation`, `equation:Psi`.
  - Section 2 (`section:ExampleSolution`): eqs. `equation:Diffusion`, `equation:Implicit_solution`.
  - Section 2.1 (`section:Shock`): eqs. `eq:Phi`, `equation:Equal_diffusion_condition`,
    `ShockMinMax`.

## Formalization Notes

None in these sections.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ContDiff

namespace Papers.arxiv_2309_00204

/-! ### Section 1: Kirchhoff Transformation and Nonclassical Symmetry -/

/-- The Kirchhoff flux potential `Φ(u) = ∫_{u*}^{u} D(s) ds`. -/
def kirchhoffPhi (D : ℝ → ℝ) (uStar u : ℝ) : ℝ :=
  ∫ s in uStar..u, D s

theorem kirchhoffPhi_def (D : ℝ → ℝ) (uStar u : ℝ) :
    kirchhoffPhi D uStar u = ∫ s in uStar..u, D s := by rfl

@[simp]
theorem kirchhoffPhi_self (D : ℝ → ℝ) (uStar : ℝ) :
    kirchhoffPhi D uStar uStar = 0 := by
  simp [kirchhoffPhi]

/-- The derivative of the Kirchhoff flux potential `Φ(u)` is the diffusivity `D(u)`. -/
theorem hasDerivAt_kirchhoffPhi {D : ℝ → ℝ} (hD : Continuous D) (uStar u : ℝ) :
    HasDerivAt (kirchhoffPhi D uStar) (D u) u :=
  intervalIntegral.integral_hasDerivAt_right (hD.intervalIntegrable uStar u)
    (hD.stronglyMeasurableAtFilter volume (𝓝 u)) hD.continuousAt

/-- The reaction term `R(u) = (A / D(u) + κ) Φ(u)` compatible with the nonclassical symmetry
of Arrigo–Hill and Goard–Broadbridge. -/
def symmetryReaction (D : ℝ → ℝ) (uStar A κ u : ℝ) : ℝ :=
  (A / D u + κ) * kirchhoffPhi D uStar u

theorem symmetryReaction_def (D : ℝ → ℝ) (uStar A κ u : ℝ) :
    symmetryReaction D uStar A κ u = (A / D u + κ) * kirchhoffPhi D uStar u := by rfl

@[simp]
theorem symmetryReaction_self (D : ℝ → ℝ) (uStar A κ : ℝ) :
    symmetryReaction D uStar A κ uStar = 0 := by
  simp [symmetryReaction]

/-- Multiplying the reaction term by `D(u)` cancels the pole whenever `D(u) ≠ 0`. -/
theorem mul_symmetryReaction {D : ℝ → ℝ} {uStar A κ u : ℝ} (hDu : D u ≠ 0) :
    D u * symmetryReaction D uStar A κ u = (A + κ * D u) * kirchhoffPhi D uStar u := by
  rw [symmetryReaction]
  field_simp

/-- The general exponential solution `Ψ(x) = c₁ e^{k x} + c₂ e^{-k x}` of the spatial Helmholtz
equation `Ψ'' - k² Ψ = 0` (`κ = -k²`). -/
def helmholtzExp (c₁ c₂ k x : ℝ) : ℝ :=
  c₁ * Real.exp (k * x) + c₂ * Real.exp (-k * x)

theorem helmholtzExp_def (c₁ c₂ k x : ℝ) :
    helmholtzExp c₁ c₂ k x = c₁ * Real.exp (k * x) + c₂ * Real.exp (-k * x) := by rfl

/-- First derivative of `helmholtzExp c₁ c₂ k`. -/
theorem hasDerivAt_helmholtzExp (c₁ c₂ k x : ℝ) :
    HasDerivAt (helmholtzExp c₁ c₂ k)
      (c₁ * k * Real.exp (k * x) - c₂ * k * Real.exp (-k * x)) x := by
  have h1 : HasDerivAt (fun y ↦ c₁ * Real.exp (k * y)) (c₁ * (Real.exp (k * x) * (k * 1))) x :=
    ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul c₁
  have h2 : HasDerivAt (fun y ↦ c₂ * Real.exp (-k * y))
      (c₂ * (Real.exp (-k * x) * (-k * 1))) x :=
    ((Real.hasDerivAt_exp (-k * x)).comp x ((hasDerivAt_id x).const_mul (-k))).const_mul c₂
  exact ((h1.add h2).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_deriv
    (by ring)

/-- The derivative of `helmholtzExp c₁ c₂ k`. -/
theorem deriv_helmholtzExp (c₁ c₂ k x : ℝ) :
    deriv (helmholtzExp c₁ c₂ k) x =
      c₁ * k * Real.exp (k * x) - c₂ * k * Real.exp (-k * x) :=
  (hasDerivAt_helmholtzExp c₁ c₂ k x).deriv

/-- Second derivative of `helmholtzExp c₁ c₂ k` satisfies the Helmholtz equation
`Ψ'' + (-k²) Ψ = 0`. -/
theorem hasDerivAt_deriv_helmholtzExp (c₁ c₂ k x : ℝ) :
    HasDerivAt (deriv (helmholtzExp c₁ c₂ k)) (k ^ 2 * helmholtzExp c₁ c₂ k x) x := by
  have hfun : deriv (helmholtzExp c₁ c₂ k) =
      fun y ↦ c₁ * k * Real.exp (k * y) - c₂ * k * Real.exp (-k * y) := by
    ext y
    exact deriv_helmholtzExp c₁ c₂ k y
  rw [hfun]
  have h1 : HasDerivAt (fun y ↦ c₁ * k * Real.exp (k * y))
      (c₁ * k * (Real.exp (k * x) * (k * 1))) x :=
    ((Real.hasDerivAt_exp (k * x)).comp x ((hasDerivAt_id x).const_mul k)).const_mul (c₁ * k)
  have h2 : HasDerivAt (fun y ↦ c₂ * k * Real.exp (-k * y))
      (c₂ * k * (Real.exp (-k * x) * (-k * 1))) x :=
    ((Real.hasDerivAt_exp (-k * x)).comp x ((hasDerivAt_id x).const_mul (-k))).const_mul (c₂ * k)
  exact (h1.sub h2).congr_deriv (by rw [helmholtzExp]; ring)

/-- `helmholtzExp c₁ c₂ k` solves the Helmholtz equation `Ψ'' + (-k²) Ψ = 0`. -/
theorem helmholtzExp_solves_helmholtz (c₁ c₂ k x : ℝ) :
    deriv (deriv (helmholtzExp c₁ c₂ k)) x + (-k ^ 2) * helmholtzExp c₁ c₂ k x = 0 := by
  rw [(hasDerivAt_deriv_helmholtzExp c₁ c₂ k x).deriv]
  ring

/-- **Nonclassical symmetry verification** (Section 1, eqs. (1)–(4) and (8)):
if `Φ(u(x, t)) = e^{A t} Ψ(x)` holds locally in `x` and `t` around `(x, t)`, `Ψ` solves the
spatial Helmholtz equation `Ψ'' + κ Ψ = 0`, and `D(u(x, t)) ≠ 0`, then `u` satisfies the
nonlinear reaction--diffusion PDE `u_t = (D(u) u_x)_x + R(u) = (Φ(u))_{xx} + R(u)`. -/
theorem nonclassical_symmetry_pde {D Ψ Ψ' : ℝ → ℝ} {u : ℝ → ℝ → ℝ}
    {uStar A κ x t u_t u_x : ℝ}
    (hD : Continuous D)
    (hΨ : ∀ᶠ y in 𝓝 x, HasDerivAt Ψ (Ψ' y) y)
    (hΨ'' : HasDerivAt Ψ' (-κ * Ψ x) x)
    (hu_t : HasDerivAt (fun τ ↦ u x τ) u_t t)
    (hu_x : ∀ᶠ y in 𝓝 x, HasDerivAt (fun ξ ↦ u ξ t) (deriv (fun ξ ↦ u ξ t) y) y)
    (hu_x_val : deriv (fun ξ ↦ u ξ t) x = u_x)
    (h_kirch_t : ∀ᶠ τ in 𝓝 t, kirchhoffPhi D uStar (u x τ) = Real.exp (A * τ) * Ψ x)
    (h_kirch_x : ∀ᶠ y in 𝓝 x, kirchhoffPhi D uStar (u y t) = Real.exp (A * t) * Ψ y)
    (hDu : D (u x t) ≠ 0) :
    D (u x t) * u_t = A * kirchhoffPhi D uStar (u x t) ∧
    D (u x t) * u_x = Real.exp (A * t) * Ψ' x ∧
    HasDerivAt (fun y ↦ D (u y t) * deriv (fun ξ ↦ u ξ t) y)
      (-κ * kirchhoffPhi D uStar (u x t)) x ∧
    u_t = -κ * kirchhoffPhi D uStar (u x t) + symmetryReaction D uStar A κ (u x t) := by
  have hPhi_eq : kirchhoffPhi D uStar (u x t) = Real.exp (A * t) * Ψ x := h_kirch_x.self_of_nhds
  -- Differentiate `Φ(u(x, τ)) = e^{A τ} Ψ(x)` with respect to `τ` at `t`.
  have hdt_lhs : HasDerivAt (fun τ ↦ kirchhoffPhi D uStar (u x τ)) (D (u x t) * u_t) t :=
    HasDerivAt.comp t (hasDerivAt_kirchhoffPhi hD uStar (u x t)) hu_t
  have hdt_rhs : HasDerivAt (fun τ ↦ Real.exp (A * τ) * Ψ x)
      (A * (Real.exp (A * t) * Ψ x)) t := by
    have h := (((Real.hasDerivAt_exp (A * t)).comp t
      ((hasDerivAt_id t).const_mul A)).mul_const (Ψ x))
    exact h.congr_deriv (by ring)
  have hDt : D (u x t) * u_t = A * kirchhoffPhi D uStar (u x t) := by
    rw [hPhi_eq]
    exact hdt_lhs.unique (hdt_rhs.congr_of_eventuallyEq h_kirch_t)
  -- Differentiate `Φ(u(y, t)) = e^{A t} Ψ(y)` with respect to `y` near `x`.
  have hflux_ev : ∀ᶠ y in 𝓝 x,
      D (u y t) * deriv (fun ξ ↦ u ξ t) y = Real.exp (A * t) * Ψ' y := by
    filter_upwards [hu_x, hΨ, h_kirch_x.eventually_nhds] with y huy hΨy hky
    have hlhs := (hasDerivAt_kirchhoffPhi hD uStar (u y t)).comp y huy
    have hrhs : HasDerivAt (fun ξ ↦ Real.exp (A * t) * Ψ ξ) (Real.exp (A * t) * Ψ' y) y :=
      hΨy.const_mul (Real.exp (A * t))
    exact hlhs.unique (hrhs.congr_of_eventuallyEq hky)
  have hDx : D (u x t) * u_x = Real.exp (A * t) * Ψ' x := by
    simpa [hu_x_val] using hflux_ev.self_of_nhds
  -- Differentiate the flux `D(u) u_x = e^{A t} Ψ'(y)` with respect to `y` at `x`.
  have hflux_deriv : HasDerivAt (fun y ↦ D (u y t) * deriv (fun ξ ↦ u ξ t) y)
      (-κ * kirchhoffPhi D uStar (u x t)) x := by
    have hrhs : HasDerivAt (fun y ↦ Real.exp (A * t) * Ψ' y)
        (Real.exp (A * t) * (-κ * Ψ x)) x :=
      hΨ''.const_mul (Real.exp (A * t))
    have hrhs' : HasDerivAt (fun y ↦ Real.exp (A * t) * Ψ' y)
        (-κ * kirchhoffPhi D uStar (u x t)) x :=
      hrhs.congr_deriv (by rw [hPhi_eq]; ring)
    exact hrhs'.congr_of_eventuallyEq hflux_ev
  refine ⟨hDt, hDx, hflux_deriv, ?_⟩
  have hut_eq : u_t = A / D (u x t) * kirchhoffPhi D uStar (u x t) := by
    field_simp
    linarith [hDt]
  rw [hut_eq, symmetryReaction]
  ring

/-! ### Section 2: Quadratic Diffusivity Model -/

/-- The quadratic diffusivity `D(u) = (u - a)(u - b)` with negative diffusion on `(a, b)`. -/
def quadD (a b u : ℝ) : ℝ :=
  (u - a) * (u - b)

theorem quadD_def (a b u : ℝ) : quadD a b u = (u - a) * (u - b) := by rfl

@[simp]
theorem quadD_left (a b : ℝ) : quadD a b a = 0 := by simp [quadD]

@[simp]
theorem quadD_right (a b : ℝ) : quadD a b b = 0 := by simp [quadD]

theorem quadD_zero (a b : ℝ) : quadD a b 0 = a * b := by simp [quadD]

theorem quadD_one (a b : ℝ) : quadD a b 1 = (1 - a) * (1 - b) := by rfl

/-- Derivative `D'(u) = 2u - (a + b)` of the quadratic diffusivity. -/
def quadDDeriv (a b u : ℝ) : ℝ :=
  2 * u - (a + b)

theorem quadDDeriv_def (a b u : ℝ) : quadDDeriv a b u = 2 * u - (a + b) := by rfl

theorem hasDerivAt_quadD (a b u : ℝ) : HasDerivAt (quadD a b) (quadDDeriv a b u) u := by
  have h1 : HasDerivAt (fun s ↦ s - a) 1 u := (hasDerivAt_id u).sub_const a
  have h2 : HasDerivAt (fun s ↦ s - b) 1 u := (hasDerivAt_id u).sub_const b
  exact ((h1.mul h2).congr_deriv (by rw [quadDDeriv_def]; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun _ ↦ rfl)

theorem hasDerivAt_quadDDeriv (a b u : ℝ) : HasDerivAt (quadDDeriv a b) 2 u := by
  have h := ((hasDerivAt_id u).const_mul 2).sub_const (a + b)
  exact (h.congr_deriv (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)

theorem continuous_quadD (a b : ℝ) : Continuous (quadD a b) := by
  unfold quadD
  fun_prop

theorem contDiff_quadD (a b : ℝ) : ContDiff ℝ ∞ (quadD a b) := by
  unfold quadD
  fun_prop

theorem quadD_neg_of_mem_Ioo {a b u : ℝ} (hu : u ∈ Ioo a b) : quadD a b u < 0 := by
  rw [quadD]
  exact mul_neg_of_pos_of_neg (sub_pos.mpr hu.1) (sub_neg.mpr hu.2)

theorem quadD_pos_of_lt {a b u : ℝ} (hab : a < b) (hu : u < a) : 0 < quadD a b u := by
  rw [quadD]
  exact mul_pos_of_neg_of_neg (sub_neg.mpr hu) (sub_neg.mpr (hu.trans hab))

theorem quadD_pos_of_gt {a b u : ℝ} (hab : a < b) (hu : b < u) : 0 < quadD a b u := by
  rw [quadD]
  exact mul_pos (sub_pos.mpr (hab.trans hu)) (sub_pos.mpr hu)

theorem quadD_nonneg_of_le {a b u : ℝ} (hab : a < b) (hu : u ≤ a) : 0 ≤ quadD a b u := by
  rw [quadD]
  exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hu) (sub_nonpos.mpr (hu.trans hab.le))

theorem quadD_nonneg_of_ge {a b u : ℝ} (hab : a < b) (hu : b ≤ u) : 0 ≤ quadD a b u := by
  rw [quadD]
  exact mul_nonneg (sub_nonneg.mpr (hab.le.trans hu)) (sub_nonneg.mpr hu)

theorem quadD_eq_centered (a b s : ℝ) :
    quadD a b ((a + b) / 2 + s) = s ^ 2 - ((b - a) / 2) ^ 2 := by
  rw [quadD]
  ring

theorem quadD_symm (a b s : ℝ) :
    quadD a b ((a + b) / 2 - s) = quadD a b ((a + b) / 2 + s) := by
  rw [quadD, quadD]
  ring

/-- The cubic Kirchhoff flux potential `Φ(u) = ∫_1^u (s - a)(s - b) ds` in factored form
(eq. (7) of `arXiv:2309.00204v1`). -/
def quadPhi (a b u : ℝ) : ℝ :=
  (1 / 6 : ℝ) * (u - 1) *
    (2 * u ^ 2 + (2 - 3 * a - 3 * b) * u + (2 - 3 * a - 3 * b + 6 * a * b))

theorem quadPhi_def (a b u : ℝ) :
    quadPhi a b u = (1 / 6 : ℝ) * (u - 1) *
      (2 * u ^ 2 + (2 - 3 * a - 3 * b) * u + (2 - 3 * a - 3 * b + 6 * a * b)) := by rfl

@[simp]
theorem quadPhi_one (a b : ℝ) : quadPhi a b 1 = 0 := by simp [quadPhi]

theorem quadPhi_zero (a b : ℝ) :
    quadPhi a b 0 = -(2 - 3 * a - 3 * b + 6 * a * b) / 6 := by
  rw [quadPhi]
  ring

theorem hasDerivAt_quadPhi (a b u : ℝ) : HasDerivAt (quadPhi a b) (quadD a b u) u := by
  have hpoly : quadPhi a b = fun s ↦
      (1 / 3 : ℝ) * s ^ 3 - ((a + b) / 2) * s ^ 2 + (a * b) * s -
        ((1 / 3 : ℝ) - (a + b) / 2 + a * b) := by
    ext s
    rw [quadPhi]
    ring
  rw [hpoly]
  have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 3 : ℝ) * s ^ 3) ((1 / 3 : ℝ) * (3 * u ^ 2)) u := by
    simpa using (hasDerivAt_pow 3 u).const_mul (1 / 3 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ ↦ ((a + b) / 2) * s ^ 2) (((a + b) / 2) * (2 * u)) u := by
    simpa using (hasDerivAt_pow 2 u).const_mul ((a + b) / 2)
  have h3 : HasDerivAt (fun s : ℝ ↦ (a * b) * s) (a * b * 1) u :=
    (hasDerivAt_id u).const_mul (a * b)
  exact (((h1.sub h2).add h3).sub_const ((1 / 3 : ℝ) - (a + b) / 2 + a * b)).congr_deriv
    (by rw [quadD]; ring)

theorem continuous_quadPhi (a b : ℝ) : Continuous (quadPhi a b) := by
  unfold quadPhi
  fun_prop

theorem contDiff_quadPhi (a b : ℝ) : ContDiff ℝ ∞ (quadPhi a b) := by
  unfold quadPhi
  fun_prop

/-- `quadPhi a b` equals the Kirchhoff integral `kirchhoffPhi (quadD a b) 1`. -/
theorem quadPhi_eq_kirchhoffPhi (a b u : ℝ) :
    quadPhi a b u = kirchhoffPhi (quadD a b) 1 u := by
  rw [kirchhoffPhi]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_quadPhi a b s) ((continuous_quadD a b).intervalIntegrable 1 u)
  rw [quadPhi_one, sub_zero] at h
  exact h.symm

/-- Centered cubic identity `Φ(m + s) - Φ(m) = s^3 / 3 - h^2 s` around `m = (a + b)/2`,
with `h = (b - a)/2`. -/
theorem quadPhi_sub_midpoint (a b s : ℝ) :
    quadPhi a b ((a + b) / 2 + s) - quadPhi a b ((a + b) / 2) =
      s ^ 3 / 3 - ((b - a) / 2) ^ 2 * s := by
  rw [quadPhi, quadPhi]
  ring

theorem quadPhi_at_left (a b : ℝ) :
    quadPhi a b a = -(1 - a) ^ 2 * (a + 2 - 3 * b) / 6 := by
  rw [quadPhi]
  ring

theorem quadPhi_at_right (a b : ℝ) :
    quadPhi a b b = -(1 - b) ^ 2 * (b + 2 - 3 * a) / 6 := by
  rw [quadPhi]
  ring

theorem quadPhi_at_right_neg {a b : ℝ} (hab : a < b) (hb : b < 1) :
    quadPhi a b b < 0 := by
  rw [quadPhi_at_right]
  have h1 : 0 < (1 - b) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 < b + 2 - 3 * a := by linarith
  nlinarith

theorem strictMonoOn_quadPhi_Iic {a b : ℝ} (hab : a < b) :
    StrictMonoOn (quadPhi a b) (Iic a) := by
  refine strictMonoOn_of_deriv_pos (convex_Iic a) (continuous_quadPhi a b).continuousOn ?_
  intro u hu
  rw [interior_Iic] at hu
  rw [(hasDerivAt_quadPhi a b u).deriv]
  exact quadD_pos_of_lt hab hu

theorem strictAntiOn_quadPhi_Icc (a b : ℝ) :
    StrictAntiOn (quadPhi a b) (Icc a b) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc a b) (continuous_quadPhi a b).continuousOn ?_
  intro u hu
  rw [interior_Icc] at hu
  rw [(hasDerivAt_quadPhi a b u).deriv]
  exact quadD_neg_of_mem_Ioo hu

theorem strictMonoOn_quadPhi_Ici {a b : ℝ} (hab : a < b) :
    StrictMonoOn (quadPhi a b) (Ici b) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici b) (continuous_quadPhi a b).continuousOn ?_
  intro u hu
  rw [interior_Ici] at hu
  rw [(hasDerivAt_quadPhi a b u).deriv]
  exact quadD_pos_of_gt hab hu

/-- `Φ(a) < 0` iff `b < (a + 2) / 3` (Section 2, L875). -/
theorem quadPhi_left_neg_iff {a b : ℝ} (ha : a < 1) :
    quadPhi a b a < 0 ↔ b < (a + 2) / 3 := by
  rw [quadPhi_at_left]
  have h1 : 0 < (1 - a) ^ 2 := sq_pos_of_pos (by linarith)
  constructor <;> intro h <;> nlinarith

/-- `Φ(u) < 0` for all `u ∈ [0, 1)` iff `b < (a + 2) / 3` (Section 2, L875). -/
theorem forall_quadPhi_neg_Ico_iff {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    (∀ u ∈ Ico 0 1, quadPhi a b u < 0) ↔ b < (a + 2) / 3 := by
  constructor
  · intro h
    exact (quadPhi_left_neg_iff (hab.trans hb)).mp (h a ⟨ha.le, hab.trans hb⟩)
  · intro h u hu
    have hFa : quadPhi a b a < 0 := (quadPhi_left_neg_iff (hab.trans hb)).mpr h
    by_cases h1 : u ≤ a
    · exact ((strictMonoOn_quadPhi_Iic hab).monotoneOn h1 le_rfl h1).trans_lt hFa
    · push Not at h1
      by_cases h2 : u ≤ b
      · have hle : quadPhi a b u ≤ quadPhi a b a :=
          (strictAntiOn_quadPhi_Icc a b).antitoneOn ⟨le_rfl, hab.le⟩ ⟨h1.le, h2⟩ h1.le
        exact hle.trans_lt hFa
      · push Not at h2
        calc quadPhi a b u < quadPhi a b 1 :=
              strictMonoOn_quadPhi_Ici hab h2.le hb.le hu.2
          _ = 0 := quadPhi_one a b

/-- Endpoints of the multi-valued region `[(3a - b)/2, (3b - a)/2]` match the local extrema
`Φ(b)` and `Φ(a)` (Section 2.1). -/
theorem quadPhi_multivalued_left_end (a b : ℝ) :
    quadPhi a b ((3 * a - b) / 2) = quadPhi a b b := by
  rw [quadPhi, quadPhi]
  ring

theorem quadPhi_multivalued_right_end (a b : ℝ) :
    quadPhi a b ((3 * b - a) / 2) = quadPhi a b a := by
  rw [quadPhi, quadPhi]
  ring

/-- For every level `y ∈ (Φ(b), Φ(a))`, the implicit equation `Φ(u) = y` admits three distinct
branches lying in `((3a - b)/2, a)`, `(a, b)`, and `(b, (3b - a)/2)` respectively (Section 2.1). -/
theorem quadPhi_multivalued_three_roots {a b y : ℝ} (hab : a < b)
    (hy : y ∈ Ioo (quadPhi a b b) (quadPhi a b a)) :
    (∃! u₁ ∈ Ioo ((3 * a - b) / 2) a, quadPhi a b u₁ = y) ∧
    (∃! u₂ ∈ Ioo a b, quadPhi a b u₂ = y) ∧
    (∃! u₃ ∈ Ioo b ((3 * b - a) / 2), quadPhi a b u₃ = y) := by
  have h1lt : (3 * a - b) / 2 < a := by linarith
  have h3lt : b < (3 * b - a) / 2 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have hmem : y ∈ Ioo (quadPhi a b ((3 * a - b) / 2)) (quadPhi a b a) := by
      rwa [quadPhi_multivalued_left_end]
    obtain ⟨u₁, hu₁, heq⟩ :=
      intermediate_value_Ioo h1lt.le (continuous_quadPhi a b).continuousOn hmem
    refine ⟨u₁, ⟨hu₁, heq⟩, ?_⟩
    rintro v ⟨hv, hveq⟩
    exact (strictMonoOn_quadPhi_Iic hab).injOn hv.2.le hu₁.2.le (hveq.trans heq.symm)
  · obtain ⟨u₂, hu₂, heq⟩ :=
      intermediate_value_Ioo' hab.le (continuous_quadPhi a b).continuousOn hy
    refine ⟨u₂, ⟨hu₂, heq⟩, ?_⟩
    rintro v ⟨hv, hveq⟩
    exact (strictAntiOn_quadPhi_Icc a b).injOn ⟨hv.1.le, hv.2.le⟩ ⟨hu₂.1.le, hu₂.2.le⟩
      (hveq.trans heq.symm)
  · have hmem : y ∈ Ioo (quadPhi a b b) (quadPhi a b ((3 * b - a) / 2)) := by
      rwa [quadPhi_multivalued_right_end]
    obtain ⟨u₃, hu₃, heq⟩ :=
      intermediate_value_Ioo h3lt.le (continuous_quadPhi a b).continuousOn hmem
    refine ⟨u₃, ⟨hu₃, heq⟩, ?_⟩
    rintro v ⟨hv, hveq⟩
    exact (strictMonoOn_quadPhi_Ici hab).injOn hv.1.le hu₃.1.le (hveq.trans heq.symm)

/-- The reaction term `R(u)` associated to the quadratic diffusivity `D(u) = (u - a)(u - b)` with
`u* = 1`, `κ = -k²`, and `A = -κ D(0) = k² a b` (Section 2, eq. (2) & L856). -/
def quadR (a b k u : ℝ) : ℝ :=
  symmetryReaction (quadD a b) 1 (k ^ 2 * quadD a b 0) (-k ^ 2) u

theorem quadR_def (a b k u : ℝ) :
    quadR a b k u = (k ^ 2 * quadD a b 0 / quadD a b u + -k ^ 2) * quadPhi a b u := by
  rw [quadR, symmetryReaction, quadPhi_eq_kirchhoffPhi]

theorem quadR_eq_factored {a b k u : ℝ} (hDu : quadD a b u ≠ 0) :
    quadR a b k u = -k ^ 2 * u * (u - (a + b)) / quadD a b u * quadPhi a b u := by
  rw [quadR_def]
  have hsub : quadD a b 0 - quadD a b u = -u * (u - (a + b)) := by
    rw [quadD_zero, quadD]
    ring
  field_simp
  linear_combination k ^ 2 * quadPhi a b u * hsub

theorem quadR_zero {a b k : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : quadR a b k 0 = 0 := by
  have hD0 : quadD a b 0 ≠ 0 := by rw [quadD_zero]; exact mul_ne_zero ha hb
  rw [quadR_eq_factored hD0]
  ring

@[simp]
theorem quadR_one (a b k : ℝ) : quadR a b k 1 = 0 := by
  simp [quadR_def]

theorem quadR_add {a b k : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) : quadR a b k (a + b) = 0 := by
  have hD : quadD a b (a + b) ≠ 0 := by
    rw [quadD]
    have : (a + b - a) * (a + b - b) = b * a := by ring
    rw [this]
    exact mul_ne_zero hb ha
  rw [quadR_eq_factored hD]
  ring

theorem quadD_mul_quadR {a b k u : ℝ} (hDu : quadD a b u ≠ 0) :
    quadD a b u * quadR a b k u =
      (k ^ 2 * quadD a b 0 - k ^ 2 * quadD a b u) * quadPhi a b u := by
  rw [quadR_def]
  field_simp
  ring

/-! ### Section 2.1: Shock Endpoints and Continuity Across the Shock -/

/-- Lower (left) shock endpoint `u_l = (a + b - √(3(a - b)²)) / 2` (eq. (10)). -/
def shockLeft (a b : ℝ) : ℝ :=
  (a + b - Real.sqrt (3 * (a - b) ^ 2)) / 2

/-- Upper (right) shock endpoint `u_r = (a + b + √(3(a - b)²)) / 2` (eq. (10)). -/
def shockRight (a b : ℝ) : ℝ :=
  (a + b + Real.sqrt (3 * (a - b) ^ 2)) / 2

theorem shockLeft_def (a b : ℝ) :
    shockLeft a b = (a + b - Real.sqrt (3 * (a - b) ^ 2)) / 2 := by rfl

theorem shockRight_def (a b : ℝ) :
    shockRight a b = (a + b + Real.sqrt (3 * (a - b) ^ 2)) / 2 := by rfl

private theorem sqrt_three_mul_sq {a b : ℝ} (hab : a ≤ b) :
    Real.sqrt (3 * (a - b) ^ 2) = Real.sqrt 3 * (b - a) := by
  have h : (a - b) ^ 2 = (b - a) ^ 2 := by ring
  rw [h, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq (sub_nonneg.mpr hab)]

theorem shockLeft_eq_of_lt {a b : ℝ} (hab : a < b) :
    shockLeft a b = (a + b - Real.sqrt 3 * (b - a)) / 2 := by
  rw [shockLeft, sqrt_three_mul_sq hab.le]

theorem shockRight_eq_of_lt {a b : ℝ} (hab : a < b) :
    shockRight a b = (a + b + Real.sqrt 3 * (b - a)) / 2 := by
  rw [shockRight, sqrt_three_mul_sq hab.le]

theorem shockLeft_add_shockRight (a b : ℝ) : shockLeft a b + shockRight a b = a + b := by
  rw [shockLeft, shockRight]
  ring

theorem shockLeft_lt_left {a b : ℝ} (hab : a < b) : shockLeft a b < a := by
  rw [shockLeft_eq_of_lt hab]
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

theorem right_lt_shockRight {a b : ℝ} (hab : a < b) : b < shockRight a b := by
  rw [shockRight_eq_of_lt hab]
  have h1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  nlinarith

theorem shockLeft_lt_shockRight {a b : ℝ} (hab : a < b) : shockLeft a b < shockRight a b :=
  (shockLeft_lt_left hab).trans (hab.trans (right_lt_shockRight hab))

/-- Positivity criterion `u_l > 0 ↔ b < a (2 + √3)` (Section 2.1, L904). -/
theorem shockLeft_pos_iff {a b : ℝ} (hab : a < b) :
    0 < shockLeft a b ↔ b < a * (2 + Real.sqrt 3) := by
  rw [shockLeft_eq_of_lt hab]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs1 : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  constructor
  · intro h
    have hmul : (Real.sqrt 3 - 1) * b < (Real.sqrt 3 + 1) * a := by nlinarith
    have hpos : (0 : ℝ) < Real.sqrt 3 + 1 := by linarith
    have hid : (Real.sqrt 3 + 1) * (Real.sqrt 3 - 1) = 2 := by nlinarith [h3]
    have hid2 : (Real.sqrt 3 + 1) * (Real.sqrt 3 + 1) = 2 * (2 + Real.sqrt 3) := by nlinarith [h3]
    nlinarith [mul_lt_mul_of_pos_left hmul hpos]
  · intro h
    have hpos : (0 : ℝ) < Real.sqrt 3 - 1 := by linarith
    have hid : (Real.sqrt 3 - 1) * (2 + Real.sqrt 3) = Real.sqrt 3 + 1 := by nlinarith [h3]
    have hmul := mul_lt_mul_of_pos_left h hpos
    have hmul' : (Real.sqrt 3 - 1) * b < (Real.sqrt 3 + 1) * a := by
      calc (Real.sqrt 3 - 1) * b < (Real.sqrt 3 - 1) * (a * (2 + Real.sqrt 3)) := hmul
        _ = a * ((Real.sqrt 3 - 1) * (2 + Real.sqrt 3)) := by ring
        _ = (Real.sqrt 3 + 1) * a := by rw [hid]; ring
    linarith

theorem shockRight_lt_add {a b : ℝ} (hpos : 0 < shockLeft a b) :
    shockRight a b < a + b := by
  linarith [shockLeft_add_shockRight a b]

theorem shockRight_lt_one_of_add_lt_one {a b : ℝ} (hpos : 0 < shockLeft a b) (hsum : a + b < 1) :
    shockRight a b < 1 :=
  (shockRight_lt_add hpos).trans hsum

theorem quadPhi_shockLeft_eq_midpoint (a b : ℝ) :
    quadPhi a b (shockLeft a b) = quadPhi a b ((a + b) / 2) := by
  have h : shockLeft a b = (a + b) / 2 + (-(Real.sqrt (3 * (a - b) ^ 2) / 2)) := by
    rw [shockLeft]; ring
  rw [h]
  have hsub := quadPhi_sub_midpoint a b (-(Real.sqrt (3 * (a - b) ^ 2) / 2))
  have hsq : Real.sqrt (3 * (a - b) ^ 2) ^ 2 = 3 * (a - b) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hzero : (-(Real.sqrt (3 * (a - b) ^ 2) / 2)) ^ 3 / 3 -
      ((b - a) / 2) ^ 2 * (-(Real.sqrt (3 * (a - b) ^ 2) / 2)) = 0 := by
    linear_combination -Real.sqrt (3 * (a - b) ^ 2) / 24 * hsq
  linarith

theorem quadPhi_shockRight_eq_midpoint (a b : ℝ) :
    quadPhi a b (shockRight a b) = quadPhi a b ((a + b) / 2) := by
  have h : shockRight a b = (a + b) / 2 + (Real.sqrt (3 * (a - b) ^ 2) / 2) := by
    rw [shockRight]; ring
  rw [h]
  have hsub := quadPhi_sub_midpoint a b (Real.sqrt (3 * (a - b) ^ 2) / 2)
  have hsq : Real.sqrt (3 * (a - b) ^ 2) ^ 2 = 3 * (a - b) ^ 2 :=
    Real.sq_sqrt (by positivity)
  have hzero : (Real.sqrt (3 * (a - b) ^ 2) / 2) ^ 3 / 3 -
      ((b - a) / 2) ^ 2 * (Real.sqrt (3 * (a - b) ^ 2) / 2) = 0 := by
    linear_combination Real.sqrt (3 * (a - b) ^ 2) / 24 * hsq
  linarith

/-- Flux potential `Φ` is conserved across the shock `(u_l, u_r)` (eq. (9)). -/
theorem quadPhi_shockLeft_eq_shockRight (a b : ℝ) :
    quadPhi a b (shockLeft a b) = quadPhi a b (shockRight a b) :=
  (quadPhi_shockLeft_eq_midpoint a b).trans (quadPhi_shockRight_eq_midpoint a b).symm

theorem quadD_shockLeft (a b : ℝ) : quadD a b (shockLeft a b) = (b - a) ^ 2 / 2 := by
  have h : shockLeft a b = (a + b) / 2 + (-(Real.sqrt (3 * (a - b) ^ 2) / 2)) := by
    rw [shockLeft]; ring
  rw [h, quadD_eq_centered]
  have hsq : Real.sqrt (3 * (a - b) ^ 2) ^ 2 = 3 * (a - b) ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

theorem quadD_shockRight (a b : ℝ) : quadD a b (shockRight a b) = (b - a) ^ 2 / 2 := by
  have h : shockRight a b = (a + b) / 2 + (Real.sqrt (3 * (a - b) ^ 2) / 2) := by
    rw [shockRight]; ring
  rw [h, quadD_eq_centered]
  have hsq : Real.sqrt (3 * (a - b) ^ 2) ^ 2 = 3 * (a - b) ^ 2 := Real.sq_sqrt (by positivity)
  linear_combination (1 / 4 : ℝ) * hsq

/-- Diffusivity `Φ' = D` is conserved across the shock `(u_l, u_r)` (eq. (9)). -/
theorem quadD_shockLeft_eq_shockRight (a b : ℝ) :
    quadD a b (shockLeft a b) = quadD a b (shockRight a b) :=
  (quadD_shockLeft a b).trans (quadD_shockRight a b).symm

/-- Reaction term `R(u)` is conserved across the shock `(u_l, u_r)` (Section 2.1, L904). -/
theorem quadR_shockLeft_eq_shockRight (a b k : ℝ) :
    quadR a b k (shockLeft a b) = quadR a b k (shockRight a b) := by
  rw [quadR_def, quadR_def, quadD_shockLeft_eq_shockRight, quadPhi_shockLeft_eq_shockRight]

/-- **Uniqueness of shock endpoints** (Section 2.1, eqs. (9)–(10)): for `a < b`, the pair
`(shockLeft a b, shockRight a b)` is the unique pair `u_l < u_r` satisfying `Φ(u_l) = Φ(u_r)` and
`D(u_l) = D(u_r)`. -/
theorem shock_endpoints_unique {a b u_l u_r : ℝ} (hult : u_l < u_r) :
    (quadPhi a b u_l = quadPhi a b u_r ∧ quadD a b u_l = quadD a b u_r) ↔
      u_l = shockLeft a b ∧ u_r = shockRight a b := by
  constructor
  · rintro ⟨hPhi, hD⟩
    set m := (a + b) / 2
    set s_l := u_l - m
    set s_r := u_r - m
    have hslr : s_l < s_r := by linarith
    have hu_l : u_l = m + s_l := by ring
    have hu_r : u_r = m + s_r := by ring
    rw [hu_l, hu_r, quadD_eq_centered, quadD_eq_centered] at hD
    have hs_sq : s_l ^ 2 = s_r ^ 2 := by linarith
    have hs_opp : s_l = -s_r := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs_sq with h | h
      · linarith
      · exact h
    have hs_r_pos : 0 < s_r := by linarith
    have hPhi_sub : quadPhi a b (m + s_r) - quadPhi a b m =
        quadPhi a b (m + s_l) - quadPhi a b m := by
      rw [← hu_r, ← hu_l, hPhi]
    rw [quadPhi_sub_midpoint, quadPhi_sub_midpoint, hs_opp] at hPhi_sub
    have hsr_sq : s_r ^ 2 = 3 * ((b - a) / 2) ^ 2 := by
      have hfac : s_r * (s_r ^ 2 - 3 * ((b - a) / 2) ^ 2) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h0 | h0
      · linarith
      · linarith
    have hsr_eq : s_r = Real.sqrt (3 * (a - b) ^ 2) / 2 := by
      have h1 : (2 * s_r) ^ 2 = 3 * (a - b) ^ 2 := by linarith
      have h2 : 2 * s_r = Real.sqrt (3 * (a - b) ^ 2) := by
        rw [← h1, Real.sqrt_sq (by linarith)]
      linarith
    constructor
    · rw [shockLeft, hu_l, hs_opp, hsr_eq]
      dsimp only [m]
      ring
    · rw [shockRight, hu_r, hsr_eq]
      dsimp only [m]
      ring
  · rintro ⟨rfl, rfl⟩
    exact ⟨quadPhi_shockLeft_eq_shockRight a b, quadD_shockLeft_eq_shockRight a b⟩

theorem quadPhi_shockRight_neg_of_lt_one {a b : ℝ} (hab : a < b) (hur : shockRight a b < 1) :
    quadPhi a b (shockRight a b) < 0 := by
  calc quadPhi a b (shockRight a b) < quadPhi a b 1 :=
        strictMonoOn_quadPhi_Ici hab (right_lt_shockRight hab).le
          ((right_lt_shockRight hab).trans hur).le hur
    _ = 0 := quadPhi_one a b

theorem quadPhi_shockLeft_neg_of_lt_one {a b : ℝ} (hab : a < b) (hur : shockRight a b < 1) :
    quadPhi a b (shockLeft a b) < 0 := by
  rw [quadPhi_shockLeft_eq_shockRight]
  exact quadPhi_shockRight_neg_of_lt_one hab hur

theorem quadPhi_zero_lt_shockLeft {a b : ℝ} (hab : a < b) (hul : 0 < shockLeft a b) :
    quadPhi a b 0 < quadPhi a b (shockLeft a b) :=
  strictMonoOn_quadPhi_Iic hab (hul.trans (shockLeft_lt_left hab)).le
    (shockLeft_lt_left hab).le hul

theorem quadPhi_zero_neg_of_shock_bounds {a b : ℝ} (hab : a < b)
    (hul : 0 < shockLeft a b) (hur : shockRight a b < 1) :
    quadPhi a b 0 < 0 :=
  (quadPhi_zero_lt_shockLeft hab hul).trans (quadPhi_shockLeft_neg_of_lt_one hab hur)

theorem shockRight_lt_one_of_quadPhi_left_neg {a b : ℝ} (hab : a < b) (hb : b < 1)
    (hFa : quadPhi a b a < 0) : shockRight a b < 1 := by
  have hmid : quadPhi a b (shockRight a b) < quadPhi a b a := by
    rw [quadPhi_shockRight_eq_midpoint]
    exact strictAntiOn_quadPhi_Icc a b ⟨le_rfl, hab.le⟩
      ⟨by linarith, by linarith⟩ (by linarith)
  have hneg : quadPhi a b (shockRight a b) < quadPhi a b 1 := by
    rw [quadPhi_one]
    exact hmid.trans hFa
  by_contra hge
  push Not at hge
  exact not_lt.mpr ((strictMonoOn_quadPhi_Ici hab).monotoneOn hb.le
    (right_lt_shockRight hab).le hge) hneg

/-- Lower bound on `D(u)` across the shock-avoiding domain `(-∞, u_l] ∪ [u_r, ∞)`. -/
theorem quadD_ge_on_shock_domain {a b u : ℝ}
    (hu : u ≤ shockLeft a b ∨ shockRight a b ≤ u) :
    (b - a) ^ 2 / 2 ≤ quadD a b u := by
  have hsq : Real.sqrt (3 * (a - b) ^ 2) ^ 2 = 3 * (a - b) ^ 2 := Real.sq_sqrt (by positivity)
  rcases hu with hl | hr
  · rw [shockLeft] at hl
    have : (a + b) / 2 - u ≥ Real.sqrt (3 * (a - b) ^ 2) / 2 := by linarith
    have hsq2 : ((a + b) / 2 - u) ^ 2 ≥ (Real.sqrt (3 * (a - b) ^ 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    have hid : quadD a b u = ((a + b) / 2 - u) ^ 2 - ((b - a) / 2) ^ 2 := by rw [quadD]; ring
    linarith
  · rw [shockRight] at hr
    have : u - (a + b) / 2 ≥ Real.sqrt (3 * (a - b) ^ 2) / 2 := by linarith
    have hsq2 : (u - (a + b) / 2) ^ 2 ≥ (Real.sqrt (3 * (a - b) ^ 2) / 2) ^ 2 :=
      pow_le_pow_left₀ (by positivity) this 2
    have hid : quadD a b u = (u - (a + b) / 2) ^ 2 - ((b - a) / 2) ^ 2 := by rw [quadD]; ring
    linarith

/-- Preservation of spatial and temporal derivatives `u_x` and `u_t` across any shock where
`Φ(u_l) = Φ(u_r)` and `D(u_l) = D(u_r) ≠ 0` (Section 2.1, L904). -/
theorem shock_derivatives_preserved {D : ℝ → ℝ} {uStar A u_l u_r ux_l ux_r ut_l ut_r F_x : ℝ}
    (hPhi : kirchhoffPhi D uStar u_l = kirchhoffPhi D uStar u_r)
    (hD : D u_l = D u_r) (hD_ne : D u_l ≠ 0)
    (hux_l : D u_l * ux_l = F_x) (hux_r : D u_r * ux_r = F_x)
    (hut_l : D u_l * ut_l = A * kirchhoffPhi D uStar u_l)
    (hut_r : D u_r * ut_r = A * kirchhoffPhi D uStar u_r) :
    ux_l = ux_r ∧ ut_l = ut_r := by
  constructor
  · apply mul_left_cancel₀ hD_ne
    rw [hux_l, hD, hux_r]
  · apply mul_left_cancel₀ hD_ne
    rw [hut_l, hPhi, hD, hut_r]

/-! ### Smooth Branch Inverses of `quadPhi` -/

private theorem tendsto_cube_atBot : Tendsto (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ 3) atBot atBot := by
  have h1 : Tendsto (fun u : ℝ ↦ (1 / 6 : ℝ) * (-u) ^ 3) atBot atTop :=
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).comp tendsto_neg_atBot_atTop).const_mul_atTop
      (by norm_num)
  have h2 : (fun u : ℝ ↦ (1 / 6 : ℝ) * u ^ 3) = fun u : ℝ ↦ -((1 / 6 : ℝ) * (-u) ^ 3) := by
    ext u
    ring
  rw [h2]
  exact tendsto_neg_atTop_atBot.comp h1

private theorem tendsto_quadPhi_atBot (a b : ℝ) : Tendsto (quadPhi a b) atBot atBot := by
  have h : quadPhi a b = fun u ↦ (1 / 3 : ℝ) * u ^ 3 +
      (-((a + b) / 2) * u ^ 2 + (a * b) * u - ((1 / 3 : ℝ) - (a + b) / 2 + a * b)) := by
    ext u; rw [quadPhi]; ring
  rw [h]
  have hdom : ∀ᶠ u : ℝ in atBot,
      (1 / 3 : ℝ) * u ^ 3 +
        (-((a + b) / 2) * u ^ 2 + (a * b) * u - ((1 / 3 : ℝ) - (a + b) / 2 + a * b)) ≤
      (1 / 6 : ℝ) * u ^ 3 := by
    filter_upwards [eventually_le_atBot
      (-(6 * |a + b| + 6 * |a * b| + 6 * |(1 / 3 : ℝ) - (a + b) / 2 + a * b| + 2))] with u hu
    have hu1 : u ≤ -1 := by
      have : (0 : ℝ) ≤ |a + b| := abs_nonneg _
      have : (0 : ℝ) ≤ |a * b| := abs_nonneg _
      have : (0 : ℝ) ≤ |(1 / 3 : ℝ) - (a + b) / 2 + a * b| := abs_nonneg _
      linarith
    have hneg : 0 < -u := by linarith
    have hsq : (-u) ≤ (-u) ^ 2 := by nlinarith
    have hb1 : -((a + b) / 2) * u ^ 2 ≤ |a + b| * (-u) ^ 2 := by
      have : -((a + b) / 2) ≤ |a + b| := by
        have := neg_le_abs (a + b); linarith [abs_nonneg (a + b)]
      nlinarith [sq_nonneg u]
    have hb2 : (a * b) * u ≤ |a * b| * (-u) := by
      have := neg_le_abs (a * b)
      nlinarith [abs_nonneg (a * b)]
    have hb3 : -((1 / 3 : ℝ) - (a + b) / 2 + a * b) ≤
        |(1 / 3 : ℝ) - (a + b) / 2 + a * b| := neg_le_abs _
    have hsum : -((a + b) / 2) * u ^ 2 + (a * b) * u -
        ((1 / 3 : ℝ) - (a + b) / 2 + a * b) ≤
        (|a + b| + |a * b| + |(1 / 3 : ℝ) - (a + b) / 2 + a * b|) * (-u) ^ 2 := by
      have : |(1 / 3 : ℝ) - (a + b) / 2 + a * b| ≤
          |(1 / 3 : ℝ) - (a + b) / 2 + a * b| * (-u) ^ 2 := by
        nlinarith [abs_nonneg ((1 / 3 : ℝ) - (a + b) / 2 + a * b)]
      nlinarith [abs_nonneg (a * b)]
    have hbound : (|a + b| + |a * b| + |(1 / 3 : ℝ) - (a + b) / 2 + a * b|) * (-u) ^ 2 ≤
        (1 / 6 : ℝ) * (-u) ^ 3 := by
      have : 6 * (|a + b| + |a * b| + |(1 / 3 : ℝ) - (a + b) / 2 + a * b|) ≤ -u := by linarith
      nlinarith [sq_nonneg (-u)]
    have hcube : (-u) ^ 3 = -(u ^ 3) := by ring
    linarith
  exact tendsto_atBot_mono' atBot hdom tendsto_cube_atBot

private theorem tendsto_quadPhi_atTop (a b : ℝ) : Tendsto (quadPhi a b) atTop atTop := by
  have h : quadPhi a b = fun u ↦ (1 / 3 : ℝ) * u ^ 3 +
      (-((a + b) / 2) * u ^ 2 + (a * b) * u - ((1 / 3 : ℝ) - (a + b) / 2 + a * b)) := by
    ext u; rw [quadPhi]; ring
  rw [h]
  have hdom : ∀ᶠ u : ℝ in atTop,
      (1 / 6 : ℝ) * u ^ 3 ≤ (1 / 3 : ℝ) * u ^ 3 +
        (-((a + b) / 2) * u ^ 2 + (a * b) * u - ((1 / 3 : ℝ) - (a + b) / 2 + a * b)) := by
    filter_upwards [eventually_ge_atTop
      (6 * |a + b| + 6 * |a * b| + 6 * |(1 / 3 : ℝ) - (a + b) / 2 + a * b| + 2)] with u hu
    have hu1 : 1 ≤ u := by
      have : (0 : ℝ) ≤ |a + b| := abs_nonneg _
      have : (0 : ℝ) ≤ |a * b| := abs_nonneg _
      have : (0 : ℝ) ≤ |(1 / 3 : ℝ) - (a + b) / 2 + a * b| := abs_nonneg _
      linarith
    have hsq : u ≤ u ^ 2 := by nlinarith
    have hb1 : -|a + b| * u ^ 2 ≤ -((a + b) / 2) * u ^ 2 := by
      have := le_abs_self (a + b)
      nlinarith [sq_nonneg u, abs_nonneg (a + b)]
    have hb2 : -|a * b| * u ≤ (a * b) * u := by
      have := neg_abs_le (a * b)
      nlinarith
    have hb3 : -|(1 / 3 : ℝ) - (a + b) / 2 + a * b| ≤
        -((1 / 3 : ℝ) - (a + b) / 2 + a * b) := by
      have := le_abs_self ((1 / 3 : ℝ) - (a + b) / 2 + a * b)
      linarith
    have hsum : -(|a + b| + |a * b| + |(1 / 3 : ℝ) - (a + b) / 2 + a * b|) * u ^ 2 ≤
        -((a + b) / 2) * u ^ 2 + (a * b) * u - ((1 / 3 : ℝ) - (a + b) / 2 + a * b) := by
      have : |(1 / 3 : ℝ) - (a + b) / 2 + a * b| ≤
          |(1 / 3 : ℝ) - (a + b) / 2 + a * b| * u ^ 2 := by
        nlinarith [abs_nonneg ((1 / 3 : ℝ) - (a + b) / 2 + a * b)]
      nlinarith [abs_nonneg (a * b)]
    have hbound : (|a + b| + |a * b| + |(1 / 3 : ℝ) - (a + b) / 2 + a * b|) * u ^ 2 ≤
        (1 / 6 : ℝ) * u ^ 3 := by
      have : 6 * (|a + b| + |a * b| + |(1 / 3 : ℝ) - (a + b) / 2 + a * b|) ≤ u := by linarith
      nlinarith [sq_nonneg u]
    linarith
  exact tendsto_atTop_mono' atTop hdom
    ((tendsto_pow_atTop (by norm_num : 3 ≠ 0)).const_mul_atTop (by norm_num))

private theorem exists_lowerBranch_preimage {a b y : ℝ} (hy : y ≤ quadPhi a b a) :
    ∃ u ≤ a, quadPhi a b u = y := by
  obtain ⟨u₀, hu₀_le, hu₀_val⟩ : ∃ u₀ ≤ a, quadPhi a b u₀ ≤ y := by
    have h := (tendsto_quadPhi_atBot a b).eventually (eventually_le_atBot y)
    rw [Filter.eventually_atBot] at h
    obtain ⟨M, hM⟩ := h
    exact ⟨min M a, min_le_right M a, hM _ (min_le_left M a)⟩
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hu₀_le (continuous_quadPhi a b).continuousOn
    ⟨hu₀_val, hy⟩
  exact ⟨u, hu.2, heq⟩

private theorem exists_upperBranch_preimage {a b y : ℝ} (hy : quadPhi a b b ≤ y) :
    ∃ u ≥ b, quadPhi a b u = y := by
  obtain ⟨u₀, hu₀_ge, hu₀_val⟩ : ∃ u₀ ≥ b, y ≤ quadPhi a b u₀ := by
    have h := (tendsto_quadPhi_atTop a b).eventually (eventually_ge_atTop y)
    rw [Filter.eventually_atTop] at h
    obtain ⟨M, hM⟩ := h
    exact ⟨max M b, le_max_right M b, hM _ (le_max_left M b)⟩
  obtain ⟨u, hu, heq⟩ := intermediate_value_Icc hu₀_ge (continuous_quadPhi a b).continuousOn
    ⟨hy, hu₀_val⟩
  exact ⟨u, hu.1, heq⟩

/-- Smooth inverse of `quadPhi a b` on the lower branch `(-∞, a]`, taking values in `(-∞, a]` for
every `y ≤ Φ(a)`. -/
def lowerBranchInv (a b y : ℝ) : ℝ := by
  classical
  exact if h : y ≤ quadPhi a b a then (exists_lowerBranch_preimage h).choose else a

/-- Smooth inverse of `quadPhi a b` on the upper branch `[b, ∞)`, taking values in `[b, ∞)` for
every `y ≥ Φ(b)`. -/
def upperBranchInv (a b y : ℝ) : ℝ := by
  classical
  exact if h : quadPhi a b b ≤ y then (exists_upperBranch_preimage h).choose else b

theorem lowerBranchInv_le {a b y : ℝ} (hy : y ≤ quadPhi a b a) :
    lowerBranchInv a b y ≤ a := by
  classical
  rw [lowerBranchInv]
  split_ifs
  exact (exists_lowerBranch_preimage hy).choose_spec.1

theorem quadPhi_lowerBranchInv {a b y : ℝ} (hy : y ≤ quadPhi a b a) :
    quadPhi a b (lowerBranchInv a b y) = y := by
  classical
  rw [lowerBranchInv]
  split_ifs
  exact (exists_lowerBranch_preimage hy).choose_spec.2

theorem lowerBranchInv_quadPhi {a b u : ℝ} (hab : a < b) (hu : u ≤ a) :
    lowerBranchInv a b (quadPhi a b u) = u := by
  have hy : quadPhi a b u ≤ quadPhi a b a :=
    (strictMonoOn_quadPhi_Iic hab).monotoneOn hu le_rfl hu
  exact (strictMonoOn_quadPhi_Iic hab).injOn (lowerBranchInv_le hy) hu (quadPhi_lowerBranchInv hy)

theorem lowerBranchInv_lt {a b y : ℝ} (hy : y < quadPhi a b a) :
    lowerBranchInv a b y < a := by
  have hle := lowerBranchInv_le hy.le
  refine lt_of_le_of_ne hle ?_
  intro heq
  have := quadPhi_lowerBranchInv hy.le
  rw [heq] at this
  linarith

theorem strictMonoOn_lowerBranchInv {a b : ℝ} (hab : a < b) :
    StrictMonoOn (lowerBranchInv a b) (Iic (quadPhi a b a)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  push Not at hge
  have hmono := (strictMonoOn_quadPhi_Iic hab).monotoneOn (lowerBranchInv_le hy₂)
    (lowerBranchInv_le hy₁) hge
  rw [quadPhi_lowerBranchInv hy₁, quadPhi_lowerBranchInv hy₂] at hmono
  linarith

theorem continuousOn_lowerBranchInv {a b : ℝ} (hab : a < b) :
    ContinuousOn (lowerBranchInv a b) (Iic (quadPhi a b a)) := by
  let f : Iic a → Iic (quadPhi a b a) := fun u ↦
    ⟨quadPhi a b u.1, (strictMonoOn_quadPhi_Iic hab).monotoneOn u.2 le_rfl u.2⟩
  have hf_strict : StrictMono f := fun u v huv ↦ strictMonoOn_quadPhi_Iic hab u.2 v.2 huv
  have hf_surj : Function.Surjective f := fun y ↦
    ⟨⟨lowerBranchInv a b y.1, lowerBranchInv_le y.2⟩, Subtype.ext (quadPhi_lowerBranchInv y.2)⟩
  let e : Iic a ≃o Iic (quadPhi a b a) := hf_strict.orderIsoOfSurjective f hf_surj
  have hcont_symm : Continuous (fun y : Iic (quadPhi a b a) ↦ (e.symm y : ℝ)) :=
    continuous_subtype_val.comp e.toHomeomorph.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont_symm.congr fun y ↦ ?_
  have h1 : quadPhi a b (e.symm y : ℝ) = y.1 := by
    have h0 : (e (e.symm y) : ℝ) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    exact h0
  exact ((strictMonoOn_quadPhi_Iic hab).injOn (e.symm y).2 (lowerBranchInv_le y.2)
    (h1.trans (quadPhi_lowerBranchInv y.2).symm))

theorem hasDerivAt_lowerBranchInv {a b y : ℝ} (hab : a < b) (hy : y < quadPhi a b a) :
    HasDerivAt (lowerBranchInv a b) (quadD a b (lowerBranchInv a b y))⁻¹ y := by
  set u := lowerBranchInv a b y
  have hu_lt : u < a := lowerBranchInv_lt hy
  have hDu : quadD a b u ≠ 0 := (quadD_pos_of_lt hab hu_lt).ne'
  have hcont_at : ContinuousAt (lowerBranchInv a b) y :=
    (continuousOn_lowerBranchInv hab).continuousAt (Iic_mem_nhds hy)
  have hleft : ∀ᶠ z in 𝓝 y, quadPhi a b (lowerBranchInv a b z) = z := by
    filter_upwards [Iio_mem_nhds hy] with z hz
    exact quadPhi_lowerBranchInv hz.le
  have hfg : HasDerivAt (quadPhi a b) (quadD a b u) u := hasDerivAt_quadPhi a b u
  exact HasDerivAt.of_local_left_inverse hcont_at hfg hDu hleft

theorem contDiffAt_lowerBranchInv {a b y : ℝ} (hab : a < b) (hy : y < quadPhi a b a) :
    ContDiffAt ℝ ∞ (lowerBranchInv a b) y := by
  set u := lowerBranchInv a b y
  have hu_lt : u < a := lowerBranchInv_lt hy
  have hDu : quadD a b u ≠ 0 := (quadD_pos_of_lt hab hu_lt).ne'
  have hphi_u : quadPhi a b u = y := quadPhi_lowerBranchInv hy.le
  have hcd : ContDiffAt ℝ ∞ (quadPhi a b) u := (contDiff_quadPhi a b).contDiffAt
  have hsc : HasStrictDerivAt (quadPhi a b) (quadD a b u) u :=
    hcd.hasStrictDerivAt (hasDerivAt_quadPhi a b u) (by simp)
  have hsf := hsc.hasStrictFDerivAt_equiv hDu
  set fLoc := hcd.localInverse hsf.hasFDerivAt (by simp)
  have hfLoc_cd : ContDiffAt ℝ ∞ fLoc y := by
    rw [← hphi_u]
    exact hcd.to_localInverse hsf.hasFDerivAt (by simp)
  have heq : lowerBranchInv a b =ᶠ[𝓝 y] fLoc := by
    have h1 : ∀ᶠ z in 𝓝 y, quadPhi a b (fLoc z) = z := by
      rw [← hphi_u]
      exact (hcd.hasStrictFDerivAt hsf.hasFDerivAt (by simp)).eventually_right_inverse
    have h2 : ContinuousAt fLoc y := hfLoc_cd.continuousAt
    have h3 : fLoc y < a := by
      rw [← hphi_u]
      dsimp only [fLoc]
      rw [hcd.localInverse_apply_image hsf.hasFDerivAt (by simp)]
      exact hu_lt
    filter_upwards [Iio_mem_nhds hy, h1, h2.eventually (Iio_mem_nhds h3)] with z hz hfz hflt
    exact (strictMonoOn_quadPhi_Iic hab).injOn (lowerBranchInv_le hz.le) hflt.le
      ((quadPhi_lowerBranchInv hz.le).trans hfz.symm)
  exact hfLoc_cd.congr_of_eventuallyEq heq

theorem le_upperBranchInv {a b y : ℝ} (hy : quadPhi a b b ≤ y) :
    b ≤ upperBranchInv a b y := by
  classical
  rw [upperBranchInv]
  split_ifs
  exact (exists_upperBranch_preimage hy).choose_spec.1

theorem quadPhi_upperBranchInv {a b y : ℝ} (hy : quadPhi a b b ≤ y) :
    quadPhi a b (upperBranchInv a b y) = y := by
  classical
  rw [upperBranchInv]
  split_ifs
  exact (exists_upperBranch_preimage hy).choose_spec.2

theorem upperBranchInv_quadPhi {a b u : ℝ} (hab : a < b) (hu : b ≤ u) :
    upperBranchInv a b (quadPhi a b u) = u := by
  have hy : quadPhi a b b ≤ quadPhi a b u :=
    (strictMonoOn_quadPhi_Ici hab).monotoneOn le_rfl hu hu
  exact (strictMonoOn_quadPhi_Ici hab).injOn (le_upperBranchInv hy) hu (quadPhi_upperBranchInv hy)

theorem lt_upperBranchInv {a b y : ℝ} (hy : quadPhi a b b < y) :
    b < upperBranchInv a b y := by
  have hge := le_upperBranchInv hy.le
  refine lt_of_le_of_ne hge ?_
  intro heq
  have := quadPhi_upperBranchInv hy.le
  rw [← heq] at this
  linarith

theorem strictMonoOn_upperBranchInv {a b : ℝ} (hab : a < b) :
    StrictMonoOn (upperBranchInv a b) (Ici (quadPhi a b b)) := by
  intro y₁ hy₁ y₂ hy₂ hlt
  by_contra hge
  push Not at hge
  have hmono := (strictMonoOn_quadPhi_Ici hab).monotoneOn (le_upperBranchInv hy₂)
    (le_upperBranchInv hy₁) hge
  rw [quadPhi_upperBranchInv hy₁, quadPhi_upperBranchInv hy₂] at hmono
  linarith

theorem continuousOn_upperBranchInv {a b : ℝ} (hab : a < b) :
    ContinuousOn (upperBranchInv a b) (Ici (quadPhi a b b)) := by
  let f : Ici b → Ici (quadPhi a b b) := fun u ↦
    ⟨quadPhi a b u.1, (strictMonoOn_quadPhi_Ici hab).monotoneOn le_rfl u.2 u.2⟩
  have hf_strict : StrictMono f := fun u v huv ↦ strictMonoOn_quadPhi_Ici hab u.2 v.2 huv
  have hf_surj : Function.Surjective f := fun y ↦
    ⟨⟨upperBranchInv a b y.1, le_upperBranchInv y.2⟩, Subtype.ext (quadPhi_upperBranchInv y.2)⟩
  let e : Ici b ≃o Ici (quadPhi a b b) := hf_strict.orderIsoOfSurjective f hf_surj
  have hcont_symm : Continuous (fun y : Ici (quadPhi a b b) ↦ (e.symm y : ℝ)) :=
    continuous_subtype_val.comp e.toHomeomorph.symm.continuous
  rw [continuousOn_iff_continuous_domRestrict]
  refine hcont_symm.congr fun y ↦ ?_
  have h1 : quadPhi a b (e.symm y : ℝ) = y.1 := by
    have h0 : (e (e.symm y) : ℝ) = y.1 := congrArg Subtype.val (e.apply_symm_apply y)
    exact h0
  exact ((strictMonoOn_quadPhi_Ici hab).injOn (e.symm y).2 (le_upperBranchInv y.2)
    (h1.trans (quadPhi_upperBranchInv y.2).symm))

theorem hasDerivAt_upperBranchInv {a b y : ℝ} (hab : a < b) (hy : quadPhi a b b < y) :
    HasDerivAt (upperBranchInv a b) (quadD a b (upperBranchInv a b y))⁻¹ y := by
  set u := upperBranchInv a b y
  have hu_gt : b < u := lt_upperBranchInv hy
  have hDu : quadD a b u ≠ 0 := (quadD_pos_of_gt hab hu_gt).ne'
  have hcont_at : ContinuousAt (upperBranchInv a b) y :=
    (continuousOn_upperBranchInv hab).continuousAt (Ici_mem_nhds hy)
  have hleft : ∀ᶠ z in 𝓝 y, quadPhi a b (upperBranchInv a b z) = z := by
    filter_upwards [Ioi_mem_nhds hy] with z hz
    exact quadPhi_upperBranchInv hz.le
  have hfg : HasDerivAt (quadPhi a b) (quadD a b u) u := hasDerivAt_quadPhi a b u
  exact HasDerivAt.of_local_left_inverse hcont_at hfg hDu hleft

theorem contDiffAt_upperBranchInv {a b y : ℝ} (hab : a < b) (hy : quadPhi a b b < y) :
    ContDiffAt ℝ ∞ (upperBranchInv a b) y := by
  set u := upperBranchInv a b y
  have hu_gt : b < u := lt_upperBranchInv hy
  have hDu : quadD a b u ≠ 0 := (quadD_pos_of_gt hab hu_gt).ne'
  have hphi_u : quadPhi a b u = y := quadPhi_upperBranchInv hy.le
  have hcd : ContDiffAt ℝ ∞ (quadPhi a b) u := (contDiff_quadPhi a b).contDiffAt
  have hsc : HasStrictDerivAt (quadPhi a b) (quadD a b u) u :=
    hcd.hasStrictDerivAt (hasDerivAt_quadPhi a b u) (by simp)
  have hsf := hsc.hasStrictFDerivAt_equiv hDu
  set fLoc := hcd.localInverse hsf.hasFDerivAt (by simp)
  have hfLoc_cd : ContDiffAt ℝ ∞ fLoc y := by
    rw [← hphi_u]
    exact hcd.to_localInverse hsf.hasFDerivAt (by simp)
  have heq : upperBranchInv a b =ᶠ[𝓝 y] fLoc := by
    have h1 : ∀ᶠ z in 𝓝 y, quadPhi a b (fLoc z) = z := by
      rw [← hphi_u]
      exact (hcd.hasStrictFDerivAt hsf.hasFDerivAt (by simp)).eventually_right_inverse
    have h2 : ContinuousAt fLoc y := hfLoc_cd.continuousAt
    have h3 : b < fLoc y := by
      rw [← hphi_u]
      dsimp only [fLoc]
      rw [hcd.localInverse_apply_image hsf.hasFDerivAt (by simp)]
      exact hu_gt
    filter_upwards [Ioi_mem_nhds hy, h1, h2.eventually (Ioi_mem_nhds h3)] with z hz hfz hfgt
    exact (strictMonoOn_quadPhi_Ici hab).injOn (le_upperBranchInv hz.le) hfgt.le
      ((quadPhi_upperBranchInv hz.le).trans hfz.symm)
  exact hfLoc_cd.congr_of_eventuallyEq heq

/-- The single-valued shock-inserted inverse of `quadPhi a b`: follows the lower branch for
`y < Φ(u_l)` and jumps to the upper branch at `y = Φ(u_l) = Φ(u_r)`. -/
def shockBranchInv (a b y : ℝ) : ℝ :=
  if y < quadPhi a b (shockLeft a b) then lowerBranchInv a b y else upperBranchInv a b y

theorem shockBranchInv_def (a b y : ℝ) :
    shockBranchInv a b y =
      if y < quadPhi a b (shockLeft a b) then lowerBranchInv a b y else upperBranchInv a b y := by
  rfl

theorem shockBranchInv_of_lt {a b y : ℝ} (hy : y < quadPhi a b (shockLeft a b)) :
    shockBranchInv a b y = lowerBranchInv a b y := by
  rw [shockBranchInv, ite_eq_left_iff]
  exact fun h ↦ (h hy).elim

theorem shockBranchInv_of_ge {a b y : ℝ} (hy : quadPhi a b (shockLeft a b) ≤ y) :
    shockBranchInv a b y = upperBranchInv a b y := by
  rw [shockBranchInv, ite_eq_right_iff]
  exact fun h ↦ (not_lt.mpr hy h).elim

theorem quadPhi_shockBranchInv {a b y : ℝ} (hab : a < b) :
    quadPhi a b (shockBranchInv a b y) = y := by
  have hlt : quadPhi a b (shockLeft a b) < quadPhi a b a :=
    strictMonoOn_quadPhi_Iic hab (shockLeft_lt_left hab).le le_rfl (shockLeft_lt_left hab)
  have hgt : quadPhi a b b < quadPhi a b (shockRight a b) :=
    strictMonoOn_quadPhi_Ici hab le_rfl (right_lt_shockRight hab).le (right_lt_shockRight hab)
  rw [← quadPhi_shockLeft_eq_shockRight] at hgt
  by_cases hy : y < quadPhi a b (shockLeft a b)
  · rw [shockBranchInv_of_lt hy]
    exact quadPhi_lowerBranchInv (hy.trans hlt).le
  · push Not at hy
    rw [shockBranchInv_of_ge hy]
    exact quadPhi_upperBranchInv (hgt.le.trans hy)

/-- The single-valued shock-inserted inverse always avoids the negative-diffusivity interval
`(u_l, u_r)` (and in particular `[a, b]`). -/
theorem shockBranchInv_mem_outside_shock {a b y : ℝ} (hab : a < b) :
    shockBranchInv a b y < shockLeft a b ∨ shockRight a b ≤ shockBranchInv a b y := by
  have hlt : quadPhi a b (shockLeft a b) < quadPhi a b a :=
    strictMonoOn_quadPhi_Iic hab (shockLeft_lt_left hab).le le_rfl (shockLeft_lt_left hab)
  have hgt : quadPhi a b b < quadPhi a b (shockRight a b) :=
    strictMonoOn_quadPhi_Ici hab le_rfl (right_lt_shockRight hab).le (right_lt_shockRight hab)
  rw [← quadPhi_shockLeft_eq_shockRight] at hgt
  by_cases hy : y < quadPhi a b (shockLeft a b)
  · left
    rw [shockBranchInv_of_lt hy, ← lowerBranchInv_quadPhi hab (shockLeft_lt_left hab).le]
    exact strictMonoOn_lowerBranchInv hab (hy.trans hlt).le hlt.le hy
  · right
    push Not at hy
    rw [shockBranchInv_of_ge hy, ← upperBranchInv_quadPhi hab (right_lt_shockRight hab).le,
      ← quadPhi_shockLeft_eq_shockRight]
    exact (strictMonoOn_upperBranchInv hab).monotoneOn hgt.le (hgt.le.trans hy) hy

end Papers.arxiv_2309_00204
