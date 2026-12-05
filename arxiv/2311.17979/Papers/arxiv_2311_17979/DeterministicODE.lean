module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cameron Gallinger, Lea Popovic, "Asymmetric
   autocatalytic reactions and their stationary distribution", arXiv:2311.17979,
   https://arxiv.org/abs/2311.17979. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Deterministic ODE and Steady States for the Two-Species Autocatalytic System

This module formalizes the deterministic mass-action ordinary differential equation (ODE) model
and its equilibrium analysis for the two-species open Togashi-Kaneko autocatalytic reaction
network studied in Section 3.2 of Cameron Gallinger and Lea Popovic, *"Asymmetric autocatalytic
reactions and their stationary distribution"* (`arXiv:2311.17979`).

## Main declarations

- `odeRHS`, `IsODESolution`: the two-species deterministic vector field and global solution
  predicate.
- `IsODESolution.hasDerivAt_add`, `IsODESolution.add_eq`: conservation/relaxation law for total
  mass `a₁ + a₂`.
- `symmODESol`, `symmODESol_isODESolution`, `IsODESolution.eq_symmODESol`,
  `odeRHS_symm_fixedPoint_iff`: closed-form solution, uniqueness, and steady state in the
  symmetric case `κ₁ = κ₂`.
- `odeFixedPoint₁`, `odeFixedPoint₂`, `odeFixedPoint₂_def`, `odeFixedPoint_eq_zero`,
  `odeFixedPoint_unique`: explicit formulas, positivity, and uniqueness of the nonnegative steady
  state for arbitrary positive inflow/outflow rates.
- `odeFixedPoint_asymmetry_bounds`, `odeFixedPoint₁_scaled`, `odeFixedPoint_strictAnti_kappa₂`:
  volume-scaled steady-state bounds (`0 < x₁ < V < x₂ < 2 * V`) and strict monotonicity in `κ₂'`
  on `[κ₁', ∞)`.
- `odeFixedPoint_num_1001`, `odeFixedPoint_num_101`, `odeFixedPoint_num_11`, and
  `odeFixedPoint_erratum_contrast`: verified rational intervals for the numerical equilibria at
  `D = 0.01`, `V = 2000`, `κ₁' = 1`, together with a contrast against the unscaled parameter
  substitution.

## Source correspondence

- `CG_paper.tex`, Section 3.2 (lines 473-485 and 530): deterministic ODE system, symmetric linear
  ODE and steady state `(V, V)`, monotonicity of the asymmetric steady state as `κ₂'` increases,
  and numerical equilibria at `D = 0.01`, `V = 2000`, `κ₁' = 1`, `κ₂' ∈ {1.001, 1.01, 1.1}`.

## Formalization Notes

In `CG_paper.tex` Section 3.2 (lines 476-477), the displayed deterministic ODEs write primed
rate symbols `κ'₁, κ'₂, λ'₁, λ'₂, δ'` directly alongside species counts `(a₁, a₂)`. Under the
mass-action volume scaling of Section 3.1 (`κᵢ = κ'ᵢ / V`, `λᵢ = D * V`, `δ = D`), the numerical
fixed points `(1801.96, 2198.04)`, `(763.93, 3236.07)`, and `(97.5, 3902.5)` reported in
Section 3.2 (line 484) solve the system with rates `(κ'₁ / V, κ'₂ / V, D * V, D * V, D)`, whereas
using `(κ'₁, κ'₂, D * V, D * V, D)` gives `x₁ < 5` and using `(κ'₁, κ'₂, D, D, D)` gives total
mass `x₁ + x₂ = 2 ≠ 4000` (see `odeFixedPoint_erratum_contrast`).
-/

@[expose] public section

namespace Papers.arxiv_2311_17979

/-- Right-hand side of the deterministic two-species open autocatalytic ODE system with
autocatalytic rates `κ₁, κ₂`, inflow rates `lam₁, lam₂`, and outflow rate `δ`. -/
def odeRHS (κ₁ κ₂ lam₁ lam₂ δ : ℝ) (a : ℝ × ℝ) : ℝ × ℝ :=
  ((κ₁ - κ₂) * a.1 * a.2 + lam₁ - δ * a.1,
    (κ₂ - κ₁) * a.1 * a.2 + lam₂ - δ * a.2)

/-- Defining equation for `odeRHS`. -/
theorem odeRHS_def (κ₁ κ₂ lam₁ lam₂ δ : ℝ) (a : ℝ × ℝ) :
    odeRHS κ₁ κ₂ lam₁ lam₂ δ a =
      ((κ₁ - κ₂) * a.1 * a.2 + lam₁ - δ * a.1,
        (κ₂ - κ₁) * a.1 * a.2 + lam₂ - δ * a.2) :=
  rfl

/-- First coordinate of `odeRHS`. -/
@[simp, grind =]
theorem odeRHS_fst (κ₁ κ₂ lam₁ lam₂ δ : ℝ) (a : ℝ × ℝ) :
    (odeRHS κ₁ κ₂ lam₁ lam₂ δ a).1 = (κ₁ - κ₂) * a.1 * a.2 + lam₁ - δ * a.1 :=
  rfl

/-- Second coordinate of `odeRHS`. -/
@[simp, grind =]
theorem odeRHS_snd (κ₁ κ₂ lam₁ lam₂ δ : ℝ) (a : ℝ × ℝ) :
    (odeRHS κ₁ κ₂ lam₁ lam₂ δ a).2 = (κ₂ - κ₁) * a.1 * a.2 + lam₂ - δ * a.2 :=
  rfl

/-- Swapping the two species exchanges the two coordinates of `odeRHS`. -/
theorem odeRHS_swap (κ₁ κ₂ lam₁ lam₂ δ x₁ x₂ : ℝ) :
    odeRHS κ₂ κ₁ lam₂ lam₁ δ (x₂, x₁) =
      ((odeRHS κ₁ κ₂ lam₁ lam₂ δ (x₁, x₂)).2,
        (odeRHS κ₁ κ₂ lam₁ lam₂ δ (x₁, x₂)).1) := by
  simp only [odeRHS_def]
  ext <;> ring

/-- Global solution predicate for the deterministic two-species autocatalytic ODE system on `ℝ`. -/
def IsODESolution (κ₁ κ₂ lam₁ lam₂ δ : ℝ) (a₁ a₂ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ,
    HasDerivAt a₁ (odeRHS κ₁ κ₂ lam₁ lam₂ δ (a₁ t, a₂ t)).1 t ∧
      HasDerivAt a₂ (odeRHS κ₁ κ₂ lam₁ lam₂ δ (a₁ t, a₂ t)).2 t

/-- Unfolded characterization of `IsODESolution`. -/
theorem isODESolution_iff (κ₁ κ₂ lam₁ lam₂ δ : ℝ) (a₁ a₂ : ℝ → ℝ) :
    IsODESolution κ₁ κ₂ lam₁ lam₂ δ a₁ a₂ ↔
      ∀ t : ℝ,
        HasDerivAt a₁ ((κ₁ - κ₂) * a₁ t * a₂ t + lam₁ - δ * a₁ t) t ∧
          HasDerivAt a₂ ((κ₂ - κ₁) * a₁ t * a₂ t + lam₂ - δ * a₂ t) t :=
  Iff.rfl

/-- Any solution of the autocatalytic ODE has total mass `a₁ + a₂` satisfying the linear ODE
`d/dt (a₁ + a₂) = (lam₁ + lam₂) - δ * (a₁ + a₂)`. -/
theorem IsODESolution.hasDerivAt_add {κ₁ κ₂ lam₁ lam₂ δ : ℝ} {a₁ a₂ : ℝ → ℝ}
    (h : IsODESolution κ₁ κ₂ lam₁ lam₂ δ a₁ a₂) (t : ℝ) :
    HasDerivAt (fun s ↦ a₁ s + a₂ s) ((lam₁ + lam₂) - δ * (a₁ t + a₂ t)) t := by
  have hadd := (h t).1.add (h t).2
  refine hadd.congr_deriv ?_
  simp only [odeRHS_fst, odeRHS_snd]
  ring

private theorem linear_ode_unique {u : ℝ → ℝ} {L δ : ℝ} (hδ : δ ≠ 0)
    (hu : ∀ t : ℝ, HasDerivAt u (L - δ * u t) t) (t : ℝ) :
    u t = (u 0 - L / δ) * Real.exp (-δ * t) + L / δ := by
  let v : ℝ → ℝ := fun s ↦ Real.exp (δ * s) * (u s - L / δ)
  have hv_deriv : ∀ s : ℝ, HasDerivAt v 0 s := by
    intro s
    have hexp : HasDerivAt (fun r ↦ Real.exp (δ * r)) (Real.exp (δ * s) * δ) s := by
      have hlin : HasDerivAt (fun r ↦ δ * r) δ s := by
        simpa using (hasDerivAt_id s).const_mul δ
      exact hlin.exp
    have hsub : HasDerivAt (fun r ↦ u r - L / δ) (L - δ * u s) s :=
      (hu s).sub_const (L / δ)
    have hmul := hexp.mul hsub
    refine hmul.congr_deriv ?_
    have hmulδ : δ * (L / δ) = L := mul_div_cancel₀ L hδ
    calc
      Real.exp (δ * s) * δ * (u s - L / δ) + Real.exp (δ * s) * (L - δ * u s)
          = Real.exp (δ * s) * (L - δ * (L / δ)) := by ring
      _ = 0 := by rw [hmulδ, sub_self, mul_zero]
  have hdiff : Differentiable ℝ v := fun s ↦ (hv_deriv s).differentiableAt
  have hderiv0 : ∀ s : ℝ, deriv v s = 0 := fun s ↦ (hv_deriv s).deriv
  have hv_eq : v t = v 0 := is_const_of_deriv_eq_zero hdiff hderiv0 t 0
  have hv0 : v 0 = u 0 - L / δ := by
    simp [v]
  have hmul : Real.exp (δ * t) * (u t - L / δ) = u 0 - L / δ := by
    simpa [v, hv0] using hv_eq
  have hsub : u t - L / δ = (u 0 - L / δ) * Real.exp (-δ * t) := by
    calc
      u t - L / δ = Real.exp (-δ * t) * (Real.exp (δ * t) * (u t - L / δ)) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
      _ = (u 0 - L / δ) * Real.exp (-δ * t) := by rw [hmul, mul_comm]
  linarith

/-- Closed-form relaxation of total mass `a₁ + a₂` along any solution when `δ ≠ 0`. -/
theorem IsODESolution.add_eq {κ₁ κ₂ lam₁ lam₂ δ : ℝ} {a₁ a₂ : ℝ → ℝ}
    (h : IsODESolution κ₁ κ₂ lam₁ lam₂ δ a₁ a₂) (hδ : δ ≠ 0) (t : ℝ) :
    a₁ t + a₂ t =
      (a₁ 0 + a₂ 0 - (lam₁ + lam₂) / δ) * Real.exp (-δ * t) + (lam₁ + lam₂) / δ :=
  linear_ode_unique hδ h.hasDerivAt_add t

/-- Closed-form solution for a single species in the symmetric autocatalytic ODE (`κ₁ = κ₂`). -/
noncomputable def symmODESol (lam δ c t : ℝ) : ℝ :=
  (c - lam / δ) * Real.exp (-δ * t) + lam / δ

/-- Defining equation for `symmODESol`. -/
theorem symmODESol_def (lam δ c t : ℝ) :
    symmODESol lam δ c t = (c - lam / δ) * Real.exp (-δ * t) + lam / δ :=
  rfl

/-- Initial value of `symmODESol` at `t = 0`. -/
@[simp, grind =]
theorem symmODESol_zero (lam δ c : ℝ) : symmODESol lam δ c 0 = c := by
  simp [symmODESol]

/-- Derivative of `symmODESol` when `δ ≠ 0`. -/
theorem symmODESol_hasDerivAt {lam δ : ℝ} (hδ : δ ≠ 0) (c t : ℝ) :
    HasDerivAt (symmODESol lam δ c) (lam - δ * symmODESol lam δ c t) t := by
  have hlin : HasDerivAt (fun s ↦ -δ * s) (-δ) t := by
    simpa using (hasDerivAt_id t).const_mul (-δ)
  have hexp : HasDerivAt (fun s ↦ (c - lam / δ) * Real.exp (-δ * s) + lam / δ)
      ((c - lam / δ) * (Real.exp (-δ * t) * (-δ))) t :=
    (hlin.exp.const_mul (c - lam / δ)).add_const (lam / δ)
  refine hexp.congr_deriv ?_
  have hmulδ : δ * (lam / δ) = lam := mul_div_cancel₀ lam hδ
  calc
    (c - lam / δ) * (Real.exp (-δ * t) * -δ)
        = δ * (lam / δ) - δ * ((c - lam / δ) * Real.exp (-δ * t) + lam / δ) := by ring
    _ = lam - δ * symmODESol lam δ c t := by rw [hmulδ, symmODESol_def]

/-- The pair `(symmODESol lam₁ δ c₁, symmODESol lam₂ δ c₂)` solves the symmetric ODE when
`δ ≠ 0`. -/
theorem symmODESol_isODESolution {κ lam₁ lam₂ δ : ℝ} (hδ : δ ≠ 0) (c₁ c₂ : ℝ) :
    IsODESolution κ κ lam₁ lam₂ δ (symmODESol lam₁ δ c₁) (symmODESol lam₂ δ c₂) := by
  intro t
  refine ⟨?_, ?_⟩
  · simpa [odeRHS] using symmODESol_hasDerivAt hδ c₁ t
  · simpa [odeRHS] using symmODESol_hasDerivAt hδ c₂ t

/-- Uniqueness of solutions to the symmetric ODE (`κ₁ = κ₂`) matching `(c₁, c₂)` at `t = 0` when
`δ ≠ 0`. -/
theorem IsODESolution.eq_symmODESol {κ lam₁ lam₂ δ : ℝ} {a₁ a₂ : ℝ → ℝ}
    (h : IsODESolution κ κ lam₁ lam₂ δ a₁ a₂) (hδ : δ ≠ 0) {c₁ c₂ : ℝ}
    (hc₁ : a₁ 0 = c₁) (hc₂ : a₂ 0 = c₂) (t : ℝ) :
    a₁ t = symmODESol lam₁ δ c₁ t ∧ a₂ t = symmODESol lam₂ δ c₂ t := by
  have ha₁ : ∀ s : ℝ, HasDerivAt a₁ (lam₁ - δ * a₁ s) s := by
    intro s
    simpa [odeRHS] using (h s).1
  have ha₂ : ∀ s : ℝ, HasDerivAt a₂ (lam₂ - δ * a₂ s) s := by
    intro s
    simpa [odeRHS] using (h s).2
  refine ⟨?_, ?_⟩
  · simpa [symmODESol, hc₁] using linear_ode_unique hδ ha₁ t
  · simpa [symmODESol, hc₂] using linear_ode_unique hδ ha₂ t

/-- Characterization of the fixed point in the symmetric case `κ₁ = κ₂` when `δ ≠ 0`. -/
theorem odeRHS_symm_fixedPoint_iff (κ lam₁ lam₂ δ x₁ x₂ : ℝ) (hδ : δ ≠ 0) :
    odeRHS κ κ lam₁ lam₂ δ (x₁, x₂) = (0, 0) ↔ x₁ = lam₁ / δ ∧ x₂ = lam₂ / δ := by
  simp only [odeRHS_def, sub_self, zero_mul, zero_add, Prod.mk.injEq, sub_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(eq_div_iff hδ).mpr (by linarith), (eq_div_iff hδ).mpr (by linarith)⟩
  · rintro ⟨rfl, rfl⟩
    have h1 : lam₁ = δ * (lam₁ / δ) := (mul_div_cancel₀ lam₁ hδ).symm
    have h2 : lam₂ = δ * (lam₂ / δ) := (mul_div_cancel₀ lam₂ hδ).symm
    exact ⟨h1, h2⟩

/-- Specialization of the symmetric fixed-point characterization to `lam₁ = lam₂ = D * V`,
`δ = D` when `D ≠ 0`. -/
theorem odeRHS_symm_fixedPoint_scaled_iff (κ D V x₁ x₂ : ℝ) (hD : D ≠ 0) :
    odeRHS κ κ (D * V) (D * V) D (x₁, x₂) = (0, 0) ↔ x₁ = V ∧ x₂ = V := by
  rw [odeRHS_symm_fixedPoint_iff κ (D * V) (D * V) D x₁ x₂ hD, mul_div_cancel_left₀ V hD]

/-- Unique nonnegative steady-state value of the first species `a₁` in the two-species open
autocatalytic ODE system. -/
noncomputable def odeFixedPoint₁ (κ₁ κ₂ lam₁ lam₂ δ : ℝ) : ℝ := by
  classical
  exact
    let Δκ := κ₂ - κ₁
    let B := Δκ * (lam₁ + lam₂) / δ + δ
    let disc := B ^ 2 - 4 * Δκ * lam₁
    if κ₁ = κ₂ then lam₁ / δ
    else if κ₁ < κ₂ then (2 * lam₁) / (B + Real.sqrt disc)
    else
      (lam₁ + lam₂) / δ -
        (2 * lam₂) /
          ((-Δκ) * (lam₁ + lam₂) / δ + δ +
            Real.sqrt (((-Δκ) * (lam₁ + lam₂) / δ + δ) ^ 2 - 4 * (-Δκ) * lam₂))

/-- Unique nonnegative steady-state value of the second species `a₂` in the two-species open
autocatalytic ODE system. -/
noncomputable def odeFixedPoint₂ (κ₁ κ₂ lam₁ lam₂ δ : ℝ) : ℝ :=
  (lam₁ + lam₂) / δ - odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ

/-- Defining equation for `odeFixedPoint₂`. -/
theorem odeFixedPoint₂_def (κ₁ κ₂ lam₁ lam₂ δ : ℝ) :
    odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ = (lam₁ + lam₂) / δ - odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ :=
  rfl

/-- Total mass at the steady state `(odeFixedPoint₁, odeFixedPoint₂)`. -/
@[simp, grind =]
theorem odeFixedPoint₁_add_odeFixedPoint₂ (κ₁ κ₂ lam₁ lam₂ δ : ℝ) :
    odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ + odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ = (lam₁ + lam₂) / δ := by
  rw [odeFixedPoint₂_def]
  ring

/-- Symmetric specialization of `odeFixedPoint₁`. -/
@[simp, grind =]
theorem odeFixedPoint₁_symm (κ lam₁ lam₂ δ : ℝ) :
    odeFixedPoint₁ κ κ lam₁ lam₂ δ = lam₁ / δ := by
  classical
  simp [odeFixedPoint₁]

/-- Symmetric specialization of `odeFixedPoint₂` when `δ ≠ 0`. -/
@[simp, grind =]
theorem odeFixedPoint₂_symm (κ lam₁ lam₂ δ : ℝ) (hδ : δ ≠ 0) :
    odeFixedPoint₂ κ κ lam₁ lam₂ δ = lam₂ / δ := by
  rw [odeFixedPoint₂_def, odeFixedPoint₁_symm]
  field_simp [hδ]
  ring

/-- Formula for `odeFixedPoint₁` when `κ₁ < κ₂`. -/
theorem odeFixedPoint₁_of_lt {κ₁ κ₂ lam₁ lam₂ δ : ℝ} (hκ : κ₁ < κ₂) :
    odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ =
      (2 * lam₁) /
        ((κ₂ - κ₁) * (lam₁ + lam₂) / δ + δ +
          Real.sqrt (((κ₂ - κ₁) * (lam₁ + lam₂) / δ + δ) ^ 2 - 4 * (κ₂ - κ₁) * lam₁)) := by
  classical
  have hne : κ₁ ≠ κ₂ := hκ.ne
  simp [odeFixedPoint₁, hne, hκ]

/-- Swapping the two species transforms `odeFixedPoint₂` into `odeFixedPoint₁`. -/
theorem odeFixedPoint₂_eq_swap (κ₁ κ₂ lam₁ lam₂ δ : ℝ) :
    odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ = odeFixedPoint₁ κ₂ κ₁ lam₂ lam₁ δ := by
  classical
  rcases lt_trichotomy κ₁ κ₂ with hlt | rfl | hgt
  · have hne : κ₂ ≠ κ₁ := hlt.ne'
    have hnotlt : ¬ κ₂ < κ₁ := not_lt.mpr hlt.le
    rw [odeFixedPoint₂_def, odeFixedPoint₁_of_lt hlt]
    simp only [odeFixedPoint₁, hne, hnotlt, ↓reduceIte]
    ring_nf
  · simp only [odeFixedPoint₂_def, odeFixedPoint₁_symm]
    by_cases hδ : δ = 0
    · simp [hδ]
    · field_simp [hδ]
      ring
  · have hne : κ₁ ≠ κ₂ := hgt.ne'
    have hnotlt : ¬ κ₁ < κ₂ := not_lt.mpr hgt.le
    rw [odeFixedPoint₂_def, odeFixedPoint₁_of_lt hgt]
    simp only [odeFixedPoint₁, hne, hnotlt, ↓reduceIte]
    ring_nf

private theorem disc_identity (Δκ lam₁ lam₂ δ : ℝ) (hδ : δ ≠ 0) :
    (Δκ * (lam₁ + lam₂) / δ + δ) ^ 2 - 4 * Δκ * lam₁ =
      (Δκ * (lam₂ - lam₁) / δ + δ) ^ 2 + 4 * Δκ ^ 2 * lam₁ * lam₂ / δ ^ 2 := by
  have h1 : Δκ * (lam₁ + lam₂) / δ + δ = (Δκ * (lam₁ + lam₂) + δ ^ 2) / δ := by
    rw [div_add' _ _ _ hδ, sq]
  have h2 : Δκ * (lam₂ - lam₁) / δ + δ = (Δκ * (lam₂ - lam₁) + δ ^ 2) / δ := by
    rw [div_add' _ _ _ hδ, sq]
  rw [h1, h2, div_pow, div_pow]
  apply mul_right_cancel₀ (pow_ne_zero 2 hδ)
  simp only [sub_mul, add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hδ)]
  ring

private theorem disc_sub_sq (Δκ lam₁ lam₂ δ : ℝ) (hδ : δ ≠ 0) :
    (Δκ * (lam₁ + lam₂) / δ + δ) ^ 2 - 4 * Δκ * lam₁ -
      (Δκ * (lam₁ + lam₂) / δ - δ) ^ 2 = 4 * Δκ * lam₂ := by
  have hdiv : δ * (Δκ * (lam₁ + lam₂) / δ) = Δκ * (lam₁ + lam₂) :=
    mul_div_cancel₀ _ hδ
  have hsq :
      (Δκ * (lam₁ + lam₂) / δ + δ) ^ 2 - (Δκ * (lam₁ + lam₂) / δ - δ) ^ 2 =
        4 * (δ * (Δκ * (lam₁ + lam₂) / δ)) := by
    ring
  linarith

private theorem disc_pos {Δκ lam₁ lam₂ δ : ℝ} (hδ : 0 < δ) (hlam₁ : 0 < lam₁)
    (hlam₂ : 0 < lam₂) (hΔ : 0 < Δκ) :
    0 < (Δκ * (lam₁ + lam₂) / δ + δ) ^ 2 - 4 * Δκ * lam₁ := by
  rw [disc_identity Δκ lam₁ lam₂ δ hδ.ne']
  have hsq : 0 ≤ (Δκ * (lam₂ - lam₁) / δ + δ) ^ 2 := sq_nonneg _
  have hrem : 0 < 4 * Δκ ^ 2 * lam₁ * lam₂ / δ ^ 2 := by positivity
  linarith

private theorem odeFixedPoint_eq_zero_of_lt {κ₁ κ₂ lam₁ lam₂ δ : ℝ}
    (hδ : 0 < δ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hκ : κ₁ < κ₂) :
    odeRHS κ₁ κ₂ lam₁ lam₂ δ
        (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ) = (0, 0) ∧
      0 < odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ ∧
      0 < odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ := by
  set Δκ := κ₂ - κ₁
  set B := Δκ * (lam₁ + lam₂) / δ + δ
  set disc := B ^ 2 - 4 * Δκ * lam₁
  have hΔ : 0 < Δκ := sub_pos.mpr hκ
  have hdisc : 0 < disc := disc_pos hδ hlam₁ hlam₂ hΔ
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hsqrt : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc
  have hden : 0 < B + Real.sqrt disc := add_pos hB hsqrt
  have hx₁ : odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ = 2 * lam₁ / (B + Real.sqrt disc) :=
    odeFixedPoint₁_of_lt hκ
  have hx₁_pos : 0 < odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ := by
    rw [hx₁]
    positivity
  have hA_sq : (Δκ * (lam₁ + lam₂) / δ - δ) ^ 2 < disc := by
    have hdiff : disc - (Δκ * (lam₁ + lam₂) / δ - δ) ^ 2 = 4 * Δκ * lam₂ :=
      disc_sub_sq Δκ lam₁ lam₂ δ hδ.ne'
    linarith [show 0 < 4 * Δκ * lam₂ by positivity]
  have hnegA_lt : -(Δκ * (lam₁ + lam₂) / δ - δ) < Real.sqrt disc := by
    by_cases hneg : -(Δκ * (lam₁ + lam₂) / δ - δ) ≤ 0
    · exact hneg.trans_lt hsqrt
    · refine Real.lt_sqrt_of_sq_lt ?_
      have hsq_eq : (-(Δκ * (lam₁ + lam₂) / δ - δ)) ^ 2 = (Δκ * (lam₁ + lam₂) / δ - δ) ^ 2 :=
        neg_sq _
      rw [hsq_eq]
      exact hA_sq
  have hx₁_lt_sum : odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ < (lam₁ + lam₂) / δ := by
    rw [hx₁, div_lt_div_iff₀ hden hδ]
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc.le
    have hpos_sum : 0 < Δκ * (lam₁ + lam₂) / δ - δ + Real.sqrt disc := by linarith
    have hpos_prod :
        0 < δ * (B + Real.sqrt disc) * (Δκ * (lam₁ + lam₂) / δ - δ + Real.sqrt disc) :=
      mul_pos (mul_pos hδ hden) hpos_sum
    have hdiv : δ * (Δκ * (lam₁ + lam₂) / δ) = Δκ * (lam₁ + lam₂) :=
      mul_div_cancel₀ _ hδ.ne'
    have hprod_eq :
        2 * Δκ * ((B + Real.sqrt disc) * (lam₁ + lam₂) - 2 * lam₁ * δ) =
          δ * (B + Real.sqrt disc) * (Δκ * (lam₁ + lam₂) / δ - δ + Real.sqrt disc) := by
      have hB_def : B = Δκ * (lam₁ + lam₂) / δ + δ := rfl
      have h4 : 4 * Δκ * lam₁ = B ^ 2 - Real.sqrt disc ^ 2 := by
        rw [hsq]
        dsimp [disc]
        ring
      calc
        2 * Δκ * ((B + Real.sqrt disc) * (lam₁ + lam₂) - 2 * lam₁ * δ)
            = (B + Real.sqrt disc) * (2 * Δκ * (lam₁ + lam₂)) - δ * (4 * Δκ * lam₁) := by ring
        _ = (B + Real.sqrt disc) * (2 * (δ * (Δκ * (lam₁ + lam₂) / δ))) -
              δ * (B ^ 2 - Real.sqrt disc ^ 2) := by rw [hdiv, h4]; ring
        _ = δ * (B + Real.sqrt disc) * (Δκ * (lam₁ + lam₂) / δ - δ + Real.sqrt disc) := by
            rw [hB_def]; ring
    have hmul_pos : 0 < 2 * Δκ * ((B + Real.sqrt disc) * (lam₁ + lam₂) - 2 * lam₁ * δ) := by
      rw [hprod_eq]
      exact hpos_prod
    have hsub_pos : 0 < (B + Real.sqrt disc) * (lam₁ + lam₂) - 2 * lam₁ * δ := by
      nlinarith
    linarith
  have hx₂_pos : 0 < odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ := by
    rw [odeFixedPoint₂_def]
    exact sub_pos.mpr hx₁_lt_sum
  have hrhs₁ :
      (odeRHS κ₁ κ₂ lam₁ lam₂ δ
        (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ)).1 = 0 := by
    rw [odeRHS_fst, odeFixedPoint₂_def, hx₁]
    have hsq : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc.le
    have hx₁_eq :
        (κ₁ - κ₂) * (2 * lam₁ / (B + Real.sqrt disc)) *
            ((lam₁ + lam₂) / δ - 2 * lam₁ / (B + Real.sqrt disc)) +
            lam₁ - δ * (2 * lam₁ / (B + Real.sqrt disc)) =
          lam₁ * (Real.sqrt disc ^ 2 - disc) / (B + Real.sqrt disc) ^ 2 := by
      have hκ_neg : κ₁ - κ₂ = -Δκ := by dsimp [Δκ]; ring
      rw [hκ_neg]
      dsimp [disc, B]
      field_simp [hδ.ne', hden.ne']
      ring
    rw [hx₁_eq, hsq, sub_self, mul_zero, zero_div]
  have hrhs₂ :
      (odeRHS κ₁ κ₂ lam₁ lam₂ δ
        (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ)).2 = 0 := by
    have hsum :
        (odeRHS κ₁ κ₂ lam₁ lam₂ δ
            (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ)).1 +
          (odeRHS κ₁ κ₂ lam₁ lam₂ δ
            (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ)).2 = 0 := by
      simp only [odeRHS_fst, odeRHS_snd]
      rw [odeFixedPoint₂_def]
      field_simp [hδ.ne']
      ring
    linarith
  refine ⟨Prod.ext hrhs₁ hrhs₂, hx₁_pos, hx₂_pos⟩

/-- The steady state `(odeFixedPoint₁, odeFixedPoint₂)` solves `odeRHS = (0, 0)` and is strictly
positive in both coordinates whenever `0 < δ`, `0 < lam₁`, `0 < lam₂`. -/
theorem odeFixedPoint_eq_zero {κ₁ κ₂ lam₁ lam₂ δ : ℝ}
    (hδ : 0 < δ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) :
    odeRHS κ₁ κ₂ lam₁ lam₂ δ
        (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ) = (0, 0) ∧
      0 < odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ ∧
      0 < odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ := by
  rcases lt_trichotomy κ₁ κ₂ with hlt | rfl | hgt
  · exact odeFixedPoint_eq_zero_of_lt hδ hlam₁ hlam₂ hlt
  · refine ⟨?_, ?_, ?_⟩
    · rw [odeFixedPoint₁_symm, odeFixedPoint₂_symm _ _ _ _ hδ.ne',
        odeRHS_symm_fixedPoint_iff _ _ _ _ _ _ hδ.ne']
      exact ⟨rfl, rfl⟩
    · rw [odeFixedPoint₁_symm]
      exact div_pos hlam₁ hδ
    · rw [odeFixedPoint₂_symm _ _ _ _ hδ.ne']
      exact div_pos hlam₂ hδ
  · have hswap := odeFixedPoint_eq_zero_of_lt hδ hlam₂ hlam₁ hgt
    rw [← odeFixedPoint₂_eq_swap κ₁ κ₂ lam₁ lam₂ δ] at hswap
    have hfp1 : odeFixedPoint₂ κ₂ κ₁ lam₂ lam₁ δ = odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ :=
      odeFixedPoint₂_eq_swap κ₂ κ₁ lam₂ lam₁ δ
    rw [hfp1] at hswap
    rcases hswap with ⟨hrhs, hpos₂, hpos₁⟩
    refine ⟨?_, hpos₁, hpos₂⟩
    rw [odeRHS_swap] at hrhs
    have h2 :
        (odeRHS κ₁ κ₂ lam₁ lam₂ δ
          (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ)).2 = 0 :=
      congrArg Prod.fst hrhs
    have h1 :
        (odeRHS κ₁ κ₂ lam₁ lam₂ δ
          (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ)).1 = 0 :=
      congrArg Prod.snd hrhs
    exact Prod.ext h1 h2

private theorem odeFixedPoint_unique_of_lt {κ₁ κ₂ lam₁ lam₂ δ x₁ x₂ : ℝ}
    (hδ : 0 < δ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂) (hκ : κ₁ < κ₂)
    (hx₂ : 0 ≤ x₂) (hrhs : odeRHS κ₁ κ₂ lam₁ lam₂ δ (x₁, x₂) = (0, 0)) :
    (x₁, x₂) = (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ) := by
  have h1 : (κ₁ - κ₂) * x₁ * x₂ + lam₁ - δ * x₁ = 0 := by
    simpa [odeRHS_fst] using congrArg Prod.fst hrhs
  have h2 : (κ₂ - κ₁) * x₁ * x₂ + lam₂ - δ * x₂ = 0 := by
    simpa [odeRHS_snd] using congrArg Prod.snd hrhs
  have hsum : x₁ + x₂ = (lam₁ + lam₂) / δ := (eq_div_iff hδ.ne').mpr (by linarith)
  have hx₂_eq : x₂ = (lam₁ + lam₂) / δ - x₁ := by linarith
  have hx₁_le : x₁ ≤ (lam₁ + lam₂) / δ := by linarith
  set Δκ := κ₂ - κ₁
  set B := Δκ * (lam₁ + lam₂) / δ + δ
  set disc := B ^ 2 - 4 * Δκ * lam₁
  have hΔ : 0 < Δκ := sub_pos.mpr hκ
  have hdisc : 0 < disc := disc_pos hδ hlam₁ hlam₂ hΔ
  have hB : 0 < B := by
    dsimp [B]
    positivity
  have hsqrt : 0 < Real.sqrt disc := Real.sqrt_pos.mpr hdisc
  have hden : 0 < B + Real.sqrt disc := add_pos hB hsqrt
  have hquad : Δκ * x₁ ^ 2 - B * x₁ + lam₁ = 0 := by
    have hκ_neg : κ₁ - κ₂ = -Δκ := by dsimp [Δκ]; ring
    rw [hx₂_eq, hκ_neg] at h1
    dsimp [B]
    field_simp [hδ.ne'] at h1 ⊢
    linarith
  have hsq : (2 * Δκ * x₁ - B) ^ 2 = Real.sqrt disc ^ 2 := by
    rw [Real.sq_sqrt hdisc.le]
    dsimp [disc]
    nlinarith [hquad]
  have hroot := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hx₁_eq : x₁ = odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ := by
    rw [odeFixedPoint₁_of_lt hκ]
    rcases hroot with hplus | hminus
    · exfalso
      have hA_sq : (Δκ * (lam₁ + lam₂) / δ - δ) ^ 2 < disc := by
        have hdiff : disc - (Δκ * (lam₁ + lam₂) / δ - δ) ^ 2 = 4 * Δκ * lam₂ :=
          disc_sub_sq Δκ lam₁ lam₂ δ hδ.ne'
        linarith [show 0 < 4 * Δκ * lam₂ by positivity]
      have hA_lt : Δκ * (lam₁ + lam₂) / δ - δ < Real.sqrt disc := by
        by_cases hneg : Δκ * (lam₁ + lam₂) / δ - δ ≤ 0
        · exact hneg.trans_lt hsqrt
        · exact Real.lt_sqrt_of_sq_lt hA_sq
      have hcmp : 2 * Δκ * ((lam₁ + lam₂) / δ) < 2 * Δκ * x₁ := by
        calc
          2 * Δκ * ((lam₁ + lam₂) / δ)
              = B + (Δκ * (lam₁ + lam₂) / δ - δ) := by
                dsimp [B]; field_simp [hδ.ne']; ring
          _ < B + Real.sqrt disc := add_lt_add_right hA_lt B
          _ = 2 * Δκ * x₁ := by linarith
      have hgt_sum : (lam₁ + lam₂) / δ < x₁ :=
        lt_of_mul_lt_mul_left hcmp (by positivity)
      linarith
    · have h2Δ : 2 * Δκ * x₁ = B - Real.sqrt disc := by linarith
      have hprod : (B + Real.sqrt disc) * (B - Real.sqrt disc) = 4 * Δκ * lam₁ := by
        have hsq' : Real.sqrt disc ^ 2 = disc := Real.sq_sqrt hdisc.le
        calc
          (B + Real.sqrt disc) * (B - Real.sqrt disc) = B ^ 2 - Real.sqrt disc ^ 2 := by ring
          _ = B ^ 2 - disc := by rw [hsq']
          _ = 4 * Δκ * lam₁ := by dsimp [disc]; ring
      have hcross : x₁ * (B + Real.sqrt disc) = 2 * lam₁ := by
        have hmul : 2 * Δκ * (x₁ * (B + Real.sqrt disc)) = 2 * Δκ * (2 * lam₁) := by
          calc
            2 * Δκ * (x₁ * (B + Real.sqrt disc))
                = (2 * Δκ * x₁) * (B + Real.sqrt disc) := by ring
            _ = (B - Real.sqrt disc) * (B + Real.sqrt disc) := by rw [h2Δ]
            _ = 4 * Δκ * lam₁ := by rw [mul_comm, hprod]
            _ = 2 * Δκ * (2 * lam₁) := by ring
        exact mul_left_cancel₀ (by positivity : 2 * Δκ ≠ 0) hmul
      exact (eq_div_iff hden.ne').mpr hcross
  refine Prod.ext hx₁_eq ?_
  rw [odeFixedPoint₂_def, ← hx₁_eq]
  exact hx₂_eq

/-- Uniqueness of the nonnegative steady state of the two-species open autocatalytic ODE when
`0 < δ`, `0 < lam₁`, `0 < lam₂`. -/
theorem odeFixedPoint_unique {κ₁ κ₂ lam₁ lam₂ δ x₁ x₂ : ℝ}
    (hδ : 0 < δ) (hlam₁ : 0 < lam₁) (hlam₂ : 0 < lam₂)
    (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) (hrhs : odeRHS κ₁ κ₂ lam₁ lam₂ δ (x₁, x₂) = (0, 0)) :
    (x₁, x₂) = (odeFixedPoint₁ κ₁ κ₂ lam₁ lam₂ δ, odeFixedPoint₂ κ₁ κ₂ lam₁ lam₂ δ) := by
  rcases lt_trichotomy κ₁ κ₂ with hlt | rfl | hgt
  · exact odeFixedPoint_unique_of_lt hδ hlam₁ hlam₂ hlt hx₂ hrhs
  · rw [odeRHS_symm_fixedPoint_iff _ _ _ _ _ _ hδ.ne'] at hrhs
    rw [odeFixedPoint₁_symm, odeFixedPoint₂_symm _ _ _ _ hδ.ne']
    exact Prod.ext hrhs.1 hrhs.2
  · have hrhs' : odeRHS κ₂ κ₁ lam₂ lam₁ δ (x₂, x₁) = (0, 0) := by
      rw [odeRHS_swap, hrhs]
    have huniq := odeFixedPoint_unique_of_lt hδ hlam₂ hlam₁ hgt hx₁ hrhs'
    have h1 := congrArg Prod.snd huniq
    have h2 := congrArg Prod.fst huniq
    rw [odeFixedPoint₂_eq_swap] at h1
    rw [← odeFixedPoint₂_eq_swap] at h2
    exact Prod.ext h1 h2

/-- When `κ₁ < κ₂` and `lam₁ = lam₂ = D * V`, `δ = D` (`0 < D`, `0 < V`), the unique positive
steady state satisfies `0 < x₁ < V < x₂ < 2 * V`. -/
theorem odeFixedPoint_asymmetry_bounds {κ₁ κ₂ D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ : κ₁ < κ₂) :
    0 < odeFixedPoint₁ κ₁ κ₂ (D * V) (D * V) D ∧
      odeFixedPoint₁ κ₁ κ₂ (D * V) (D * V) D < V ∧
      V < odeFixedPoint₂ κ₁ κ₂ (D * V) (D * V) D ∧
      odeFixedPoint₂ κ₁ κ₂ (D * V) (D * V) D < 2 * V := by
  have hlam : 0 < D * V := mul_pos hD hV
  obtain ⟨hrhs, hpos₁, hpos₂⟩ := odeFixedPoint_eq_zero hD hlam hlam (κ₁ := κ₁) (κ₂ := κ₂)
  set x₁ := odeFixedPoint₁ κ₁ κ₂ (D * V) (D * V) D
  set x₂ := odeFixedPoint₂ κ₁ κ₂ (D * V) (D * V) D
  have hrhs₁ : (κ₁ - κ₂) * x₁ * x₂ + D * V - D * x₁ = 0 := by
    simpa [odeRHS_fst] using congrArg Prod.fst hrhs
  have hprod : 0 < (κ₂ - κ₁) * x₁ * x₂ :=
    mul_pos (mul_pos (sub_pos.mpr hκ) hpos₁) hpos₂
  have hDx₁ : D * x₁ < D * V := by linarith
  have hx₁_lt : x₁ < V := lt_of_mul_lt_mul_left hDx₁ hD.le
  have hsum : x₁ + x₂ = 2 * V := by
    rw [odeFixedPoint₁_add_odeFixedPoint₂]
    field_simp [hD.ne']
    ring
  refine ⟨hpos₁, hx₁_lt, by linarith, by linarith⟩

private theorem odeFixedPoint₁_scaled_of_le {κ₁' κ₂' D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ : κ₁' ≤ κ₂') :
    odeFixedPoint₁ (κ₁' / V) (κ₂' / V) (D * V) (D * V) D =
      2 * D * V /
        ((2 * (κ₂' - κ₁') + D) + Real.sqrt (4 * (κ₂' - κ₁') ^ 2 + D ^ 2)) := by
  rcases eq_or_lt_of_le hκ with rfl | hlt
  · rw [odeFixedPoint₁_symm, sub_self]
    simp [hD.le]
    field_simp [hD.ne']
    ring
  · have hlt_div : κ₁' / V < κ₂' / V := div_lt_div_of_pos_right hlt hV
    rw [odeFixedPoint₁_of_lt hlt_div]
    have hB : (κ₂' / V - κ₁' / V) * (D * V + D * V) / D + D = 2 * (κ₂' - κ₁') + D := by
      field_simp [hD.ne', hV.ne']
      ring
    have hdisc :
        ((κ₂' / V - κ₁' / V) * (D * V + D * V) / D + D) ^ 2 -
            4 * (κ₂' / V - κ₁' / V) * (D * V) =
          4 * (κ₂' - κ₁') ^ 2 + D ^ 2 := by
      rw [hB]
      field_simp [hV.ne']
      ring
    rw [hdisc, hB]
    ring

/-- Simplified closed form for the scaled first steady-state coordinate when `κ₁' < κ₂'`,
`0 < D`, and `0 < V`. -/
theorem odeFixedPoint₁_scaled {κ₁' κ₂' D V : ℝ}
    (hD : 0 < D) (hV : 0 < V) (hκ : κ₁' < κ₂') :
    odeFixedPoint₁ (κ₁' / V) (κ₂' / V) (D * V) (D * V) D =
      2 * D * V /
        ((2 * (κ₂' - κ₁') + D) + Real.sqrt (4 * (κ₂' - κ₁') ^ 2 + D ^ 2)) :=
  odeFixedPoint₁_scaled_of_le hD hV hκ.le

/-- As `κ₂'` increases on `[κ₁', ∞)` for fixed `0 < D`, `0 < V`, and `κ₁'`, `odeFixedPoint₁`
strictly decreases and `odeFixedPoint₂` strictly increases. -/
theorem odeFixedPoint_strictAnti_kappa₂ {D V : ℝ} (hD : 0 < D) (hV : 0 < V) (κ₁' : ℝ) :
    StrictAntiOn (fun κ₂' ↦ odeFixedPoint₁ (κ₁' / V) (κ₂' / V) (D * V) (D * V) D)
        (Set.Ici κ₁') ∧
      StrictMonoOn (fun κ₂' ↦ odeFixedPoint₂ (κ₁' / V) (κ₂' / V) (D * V) (D * V) D)
        (Set.Ici κ₁') := by
  have hanti :
      StrictAntiOn (fun κ₂' ↦ odeFixedPoint₁ (κ₁' / V) (κ₂' / V) (D * V) (D * V) D)
        (Set.Ici κ₁') := by
    intro a ha b hb hab
    rw [Set.mem_Ici] at ha hb
    dsimp only
    rw [odeFixedPoint₁_scaled_of_le hD hV ha, odeFixedPoint₁_scaled_of_le hD hV hb]
    have hdiff_nonneg : 0 ≤ a - κ₁' := sub_nonneg.mpr ha
    have hdiff_lt : a - κ₁' < b - κ₁' := sub_lt_sub_right hab κ₁'
    have hsq_lt : (a - κ₁') ^ 2 < (b - κ₁') ^ 2 := by nlinarith
    have hrad_lt : 4 * (a - κ₁') ^ 2 + D ^ 2 < 4 * (b - κ₁') ^ 2 + D ^ 2 := by linarith
    have hsqrt_lt :
        Real.sqrt (4 * (a - κ₁') ^ 2 + D ^ 2) < Real.sqrt (4 * (b - κ₁') ^ 2 + D ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hrad_lt
    have hden_pos :
        0 < 2 * (a - κ₁') + D + Real.sqrt (4 * (a - κ₁') ^ 2 + D ^ 2) := by
      have hsqrt_nonneg : 0 ≤ Real.sqrt (4 * (a - κ₁') ^ 2 + D ^ 2) := Real.sqrt_nonneg _
      linarith
    have hden_lt :
        2 * (a - κ₁') + D + Real.sqrt (4 * (a - κ₁') ^ 2 + D ^ 2) <
          2 * (b - κ₁') + D + Real.sqrt (4 * (b - κ₁') ^ 2 + D ^ 2) := by
      linarith
    exact div_lt_div_of_pos_left (by positivity) hden_pos hden_lt
  refine ⟨hanti, ?_⟩
  intro a ha b hb hab
  have h1 := hanti ha hb hab
  simp only [odeFixedPoint₂_def]
  linarith

private theorem sqrt_interval {x lo hi : ℝ} (hhi : 0 < hi)
    (h1 : lo ^ 2 < x) (h2 : x < hi ^ 2) :
    lo < Real.sqrt x ∧ Real.sqrt x < hi :=
  ⟨Real.lt_sqrt_of_sq_lt h1, (Real.sqrt_lt' hhi).mpr h2⟩

private theorem num_steadyState_bounds {κ₂' c r lo hi x₁_lo x₁_hi x₂_lo x₂_hi : ℝ}
    (hκ : 1 < κ₂')
    (hc : c = 2 * (κ₂' - 1) + 1 / 100)
    (hr : r = 4 * (κ₂' - 1) ^ 2 + (1 / 100) ^ 2)
    (hhi : 0 < hi) (hc_nonneg : 0 ≤ c)
    (hx₁_lo_nonneg : 0 ≤ x₁_lo) (hx₁_hi_nonneg : 0 ≤ x₁_hi)
    (hlo_sq : lo ^ 2 < r) (hhi_sq : r < hi ^ 2)
    (h1 : x₁_lo * (c + hi) < 40) (h2 : 40 < x₁_hi * (c + lo))
    (h3 : x₂_lo = 4000 - x₁_hi) (h4 : x₂_hi = 4000 - x₁_lo) :
    x₁_lo < odeFixedPoint₁ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₁ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) < x₁_hi ∧
      x₂_lo < odeFixedPoint₂ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₂ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) < x₂_hi := by
  have hscaled :
      odeFixedPoint₁ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) = 40 / (c + Real.sqrt r) := by
    have h := odeFixedPoint₁_scaled (κ₁' := (1 : ℝ)) (κ₂' := κ₂')
      (D := 1 / 100) (V := 2000) (by norm_num) (by norm_num) hκ
    have h20 : ((1 : ℝ) / 100) * 2000 = 20 := by norm_num
    have h40 : 2 * ((1 : ℝ) / 100) * 2000 = 40 := by norm_num
    rw [h20, h40, ← hc, ← hr] at h
    exact h
  obtain ⟨hs_lo, hs_hi⟩ := sqrt_interval hhi hlo_sq hhi_sq
  have hpos_r : 0 < c + Real.sqrt r := add_pos_of_nonneg_of_pos hc_nonneg (by
    have : 0 ≤ r := le_trans (sq_nonneg lo) hlo_sq.le
    by_cases hr0 : r = 0
    · exfalso; linarith [sq_nonneg lo]
    · exact Real.sqrt_pos.mpr (lt_of_le_of_ne this (Ne.symm hr0)))
  have hx₁_lo : x₁_lo < odeFixedPoint₁ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) := by
    rw [hscaled, lt_div_iff₀ hpos_r]
    have hmul : x₁_lo * (c + Real.sqrt r) ≤ x₁_lo * (c + hi) :=
      mul_le_mul_of_nonneg_left (by linarith) hx₁_lo_nonneg
    linarith
  have hx₁_hi : odeFixedPoint₁ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) < x₁_hi := by
    rw [hscaled, div_lt_iff₀ hpos_r]
    have hmul : x₁_hi * (c + lo) ≤ x₁_hi * (c + Real.sqrt r) :=
      mul_le_mul_of_nonneg_left (by linarith) hx₁_hi_nonneg
    linarith
  have hx₂ :
      odeFixedPoint₂ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) =
        4000 - odeFixedPoint₁ (1 / 2000) (κ₂' / 2000) 20 20 (1 / 100) := by
    rw [odeFixedPoint₂_def]
    norm_num
  refine ⟨hx₁_lo, hx₁_hi, by linarith, by linarith⟩

/-- Verified rational interval for the deterministic steady state at `D = 0.01`, `V = 2000`,
`κ₁' = 1`, `κ₂' = 1.001`. -/
theorem odeFixedPoint_num_1001 :
    1801.95 < odeFixedPoint₁ (1 / 2000) ((1001 / 1000) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₁ (1 / 2000) ((1001 / 1000) / 2000) 20 20 (1 / 100) < 1801.97 ∧
      2198.03 < odeFixedPoint₂ (1 / 2000) ((1001 / 1000) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₂ (1 / 2000) ((1001 / 1000) / 2000) 20 20 (1 / 100) < 2198.05 :=
  num_steadyState_bounds (c := 12 / 1000) (r := 104 / 1000000)
    (lo := 10198 / 1000000) (hi := 101981 / 10000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Verified rational interval for the deterministic steady state at `D = 0.01`, `V = 2000`,
`κ₁' = 1`, `κ₂' = 1.01`. -/
theorem odeFixedPoint_num_101 :
    763.92 < odeFixedPoint₁ (1 / 2000) ((101 / 100) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₁ (1 / 2000) ((101 / 100) / 2000) 20 20 (1 / 100) < 763.94 ∧
      3236.06 < odeFixedPoint₂ (1 / 2000) ((101 / 100) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₂ (1 / 2000) ((101 / 100) / 2000) 20 20 (1 / 100) < 3236.08 :=
  num_steadyState_bounds (c := 3 / 100) (r := 5 / 10000)
    (lo := 223605 / 10000000) (hi := 22361 / 1000000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Verified rational interval for the deterministic steady state at `D = 0.01`, `V = 2000`,
`κ₁' = 1`, `κ₂' = 1.1`. -/
theorem odeFixedPoint_num_11 :
    97.49 < odeFixedPoint₁ (1 / 2000) ((11 / 10) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₁ (1 / 2000) ((11 / 10) / 2000) 20 20 (1 / 100) < 97.51 ∧
      3902.49 < odeFixedPoint₂ (1 / 2000) ((11 / 10) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₂ (1 / 2000) ((11 / 10) / 2000) 20 20 (1 / 100) < 3902.51 :=
  num_steadyState_bounds (c := 21 / 100) (r := 401 / 10000)
    (lo := 20024 / 100000) (hi := 20025 / 100000)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Contrast theorem documenting the parameter-scaling discrepancy in the deterministic ODE:
substituting unscaled `(κ₁', κ₂', D * V, D * V, D)` without the `1 / V` factor gives a steady
state with first coordinate `< 5` (whereas the true mass-action steady state satisfies
`1801.95 < x₁`), and substituting `(κ₁', κ₂', D, D, D)` gives total mass `2 ≠ 4000`. -/
theorem odeFixedPoint_erratum_contrast :
    odeFixedPoint₁ 1 (1001 / 1000) 20 20 (1 / 100) < 5 ∧
      1801.95 < odeFixedPoint₁ (1 / 2000) ((1001 / 1000) / 2000) 20 20 (1 / 100) ∧
      odeFixedPoint₁ 1 (1001 / 1000) (1 / 100) (1 / 100) (1 / 100) +
        odeFixedPoint₂ 1 (1001 / 1000) (1 / 100) (1 / 100) (1 / 100) = 2 ∧
      (2 : ℝ) ≠ 4000 := by
  have hunscaled :
      odeFixedPoint₁ 1 (1001 / 1000) 20 20 (1 / 100) =
        40 / (401 / 100 + Real.sqrt (160001 / 10000)) := by
    rw [odeFixedPoint₁_of_lt (by norm_num)]
    norm_num
  have hsqrt4 : (4 : ℝ) < Real.sqrt (160001 / 10000) :=
    Real.lt_sqrt_of_sq_lt (by norm_num)
  have hlt5 : odeFixedPoint₁ 1 (1001 / 1000) 20 20 (1 / 100) < 5 := by
    rw [hunscaled, div_lt_iff₀ (by linarith)]
    linarith
  have hsum2 :
      odeFixedPoint₁ 1 (1001 / 1000) (1 / 100) (1 / 100) (1 / 100) +
        odeFixedPoint₂ 1 (1001 / 1000) (1 / 100) (1 / 100) (1 / 100) = 2 := by
    rw [odeFixedPoint₁_add_odeFixedPoint₂]
    norm_num
  exact ⟨hlt5, odeFixedPoint_num_1001.1, hsum2, by norm_num⟩

end Papers.arxiv_2311_17979

end
