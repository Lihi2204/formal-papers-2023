module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I V Barashenkov, Frank Smuts, Alexander
   Chernyavsky, "Integrability and trajectory confinement in $\mathcal{PT}$-symmetric waveguide
   arrays", arXiv:2303.14493 (v1), https://arxiv.org/abs/2303.14493, DOI:
   https://doi.org/10.1088/1751-8121/acc3ce. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14493.KerrDimer

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# Fictitious Particle Potential for the Kerr Cross-Stimulated Dimer

Fictitious Newtonian particle energy law, first and second derivatives of `kerrPotential`,
saddle-center bifurcation at `ξ_c = kerrCritXi γ`, unique local minimum `θ^{(1)}(ξ)` and
local maximum `θ^{(2)}(ξ)` on `[0, 2π)` for `ξ > ξ_c`, higher-interval extrema `θ^{(2ℓ+1)}(ξ)`
and `θ^{(2ℓ+2)}(ξ)`, monotonicity and derivative of the barrier height `U_ξ(θ^{(2)}(ξ))`,
asymptotic limits as `ξ → ∞` and `ξ → ξ_c⁺`, and barrier comparison inequalities under
standard Lean axioms.

## Main declarations

- `kerrPotential_energy_law`, `kerrPotential_energy_law_deriv`: Newtonian energy conservation law
  `θ'² + U_ξ(θ) = R²` on the Bloch sphere.
- `hasDerivAt_kerrPotential`, `deriv_kerrPotential_eq_zero_iff`, `kerrPotential_at_crit`,
  `hasDerivAt_deriv_kerrPotential`, `secondDeriv_kerrPotential_at_crit`: derivatives, critical
  point equation, critical values, and second derivative formula.
- `kerrCritAux`, `kerrPotential_strictAntiOn_of_lt_critXi`, `kerrPotential_at_critXi`:
  bifurcation analysis at `ξ_c` and subcritical/critical monotonicity.
- `kerrMinTheta`, `kerrMaxTheta`, `existsUnique_kerrExtrema`: unique extrema on `[0, 2π)` for
  `ξ > ξ_c`, piecewise monotonicity, and trigonometric sign estimates.
- `kerrMinThetaN`, `kerrMaxThetaN`, `kerrExtremaN_on_Ico`: shifted higher-interval extrema and
  recurrences on `[2πℓ, 2π(ℓ+1))`.
- `kerrMaxPotential`, `hasDerivAt_kerrMaxTheta`, `hasDerivAt_kerrMaxPotential`,
  `strictAntiOn_kerrMaxPotential`: barrier height monotonicity and exact derivative.
- `tendsto_kerrMinTheta_atTop`, `tendsto_kerrMaxTheta_atTop`, `tendsto_kerrMaxPotential_atTop`,
  `tendsto_kerrMaxPotential_nhdsWithin_critXi`, `inv_one_add_sq_lt_kerrMaxPotential`,
  `kerrMaxPotential_lt_kerrPotential_zero`, `kerrMaxPotential_one_lt_kerrPotential_two_pi`,
  `inv_one_add_sq_lt_kerrPotential_two_pi`: asymptotic limits and barrier bounds.

## Source correspondence (`arXiv:2303.14493v1`, `BARASHENKOV_JPhysA_118177_CLEAN.tex`)

- Section 3.3 (L627–796): energy law `\eqref{PhasPor}`, potential `\eqref{J8}`, critical
  value `\eqref{xic}`, critical-point equation `\eqref{J12}`, sign `\eqref{J14}`, critical
  values `\eqref{J10}` and `\eqref{exta}`, second derivative `\eqref{J15}`, signs `\eqref{J17}`
  and `\eqref{J20}`, translation identities `\eqref{J61}`, `\eqref{J64}`, `\eqref{J67}`,
  barrier derivative and limits, and bounds `\eqref{J30}`, `\eqref{J52}`, `\eqref{J53}`,
  `\eqref{J54}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_14493

open Filter Set
open scoped Topology

/-! ### 1. Energy Conservation Law and Potential Derivatives -/

/-- Fictitious particle energy conservation `\eqref{PhasPor}` in algebraic form
`Z(τ)² + U_ξ(θ(τ)) = R²` when `kerrConservedXi γ (η τ) (θ τ) = ξ` and
`X(τ)² + Y(τ)² + Z(τ)² = R²`. -/
theorem kerrPotential_energy_law {γ ξ R τ : ℝ} {η θ Z : ℝ → ℝ}
    (hξ : kerrConservedXi γ (η τ) (θ τ) = ξ)
    (hR : (kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
      (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2 + Z τ ^ 2 = R ^ 2) :
    Z τ ^ 2 + kerrPotential γ ξ (θ τ) = R ^ 2 := by
  have h := kerrPolar_radius_sq_eq_kerrPotential γ (η τ) (θ τ) (Z τ)
  rw [hξ, hR] at h
  linarith

/-- Fictitious particle energy conservation `\eqref{PhasPor}` in derivative form
`(deriv θ τ)² + U_ξ(θ(τ)) = R²` when `HasDerivAt θ (Z τ) τ`. -/
theorem kerrPotential_energy_law_deriv {γ ξ R τ : ℝ} {η θ Z : ℝ → ℝ}
    (hξ : kerrConservedXi γ (η τ) (θ τ) = ξ) (hθ : HasDerivAt θ (Z τ) τ)
    (hR : (kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 +
      (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2 + Z τ ^ 2 = R ^ 2) :
    deriv θ τ ^ 2 + kerrPotential γ ξ (θ τ) = R ^ 2 := by
  rw [hθ.deriv]
  exact kerrPotential_energy_law hξ hR

/-- Energy conservation `(deriv θ τ)² + U_ξ(θ(τ)) = R²` along any global polar ODE solution
with conserved `ξ = kerrConservedXi γ (η τ₀) (θ τ₀)` and initial Bloch-sphere radius `R`. -/
theorem kerrPotential_energy_law_of_kerrPolarODE {γ R τ₀ : ℝ} {η θ Z : ℝ → ℝ}
    (hODE : ∀ τ : ℝ, HasDerivAt η (γ * Z τ) τ ∧ HasDerivAt θ (Z τ) τ ∧
      HasDerivAt Z ((kerrPolarToSpin γ (η τ) (θ τ)).2 + γ *
        ((kerrPolarToSpin γ (η τ) (θ τ)).1 ^ 2 + (kerrPolarToSpin γ (η τ) (θ τ)).2 ^ 2)) τ)
    (hR : (kerrPolarToSpin γ (η τ₀) (θ τ₀)).1 ^ 2 +
      (kerrPolarToSpin γ (η τ₀) (θ τ₀)).2 ^ 2 + Z τ₀ ^ 2 = R ^ 2) (τ : ℝ) :
    deriv θ τ ^ 2 + kerrPotential γ (kerrConservedXi γ (η τ₀) (θ τ₀)) (θ τ) = R ^ 2 := by
  have hξ : kerrConservedXi γ (η τ) (θ τ) = kerrConservedXi γ (η τ₀) (θ τ₀) :=
    kerrConservedXi_const isPreconnected_univ
      (fun t _ ↦ ⟨(hODE t).1.hasDerivWithinAt, (hODE t).2.1.hasDerivWithinAt⟩)
      (mem_univ τ₀) (mem_univ τ)
  have hnorm := norm_sq_eq_of_kerrPolarODE hODE τ₀ τ
  simp only [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two] at hnorm
  exact kerrPotential_energy_law_deriv hξ (hODE τ).2.1 (hnorm.trans hR)

private lemma sin_add_two_kerrBeta (γ θ : ℝ) :
    Real.sin (θ + 2 * kerrBeta γ) =
      (Real.sin (θ + kerrBeta γ) + γ * Real.cos (θ + kerrBeta γ)) / Real.sqrt (1 + γ ^ 2) := by
  rw [show θ + 2 * kerrBeta γ = (θ + kerrBeta γ) + kerrBeta γ by ring, Real.sin_add,
    cos_kerrBeta, sin_kerrBeta]
  ring

private lemma cos_add_two_kerrBeta_add_gamma_sin (γ θ : ℝ) :
    Real.cos (θ + 2 * kerrBeta γ) + γ * Real.sin (θ + 2 * kerrBeta γ) =
      Real.sqrt (1 + γ ^ 2) * Real.cos (θ + kerrBeta γ) := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  rw [show θ + 2 * kerrBeta γ = (θ + kerrBeta γ) + kerrBeta γ by ring,
    Real.cos_add (θ + kerrBeta γ) (kerrBeta γ),
    Real.sin_add (θ + kerrBeta γ) (kerrBeta γ), cos_kerrBeta, sin_kerrBeta]
  field_simp [(Real.sqrt_pos.mpr hpos).ne']
  rw [Real.sq_sqrt hpos.le]
  ring

private lemma hasDerivAt_kerrEta (γ ξ θ : ℝ) : HasDerivAt (kerrEta γ ξ) γ θ := by
  have h : kerrEta γ ξ = fun x ↦ γ * (x + kerrBeta γ) + ξ := by funext x; rw [kerrEta_apply]
  rw [h]
  simpa using (((hasDerivAt_id θ).add_const (kerrBeta γ)).const_mul γ).add_const ξ

/-- Exact derivative of the Kerr fictitious potential `U_ξ(θ)` with respect to `θ`. -/
theorem hasDerivAt_kerrPotential (γ ξ θ : ℝ) :
    HasDerivAt (kerrPotential γ ξ)
      (-2 * Real.exp (-kerrEta γ ξ θ) *
        (γ * Real.exp (-kerrEta γ ξ θ) + Real.sin (θ + 2 * kerrBeta γ))) θ := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hη : HasDerivAt (kerrEta γ ξ) γ θ := hasDerivAt_kerrEta γ ξ θ
  have hexp1 : HasDerivAt (fun x ↦ Real.exp (-2 * kerrEta γ ξ x))
      (Real.exp (-2 * kerrEta γ ξ θ) * (-2 * γ)) θ := by
    convert (hη.const_mul (-2)).exp using 1
  have hexp2 : HasDerivAt (fun x ↦ Real.exp (-kerrEta γ ξ x))
      (Real.exp (-kerrEta γ ξ θ) * (-γ)) θ := hη.neg.exp
  have hcos : HasDerivAt (fun x ↦ Real.cos (x + kerrBeta γ)) (-Real.sin (θ + kerrBeta γ)) θ := by
    simpa using ((hasDerivAt_id θ).add_const (kerrBeta γ)).cos
  have hterm : HasDerivAt
      (fun x ↦ 2 * Real.exp (-kerrEta γ ξ x) * Real.cos (x + kerrBeta γ) / Real.sqrt (1 + γ ^ 2))
      ((2 * (Real.exp (-kerrEta γ ξ θ) * (-γ)) * Real.cos (θ + kerrBeta γ) +
        2 * Real.exp (-kerrEta γ ξ θ) * (-Real.sin (θ + kerrBeta γ))) /
        Real.sqrt (1 + γ ^ 2)) θ :=
    (((hexp2.const_mul 2).mul hcos).div_const _)
  convert ((hasDerivAt_const θ (1 / (1 + γ ^ 2))).add hexp1).add hterm using 1
  · funext x; simp only [Pi.add_apply, kerrPotential_apply]
  · have h2 : Real.exp (-2 * kerrEta γ ξ θ) = Real.exp (-kerrEta γ ξ θ) ^ 2 := by
      rw [← Real.exp_nat_mul]; ring_nf
    rw [h2, sin_add_two_kerrBeta]
    field_simp [(Real.sqrt_pos.mpr hpos).ne']
    ring

/-- Pointwise value of `deriv (kerrPotential γ ξ) θ`. -/
theorem deriv_kerrPotential (γ ξ θ : ℝ) :
    deriv (kerrPotential γ ξ) θ =
      -2 * Real.exp (-kerrEta γ ξ θ) *
        (γ * Real.exp (-kerrEta γ ξ θ) + Real.sin (θ + 2 * kerrBeta γ)) :=
  (hasDerivAt_kerrPotential γ ξ θ).deriv

/-- Critical-point characterization `\eqref{J12}`: `U_ξ'(θ) = 0` if and only if
`sin(θ + 2β) = -γ e^{-η}`. -/
theorem deriv_kerrPotential_eq_zero_iff (γ ξ θ : ℝ) :
    deriv (kerrPotential γ ξ) θ = 0 ↔
      Real.sin (θ + 2 * kerrBeta γ) = -γ * Real.exp (-kerrEta γ ξ θ) := by
  rw [deriv_kerrPotential]
  have hne : -2 * Real.exp (-kerrEta γ ξ θ) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hne h).elim)]
  constructor <;> intro h <;> linarith

/-- Value of the Kerr potential at any critical point `\eqref{J10}`:
if `γ ≠ 0` and `sin(θ + 2β) = -γ e^{-η}`, then `U_ξ(θ) = sin²(θ + β) / γ²`. -/
theorem kerrPotential_at_crit {γ ξ θ : ℝ} (hγ : γ ≠ 0)
    (hcrit : Real.sin (θ + 2 * kerrBeta γ) = -γ * Real.exp (-kerrEta γ ξ θ)) :
    kerrPotential γ ξ θ = Real.sin (θ + kerrBeta γ) ^ 2 / γ ^ 2 := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hexp : Real.exp (-kerrEta γ ξ θ) = -Real.sin (θ + 2 * kerrBeta γ) / γ := by
    rw [hcrit]; field_simp [hγ]
  have hexp2 : Real.exp (-2 * kerrEta γ ξ θ) = Real.exp (-kerrEta γ ξ θ) ^ 2 := by
    rw [← Real.exp_nat_mul]; ring_nf
  rw [kerrPotential_apply, hexp2, hexp, sin_add_two_kerrBeta]
  field_simp [hγ, hpos.ne', hsq]
  rw [Real.sq_sqrt hpos.le]
  have hpyth : Real.sin (θ + kerrBeta γ) ^ 2 = 1 - Real.cos (θ + kerrBeta γ) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (θ + kerrBeta γ)]
  ring_nf
  rw [hpyth]
  ring

/-- Convenience form of `kerrPotential_at_crit` taking `deriv (kerrPotential γ ξ) θ = 0`. -/
theorem kerrPotential_at_deriv_eq_zero {γ ξ θ : ℝ} (hγ : γ ≠ 0)
    (hcrit : deriv (kerrPotential γ ξ) θ = 0) :
    kerrPotential γ ξ θ = Real.sin (θ + kerrBeta γ) ^ 2 / γ ^ 2 :=
  kerrPotential_at_crit hγ ((deriv_kerrPotential_eq_zero_iff γ ξ θ).mp hcrit)

/-- Exact second derivative of `kerrPotential γ ξ` at every `θ : ℝ`. -/
theorem hasDerivAt_deriv_kerrPotential (γ ξ θ : ℝ) :
    HasDerivAt (deriv (kerrPotential γ ξ))
      (2 * Real.exp (-kerrEta γ ξ θ) *
        (2 * γ ^ 2 * Real.exp (-kerrEta γ ξ θ) +
          γ * Real.sin (θ + 2 * kerrBeta γ) - Real.cos (θ + 2 * kerrBeta γ))) θ := by
  have hη : HasDerivAt (kerrEta γ ξ) γ θ := hasDerivAt_kerrEta γ ξ θ
  have hexp : HasDerivAt (fun x ↦ Real.exp (-kerrEta γ ξ x))
      (Real.exp (-kerrEta γ ξ θ) * (-γ)) θ := hη.neg.exp
  have hsin : HasDerivAt (fun x ↦ Real.sin (x + 2 * kerrBeta γ))
      (Real.cos (θ + 2 * kerrBeta γ)) θ := by
    simpa using ((hasDerivAt_id θ).add_const (2 * kerrBeta γ)).sin
  have hmain := (hexp.const_mul (-2)).mul ((hexp.const_mul γ).add hsin)
  convert hmain using 1
  · funext x; simp only [Pi.mul_apply, Pi.add_apply, deriv_kerrPotential]
  · simp only [Pi.add_apply]; ring

/-- Second derivative of `kerrPotential γ ξ` at a critical point `\eqref{J15}`:
`U_ξ''(θ) = 2 sin(θ + 2β) cos(θ + β) / sin β`. -/
theorem secondDeriv_kerrPotential_at_crit {γ ξ θ : ℝ} (hγ : 0 < γ)
    (hcrit : deriv (kerrPotential γ ξ) θ = 0) :
    deriv (deriv (kerrPotential γ ξ)) θ =
      2 * Real.sin (θ + 2 * kerrBeta γ) * Real.cos (θ + kerrBeta γ) /
        Real.sin (kerrBeta γ) := by
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsq : Real.sqrt (1 + γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have heq := (deriv_kerrPotential_eq_zero_iff γ ξ θ).mp hcrit
  have hexp : Real.exp (-kerrEta γ ξ θ) = -Real.sin (θ + 2 * kerrBeta γ) / γ := by
    rw [heq]; field_simp [hγ.ne']
  rw [(hasDerivAt_deriv_kerrPotential γ ξ θ).deriv, hexp, sin_kerrBeta]
  have hid := cos_add_two_kerrBeta_add_gamma_sin γ θ
  have h1 : Real.cos (θ + 2 * kerrBeta γ) =
      Real.sqrt (1 + γ ^ 2) * Real.cos (θ + kerrBeta γ) - γ * Real.sin (θ + 2 * kerrBeta γ) := by
    linarith
  rw [h1]
  field_simp [hγ.ne', hsq]
  ring

/-! ### 2. Bifurcation at `ξ_c` and Extrema on `[0, 2π)` -/

/-- Positivity of `kerrBeta γ = arctan γ` for `0 < γ`. -/
theorem kerrBeta_pos {γ : ℝ} (hγ : 0 < γ) : 0 < kerrBeta γ := by
  rw [kerrBeta_apply]; exact Real.arctan_pos.mpr hγ

/-- Upper bound `kerrBeta γ < π / 2`. -/
theorem kerrBeta_lt_pi_div_two (γ : ℝ) : kerrBeta γ < Real.pi / 2 := by
  rw [kerrBeta_apply]; exact Real.arctan_lt_pi_div_two γ

/-- Positivity of `cos (kerrBeta γ)`. -/
theorem cos_kerrBeta_pos (γ : ℝ) : 0 < Real.cos (kerrBeta γ) := by
  rw [cos_kerrBeta]; positivity

/-- Positivity of `sin (kerrBeta γ)` for `0 < γ`. -/
theorem sin_kerrBeta_pos {γ : ℝ} (hγ : 0 < γ) : 0 < Real.sin (kerrBeta γ) := by
  rw [sin_kerrBeta]; positivity

/-- Auxiliary function `e^{γ(θ + β)} sin(θ + 2β)` governing the critical-point equation
`U_ξ'(θ) = 0 ↔ kerrCritAux γ θ = -γ e^{-ξ}`. -/
noncomputable def kerrCritAux (γ θ : ℝ) : ℝ :=
  Real.exp (γ * (θ + kerrBeta γ)) * Real.sin (θ + 2 * kerrBeta γ)

theorem kerrCritAux_def :
    kerrCritAux = fun γ θ ↦ Real.exp (γ * (θ + kerrBeta γ)) * Real.sin (θ + 2 * kerrBeta γ) :=
  by rfl

@[simp]
theorem kerrCritAux_apply (γ θ : ℝ) :
    kerrCritAux γ θ = Real.exp (γ * (θ + kerrBeta γ)) * Real.sin (θ + 2 * kerrBeta γ) :=
  by rfl

/-- Factored derivative `U_ξ'(θ) = -2 e^{-2γ(θ+β) - 2ξ} (γ + e^ξ kerrCritAux γ θ)`. -/
theorem deriv_kerrPotential_eq_kerrCritAux (γ ξ θ : ℝ) :
    deriv (kerrPotential γ ξ) θ =
      -2 * Real.exp (-2 * γ * (θ + kerrBeta γ) - 2 * ξ) *
        (γ + Real.exp ξ * kerrCritAux γ θ) := by
  rw [deriv_kerrPotential, kerrCritAux_apply, kerrEta_apply]
  have hexp1 : Real.exp (-2 * γ * (θ + kerrBeta γ) - 2 * ξ) =
      Real.exp (-(γ * (θ + kerrBeta γ) + ξ)) * Real.exp (-(γ * (θ + kerrBeta γ) + ξ)) := by
    rw [← Real.exp_add]; congr 1; ring
  have hexp2 : Real.exp (-(γ * (θ + kerrBeta γ) + ξ)) * Real.exp ξ *
      Real.exp (γ * (θ + kerrBeta γ)) = 1 := by
    rw [← Real.exp_add, ← Real.exp_add]; convert Real.exp_zero using 2; ring
  rw [hexp1]
  linear_combination 2 * Real.exp (-(γ * (θ + kerrBeta γ) + ξ)) *
    Real.sin (θ + 2 * kerrBeta γ) * hexp2

/-- Critical-point equivalence in terms of `kerrCritAux`:
`deriv (kerrPotential γ ξ) θ = 0 ↔ kerrCritAux γ θ = -γ e^{-ξ}`. -/
theorem deriv_kerrPotential_eq_zero_iff_kerrCritAux (γ ξ θ : ℝ) :
    deriv (kerrPotential γ ξ) θ = 0 ↔ kerrCritAux γ θ = -γ * Real.exp (-ξ) := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  have hne : -2 * Real.exp (-2 * γ * (θ + kerrBeta γ) - 2 * ξ) ≠ 0 := by positivity
  rw [mul_eq_zero, or_iff_right_of_imp (fun h ↦ (hne h).elim)]
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  constructor <;> intro h
  · linear_combination Real.exp (-ξ) * h - kerrCritAux γ θ * hexp
  · rw [h]; linear_combination -γ * hexp

/-- Exact derivative of `kerrCritAux γ`. -/
theorem hasDerivAt_kerrCritAux (γ θ : ℝ) :
    HasDerivAt (kerrCritAux γ)
      (Real.sqrt (1 + γ ^ 2) * Real.exp (γ * (θ + kerrBeta γ)) * Real.cos (θ + kerrBeta γ))
      θ := by
  have hexp : HasDerivAt (fun x ↦ Real.exp (γ * (x + kerrBeta γ)))
      (Real.exp (γ * (θ + kerrBeta γ)) * γ) θ := by
    simpa using (((hasDerivAt_id θ).add_const (kerrBeta γ)).const_mul γ).exp
  have hsin : HasDerivAt (fun x ↦ Real.sin (x + 2 * kerrBeta γ))
      (Real.cos (θ + 2 * kerrBeta γ)) θ := by
    simpa using ((hasDerivAt_id θ).add_const (2 * kerrBeta γ)).sin
  convert hexp.mul hsin using 1
  · funext x; simp only [Pi.mul_apply, kerrCritAux_apply]
  · have h := cos_add_two_kerrBeta_add_gamma_sin γ θ
    linear_combination -(Real.exp (γ * (θ + kerrBeta γ)) * h)

private lemma continuous_kerrCritAux (γ : ℝ) : Continuous (kerrCritAux γ) :=
  continuous_iff_continuousAt.mpr fun θ ↦ (hasDerivAt_kerrCritAux γ θ).continuousAt

/-- Value of `kerrCritAux γ` at the bifurcation angle `θ_c = 3π/2 - β`. -/
theorem kerrCritAux_at_critTheta (γ : ℝ) :
    kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) =
      -(Real.exp (3 * Real.pi / 2 * γ) / Real.sqrt (1 + γ ^ 2)) := by
  have hsin : Real.sin (3 * Real.pi / 2 - kerrBeta γ + 2 * kerrBeta γ) =
      -Real.cos (kerrBeta γ) := by
    rw [show 3 * Real.pi / 2 - kerrBeta γ + 2 * kerrBeta γ =
      (kerrBeta γ + Real.pi / 2) + Real.pi by ring, Real.sin_add_pi, Real.sin_add_pi_div_two]
  rw [kerrCritAux_apply, show 3 * Real.pi / 2 - kerrBeta γ + kerrBeta γ = 3 * Real.pi / 2 by ring,
    hsin, cos_kerrBeta]
  ring_nf

/-- For `0 < γ`, the critical value `kerrCritAux γ (3π/2 - β)` equals `-γ e^{-ξ_c}`. -/
theorem kerrCritAux_at_critTheta_eq_neg_gamma_exp {γ : ℝ} (hγ : 0 < γ) :
    kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) = -γ * Real.exp (-kerrCritXi γ) := by
  have hpos : 0 < γ * Real.sqrt (1 + γ ^ 2) := by positivity
  rw [kerrCritAux_at_critTheta, kerrCritXi_apply, neg_add, Real.exp_add, Real.exp_neg,
    Real.exp_neg, Real.exp_log hpos]
  field_simp [hpos.ne']
  rw [← Real.exp_add]
  simp

private lemma critTheta_mem_Ioo_pi {γ : ℝ} (hγ : 0 < γ) :
    3 * Real.pi / 2 - kerrBeta γ ∈ Set.Ioo Real.pi (3 * Real.pi / 2) :=
  ⟨by linarith [kerrBeta_lt_pi_div_two γ], by linarith [kerrBeta_pos hγ]⟩

private lemma kerrCritAux_left_end (γ : ℝ) :
    kerrCritAux γ (Real.pi - 2 * kerrBeta γ) = 0 := by
  rw [kerrCritAux_apply, show Real.pi - 2 * kerrBeta γ + 2 * kerrBeta γ = Real.pi by ring,
    Real.sin_pi, mul_zero]

private lemma kerrCritAux_right_end (γ : ℝ) :
    kerrCritAux γ (2 * Real.pi - 2 * kerrBeta γ) = 0 := by
  rw [kerrCritAux_apply, show 2 * Real.pi - 2 * kerrBeta γ + 2 * kerrBeta γ = 2 * Real.pi by ring,
    Real.sin_two_pi, mul_zero]

private lemma kerrCritAux_nonneg_left {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Icc 0 (Real.pi - 2 * kerrBeta γ)) : 0 ≤ kerrCritAux γ θ := by
  rw [kerrCritAux_apply]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · linarith [hθ.1, kerrBeta_pos hγ]
  · linarith [hθ.2]

private lemma kerrCritAux_nonneg_right {γ θ : ℝ}
    (hθ : θ ∈ Set.Icc (2 * Real.pi - 2 * kerrBeta γ) (2 * Real.pi)) : 0 ≤ kerrCritAux γ θ := by
  rw [kerrCritAux_apply, show θ + 2 * kerrBeta γ = (θ + 2 * kerrBeta γ - 2 * Real.pi) +
    (1 : ℤ) * (2 * Real.pi) by push_cast; ring, Real.sin_add_int_mul_two_pi]
  refine mul_nonneg (Real.exp_pos _).le (Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_)
  · linarith [hθ.1]
  · linarith [hθ.2, kerrBeta_lt_pi_div_two γ]

/-- Strict antitonicity of `kerrCritAux γ` on `[π - 2β, 3π/2 - β]` for `0 < γ`. -/
theorem kerrCritAux_strictAntiOn {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (kerrCritAux γ)
      (Set.Icc (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ)) := by
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _)
    (continuous_kerrCritAux γ).continuousOn
    (fun θ _ ↦ (hasDerivAt_kerrCritAux γ θ).hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hcos : Real.cos (θ + kerrBeta γ) < 0 :=
    Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [hθ.1, kerrBeta_lt_pi_div_two γ])
      (by linarith [hθ.2])
  exact mul_neg_of_pos_of_neg (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)) hcos

/-- Strict monotonicity of `kerrCritAux γ` on `[3π/2 - β, 2π - 2β]` for `0 < γ`. -/
theorem kerrCritAux_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (kerrCritAux γ)
      (Set.Icc (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ)) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (continuous_kerrCritAux γ).continuousOn
    (fun θ _ ↦ (hasDerivAt_kerrCritAux γ θ).hasDerivWithinAt) fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have hcos : 0 < Real.cos (θ + kerrBeta γ) := by
    rw [← Real.cos_add_int_mul_two_pi _ (-1)]
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · push_cast; linarith [hθ.1]
    · push_cast; linarith [hθ.2, kerrBeta_pos hγ, Real.pi_pos]
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)) hcos

/-- For `0 < γ`, `kerrCritAux γ` attains its unique global minimum on `[0, 2π]` at
`θ_c = 3π/2 - β`. -/
theorem kerrCritAux_min_on_Icc {γ θ : ℝ} (hγ : 0 < γ) (hθ : θ ∈ Set.Icc 0 (2 * Real.pi))
    (hne : θ ≠ 3 * Real.pi / 2 - kerrBeta γ) :
    kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) < kerrCritAux γ θ := by
  have hβpos := kerrBeta_pos hγ
  have hβlt := kerrBeta_lt_pi_div_two γ
  set θc := 3 * Real.pi / 2 - kerrBeta γ
  have hcrit_neg : kerrCritAux γ θc < 0 := by
    rw [kerrCritAux_at_critTheta]
    exact neg_lt_zero.mpr (div_pos (Real.exp_pos _) (by positivity))
  rcases le_or_gt θ (Real.pi - 2 * kerrBeta γ) with h1 | h1
  · exact hcrit_neg.trans_le (kerrCritAux_nonneg_left hγ ⟨hθ.1, h1⟩)
  · rcases le_or_gt θ (3 * Real.pi / 2 - kerrBeta γ) with h2 | h2
    · exact (kerrCritAux_strictAntiOn hγ) ⟨h1.le, h2⟩
        ⟨by dsimp only [θc]; linarith [Real.pi_pos], le_rfl⟩ (lt_of_le_of_ne h2 hne)
    · rcases lt_or_ge θ (2 * Real.pi - 2 * kerrBeta γ) with h3 | h3
      · exact (kerrCritAux_strictMonoOn hγ) ⟨le_rfl, by linarith⟩ ⟨h2.le, h3.le⟩ h2
      · exact hcrit_neg.trans_le (kerrCritAux_nonneg_right ⟨h3, hθ.2⟩)

private lemma neg_gamma_exp_strictMono {γ : ℝ} (hγ : 0 < γ) :
    StrictMono (fun ξ : ℝ ↦ -γ * Real.exp (-ξ)) := fun _ _ h ↦ by
  have hexp : Real.exp (-_) < Real.exp (-_) := Real.exp_lt_exp.mpr (neg_lt_neg h)
  nlinarith

/-- For `0 < γ` and `ξ < kerrCritXi γ`, `deriv (kerrPotential γ ξ) θ < 0` on `[0, 2π]`. -/
theorem deriv_kerrPotential_neg_of_lt_critXi {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : ξ < kerrCritXi γ)
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) : deriv (kerrPotential γ ξ) θ < 0 := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hmin : kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) ≤ kerrCritAux γ θ := by
    by_cases heq : θ = 3 * Real.pi / 2 - kerrBeta γ
    · rw [heq]
    · exact (kerrCritAux_min_on_Icc hγ hθ heq).le
  have hlt : -γ * Real.exp (-ξ) < kerrCritAux γ θ := by
    calc -γ * Real.exp (-ξ) < -γ * Real.exp (-kerrCritXi γ) := neg_gamma_exp_strictMono hγ hξ
      _ = kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) :=
        (kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ).symm
      _ ≤ kerrCritAux γ θ := hmin
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul : Real.exp ξ * (-γ * Real.exp (-ξ)) < Real.exp ξ * kerrCritAux γ θ :=
    mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul + γ * hexp

/-- For `0 < γ` and `ξ < kerrCritXi γ`, `kerrPotential γ ξ` is strictly decreasing on
`[0, 2π]`. -/
theorem kerrPotential_strictAntiOn_of_lt_critXi {γ ξ : ℝ} (hγ : 0 < γ) (hξ : ξ < kerrCritXi γ) :
    StrictAntiOn (kerrPotential γ ξ) (Set.Icc 0 (2 * Real.pi)) :=
  strictAntiOn_of_deriv_neg (convex_Icc 0 (2 * Real.pi))
    (contDiff_kerrPotential γ ξ).continuous.continuousOn
    fun _ hθ ↦ deriv_kerrPotential_neg_of_lt_critXi hγ hξ (interior_subset hθ)

/-- Bifurcation behavior at `ξ = kerrCritXi γ` `\eqref{exta}`:
`θ_c = 3π/2 - β` is the unique critical point in `[0, 2π)`, `U_{ξ_c}(θ_c) = 1 / γ²`, and
`U_{ξ_c}` remains strictly decreasing on `[0, 2π]`. -/
theorem kerrPotential_at_critXi {γ : ℝ} (hγ : 0 < γ) :
    let θ_c := 3 * Real.pi / 2 - kerrBeta γ
    θ_c ∈ Set.Ico 0 (2 * Real.pi) ∧
      deriv (kerrPotential γ (kerrCritXi γ)) θ_c = 0 ∧
      (∀ θ ∈ Set.Ico 0 (2 * Real.pi),
        deriv (kerrPotential γ (kerrCritXi γ)) θ = 0 → θ = θ_c) ∧
      kerrPotential γ (kerrCritXi γ) θ_c = 1 / γ ^ 2 ∧
      StrictAntiOn (kerrPotential γ (kerrCritXi γ)) (Set.Icc 0 (2 * Real.pi)) := by
  intro θc
  have hmem_Ioo := critTheta_mem_Ioo_pi hγ
  have hmem : θc ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨by dsimp [θc]; linarith [hmem_Ioo.1, Real.pi_pos],
     by dsimp [θc]; linarith [hmem_Ioo.2, Real.pi_pos]⟩
  have hcrit : deriv (kerrPotential γ (kerrCritXi γ)) θc = 0 :=
    (deriv_kerrPotential_eq_zero_iff_kerrCritAux γ (kerrCritXi γ) θc).mpr
      (kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ)
  have huniq : ∀ θ ∈ Set.Icc 0 (2 * Real.pi),
      deriv (kerrPotential γ (kerrCritXi γ)) θ = 0 → θ = θc := fun θ hθ hd ↦ by
    by_contra hne
    have hlt := kerrCritAux_min_on_Icc hγ hθ hne
    rw [deriv_kerrPotential_eq_zero_iff_kerrCritAux,
      ← kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ] at hd
    linarith
  have hval : kerrPotential γ (kerrCritXi γ) θc = 1 / γ ^ 2 := by
    rw [kerrPotential_at_deriv_eq_zero hγ.ne' hcrit,
      show θc + kerrBeta γ = 3 * Real.pi / 2 by simp only [θc]; ring,
      show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  have hderiv_neg : ∀ θ ∈ Set.Icc 0 (2 * Real.pi), θ ≠ θc →
      deriv (kerrPotential γ (kerrCritXi γ)) θ < 0 := fun θ hθ hne ↦ by
    rw [deriv_kerrPotential_eq_kerrCritAux]
    refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
    have hlt : -γ * Real.exp (-kerrCritXi γ) < kerrCritAux γ θ := by
      rw [← kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ]
      exact kerrCritAux_min_on_Icc hγ hθ hne
    have hexp : Real.exp (kerrCritXi γ) * Real.exp (-kerrCritXi γ) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos (kerrCritXi γ))
    linear_combination hmul + γ * hexp
  have hanti1 : StrictAntiOn (kerrPotential γ (kerrCritXi γ)) (Set.Icc 0 θc) :=
    strictAntiOn_of_deriv_neg (convex_Icc 0 θc)
      (contDiff_kerrPotential γ _).continuous.continuousOn
      fun x hx ↦ hderiv_neg x ⟨(interior_subset hx).1, (interior_subset hx).2.trans hmem.2.le⟩
        (by rw [interior_Icc] at hx; exact hx.2.ne)
  have hanti2 : StrictAntiOn (kerrPotential γ (kerrCritXi γ)) (Set.Icc θc (2 * Real.pi)) :=
    strictAntiOn_of_deriv_neg (convex_Icc θc (2 * Real.pi))
      (contDiff_kerrPotential γ _).continuous.continuousOn fun x hx ↦
      hderiv_neg x ⟨hmem.1.trans (interior_subset hx).1, (interior_subset hx).2⟩
        (by rw [interior_Icc] at hx; exact hx.1.ne')
  refine ⟨hmem, hcrit, fun θ hθ hd ↦ huniq θ ⟨hθ.1, hθ.2.le⟩ hd, hval, ?_⟩
  intro x hx y hy hxy
  rcases le_or_gt y θc with hyc | hyc
  · exact hanti1 ⟨hx.1, hxy.le.trans hyc⟩ ⟨hy.1, hyc⟩ hxy
  · rcases le_or_gt x θc with hxc | hxc
    · calc kerrPotential γ (kerrCritXi γ) y
          < kerrPotential γ (kerrCritXi γ) θc := hanti2 ⟨le_rfl, hmem.2.le⟩ ⟨hyc.le, hy.2⟩ hyc
        _ ≤ kerrPotential γ (kerrCritXi γ) x := hanti1.antitoneOn ⟨hx.1, hxc⟩ ⟨hmem.1, le_rfl⟩ hxc
    · exact hanti2 ⟨hxc.le, hx.2⟩ ⟨hyc.le, hy.2⟩ hxy

/-- Unified subcritical-or-critical strict antitonicity on `[0, 2π]` for `ξ ≤ kerrCritXi γ`. -/
theorem kerrPotential_strictAntiOn_of_le_critXi {γ ξ : ℝ} (hγ : 0 < γ) (hξ : ξ ≤ kerrCritXi γ) :
    StrictAntiOn (kerrPotential γ ξ) (Set.Icc 0 (2 * Real.pi)) := by
  rcases lt_or_eq_of_le hξ with hlt | rfl
  · exact kerrPotential_strictAntiOn_of_lt_critXi hγ hlt
  · exact (kerrPotential_at_critXi hγ).2.2.2.2

private lemma existsUnique_kerrMinTheta_aux {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    ∃! θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ),
      kerrCritAux γ θ = -γ * Real.exp (-ξ) := by
  have hac : Real.pi - 2 * kerrBeta γ ≤ 3 * Real.pi / 2 - kerrBeta γ := by
    linarith [kerrBeta_pos hγ, Real.pi_pos]
  have hval_lt : -γ * Real.exp (-ξ) < kerrCritAux γ (Real.pi - 2 * kerrBeta γ) := by
    rw [kerrCritAux_left_end]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
  have hcrit_lt : kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) < -γ * Real.exp (-ξ) := by
    rw [kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ]; exact neg_gamma_exp_strictMono hγ hξ
  obtain ⟨θ, hθmem, hθeq⟩ := intermediate_value_Icc' hac (continuous_kerrCritAux γ).continuousOn
    ⟨hcrit_lt.le, hval_lt.le⟩
  have hθ_ne_a : θ ≠ Real.pi - 2 * kerrBeta γ := by intro h; rw [h] at hθeq; linarith
  have hθ_ne_c : θ ≠ 3 * Real.pi / 2 - kerrBeta γ := by intro h; rw [h] at hθeq; linarith
  refine ⟨θ, ⟨⟨lt_of_le_of_ne hθmem.1 hθ_ne_a.symm, lt_of_le_of_ne hθmem.2 hθ_ne_c⟩, hθeq⟩, ?_⟩
  intro y ⟨hymem, hyeq⟩
  exact (kerrCritAux_strictAntiOn hγ).injOn ⟨hymem.1.le, hymem.2.le⟩ hθmem (hyeq.trans hθeq.symm)

private lemma existsUnique_kerrMaxTheta_aux {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    ∃! θ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ),
      kerrCritAux γ θ = -γ * Real.exp (-ξ) := by
  have hcb : 3 * Real.pi / 2 - kerrBeta γ ≤ 2 * Real.pi - 2 * kerrBeta γ := by
    linarith [kerrBeta_lt_pi_div_two γ]
  have hval_lt : -γ * Real.exp (-ξ) < kerrCritAux γ (2 * Real.pi - 2 * kerrBeta γ) := by
    rw [kerrCritAux_right_end]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
  have hcrit_lt : kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) < -γ * Real.exp (-ξ) := by
    rw [kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ]; exact neg_gamma_exp_strictMono hγ hξ
  obtain ⟨θ, hθmem, hθeq⟩ := intermediate_value_Icc hcb (continuous_kerrCritAux γ).continuousOn
    ⟨hcrit_lt.le, hval_lt.le⟩
  have hθ_ne_c : θ ≠ 3 * Real.pi / 2 - kerrBeta γ := by intro h; rw [h] at hθeq; linarith
  have hθ_ne_b : θ ≠ 2 * Real.pi - 2 * kerrBeta γ := by intro h; rw [h] at hθeq; linarith
  refine ⟨θ, ⟨⟨lt_of_le_of_ne hθmem.1 hθ_ne_c.symm, lt_of_le_of_ne hθmem.2 hθ_ne_b⟩, hθeq⟩, ?_⟩
  intro y ⟨hymem, hyeq⟩
  exact (kerrCritAux_strictMonoOn hγ).injOn ⟨hymem.1.le, hymem.2.le⟩ hθmem (hyeq.trans hθeq.symm)

/-- Local minimum angle `θ^{(1)}(ξ)` of `U_ξ(θ)` in `(π - 2β, 3π/2 - β)` for `ξ > ξ_c`. -/
noncomputable def kerrMinTheta (γ ξ : ℝ) : ℝ :=
  sInf {θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ) |
    kerrCritAux γ θ = -γ * Real.exp (-ξ)}

theorem kerrMinTheta_def :
    kerrMinTheta = fun γ ξ ↦
      sInf {θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ) |
        kerrCritAux γ θ = -γ * Real.exp (-ξ)} := by rfl

/-- Local maximum angle `θ^{(2)}(ξ)` of `U_ξ(θ)` in `(3π/2 - β, 2π - 2β)` for `ξ > ξ_c`. -/
noncomputable def kerrMaxTheta (γ ξ : ℝ) : ℝ :=
  sInf {θ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) |
    kerrCritAux γ θ = -γ * Real.exp (-ξ)}

theorem kerrMaxTheta_def :
    kerrMaxTheta = fun γ ξ ↦
      sInf {θ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) |
        kerrCritAux γ θ = -γ * Real.exp (-ξ)} := by rfl

private lemma kerrMinTheta_spec {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrMinTheta γ ξ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ) ∧
      kerrCritAux γ (kerrMinTheta γ ξ) = -γ * Real.exp (-ξ) := by
  obtain ⟨θ₀, hθ₀, huniq⟩ := existsUnique_kerrMinTheta_aux hγ hξ
  have hset : {θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ) |
      kerrCritAux γ θ = -γ * Real.exp (-ξ)} = {θ₀} := by
    ext θ; exact ⟨fun h ↦ huniq θ h, fun h ↦ h ▸ hθ₀⟩
  rw [kerrMinTheta_def]
  dsimp only
  rw [hset, csInf_singleton]
  exact hθ₀

/-- For `0 < γ` and `ξ > ξ_c`, `kerrMinTheta γ ξ` lies in `(π - 2β, 3π/2 - β)`. -/
theorem kerrMinTheta_mem_Ioo {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrMinTheta γ ξ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ) :=
  (kerrMinTheta_spec hγ hξ).1

/-- For `0 < γ` and `ξ > ξ_c`, `kerrCritAux γ (kerrMinTheta γ ξ) = -γ e^{-ξ}`. -/
theorem kerrCritAux_kerrMinTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrCritAux γ (kerrMinTheta γ ξ) = -γ * Real.exp (-ξ) :=
  (kerrMinTheta_spec hγ hξ).2

/-- For `0 < γ` and `ξ > ξ_c`, `kerrMinTheta γ ξ` is a critical point of `kerrPotential γ ξ`. -/
theorem deriv_kerrPotential_kerrMinTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    deriv (kerrPotential γ ξ) (kerrMinTheta γ ξ) = 0 :=
  (deriv_kerrPotential_eq_zero_iff_kerrCritAux γ ξ _).mpr (kerrCritAux_kerrMinTheta hγ hξ)

/-- Uniqueness of `kerrMinTheta γ ξ` on `(π - 2β, 3π/2 - β)`. -/
theorem eq_kerrMinTheta_of_mem_Ioo {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hθ : θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ))
    (heq : kerrCritAux γ θ = -γ * Real.exp (-ξ)) : θ = kerrMinTheta γ ξ :=
  (existsUnique_kerrMinTheta_aux hγ hξ).unique ⟨hθ, heq⟩ (kerrMinTheta_spec hγ hξ)

private lemma kerrMaxTheta_spec {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrMaxTheta γ ξ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) ∧
      kerrCritAux γ (kerrMaxTheta γ ξ) = -γ * Real.exp (-ξ) := by
  obtain ⟨θ₀, hθ₀, huniq⟩ := existsUnique_kerrMaxTheta_aux hγ hξ
  have hset : {θ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) |
      kerrCritAux γ θ = -γ * Real.exp (-ξ)} = {θ₀} := by
    ext θ; exact ⟨fun h ↦ huniq θ h, fun h ↦ h ▸ hθ₀⟩
  rw [kerrMaxTheta_def]
  dsimp only
  rw [hset, csInf_singleton]
  exact hθ₀

/-- For `0 < γ` and `ξ > ξ_c`, `kerrMaxTheta γ ξ` lies in `(3π/2 - β, 2π - 2β)`. -/
theorem kerrMaxTheta_mem_Ioo {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrMaxTheta γ ξ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) :=
  (kerrMaxTheta_spec hγ hξ).1

/-- For `0 < γ` and `ξ > ξ_c`, `kerrCritAux γ (kerrMaxTheta γ ξ) = -γ e^{-ξ}`. -/
theorem kerrCritAux_kerrMaxTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrCritAux γ (kerrMaxTheta γ ξ) = -γ * Real.exp (-ξ) :=
  (kerrMaxTheta_spec hγ hξ).2

/-- For `0 < γ` and `ξ > ξ_c`, `kerrMaxTheta γ ξ` is a critical point of `kerrPotential γ ξ`. -/
theorem deriv_kerrPotential_kerrMaxTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    deriv (kerrPotential γ ξ) (kerrMaxTheta γ ξ) = 0 :=
  (deriv_kerrPotential_eq_zero_iff_kerrCritAux γ ξ _).mpr (kerrCritAux_kerrMaxTheta hγ hξ)

/-- Uniqueness of `kerrMaxTheta γ ξ` on `(3π/2 - β, 2π - 2β)`. -/
theorem eq_kerrMaxTheta_of_mem_Ioo {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hθ : θ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ))
    (heq : kerrCritAux γ θ = -γ * Real.exp (-ξ)) : θ = kerrMaxTheta γ ξ :=
  (existsUnique_kerrMaxTheta_aux hγ hξ).unique ⟨hθ, heq⟩
    ⟨kerrMaxTheta_mem_Ioo hγ hξ, kerrCritAux_kerrMaxTheta hγ hξ⟩

/-- Ordering `0 < θ^{(1)}(ξ) < θ^{(2)}(ξ) < 2π` for `0 < γ` and `ξ > ξ_c`. -/
theorem kerrMinTheta_lt_kerrMaxTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    0 < kerrMinTheta γ ξ ∧ kerrMinTheta γ ξ < kerrMaxTheta γ ξ ∧
      kerrMaxTheta γ ξ < 2 * Real.pi := by
  have h1 := kerrMinTheta_mem_Ioo hγ hξ
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  have hβpos := kerrBeta_pos hγ
  have hβlt := kerrBeta_lt_pi_div_two γ
  exact ⟨by linarith [h1.1], h1.2.trans h2.1, by linarith [h2.2]⟩

/-- For `0 < γ` and `ξ > ξ_c`, `kerrMinTheta γ ξ` and `kerrMaxTheta γ ξ` are the unique
critical points of `kerrPotential γ ξ` in `[0, 2π]` (hence in `[0, 2π)`). -/
theorem critPoints_kerrPotential_iff {γ ξ θ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ)
    (hθ : θ ∈ Set.Icc 0 (2 * Real.pi)) :
    deriv (kerrPotential γ ξ) θ = 0 ↔ θ = kerrMinTheta γ ξ ∨ θ = kerrMaxTheta γ ξ := by
  constructor
  · intro hd
    have haux := (deriv_kerrPotential_eq_zero_iff_kerrCritAux γ ξ θ).mp hd
    have hneg : kerrCritAux γ θ < 0 := by
      rw [haux]; exact mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
    have hleft : Real.pi - 2 * kerrBeta γ < θ := by
      by_contra! hle
      linarith [kerrCritAux_nonneg_left hγ ⟨hθ.1, hle⟩]
    have hright : θ < 2 * Real.pi - 2 * kerrBeta γ := by
      by_contra! hge
      linarith [kerrCritAux_nonneg_right ⟨hge, hθ.2⟩]
    rcases lt_trichotomy θ (3 * Real.pi / 2 - kerrBeta γ) with hlt | rfl | hgt
    · exact Or.inl (eq_kerrMinTheta_of_mem_Ioo hγ hξ ⟨hleft, hlt⟩ haux)
    · exfalso
      have := kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ
      have hlt' : -γ * Real.exp (-kerrCritXi γ) < -γ * Real.exp (-ξ) :=
        neg_gamma_exp_strictMono hγ hξ
      linarith
    · exact Or.inr (eq_kerrMaxTheta_of_mem_Ioo hγ hξ ⟨hgt, hright⟩ haux)
  · rintro (rfl | rfl)
    · exact deriv_kerrPotential_kerrMinTheta hγ hξ
    · exact deriv_kerrPotential_kerrMaxTheta hγ hξ

private lemma deriv_kerrPotential_pos_of_kerrCritAux_lt {γ ξ θ : ℝ}
    (hlt : kerrCritAux γ θ < -γ * Real.exp (-ξ)) : 0 < deriv (kerrPotential γ ξ) θ := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_pos_of_neg_of_neg (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul - γ * hexp

private lemma deriv_kerrPotential_neg_of_lt_kerrCritAux {γ ξ θ : ℝ}
    (hlt : -γ * Real.exp (-ξ) < kerrCritAux γ θ) : deriv (kerrPotential γ ξ) θ < 0 := by
  rw [deriv_kerrPotential_eq_kerrCritAux]
  refine mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by norm_num) (Real.exp_pos _)) ?_
  have hexp : Real.exp ξ * Real.exp (-ξ) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hmul := mul_lt_mul_of_pos_left hlt (Real.exp_pos ξ)
  linear_combination hmul + γ * hexp

/-- For `0 < γ` and `ξ > ξ_c`, `U_ξ` is strictly decreasing on `[0, θ^{(1)}(ξ)]`. -/
theorem kerrPotential_strictAntiOn_left {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    StrictAntiOn (kerrPotential γ ξ) (Set.Icc 0 (kerrMinTheta γ ξ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (contDiff_kerrPotential γ ξ).continuous.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have h1 := kerrMinTheta_mem_Ioo hγ hξ
  refine deriv_kerrPotential_neg_of_lt_kerrCritAux ?_
  rcases le_or_gt θ (Real.pi - 2 * kerrBeta γ) with hle | hgt
  · have hnonneg := kerrCritAux_nonneg_left hγ ⟨hθ.1.le, hle⟩
    have hneg : -γ * Real.exp (-ξ) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
    linarith
  · rw [← kerrCritAux_kerrMinTheta hγ hξ]
    exact kerrCritAux_strictAntiOn hγ ⟨hgt.le, (hθ.2.trans h1.2).le⟩ ⟨h1.1.le, h1.2.le⟩ hθ.2

/-- For `0 < γ` and `ξ > ξ_c`, `U_ξ` is strictly increasing on `[θ^{(1)}(ξ), θ^{(2)}(ξ)]`. -/
theorem kerrPotential_strictMonoOn_mid {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    StrictMonoOn (kerrPotential γ ξ) (Set.Icc (kerrMinTheta γ ξ) (kerrMaxTheta γ ξ)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (contDiff_kerrPotential γ ξ).continuous.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have h1 := kerrMinTheta_mem_Ioo hγ hξ
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  refine deriv_kerrPotential_pos_of_kerrCritAux_lt ?_
  rcases le_or_gt θ (3 * Real.pi / 2 - kerrBeta γ) with hle | hgt
  · rw [← kerrCritAux_kerrMinTheta hγ hξ]
    exact kerrCritAux_strictAntiOn hγ ⟨h1.1.le, h1.2.le⟩ ⟨h1.1.le.trans hθ.1.le, hle⟩ hθ.1
  · rw [← kerrCritAux_kerrMaxTheta hγ hξ]
    exact kerrCritAux_strictMonoOn hγ ⟨hgt.le, (hθ.2.trans h2.2).le⟩ ⟨h2.1.le, h2.2.le⟩ hθ.2

/-- For `0 < γ` and `ξ > ξ_c`, `U_ξ` is strictly decreasing on `[θ^{(2)}(ξ), 2π]`. -/
theorem kerrPotential_strictAntiOn_right {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    StrictAntiOn (kerrPotential γ ξ) (Set.Icc (kerrMaxTheta γ ξ) (2 * Real.pi)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (contDiff_kerrPotential γ ξ).continuous.continuousOn fun θ hθ ↦ ?_
  rw [interior_Icc] at hθ
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  refine deriv_kerrPotential_neg_of_lt_kerrCritAux ?_
  rcases lt_or_ge θ (2 * Real.pi - 2 * kerrBeta γ) with hlt | hge
  · rw [← kerrCritAux_kerrMaxTheta hγ hξ]
    exact kerrCritAux_strictMonoOn hγ ⟨h2.1.le, h2.2.le⟩ ⟨(h2.1.trans hθ.1).le, hlt.le⟩ hθ.1
  · have hnonneg := kerrCritAux_nonneg_right ⟨hge, hθ.2.le⟩
    have hneg : -γ * Real.exp (-ξ) < 0 :=
      mul_neg_of_neg_of_pos (neg_neg_of_pos hγ) (Real.exp_pos _)
    linarith

private lemma sin_neg_of_mem_Ioo_pi_two_pi {x : ℝ} (hx : x ∈ Set.Ioo Real.pi (2 * Real.pi)) :
    Real.sin x < 0 := by
  rw [← Real.sin_add_int_mul_two_pi _ (-1)]
  refine Real.sin_neg_of_neg_of_neg_pi_lt ?_ ?_ <;> push_cast <;> linarith [hx.1, hx.2]

/-- Sign `\eqref{J14}` at `θ^{(1)}(ξ)`: `sin(θ^{(1)}(ξ) + 2β) < 0`. -/
theorem sin_kerrMinTheta_add_two_beta_neg {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    Real.sin (kerrMinTheta γ ξ + 2 * kerrBeta γ) < 0 := by
  have h1 := kerrMinTheta_mem_Ioo hγ hξ
  exact sin_neg_of_mem_Ioo_pi_two_pi
    ⟨by linarith [h1.1], by linarith [h1.2, kerrBeta_lt_pi_div_two γ]⟩

/-- Sign `\eqref{J14}` at `θ^{(2)}(ξ)`: `sin(θ^{(2)}(ξ) + 2β) < 0`. -/
theorem sin_kerrMaxTheta_add_two_beta_neg {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    Real.sin (kerrMaxTheta γ ξ + 2 * kerrBeta γ) < 0 := by
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  exact sin_neg_of_mem_Ioo_pi_two_pi
    ⟨by linarith [h2.1, kerrBeta_pos hγ, Real.pi_pos], by linarith [h2.2]⟩

/-- Sign at `θ^{(1)}(ξ)`: `cos(θ^{(1)}(ξ) + β) < 0`. -/
theorem cos_kerrMinTheta_add_beta_neg {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    Real.cos (kerrMinTheta γ ξ + kerrBeta γ) < 0 := by
  have h1 := kerrMinTheta_mem_Ioo hγ hξ
  exact Real.cos_neg_of_pi_div_two_lt_of_lt
    (by linarith [h1.1, kerrBeta_lt_pi_div_two γ]) (by linarith [h1.2])

/-- Positive second derivative at the local minimum `θ^{(1)}(ξ)`. -/
theorem secondDeriv_kerrPotential_kerrMinTheta_pos {γ ξ : ℝ} (hγ : 0 < γ)
    (hξ : kerrCritXi γ < ξ) :
    0 < deriv (deriv (kerrPotential γ ξ)) (kerrMinTheta γ ξ) := by
  rw [secondDeriv_kerrPotential_at_crit hγ (deriv_kerrPotential_kerrMinTheta hγ hξ)]
  exact div_pos
    (mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg zero_lt_two
      (sin_kerrMinTheta_add_two_beta_neg hγ hξ)) (cos_kerrMinTheta_add_beta_neg hγ hξ))
    (sin_kerrBeta_pos hγ)

/-- Sign `\eqref{J17}` at `θ^{(2)}(ξ)`: `0 < cos(θ^{(2)}(ξ) + β)`. -/
theorem cos_kerrMaxTheta_add_beta_pos {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    0 < Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) := by
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  rw [← Real.cos_add_int_mul_two_pi _ (-1)]
  refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> push_cast
  · linarith [h2.1]
  · linarith [h2.2, kerrBeta_pos hγ, Real.pi_pos]

/-- Inequality `\eqref{J52}` at `θ^{(2)}(ξ)`: `cos(θ^{(2)}(ξ) + β) < cos β`. -/
theorem cos_kerrMaxTheta_add_beta_lt_cos_beta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) < Real.cos (kerrBeta γ) := by
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  have hβpos := kerrBeta_pos hγ
  have hβlt := kerrBeta_lt_pi_div_two γ
  rw [← Real.cos_two_pi_sub (kerrMaxTheta γ ξ + kerrBeta γ)]
  exact Real.strictAntiOn_cos ⟨hβpos.le, by linarith⟩
    ⟨by linarith [h2.2], by linarith [h2.1]⟩ (by linarith [h2.2])

/-- Sign `\eqref{J20}` at `θ^{(2)}(ξ)`: `sin(θ^{(2)}(ξ) + β) < 0`. -/
theorem sin_kerrMaxTheta_add_beta_neg {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) < 0 := by
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  exact sin_neg_of_mem_Ioo_pi_two_pi
    ⟨by linarith [h2.1, Real.pi_pos], by linarith [h2.2, kerrBeta_pos hγ]⟩

/-- Negative second derivative at the local maximum `θ^{(2)}(ξ)`. -/
theorem secondDeriv_kerrPotential_kerrMaxTheta_neg {γ ξ : ℝ} (hγ : 0 < γ)
    (hξ : kerrCritXi γ < ξ) :
    deriv (deriv (kerrPotential γ ξ)) (kerrMaxTheta γ ξ) < 0 := by
  rw [secondDeriv_kerrPotential_at_crit hγ (deriv_kerrPotential_kerrMaxTheta hγ hξ)]
  exact div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg zero_lt_two
      (sin_kerrMaxTheta_add_two_beta_neg hγ hξ)) (cos_kerrMaxTheta_add_beta_pos hγ hξ))
    (sin_kerrBeta_pos hγ)

/-- Complete characterization of the unique extrema `θ^{(1)}(ξ) < θ^{(2)}(ξ)` on `[0, 2π)` for
`0 < γ` and `ξ > ξ_c`. -/
theorem existsUnique_kerrExtrema {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrMinTheta γ ξ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ) ∧
      kerrMaxTheta γ ξ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) ∧
      0 < kerrMinTheta γ ξ ∧ kerrMinTheta γ ξ < kerrMaxTheta γ ξ ∧
      kerrMaxTheta γ ξ < 2 * Real.pi ∧
      (∀ θ ∈ Set.Ico 0 (2 * Real.pi),
        deriv (kerrPotential γ ξ) θ = 0 ↔ θ = kerrMinTheta γ ξ ∨ θ = kerrMaxTheta γ ξ) ∧
      StrictAntiOn (kerrPotential γ ξ) (Set.Icc 0 (kerrMinTheta γ ξ)) ∧
      StrictMonoOn (kerrPotential γ ξ) (Set.Icc (kerrMinTheta γ ξ) (kerrMaxTheta γ ξ)) ∧
      StrictAntiOn (kerrPotential γ ξ) (Set.Icc (kerrMaxTheta γ ξ) (2 * Real.pi)) ∧
      Real.sin (kerrMinTheta γ ξ + 2 * kerrBeta γ) < 0 ∧
      Real.sin (kerrMaxTheta γ ξ + 2 * kerrBeta γ) < 0 ∧
      Real.cos (kerrMinTheta γ ξ + kerrBeta γ) < 0 ∧
      0 < deriv (deriv (kerrPotential γ ξ)) (kerrMinTheta γ ξ) ∧
      0 < Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) ∧
      Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) < Real.cos (kerrBeta γ) ∧
      Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) < 0 ∧
      deriv (deriv (kerrPotential γ ξ)) (kerrMaxTheta γ ξ) < 0 := by
  have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ
  exact ⟨kerrMinTheta_mem_Ioo hγ hξ, kerrMaxTheta_mem_Ioo hγ hξ, hord.1, hord.2.1, hord.2.2,
    fun θ hθ ↦ critPoints_kerrPotential_iff hγ hξ ⟨hθ.1, hθ.2.le⟩,
    kerrPotential_strictAntiOn_left hγ hξ, kerrPotential_strictMonoOn_mid hγ hξ,
    kerrPotential_strictAntiOn_right hγ hξ,
    sin_kerrMinTheta_add_two_beta_neg hγ hξ, sin_kerrMaxTheta_add_two_beta_neg hγ hξ,
    cos_kerrMinTheta_add_beta_neg hγ hξ, secondDeriv_kerrPotential_kerrMinTheta_pos hγ hξ,
    cos_kerrMaxTheta_add_beta_pos hγ hξ, cos_kerrMaxTheta_add_beta_lt_cos_beta hγ hξ,
    sin_kerrMaxTheta_add_beta_neg hγ hξ, secondDeriv_kerrPotential_kerrMaxTheta_neg hγ hξ⟩

/-! ### 3. Higher-Interval Extrema, Barrier Monotonicity, Limits, and Bounds -/

/-- Shifted local minimum angle `θ^{(2ℓ+1)}(ξ) = θ^{(1)}(ξ + 2πℓγ) + 2πℓ` in
`[2πℓ, 2π(ℓ+1))`. -/
noncomputable def kerrMinThetaN (γ ξ : ℝ) (ℓ : ℕ) : ℝ :=
  kerrMinTheta γ (ξ + 2 * Real.pi * ℓ * γ) + 2 * Real.pi * ℓ

theorem kerrMinThetaN_def :
    kerrMinThetaN = fun γ ξ (ℓ : ℕ) ↦
      kerrMinTheta γ (ξ + 2 * Real.pi * ℓ * γ) + 2 * Real.pi * ℓ := by rfl

@[simp]
theorem kerrMinThetaN_apply (γ ξ : ℝ) (ℓ : ℕ) :
    kerrMinThetaN γ ξ ℓ = kerrMinTheta γ (ξ + 2 * Real.pi * ℓ * γ) + 2 * Real.pi * ℓ := by rfl

/-- Shifted local maximum angle `θ^{(2ℓ+2)}(ξ) = θ^{(2)}(ξ + 2πℓγ) + 2πℓ` in
`[2πℓ, 2π(ℓ+1))`. -/
noncomputable def kerrMaxThetaN (γ ξ : ℝ) (ℓ : ℕ) : ℝ :=
  kerrMaxTheta γ (ξ + 2 * Real.pi * ℓ * γ) + 2 * Real.pi * ℓ

theorem kerrMaxThetaN_def :
    kerrMaxThetaN = fun γ ξ (ℓ : ℕ) ↦
      kerrMaxTheta γ (ξ + 2 * Real.pi * ℓ * γ) + 2 * Real.pi * ℓ := by rfl

@[simp]
theorem kerrMaxThetaN_apply (γ ξ : ℝ) (ℓ : ℕ) :
    kerrMaxThetaN γ ξ ℓ = kerrMaxTheta γ (ξ + 2 * Real.pi * ℓ * γ) + 2 * Real.pi * ℓ := by rfl

theorem kerrMinThetaN_zero (γ ξ : ℝ) : kerrMinThetaN γ ξ 0 = kerrMinTheta γ ξ := by simp

theorem kerrMaxThetaN_zero (γ ξ : ℝ) : kerrMaxThetaN γ ξ 0 = kerrMaxTheta γ ξ := by simp

/-- Recurrence `\eqref{J64}` for shifted local minima:
`θ^{(2ℓ+3)}(ξ) = θ^{(2ℓ+1)}(ξ + 2πγ) + 2π`. -/
theorem kerrMinThetaN_succ (γ ξ : ℝ) (ℓ : ℕ) :
    kerrMinThetaN γ ξ (ℓ + 1) = kerrMinThetaN γ (ξ + 2 * Real.pi * γ) ℓ + 2 * Real.pi := by
  simp only [kerrMinThetaN_apply, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Recurrence `\eqref{J64}` for shifted local maxima:
`θ^{(2ℓ+4)}(ξ) = θ^{(2ℓ+2)}(ξ + 2πγ) + 2π`. -/
theorem kerrMaxThetaN_succ (γ ξ : ℝ) (ℓ : ℕ) :
    kerrMaxThetaN γ ξ (ℓ + 1) = kerrMaxThetaN γ (ξ + 2 * Real.pi * γ) ℓ + 2 * Real.pi := by
  simp only [kerrMaxThetaN_apply, Nat.cast_add, Nat.cast_one]
  ring_nf

/-- Iterated integer translation symmetry `\eqref{J61}`:
`U_ξ(θ + 2πk) = U_{ξ + 2πkγ}(θ)` for all `k : ℤ`. -/
theorem kerrPotential_add_two_pi_mul_int (γ ξ θ : ℝ) (k : ℤ) :
    kerrPotential γ ξ (θ + 2 * Real.pi * k) =
      kerrPotential γ (ξ + 2 * Real.pi * k * γ) θ := by
  simp only [kerrPotential_apply, kerrEta_apply]
  have hcos : Real.cos (θ + 2 * Real.pi * k + kerrBeta γ) = Real.cos (θ + kerrBeta γ) := by
    rw [show θ + 2 * Real.pi * k + kerrBeta γ = (θ + kerrBeta γ) + k * (2 * Real.pi) by ring,
      Real.cos_add_int_mul_two_pi]
  rw [hcos]
  congr 1 <;> ring_nf

/-- Iterated natural-number translation symmetry `\eqref{J61}`:
`U_ξ(θ + 2πℓ) = U_{ξ + 2πℓγ}(θ)` for all `ℓ : ℕ`. -/
theorem kerrPotential_add_two_pi_mul_nat (γ ξ θ : ℝ) (ℓ : ℕ) :
    kerrPotential γ ξ (θ + 2 * Real.pi * ℓ) =
      kerrPotential γ (ξ + 2 * Real.pi * ℓ * γ) θ := by
  simpa using kerrPotential_add_two_pi_mul_int γ ξ θ ℓ

/-- Value identity `\eqref{J67}` for shifted local minima. -/
theorem kerrPotential_kerrMinThetaN_succ (γ ξ : ℝ) (ℓ : ℕ) :
    kerrPotential γ ξ (kerrMinThetaN γ ξ (ℓ + 1)) =
      kerrPotential γ (ξ + 2 * Real.pi * γ) (kerrMinThetaN γ (ξ + 2 * Real.pi * γ) ℓ) := by
  rw [kerrMinThetaN_succ, kerrPotential_add_two_pi]

/-- Value identity `\eqref{J67}` for shifted local maxima. -/
theorem kerrPotential_kerrMaxThetaN_succ (γ ξ : ℝ) (ℓ : ℕ) :
    kerrPotential γ ξ (kerrMaxThetaN γ ξ (ℓ + 1)) =
      kerrPotential γ (ξ + 2 * Real.pi * γ) (kerrMaxThetaN γ (ξ + 2 * Real.pi * γ) ℓ) := by
  rw [kerrMaxThetaN_succ, kerrPotential_add_two_pi]

private lemma deriv_kerrPotential_add_two_pi_mul_int (γ ξ θ : ℝ) (k : ℤ) :
    deriv (kerrPotential γ ξ) (θ + 2 * Real.pi * k) =
      deriv (kerrPotential γ (ξ + 2 * Real.pi * k * γ)) θ := by
  have hfn : (fun x ↦ kerrPotential γ ξ (x + 2 * Real.pi * k)) =
      kerrPotential γ (ξ + 2 * Real.pi * k * γ) := by
    funext x; exact kerrPotential_add_two_pi_mul_int γ ξ x k
  have h1 : HasDerivAt (fun x ↦ kerrPotential γ ξ (x + 2 * Real.pi * k))
      (deriv (kerrPotential γ ξ) (θ + 2 * Real.pi * k)) θ := by
    rw [(hasDerivAt_kerrPotential γ ξ (θ + 2 * Real.pi * k)).deriv]
    convert (hasDerivAt_kerrPotential γ ξ (θ + 2 * Real.pi * k)).comp θ
      ((hasDerivAt_id θ).add_const (2 * Real.pi * k)) using 1
    · funext x; simp only [Function.comp_apply, id_eq]
    · ring
  rw [hfn] at h1
  exact h1.deriv.symm

private lemma secondDeriv_kerrPotential_add_two_pi_mul_int (γ ξ θ : ℝ) (k : ℤ) :
    deriv (deriv (kerrPotential γ ξ)) (θ + 2 * Real.pi * k) =
      deriv (deriv (kerrPotential γ (ξ + 2 * Real.pi * k * γ))) θ := by
  have hfn : (fun x ↦ deriv (kerrPotential γ ξ) (x + 2 * Real.pi * k)) =
      deriv (kerrPotential γ (ξ + 2 * Real.pi * k * γ)) := by
    funext x; exact deriv_kerrPotential_add_two_pi_mul_int γ ξ x k
  have h1 : HasDerivAt (fun x ↦ deriv (kerrPotential γ ξ) (x + 2 * Real.pi * k))
      (deriv (deriv (kerrPotential γ ξ)) (θ + 2 * Real.pi * k)) θ := by
    rw [(hasDerivAt_deriv_kerrPotential γ ξ (θ + 2 * Real.pi * k)).deriv]
    convert (hasDerivAt_deriv_kerrPotential γ ξ (θ + 2 * Real.pi * k)).comp θ
      ((hasDerivAt_id θ).add_const (2 * Real.pi * k)) using 1
    · funext x; simp only [Function.comp_apply, id_eq]
    · ring
  rw [hfn] at h1
  exact h1.deriv.symm

/-- Whenever `0 < γ` and `ξ_c < ξ + 2πℓγ`, `θ^{(2ℓ+1)}(ξ)` and `θ^{(2ℓ+2)}(ξ)` are the unique
critical points (local minimum and local maximum) of `U_ξ` on `[2πℓ, 2π(ℓ+1))`, with piecewise
monotonicity on `[2πℓ, θ^{(2ℓ+1)}]`, `[θ^{(2ℓ+1)}, θ^{(2ℓ+2)}]`, and `[θ^{(2ℓ+2)}, 2π(ℓ+1)]`. -/
theorem kerrExtremaN_on_Ico {γ ξ : ℝ} (hγ : 0 < γ) (ℓ : ℕ)
    (hξ : kerrCritXi γ < ξ + 2 * Real.pi * ℓ * γ) :
    2 * Real.pi * ℓ < kerrMinThetaN γ ξ ℓ ∧
      kerrMinThetaN γ ξ ℓ < kerrMaxThetaN γ ξ ℓ ∧
      kerrMaxThetaN γ ξ ℓ < 2 * Real.pi * (ℓ + 1 : ℕ) ∧
      (∀ θ ∈ Set.Ico (2 * Real.pi * ℓ) (2 * Real.pi * (ℓ + 1 : ℕ)),
        deriv (kerrPotential γ ξ) θ = 0 ↔
          θ = kerrMinThetaN γ ξ ℓ ∨ θ = kerrMaxThetaN γ ξ ℓ) ∧
      StrictAntiOn (kerrPotential γ ξ) (Set.Icc (2 * Real.pi * ℓ) (kerrMinThetaN γ ξ ℓ)) ∧
      StrictMonoOn (kerrPotential γ ξ) (Set.Icc (kerrMinThetaN γ ξ ℓ) (kerrMaxThetaN γ ξ ℓ)) ∧
      StrictAntiOn (kerrPotential γ ξ)
        (Set.Icc (kerrMaxThetaN γ ξ ℓ) (2 * Real.pi * (ℓ + 1 : ℕ))) ∧
      0 < deriv (deriv (kerrPotential γ ξ)) (kerrMinThetaN γ ξ ℓ) ∧
      deriv (deriv (kerrPotential γ ξ)) (kerrMaxThetaN γ ξ ℓ) < 0 := by
  set ξ' := ξ + 2 * Real.pi * ℓ * γ
  have hmain := existsUnique_kerrExtrema hγ hξ
  have h1 := hmain.2.2.1
  have h2 := hmain.2.2.2.1
  have h3 := hmain.2.2.2.2.1
  have hcrit := hmain.2.2.2.2.2.1
  have hanti1 := hmain.2.2.2.2.2.2.1
  have hmono := hmain.2.2.2.2.2.2.2.1
  have hanti2 := hmain.2.2.2.2.2.2.2.2.1
  have hsd1 := hmain.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hsd2 := hmain.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
  have hcast : 2 * Real.pi * ((ℓ + 1 : ℕ) : ℝ) = 2 * Real.pi + 2 * Real.pi * (ℓ : ℕ) := by
    push_cast; ring
  have hd_eq : ∀ θ : ℝ, deriv (kerrPotential γ ξ) θ =
      deriv (kerrPotential γ ξ') (θ - 2 * Real.pi * ℓ) := fun θ ↦ by
    have h := deriv_kerrPotential_add_two_pi_mul_int γ ξ (θ - 2 * Real.pi * ℓ) ℓ
    simpa [sub_add_cancel, ξ'] using h
  have hpot_eq : ∀ θ : ℝ, kerrPotential γ ξ θ =
      kerrPotential γ ξ' (θ - 2 * Real.pi * ℓ) := fun θ ↦ by
    have h := kerrPotential_add_two_pi_mul_nat γ ξ (θ - 2 * Real.pi * ℓ) ℓ
    simpa [sub_add_cancel, ξ'] using h
  refine ⟨by rw [kerrMinThetaN_apply]; dsimp only [ξ'] at h1; linarith,
    by rw [kerrMinThetaN_apply, kerrMaxThetaN_apply]; dsimp only [ξ'] at h2; linarith,
    by rw [kerrMaxThetaN_apply, hcast]; dsimp only [ξ'] at h3; linarith,
    fun θ hθ ↦ ?_, fun x hx y hy hxy ↦ ?_, fun x hx y hy hxy ↦ ?_,
    fun x hx y hy hxy ↦ ?_, ?_, ?_⟩
  · have hsub : θ - 2 * Real.pi * ℓ ∈ Set.Ico 0 (2 * Real.pi) :=
      ⟨by linarith [hθ.1], by rw [hcast] at hθ; linarith [hθ.2]⟩
    rw [hd_eq θ, hcrit _ hsub]
    simp only [kerrMinThetaN_apply, kerrMaxThetaN_apply, ξ']
    constructor <;> rintro (h | h) <;> [left; right; left; right] <;> linarith
  · rw [kerrMinThetaN_apply] at hx hy
    rw [hpot_eq x, hpot_eq y]
    exact hanti1 ⟨by linarith [hx.1], by dsimp only [ξ']; linarith [hx.2]⟩
      ⟨by linarith [hy.1], by dsimp only [ξ']; linarith [hy.2]⟩ (by linarith)
  · rw [kerrMinThetaN_apply, kerrMaxThetaN_apply] at hx hy
    rw [hpot_eq x, hpot_eq y]
    exact hmono ⟨by dsimp only [ξ']; linarith [hx.1], by dsimp only [ξ']; linarith [hx.2]⟩
      ⟨by dsimp only [ξ']; linarith [hy.1], by dsimp only [ξ']; linarith [hy.2]⟩ (by linarith)
  · rw [kerrMaxThetaN_apply] at hx hy
    rw [hpot_eq x, hpot_eq y]
    exact hanti2 ⟨by dsimp only [ξ']; linarith [hx.1], by rw [hcast] at hx; linarith [hx.2]⟩
      ⟨by dsimp only [ξ']; linarith [hy.1], by rw [hcast] at hy; linarith [hy.2]⟩ (by linarith)
  · rw [kerrMinThetaN_apply]
    simpa [ξ'] using
      (secondDeriv_kerrPotential_add_two_pi_mul_int γ ξ (kerrMinTheta γ ξ') ℓ).symm ▸ hsd1
  · rw [kerrMaxThetaN_apply]
    simpa [ξ'] using
      (secondDeriv_kerrPotential_add_two_pi_mul_int γ ξ (kerrMaxTheta γ ξ') ℓ).symm ▸ hsd2

/-- On any shifted interval `[2πk, 2π(k+1)]` (`k : ℤ`) with `ξ + 2πkγ ≤ ξ_c`, `U_ξ` is strictly
decreasing. -/
theorem kerrPotential_strictAntiOn_Icc_int_of_le_critXi {γ ξ : ℝ} (hγ : 0 < γ) (k : ℤ)
    (hξ : ξ + 2 * Real.pi * k * γ ≤ kerrCritXi γ) :
    StrictAntiOn (kerrPotential γ ξ)
      (Set.Icc (2 * Real.pi * k) (2 * Real.pi * (k + 1))) := by
  intro x hx y hy hxy
  have hanti := kerrPotential_strictAntiOn_of_le_critXi hγ hξ
  have hx' : x - 2 * Real.pi * k ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hy' : y - 2 * Real.pi * k ∈ Set.Icc 0 (2 * Real.pi) :=
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hpot : ∀ θ : ℝ, kerrPotential γ ξ θ =
      kerrPotential γ (ξ + 2 * Real.pi * k * γ) (θ - 2 * Real.pi * k) := fun θ ↦ by
    have h := kerrPotential_add_two_pi_mul_int γ ξ (θ - 2 * Real.pi * k) k
    simpa [sub_add_cancel] using h
  rw [hpot x, hpot y]
  exact hanti hx' hy' (by linarith)

/-- Potential barrier height `U_ξ(θ^{(2)}(ξ))` at the local maximum in `[0, 2π)`. -/
noncomputable def kerrMaxPotential (γ ξ : ℝ) : ℝ :=
  kerrPotential γ ξ (kerrMaxTheta γ ξ)

theorem kerrMaxPotential_def :
    kerrMaxPotential = fun γ ξ ↦ kerrPotential γ ξ (kerrMaxTheta γ ξ) := by rfl

@[simp]
theorem kerrMaxPotential_apply (γ ξ : ℝ) :
    kerrMaxPotential γ ξ = kerrPotential γ ξ (kerrMaxTheta γ ξ) := by rfl

/-- Critical-value representation `kerrMaxPotential γ ξ = sin²(θ^{(2)}(ξ) + β) / γ²`. -/
theorem kerrMaxPotential_eq_sin_sq_div {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrMaxPotential γ ξ = Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) ^ 2 / γ ^ 2 :=
  kerrPotential_at_deriv_eq_zero hγ.ne' (deriv_kerrPotential_kerrMaxTheta hγ hξ)

private noncomputable def kerrCritXiOfTheta (γ θ : ℝ) : ℝ :=
  Real.log (-γ / kerrCritAux γ θ)

private lemma kerrCritAux_neg_of_mem_Ioo {γ θ : ℝ}
    (hθ : θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ)) :
    kerrCritAux γ θ < 0 := by
  rw [kerrCritAux_apply]
  exact mul_neg_of_pos_of_neg (Real.exp_pos _)
    (sin_neg_of_mem_Ioo_pi_two_pi ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)

private lemma kerrCritXiOfTheta_kerrMaxTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrCritXiOfTheta γ (kerrMaxTheta γ ξ) = ξ := by
  rw [kerrCritXiOfTheta, kerrCritAux_kerrMaxTheta hγ hξ]
  rw [show -γ / (-γ * Real.exp (-ξ)) = Real.exp ξ by
    field_simp [hγ.ne', (Real.exp_pos (-ξ)).ne']; rw [Real.exp_neg]; field_simp, Real.log_exp]

private lemma kerrCritAux_eq_neg_gamma_exp_critXiOfTheta {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : kerrCritAux γ θ < 0) :
    kerrCritAux γ θ = -γ * Real.exp (-kerrCritXiOfTheta γ θ) := by
  have hpos : 0 < -γ / kerrCritAux γ θ := div_pos_of_neg_of_neg (neg_neg_of_pos hγ) hθ
  rw [kerrCritXiOfTheta, Real.exp_neg, Real.exp_log hpos]
  field_simp [hγ.ne', hθ.ne]

private lemma kerrMaxTheta_kerrCritXiOfTheta {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ)) :
    kerrCritXi γ < kerrCritXiOfTheta γ θ ∧ kerrMaxTheta γ (kerrCritXiOfTheta γ θ) = θ := by
  have hmem : θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) :=
    ⟨by linarith [hθ.1, kerrBeta_pos hγ, Real.pi_pos], hθ.2⟩
  have haux_neg : kerrCritAux γ θ < 0 := kerrCritAux_neg_of_mem_Ioo hmem
  have hlt_aux : kerrCritAux γ (3 * Real.pi / 2 - kerrBeta γ) < kerrCritAux γ θ :=
    (kerrCritAux_strictMonoOn hγ) ⟨le_rfl, by linarith [kerrBeta_lt_pi_div_two γ]⟩
      ⟨hθ.1.le, hθ.2.le⟩ hθ.1
  have haux_eq := kerrCritAux_eq_neg_gamma_exp_critXiOfTheta hγ haux_neg
  rw [kerrCritAux_at_critTheta_eq_neg_gamma_exp hγ, haux_eq] at hlt_aux
  have hξ : kerrCritXi γ < kerrCritXiOfTheta γ θ :=
    (neg_gamma_exp_strictMono hγ).lt_iff_lt.mp hlt_aux
  exact ⟨hξ, (eq_kerrMaxTheta_of_mem_Ioo hγ hξ hθ haux_eq).symm⟩

/-- Strict monotonicity of `kerrMaxTheta γ` on `(ξ_c, ∞)` for `0 < γ`. -/
theorem strictMonoOn_kerrMaxTheta {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (kerrMaxTheta γ) (Set.Ioi (kerrCritXi γ)) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ hlt
  have h1 := kerrMaxTheta_mem_Ioo hγ hξ₁
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ₂
  have haux_lt : kerrCritAux γ (kerrMaxTheta γ ξ₁) < kerrCritAux γ (kerrMaxTheta γ ξ₂) := by
    rw [kerrCritAux_kerrMaxTheta hγ hξ₁, kerrCritAux_kerrMaxTheta hγ hξ₂]
    exact neg_gamma_exp_strictMono hγ hlt
  exact (kerrCritAux_strictMonoOn hγ).lt_iff_lt
    ⟨h1.1.le, h1.2.le⟩ ⟨h2.1.le, h2.2.le⟩ |>.mp haux_lt

private lemma hasDerivAt_kerrCritXiOfTheta {γ θ : ℝ} (hγ : 0 < γ)
    (hθ : θ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ)) :
    HasDerivAt (kerrCritXiOfTheta γ)
      (-(Real.sqrt (1 + γ ^ 2) * Real.cos (θ + kerrBeta γ)) /
        Real.sin (θ + 2 * kerrBeta γ)) θ := by
  have hmem : θ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) :=
    ⟨by linarith [hθ.1, kerrBeta_pos hγ, Real.pi_pos], hθ.2⟩
  have haux_neg := kerrCritAux_neg_of_mem_Ioo hmem
  have hsin_neg : Real.sin (θ + 2 * kerrBeta γ) < 0 :=
    sin_neg_of_mem_Ioo_pi_two_pi ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have hdiv : HasDerivAt (fun x ↦ -γ / kerrCritAux γ x)
      ((0 * kerrCritAux γ θ - (-γ) * (Real.sqrt (1 + γ ^ 2) * Real.exp (γ * (θ + kerrBeta γ)) *
        Real.cos (θ + kerrBeta γ))) / kerrCritAux γ θ ^ 2) θ :=
    (hasDerivAt_const θ (-γ)).div (hasDerivAt_kerrCritAux γ θ) haux_neg.ne
  convert hdiv.log (div_ne_zero (neg_ne_zero.mpr hγ.ne') haux_neg.ne) using 1
  · rfl
  · rw [kerrCritAux_apply]
    have hexp_ne : Real.exp (γ * (θ + kerrBeta γ)) ≠ 0 := (Real.exp_pos _).ne'
    field_simp [hγ.ne', haux_neg.ne, hsin_neg.ne, hexp_ne]
    ring

/-- Exact derivative of the local maximum location `θ^{(2)}(ξ)` on `(ξ_c, ∞)` via the elementary
inverse `θ ↦ log (-γ / kerrCritAux γ θ)`. -/
theorem hasDerivAt_kerrMaxTheta {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    HasDerivAt (kerrMaxTheta γ)
      (-Real.sin (kerrMaxTheta γ ξ + 2 * kerrBeta γ) /
        (Real.sqrt (1 + γ ^ 2) * Real.cos (kerrMaxTheta γ ξ + kerrBeta γ))) ξ := by
  set θ := kerrMaxTheta γ ξ
  have hθ := kerrMaxTheta_mem_Ioo hγ hξ
  have hmono := strictMonoOn_kerrMaxTheta hγ
  have himg : kerrMaxTheta γ '' Set.Ioi (kerrCritXi γ) =
      Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) := by
    ext t
    constructor
    · rintro ⟨y, hy, rfl⟩; exact kerrMaxTheta_mem_Ioo hγ hy
    · intro ht
      obtain ⟨hy, hyt⟩ := kerrMaxTheta_kerrCritXiOfTheta hγ ht
      exact ⟨kerrCritXiOfTheta γ t, hy, hyt⟩
  have hcont : ContinuousAt (kerrMaxTheta γ) ξ :=
    hmono.continuousAt_of_image_mem_nhds (isOpen_Ioi.mem_nhds hξ)
      (himg ▸ isOpen_Ioo.mem_nhds hθ)
  have hf := hasDerivAt_kerrCritXiOfTheta hγ hθ
  have hcos_pos := cos_kerrMaxTheta_add_beta_pos hγ hξ
  have hsin_neg := sin_kerrMaxTheta_add_two_beta_neg hγ hξ
  have hf_ne : -(Real.sqrt (1 + γ ^ 2) * Real.cos (θ + kerrBeta γ)) /
      Real.sin (θ + 2 * kerrBeta γ) ≠ 0 :=
    div_ne_zero (neg_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (by positivity)) hcos_pos).ne')
      hsin_neg.ne
  have hinv : ∀ᶠ y in 𝓝 ξ, kerrCritXiOfTheta γ (kerrMaxTheta γ y) = y :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hξ)
      fun y hy ↦ kerrCritXiOfTheta_kerrMaxTheta hγ hy
  convert HasDerivAt.of_local_left_inverse hcont hf hf_ne hinv using 1
  dsimp only [θ]
  field_simp [hcos_pos.ne', hsin_neg.ne']

/-- Exact derivative of the potential barrier height `U_ξ(θ^{(2)}(ξ))` for `ξ > ξ_c`. -/
theorem hasDerivAt_kerrMaxPotential {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    HasDerivAt (kerrMaxPotential γ)
      (-(2 * Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) *
          Real.sin (kerrMaxTheta γ ξ + 2 * kerrBeta γ)) /
        (γ ^ 2 * Real.sqrt (1 + γ ^ 2))) ξ := by
  have hcos_ne := (cos_kerrMaxTheta_add_beta_pos hγ hξ).ne'
  have hsq_ne : Real.sqrt (1 + γ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsin : HasDerivAt (fun x ↦ Real.sin (kerrMaxTheta γ x + kerrBeta γ) ^ 2 / γ ^ 2)
      ((2 * Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) *
        (Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) *
          (-Real.sin (kerrMaxTheta γ ξ + 2 * kerrBeta γ) /
            (Real.sqrt (1 + γ ^ 2) * Real.cos (kerrMaxTheta γ ξ + kerrBeta γ))))) / γ ^ 2) ξ := by
    have hcomp := ((hasDerivAt_kerrMaxTheta hγ hξ).add_const (kerrBeta γ)).sin
    exact ((hcomp.pow 2).div_const (γ ^ 2)).congr_deriv (by ring)
  have hEq : (fun x ↦ Real.sin (kerrMaxTheta γ x + kerrBeta γ) ^ 2 / γ ^ 2) =ᶠ[𝓝 ξ]
      kerrMaxPotential γ :=
    Filter.mem_of_superset (isOpen_Ioi.mem_nhds hξ)
      fun y hy ↦ (kerrMaxPotential_eq_sin_sq_div hγ hy).symm
  convert hsin.congr_of_eventuallyEq hEq.symm using 1
  field_simp [hγ.ne', hcos_ne, hsq_ne]

/-- Strict negativity of the barrier derivative `d/dξ U_ξ(θ^{(2)}(ξ)) < 0` for `ξ > ξ_c`. -/
theorem deriv_kerrMaxPotential_neg {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    deriv (kerrMaxPotential γ) ξ < 0 := by
  rw [(hasDerivAt_kerrMaxPotential hγ hξ).deriv]
  refine div_neg_of_neg_of_pos ?_ (mul_pos (sq_pos_of_pos hγ) (Real.sqrt_pos.mpr (by positivity)))
  have h1 := sin_kerrMaxTheta_add_beta_neg hγ hξ
  have h2 := sin_kerrMaxTheta_add_two_beta_neg hγ hξ
  nlinarith

/-- Strict antitonicity of the potential barrier height `U_ξ(θ^{(2)}(ξ))` on `(ξ_c, ∞)`. -/
theorem strictAntiOn_kerrMaxPotential {γ : ℝ} (hγ : 0 < γ) :
    StrictAntiOn (kerrMaxPotential γ) (Set.Ioi (kerrCritXi γ)) :=
  strictAntiOn_of_hasDerivWithinAt_neg (convex_Ioi _)
    (fun _ hx ↦ (hasDerivAt_kerrMaxPotential hγ hx).continuousAt.continuousWithinAt)
    (fun _ hx ↦ (hasDerivAt_kerrMaxPotential hγ (interior_subset hx)).hasDerivWithinAt)
    fun _ hx ↦ by
      have hx' : kerrCritXi γ < _ := interior_subset hx
      rw [← (hasDerivAt_kerrMaxPotential hγ hx').deriv]
      exact deriv_kerrMaxPotential_neg hγ hx'

/-- Limit `θ^{(1)}(ξ) → π - 2β` as `ξ → +∞`. -/
theorem tendsto_kerrMinTheta_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (kerrMinTheta γ) atTop (𝓝 (Real.pi - 2 * kerrBeta γ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set a := Real.pi - 2 * kerrBeta γ
  set c := 3 * Real.pi / 2 - kerrBeta γ
  have hca : 0 < c - a := by dsimp [a, c]; linarith [kerrBeta_pos hγ, Real.pi_pos]
  set δ := min (ε / 2) ((c - a) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hca)
  have hδ_le : δ ≤ (c - a) / 2 := min_le_right _ _
  dsimp [a, c] at hδ_le
  set θ₀ := a + δ
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo (Real.pi - 2 * kerrBeta γ) (3 * Real.pi / 2 - kerrBeta γ) :=
    ⟨by dsimp [θ₀, a]; linarith, by dsimp [θ₀, a]; linarith⟩
  have hθ₀_neg : kerrCritAux γ θ₀ < 0 :=
    kerrCritAux_neg_of_mem_Ioo ⟨hθ₀_Ioo.1, by linarith [hθ₀_Ioo.2, kerrBeta_lt_pi_div_two γ]⟩
  refine ⟨max (kerrCritXi γ + 1) (kerrCritXiOfTheta γ θ₀), fun ξ hξ ↦ ?_⟩
  have hξ_crit : kerrCritXi γ < ξ := by
    linarith [le_max_left (kerrCritXi γ + 1) (kerrCritXiOfTheta γ θ₀)]
  have hξ_ge : kerrCritXiOfTheta γ θ₀ ≤ ξ := le_trans (le_max_right _ _) hξ
  have h1 := kerrMinTheta_mem_Ioo hγ hξ_crit
  have haux_gt : kerrCritAux γ θ₀ ≤ kerrCritAux γ (kerrMinTheta γ ξ) := by
    rw [kerrCritAux_kerrMinTheta hγ hξ_crit,
      kerrCritAux_eq_neg_gamma_exp_critXiOfTheta hγ hθ₀_neg]
    exact (neg_gamma_exp_strictMono hγ).monotone hξ_ge
  have hmin_le : kerrMinTheta γ ξ ≤ θ₀ :=
    (kerrCritAux_strictAntiOn hγ).le_iff_ge ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2.le⟩
      ⟨h1.1.le, h1.2.le⟩ |>.mp haux_gt
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1.1)]
  dsimp [θ₀, a] at hmin_le
  linarith [min_le_left (ε / 2) ((c - a) / 2)]

/-- Limit `θ^{(2)}(ξ) → 2π - 2β` as `ξ → +∞`. -/
theorem tendsto_kerrMaxTheta_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (kerrMaxTheta γ) atTop (𝓝 (2 * Real.pi - 2 * kerrBeta γ)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set c := 3 * Real.pi / 2 - kerrBeta γ
  set b := 2 * Real.pi - 2 * kerrBeta γ
  have hbc : 0 < b - c := by dsimp [b, c]; linarith [kerrBeta_lt_pi_div_two γ]
  set δ := min (ε / 2) ((b - c) / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hε) (half_pos hbc)
  have hδ_le : δ ≤ (b - c) / 2 := min_le_right _ _
  dsimp [b, c] at hδ_le
  set θ₀ := b - δ
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) :=
    ⟨by dsimp [θ₀, b]; linarith, by dsimp [θ₀, b]; linarith⟩
  have hθ₀_neg : kerrCritAux γ θ₀ < 0 :=
    kerrCritAux_neg_of_mem_Ioo ⟨by linarith [hθ₀_Ioo.1, kerrBeta_pos hγ, Real.pi_pos], hθ₀_Ioo.2⟩
  refine ⟨max (kerrCritXi γ + 1) (kerrCritXiOfTheta γ θ₀), fun ξ hξ ↦ ?_⟩
  have hξ_crit : kerrCritXi γ < ξ := by
    linarith [le_max_left (kerrCritXi γ + 1) (kerrCritXiOfTheta γ θ₀)]
  have hξ_ge : kerrCritXiOfTheta γ θ₀ ≤ ξ := le_trans (le_max_right _ _) hξ
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ_crit
  have haux_ge : kerrCritAux γ θ₀ ≤ kerrCritAux γ (kerrMaxTheta γ ξ) := by
    rw [kerrCritAux_kerrMaxTheta hγ hξ_crit,
      kerrCritAux_eq_neg_gamma_exp_critXiOfTheta hγ hθ₀_neg]
    exact (neg_gamma_exp_strictMono hγ).monotone hξ_ge
  have hθ₀_le : θ₀ ≤ kerrMaxTheta γ ξ :=
    (kerrCritAux_strictMonoOn hγ).le_iff_le ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2.le⟩
      ⟨h2.1.le, h2.2.le⟩ |>.mp haux_ge
  rw [Real.dist_eq, abs_of_neg (sub_neg.mpr h2.2)]
  dsimp [θ₀, b] at hθ₀_le
  linarith [min_le_left (ε / 2) ((b - c) / 2)]

/-- Right-hand limit `θ^{(2)}(ξ) → 3π/2 - β` as `ξ → ξ_c⁺`. -/
theorem tendsto_kerrMaxTheta_nhdsWithin_critXi {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (kerrMaxTheta γ) (𝓝[>] kerrCritXi γ) (𝓝 (3 * Real.pi / 2 - kerrBeta γ)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  set c := 3 * Real.pi / 2 - kerrBeta γ
  set b := 2 * Real.pi - 2 * kerrBeta γ
  have hbc : 0 < b - c := by dsimp [b, c]; linarith [kerrBeta_lt_pi_div_two γ]
  set δθ := min (ε / 2) ((b - c) / 2)
  have hδθ_pos : 0 < δθ := lt_min (half_pos hε) (half_pos hbc)
  have hδθ_le : δθ ≤ (b - c) / 2 := min_le_right _ _
  dsimp [b, c] at hδθ_le
  set θ₀ := c + δθ
  have hθ₀_Ioo : θ₀ ∈ Set.Ioo (3 * Real.pi / 2 - kerrBeta γ) (2 * Real.pi - 2 * kerrBeta γ) :=
    ⟨by dsimp [θ₀, c]; linarith, by dsimp [θ₀, c]; linarith⟩
  obtain ⟨hξ₀_gt, _⟩ := kerrMaxTheta_kerrCritXiOfTheta hγ hθ₀_Ioo
  refine ⟨kerrCritXiOfTheta γ θ₀ - kerrCritXi γ, sub_pos.mpr hξ₀_gt, fun ξ hξ_mem hdist ↦ ?_⟩
  have hξ_crit : kerrCritXi γ < ξ := hξ_mem
  have hξ_lt : ξ < kerrCritXiOfTheta γ θ₀ := by
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hξ_crit)] at hdist
    linarith
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ_crit
  have hθ₀_neg := kerrCritAux_neg_of_mem_Ioo
    ⟨by linarith [hθ₀_Ioo.1, kerrBeta_pos hγ, Real.pi_pos], hθ₀_Ioo.2⟩
  have haux_lt : kerrCritAux γ (kerrMaxTheta γ ξ) < kerrCritAux γ θ₀ := by
    rw [kerrCritAux_kerrMaxTheta hγ hξ_crit,
      kerrCritAux_eq_neg_gamma_exp_critXiOfTheta hγ hθ₀_neg]
    exact neg_gamma_exp_strictMono hγ hξ_lt
  have hmax_lt : kerrMaxTheta γ ξ < θ₀ :=
    (kerrCritAux_strictMonoOn hγ).lt_iff_lt ⟨h2.1.le, h2.2.le⟩
      ⟨hθ₀_Ioo.1.le, hθ₀_Ioo.2.le⟩ |>.mp haux_lt
  rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h2.1)]
  dsimp [θ₀, c] at hmax_lt
  linarith [min_le_left (ε / 2) ((b - c) / 2)]

/-- Limit `U_ξ(θ^{(2)}(ξ)) → 1 / (1 + γ²)` as `ξ → +∞`. -/
theorem tendsto_kerrMaxPotential_atTop {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (kerrMaxPotential γ) atTop (𝓝 (1 / (1 + γ ^ 2))) := by
  have hsin : Tendsto (fun ξ ↦ Real.sin (kerrMaxTheta γ ξ + kerrBeta γ)) atTop
      (𝓝 (Real.sin (2 * Real.pi - 2 * kerrBeta γ + kerrBeta γ))) :=
    Real.continuous_sin.continuousAt.tendsto.comp ((tendsto_kerrMaxTheta_atTop hγ).add_const _)
  have hlim : Tendsto (fun ξ ↦ Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) ^ 2 / γ ^ 2)
      atTop (𝓝 (Real.sin (2 * Real.pi - 2 * kerrBeta γ + kerrBeta γ) ^ 2 / γ ^ 2)) :=
    (hsin.pow 2).div_const (γ ^ 2)
  have hval : Real.sin (2 * Real.pi - 2 * kerrBeta γ + kerrBeta γ) ^ 2 / γ ^ 2 =
      1 / (1 + γ ^ 2) := by
    rw [show 2 * Real.pi - 2 * kerrBeta γ + kerrBeta γ = 2 * Real.pi - kerrBeta γ by ring,
      Real.sin_two_pi_sub, neg_sq, sin_kerrBeta]
    have hpos : 0 < 1 + γ ^ 2 := by positivity
    field_simp [hγ.ne', hpos.ne']
    rw [Real.sq_sqrt hpos.le]
  rw [hval] at hlim
  exact hlim.congr' (Filter.mem_of_superset (eventually_gt_atTop (kerrCritXi γ))
    fun ξ hξ ↦ (kerrMaxPotential_eq_sin_sq_div hγ hξ).symm)

/-- Right-hand limit `U_ξ(θ^{(2)}(ξ)) → 1 / γ²` as `ξ → ξ_c⁺`. -/
theorem tendsto_kerrMaxPotential_nhdsWithin_critXi {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (kerrMaxPotential γ) (𝓝[>] kerrCritXi γ) (𝓝 (1 / γ ^ 2)) := by
  have hsin : Tendsto (fun ξ ↦ Real.sin (kerrMaxTheta γ ξ + kerrBeta γ))
      (𝓝[>] kerrCritXi γ) (𝓝 (Real.sin (3 * Real.pi / 2 - kerrBeta γ + kerrBeta γ))) :=
    Real.continuous_sin.continuousAt.tendsto.comp
      ((tendsto_kerrMaxTheta_nhdsWithin_critXi hγ).add_const _)
  have hlim : Tendsto (fun ξ ↦ Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) ^ 2 / γ ^ 2)
      (𝓝[>] kerrCritXi γ)
      (𝓝 (Real.sin (3 * Real.pi / 2 - kerrBeta γ + kerrBeta γ) ^ 2 / γ ^ 2)) :=
    (hsin.pow 2).div_const (γ ^ 2)
  have hval : Real.sin (3 * Real.pi / 2 - kerrBeta γ + kerrBeta γ) ^ 2 / γ ^ 2 = 1 / γ ^ 2 := by
    rw [show 3 * Real.pi / 2 - kerrBeta γ + kerrBeta γ = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
    ring
  rw [hval] at hlim
  refine hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ξ hξ ↦ ?_)
  exact (kerrMaxPotential_eq_sin_sq_div hγ hξ).symm

/-- Barrier range bounds `\eqref{J30}` and upper bound:
for `0 < γ` and `ξ > ξ_c`, `1 / (1 + γ²) < U_ξ(θ^{(2)}(ξ)) < 1 / γ²`. -/
theorem inv_one_add_sq_lt_kerrMaxPotential {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    1 / (1 + γ ^ 2) < kerrMaxPotential γ ξ ∧ kerrMaxPotential γ ξ < 1 / γ ^ 2 := by
  have h2 := kerrMaxTheta_mem_Ioo hγ hξ
  have hβpos := kerrBeta_pos hγ
  have hβlt := kerrBeta_lt_pi_div_two γ
  have hpos : 0 < 1 + γ ^ 2 := by positivity
  have hsin_bounds : -1 < Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) ∧
      Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) < -Real.sin (kerrBeta γ) := by
    rw [← Real.sin_add_int_mul_two_pi _ (-1)]
    have hmem : kerrMaxTheta γ ξ + kerrBeta γ + (-1 : ℤ) * (2 * Real.pi) ∈
        Set.Ioo (-(Real.pi / 2)) (-kerrBeta γ) :=
      ⟨by push_cast; linarith [h2.1], by push_cast; linarith [h2.2]⟩
    have hmono := Real.strictMonoOn_sin
    have hxlt : kerrMaxTheta γ ξ + kerrBeta γ + (-1 : ℤ) * (2 * Real.pi) < Real.pi / 2 := by
      push_cast; linarith [h2.2, hβpos, Real.pi_pos]
    have hl := hmono ⟨le_rfl, by linarith [Real.pi_pos]⟩ ⟨hmem.1.le, hxlt.le⟩ hmem.1
    have hr := hmono ⟨hmem.1.le, hxlt.le⟩
      ⟨by linarith [hβlt], by linarith [hβpos, Real.pi_pos]⟩ hmem.2
    rw [Real.sin_neg, Real.sin_pi_div_two] at hl
    rw [Real.sin_neg] at hr
    exact ⟨hl, hr⟩
  have hsin_neg := sin_kerrMaxTheta_add_beta_neg hγ hξ
  have hsinβ_pos := sin_kerrBeta_pos hγ
  have hsq_lt_one : Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) ^ 2 < 1 := by nlinarith
  have hsq_gt : Real.sin (kerrBeta γ) ^ 2 < Real.sin (kerrMaxTheta γ ξ + kerrBeta γ) ^ 2 := by
    nlinarith
  rw [kerrMaxPotential_eq_sin_sq_div hγ hξ]
  have hsinβ_sq : Real.sin (kerrBeta γ) ^ 2 / γ ^ 2 = 1 / (1 + γ ^ 2) := by
    rw [sin_kerrBeta]; field_simp [hγ.ne', hpos.ne']; rw [Real.sq_sqrt hpos.le]
  exact ⟨hsinβ_sq ▸ div_lt_div_of_pos_right hsq_gt (sq_pos_of_pos hγ),
    by simpa [one_div] using div_lt_div_of_pos_right hsq_lt_one (sq_pos_of_pos hγ)⟩

/-- Inequality `\eqref{J53}`: for `0 < γ` and `ξ > ξ_c`, `U_ξ(θ^{(2)}(ξ)) < U_ξ(0)`. -/
theorem kerrMaxPotential_lt_kerrPotential_zero {γ ξ : ℝ} (hγ : 0 < γ) (hξ : kerrCritXi γ < ξ) :
    kerrMaxPotential γ ξ < kerrPotential γ ξ 0 := by
  have hord := kerrMinTheta_lt_kerrMaxTheta hγ hξ
  have hθ₂_pos : 0 < kerrMaxTheta γ ξ := hord.1.trans hord.2.1
  have hη_lt : kerrEta γ ξ 0 < kerrEta γ ξ (kerrMaxTheta γ ξ) := by
    simp only [kerrEta_apply]; nlinarith
  have hexp_lt : Real.exp (-kerrEta γ ξ (kerrMaxTheta γ ξ)) < Real.exp (-kerrEta γ ξ 0) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hη_lt)
  have hexp2_lt : Real.exp (-2 * kerrEta γ ξ (kerrMaxTheta γ ξ)) <
      Real.exp (-2 * kerrEta γ ξ 0) :=
    Real.exp_lt_exp.mpr (by linarith)
  have hcos_pos := cos_kerrMaxTheta_add_beta_pos hγ hξ
  have hcos_lt := cos_kerrMaxTheta_add_beta_lt_cos_beta hγ hξ
  have hprod_lt : Real.exp (-kerrEta γ ξ (kerrMaxTheta γ ξ)) *
        Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) <
      Real.exp (-kerrEta γ ξ 0) * Real.cos (0 + kerrBeta γ) := by
    rw [zero_add]
    exact mul_lt_mul'' hexp_lt hcos_lt (Real.exp_pos _).le hcos_pos.le
  rw [kerrMaxPotential_apply, kerrPotential_apply, kerrPotential_apply]
  have hdiv_lt : 2 * Real.exp (-kerrEta γ ξ (kerrMaxTheta γ ξ)) *
        Real.cos (kerrMaxTheta γ ξ + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) <
      2 * Real.exp (-kerrEta γ ξ 0) * Real.cos (0 + kerrBeta γ) / Real.sqrt (1 + γ ^ 2) :=
    div_lt_div_of_pos_right (by linarith) (Real.sqrt_pos.mpr (by positivity))
  linarith

/-- Inequality `\eqref{J54}`: for `0 < γ` and `ξ > ξ_c - 2πγ`,
`U_ξ(θ^{(4)}(ξ)) < U_ξ(2π)`. -/
theorem kerrMaxPotential_one_lt_kerrPotential_two_pi {γ ξ : ℝ} (hγ : 0 < γ)
    (hξ : kerrCritXi γ - 2 * Real.pi * γ < ξ) :
    kerrPotential γ ξ (kerrMaxThetaN γ ξ 1) < kerrPotential γ ξ (2 * Real.pi) := by
  have hξ' : kerrCritXi γ < ξ + 2 * Real.pi * γ := by linarith
  have h1 : kerrMaxThetaN γ ξ 1 = kerrMaxTheta γ (ξ + 2 * Real.pi * γ) + 2 * Real.pi := by
    simp [kerrMaxThetaN_apply]
  rw [h1, kerrPotential_add_two_pi,
    show kerrPotential γ ξ (2 * Real.pi) = kerrPotential γ (ξ + 2 * Real.pi * γ) 0 by
      simpa using kerrPotential_add_two_pi γ ξ 0]
  exact kerrMaxPotential_lt_kerrPotential_zero hγ hξ'

/-- Strict lower bound `1 / (1 + γ²) < U_ξ(2π)` for all `γ, ξ : ℝ`. -/
theorem inv_one_add_sq_lt_kerrPotential_two_pi (γ ξ : ℝ) :
    1 / (1 + γ ^ 2) < kerrPotential γ ξ (2 * Real.pi) := by
  rw [kerrPotential_apply, show 2 * Real.pi + kerrBeta γ = kerrBeta γ + 1 * (2 * Real.pi) by ring,
    show (1 : ℝ) * (2 * Real.pi) = ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
    Real.cos_add_int_mul_two_pi]
  have h1 : 0 < Real.exp (-2 * kerrEta γ ξ (2 * Real.pi)) := Real.exp_pos _
  have h2 : 0 < 2 * Real.exp (-kerrEta γ ξ (2 * Real.pi)) * Real.cos (kerrBeta γ) /
      Real.sqrt (1 + γ ^ 2) :=
    div_pos (mul_pos (mul_pos zero_lt_two (Real.exp_pos _)) (cos_kerrBeta_pos γ))
      (Real.sqrt_pos.mpr (by positivity))
  linarith

end Papers.arxiv_2303_14493
