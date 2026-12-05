module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gauthier Wissocq, Rémi Abgrall, "A new
   local and explicit kinetic method for linear and non-linear convection-diffusion problems
   with finite kinetic speeds: I. One-dimensional case", arXiv:2310.08356,
   https://arxiv.org/abs/2310.08356v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2310_08356/README.md.
-/


public import Papers.arxiv_2310_08356.NavierStokesAcoustics

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Rankine–Hugoniot Relations and Zeldovich Viscous Steady Shock (`arXiv:2310.08356v1`)

Formalization of Section 6.3 of Wissocq and Abgrall (`arXiv:2310.08356v1`), establishing the
Rankine–Hugoniot upstream/downstream jump relations, strict thermodynamic entropy production across
supersonic normal shocks, and Zeldovich's analytical viscous steady shock profile at Prandtl
number `3 / 4`, under standard Lean axioms.

## Main declarations
- `nsShockTheta`, `nsShockRightPressure`, `nsShockLeftState`, `nsShockRightState`,
  `nsZeldovichPosition`, `nsZeldovichPressure`, `nsZeldovichVelocity`, `nsZeldovichShockWidth`,
  `nsShockTanhInit`, `nsZeldovichSpecificVolume`, `nsZeldovichState`.
- `nsShockTheta_bounds`, `nsShockRightPressure_eq_and_gt_one`, `nsShockStates_physical_and_mach`,
  `nsShock_rankineHugoniot_flux`, `nsShock_entropy_jump_pos`,
  `nsZeldovichShockWidth_and_init_properties`, `nsZeldovichPosition_midpoint`,
  `hasDerivAt_nsZeldovichPosition`, `nsZeldovichPosition_strictAntiOn`,
  `nsZeldovichPosition_tendsto_theta`, `nsZeldovichPosition_tendsto_one`,
  `nsZeldovichPosition_bijOn`, `nsZeldovichSpecificVolume_spec`, `nsZeldovichState_tendsto`,
  `nsZeldovichState_integrated_steady_ns`, `nsZeldovichState_solves_steady_ns`.

## Source correspondence
- `main6.tex` (`arXiv:2310.08356v1`, Section 6.3
  `Viscous steady shock`, lines 1677–1748):
  Rankine–Hugoniot upstream/downstream states, strict thermodynamic entropy production, and
  Zeldovich's exact `Pr = 3 / 4` analytical steady Navier–Stokes shock profile.
-/

public section

namespace Papers.arxiv_2310_08356

open scoped Matrix MatrixOrder Topology

/-! ### Private Calculus and Linear-Algebra Helpers -/

section Helpers

private lemma fin3_eq_iff {α : Type*} (f g : Fin 3 → α) :
    f = g ↔ f 0 = g 0 ∧ f 1 = g 1 ∧ f 2 = g 2 :=
  ⟨fun h ↦ by simp [h], fun ⟨h0, h1, h2⟩ ↦ by ext i; fin_cases i <;> assumption⟩

private lemma hasDerivAt_fderiv_mulVec3 (g : (Fin 3 → ℝ) → Fin 3 → ℝ)
    (J : Matrix (Fin 3) (Fin 3) ℝ) (u : ℝ → Fin 3 → ℝ) (du : Fin 3 → ℝ) (x : ℝ)
    (hg : HasFDerivAt g J.mulVecLin.toContinuousLinearMap (u x)) (hu : HasDerivAt u du x) :
    HasDerivAt (fun y ↦ g (u y)) (J *ᵥ du) x := by
  rw [hasDerivAt_pi]; intro i
  have hproj := (ContinuousLinearMap.proj (R := ℝ) (ι := Fin 3) (φ := fun _ ↦ ℝ) i).hasFDerivAt.comp
    (u x) hg
  simpa [Function.comp_def, Matrix.mulVecLin_apply] using hproj.comp_hasDerivAt x hu

end Helpers
/-! ### Section 6.3: Rankine–Hugoniot Relations and Zeldovich Exact Viscous Steady Shock -/

section Section6_3

/-- Rankine–Hugoniot specific-volume and velocity ratio
`θ = (γ - 1) / (γ + 1) + 2 / ((γ + 1) * Ma ^ 2)` across a steady normal shock at upstream Mach
number `Ma`. -/
noncomputable def nsShockTheta (γ Ma : ℝ) : ℝ :=
  (γ - 1) / (γ + 1) + 2 / ((γ + 1) * Ma ^ 2)

lemma nsShockTheta_def :
    nsShockTheta = fun γ Ma ↦ (γ - 1) / (γ + 1) + 2 / ((γ + 1) * Ma ^ 2) := by rfl

@[simp, grind =]
lemma nsShockTheta_apply (γ Ma : ℝ) :
    nsShockTheta γ Ma = (γ - 1) / (γ + 1) + 2 / ((γ + 1) * Ma ^ 2) := by rfl

/-- Rankine–Hugoniot downstream pressure
`P_R = (γ + 1 - θ * (γ - 1)) / (θ * (γ + 1) - (γ - 1))` expressed in terms of `θ`. -/
noncomputable def nsShockRightPressure (γ θ : ℝ) : ℝ :=
  (γ + 1 - θ * (γ - 1)) / (θ * (γ + 1) - (γ - 1))

lemma nsShockRightPressure_def :
    nsShockRightPressure = fun γ θ ↦ (γ + 1 - θ * (γ - 1)) / (θ * (γ + 1) - (γ - 1)) := by rfl

@[simp, grind =]
lemma nsShockRightPressure_apply (γ θ : ℝ) :
    nsShockRightPressure γ θ = (γ + 1 - θ * (γ - 1)) / (θ * (γ + 1) - (γ - 1)) := by rfl

/-- Upstream supersonic conservative state `(ρ, u, P)_L = (1, Ma * √γ, 1)` of the steady normal
shock. -/
noncomputable def nsShockLeftState (γ Ma : ℝ) : Fin 3 → ℝ :=
  nsPrimitiveToConservative γ 1 (Ma * Real.sqrt γ) 1

lemma nsShockLeftState_def (γ Ma : ℝ) :
    nsShockLeftState γ Ma = nsPrimitiveToConservative γ 1 (Ma * Real.sqrt γ) 1 := by rfl

@[simp, grind =]
lemma nsShockLeftState_zero (γ Ma : ℝ) : nsShockLeftState γ Ma 0 = 1 := by
  simp [nsShockLeftState_def]

@[simp, grind =]
lemma nsShockLeftState_one (γ Ma : ℝ) :
    nsShockLeftState γ Ma 1 = 1 * (Ma * Real.sqrt γ) := by
  simp [nsShockLeftState_def]

@[simp, grind =]
lemma nsShockLeftState_two (γ Ma : ℝ) :
    nsShockLeftState γ Ma 2 = 1 / (γ - 1) + 1 * (Ma * Real.sqrt γ) ^ 2 / 2 := by
  simp [nsShockLeftState_def]

/-- Downstream subsonic conservative state
`(ρ, u, P)_R = (1 / θ, θ * Ma * √γ, nsShockRightPressure γ θ)` (`θ = nsShockTheta γ Ma`) of the
steady normal shock. -/
noncomputable def nsShockRightState (γ Ma : ℝ) : Fin 3 → ℝ :=
  let θ := nsShockTheta γ Ma
  nsPrimitiveToConservative γ (1 / θ) (θ * Ma * Real.sqrt γ) (nsShockRightPressure γ θ)

lemma nsShockRightState_def (γ Ma : ℝ) :
    nsShockRightState γ Ma =
      let θ := nsShockTheta γ Ma
      nsPrimitiveToConservative γ (1 / θ) (θ * Ma * Real.sqrt γ)
        (nsShockRightPressure γ θ) := by rfl

@[simp, grind =]
lemma nsShockRightState_zero (γ Ma : ℝ) :
    nsShockRightState γ Ma 0 = 1 / nsShockTheta γ Ma := by
  simp [nsShockRightState_def]

@[simp, grind =]
lemma nsShockRightState_one (γ Ma : ℝ) :
    nsShockRightState γ Ma 1 =
      (1 / nsShockTheta γ Ma) * (nsShockTheta γ Ma * Ma * Real.sqrt γ) := by
  simp [nsShockRightState_def]

@[simp, grind =]
lemma nsShockRightState_two (γ Ma : ℝ) :
    nsShockRightState γ Ma 2 =
      nsShockRightPressure γ (nsShockTheta γ Ma) / (γ - 1) +
        (1 / nsShockTheta γ Ma) * (nsShockTheta γ Ma * Ma * Real.sqrt γ) ^ 2 / 2 := by
  simp [nsShockRightState_def]

/-- Sharp supersonic interval bounds `(γ - 1) / (γ + 1) < θ < 1` and positivity of
`θ * (γ + 1) - (γ - 1) = 2 / Ma ^ 2` for `1 < γ` and `1 < Ma`. -/
theorem nsShockTheta_bounds {γ Ma : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) :
    0 < nsShockTheta γ Ma ∧
      (γ - 1) / (γ + 1) < nsShockTheta γ Ma ∧
      nsShockTheta γ Ma < 1 ∧
      0 < nsShockTheta γ Ma * (γ + 1) - (γ - 1) := by
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγp : 0 < γ + 1 := by linarith
  have hMa0 : 0 < Ma := by linarith
  have hMasq : 0 < Ma ^ 2 - 1 := by nlinarith
  have hdiff1 : nsShockTheta γ Ma - (γ - 1) / (γ + 1) = 2 / ((γ + 1) * Ma ^ 2) := by
    rw [nsShockTheta_apply]; ring
  have hdiff2 : 1 - nsShockTheta γ Ma = 2 * (Ma ^ 2 - 1) / ((γ + 1) * Ma ^ 2) := by
    rw [nsShockTheta_apply]; field_simp; ring
  have hden : nsShockTheta γ Ma * (γ + 1) - (γ - 1) = 2 / Ma ^ 2 := by
    rw [nsShockTheta_apply]; field_simp; ring
  have hlt1 : (γ - 1) / (γ + 1) < nsShockTheta γ Ma := by
    have : 0 < 2 / ((γ + 1) * Ma ^ 2) := by positivity
    linarith
  have hlt2 : nsShockTheta γ Ma < 1 := by
    have : 0 < 2 * (Ma ^ 2 - 1) / ((γ + 1) * Ma ^ 2) := by positivity
    linarith
  exact ⟨lt_trans (div_pos hγ1 hγp) hlt1, hlt1, hlt2, by rw [hden]; positivity⟩

/-- Normal-shock pressure jump formula `P_R = (2 * γ * Ma ^ 2 - (γ - 1)) / (γ + 1) > 1` for
`1 < γ` and `1 < Ma`. -/
theorem nsShockRightPressure_eq_and_gt_one {γ Ma : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) :
    nsShockRightPressure γ (nsShockTheta γ Ma) = (2 * γ * Ma ^ 2 - (γ - 1)) / (γ + 1) ∧
      1 < nsShockRightPressure γ (nsShockTheta γ Ma) := by
  have hγp : (0 : ℝ) < γ + 1 := by linarith
  have hγ0 : (0 : ℝ) < γ := by linarith
  have hMa0 : (0 : ℝ) < Ma := by linarith
  have hMasq : 0 < Ma ^ 2 - 1 := by nlinarith
  have hden : nsShockTheta γ Ma * (γ + 1) - (γ - 1) = 2 / Ma ^ 2 := by
    rw [nsShockTheta_apply]; field_simp; ring
  have hnum : γ + 1 - nsShockTheta γ Ma * (γ - 1) =
      2 * (2 * γ * Ma ^ 2 - (γ - 1)) / ((γ + 1) * Ma ^ 2) := by
    rw [nsShockTheta_apply]; field_simp; ring
  have heq : nsShockRightPressure γ (nsShockTheta γ Ma) =
      (2 * γ * Ma ^ 2 - (γ - 1)) / (γ + 1) := by
    rw [nsShockRightPressure_apply, hnum, hden]; field_simp
  refine ⟨heq, ?_⟩
  rw [heq]
  have hdiff : (2 * γ * Ma ^ 2 - (γ - 1)) / (γ + 1) - 1 = 2 * γ * (Ma ^ 2 - 1) / (γ + 1) := by
    field_simp; ring
  have : 0 < 2 * γ * (Ma ^ 2 - 1) / (γ + 1) := by positivity
  linarith

/-- Physical admissibility of both upstream and downstream Rankine–Hugoniot states, upstream
supersonicity (`c_L < u_L`), and downstream subsonicity (`u_R < c_R`) for `1 < γ` and `1 < Ma`. -/
theorem nsShockStates_physical_and_mach {γ Ma : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) :
    IsPhysicalNSState γ (nsShockLeftState γ Ma) ∧
      IsPhysicalNSState γ (nsShockRightState γ Ma) ∧
      nsSoundSpeed γ (nsShockLeftState γ Ma) <
        nsShockLeftState γ Ma 1 / nsShockLeftState γ Ma 0 ∧
      nsShockRightState γ Ma 1 / nsShockRightState γ Ma 0 <
        nsSoundSpeed γ (nsShockRightState γ Ma) := by
  have hγ0 : 0 < γ := by linarith
  have hγp : 0 < γ + 1 := by linarith
  have hMa0 : 0 < Ma := by linarith
  obtain ⟨hθ_pos, _, _, _⟩ := nsShockTheta_bounds hγ hMa
  obtain ⟨hPR_eq, hPR_gt⟩ := nsShockRightPressure_eq_and_gt_one hγ hMa
  have hPR_pos : 0 < nsShockRightPressure γ (nsShockTheta γ Ma) := by linarith
  have hL_phys : IsPhysicalNSState γ (nsShockLeftState γ Ma) := by
    rw [nsShockLeftState_def, isPhysicalNSState_nsPrimitiveToConservative_iff hγ]
    exact ⟨one_pos, one_pos⟩
  have hR_phys : IsPhysicalNSState γ (nsShockRightState γ Ma) := by
    rw [nsShockRightState_def, isPhysicalNSState_nsPrimitiveToConservative_iff hγ]
    exact ⟨div_pos one_pos hθ_pos, hPR_pos⟩
  refine ⟨hL_phys, hR_phys, ?_, ?_⟩
  · rw [nsShockLeftState_def, nsSoundSpeed_nsPrimitiveToConservative hγ.ne' one_ne_zero]
    simp only [mul_one, div_one, nsPrimitiveToConservative_zero, nsPrimitiveToConservative_one,
      one_mul]
    exact lt_mul_of_one_lt_left (Real.sqrt_pos.mpr hγ0) hMa
  · have hρR_ne : (1 / nsShockTheta γ Ma) ≠ 0 := (div_pos one_pos hθ_pos).ne'
    have hcR : nsSoundSpeed γ (nsShockRightState γ Ma) =
        Real.sqrt (γ * nsShockTheta γ Ma * nsShockRightPressure γ (nsShockTheta γ Ma)) := by
      rw [nsShockRightState_def, nsSoundSpeed_nsPrimitiveToConservative hγ.ne' hρR_ne]
      congr 1; field_simp
    have huR : nsShockRightState γ Ma 1 / nsShockRightState γ Ma 0 =
        nsShockTheta γ Ma * Ma * Real.sqrt γ := by
      rw [nsShockRightState_zero, nsShockRightState_one]; field_simp
    rw [huR, hcR]
    set θ := nsShockTheta γ Ma
    have hsq_u : (θ * Ma * Real.sqrt γ) ^ 2 = γ * θ ^ 2 * Ma ^ 2 := by
      calc (θ * Ma * Real.sqrt γ) ^ 2 = θ ^ 2 * Ma ^ 2 * (Real.sqrt γ) ^ 2 := by ring
        _ = γ * θ ^ 2 * Ma ^ 2 := by rw [Real.sq_sqrt hγ0.le]; ring
    have hsq_c : (Real.sqrt (γ * θ * nsShockRightPressure γ θ)) ^ 2 =
        γ * θ * nsShockRightPressure γ θ := Real.sq_sqrt (by positivity)
    have hdiff : γ * θ * nsShockRightPressure γ θ - γ * θ ^ 2 * Ma ^ 2 =
        γ * θ * (Ma ^ 2 - 1) := by
      rw [hPR_eq]; simp only [θ, nsShockTheta_apply]; field_simp; ring
    have hMasq : 0 < Ma ^ 2 - 1 := by nlinarith
    have hpos : 0 < γ * θ * (Ma ^ 2 - 1) := by positivity
    nlinarith [Real.sqrt_nonneg (γ * θ * nsShockRightPressure γ θ)]

/-- Exact Rankine–Hugoniot steady conservation identity across the shock:
`eulerFlux γ (nsShockLeftState γ Ma) = eulerFlux γ (nsShockRightState γ Ma)`. -/
theorem nsShock_rankineHugoniot_flux {γ Ma : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) :
    eulerFlux γ (nsShockLeftState γ Ma) = eulerFlux γ (nsShockRightState γ Ma) := by
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1 : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγp : γ + 1 ≠ 0 := by linarith
  have hMa0 : Ma ≠ 0 := by linarith
  obtain ⟨hθ_pos, _, _, _⟩ := nsShockTheta_bounds hγ hMa
  obtain ⟨hPR_eq, _⟩ := nsShockRightPressure_eq_and_gt_one hγ hMa
  have hρR_ne : (1 / nsShockTheta γ Ma) ≠ 0 := (div_pos one_pos hθ_pos).ne'
  rw [nsShockLeftState_def, nsShockRightState_def,
    eulerFlux_nsPrimitiveToConservative hγ.ne' one_ne_zero,
    eulerFlux_nsPrimitiveToConservative hγ.ne' hρR_ne]
  have hsq : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ0
  have h1 : (Ma * Real.sqrt γ) ^ 2 = Ma ^ 2 * γ := by
    calc (Ma * Real.sqrt γ) ^ 2 = Ma ^ 2 * (Real.sqrt γ) ^ 2 := by ring
      _ = Ma ^ 2 * γ := by rw [hsq]
  have h2 : (nsShockTheta γ Ma * Ma * Real.sqrt γ) ^ 2 =
      (nsShockTheta γ Ma) ^ 2 * Ma ^ 2 * γ := by
    calc (nsShockTheta γ Ma * Ma * Real.sqrt γ) ^ 2
        = (nsShockTheta γ Ma) ^ 2 * Ma ^ 2 * (Real.sqrt γ) ^ 2 := by ring
      _ = (nsShockTheta γ Ma) ^ 2 * Ma ^ 2 * γ := by rw [hsq]
  refine (fin3_eq_iff _ _).mpr ⟨by simp only [Matrix.cons_val_zero]; field_simp, ?_, ?_⟩
  · simp only [Matrix.cons_val_one, Matrix.cons_val_zero, hPR_eq, h1, h2]
    field_simp [hθ_pos.ne']; rw [nsShockTheta_apply]; field_simp; ring
  · simp only [Matrix.cons_val, hPR_eq, h1, h2]
    field_simp [hθ_pos.ne']; rw [nsShockTheta_apply]; field_simp; ring

/-- Strict physical thermodynamic entropy production across a supersonic normal shock (`1 < γ`,
`1 < Ma`): `s_L = 0 < s_R`. -/
theorem nsShock_entropy_jump_pos {γ Ma : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) :
    let uL := nsShockLeftState γ Ma
    let uR := nsShockRightState γ Ma
    nsSpecificEntropy γ (uL 0) (eulerPressure γ uL) = 0 ∧
      0 < nsSpecificEntropy γ (uR 0) (eulerPressure γ uR) := by
  intro uL uR
  have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < γ := by linarith
  obtain ⟨hθ_pos, _, hθ_lt1, hden_pos⟩ := nsShockTheta_bounds hγ hMa
  obtain ⟨_, hPR_gt⟩ := nsShockRightPressure_eq_and_gt_one hγ hMa
  have hPL : eulerPressure γ uL = 1 :=
    eulerPressure_nsPrimitiveToConservative hγ.ne' one_ne_zero
  refine ⟨by simp [uL, hPL], ?_⟩
  set θ := nsShockTheta γ Ma
  have hρR_ne : (1 / θ) ≠ 0 := (div_pos one_pos hθ_pos).ne'
  have hPR : eulerPressure γ uR = nsShockRightPressure γ θ :=
    eulerPressure_nsPrimitiveToConservative hγ.ne' hρR_ne
  let g : ℝ → ℝ := fun t ↦
    Real.log (γ + 1 - t * (γ - 1)) - Real.log (t * (γ + 1) - (γ - 1)) + γ * Real.log t
  have hg_deriv : ∀ t ∈ Set.Icc θ 1,
      HasDerivAt g (-(γ * (γ ^ 2 - 1) * (1 - t) ^ 2) /
        (t * (γ + 1 - t * (γ - 1)) * (t * (γ + 1) - (γ - 1)))) t := by
    intro t ⟨ht_lo, ht_hi⟩
    have ht_pos : 0 < t := lt_of_lt_of_le hθ_pos ht_lo
    have hnum_t : 0 < γ + 1 - t * (γ - 1) := by nlinarith
    have hden_t : 0 < t * (γ + 1) - (γ - 1) := by nlinarith
    have hd1 : HasDerivAt (fun s ↦ γ + 1 - s * (γ - 1)) (-(γ - 1)) t := by
      simpa using (hasDerivAt_const t (γ + 1)).fun_sub ((hasDerivAt_id t).mul_const (γ - 1))
    have hd2 : HasDerivAt (fun s ↦ s * (γ + 1) - (γ - 1)) (γ + 1) t := by
      simpa using ((hasDerivAt_id t).mul_const (γ + 1)).sub_const (γ - 1)
    have hl1 := hd1.log hnum_t.ne'
    have hl2 := hd2.log hden_t.ne'
    have hl3 := (Real.hasDerivAt_log ht_pos.ne').const_mul γ
    refine ((hl1.fun_sub hl2).fun_add hl3).congr_deriv ?_
    have hd : -(γ - 1) / (γ + 1 - t * (γ - 1)) - (γ + 1) / (t * (γ + 1) - (γ - 1)) +
        γ * t⁻¹ =
      -(γ * (γ ^ 2 - 1) * (1 - t) ^ 2) /
        (t * (γ + 1 - t * (γ - 1)) * (t * (γ + 1) - (γ - 1))) := by
      have ha := hnum_t.ne'
      have hb := hden_t.ne'
      have hc := ht_pos.ne'
      calc -(γ - 1) / (γ + 1 - t * (γ - 1)) - (γ + 1) / (t * (γ + 1) - (γ - 1)) + γ * t⁻¹
          = (-(γ - 1) * (t * (γ + 1) - (γ - 1)) - (γ + 1 - t * (γ - 1)) * (γ + 1)) /
              ((γ + 1 - t * (γ - 1)) * (t * (γ + 1) - (γ - 1))) + γ / t := by
            rw [div_sub_div _ _ ha hb, ← div_eq_mul_inv]
        _ = ((-(γ - 1) * (t * (γ + 1) - (γ - 1)) - (γ + 1 - t * (γ - 1)) * (γ + 1)) * t +
              ((γ + 1 - t * (γ - 1)) * (t * (γ + 1) - (γ - 1))) * γ) /
              (((γ + 1 - t * (γ - 1)) * (t * (γ + 1) - (γ - 1))) * t) := by
            rw [div_add_div _ _ (mul_ne_zero ha hb) hc]
        _ = -(γ * (γ ^ 2 - 1) * (1 - t) ^ 2) /
              (t * (γ + 1 - t * (γ - 1)) * (t * (γ + 1) - (γ - 1))) := by
            congr 1 <;> ring
    exact hd
  have hg_cont : ContinuousOn g (Set.Icc θ 1) := fun t ht ↦
    (hg_deriv t ht).continuousAt.continuousWithinAt
  have hg_anti : StrictAntiOn g (Set.Icc θ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc θ 1) hg_cont fun t ht ↦ ?_
    rw [interior_Icc] at ht
    rw [(hg_deriv t ⟨ht.1.le, ht.2.le⟩).deriv]
    have ht_pos : 0 < t := lt_trans hθ_pos ht.1
    have hnum_t : 0 < γ + 1 - t * (γ - 1) := by nlinarith [ht.2]
    have hden_t : 0 < t * (γ + 1) - (γ - 1) := by nlinarith [ht.1]
    have h1t : 0 < (1 - t) ^ 2 := sq_pos_of_pos (sub_pos.mpr ht.2)
    have hγsq : 0 < γ ^ 2 - 1 := by nlinarith
    exact div_neg_of_neg_of_pos (neg_neg_of_pos (by positivity)) (by positivity)
  have hg1 : g 1 = 0 := by simp only [g, one_mul, Real.log_one, mul_zero, add_zero]; ring_nf
  have hgθ_pos : 0 < g θ := by
    rw [← hg1]; exact hg_anti ⟨le_rfl, hθ_lt1.le⟩ ⟨hθ_lt1.le, le_rfl⟩ hθ_lt1
  have hlog_eq : Real.log (nsShockRightPressure γ θ / (1 / θ) ^ γ) = g θ := by
    have hnum_θ : 0 < γ + 1 - θ * (γ - 1) := by nlinarith
    have hrpow : (1 / θ) ^ γ = (θ ^ γ)⁻¹ := by rw [one_div, Real.inv_rpow hθ_pos.le]
    have hθr_pos : 0 < θ ^ γ := Real.rpow_pos_of_pos hθ_pos γ
    have hPR_pos : 0 < nsShockRightPressure γ θ := by linarith
    rw [hrpow, div_inv_eq_mul, Real.log_mul hPR_pos.ne' hθr_pos.ne',
      nsShockRightPressure_apply, Real.log_div hnum_θ.ne' hden_pos.ne', Real.log_rpow hθ_pos]
  have huR0 : uR 0 = 1 / θ := nsShockRightState_zero γ Ma
  rw [hPR, huR0, nsSpecificEntropy_apply, hlog_eq]
  exact mul_pos (div_pos one_pos hγ1) hgθ_pos

/-- Zeldovich's analytical spatial coordinate `x(v)` as a function of specific volume `v = 1 / ρ`
for the steady viscous shock profile at Prandtl number `Pr = 3 / 4`. -/
noncomputable def nsZeldovichPosition (γ Ma μ v : ℝ) : ℝ :=
  let θ := nsShockTheta γ Ma;
  let u_in := (1 + θ) / 2;
  -(8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)) *
    (θ / (1 - θ) * Real.log ((v - θ) / (u_in - θ)) -
      1 / (1 - θ) * Real.log ((1 - v) / (1 - u_in)))

lemma nsZeldovichPosition_def :
    nsZeldovichPosition = fun γ Ma μ v ↦
      let θ := nsShockTheta γ Ma;
      let u_in := (1 + θ) / 2;
      -(8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)) *
        (θ / (1 - θ) * Real.log ((v - θ) / (u_in - θ)) -
          1 / (1 - θ) * Real.log ((1 - v) / (1 - u_in))) := by rfl

@[simp, grind =]
lemma nsZeldovichPosition_apply (γ Ma μ v : ℝ) :
    nsZeldovichPosition γ Ma μ v =
      -(8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)) *
        (nsShockTheta γ Ma / (1 - nsShockTheta γ Ma) *
            Real.log ((v - nsShockTheta γ Ma) / ((1 + nsShockTheta γ Ma) / 2 - nsShockTheta γ Ma)) -
          1 / (1 - nsShockTheta γ Ma) *
            Real.log ((1 - v) / (1 - (1 + nsShockTheta γ Ma) / 2))) := by rfl

/-- Analytical pressure `p(v) = (1 / v) * (1 + ((γ - 1) / 2) * Ma ^ 2 * (1 - v ^ 2))` along
Zeldovich's steady viscous shock profile (`Pr = 3 / 4`). -/
noncomputable def nsZeldovichPressure (γ Ma v : ℝ) : ℝ :=
  (1 / v) * (1 + (γ - 1) / 2 * Ma ^ 2 * (1 - v ^ 2))

lemma nsZeldovichPressure_def :
    nsZeldovichPressure = fun γ Ma v ↦
      (1 / v) * (1 + (γ - 1) / 2 * Ma ^ 2 * (1 - v ^ 2)) := by rfl

@[simp, grind =]
lemma nsZeldovichPressure_apply (γ Ma v : ℝ) :
    nsZeldovichPressure γ Ma v = (1 / v) * (1 + (γ - 1) / 2 * Ma ^ 2 * (1 - v ^ 2)) := by rfl

/-- Analytical velocity `u(v) = v * Ma * √γ` along Zeldovich's steady viscous shock profile. -/
noncomputable def nsZeldovichVelocity (γ Ma v : ℝ) : ℝ :=
  v * Ma * Real.sqrt γ

lemma nsZeldovichVelocity_def :
    nsZeldovichVelocity = fun γ Ma v ↦ v * Ma * Real.sqrt γ := by rfl

@[simp, grind =]
lemma nsZeldovichVelocity_apply (γ Ma v : ℝ) :
    nsZeldovichVelocity γ Ma v = v * Ma * Real.sqrt γ := by rfl

/-- Zeldovich characteristic viscous shock thickness
`δ = (2 * Ma / (Ma ^ 2 - 1)) * μ * √(π / 2)`. -/
noncomputable def nsZeldovichShockWidth (Ma μ : ℝ) : ℝ :=
  2 * Ma / (Ma ^ 2 - 1) * μ * Real.sqrt (Real.pi / 2)

lemma nsZeldovichShockWidth_def :
    nsZeldovichShockWidth = fun Ma μ ↦
      2 * Ma / (Ma ^ 2 - 1) * μ * Real.sqrt (Real.pi / 2) := by rfl

@[simp, grind =]
lemma nsZeldovichShockWidth_apply (Ma μ : ℝ) :
    nsZeldovichShockWidth Ma μ = 2 * Ma / (Ma ^ 2 - 1) * μ * Real.sqrt (Real.pi / 2) := by rfl

/-- Hyperbolic-tangent primitive initial profile `(ρ, u, P)(x, 0)` interpolating smoothly between
`(ρ, u, P)_L` and `(ρ, u, P)_R` across characteristic shock width `δ`. -/
noncomputable def nsShockTanhInit (γ Ma μ x : ℝ) : Fin 3 → ℝ :=
  let θ := nsShockTheta γ Ma;
  let δ := nsZeldovichShockWidth Ma μ;
  let qL : Fin 3 → ℝ := ![1, Ma * Real.sqrt γ, 1];
  let qR : Fin 3 → ℝ := ![1 / θ, θ * Ma * Real.sqrt γ, nsShockRightPressure γ θ];
  (1 / 2 : ℝ) • (qL + qR) + ((1 / 2 : ℝ) * Real.tanh (x / (2 * δ))) • (qR - qL)

lemma nsShockTanhInit_def (γ Ma μ x : ℝ) :
    nsShockTanhInit γ Ma μ x =
      let θ := nsShockTheta γ Ma;
      let δ := nsZeldovichShockWidth Ma μ;
      let qL : Fin 3 → ℝ := ![1, Ma * Real.sqrt γ, 1];
      let qR : Fin 3 → ℝ := ![1 / θ, θ * Ma * Real.sqrt γ, nsShockRightPressure γ θ];
      (1 / 2 : ℝ) • (qL + qR) + ((1 / 2 : ℝ) * Real.tanh (x / (2 * δ))) • (qR - qL) := by rfl

@[simp, grind =]
lemma nsShockTanhInit_apply (γ Ma μ x : ℝ) (i : Fin 3) :
    nsShockTanhInit γ Ma μ x i =
      let θ := nsShockTheta γ Ma;
      let δ := nsZeldovichShockWidth Ma μ;
      let qL : Fin 3 → ℝ := ![1, Ma * Real.sqrt γ, 1];
      let qR : Fin 3 → ℝ := ![1 / θ, θ * Ma * Real.sqrt γ, nsShockRightPressure γ θ];
      (1 / 2 : ℝ) * (qL i + qR i) +
        (1 / 2 : ℝ) * Real.tanh (x / (2 * δ)) * (qR i - qL i) := by rfl

/-- Positivity of `nsZeldovichShockWidth`, viscous-shock Knudsen number identity
`nsKnudsen μ a δ 1 = μ / (a * δ)`, midpoint value at `x = 0`, and asymptotic limits of
`nsShockTanhInit` as `x → ∓∞`. -/
theorem nsZeldovichShockWidth_and_init_properties (γ : ℝ) {Ma μ : ℝ} (hMa : 1 < Ma)
    (hμ : 0 < μ) :
    let δ := nsZeldovichShockWidth Ma μ
    let θ := nsShockTheta γ Ma
    let qL : Fin 3 → ℝ := ![1, Ma * Real.sqrt γ, 1]
    let qR : Fin 3 → ℝ := ![1 / θ, θ * Ma * Real.sqrt γ, nsShockRightPressure γ θ]
    0 < δ ∧
      (∀ a : ℝ, nsKnudsen μ a δ 1 = μ / (a * δ)) ∧
      nsShockTanhInit γ Ma μ 0 = (1 / 2 : ℝ) • (qL + qR) ∧
      Filter.Tendsto (nsShockTanhInit γ Ma μ) Filter.atBot (𝓝 qL) ∧
      Filter.Tendsto (nsShockTanhInit γ Ma μ) Filter.atTop (𝓝 qR) := by
  intro δ θ qL qR
  have hMa0 : 0 < Ma := by linarith
  have hMasq : 0 < Ma ^ 2 - 1 := by nlinarith
  have hsqrt : 0 < Real.sqrt (Real.pi / 2) := Real.sqrt_pos.mpr (div_pos Real.pi_pos two_pos)
  have hδ : 0 < δ := by dsimp [δ]; rw [nsZeldovichShockWidth_apply]; positivity
  have htanh_top : Filter.Tendsto Real.tanh Filter.atTop (𝓝 1) := by
    have hfun : Real.tanh = fun y : ℝ ↦ (1 - Real.exp (-(2 * y))) / (1 + Real.exp (-(2 * y))) := by
      ext y; rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hne : Real.exp y ≠ 0 := Real.exp_ne_zero y
      have he : Real.exp (-y) = Real.exp y * Real.exp (-(2 * y)) := by
        rw [← Real.exp_add]; ring_nf
      field_simp; rw [he]; ring
    rw [hfun]
    have hexp : Filter.Tendsto (fun y : ℝ ↦ Real.exp (-(2 * y))) Filter.atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Filter.tendsto_neg_atBot_iff.mpr
        (by simpa using Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
    have hdiv := ((tendsto_const_nhds (x := (1 : ℝ))).sub hexp).div
      ((tendsto_const_nhds (x := (1 : ℝ))).add hexp) (by norm_num)
    rw [sub_zero, add_zero, div_one] at hdiv
    exact hdiv.congr fun _ ↦ rfl
  have htanh_bot : Filter.Tendsto Real.tanh Filter.atBot (𝓝 (-1)) := by
    have hneg : Real.tanh = fun y : ℝ ↦ -Real.tanh (-y) := by
      ext y; simp [Real.tanh_neg]
    rw [hneg]
    simpa using (htanh_top.comp Filter.tendsto_neg_atBot_atTop).neg
  have hlin_top : Filter.Tendsto (fun x : ℝ ↦ x / (2 * δ)) Filter.atTop Filter.atTop := by
    have hinv : 0 < (2 * δ)⁻¹ := inv_pos.mpr (mul_pos two_pos hδ)
    simpa [div_eq_mul_inv] using Filter.tendsto_id.atTop_mul_const hinv
  have hlin_bot : Filter.Tendsto (fun x : ℝ ↦ x / (2 * δ)) Filter.atBot Filter.atBot := by
    have hinv : 0 < (2 * δ)⁻¹ := inv_pos.mpr (mul_pos two_pos hδ)
    simpa [div_eq_mul_inv] using Filter.tendsto_id.atBot_mul_const hinv
  refine ⟨hδ, fun a ↦ by simp [nsKnudsen_apply], ?_, ?_, ?_⟩
  · ext i; fin_cases i <;> simp [nsShockTanhInit_apply, qL, qR, θ]
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hlim : (1 / 2 : ℝ) * (qL i + qR i) + (1 / 2 : ℝ) * (-1) * (qR i - qL i) = qL i := by ring
    rw [← hlim]
    exact ((tendsto_const_nhds (x := (1 / 2 : ℝ) * (qL i + qR i))).add
      (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (htanh_bot.comp hlin_bot)).mul_const
        (qR i - qL i))).congr (fun x ↦ by simp [nsShockTanhInit_apply, θ, δ, qL, qR])
  · refine tendsto_pi_nhds.mpr fun i ↦ ?_
    have hlim : (1 / 2 : ℝ) * (qL i + qR i) + (1 / 2 : ℝ) * 1 * (qR i - qL i) = qR i := by ring
    rw [← hlim]
    exact ((tendsto_const_nhds (x := (1 / 2 : ℝ) * (qL i + qR i))).add
      (((tendsto_const_nhds (x := (1 / 2 : ℝ))).mul (htanh_top.comp hlin_top)).mul_const
        (qR i - qL i))).congr (fun x ↦ by simp [nsShockTanhInit_apply, θ, δ, qL, qR])

/-- Zero-crossing of Zeldovich's analytical shock coordinate at the midpoint specific volume
`u_in = (1 + θ) / 2`. -/
theorem nsZeldovichPosition_midpoint {γ Ma : ℝ} (μ : ℝ) (hγ : 1 < γ) (hMa : 1 < Ma) :
    nsZeldovichPosition γ Ma μ ((1 + nsShockTheta γ Ma) / 2) = 0 := by
  obtain ⟨_, _, hθ_lt1, _⟩ := nsShockTheta_bounds hγ hMa
  have hd1 : (1 + nsShockTheta γ Ma) / 2 - nsShockTheta γ Ma ≠ 0 := by linarith
  have hd2 : 1 - (1 + nsShockTheta γ Ma) / 2 ≠ 0 := by linarith
  rw [nsZeldovichPosition_apply, div_self hd1, div_self hd2, Real.log_one]; ring

/-- Exact derivative `dx / dv < 0` of `nsZeldovichPosition γ Ma μ` on the physical specific-volume
interval `Set.Ioo (nsShockTheta γ Ma) 1`. -/
theorem hasDerivAt_nsZeldovichPosition {γ Ma μ v : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) (hμ : 0 < μ)
    (hv : v ∈ Set.Ioo (nsShockTheta γ Ma) 1) :
    let θ := nsShockTheta γ Ma
    HasDerivAt (nsZeldovichPosition γ Ma μ)
      (-(8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)) * (v / ((1 - v) * (v - θ)))) v ∧
      deriv (nsZeldovichPosition γ Ma μ) v < 0 := by
  intro θ; dsimp only [θ]
  obtain ⟨hθ_pos, _, hθ_lt1, _⟩ := nsShockTheta_bounds hγ hMa
  obtain ⟨hv_lo, hv_hi⟩ := hv
  set θ₀ := nsShockTheta γ Ma
  have hγ0 : 0 < γ := by linarith
  have hγp : 0 < γ + 1 := by linarith
  have hMa0 : 0 < Ma := by linarith
  have h1θ : 0 < 1 - θ₀ := sub_pos.mpr hθ_lt1
  have hv_pos : 0 < v := lt_trans hθ_pos hv_lo
  have hvθ : 0 < v - θ₀ := sub_pos.mpr hv_lo
  have h1v : 0 < 1 - v := sub_pos.mpr hv_hi
  set u_in := (1 + θ₀) / 2
  have hu1 : 0 < u_in - θ₀ := by dsimp [u_in]; linarith
  have hu2 : 0 < 1 - u_in := by dsimp [u_in]; linarith
  have hq1_pos : 0 < (v - θ₀) / (u_in - θ₀) := div_pos hvθ hu1
  have hq2_pos : 0 < (1 - v) / (1 - u_in) := div_pos h1v hu2
  have hd_q1 : HasDerivAt (fun w ↦ (w - θ₀) / (u_in - θ₀)) (1 / (u_in - θ₀)) v := by
    simpa [one_div] using ((hasDerivAt_id v).sub_const θ₀).div_const (u_in - θ₀)
  have hd_q2 : HasDerivAt (fun w ↦ (1 - w) / (1 - u_in)) (-1 / (1 - u_in)) v := by
    have hsub : HasDerivAt (fun w ↦ 1 - w) (-1) v := by
      simpa using (hasDerivAt_const v (1 : ℝ)).fun_sub (hasDerivAt_id v)
    simpa [neg_div] using hsub.div_const (1 - u_in)
  have hl1 := (hd_q1.log hq1_pos.ne').const_mul (θ₀ / (1 - θ₀))
  have hl2 := (hd_q2.log hq2_pos.ne').const_mul (1 / (1 - θ₀))
  set C := 8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)
  have hC_pos : 0 < C := by
    have : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    positivity
  have htot : HasDerivAt (nsZeldovichPosition γ Ma μ) (-C * (v / ((1 - v) * (v - θ₀)))) v := by
    have hfun : nsZeldovichPosition γ Ma μ = fun w ↦
        -C * (θ₀ / (1 - θ₀) * Real.log ((w - θ₀) / (u_in - θ₀)) -
          1 / (1 - θ₀) * Real.log ((1 - w) / (1 - u_in))) := by
      ext w; rw [nsZeldovichPosition_apply]
    rw [hfun]
    refine ((hl1.fun_sub hl2).const_mul (-C)).congr_deriv ?_
    field_simp [h1θ.ne', hvθ.ne', h1v.ne', hu1.ne', hu2.ne']; ring
  exact ⟨htot, by
    rw [htot.deriv]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hC_pos) (div_pos hv_pos (mul_pos h1v hvθ))⟩

/-- Strict decreasing monotonicity of `nsZeldovichPosition γ Ma μ` on `(θ, 1)`. -/
theorem nsZeldovichPosition_strictAntiOn {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma)
    (hμ : 0 < μ) :
    StrictAntiOn (nsZeldovichPosition γ Ma μ) (Set.Ioo (nsShockTheta γ Ma) 1) := by
  have hcont : ContinuousOn (nsZeldovichPosition γ Ma μ) (Set.Ioo (nsShockTheta γ Ma) 1) :=
    fun v hv ↦ (hasDerivAt_nsZeldovichPosition hγ hMa hμ hv).1.continuousAt.continuousWithinAt
  refine strictAntiOn_of_deriv_neg (convex_Ioo _ _) hcont fun v hv ↦ ?_
  rw [interior_Ioo] at hv
  exact (hasDerivAt_nsZeldovichPosition hγ hMa hμ hv).2

/-- Downstream asymptotic limit `x(v) → +∞` as `v → θ⁺`. -/
theorem nsZeldovichPosition_tendsto_theta {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma)
    (hμ : 0 < μ) :
    Filter.Tendsto (nsZeldovichPosition γ Ma μ)
      (𝓝[>] (nsShockTheta γ Ma)) Filter.atTop := by
  obtain ⟨hθ_pos, _, hθ_lt1, _⟩ := nsShockTheta_bounds hγ hMa
  set θ := nsShockTheta γ Ma
  set u_in := (1 + θ) / 2
  set C := 8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)
  have hγ0 : 0 < γ := by linarith
  have hγp : 0 < γ + 1 := by linarith
  have hMa0 : 0 < Ma := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hu1 : 0 < u_in - θ := by dsimp [u_in]; linarith
  have hu2 : 0 < 1 - u_in := by dsimp [u_in]; linarith
  have hC_pos : 0 < C := by
    have : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    positivity
  rw [Filter.tendsto_atTop]; intro B
  let M : ℝ := max B 0
  let δ : ℝ := min (u_in - θ) ((u_in - θ) * Real.exp (-(M * (1 - θ) / (C * θ))))
  have hδ_pos : 0 < δ := lt_min hu1 (mul_pos hu1 (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (gt_mem_nhds (by linarith : θ < θ + δ))] with v hv_gt hv_lt
  have hv_pos : 0 < v - θ := sub_pos.mpr hv_gt
  have hv_le1 : v - θ < u_in - θ := lt_of_lt_of_le (by linarith) (min_le_left _ _)
  have hv_le2 : v - θ < (u_in - θ) * Real.exp (-(M * (1 - θ) / (C * θ))) :=
    lt_of_lt_of_le (by linarith) (min_le_right _ _)
  have hlog1 : Real.log ((v - θ) / (u_in - θ)) < -(M * (1 - θ) / (C * θ)) :=
    (Real.log_lt_iff_lt_exp (div_pos hv_pos hu1)).mpr ((div_lt_iff₀ hu1).mpr (by linarith))
  have hlog2_nn : 0 ≤ Real.log ((1 - v) / (1 - u_in)) :=
    Real.log_nonneg ((le_div_iff₀ hu2).mpr (by linarith))
  have hcoef1 : 0 < C * (θ / (1 - θ)) := by positivity
  have hcoef2 : 0 < C * (1 / (1 - θ)) := by positivity
  have hterm1 : M ≤ -(C * (θ / (1 - θ))) * Real.log ((v - θ) / (u_in - θ)) := by
    have hm := mul_lt_mul_of_pos_left hlog1 hcoef1
    have hc : C * (θ / (1 - θ)) * -(M * (1 - θ) / (C * θ)) = -M := by
      field_simp [hC_pos.ne', hθ_pos.ne', h1θ.ne']
    rw [hc] at hm; linarith
  have hterm2 : 0 ≤ C * (1 / (1 - θ)) * Real.log ((1 - v) / (1 - u_in)) :=
    mul_nonneg hcoef2.le hlog2_nn
  have hexpand : nsZeldovichPosition γ Ma μ v =
      -(C * (θ / (1 - θ))) * Real.log ((v - θ) / (u_in - θ)) +
        C * (1 / (1 - θ)) * Real.log ((1 - v) / (1 - u_in)) := by
    rw [nsZeldovichPosition_apply]; ring
  rw [hexpand]; exact (le_max_left B 0).trans (by linarith)

/-- Upstream asymptotic limit `x(v) → -∞` as `v → 1⁻`. -/
theorem nsZeldovichPosition_tendsto_one {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma)
    (hμ : 0 < μ) :
    Filter.Tendsto (nsZeldovichPosition γ Ma μ) (𝓝[<] 1) Filter.atBot := by
  obtain ⟨hθ_pos, _, hθ_lt1, _⟩ := nsShockTheta_bounds hγ hMa
  set θ := nsShockTheta γ Ma
  set u_in := (1 + θ) / 2
  set C := 8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)
  have hγ0 : 0 < γ := by linarith
  have hγp : 0 < γ + 1 := by linarith
  have hMa0 : 0 < Ma := by linarith
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ_lt1
  have hu1 : 0 < u_in - θ := by dsimp [u_in]; linarith
  have hu2 : 0 < 1 - u_in := by dsimp [u_in]; linarith
  have hC_pos : 0 < C := by
    have : 0 < Real.sqrt γ := Real.sqrt_pos.mpr hγ0
    positivity
  rw [Filter.tendsto_atBot]; intro B
  let M : ℝ := max (-B) 0
  let δ : ℝ := min (1 - u_in) ((1 - u_in) * Real.exp (-(M * (1 - θ) / C)))
  have hδ_pos : 0 < δ := lt_min hu2 (mul_pos hu2 (Real.exp_pos _))
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (lt_mem_nhds (by linarith : 1 - δ < 1))] with v hv_lt hv_gt
  have h1v : 0 < 1 - v := sub_pos.mpr hv_lt
  have hv_le1 : 1 - v < 1 - u_in := lt_of_lt_of_le (by linarith) (min_le_left _ _)
  have hv_le2 : 1 - v < (1 - u_in) * Real.exp (-(M * (1 - θ) / C)) :=
    lt_of_lt_of_le (by linarith) (min_le_right _ _)
  have hlog2 : Real.log ((1 - v) / (1 - u_in)) < -(M * (1 - θ) / C) :=
    (Real.log_lt_iff_lt_exp (div_pos h1v hu2)).mpr ((div_lt_iff₀ hu2).mpr (by linarith))
  have hlog1_nn : 0 ≤ Real.log ((v - θ) / (u_in - θ)) :=
    Real.log_nonneg ((le_div_iff₀ hu1).mpr (by linarith))
  have hcoef1 : 0 < C * (θ / (1 - θ)) := by positivity
  have hcoef2 : 0 < C * (1 / (1 - θ)) := by positivity
  have hterm2 : C * (1 / (1 - θ)) * Real.log ((1 - v) / (1 - u_in)) ≤ -M := by
    have hm := mul_lt_mul_of_pos_left hlog2 hcoef2
    have hc : C * (1 / (1 - θ)) * -(M * (1 - θ) / C) = -M := by field_simp [hC_pos.ne', h1θ.ne']
    rw [hc] at hm; linarith
  have hterm1 : -(C * (θ / (1 - θ))) * Real.log ((v - θ) / (u_in - θ)) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hcoef1.le) hlog1_nn
  have hexpand : nsZeldovichPosition γ Ma μ v =
      -(C * (θ / (1 - θ))) * Real.log ((v - θ) / (u_in - θ)) +
        C * (1 / (1 - θ)) * Real.log ((1 - v) / (1 - u_in)) := by
    rw [nsZeldovichPosition_apply]; ring
  have hM : -B ≤ M := le_max_left (-B) 0
  rw [hexpand]; linarith

/-- Global order-reversing bijection `Set.BijOn (nsZeldovichPosition γ Ma μ) (Set.Ioo θ 1) Set.univ`
for `1 < γ`, `1 < Ma`, and `0 < μ`. -/
theorem nsZeldovichPosition_bijOn {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) (hμ : 0 < μ) :
    Set.BijOn (nsZeldovichPosition γ Ma μ) (Set.Ioo (nsShockTheta γ Ma) 1) Set.univ := by
  obtain ⟨_, _, hθ_lt1, _⟩ := nsShockTheta_bounds hγ hMa
  set θ := nsShockTheta γ Ma
  have hanti := nsZeldovichPosition_strictAntiOn hγ hMa hμ
  refine ⟨Set.mapsTo_univ _ _, hanti.injOn, fun y _ ↦ ?_⟩
  have htop := (Filter.tendsto_atTop.mp (nsZeldovichPosition_tendsto_theta hγ hMa hμ)) y
  have hmem_θ : Set.Ioo θ 1 ∈ 𝓝[>] θ :=
    Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (gt_mem_nhds hθ_lt1))
  obtain ⟨v₁, hv₁_ge, hv₁_mem⟩ := (htop.and hmem_θ).exists
  have hbot := (Filter.tendsto_atBot.mp (nsZeldovichPosition_tendsto_one hγ hMa hμ)) y
  have hmem_1 : Set.Ioo θ 1 ∈ 𝓝[<] 1 :=
    Filter.inter_mem (nhdsWithin_le_nhds (lt_mem_nhds hθ_lt1)) self_mem_nhdsWithin
  obtain ⟨v₂, hv₂_le, hv₂_mem⟩ := (hbot.and hmem_1).exists
  let a := min v₁ v₂
  let b := max v₁ v₂
  have hab : a ≤ b := (min_le_left v₁ v₂).trans (le_max_left v₁ v₂)
  have ha_mem : a ∈ Set.Ioo θ 1 := ⟨lt_min hv₁_mem.1 hv₂_mem.1,
    lt_of_le_of_lt (min_le_left _ _) hv₁_mem.2⟩
  have hb_mem : b ∈ Set.Ioo θ 1 := ⟨lt_of_lt_of_le hv₁_mem.1 (le_max_left _ _),
    max_lt hv₁_mem.2 hv₂_mem.2⟩
  have hsub : Set.Icc a b ⊆ Set.Ioo θ 1 := fun z hz ↦
    ⟨lt_of_lt_of_le ha_mem.1 hz.1, lt_of_le_of_lt hz.2 hb_mem.2⟩
  have hcont_ab : ContinuousOn (nsZeldovichPosition γ Ma μ) (Set.Icc a b) := fun z hz ↦
    (hasDerivAt_nsZeldovichPosition hγ hMa hμ (hsub hz)).1.continuousAt.continuousWithinAt
  have hfa : y ≤ nsZeldovichPosition γ Ma μ a :=
    hv₁_ge.trans (hanti.antitoneOn ha_mem hv₁_mem (min_le_left v₁ v₂))
  have hfb : nsZeldovichPosition γ Ma μ b ≤ y :=
    (hanti.antitoneOn hv₂_mem hb_mem (le_max_right v₁ v₂)).trans hv₂_le
  obtain ⟨v, hv_ab, hfv⟩ := intermediate_value_Icc' hab hcont_ab ⟨hfb, hfa⟩
  exact ⟨v, hsub hv_ab, hfv⟩

/-- Inverse Zeldovich specific-volume profile `v(x) = 1 / ρ(x) ∈ (θ, 1)` solving
`nsZeldovichPosition γ Ma μ (v(x)) = x`. -/
noncomputable def nsZeldovichSpecificVolume (γ Ma μ x : ℝ) : ℝ :=
  let θ := nsShockTheta γ Ma;
  @dite ℝ (∃ v ∈ Set.Ioo θ 1, nsZeldovichPosition γ Ma μ v = x)
    (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (1 + θ) / 2)

lemma nsZeldovichSpecificVolume_def (γ Ma μ x : ℝ) :
    nsZeldovichSpecificVolume γ Ma μ x =
      let θ := nsShockTheta γ Ma;
      @dite ℝ (∃ v ∈ Set.Ioo θ 1, nsZeldovichPosition γ Ma μ v = x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h)
        (fun _ ↦ (1 + θ) / 2) := by rfl

/-- Exact Zeldovich steady viscous-shock conservative state profile `u(x) = ![ρ(x), j(x), E(x)]`
for Prandtl number `Pr = 3 / 4`. -/
noncomputable def nsZeldovichState (γ Ma μ x : ℝ) : Fin 3 → ℝ :=
  let v := nsZeldovichSpecificVolume γ Ma μ x;
  nsPrimitiveToConservative γ (1 / v) (nsZeldovichVelocity γ Ma v)
    (nsZeldovichPressure γ Ma v)

lemma nsZeldovichState_def (γ Ma μ x : ℝ) :
    nsZeldovichState γ Ma μ x =
      let v := nsZeldovichSpecificVolume γ Ma μ x;
      nsPrimitiveToConservative γ (1 / v) (nsZeldovichVelocity γ Ma v)
        (nsZeldovichPressure γ Ma v) := by rfl

@[simp, grind =]
lemma nsZeldovichState_zero (γ Ma μ x : ℝ) :
    nsZeldovichState γ Ma μ x 0 = 1 / nsZeldovichSpecificVolume γ Ma μ x := by
  simp [nsZeldovichState_def]

@[simp, grind =]
lemma nsZeldovichState_one (γ Ma μ x : ℝ) :
    nsZeldovichState γ Ma μ x 1 =
      (1 / nsZeldovichSpecificVolume γ Ma μ x) *
        nsZeldovichVelocity γ Ma (nsZeldovichSpecificVolume γ Ma μ x) := by
  simp [nsZeldovichState_def]

@[simp, grind =]
lemma nsZeldovichState_two (γ Ma μ x : ℝ) :
    nsZeldovichState γ Ma μ x 2 =
      nsZeldovichPressure γ Ma (nsZeldovichSpecificVolume γ Ma μ x) / (γ - 1) +
        (1 / nsZeldovichSpecificVolume γ Ma μ x) *
          (nsZeldovichVelocity γ Ma (nsZeldovichSpecificVolume γ Ma μ x)) ^ 2 / 2 := by
  simp [nsZeldovichState_def]

/-- Exact inversion, midpoint, strict monotonicity, ODE derivative, and physical admissibility of
`nsZeldovichSpecificVolume` and `nsZeldovichState` for all `x : ℝ` (`1 < γ`, `1 < Ma`, `0 < μ`). -/
theorem nsZeldovichSpecificVolume_spec {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) (hμ : 0 < μ) :
    let θ := nsShockTheta γ Ma
    let g := nsZeldovichSpecificVolume γ Ma μ
    (∀ x : ℝ, g x ∈ Set.Ioo θ 1) ∧
      (∀ x : ℝ, nsZeldovichPosition γ Ma μ (g x) = x) ∧
      (∀ v ∈ Set.Ioo θ 1, g (nsZeldovichPosition γ Ma μ v) = v) ∧
      g 0 = (1 + θ) / 2 ∧
      StrictAnti g ∧
      (∀ x : ℝ, HasDerivAt g
        (-(3 * (γ + 1) * Ma / (8 * Real.sqrt γ * μ)) *
          ((1 - g x) * (g x - θ) / g x)) x) ∧
      (∀ x : ℝ, IsPhysicalNSState γ (nsZeldovichState γ Ma μ x)) := by
  intro θ g; dsimp only [θ, g]
  set θ₀ := nsShockTheta γ Ma
  set g₀ := nsZeldovichSpecificVolume γ Ma μ
  obtain ⟨hθ_pos, _, hθ_lt1, _⟩ := nsShockTheta_bounds hγ hMa
  have hbij := nsZeldovichPosition_bijOn hγ hMa hμ
  have hanti_f := nsZeldovichPosition_strictAntiOn hγ hMa hμ
  have hex : ∀ x : ℝ, ∃ v ∈ Set.Ioo θ₀ 1, nsZeldovichPosition γ Ma μ v = x := fun x ↦
    hbij.surjOn (Set.mem_univ x)
  have hg_pair : ∀ x : ℝ, g₀ x ∈ Set.Ioo θ₀ 1 ∧ nsZeldovichPosition γ Ma μ (g₀ x) = x := fun x ↦ by
    have hd : g₀ x = Classical.choose (hex x) := by
      change @dite ℝ (∃ v ∈ Set.Ioo θ₀ 1, nsZeldovichPosition γ Ma μ v = x)
        (Classical.propDecidable _) (fun h ↦ Classical.choose h) (fun _ ↦ (1 + θ₀) / 2) =
        Classical.choose (hex x)
      exact dite_eq_left_of_eq_true (eq_true (hex x))
    rw [hd]; exact Classical.choose_spec (hex x)
  have hg_mem : ∀ x : ℝ, g₀ x ∈ Set.Ioo θ₀ 1 := fun x ↦ (hg_pair x).1
  have hfg : ∀ x : ℝ, nsZeldovichPosition γ Ma μ (g₀ x) = x := fun x ↦ (hg_pair x).2
  have hgf : ∀ v ∈ Set.Ioo θ₀ 1, g₀ (nsZeldovichPosition γ Ma μ v) = v := fun v hv ↦
    hbij.injOn (hg_mem _) hv (hfg (nsZeldovichPosition γ Ma μ v))
  have hg0 : g₀ 0 = (1 + θ₀) / 2 := by
    rw [← nsZeldovichPosition_midpoint μ hγ hMa, hgf _ ⟨by linarith, by linarith⟩]
  have hg_anti : StrictAnti g₀ := fun x y hxy ↦ by
    by_contra hnot; push Not at hnot
    have hle := hanti_f.antitoneOn (hg_mem x) (hg_mem y) hnot
    rw [hfg x, hfg y] at hle; linarith
  have hg_cont : ∀ x : ℝ, ContinuousAt g₀ x := fun x ↦ by
    rw [Metric.continuousAt_iff]; intro ε hε
    have hx_mem := hg_mem x
    let v₁ := max ((θ₀ + g₀ x) / 2) (g₀ x - ε / 2)
    let v₂ := min ((g₀ x + 1) / 2) (g₀ x + ε / 2)
    have hv₁_mem : v₁ ∈ Set.Ioo θ₀ 1 :=
      ⟨lt_of_lt_of_le (by linarith [hx_mem.1]) (le_max_left _ _),
        (max_lt (by linarith [hx_mem.1, hx_mem.2]) (by linarith)).trans_le hx_mem.2.le⟩
    have hv₂_mem : v₂ ∈ Set.Ioo θ₀ 1 :=
      ⟨hx_mem.1.trans (lt_min (by linarith [hx_mem.1, hx_mem.2]) (by linarith)),
        lt_of_le_of_lt (min_le_left _ _) (by linarith [hx_mem.2])⟩
    let x₁ := nsZeldovichPosition γ Ma μ v₁
    let x₂ := nsZeldovichPosition γ Ma μ v₂
    have hx₂_lt : x₂ < x := by
      rw [← hfg x]; exact hanti_f (hg_mem x) hv₂_mem (lt_min (by linarith [hx_mem.2]) (by linarith))
    have hx₁_gt : x < x₁ := by
      rw [← hfg x]; exact hanti_f hv₁_mem (hg_mem x) (max_lt (by linarith [hx_mem.1]) (by linarith))
    refine ⟨min (x - x₂) (x₁ - x), lt_min (sub_pos.mpr hx₂_lt) (sub_pos.mpr hx₁_gt),
      fun y hy ↦ ?_⟩
    rw [Real.dist_eq] at hy ⊢
    have hy_lo : x₂ < y := by linarith [(abs_lt.mp (lt_of_lt_of_le hy (min_le_left _ _))).1]
    have hy_hi : y < x₁ := by linarith [(abs_lt.mp (lt_of_lt_of_le hy (min_le_right _ _))).2]
    have hgy_lo : v₁ < g₀ y := by rw [← hgf v₁ hv₁_mem]; exact hg_anti hy_hi
    have hgy_hi : g₀ y < v₂ := by rw [← hgf v₂ hv₂_mem]; exact hg_anti hy_lo
    rw [abs_lt]
    exact ⟨by linarith [le_max_right ((θ₀ + g₀ x) / 2) (g₀ x - ε / 2)],
      by linarith [min_le_right ((g₀ x + 1) / 2) (g₀ x + ε / 2)]⟩
  have hg_deriv : ∀ x : ℝ, HasDerivAt g₀
      (-(3 * (γ + 1) * Ma / (8 * Real.sqrt γ * μ)) *
        ((1 - g₀ x) * (g₀ x - θ₀) / g₀ x)) x := fun x ↦ by
    obtain ⟨hf_d, hf_neg⟩ := hasDerivAt_nsZeldovichPosition hγ hMa hμ (hg_mem x)
    change HasDerivAt (nsZeldovichPosition γ Ma μ)
      (-(8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)) *
        (g₀ x / ((1 - g₀ x) * (g₀ x - θ₀)))) (g₀ x) at hf_d
    have hf_ne : -(8 * Real.sqrt γ * μ / (3 * (γ + 1) * Ma)) *
        (g₀ x / ((1 - g₀ x) * (g₀ x - θ₀))) ≠ 0 := by
      rw [← hf_d.deriv]; exact hf_neg.ne
    have hinv := HasDerivAt.of_local_left_inverse (hg_cont x) hf_d hf_ne
      (Filter.Eventually.of_forall hfg)
    refine hinv.congr_deriv ?_
    have hγ0 : 0 < γ := by linarith
    have hsqrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
    have hγp_ne : γ + 1 ≠ 0 := by linarith
    have hMa_ne : Ma ≠ 0 := by linarith
    have hgx_ne : g₀ x ≠ 0 := (lt_trans hθ_pos (hg_mem x).1).ne'
    have h1gx : 1 - g₀ x ≠ 0 := (sub_pos.mpr (hg_mem x).2).ne'
    have hgxθ : g₀ x - θ₀ ≠ 0 := (sub_pos.mpr (hg_mem x).1).ne'
    field_simp [hsqrt_ne, hμ.ne', hγp_ne, hMa_ne, hgx_ne, h1gx, hgxθ]
  have hg_phys : ∀ x : ℝ, IsPhysicalNSState γ (nsZeldovichState γ Ma μ x) := fun x ↦ by
    rw [nsZeldovichState_def, isPhysicalNSState_nsPrimitiveToConservative_iff hγ]
    obtain ⟨hlo, hhi⟩ := hg_mem x
    have hv_pos : 0 < g₀ x := lt_trans hθ_pos hlo
    have h1vsq : 0 < 1 - (g₀ x) ^ 2 := by nlinarith
    have hγ1 : 0 < γ - 1 := sub_pos.mpr hγ
    have hMa0 : 0 < Ma := by linarith
    exact ⟨div_pos one_pos hv_pos, by rw [nsZeldovichPressure_apply]; positivity⟩
  exact ⟨hg_mem, hfg, hgf, hg0, hg_anti, hg_deriv, hg_phys⟩

/-- Asymptotic Rankine–Hugoniot limits of Zeldovich's steady viscous shock profile:
`u(x) → nsShockLeftState γ Ma` as `x → -∞` and `u(x) → nsShockRightState γ Ma` as `x → +∞`. -/
theorem nsZeldovichState_tendsto {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma) (hμ : 0 < μ) :
    Filter.Tendsto (nsZeldovichSpecificVolume γ Ma μ) Filter.atBot (𝓝 1) ∧
      Filter.Tendsto (nsZeldovichSpecificVolume γ Ma μ)
        Filter.atTop (𝓝 (nsShockTheta γ Ma)) ∧
      Filter.Tendsto (nsZeldovichState γ Ma μ)
        Filter.atBot (𝓝 (nsShockLeftState γ Ma)) ∧
      Filter.Tendsto (nsZeldovichState γ Ma μ)
        Filter.atTop (𝓝 (nsShockRightState γ Ma)) := by
  obtain ⟨hθ_pos, _, hθ_lt1, _⟩ := nsShockTheta_bounds hγ hMa
  obtain ⟨hPR_eq, _⟩ := nsShockRightPressure_eq_and_gt_one hγ hMa
  obtain ⟨hg_mem, _, hgf, _, hg_anti, _, _⟩ := nsZeldovichSpecificVolume_spec hγ hMa hμ
  set θ := nsShockTheta γ Ma
  set g := nsZeldovichSpecificVolume γ Ma μ
  have ht_bot : Filter.Tendsto g Filter.atBot (𝓝 1) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_atBot]
    let v₀ := max ((θ + 1) / 2) (1 - ε / 2)
    have hv₀_mem : v₀ ∈ Set.Ioo θ 1 :=
      ⟨lt_of_lt_of_le (by linarith) (le_max_left _ _), max_lt (by linarith) (by linarith)⟩
    refine ⟨nsZeldovichPosition γ Ma μ v₀, fun x hx ↦ ?_⟩
    have hge : v₀ ≤ g x := by rw [← hgf v₀ hv₀_mem]; exact hg_anti.antitone hx
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right ((θ + 1) / 2) (1 - ε / 2)], by linarith [(hg_mem x).2]⟩
  have ht_top : Filter.Tendsto g Filter.atTop (𝓝 θ) := by
    rw [Metric.tendsto_nhds]; intro ε hε; rw [Filter.eventually_atTop]
    let v₀ := min ((θ + 1) / 2) (θ + ε / 2)
    have hv₀_mem : v₀ ∈ Set.Ioo θ 1 :=
      ⟨lt_min (by linarith) (by linarith), lt_of_le_of_lt (min_le_left _ _) (by linarith)⟩
    refine ⟨nsZeldovichPosition γ Ma μ v₀, fun x hx ↦ ?_⟩
    have hle : g x ≤ v₀ := by rw [← hgf v₀ hv₀_mem]; exact hg_anti.antitone hx
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [(hg_mem x).1], by linarith [min_le_right ((θ + 1) / 2) (θ + ε / 2)]⟩
  let Φ : ℝ → Fin 3 → ℝ := fun v ↦
    nsPrimitiveToConservative γ (1 / v) (nsZeldovichVelocity γ Ma v)
      (nsZeldovichPressure γ Ma v)
  have hΦ_cont : ∀ v : ℝ, v ≠ 0 → ContinuousAt Φ v := fun v hv ↦ by
    refine continuousAt_pi.mpr fun i ↦ ?_
    fin_cases i <;>
      simp only [Φ, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, nsPrimitiveToConservative_zero,
        nsPrimitiveToConservative_one, nsPrimitiveToConservative_two, nsZeldovichVelocity_apply,
        nsZeldovichPressure_apply] <;>
      fun_prop (disch := exact hv)
  have hΦ1 : Φ 1 = nsShockLeftState γ Ma := by
    refine (fin3_eq_iff _ _).mpr ⟨by simp [Φ], by simp [Φ], ?_⟩
    simp [Φ, nsZeldovichPressure_apply, nsZeldovichVelocity_apply]
  have hPθ : nsZeldovichPressure γ Ma θ = nsShockRightPressure γ θ := by
    have hMa_ne : Ma ≠ 0 := by linarith
    have hγp_ne : γ + 1 ≠ 0 := by linarith
    rw [hPR_eq, nsZeldovichPressure_apply]; field_simp [hθ_pos.ne', hγp_ne]
    simp only [θ, nsShockTheta_apply]; field_simp [hMa_ne, hγp_ne]; ring
  have hΦθ : Φ θ = nsShockRightState γ Ma := by
    simp only [Φ, nsShockRightState_def, nsZeldovichVelocity_apply, hPθ]; rfl
  exact ⟨ht_bot, ht_top,
    by rw [← hΦ1]; exact (hΦ_cont 1 one_ne_zero).tendsto.comp ht_bot,
    by rw [← hΦθ]; exact (hΦ_cont θ hθ_pos.ne').tendsto.comp ht_top⟩

private lemma hasDerivAt_nsZeldovichState {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma)
    (hμ : 0 < μ) (x : ℝ) :
    let θ := nsShockTheta γ Ma
    let v := nsZeldovichSpecificVolume γ Ma μ x
    let dv := -(3 * (γ + 1) * Ma / (8 * Real.sqrt γ * μ)) * ((1 - v) * (v - θ) / v)
    HasDerivAt (nsZeldovichState γ Ma μ)
      ![-(dv / v ^ 2), 0,
        (-(1 + (γ - 1) / 2 * Ma ^ 2) / ((γ - 1) * v ^ 2) + (γ - 1) / 2 * Ma ^ 2) * dv] x := by
  intro θ v dv; dsimp only [θ, v, dv]
  obtain ⟨hθ_pos, _, _, _⟩ := nsShockTheta_bounds hγ hMa
  obtain ⟨hg_mem, _, _, _, _, hg_deriv, _⟩ := nsZeldovichSpecificVolume_spec hγ hMa hμ
  have hγ0 : 0 ≤ γ := by linarith
  have hγ1_ne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hv_pos : ∀ y : ℝ, 0 < nsZeldovichSpecificVolume γ Ma μ y := fun y ↦
    lt_trans hθ_pos (hg_mem y).1
  have hgd := hg_deriv x
  rw [hasDerivAt_pi]; intro i
  fin_cases i
  · have h0_eq : (fun y ↦ nsZeldovichState γ Ma μ y 0) =
        fun y ↦ 1 / nsZeldovichSpecificVolume γ Ma μ y := by
      ext y; exact nsZeldovichState_zero γ Ma μ y
    change HasDerivAt (fun y ↦ nsZeldovichState γ Ma μ y 0) _ x
    rw [h0_eq]
    have h0 := (hasDerivAt_const x (1 : ℝ)).fun_div hgd (hv_pos x).ne'
    exact h0.congr_deriv (by simp only [Fin.zero_eta, Matrix.cons_val_zero]; ring)
  · change HasDerivAt (fun y ↦ nsZeldovichState γ Ma μ y 1) 0 x
    have h1_eq : (fun y : ℝ ↦ nsZeldovichState γ Ma μ y 1) =
        fun _ : ℝ ↦ Ma * Real.sqrt γ := by
      ext y
      have hy_ne := (hv_pos y).ne'
      simp only [nsZeldovichState_one, nsZeldovichVelocity_apply]
      field_simp [hy_ne]
    rw [h1_eq]; exact hasDerivAt_const x (Ma * Real.sqrt γ)
  · change HasDerivAt (fun y ↦ nsZeldovichState γ Ma μ y 2)
      ((-(1 + (γ - 1) / 2 * Ma ^ 2) / ((γ - 1) * (nsZeldovichSpecificVolume γ Ma μ x) ^ 2) +
        (γ - 1) / 2 * Ma ^ 2) * _) x
    have h2_eq : (fun y : ℝ ↦ nsZeldovichState γ Ma μ y 2) =
        fun y : ℝ ↦ ((1 + (γ - 1) / 2 * Ma ^ 2) / (γ - 1)) /
          nsZeldovichSpecificVolume γ Ma μ y +
          ((γ - 1) / 2 * Ma ^ 2) * nsZeldovichSpecificVolume γ Ma μ y := by
      ext y
      set vy := nsZeldovichSpecificVolume γ Ma μ y
      have hy_ne : vy ≠ 0 := (hv_pos y).ne'
      have hsq : (vy * Ma * Real.sqrt γ) ^ 2 = vy ^ 2 * Ma ^ 2 * γ := by
        calc (vy * Ma * Real.sqrt γ) ^ 2 = vy ^ 2 * Ma ^ 2 * (Real.sqrt γ) ^ 2 := by ring
          _ = vy ^ 2 * Ma ^ 2 * γ := by rw [Real.sq_sqrt hγ0]
      simp only [nsZeldovichState_two, nsZeldovichPressure_apply, nsZeldovichVelocity_apply]
      change (1 / vy * (1 + (γ - 1) / 2 * Ma ^ 2 * (1 - vy ^ 2))) / (γ - 1) +
          1 / vy * (vy * Ma * Real.sqrt γ) ^ 2 / 2 =
        (1 + (γ - 1) / 2 * Ma ^ 2) / (γ - 1) / vy + (γ - 1) / 2 * Ma ^ 2 * vy
      rw [hsq]; field_simp [hy_ne, hγ1_ne]; ring
    rw [h2_eq]
    have ha := (hasDerivAt_const x ((1 + (γ - 1) / 2 * Ma ^ 2) / (γ - 1))).fun_div
      hgd (hv_pos x).ne'
    have hb := hgd.const_mul ((γ - 1) / 2 * Ma ^ 2)
    refine (ha.fun_add hb).congr_deriv ?_
    field_simp [(hv_pos x).ne', hγ1_ne]; ring

/-- Exact integrated steady 1D compressible Navier–Stokes flux balance at `Pr = 3 / 4`: for all
`x : ℝ`, `f(u(x)) - D(u(x)) u'(x) = f(u_L) = f(u_R)`. -/
theorem nsZeldovichState_integrated_steady_ns {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma)
    (hμ : 0 < μ) (x : ℝ) :
    let u := nsZeldovichState γ Ma μ
    eulerFlux γ (u x) -
        nsDiffMatrix γ (μ / u x 0) (3 / 4) (u x) *ᵥ deriv u x =
      eulerFlux γ (nsShockLeftState γ Ma) := by
  intro u; dsimp only [u]
  obtain ⟨hθ_pos, _, _, _⟩ := nsShockTheta_bounds hγ hMa
  obtain ⟨hg_mem, _, _, _, _, _, _⟩ := nsZeldovichSpecificVolume_spec hγ hMa hμ
  have hγ0 : 0 < γ := by linarith
  have hγ1_ne : γ - 1 ≠ 0 := (sub_pos.mpr hγ).ne'
  have hγp_ne : γ + 1 ≠ 0 := by linarith
  have hMa_ne : Ma ≠ 0 := by linarith
  have hsqrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
  have hsq : (Real.sqrt γ) ^ 2 = γ := Real.sq_sqrt hγ0.le
  have hcu : (Real.sqrt γ) ^ 3 = γ * Real.sqrt γ := by rw [pow_succ, hsq]
  have hqu : (Real.sqrt γ) ^ 4 = γ ^ 2 := by
    calc (Real.sqrt γ) ^ 4 = ((Real.sqrt γ) ^ 2) ^ 2 := by ring
      _ = γ ^ 2 := by rw [hsq]
  have hv_pos : 0 < nsZeldovichSpecificVolume γ Ma μ x := lt_trans hθ_pos (hg_mem x).1
  have hρ_ne : (1 / nsZeldovichSpecificVolume γ Ma μ x) ≠ 0 := (div_pos one_pos hv_pos).ne'
  rw [(hasDerivAt_nsZeldovichState hγ hMa hμ x).deriv, nsShockLeftState_def,
    eulerFlux_nsPrimitiveToConservative hγ.ne' one_ne_zero]
  have hu_fx : eulerFlux γ (nsZeldovichState γ Ma μ x) =
      eulerFlux γ (nsPrimitiveToConservative γ (1 / nsZeldovichSpecificVolume γ Ma μ x)
        (nsZeldovichVelocity γ Ma (nsZeldovichSpecificVolume γ Ma μ x))
        (nsZeldovichPressure γ Ma (nsZeldovichSpecificVolume γ Ma μ x))) := rfl
  rw [hu_fx, eulerFlux_nsPrimitiveToConservative hγ.ne' hρ_ne]
  set v := nsZeldovichSpecificVolume γ Ma μ x
  refine (fin3_eq_iff _ _).mpr ⟨?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, nsDiffMatrix_apply,
      nsZeldovichVelocity_apply, Matrix.cons_val_zero, Fin.val_zero]
    field_simp [hv_pos.ne']; ring
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, nsDiffMatrix_apply,
      nsZeldovichState_zero, nsZeldovichState_one, nsZeldovichVelocity_apply,
      nsZeldovichPressure_apply, nsShockTheta_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
    field_simp [hv_pos.ne', hμ.ne', hγp_ne, hMa_ne, hsqrt_ne]
    ring_nf; simp only [hcu]; ring
  · simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three, nsDiffMatrix_apply,
      nsZeldovichState_zero, nsZeldovichState_one, nsZeldovichState_two, nsZeldovichVelocity_apply,
      nsZeldovichPressure_apply, nsShockTheta_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two]
    field_simp [hv_pos.ne', hμ.ne', hγ1_ne, hγp_ne, hMa_ne, hsqrt_ne]
    ring_nf; simp only [hsq, hqu]; ring

/-- Exact classical solution of the steady 1D compressible Navier–Stokes PDE at `Pr = 3 / 4`:
for all `x : ℝ`, both convective and viscous fluxes are differentiable at `x` and satisfy
`∂_x (f(u))(x) = ∂_x (D(u) ∂_x u)(x)`. -/
theorem nsZeldovichState_solves_steady_ns {γ Ma μ : ℝ} (hγ : 1 < γ) (hMa : 1 < Ma)
    (hμ : 0 < μ) (x : ℝ) :
    let u := nsZeldovichState γ Ma μ
    DifferentiableAt ℝ (fun y ↦ eulerFlux γ (u y)) x ∧
      DifferentiableAt ℝ
        (fun y ↦ nsDiffMatrix γ (μ / u y 0) (3 / 4) (u y) *ᵥ deriv u y) x ∧
      deriv (fun y ↦ eulerFlux γ (u y)) x =
        deriv (fun y ↦ nsDiffMatrix γ (μ / u y 0) (3 / 4) (u y) *ᵥ deriv u y) x := by
  intro u
  obtain ⟨_, _, _, _, _, _, hg_phys⟩ := nsZeldovichSpecificVolume_spec hγ hMa hμ
  have hρ_pos : 0 < u x 0 := (isPhysicalNSState_iff γ (u x) |>.mp (hg_phys x)).2.1
  have hu_diff : DifferentiableAt ℝ u x :=
    (hasDerivAt_nsZeldovichState hγ hMa hμ x).differentiableAt
  have hf_hd : HasDerivAt (fun y ↦ eulerFlux γ (u y))
      (eulerFluxJacobian γ (u x) *ᵥ deriv u x) x :=
    hasDerivAt_fderiv_mulVec3 (eulerFlux γ) (eulerFluxJacobian γ (u x)) u (deriv u x) x
      (hasFDerivAt_eulerFlux γ hρ_pos.ne') hu_diff.hasDerivAt
  have hvisc_eq : (fun y ↦ nsDiffMatrix γ (μ / u y 0) (3 / 4) (u y) *ᵥ deriv u y) =
      fun y ↦ eulerFlux γ (u y) - eulerFlux γ (nsShockLeftState γ Ma) := by
    ext y i
    have hy := congr_fun (nsZeldovichState_integrated_steady_ns hγ hMa hμ y) i
    simp only [Pi.sub_apply] at hy ⊢; linarith
  have hv_hd : HasDerivAt (fun y ↦ nsDiffMatrix γ (μ / u y 0) (3 / 4) (u y) *ᵥ deriv u y)
      (eulerFluxJacobian γ (u x) *ᵥ deriv u x) x := by
    rw [hvisc_eq]; exact hf_hd.sub_const (eulerFlux γ (nsShockLeftState γ Ma))
  exact ⟨hf_hd.differentiableAt, hv_hd.differentiableAt, hf_hd.deriv.trans hv_hd.deriv.symm⟩

end Section6_3

end Papers.arxiv_2310_08356
