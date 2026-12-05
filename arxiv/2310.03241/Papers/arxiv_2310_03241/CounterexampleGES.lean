module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: Alon Duvall and Eduardo Sontag, "Global exponential stability
(and contraction of an unforced system) does not imply entrainment to periodic
inputs", arXiv:2310.03241, https://arxiv.org/abs/2310.03241. Original paper
copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.ODE.RiemannianContraction.Basic

import PaperLib.Analysis.ODE.AutonomousFlow
import PaperLib.Analysis.ODE.LyapunovComparison
import PaperLib.Analysis.ODE.NonautonomousFlow
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Globally Exponentially Stable System Failing to Entrain to Periodic Inputs

This module formalizes Sections 2 and 3.1 of Alon Duvall and Eduardo Sontag,
*"Global exponential stability (and contraction of an unforced system) does not imply entrainment to
periodic inputs"* ([arXiv:2310.03241](https://arxiv.org/abs/2310.03241)), exhibiting a planar
input-driven ODE whose unforced dynamics are globally exponentially stable (GES) on
`EuclideanSpace ℝ (Fin 2)` yet fail to entrain to a `2π`-periodic continuous input.

1. **System dynamics and radial drift**: `gesCounterexampleField`,
   `gesCounterexampleUnforced`, and `gesCounterexampleRadial`, with radial inner-product
   identity `inner_gesCounterexampleField` and derivatives.
2. **Global exponential stability of the unforced system**:
   `isGloballyExpStable_gesCounterexampleUnforced` establishes
   `‖x t‖ ≤ exp (-(1/2)*(t - t₀)) * ‖x t₀‖` for all forward solutions via
   `gesCounterexampleRadial_le_neg_half` and quadratic Lyapunov decay.
3. **Strict local maximum of the radial drift**: `exists_strictLocalMax_gesCounterexampleRadial`
   constructs `r* ∈ (√(2π), √(5π/2))` satisfying the critical-point equation, negative second
   derivative, and strict local maximum property, packaged in `gesCounterexampleRStar`.
4. **Forced periodic orbit and non-entrainment**: `gesCounterexampleControl` sustains the
   `2π`-periodic circle orbit `gesCounterexampleOrbit`
   (`gesCounterexampleOrbit_isNonautPeriodicODESol`), while interior solutions near the circle
   stay strictly inside their initial radius (`gesCounterexample_interior_nonconvergence`,
   `exists_gesCounterexample_interior_sol`), refuting `ODE.EntrainsToPeriodicInputs`
   (`not_entrainsToPeriodicInputs_gesCounterexample`).

## Main declarations

- `gesCounterexampleField`, `gesCounterexampleField_def`,
  `gesCounterexampleField_apply_zero`, `gesCounterexampleField_apply_one`,
  `gesCounterexampleUnforced`, `gesCounterexampleUnforced_def`,
  `gesCounterexampleRadial`, `gesCounterexampleRadial_def`,
  `gesCounterexampleRadial_le_neg_half`, `hasDerivAt_gesCounterexampleRadial`,
  `hasDerivAt_deriv_gesCounterexampleRadial`, `inner_gesCounterexampleField`.
- `isGloballyExpStable_gesCounterexampleUnforced`.
- `exists_strictLocalMax_gesCounterexampleRadial`, `gesCounterexampleRStar`,
  `gesCounterexampleRStar_def`, `gesCounterexampleRStar_spec`.
- `gesCounterexampleControl`, `gesCounterexampleOrbit`,
  `periodic_gesCounterexampleControl`, `periodicFromZero_gesCounterexampleControl`,
  `gesCounterexampleOrbit_isNonautPeriodicODESol`,
  `gesCounterexample_interior_nonconvergence`, `exists_gesCounterexample_interior_sol`,
  `not_entrainsToPeriodicInputs_gesCounterexample_of_mem`,
  `not_entrainsToPeriodicInputs_gesCounterexample`.

## Source correspondence

- Source file: `root.tex` (`arXiv:2310.03241`), lines 123--250:
  - Section 2 (Definitions 1--3): `ODE.PeriodicFromZero`, `ODE.EntrainsToPeriodicInputs`, and
    `ODE.IsGloballyExpStable` from `PaperLib.Analysis.RiemannianContraction.Basic`.
  - Section 3.1 (Counterexample): `gesCounterexampleField`, `gesCounterexampleUnforced`,
    `gesCounterexampleRadial`, `isGloballyExpStable_gesCounterexampleUnforced`,
    `exists_strictLocalMax_gesCounterexampleRadial`, `gesCounterexampleControl`,
    `gesCounterexampleOrbit`, `gesCounterexampleOrbit_isNonautPeriodicODESol`,
    `gesCounterexample_interior_nonconvergence`, `exists_gesCounterexample_interior_sol`,
    and `not_entrainsToPeriodicInputs_gesCounterexample`.

## Formalization Notes

- In `root.tex` line 173 (`arXiv:2310.03241`), the second-derivative condition for a strict local
  maximum of `f(r) = -r + (r / 2) sin(r^2)` is printed as `3 r cos(r^2) - 2 r^2 sin(r^2) < 0`,
  whereas the actual second derivative is `f''(r) = 3 r cos(r^2) - 2 r^3 sin(r^2)`. For the
  constructed root `r* ∈ (√(2π), √(5π/2))`, where `r* > 1` and `sin((r*)^2) > 0`, both expressions
  are strictly negative, and `exists_strictLocalMax_gesCounterexampleRadial` proves both.
-/

@[expose] public section

namespace Papers.arxiv_2310_03241

open Filter Metric ODE PaperLib PaperLib.ODE Real Set Topology
open scoped InnerProductSpace

/-! ### 1. Dynamics, Radial Drift, and Inner-Product Identity -/

section Dynamics

/-- The 2-dimensional input-driven vector field of Duvall–Sontag:
`\dot x₀ = -x₀ + (x₀ / 2) sin(x₀^2 + x₁^2) - x₁ + u₀`,
`\dot x₁ = -x₁ + (x₁ / 2) sin(x₀^2 + x₁^2) + x₀ + u₁`. -/
noncomputable def gesCounterexampleField
    (x u : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2
    ![-x 0 + (x 0 / 2) * Real.sin (x 0 ^ 2 + x 1 ^ 2) - x 1 + u 0,
      -x 1 + (x 1 / 2) * Real.sin (x 0 ^ 2 + x 1 ^ 2) + x 0 + u 1]

/-- Definitional unfolding of `gesCounterexampleField`. -/
theorem gesCounterexampleField_def (x u : EuclideanSpace ℝ (Fin 2)) :
    gesCounterexampleField x u =
      WithLp.toLp 2
        ![-x 0 + (x 0 / 2) * Real.sin (x 0 ^ 2 + x 1 ^ 2) - x 1 + u 0,
          -x 1 + (x 1 / 2) * Real.sin (x 0 ^ 2 + x 1 ^ 2) + x 0 + u 1] := rfl

@[simp, grind =]
theorem gesCounterexampleField_apply_zero (x u : EuclideanSpace ℝ (Fin 2)) :
    gesCounterexampleField x u 0 =
      -x 0 + (x 0 / 2) * Real.sin (x 0 ^ 2 + x 1 ^ 2) - x 1 + u 0 := rfl

@[simp, grind =]
theorem gesCounterexampleField_apply_one (x u : EuclideanSpace ℝ (Fin 2)) :
    gesCounterexampleField x u 1 =
      -x 1 + (x 1 / 2) * Real.sin (x 0 ^ 2 + x 1 ^ 2) + x 0 + u 1 := rfl

/-- The unforced Duvall–Sontag vector field `x ↦ gesCounterexampleField x 0`. -/
noncomputable def gesCounterexampleUnforced
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  gesCounterexampleField x 0

/-- Definitional unfolding of `gesCounterexampleUnforced`. -/
theorem gesCounterexampleUnforced_def (x : EuclideanSpace ℝ (Fin 2)) :
    gesCounterexampleUnforced x = gesCounterexampleField x 0 := rfl

@[simp, grind =]
theorem gesCounterexampleUnforced_zero : gesCounterexampleUnforced 0 = 0 := by
  ext i
  fin_cases i <;> simp [gesCounterexampleUnforced_def]

/-- The radial drift function `f(r) = -r + (r / 2) * sin(r^2)` of the unforced planar system. -/
noncomputable def gesCounterexampleRadial (r : ℝ) : ℝ :=
  -r + (r / 2) * Real.sin (r ^ 2)

/-- Definitional unfolding of `gesCounterexampleRadial`. -/
theorem gesCounterexampleRadial_def (r : ℝ) :
    gesCounterexampleRadial r = -r + (r / 2) * Real.sin (r ^ 2) := rfl

/-- Linear upper bound `gesCounterexampleRadial r ≤ -r / 2` for all `r ≥ 0`. -/
theorem gesCounterexampleRadial_le_neg_half {r : ℝ} (hr : 0 ≤ r) :
    gesCounterexampleRadial r ≤ -(r / 2) := by
  rw [gesCounterexampleRadial_def]
  have hsin : Real.sin (r ^ 2) ≤ 1 := Real.sin_le_one (r ^ 2)
  nlinarith

/-- First derivative of `gesCounterexampleRadial` at every `r : ℝ`. -/
theorem hasDerivAt_gesCounterexampleRadial (r : ℝ) :
    HasDerivAt gesCounterexampleRadial
      (-1 + Real.sin (r ^ 2) / 2 + r ^ 2 * Real.cos (r ^ 2)) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s ^ 2)) (Real.cos (r ^ 2) * (2 * r)) r :=
    hsq.sin
  have hhalf : HasDerivAt (fun s : ℝ ↦ s / 2) (1 / 2) r :=
    (hasDerivAt_id' r).div_const 2
  have hfull := (hasDerivAt_id' r).neg.add (hhalf.mul hsin)
  refine hfull.congr_deriv ?_
  ring

/-- Second derivative of `gesCounterexampleRadial` at every `r : ℝ`. -/
theorem hasDerivAt_deriv_gesCounterexampleRadial (r : ℝ) :
    HasDerivAt (deriv gesCounterexampleRadial)
      (3 * r * Real.cos (r ^ 2) - 2 * r ^ 3 * Real.sin (r ^ 2)) r := by
  have hderiv_eq : deriv gesCounterexampleRadial =
      fun s : ℝ ↦ -1 + Real.sin (s ^ 2) / 2 + s ^ 2 * Real.cos (s ^ 2) :=
    funext fun s ↦ (hasDerivAt_gesCounterexampleRadial s).deriv
  rw [hderiv_eq]
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  have hsin : HasDerivAt (fun s : ℝ ↦ Real.sin (s ^ 2) / 2)
      (Real.cos (r ^ 2) * (2 * r) / 2) r :=
    hsq.sin.div_const 2
  have hcos : HasDerivAt (fun s : ℝ ↦ Real.cos (s ^ 2)) (-Real.sin (r ^ 2) * (2 * r)) r :=
    hsq.cos
  have hterm : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.cos (s ^ 2))
      (2 * r * Real.cos (r ^ 2) + r ^ 2 * (-Real.sin (r ^ 2) * (2 * r))) r :=
    hsq.mul hcos
  have hfull := ((hasDerivAt_const r (-1 : ℝ)).add hsin).add hterm
  refine hfull.congr_deriv ?_
  ring

/-- Radial-rotational inner product identity: the rotational terms `±(-x₀ x₁)` cancel identically,
leaving `⟪x, gesCounterexampleField x u⟫_ℝ = ‖x‖ * gesCounterexampleRadial ‖x‖ + ⟪x, u⟫_ℝ`. -/
theorem inner_gesCounterexampleField (x u : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, gesCounterexampleField x u⟫_ℝ =
      ‖x‖ * gesCounterexampleRadial ‖x‖ + ⟪x, u⟫_ℝ := by
  have hnsq : x 0 ^ 2 + x 1 ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, gesCounterexampleField_apply_zero,
    gesCounterexampleField_apply_one, gesCounterexampleRadial_def]
  ring_nf
  rw [← hnsq]
  ring

end Dynamics

/-! ### 2. Global Exponential Stability of the Unforced System -/

section UnforcedGES

/-- The unforced Duvall–Sontag system `x' = gesCounterexampleUnforced x` is globally exponentially
stable at the origin with decay rate `1 / 2`. -/
theorem isGloballyExpStable_gesCounterexampleUnforced :
    IsGloballyExpStable (fun (_ : ℝ) x ↦ gesCounterexampleUnforced x) := by
  rw [isGloballyExpStable_iff]
  refine ⟨fun _ ↦ gesCounterexampleUnforced_zero, 1 / 2, by norm_num, fun t₀ x hx t ht ↦ ?_⟩
  have hdec := (quadraticLyapunov_exp_decay (p := x) (V := fun u ↦ ‖x u‖ ^ 2)
    (V' := fun u ↦ 2 * ⟪x u, gesCounterexampleUnforced (x u)⟫_ℝ)
    (a := t₀) (c₁ := 1) (c₂ := 1) (c₃ := 1)
    zero_lt_one zero_lt_one zero_le_one
    (hx.continuousOn.norm.pow 2)
    (fun s hs ↦ hasDerivWithinAt_norm_sq ((hx s hs).mono (Ici_subset_Ici.mpr hs)))
    (fun s _ ↦ by rw [one_mul])
    (fun s _ ↦ by rw [one_mul])
    (fun s _ ↦ by
      rw [gesCounterexampleUnforced_def, inner_gesCounterexampleField, inner_zero_right, add_zero]
      have hrad := gesCounterexampleRadial_le_neg_half (norm_nonneg (x s))
      nlinarith [norm_nonneg (x s)])
    ht).2
  simpa only [div_one, Real.sqrt_one, one_mul, mul_one, mul_comm (‖x t₀‖)] using hdec

end UnforcedGES

/-! ### 3. Strict Local Maximum of the Radial Drift -/

section RadialLocalMax

/-- There exists `rStar ∈ (√(2π), √(5π/2))` where `gesCounterexampleRadial` satisfies the
critical-point equation `sin(r*^2)/2 + (r*)^2 cos((r*)^2) = 1`, has negative second derivative
`3 r* cos((r*)^2) - 2 (r*)^3 sin((r*)^2) < 0` (as well as
`3 r* cos((r*)^2) - 2 (r*)^2 sin((r*)^2) < 0`), and attains a strict local maximum. -/
theorem exists_strictLocalMax_gesCounterexampleRadial :
    ∃ rStar ∈ Set.Ioo (Real.sqrt (2 * Real.pi)) (Real.sqrt (5 * Real.pi / 2)),
      Real.sin (rStar ^ 2) / 2 + rStar ^ 2 * Real.cos (rStar ^ 2) = 1 ∧
      3 * rStar * Real.cos (rStar ^ 2) - 2 * rStar ^ 3 * Real.sin (rStar ^ 2) < 0 ∧
      3 * rStar * Real.cos (rStar ^ 2) - 2 * rStar ^ 2 * Real.sin (rStar ^ 2) < 0 ∧
      ∃ δ > 0, ∀ r ∈ Set.Ioo (rStar - δ) (rStar + δ), r ≠ rStar →
        gesCounterexampleRadial r < gesCounterexampleRadial rStar := by
  let a : ℝ := Real.sqrt (2 * Real.pi)
  let b : ℝ := Real.sqrt (5 * Real.pi / 2)
  have ha_sq : a ^ 2 = 2 * Real.pi := Real.sq_sqrt (by positivity)
  have hb_sq : b ^ 2 = 5 * Real.pi / 2 := Real.sq_sqrt (by positivity)
  have hab : a < b := Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_pos])
  let g : ℝ → ℝ := deriv gesCounterexampleRadial
  have hg_eq : g = fun s : ℝ ↦ -1 + Real.sin (s ^ 2) / 2 + s ^ 2 * Real.cos (s ^ 2) :=
    funext fun s ↦ (hasDerivAt_gesCounterexampleRadial s).deriv
  have hg_cont : Continuous g := by
    rw [hg_eq]
    fun_prop
  have hga : 0 < g a := by
    rw [hg_eq]
    dsimp only
    rw [ha_sq, Real.sin_two_pi, Real.cos_two_pi]
    linarith [Real.pi_gt_three]
  have hgb : g b < 0 := by
    rw [hg_eq]
    dsimp only
    rw [hb_sq, show 5 * Real.pi / 2 = Real.pi / 2 + 2 * Real.pi by ring,
      Real.sin_add_two_pi, Real.cos_add_two_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num
  obtain ⟨rStar, hrStar_Icc, hrStar_zero⟩ :=
    intermediate_value_Icc' hab.le hg_cont.continuousOn ⟨hgb.le, hga.le⟩
  have hrStar_ne_a : rStar ≠ a := fun h ↦ by linarith [h ▸ hga]
  have hrStar_ne_b : rStar ≠ b := fun h ↦ by linarith [h ▸ hgb]
  have hrStar_Ioo : rStar ∈ Set.Ioo a b :=
    ⟨lt_of_le_of_ne hrStar_Icc.1 hrStar_ne_a.symm, lt_of_le_of_ne hrStar_Icc.2 hrStar_ne_b⟩
  have hcrit : Real.sin (rStar ^ 2) / 2 + rStar ^ 2 * Real.cos (rStar ^ 2) = 1 := by
    have h0 := hrStar_zero
    rw [hg_eq] at h0
    linarith
  have ha_nn : 0 ≤ a := Real.sqrt_nonneg _
  have hrStar_sq_lo : 2 * Real.pi < rStar ^ 2 := by
    calc 2 * Real.pi = a ^ 2 := ha_sq.symm
      _ < rStar ^ 2 := pow_lt_pow_left₀ hrStar_Ioo.1 ha_nn two_ne_zero
  have hrStar_sq_hi : rStar ^ 2 < 5 * Real.pi / 2 := by
    calc rStar ^ 2 < b ^ 2 :=
          pow_lt_pow_left₀ hrStar_Ioo.2 (ha_nn.trans hrStar_Ioo.1.le) two_ne_zero
      _ = 5 * Real.pi / 2 := hb_sq
  have hrStar_gt_one : 1 < rStar := by
    have h6 : (6 : ℝ) < rStar ^ 2 := by linarith [Real.pi_gt_three]
    nlinarith [ha_nn.trans hrStar_Ioo.1.le]
  let θ : ℝ := rStar ^ 2 - 2 * Real.pi
  have hθ_pos : 0 < θ := sub_pos.mpr hrStar_sq_lo
  have hθ_hi : θ < Real.pi / 2 := by dsimp [θ]; linarith
  have hsin_pos : 0 < Real.sin (rStar ^ 2) := by
    rw [show rStar ^ 2 = θ + 2 * Real.pi by dsimp [θ]; ring, Real.sin_add_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi hθ_pos (by linarith [Real.pi_pos])
  have hcos_pos : 0 < Real.cos (rStar ^ 2) := by
    rw [show rStar ^ 2 = θ + 2 * Real.pi by dsimp [θ]; ring, Real.cos_add_two_pi]
    exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hθ_hi⟩
  have hcos_lt : Real.cos (rStar ^ 2) < 1 / 6 := by
    have h6 : (6 : ℝ) < rStar ^ 2 := by linarith [Real.pi_gt_three]
    have hprod_lt : rStar ^ 2 * Real.cos (rStar ^ 2) < 1 := by linarith
    nlinarith
  have hsin_gt_half : 1 / 2 < Real.sin (rStar ^ 2) := by
    have hcos_sq : Real.cos (rStar ^ 2) ^ 2 < 1 / 36 := by nlinarith
    have hsin_sq : 1 / 4 < Real.sin (rStar ^ 2) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (rStar ^ 2)]
    nlinarith
  have hd2_printed :
      3 * rStar * Real.cos (rStar ^ 2) - 2 * rStar ^ 2 * Real.sin (rStar ^ 2) < 0 := by
    have h6 : (6 : ℝ) < rStar ^ 2 := by linarith [Real.pi_gt_three]
    have hrcos : rStar * Real.cos (rStar ^ 2) < 1 := by nlinarith
    have hr2sin : 6 < 2 * rStar ^ 2 * Real.sin (rStar ^ 2) := by nlinarith
    linarith
  have hd2 : 3 * rStar * Real.cos (rStar ^ 2) - 2 * rStar ^ 3 * Real.sin (rStar ^ 2) < 0 := by
    have hpow : rStar ^ 2 < rStar ^ 3 := by nlinarith
    nlinarith
  have hd2_at : HasDerivAt g
      (3 * rStar * Real.cos (rStar ^ 2) - 2 * rStar ^ 3 * Real.sin (rStar ^ 2)) rStar :=
    hasDerivAt_deriv_gesCounterexampleRadial rStar
  have hslope : Tendsto (slope g rStar) (𝓝[≠] rStar)
      (𝓝 (3 * rStar * Real.cos (rStar ^ 2) - 2 * rStar ^ 3 * Real.sin (rStar ^ 2))) :=
    hasDerivAt_iff_tendsto_slope.mp hd2_at
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp
    (eventually_nhdsWithin_iff.mp (hslope.eventually (Iio_mem_nhds hd2)))
  have hrad_cont : Continuous gesCounterexampleRadial := by
    have heq : gesCounterexampleRadial = fun r : ℝ ↦ -r + (r / 2) * Real.sin (r ^ 2) :=
      funext gesCounterexampleRadial_def
    rw [heq]
    fun_prop
  have hmax : ∀ r ∈ Set.Ioo (rStar - δ) (rStar + δ), r ≠ rStar →
      gesCounterexampleRadial r < gesCounterexampleRadial rStar := by
    intro r hr hne
    have hderiv_pos : ∀ s ∈ Set.Ioo (rStar - δ) rStar, 0 < deriv gesCounterexampleRadial s := by
      intro s hs
      have hdist : dist s rStar < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsl : slope g rStar s < 0 := hball hdist hs.2.ne
      rw [slope_def_field, hrStar_zero, sub_zero] at hsl
      have hsub_neg : s - rStar < 0 := sub_neg.mpr hs.2
      exact (div_neg_iff.mp hsl).elim (fun h ↦ h.1) (fun h ↦ False.elim (by linarith))
    have hderiv_neg : ∀ s ∈ Set.Ioo rStar (rStar + δ), deriv gesCounterexampleRadial s < 0 := by
      intro s hs
      have hdist : dist s rStar < δ := by
        rw [Real.dist_eq, abs_lt]
        exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hsl : slope g rStar s < 0 := hball hdist hs.1.ne'
      rw [slope_def_field, hrStar_zero, sub_zero] at hsl
      have hsub_pos : 0 < s - rStar := sub_pos.mpr hs.1
      exact (div_neg_iff.mp hsl).elim (fun h ↦ False.elim (by linarith)) (fun h ↦ h.1)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hmono : StrictMonoOn gesCounterexampleRadial (Set.Ioc (rStar - δ) rStar) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioc (rStar - δ) rStar) hrad_cont.continuousOn ?_
        intro s hs
        rw [interior_Ioc] at hs
        exact hderiv_pos s hs
      exact hmono ⟨hr.1, hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · have hanti : StrictAntiOn gesCounterexampleRadial (Set.Ico rStar (rStar + δ)) := by
        refine strictAntiOn_of_deriv_neg (convex_Ico rStar (rStar + δ)) hrad_cont.continuousOn ?_
        intro s hs
        rw [interior_Ico] at hs
        exact hderiv_neg s hs
      exact hanti ⟨le_rfl, by linarith⟩ ⟨hgt.le, hr.2⟩ hgt
  exact ⟨rStar, hrStar_Ioo, hcrit, hd2, hd2_printed, δ, hδ, hmax⟩

/-- Canonical strict local maximum `r* ∈ (√(2π), √(5π/2))` of `gesCounterexampleRadial`. -/
noncomputable def gesCounterexampleRStar : ℝ :=
  Classical.choose exists_strictLocalMax_gesCounterexampleRadial

/-- Definitional unfolding of `gesCounterexampleRStar`. -/
theorem gesCounterexampleRStar_def :
    gesCounterexampleRStar = Classical.choose exists_strictLocalMax_gesCounterexampleRadial := rfl

/-- Specification of `gesCounterexampleRStar`. -/
theorem gesCounterexampleRStar_spec :
    gesCounterexampleRStar ∈ Set.Ioo (Real.sqrt (2 * Real.pi)) (Real.sqrt (5 * Real.pi / 2)) ∧
      Real.sin (gesCounterexampleRStar ^ 2) / 2 +
        gesCounterexampleRStar ^ 2 * Real.cos (gesCounterexampleRStar ^ 2) = 1 ∧
      3 * gesCounterexampleRStar * Real.cos (gesCounterexampleRStar ^ 2) -
        2 * gesCounterexampleRStar ^ 3 * Real.sin (gesCounterexampleRStar ^ 2) < 0 ∧
      3 * gesCounterexampleRStar * Real.cos (gesCounterexampleRStar ^ 2) -
        2 * gesCounterexampleRStar ^ 2 * Real.sin (gesCounterexampleRStar ^ 2) < 0 ∧
      ∃ δ > 0, ∀ r ∈ Set.Ioo (gesCounterexampleRStar - δ) (gesCounterexampleRStar + δ),
        r ≠ gesCounterexampleRStar →
          gesCounterexampleRadial r < gesCounterexampleRadial gesCounterexampleRStar :=
  Classical.choose_spec exists_strictLocalMax_gesCounterexampleRadial

/-- Positivity of `gesCounterexampleRStar`. -/
theorem gesCounterexampleRStar_pos : 0 < gesCounterexampleRStar :=
  lt_of_le_of_lt (Real.sqrt_nonneg _) gesCounterexampleRStar_spec.1.1

end RadialLocalMax

/-! ### 4. Forced `2π`-Periodic Orbit and Non-Entrainment -/

section NonEntrainment

/-- The `2π`-periodic forcing control `u(t) = -gesCounterexampleRadial rStar • (cos t, sin t)`. -/
noncomputable def gesCounterexampleControl (rStar t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  -(gesCounterexampleRadial rStar) • WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Definitional unfolding of `gesCounterexampleControl`. -/
theorem gesCounterexampleControl_def (rStar t : ℝ) :
    gesCounterexampleControl rStar t =
      -(gesCounterexampleRadial rStar) • WithLp.toLp 2 ![Real.cos t, Real.sin t] := rfl

@[simp, grind =]
theorem gesCounterexampleControl_apply_zero (rStar t : ℝ) :
    gesCounterexampleControl rStar t 0 = -(gesCounterexampleRadial rStar) * Real.cos t := by
  simp [gesCounterexampleControl_def]

@[simp, grind =]
theorem gesCounterexampleControl_apply_one (rStar t : ℝ) :
    gesCounterexampleControl rStar t 1 = -(gesCounterexampleRadial rStar) * Real.sin t := by
  simp [gesCounterexampleControl_def]

/-- Continuity of `gesCounterexampleControl rStar`. -/
theorem continuous_gesCounterexampleControl (rStar : ℝ) :
    Continuous (gesCounterexampleControl rStar) := by
  have heq : gesCounterexampleControl rStar =
      fun t ↦ -(gesCounterexampleRadial rStar) • WithLp.toLp 2 ![Real.cos t, Real.sin t] :=
    funext (gesCounterexampleControl_def rStar)
  rw [heq]
  have hc : Continuous (fun t : ℝ ↦ WithLp.toLp 2 ![Real.cos t, Real.sin t]) := by
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i
    · exact Real.continuous_cos
    · exact Real.continuous_sin
  exact Continuous.smul (continuous_const (y := -(gesCounterexampleRadial rStar))) hc

/-- Norm of the unit circle vector `WithLp.toLp 2 ![cos t, sin t]`. -/
private lemma norm_unitCircleVec (t : ℝ) :
    ‖WithLp.toLp 2 ![Real.cos t, Real.sin t]‖ = 1 := by
  have hsq : ‖WithLp.toLp 2 ![Real.cos t, Real.sin t]‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq t]
  nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t, Real.sin t])]

/-- Euclidean norm of `gesCounterexampleControl rStar t`. -/
theorem norm_gesCounterexampleControl (rStar t : ℝ) :
    ‖gesCounterexampleControl rStar t‖ = |gesCounterexampleRadial rStar| := by
  rw [gesCounterexampleControl_def, norm_smul, Real.norm_eq_abs, abs_neg, norm_unitCircleVec,
    mul_one]

/-- When `0 ≤ rStar`, `‖gesCounterexampleControl rStar t‖ = -gesCounterexampleRadial rStar`. -/
theorem norm_gesCounterexampleControl_of_nonneg {rStar : ℝ} (hr : 0 ≤ rStar) (t : ℝ) :
    ‖gesCounterexampleControl rStar t‖ = -gesCounterexampleRadial rStar := by
  rw [norm_gesCounterexampleControl, abs_of_nonpos]
  exact (gesCounterexampleRadial_le_neg_half hr).trans (by linarith)

/-- The `2π`-periodic circular orbit `γ(t) = rStar • (cos t, sin t)`. -/
noncomputable def gesCounterexampleOrbit (rStar t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  rStar • WithLp.toLp 2 ![Real.cos t, Real.sin t]

/-- Definitional unfolding of `gesCounterexampleOrbit`. -/
theorem gesCounterexampleOrbit_def (rStar t : ℝ) :
    gesCounterexampleOrbit rStar t = rStar • WithLp.toLp 2 ![Real.cos t, Real.sin t] := rfl

@[simp, grind =]
theorem gesCounterexampleOrbit_apply_zero (rStar t : ℝ) :
    gesCounterexampleOrbit rStar t 0 = rStar * Real.cos t := by
  simp [gesCounterexampleOrbit_def]

@[simp, grind =]
theorem gesCounterexampleOrbit_apply_one (rStar t : ℝ) :
    gesCounterexampleOrbit rStar t 1 = rStar * Real.sin t := by
  simp [gesCounterexampleOrbit_def]

/-- Euclidean norm of `gesCounterexampleOrbit rStar t`. -/
theorem norm_gesCounterexampleOrbit (rStar t : ℝ) :
    ‖gesCounterexampleOrbit rStar t‖ = |rStar| := by
  rw [gesCounterexampleOrbit_def, norm_smul, Real.norm_eq_abs, norm_unitCircleVec, mul_one]

/-- The forcing input `gesCounterexampleControl rStar` is `2π`-periodic on `ℝ`. -/
theorem periodic_gesCounterexampleControl (rStar : ℝ) :
    Function.Periodic (gesCounterexampleControl rStar) (2 * Real.pi) := fun t ↦ by
  ext i
  fin_cases i <;> simp

/-- The forcing input `gesCounterexampleControl rStar` is `2π`-periodic from `0`. -/
theorem periodicFromZero_gesCounterexampleControl (rStar : ℝ) :
    PeriodicFromZero (2 * Real.pi) (gesCounterexampleControl rStar) :=
  PeriodicFromZero.of_periodic Real.two_pi_pos (periodic_gesCounterexampleControl rStar)

/-- For any `rStar : ℝ`, `gesCounterexampleOrbit rStar` is a global `2π`-periodic solution of
the forced Duvall–Sontag system driven by `gesCounterexampleControl rStar`. -/
theorem gesCounterexampleOrbit_isNonautPeriodicODESol (rStar : ℝ) :
    IsNonautPeriodicODESol (2 * Real.pi)
      (fun t x ↦ gesCounterexampleField x (gesCounterexampleControl rStar t))
      (gesCounterexampleOrbit rStar) := by
  rw [isNonautPeriodicODESol_iff]
  refine ⟨fun t ↦ by ext i; fin_cases i <;> simp, fun t ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  let e₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (1 : Fin 2) 1
  have horb_eq : gesCounterexampleOrbit rStar =
      fun s ↦ (rStar * Real.cos s) • e₀ + (rStar * Real.sin s) • e₁ := by
    ext s i
    fin_cases i <;> simp [e₀, e₁]
  have hd : HasDerivAt (gesCounterexampleOrbit rStar)
      ((rStar * (-Real.sin t)) • e₀ + (rStar * Real.cos t) • e₁) t := by
    rw [horb_eq]
    exact (((Real.hasDerivAt_cos t).const_mul rStar).smul_const e₀).add
      (((Real.hasDerivAt_sin t).const_mul rStar).smul_const e₁)
  have hderiv_vec : (rStar * (-Real.sin t)) • e₀ + (rStar * Real.cos t) • e₁ =
      WithLp.toLp 2 ![-(rStar * Real.sin t), rStar * Real.cos t] := by
    ext i
    fin_cases i <;> simp [e₀, e₁]
  rw [hderiv_vec] at hd
  refine hd.congr_deriv ?_
  have hsq : (rStar * Real.cos t) ^ 2 + (rStar * Real.sin t) ^ 2 = rStar ^ 2 := by
    calc (rStar * Real.cos t) ^ 2 + (rStar * Real.sin t) ^ 2
        = rStar ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
      _ = rStar ^ 2 := by rw [Real.cos_sq_add_sin_sq t, mul_one]
  ext i
  fin_cases i
  · simp [hsq, gesCounterexampleRadial_def]
    ring
  · simp [hsq, gesCounterexampleRadial_def]
    ring

/-- Scalar barrier comparison on `[0, ∞)` when the derivative is nonpositive inside `(B, M)`. -/
private lemma le_of_hasDerivWithinAt_nonpos_of_gt_lt_Ici {y y' : ℝ → ℝ} {B M : ℝ}
    (hy : ContinuousOn y (Set.Ici 0))
    (hyd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Set.Ici s) s)
    (hy0 : y 0 ≤ B) (hBM : B < M)
    (hdec : ∀ s ∈ Set.Ici (0 : ℝ), B < y s → y s < M → y' s ≤ 0) :
    ∀ t ∈ Set.Ici (0 : ℝ), y t ≤ B := by
  intro t ht
  by_contra hnot
  have hyt : B < y t := not_le.mp hnot
  let S : Set ℝ := {s ∈ Set.Ici (0 : ℝ) | M ≤ y s}
  by_cases hS : S.Nonempty
  · have hS_closed : IsClosed S := hy.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
    let T : ℝ := sInf S
    have hT_mem : T ∈ S := hS_closed.csInf_mem hS ⟨0, fun _ h ↦ h.1⟩
    have hT_pos : 0 < T := lt_of_le_of_ne hT_mem.1 fun h ↦ by linarith [h ▸ hT_mem.2]
    have hlt_M : ∀ s ∈ Set.Ico 0 T, y s < M := fun s hs ↦ by
      by_contra hge
      exact (not_le_of_gt hs.2) (csInf_le ⟨0, fun _ h ↦ h.1⟩ ⟨hs.1, not_lt.mp hge⟩)
    have hle_B : ∀ s ∈ Set.Ico 0 T, y s ≤ B :=
      le_of_hasDerivWithinAt_nonpos_of_gt (hy.mono Set.Ico_subset_Ici_self)
        (fun s hs ↦ hyd s hs.1) hy0 fun s hs hBs ↦ hdec s hs.1 hBs (hlt_M s hs)
    have hcont_T : Tendsto y (𝓝[<] T) (𝓝 (y T)) :=
      (hy T hT_mem.1).mono_left
        (nhdsWithin_le_of_mem (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hs.1.le))
    have hYT_le : y T ≤ B := le_of_tendsto hcont_T
      (mem_of_superset (Ioo_mem_nhdsLT hT_pos) fun s hs ↦ hle_B s ⟨hs.1.le, hs.2⟩)
    linarith [hT_mem.2]
  · have hlt_M : ∀ s ∈ Set.Ici (0 : ℝ), y s < M := fun s hs ↦ by
      by_contra hge
      exact hS ⟨s, hs, not_lt.mp hge⟩
    have hle_B := le_of_hasDerivWithinAt_nonpos_of_gt_Ici hy hyd hy0
      (fun s hs hBs ↦ hdec s hs hBs (hlt_M s hs)) t ht
    linarith

/-- If `rStar > 0` is a strict local maximum of `gesCounterexampleRadial` on
`(rStar - δ, rStar + δ)`, any forward solution `x` on `[0, ∞)` of the forced system starting with
`rStar - δ < ‖x 0‖ < rStar` and `0 < ‖x 0‖` satisfies `‖x t‖ ≤ ‖x 0‖` for all `t ≥ 0` and stays
bounded away from `gesCounterexampleOrbit rStar` by `rStar - ‖x 0‖`. -/
theorem gesCounterexample_interior_nonconvergence
    {rStar δ : ℝ} (hrStar : 0 < rStar) (hδ : 0 < δ)
    (hmax : ∀ r ∈ Set.Ioo (rStar - δ) (rStar + δ), r ≠ rStar →
      gesCounterexampleRadial r < gesCounterexampleRadial rStar)
    {x : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hx_sol : IsNonautODESolOn
      (fun t y ↦ gesCounterexampleField y (gesCounterexampleControl rStar t)) x (Set.Ici 0))
    (hx0_lo : rStar - δ < ‖x 0‖) (hx0_hi : ‖x 0‖ < rStar) (hx0_pos : 0 < ‖x 0‖) :
    (∀ t ≥ 0, ‖x t‖ ≤ ‖x 0‖) ∧
      ∀ t ≥ 0, rStar - ‖x 0‖ ≤ ‖x t - gesCounterexampleOrbit rStar t‖ := by
  let y : ℝ → ℝ := fun s ↦ ‖x s‖ ^ 2
  let y' : ℝ → ℝ := fun s ↦
    2 * ⟪x s, gesCounterexampleField (x s) (gesCounterexampleControl rStar s)⟫_ℝ
  have hy_cont : ContinuousOn y (Set.Ici 0) := hx_sol.continuousOn.norm.pow 2
  have hy_deriv : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivWithinAt y (y' s) (Set.Ici s) s := fun s hs ↦
    hasDerivWithinAt_norm_sq ((hx_sol s hs).mono (Set.Ici_subset_Ici.mpr hs))
  have hB_lt : ‖x 0‖ ^ 2 < rStar ^ 2 := sq_lt_sq' (by linarith) hx0_hi
  have hdec : ∀ s ∈ Set.Ici (0 : ℝ), ‖x 0‖ ^ 2 < y s → y s < rStar ^ 2 → y' s ≤ 0 := by
    intro s _ hlo hhi
    have hxs_lo : ‖x 0‖ < ‖x s‖ := by nlinarith [norm_nonneg (x s)]
    have hxs_pos : 0 < ‖x s‖ := hx0_pos.trans hxs_lo
    have hxs_hi : ‖x s‖ < rStar := by nlinarith [norm_nonneg (x s)]
    have hxs_mem : ‖x s‖ ∈ Set.Ioo (rStar - δ) (rStar + δ) :=
      ⟨by linarith, hxs_hi.trans (lt_add_of_pos_right rStar hδ)⟩
    have hrad_lt : gesCounterexampleRadial ‖x s‖ < gesCounterexampleRadial rStar :=
      hmax ‖x s‖ hxs_mem hxs_hi.ne
    have hcs : ⟪x s, gesCounterexampleControl rStar s⟫_ℝ ≤
        ‖x s‖ * (-gesCounterexampleRadial rStar) := by
      rw [← norm_gesCounterexampleControl_of_nonneg hrStar.le s]
      exact real_inner_le_norm (x s) (gesCounterexampleControl rStar s)
    dsimp only [y']
    rw [inner_gesCounterexampleField]
    nlinarith [hxs_pos]
  have hnorm_le : ∀ t ≥ 0, ‖x t‖ ≤ ‖x 0‖ := fun t ht ↦ by
    have hsq := le_of_hasDerivWithinAt_nonpos_of_gt_lt_Ici hy_cont hy_deriv le_rfl hB_lt hdec t ht
    exact le_of_sq_le_sq hsq (norm_nonneg (x 0))
  refine ⟨hnorm_le, fun t ht ↦ ?_⟩
  have htri : ‖gesCounterexampleOrbit rStar t‖ ≤
      ‖x t - gesCounterexampleOrbit rStar t‖ + ‖x t‖ := by
    calc ‖gesCounterexampleOrbit rStar t‖
        = ‖(gesCounterexampleOrbit rStar t - x t) + x t‖ := by simp
      _ ≤ ‖gesCounterexampleOrbit rStar t - x t‖ + ‖x t‖ := norm_add_le _ _
      _ = ‖x t - gesCounterexampleOrbit rStar t‖ + ‖x t‖ := by rw [norm_sub_rev]
  have horb_norm : ‖gesCounterexampleOrbit rStar t‖ = rStar := by
    rw [norm_gesCounterexampleOrbit, abs_of_pos hrStar]
  linarith [hnorm_le t ht]

/-- Elementary uniform Lipschitz bound for `gesCounterexampleUnforced` on `closedBall 0 R`. -/
private lemma lipschitzOnWith_gesCounterexampleUnforced_closedBall {R : ℝ} (hR : 0 ≤ R) :
    LipschitzOnWith (R ^ 2 + 5 / 2).toNNReal gesCounterexampleUnforced (closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
  have hxR : ‖x‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hx
  have hyR : ‖y‖ ≤ R := by simpa only [mem_closedBall, dist_zero_right] using hy
  rw [Real.coe_toNNReal _ (by positivity), dist_eq_norm, dist_eq_norm]
  let rot : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 ![-v 1, v 0]
  have hrot_norm : ∀ v : EuclideanSpace ℝ (Fin 2), ‖rot v‖ = ‖v‖ := fun v ↦ by
    have hsq : ‖rot v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      simp [rot]
      ring
    exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg v))
      (le_of_sq_le_sq hsq.ge (norm_nonneg (rot v)))
  have hsplit : ∀ v : EuclideanSpace ℝ (Fin 2),
      gesCounterexampleUnforced v =
        -v + rot v + ((1 / 2 : ℝ) * Real.sin (‖v‖ ^ 2)) • v := fun v ↦ by
    have hvsq : v 0 ^ 2 + v 1 ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    ext i
    fin_cases i <;> simp [gesCounterexampleUnforced_def, rot, hvsq] <;> ring
  have hlin_sub : (-x + rot x) - (-y + rot y) = -(x - y) + rot (x - y) := by
    ext i
    fin_cases i <;> simp [rot] <;> ring
  have hsin_lip : |Real.sin (‖x‖ ^ 2) - Real.sin (‖y‖ ^ 2)| ≤ (2 * R) * ‖x - y‖ := by
    have h1 := (Real.lipschitzWith_sin.dist_le_mul (‖x‖ ^ 2) (‖y‖ ^ 2))
    simp only [NNReal.coe_one, one_mul, Real.dist_eq] at h1
    have h2 : |‖x‖ ^ 2 - ‖y‖ ^ 2| = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg x) (norm_nonneg y)), mul_comm]
    have h3 : |‖x‖ - ‖y‖| ≤ ‖x - y‖ := abs_norm_sub_norm_le x y
    calc |Real.sin (‖x‖ ^ 2) - Real.sin (‖y‖ ^ 2)|
        ≤ |‖x‖ ^ 2 - ‖y‖ ^ 2| := h1
      _ = |‖x‖ - ‖y‖| * (‖x‖ + ‖y‖) := h2
      _ ≤ ‖x - y‖ * (R + R) := mul_le_mul h3 (add_le_add hxR hyR) (by positivity) (norm_nonneg _)
      _ = (2 * R) * ‖x - y‖ := by ring
  have hnl_sub : ((1 / 2 : ℝ) * Real.sin (‖x‖ ^ 2)) • x -
      ((1 / 2 : ℝ) * Real.sin (‖y‖ ^ 2)) • y =
      ((1 / 2 : ℝ) * (Real.sin (‖x‖ ^ 2) - Real.sin (‖y‖ ^ 2))) • x +
        ((1 / 2 : ℝ) * Real.sin (‖y‖ ^ 2)) • (x - y) := by
    simp only [mul_sub, sub_smul, smul_sub]
    abel
  have hnl_norm : ‖((1 / 2 : ℝ) * Real.sin (‖x‖ ^ 2)) • x -
      ((1 / 2 : ℝ) * Real.sin (‖y‖ ^ 2)) • y‖ ≤ (R ^ 2 + 1 / 2) * ‖x - y‖ := by
    rw [hnl_sub]
    refine (norm_add_le _ _).trans ?_
    have ht1 : ‖((1 / 2 : ℝ) * (Real.sin (‖x‖ ^ 2) - Real.sin (‖y‖ ^ 2))) • x‖ ≤
        R ^ 2 * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      calc (1 / 2) * |Real.sin (‖x‖ ^ 2) - Real.sin (‖y‖ ^ 2)| * ‖x‖
          ≤ (1 / 2) * ((2 * R) * ‖x - y‖) * R := by gcongr
        _ = R ^ 2 * ‖x - y‖ := by ring
    have ht2 : ‖((1 / 2 : ℝ) * Real.sin (‖y‖ ^ 2)) • (x - y)‖ ≤ (1 / 2) * ‖x - y‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
      have habs : |Real.sin (‖y‖ ^ 2)| ≤ 1 := Real.abs_sin_le_one _
      calc (1 / 2) * |Real.sin (‖y‖ ^ 2)| * ‖x - y‖
          ≤ (1 / 2) * 1 * ‖x - y‖ := by gcongr
        _ = (1 / 2) * ‖x - y‖ := by ring
    linarith
  calc ‖gesCounterexampleUnforced x - gesCounterexampleUnforced y‖
      = ‖((-x + rot x) - (-y + rot y)) + (((1 / 2 : ℝ) * Real.sin (‖x‖ ^ 2)) • x -
          ((1 / 2 : ℝ) * Real.sin (‖y‖ ^ 2)) • y)‖ := by
          rw [hsplit x, hsplit y]
          abel_nf
    _ ≤ ‖-(x - y) + rot (x - y)‖ + ‖((1 / 2 : ℝ) * Real.sin (‖x‖ ^ 2)) • x -
          ((1 / 2 : ℝ) * Real.sin (‖y‖ ^ 2)) • y‖ := by
          rw [hlin_sub]
          exact norm_add_le _ _
    _ ≤ (‖-(x - y)‖ + ‖rot (x - y)‖) + (R ^ 2 + 1 / 2) * ‖x - y‖ :=
          add_le_add (norm_add_le _ _) hnl_norm
    _ = (R ^ 2 + 5 / 2) * ‖x - y‖ := by
          rw [norm_neg, hrot_norm]
          ring

/-- For any `rStar > 0` and `δ > 0`, the forced Duvall–Sontag system admits a global forward
solution `x` on `[0, ∞)` starting at `(rStar - min (δ / 2) (rStar / 2), 0)`. -/
theorem exists_gesCounterexample_interior_sol {rStar δ : ℝ} (hrStar : 0 < rStar) (hδ : 0 < δ) :
    ∃ x : ℝ → EuclideanSpace ℝ (Fin 2),
      x 0 = WithLp.toLp 2 ![rStar - min (δ / 2) (rStar / 2), 0] ∧
      IsNonautODESolOn
        (fun t y ↦ gesCounterexampleField y (gesCounterexampleControl rStar t)) x (Set.Ici 0) := by
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![rStar - min (δ / 2) (rStar / 2), 0]
  let fExt : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t y ↦ gesCounterexampleField (radialProj 0 rStar y) (gesCounterexampleControl rStar t)
  have hf_unforced_cont : Continuous gesCounterexampleUnforced := by
    have hc0 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 0 := PiLp.continuous_apply 2 _ 0
    have hc1 : Continuous fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1 := PiLp.continuous_apply 2 _ 1
    have heq : gesCounterexampleUnforced = fun y : EuclideanSpace ℝ (Fin 2) ↦
        WithLp.toLp 2
          ![-y 0 + (y 0 / 2) * Real.sin (y 0 ^ 2 + y 1 ^ 2) - y 1,
            -y 1 + (y 1 / 2) * Real.sin (y 0 ^ 2 + y 1 ^ 2) + y 0] := by
      ext y i
      fin_cases i <;> simp [gesCounterexampleUnforced_def]
    rw [heq]
    refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
    fin_cases i <;> dsimp only <;> fun_prop
  have hfExt_eq : ∀ t y, fExt t y =
      gesCounterexampleUnforced (radialProj 0 rStar y) + gesCounterexampleControl rStar t := by
    intro t y
    ext i
    fin_cases i <;> simp [fExt, gesCounterexampleUnforced_def]
  have hfExt_cont : Continuous (Function.uncurry fExt) := by
    have hfun : Function.uncurry fExt = fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        gesCounterexampleUnforced (radialProj 0 rStar p.2) +
          gesCounterexampleControl rStar p.1 := by
      ext p
      exact congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v _) (hfExt_eq p.1 p.2)
    rw [hfun]
    exact (hf_unforced_cont.comp ((continuous_radialProj 0 hrStar.le).comp continuous_snd)).add
      ((continuous_gesCounterexampleControl rStar).comp continuous_fst)
  let K : ℝ := rStar ^ 2 + 5 / 2
  have hfExt_lip : ∀ t : ℝ, ∀ y z, ‖fExt t y - fExt t z‖ ≤ K * ‖y - z‖ := fun t y z ↦ by
    rw [hfExt_eq t y, hfExt_eq t z, add_sub_add_right_eq_sub]
    have h1 := (lipschitzOnWith_gesCounterexampleUnforced_closedBall hrStar.le).dist_le_mul
      (radialProj 0 rStar y) (radialProj_mem_closedBall hrStar.le y)
      (radialProj 0 rStar z) (radialProj_mem_closedBall hrStar.le z)
    have h2 :=
      (lipschitzWith_one_radialProj (0 : EuclideanSpace ℝ (Fin 2)) hrStar.le).dist_le_mul y z
    rw [Real.coe_toNNReal _ (by positivity : 0 ≤ rStar ^ 2 + 5 / 2)] at h1
    simp only [NNReal.coe_one, one_mul, dist_eq_norm] at h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ rStar ^ 2 + 5 / 2))
  let x : ℝ → EuclideanSpace ℝ (Fin 2) := nonautFlowGlobal fExt 0 x₀
  have hx0 : x 0 = x₀ := nonautFlowGlobal_init fExt 0 x₀
  have hx_deriv : ∀ t : ℝ, HasDerivAt x (fExt t (x t)) t :=
    hasDerivAt_nonautFlowGlobal hfExt_cont hfExt_lip 0 x₀
  have hx0_norm_lt : ‖x₀‖ < rStar := by
    have hr_pos : 0 < rStar - min (δ / 2) (rStar / 2) := by
      have hm : min (δ / 2) (rStar / 2) ≤ rStar / 2 := min_le_right _ _
      linarith
    have hsq : ‖x₀‖ ^ 2 = (rStar - min (δ / 2) (rStar / 2)) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp [x₀]
    have hnorm : ‖x₀‖ = rStar - min (δ / 2) (rStar / 2) := by nlinarith [norm_nonneg x₀]
    have hm_pos : 0 < min (δ / 2) (rStar / 2) := lt_min (half_pos hδ) (half_pos hrStar)
    linarith
  have hx_ball : ∀ t ∈ Set.Ici (0 : ℝ), x t ∈ closedBall (0 : EuclideanSpace ℝ (Fin 2)) rStar := by
    have hsq_le := le_of_hasDerivWithinAt_nonpos_of_gt_Ici
      (y := fun t ↦ ‖x t‖ ^ 2) (y' := fun t ↦ 2 * ⟪x t, fExt t (x t)⟫_ℝ) (B := rStar ^ 2)
      ((continuous_iff_continuousAt.mpr fun t ↦ (hx_deriv t).continuousAt).continuousOn.norm.pow 2)
      (fun s _ ↦ hasDerivWithinAt_norm_sq (hx_deriv s).hasDerivWithinAt)
      (by rw [hx0]; exact sq_le_sq' (by linarith [norm_nonneg x₀]) hx0_norm_lt.le)
      (fun s _ hs_gt ↦ by
        have hxs_gt : rStar < ‖x s‖ := by nlinarith [norm_nonneg (x s)]
        let p : EuclideanSpace ℝ (Fin 2) := radialProj 0 rStar (x s)
        have hp_norm : ‖p‖ = rStar := by
          simpa only [sub_zero] using
            norm_radialProj_sub_eq (c := (0 : EuclideanSpace ℝ (Fin 2))) (x := x s) hrStar.le
              (by simpa only [sub_zero] using hxs_gt.le)
        have hx_smul : x s = (‖x s‖ / rStar) • p := by
          have hp_eq : p = (rStar / ‖x s‖) • x s := by
            dsimp only [p]
            rw [radialProj_eq_of_lt (c := (0 : EuclideanSpace ℝ (Fin 2))) (x := x s)
              (by simpa only [sub_zero] using hxs_gt), zero_add, sub_zero]
          rw [hp_eq, smul_smul]
          have hxs_ne : ‖x s‖ ≠ 0 := (hrStar.trans hxs_gt).ne'
          rw [show ‖x s‖ / rStar * (rStar / ‖x s‖) = 1 by field_simp [hrStar.ne', hxs_ne], one_smul]
        have hp_inner : ⟪p, gesCounterexampleField p (gesCounterexampleControl rStar s)⟫_ℝ ≤ 0 := by
          rw [inner_gesCounterexampleField, hp_norm]
          have hcs : ⟪p, gesCounterexampleControl rStar s⟫_ℝ ≤
              rStar * (-gesCounterexampleRadial rStar) := by
            calc ⟪p, gesCounterexampleControl rStar s⟫_ℝ
                ≤ ‖p‖ * ‖gesCounterexampleControl rStar s‖ :=
                    real_inner_le_norm p (gesCounterexampleControl rStar s)
              _ = rStar * (-gesCounterexampleRadial rStar) := by
                    rw [hp_norm, norm_gesCounterexampleControl_of_nonneg hrStar.le s]
          linarith
        have hfac : 0 ≤ ‖x s‖ / rStar := div_nonneg (norm_nonneg _) hrStar.le
        have hf_p : fExt s (x s) = gesCounterexampleField p (gesCounterexampleControl rStar s) :=
          rfl
        have hinner_eq : ⟪x s, fExt s (x s)⟫_ℝ =
            (‖x s‖ / rStar) *
              ⟪p, gesCounterexampleField p (gesCounterexampleControl rStar s)⟫_ℝ := by
          calc ⟪x s, fExt s (x s)⟫_ℝ
              = ⟪(‖x s‖ / rStar) • p,
                  gesCounterexampleField p (gesCounterexampleControl rStar s)⟫_ℝ := by
                  rw [← hx_smul, hf_p]
            _ = (‖x s‖ / rStar) *
                  ⟪p, gesCounterexampleField p (gesCounterexampleControl rStar s)⟫_ℝ := by
                  rw [inner_smul_left, RCLike.conj_to_real]
        rw [hinner_eq]
        nlinarith)
    intro t ht
    rw [mem_closedBall, dist_zero_right]
    exact le_of_sq_le_sq (hsq_le t ht) hrStar.le
  refine ⟨x, hx0, fun t ht ↦ ?_⟩
  have heq : fExt t (x t) = gesCounterexampleField (x t) (gesCounterexampleControl rStar t) := by
    dsimp only [fExt]
    rw [radialProj_eq_self (hx_ball t ht)]
  simpa only [heq] using (hx_deriv t).hasDerivWithinAt

/-- The Duvall–Sontag system fails to entrain to periodic inputs for any admissible class
containing `gesCounterexampleControl gesCounterexampleRStar`. -/
theorem not_entrainsToPeriodicInputs_gesCounterexample_of_mem
    {Admissible : Set (ℝ → EuclideanSpace ℝ (Fin 2))}
    (hu : gesCounterexampleControl gesCounterexampleRStar ∈ Admissible) :
    ¬ EntrainsToPeriodicInputs gesCounterexampleField Admissible := by
  intro hEnt
  let rStar : ℝ := gesCounterexampleRStar
  have hrStar_pos : 0 < rStar := gesCounterexampleRStar_pos
  obtain ⟨δ, hδ, hmax⟩ := gesCounterexampleRStar_spec.2.2.2.2
  obtain ⟨x, hx0, hx_sol⟩ := exists_gesCounterexample_interior_sol hrStar_pos hδ
  have hx0_norm : ‖x 0‖ = rStar - min (δ / 2) (rStar / 2) := by
    have hr_pos : 0 < rStar - min (δ / 2) (rStar / 2) := by
      have hm : min (δ / 2) (rStar / 2) ≤ rStar / 2 := min_le_right _ _
      linarith
    have hsq : ‖x 0‖ ^ 2 = (rStar - min (δ / 2) (rStar / 2)) ^ 2 := by
      rw [hx0, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
      simp
    nlinarith [norm_nonneg (x 0)]
  have hm_pos : 0 < min (δ / 2) (rStar / 2) := lt_min (half_pos hδ) (half_pos hrStar_pos)
  have hx0_lo : rStar - δ < ‖x 0‖ := by
    have hm : min (δ / 2) (rStar / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hx0_hi : ‖x 0‖ < rStar := by linarith
  have hx0_pos : 0 < ‖x 0‖ := by
    have hm : min (δ / 2) (rStar / 2) ≤ rStar / 2 := min_le_right _ _
    linarith
  have hnonconv := (gesCounterexample_interior_nonconvergence hrStar_pos hδ hmax hx_sol
    hx0_lo hx0_hi hx0_pos).2
  have horb_sol : IsNonautODESolOn
      (fun t y ↦ gesCounterexampleField y (gesCounterexampleControl rStar t))
      (gesCounterexampleOrbit rStar) (Set.Ici 0) :=
    (gesCounterexampleOrbit_isNonautPeriodicODESol rStar).isNonautODESolOn (Set.Ici 0)
  rw [entrainsToPeriodicInputs_iff] at hEnt
  obtain ⟨γ, _, _, _, hconv⟩ := hEnt (2 * Real.pi) (gesCounterexampleControl rStar)
    (periodicFromZero_gesCounterexampleControl rStar) hu
  have hx_to_γ : Tendsto (fun t ↦ ‖x t - γ t‖) atTop (𝓝 0) := hconv x hx_sol
  have horb_to_γ : Tendsto (fun t ↦ ‖gesCounterexampleOrbit rStar t - γ t‖) atTop (𝓝 0) :=
    hconv (gesCounterexampleOrbit rStar) horb_sol
  have hdiff_to_zero : Tendsto (fun t ↦ ‖x t - gesCounterexampleOrbit rStar t‖) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa only [add_zero] using hx_to_γ.add horb_to_γ)
      (fun t ↦ norm_nonneg _) (fun t ↦ ?_)
    calc ‖x t - gesCounterexampleOrbit rStar t‖
        = ‖(x t - γ t) - (gesCounterexampleOrbit rStar t - γ t)‖ := by abel_nf
      _ ≤ ‖x t - γ t‖ + ‖gesCounterexampleOrbit rStar t - γ t‖ := norm_sub_le _ _
  have hgap : 0 < rStar - ‖x 0‖ := sub_pos.mpr hx0_hi
  obtain ⟨t, ht0, hlt⟩ :=
    ((eventually_ge_atTop (0 : ℝ)).and (hdiff_to_zero.eventually (Iio_mem_nhds hgap))).exists
  linarith [hnonconv t ht0]

/-- Headline counterexample (Duvall–Sontag, Section 3.1): the globally exponentially stable
Duvall–Sontag system fails to entrain to continuous periodic inputs. -/
theorem not_entrainsToPeriodicInputs_gesCounterexample :
    ¬ EntrainsToPeriodicInputs gesCounterexampleField {u | Continuous u} :=
  not_entrainsToPeriodicInputs_gesCounterexample_of_mem
    (continuous_gesCounterexampleControl gesCounterexampleRStar)

end NonEntrainment

end Papers.arxiv_2310_03241
