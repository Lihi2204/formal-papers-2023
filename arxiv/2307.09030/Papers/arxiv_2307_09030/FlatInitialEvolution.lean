module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eldad Bettelheim, "Whitham Approach to
   Certain Large Fluctuation Problems in Statistical Mechanics", arXiv:2307.09030 (v1),
   https://arxiv.org/abs/2307.09030. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2307_09030.MadelungWhitham

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Flat Initial Conditions: Inviscid Evolution, Mass Conservation, and Rarefaction Matching

This module formalizes the hydrodynamic evolution part of Section 6 (*Example for Flat Initial
Conditions*, Eqs. 6.1–6.4) of Eldad Bettelheim, *Whitham Approach to Certain Large Fluctuation
Problems in Statistical Mechanics* (`arXiv:2307.09030v1`):

1. **Implicit $\beta(t)$ Parameterization (Eq. 6.2)**:
   `mkVTimeOfBeta` maps $[1, \infty)$ bijectively, continuously, and strictly monotonically onto
   $[0, 1)$, and its inverse `mkBeta` satisfies $\beta(0) = 1$ and the ODE
   $\beta'(t) = \frac{\pi}{2}\beta(t)^2\sqrt{\beta(t)-1}$ on $(0, 1)$.
2. **Inner Parabolic Core, Mass Conservation, and Whitham System (Eqs. 6.1, 6.3–6.4)**:
   `mkVRho` and `mkVVInner` satisfy conservation of total mass $\frac{16\kappa^3}{3\pi}$
   (`mkVRho_mass_conservation`, `mkVRho_intervalIntegral_eq`), positivity,
   `IsInviscidHydroSolutionOn`, and `IsWhithamTwoWaveOn` on open rectangles in the inner core
   $|x| < \frac{4\kappa}{\pi\beta(t)}$ (witnessed by `mkV_inner_nonvacuity_witness`).
3. **Outer Rarefaction Region, Matching, and Inviscid Burgers PDE (Eq. 6.4)**:
   `mkVVOuter` inverts the hodograph map `outerPosition` on
   $\frac{4\kappa}{\pi\beta(t)} < |x| < \frac{4\kappa}{\pi}$, matches continuously with the inner
   core at $x = \pm \frac{4\kappa}{\pi\beta(t)}$ and with zero at $x = \pm \frac{4\kappa}{\pi}$,
   and solves the inviscid Burgers equation $\partial_t v + v \partial_x v = 0$
   (`mkV_outer_solves_burgers`, witnessed by `mkV_outer_nonvacuity_witness`), while the far-outer
   region $|x| > \frac{4\kappa}{\pi}$ solves `IsInviscidHydroSolutionOn` trivially.

## Main declarations

* `Papers.«arxiv-2307.09030».mkVTimeOfBeta`, `Papers.«arxiv-2307.09030».mkVTimeOfBeta_bijOn`,
  `Papers.«arxiv-2307.09030».mkBeta`, `Papers.«arxiv-2307.09030».hasDerivAt_mkBeta`: implicit
  $\beta(t)$ bijection and derivative law.
* `Papers.«arxiv-2307.09030».mkVRho`, `Papers.«arxiv-2307.09030».mkVVInner`,
  `Papers.«arxiv-2307.09030».mkVRho_intervalIntegral_eq`,
  `Papers.«arxiv-2307.09030».mkV_inner_solves_inviscid_and_whitham`,
  `Papers.«arxiv-2307.09030».mkV_inner_nonvacuity_witness`: inner parabolic core solution, mass
  conservation, and inviscid/Whitham PDE verification.
* `Papers.«arxiv-2307.09030».outerPosition`, `Papers.«arxiv-2307.09030».mkVVOuter`,
  `Papers.«arxiv-2307.09030».mkVVelocity`, `Papers.«arxiv-2307.09030».outerPosition_mkVVOuter`,
  `Papers.«arxiv-2307.09030».tendsto_mkVVOuter_inner_pos`,
  `Papers.«arxiv-2307.09030».tendsto_mkVVOuter_inner_neg`,
  `Papers.«arxiv-2307.09030».tendsto_mkVVOuter_outer_pos`,
  `Papers.«arxiv-2307.09030».tendsto_mkVVOuter_outer_neg`,
  `Papers.«arxiv-2307.09030».mkV_outer_solves_burgers`,
  `Papers.«arxiv-2307.09030».mkV_outer_nonvacuity_witness`,
  `Papers.«arxiv-2307.09030».mkV_far_outer_solves_inviscid`: outer rarefaction inversion,
  boundary matching, and inviscid Burgers verification.

## Source correspondence

* `WhithamArxiv2.tex` (`arXiv:2307.09030v1`), Section 6
  (`ExampleSection`, lines 628–642): Eqs. `(6.1)`–`(6.4)` (Eqs. `(6.5)`–`(6.7)` and their
  singular-integral verification continue in `Papers.arxiv-2307.09030.FlatInitialIntegrals`).
-/

public section

namespace Papers.arxiv_2307_09030

open Filter Topology

/-! ### Part A: Implicit `β(t)` Parameterization and Derivative (Eq. 6.2) -/

section BetaParameterization

/-- Implicit time-of-`β` function from Eq. `(6.2)`:
`t(β) = 2 / (π β) * √(β - 1) + (2 / π) * arctan √(β - 1)`. -/
noncomputable def mkVTimeOfBeta (β : ℝ) : ℝ :=
  2 / (Real.pi * β) * Real.sqrt (β - 1) + 2 / Real.pi * Real.arctan (Real.sqrt (β - 1))

/-- Unfolding identity for `mkVTimeOfBeta`. -/
theorem mkVTimeOfBeta_def : mkVTimeOfBeta = fun β ↦
    2 / (Real.pi * β) * Real.sqrt (β - 1) +
      2 / Real.pi * Real.arctan (Real.sqrt (β - 1)) := (rfl)

/-- Pointwise evaluation identity for `mkVTimeOfBeta`. -/
theorem mkVTimeOfBeta_apply (β : ℝ) : mkVTimeOfBeta β =
    2 / (Real.pi * β) * Real.sqrt (β - 1) +
      2 / Real.pi * Real.arctan (Real.sqrt (β - 1)) := (rfl)

/-- Value at `β = 1`: `mkVTimeOfBeta 1 = 0`. -/
theorem mkVTimeOfBeta_one : mkVTimeOfBeta 1 = 0 := by simp [mkVTimeOfBeta_apply]

/-- Derivative of `mkVTimeOfBeta` for `β > 1`: `t'(β) = 2 / (π β^2 √(β - 1))`. -/
theorem hasDerivAt_mkVTimeOfBeta {β : ℝ} (hβ : 1 < β) :
    HasDerivAt mkVTimeOfBeta (2 / (Real.pi * β ^ 2 * Real.sqrt (β - 1))) β := by
  have hs : HasDerivAt (fun x : ℝ ↦ Real.sqrt (x - 1)) (1 / (2 * Real.sqrt (β - 1))) β := by
    simpa [one_div] using ((hasDerivAt_id β).sub_const 1).sqrt (by dsimp; linarith)
  have hinv : HasDerivAt (fun x : ℝ ↦ 2 / (Real.pi * x)) (-(2 / Real.pi) / β ^ 2) β :=
    ((hasDerivAt_inv (by linarith : β ≠ 0)).const_mul (2 / Real.pi)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by dsimp; ring) |>.congr_deriv (by ring)
  refine ((hinv.mul hs).add (((Real.hasDerivAt_arctan _).comp β hs).const_mul _)).congr_deriv ?_
  field_simp [Real.pi_ne_zero, (by linarith : β ≠ 0), (Real.sqrt_pos.mpr (by linarith)).ne']
  rw [Real.sq_sqrt (by linarith)]; ring

/-- `mkVTimeOfBeta` is continuous on `[1, ∞)`. -/
theorem continuousOn_mkVTimeOfBeta : ContinuousOn mkVTimeOfBeta (Set.Ici 1) := by
  rw [mkVTimeOfBeta_def]
  exact ContinuousOn.add (ContinuousOn.mul (continuousOn_const.div (by fun_prop) fun β hβ ↦
    mul_ne_zero Real.pi_ne_zero (by linarith [Set.mem_Ici.mp hβ])) (by fun_prop)) (by fun_prop)

/-- `mkVTimeOfBeta` is strictly increasing on `[1, ∞)`. -/
theorem strictMonoOn_mkVTimeOfBeta : StrictMonoOn mkVTimeOfBeta (Set.Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) continuousOn_mkVTimeOfBeta fun β hβ ↦ ?_
  rw [interior_Ici] at hβ; rw [(hasDerivAt_mkVTimeOfBeta hβ).deriv]
  have hβ0 : 0 < β := by linarith [Set.mem_Ioi.mp hβ]
  have hsq : 0 < Real.sqrt (β - 1) := Real.sqrt_pos.mpr (by linarith [Set.mem_Ioi.mp hβ])
  positivity

/-- Limit as `β → ∞`: `mkVTimeOfBeta β → 1`. -/
theorem tendsto_mkVTimeOfBeta_atTop : Tendsto mkVTimeOfBeta atTop (𝓝 1) := by
  have h1 : Tendsto (fun β : ℝ ↦ 2 / (Real.pi * β) * Real.sqrt (β - 1)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun β : ℝ ↦ 2 / Real.pi * (Real.sqrt β)⁻¹) atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        Filter.Tendsto.const_mul (2 / Real.pi) (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (by filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ; positivity) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    have hβ0 : 0 < β := by linarith
    rw [show 2 / (Real.pi * β) * Real.sqrt (β - 1) = 2 / Real.pi * (Real.sqrt (β - 1) / β)
        by ring,
      show 2 / Real.pi * (Real.sqrt β)⁻¹ = 2 / Real.pi * (Real.sqrt β / β) by
        field_simp [(Real.sqrt_pos.mpr hβ0).ne', Real.pi_ne_zero]; exact (Real.sq_sqrt hβ0.le).symm]
    exact mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (sub_le_self β zero_le_one)) hβ0.le)
      (by positivity)
  have h2 : Tendsto (fun β : ℝ ↦ 2 / Real.pi * Real.arctan (Real.sqrt (β - 1))) atTop (𝓝 1) := by
    have ht := Filter.Tendsto.const_mul (2 / Real.pi)
      ((Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)))
    simpa only [sub_eq_add_neg, id_eq, Function.comp_def,
      show (2 / Real.pi) * (Real.pi / 2) = 1 by field_simp [Real.pi_ne_zero]] using ht
  simpa [mkVTimeOfBeta_def] using h1.add h2

/-- `mkVTimeOfBeta` maps `[1, ∞)` bijectively onto `[0, 1)`. -/
theorem mkVTimeOfBeta_bijOn : Set.BijOn mkVTimeOfBeta (Set.Ici 1) (Set.Ico 0 1) := by
  refine ⟨fun β hβ ↦ ⟨mkVTimeOfBeta_one ▸ strictMonoOn_mkVTimeOfBeta.monotoneOn
      (Set.mem_Ici.mpr le_rfl) hβ (Set.mem_Ici.mp hβ), ?_⟩,
    strictMonoOn_mkVTimeOfBeta.injOn, fun t ht ↦ ?_⟩
  · have hβ' := Set.mem_Ici.mp hβ
    have h1 := strictMonoOn_mkVTimeOfBeta hβ
      (Set.mem_Ici.mpr (by linarith)) (by linarith : β < β + 1)
    have h2 : mkVTimeOfBeta (β + 1) ≤ 1 := le_of_tendsto_of_tendsto tendsto_const_nhds
      tendsto_mkVTimeOfBeta_atTop (by
        filter_upwards [eventually_ge_atTop (β + 1)] with γ hγ
        exact strictMonoOn_mkVTimeOfBeta.monotoneOn
          (Set.mem_Ici.mpr (by linarith)) (Set.mem_Ici.mpr (by linarith)) hγ)
    linarith
  · rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · exact ⟨1, Set.mem_Ici.mpr le_rfl, mkVTimeOfBeta_one⟩
    · rcases eventually_atTop.mp (tendsto_mkVTimeOfBeta_atTop.eventually (Ioi_mem_nhds ht.2))
        with ⟨B, hB⟩
      rcases intermediate_value_Icc (le_trans (by norm_num) (le_max_left 2 B))
        (continuousOn_mkVTimeOfBeta.mono fun _ hx ↦ hx.1)
        ⟨mkVTimeOfBeta_one ▸ ht0.le, (hB _ (le_max_right 2 B)).le⟩ with ⟨β, hβ, heq⟩
      exact ⟨β, hβ.1, heq⟩

/-- Implicit parameter `β(t)` inverting `mkVTimeOfBeta` on `[0, 1)`. -/
noncomputable def mkBeta (t : ℝ) : ℝ := Function.invFunOn mkVTimeOfBeta (Set.Ici 1) t

/-- Unfolding identity for `mkBeta`. -/
theorem mkBeta_def : mkBeta = Function.invFunOn mkVTimeOfBeta (Set.Ici 1) := (rfl)

/-- Pointwise evaluation identity for `mkBeta`. -/
theorem mkBeta_apply (t : ℝ) : mkBeta t = Function.invFunOn mkVTimeOfBeta (Set.Ici 1) t := (rfl)

/-- Left-inverse cancellation for `mkBeta` and `mkVTimeOfBeta` on `[1, ∞)`. -/
theorem mkBeta_mkVTimeOfBeta {b : ℝ} (hb : 1 ≤ b) : mkBeta (mkVTimeOfBeta b) = b :=
  mkBeta_apply _ ▸ mkVTimeOfBeta_bijOn.injOn.leftInvOn_invFunOn hb

/-- Initial value at `t = 0`: `mkBeta 0 = 1`. -/
theorem mkBeta_zero : mkBeta 0 = 1 := mkVTimeOfBeta_one ▸ mkBeta_mkVTimeOfBeta le_rfl

/-- Defining specification of `mkBeta t` for `0 ≤ t < 1`. -/
theorem mkBeta_spec {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    1 ≤ mkBeta t ∧ mkVTimeOfBeta (mkBeta t) = t :=
  ⟨mkVTimeOfBeta_bijOn.surjOn.mapsTo_invFunOn ⟨ht0, ht1⟩,
    mkVTimeOfBeta_bijOn.surjOn.rightInvOn_invFunOn ⟨ht0, ht1⟩⟩

/-- Strict lower bound `1 < mkBeta t` for `0 < t < 1`. -/
theorem one_lt_mkBeta {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : 1 < mkBeta t := by
  obtain ⟨h1, heq⟩ := mkBeta_spec ht0.le ht1
  exact lt_of_le_of_ne h1 fun h ↦ by rw [← h, mkVTimeOfBeta_one] at heq; linarith

/-- `mkBeta` is strictly increasing on `[0, 1)`. -/
theorem strictMonoOn_mkBeta : StrictMonoOn mkBeta (Set.Ico 0 1) := fun _ ht₁ _ ht₂ hlt ↦ by
  obtain ⟨h1₁, heq₁⟩ := mkBeta_spec ht₁.1 ht₁.2; obtain ⟨h1₂, heq₂⟩ := mkBeta_spec ht₂.1 ht₂.2
  by_contra hle; have hm := strictMonoOn_mkVTimeOfBeta.monotoneOn h1₂ h1₁ (not_lt.mp hle)
  rw [heq₁, heq₂] at hm; linarith

/-- `mkBeta` is continuous at every `t ∈ (0, 1)`. -/
theorem continuousAt_mkBeta {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) : ContinuousAt mkBeta t :=
  strictMonoOn_mkBeta.continuousAt_of_exists_between (Ico_mem_nhds ht0 ht1)
    (fun b hb ↦ ⟨mkVTimeOfBeta (max 1 b), mkVTimeOfBeta_bijOn.mapsTo (le_max_left 1 b),
      by rw [mkBeta_mkVTimeOfBeta (le_max_left 1 b)]; exact le_max_right 1 b,
      by rw [mkBeta_mkVTimeOfBeta (le_max_left 1 b)]; exact max_lt (one_lt_mkBeta ht0 ht1) hb⟩)
    (fun b hb ↦ have h1b : 1 ≤ b := (mkBeta_spec ht0.le ht1).1.trans hb.le
      ⟨mkVTimeOfBeta b, mkVTimeOfBeta_bijOn.mapsTo h1b,
        by rw [mkBeta_mkVTimeOfBeta h1b]; exact hb, by rw [mkBeta_mkVTimeOfBeta h1b]⟩)

/-- `mkBeta` is continuous on `[0, 1)`. -/
theorem continuousOn_mkBeta : ContinuousOn mkBeta (Set.Ico 0 1) := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · exact (strictMonoOn_mkBeta.continuousWithinAt_right_of_surjOn (Ico_mem_nhdsGE zero_lt_one)
      fun b hb ↦ ⟨mkVTimeOfBeta b, mkVTimeOfBeta_bijOn.mapsTo (mkBeta_zero ▸ hb).le,
        mkBeta_mkVTimeOfBeta (mkBeta_zero ▸ hb).le⟩).mono Set.Ico_subset_Ici_self
  · exact (continuousAt_mkBeta ht0 ht.2).continuousWithinAt

/-- Derivative of `mkBeta` on `(0, 1)`: `β'(t) = (π / 2) β(t)^2 √(β(t) - 1)`. -/
theorem hasDerivAt_mkBeta {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt mkBeta ((Real.pi / 2) * (mkBeta t) ^ 2 * Real.sqrt (mkBeta t - 1)) t := by
  have hβ1 := one_lt_mkBeta ht0 ht1
  have hsq : 0 < Real.sqrt (mkBeta t - 1) := Real.sqrt_pos.mpr (by linarith)
  refine ((hasDerivAt_mkVTimeOfBeta hβ1).of_local_left_inverse (continuousAt_mkBeta ht0 ht1)
    (by positivity) (by filter_upwards [Ioo_mem_nhds ht0 ht1] with y hy
                        exact (mkBeta_spec hy.1.le hy.2).2)).congr_deriv ?_
  have hpi := Real.pi_ne_zero; field_simp

private lemma mkBeta_two : mkBeta (mkVTimeOfBeta 2) = 2 := mkBeta_mkVTimeOfBeta (by norm_num)

end BetaParameterization

/-! ### Part B: Density `ρ`, Inner PDEs, and Mass Conservation (Eqs. 6.1, 6.3, 6.4) -/

section InnerFlatSolution

private lemma ae_ne (c : ℝ) : ∀ᵐ x ∂MeasureTheory.volume, x ≠ c := by
  rw [MeasureTheory.ae_iff, show {x : ℝ | ¬x ≠ c} = {c} by ext; simp]
  exact MeasureTheory.measure_singleton c

/-- Density `ρ(x, t)` from Eq. `(6.3)`:
parabolic profile `β(t) (κ^2 - π^2 β(t)^2 x^2 / 16)` on `|x| < 4κ / (π β(t))`, and `0` outside. -/
noncomputable def mkVRho (κ x t : ℝ) : ℝ :=
  if |x| < 4 * κ / (Real.pi * mkBeta t) then
    mkBeta t * (κ ^ 2 - Real.pi ^ 2 * (mkBeta t) ^ 2 * x ^ 2 / 16) else 0

/-- Unfolding identity for `mkVRho`. -/
theorem mkVRho_def : mkVRho = fun κ x t ↦
    if |x| < 4 * κ / (Real.pi * mkBeta t) then
      mkBeta t * (κ ^ 2 - Real.pi ^ 2 * (mkBeta t) ^ 2 * x ^ 2 / 16) else 0 := (rfl)

/-- Pointwise evaluation identity for `mkVRho`. -/
theorem mkVRho_apply (κ x t : ℝ) : mkVRho κ x t =
    if |x| < 4 * κ / (Real.pi * mkBeta t) then
      mkBeta t * (κ ^ 2 - Real.pi ^ 2 * (mkBeta t) ^ 2 * x ^ 2 / 16) else 0 := (rfl)

/-- Inner region formula for `mkVRho`. -/
theorem mkVRho_inner {κ x t : ℝ} (hx : |x| < 4 * κ / (Real.pi * mkBeta t)) :
    mkVRho κ x t = mkBeta t * (κ ^ 2 - Real.pi ^ 2 * (mkBeta t) ^ 2 * x ^ 2 / 16) :=
  mkVRho_apply _ _ _ ▸ ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- Outer region vanishing of `mkVRho`. -/
theorem mkVRho_outer {κ x t : ℝ} (hx : 4 * κ / (Real.pi * mkBeta t) ≤ |x|) :
    mkVRho κ x t = 0 :=
  mkVRho_apply _ _ _ ▸ ite_eq_right_iff.mpr fun h ↦ absurd hx h.not_ge

/-- Inner-region velocity `v(x, t) = -(π / 2) β(t) √(β(t) - 1) x` from Eq. `(6.4)`. -/
noncomputable def mkVVInner (x t : ℝ) : ℝ :=
  -(Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1) * x

/-- Unfolding identity for `mkVVInner`. -/
theorem mkVVInner_def :
    mkVVInner = fun x t ↦ -(Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1) * x := (rfl)

/-- Pointwise evaluation identity for `mkVVInner`. -/
theorem mkVVInner_apply (x t : ℝ) :
    mkVVInner x t = -(Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1) * x := (rfl)

/-- Flat initial condition at `t = 0`: `mkVVInner x 0 = 0` (Eq. `6.1`). -/
theorem mkVVInner_zero (x : ℝ) : mkVVInner x 0 = 0 := by simp [mkVVInner_apply, mkBeta_zero]

/-- Mass conservation for the parabolic density profile (Eqs. `6.1`, `6.3`):
for every `κ > 0` and `β > 0`, the spatial integral of `β(κ^2 - π^2 β^2 x^2 / 16)` over
`[-4κ / (π β), 4κ / (π β)]` equals `16 κ^3 / (3 π)`. -/
theorem mkVRho_mass_conservation {κ β : ℝ} (_hκ : 0 < κ) (hβ : 0 < β) :
    (∫ x in (-4 * κ / (Real.pi * β))..(4 * κ / (Real.pi * β)),
      β * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16)) = 16 * κ ^ 3 / (3 * Real.pi) := by
  have hderiv : ∀ x ∈ Set.uIcc (-4 * κ / (Real.pi * β)) (4 * κ / (Real.pi * β)),
      HasDerivAt (fun x : ℝ ↦ β * κ ^ 2 * x - Real.pi ^ 2 * β ^ 3 * x ^ 3 / 48)
        (β * (κ ^ 2 - Real.pi ^ 2 * β ^ 2 * x ^ 2 / 16)) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul _).sub
      (((hasDerivAt_pow 3 x).const_mul _).div_const 48)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  have hpi := Real.pi_ne_zero; have hβ0 := hβ.ne'; field_simp; ring

/-- Mass conservation for `mkVRho κ · t` for every `0 ≤ t < 1`. -/
theorem mkVRho_intervalIntegral_eq {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (∫ x in (-4 * κ / (Real.pi * mkBeta t))..(4 * κ / (Real.pi * mkBeta t)), mkVRho κ x t) =
      16 * κ ^ 3 / (3 * Real.pi) := by
  have hβ0 : 0 < mkBeta t := by linarith [(mkBeta_spec ht0 ht1).1]
  rw [← mkVRho_mass_conservation hκ hβ0]; refine intervalIntegral.integral_congr_ae ?_
  rw [show -4 * κ / (Real.pi * mkBeta t) = -(4 * κ / (Real.pi * mkBeta t)) by ring,
    Set.uIoc_of_le (neg_le_self (by positivity))]
  filter_upwards [ae_ne (4 * κ / (Real.pi * mkBeta t))] with x hx_ne hx_mem
  exact mkVRho_inner (abs_lt.mpr
    ⟨by linarith [(Set.mem_Ioc.mp hx_mem).1], lt_of_le_of_ne (Set.mem_Ioc.mp hx_mem).2 hx_ne⟩)

/-- Positivity of `mkVRho κ x t` in the inner parabolic core. -/
theorem mkVRho_pos_inner {κ x t : ℝ} (_hκ : 0 < κ) (ht0 : 0 ≤ t) (ht1 : t < 1)
    (hx : |x| < 4 * κ / (Real.pi * mkBeta t)) : 0 < mkVRho κ x t := by
  rw [mkVRho_inner hx]; have hβ0 : 0 < mkBeta t := by linarith [(mkBeta_spec ht0 ht1).1]
  have h1 := pow_lt_pow_left₀ ((lt_div_iff₀ (mul_pos Real.pi_pos hβ0)).mp hx)
    (by positivity) two_ne_zero
  rw [mul_pow, sq_abs] at h1; exact mul_pos hβ0 (sub_pos.mpr (by linarith))

/-- On any open space-time rectangle `Ω × I` contained in the inner core `|x| < 4κ / (π β(t))`
with `I ⊆ (0, 1)`, `(mkVRho κ, mkVVInner)` satisfies both `IsInviscidHydroSolutionOn` and
`IsWhithamTwoWaveOn` (Eqs. `2.7`–`2.8`, `2.10`–`2.11`, `6.3`–`6.4`). -/
theorem mkV_inner_solves_inviscid_and_whitham {κ : ℝ} (hκ : 0 < κ) {Ω I : Set ℝ}
    (hI_open : IsOpen I) (hΩ_open : IsOpen Ω) (hI_sub : I ⊆ Set.Ioo 0 1)
    (h_inner : ∀ x ∈ Ω, ∀ t ∈ I, |x| < 4 * κ / (Real.pi * mkBeta t)) :
    IsInviscidHydroSolutionOn (mkVRho κ) mkVVInner Ω I ∧
      IsWhithamTwoWaveOn (riemannInvariant₁ (mkVRho κ) mkVVInner)
        (riemannInvariant₂ (mkVRho κ) mkVVInner) Ω I := by
  have hρx : ∀ x ∈ Ω, ∀ t ∈ I,
      HasDerivAt (fun y ↦ mkVRho κ y t) (-(Real.pi ^ 2) * (mkBeta t) ^ 3 * x / 8) x :=
    fun x hx t ht ↦ (((hasDerivAt_const x (κ ^ 2)).sub (((hasDerivAt_pow 2 x).const_mul
      (Real.pi ^ 2 * (mkBeta t) ^ 2)).div_const 16)).const_mul (mkBeta t)).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦
        mkVRho_inner (h_inner y hy t ht)) |>.congr_deriv (by ring)
  have hρt : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (fun s ↦ mkVRho κ x s)
      ((Real.pi / 2) * (mkBeta t) ^ 2 * Real.sqrt (mkBeta t - 1) * κ ^ 2 -
        3 * Real.pi ^ 3 / 32 * (mkBeta t) ^ 4 * Real.sqrt (mkBeta t - 1) * x ^ 2) t :=
    fun x hx t ht ↦ (((hasDerivAt_mkBeta (hI_sub ht).1 (hI_sub ht).2).mul_const (κ ^ 2)).sub
      ((((((hasDerivAt_mkBeta (hI_sub ht).1 (hI_sub ht).2).pow 3).const_mul
        (Real.pi ^ 2)).mul_const (x ^ 2)).div_const 16))).congr_of_eventuallyEq
      (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ by
        simp only [Pi.sub_apply, Pi.pow_apply]; rw [mkVRho_inner (h_inner x hx s hs)]; ring)
      |>.congr_deriv (by ring)
  have hvx : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (fun y ↦ mkVVInner y t)
      (-(Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1)) x := fun x _ t _ ↦ by
    simpa [mkVVInner_apply] using
      (hasDerivAt_id x).const_mul (-(Real.pi / 2) * mkBeta t * Real.sqrt (mkBeta t - 1))
  have hvt : ∀ x ∈ Ω, ∀ t ∈ I, HasDerivAt (fun s ↦ mkVVInner x s)
      (-(Real.pi ^ 2 / 8) * (mkBeta t) ^ 2 * (3 * mkBeta t - 2) * x) t := fun x _ t ht ↦ by
    have hsub : 0 < mkBeta t - 1 := by linarith [one_lt_mkBeta (hI_sub ht).1 (hI_sub ht).2]
    have hβ := hasDerivAt_mkBeta (hI_sub ht).1 (hI_sub ht).2
    refine (((hβ.mul ((hβ.sub_const 1).sqrt hsub.ne')).const_mul (-(Real.pi / 2))).mul_const
      x).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
        simp only [mkVVInner_apply, Pi.mul_apply]; ring) |>.congr_deriv ?_
    field_simp [(Real.sqrt_pos.mpr hsub).ne']; rw [Real.sq_sqrt hsub.le]; ring
  have hinv : IsInviscidHydroSolutionOn (mkVRho κ) mkVVInner Ω I := by
    rw [isInviscidHydroSolutionOn_def]; intro x hx t ht
    have hsq : Real.sqrt (mkBeta t - 1) ^ 2 = mkBeta t - 1 :=
      Real.sq_sqrt (by linarith [one_lt_mkBeta (hI_sub ht).1 (hI_sub ht).2])
    have hρx_d := hρx x hx t ht; have hρt_d := hρt x hx t ht
    have hvx_d := hvx x hx t ht; have hvt_d := hvt x hx t ht
    refine ⟨hρx_d.differentiableAt, hρt_d.differentiableAt, hvx_d.differentiableAt,
      hvt_d.differentiableAt, ?_, ?_⟩
    · rw [hρt_d.deriv, deriv_fun_mul hρx_d.differentiableAt hvx_d.differentiableAt, hρx_d.deriv,
        hvx_d.deriv, mkVRho_inner (h_inner x hx t ht), mkVVInner_apply]; ring
    · rw [hvt_d.deriv, hvx_d.deriv, hρx_d.deriv, mkVVInner_apply]
      ring_nf; rw [show (-1 + mkBeta t) = mkBeta t - 1 by ring, hsq]; ring
  exact ⟨hinv, (inviscidHydro_iff_whithamTwoWave
    (fun _ hx _ ht ↦ mkVRho_pos_inner hκ (hI_sub ht).1.le (hI_sub ht).2 (h_inner _ hx _ ht))
    (fun _ hx _ ht ↦ (hρx _ hx _ ht).differentiableAt)
    (fun _ hx _ ht ↦ (hρt _ hx _ ht).differentiableAt)
    (fun _ hx _ ht ↦ (hvx _ hx _ ht).differentiableAt)
    (fun _ hx _ ht ↦ (hvt _ hx _ ht).differentiableAt)).mp hinv⟩

/-- Explicit non-vacuity witness for the inner region solution: for any `κ > 0`,
`(-κ / π, κ / π) × (1 / 4, 3 / 4)` lies strictly inside `|x| < 4κ / (π β(t))`. -/
theorem mkV_inner_nonvacuity_witness {κ : ℝ} (hκ : 0 < κ) :
    IsInviscidHydroSolutionOn (mkVRho κ) mkVVInner
      (Set.Ioo (-κ / Real.pi) (κ / Real.pi)) (Set.Ioo (1 / 4) (3 / 4)) ∧
    IsWhithamTwoWaveOn
      (riemannInvariant₁ (mkVRho κ) mkVVInner) (riemannInvariant₂ (mkVRho κ) mkVVInner)
      (Set.Ioo (-κ / Real.pi) (κ / Real.pi)) (Set.Ioo (1 / 4) (3 / 4)) := by
  have hpi := Real.pi_pos
  have ht2 : (3 / 4 : ℝ) < mkVTimeOfBeta 2 := by
    rw [mkVTimeOfBeta_apply, show Real.sqrt ((2 : ℝ) - 1) = 1 by norm_num, Real.arctan_one,
      show 2 / (Real.pi * 2) * 1 + 2 / Real.pi * (Real.pi / 4) = 1 / Real.pi + 1 / 2 by
        field_simp [hpi.ne']; ring]
    linarith [one_div_lt_one_div_of_lt hpi Real.pi_lt_four]
  have hsub : Set.Ioo (1 / 4 : ℝ) (3 / 4) ⊆ Set.Ioo 0 1 :=
    fun _ ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine mkV_inner_solves_inviscid_and_whitham hκ isOpen_Ioo isOpen_Ioo hsub fun x hx t ht ↦ ?_
  have htI := hsub ht
  have hβ_lt : mkBeta t < 2 := mkBeta_two ▸ strictMonoOn_mkBeta ⟨htI.1.le, htI.2⟩
    (mkVTimeOfBeta_bijOn.mapsTo (by norm_num)) (by linarith [ht.2])
  have hβ_pos : 0 < mkBeta t := by linarith [(mkBeta_spec htI.1.le htI.2).1]
  refine (abs_lt.mpr ⟨by simpa [neg_div] using hx.1, hx.2⟩).trans ?_
  rw [div_lt_div_iff₀ hpi (mul_pos hpi hβ_pos)]; nlinarith [mul_pos hκ hpi]

end InnerFlatSolution

/-! ### Part C: Outer Rarefaction Region, Matching, and Burgers PDE (Eq. 6.4) -/

section OuterRarefaction

/-- Outer rarefaction position function `x(v, t)` from Eq. `(6.4)`:
`v t - sgn(v) * (2 / π) * (2κ + v arctan(v / (2κ)))`. -/
noncomputable def outerPosition (κ t v : ℝ) : ℝ :=
  v * t - (if 0 ≤ v then (1 : ℝ) else -1) * (2 / Real.pi) *
    (2 * κ + v * Real.arctan (v / (2 * κ)))

/-- Smooth `v ≥ 0` branch of `outerPosition`: `v t - (2 / π) * (2κ + v arctan(v / (2κ)))`. -/
noncomputable def outerPositionPos (κ t v : ℝ) : ℝ :=
  v * t - (2 / Real.pi) * (2 * κ + v * Real.arctan (v / (2 * κ)))

/-- Unfolding identity for `outerPosition`. -/
theorem outerPosition_def : outerPosition = fun κ t v ↦
    v * t - (if 0 ≤ v then (1 : ℝ) else -1) * (2 / Real.pi) *
      (2 * κ + v * Real.arctan (v / (2 * κ))) := (rfl)

/-- Pointwise evaluation identity for `outerPosition`. -/
theorem outerPosition_apply (κ t v : ℝ) : outerPosition κ t v =
    v * t - (if 0 ≤ v then (1 : ℝ) else -1) * (2 / Real.pi) *
      (2 * κ + v * Real.arctan (v / (2 * κ))) := (rfl)

/-- Unfolding identity for `outerPositionPos`. -/
theorem outerPositionPos_def : outerPositionPos = fun κ t v ↦
    v * t - (2 / Real.pi) * (2 * κ + v * Real.arctan (v / (2 * κ))) := (rfl)

/-- Pointwise evaluation identity for `outerPositionPos`. -/
theorem outerPositionPos_apply (κ t v : ℝ) : outerPositionPos κ t v =
    v * t - (2 / Real.pi) * (2 * κ + v * Real.arctan (v / (2 * κ))) := (rfl)

/-- On `v ≥ 0`, `outerPosition` equals `outerPositionPos`. -/
theorem outerPosition_eq_pos {κ t v : ℝ} (hv : 0 ≤ v) :
    outerPosition κ t v = outerPositionPos κ t v := by
  rw [outerPosition_apply, outerPositionPos_apply, ite_eq_left_iff.mpr fun h ↦ absurd hv h]; ring

/-- Odd reflection for `v ≠ 0`: `outerPosition κ t (-v) = -outerPosition κ t v`. -/
theorem outerPosition_neg {κ t v : ℝ} (hv : v ≠ 0) :
    outerPosition κ t (-v) = -outerPosition κ t v := by
  rw [outerPosition_apply, outerPosition_apply, neg_div, Real.arctan_neg]
  have hs : (if 0 ≤ -v then (1 : ℝ) else -1) = -(if 0 ≤ v then (1 : ℝ) else -1) := by
    split_ifs <;> first | (norm_num; done) | (exfalso; apply hv; linarith)
  rw [hs]; ring

/-- On `v < 0`, `outerPosition κ t v = -outerPositionPos κ t (-v)`. -/
theorem outerPosition_eq_neg_pos {κ t v : ℝ} (hv : v < 0) :
    outerPosition κ t v = -outerPositionPos κ t (-v) := by
  have h1 := outerPosition_neg (κ := κ) (t := t) hv.ne
  rw [outerPosition_eq_pos (by linarith)] at h1; linarith

private lemma hasDerivAt_outerPositionPos {κ t v : ℝ} (hκ : 0 < κ) (hv : 0 ≤ v) :
    HasDerivAt (outerPositionPos κ t) (t - mkVTimeOfBeta (1 + (v / (2 * κ)) ^ 2)) v := by
  have hlin : HasDerivAt (fun u : ℝ ↦ u / (2 * κ)) (1 / (2 * κ)) v := by
    simpa [one_div] using (hasDerivAt_id v).div_const (2 * κ)
  refine (((hasDerivAt_id v).mul_const t).sub (((hasDerivAt_const v (2 * κ)).add
    ((hasDerivAt_id v).mul ((Real.hasDerivAt_arctan _).comp v hlin))).const_mul
      (2 / Real.pi))).congr_deriv ?_
  rw [mkVTimeOfBeta_apply, show 1 + (v / (2 * κ)) ^ 2 - 1 = (v / (2 * κ)) ^ 2 by ring,
    Real.sqrt_sq (div_nonneg hv (by positivity))]
  simp only [Function.comp_def, id_eq]
  field_simp [Real.pi_ne_zero, hκ.ne', (by positivity : 1 + (v / (2 * κ)) ^ 2 ≠ 0)]; ring

/-- Derivative of `outerPosition κ t` for `v ≠ 0`:
`d/dv (outerPosition κ t) v = t - mkVTimeOfBeta (1 + (v / (2κ))^2)`. -/
theorem hasDerivAt_outerPosition {κ t v : ℝ} (hκ : 0 < κ) (hv : v ≠ 0) :
    HasDerivAt (outerPosition κ t) (t - mkVTimeOfBeta (1 + (v / (2 * κ)) ^ 2)) v := by
  rcases lt_or_gt_of_ne hv with hv_neg | hv_pos
  · refine (((hasDerivAt_outerPositionPos hκ (t := t) (v := -v) (by linarith)).comp v
      (hasDerivAt_id v).neg).neg).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hv_neg] with u hu; exact outerPosition_eq_neg_pos hu)
      |>.congr_deriv (by rw [show (-v / (2 * κ)) ^ 2 = (v / (2 * κ)) ^ 2 by ring]; ring)
  · exact (hasDerivAt_outerPositionPos hκ (t := t) hv_pos.le).congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hv_pos] with u hu; exact outerPosition_eq_pos hu.le)

private lemma outerPositionPos_zero (κ t : ℝ) : outerPositionPos κ t 0 = -(4 * κ / Real.pi) := by
  simp [outerPositionPos_apply]; ring

private lemma outerPositionPos_vmax {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    outerPositionPos κ t (2 * κ * Real.sqrt (mkBeta t - 1)) = -(4 * κ / (Real.pi * mkBeta t)) := by
  obtain ⟨hβ1, hβ_eq⟩ := mkBeta_spec ht0 ht1; set vmax := 2 * κ * Real.sqrt (mkBeta t - 1)
  rw [outerPositionPos_apply, show vmax * t = vmax * mkVTimeOfBeta (mkBeta t) by rw [hβ_eq],
    mkVTimeOfBeta_apply, show vmax / (2 * κ) = Real.sqrt (mkBeta t - 1) by
      dsimp [vmax]; field_simp [hκ.ne']]
  dsimp [vmax]; field_simp [Real.pi_ne_zero, (show (0 : ℝ) < mkBeta t by linarith).ne']
  ring_nf; rw [show (-1 + mkBeta t) = mkBeta t - 1 by ring, Real.sq_sqrt (sub_nonneg.mpr hβ1)]; ring

private lemma outerPosition_deriv_pos_lt {κ t v : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1)
    (hv : |v| < 2 * κ * Real.sqrt (mkBeta t - 1)) :
    mkVTimeOfBeta (1 + (v / (2 * κ)) ^ 2) < t := by
  have hβ1 := one_lt_mkBeta ht0 ht1
  have hv_sq := pow_lt_pow_left₀ ((div_lt_iff₀ (by positivity)).mpr
    (by linarith : |v| < Real.sqrt (mkBeta t - 1) * (2 * κ))) (by positivity) two_ne_zero
  rw [Real.sq_sqrt (by linarith), div_pow, sq_abs, ← div_pow] at hv_sq
  have ht_lt : mkVTimeOfBeta (1 + (v / (2 * κ)) ^ 2) < mkVTimeOfBeta (mkBeta t) :=
    strictMonoOn_mkVTimeOfBeta (Set.mem_Ici.mpr (by linarith [sq_nonneg (v / (2 * κ))]))
      (Set.mem_Ici.mpr hβ1.le) (by linarith)
  rwa [(mkBeta_spec ht0.le ht1).2] at ht_lt

private lemma strictMonoOn_outerPositionPos {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    StrictMonoOn (outerPositionPos κ t) (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (by rw [outerPositionPos_def]; fun_prop)
    fun v hv ↦ ?_
  rw [interior_Icc] at hv; rw [(hasDerivAt_outerPositionPos hκ hv.1.le).deriv]
  linarith [outerPosition_deriv_pos_lt hκ ht0 ht1 (by rw [abs_of_pos hv.1]; exact hv.2)]

private lemma bijOn_outerPositionPos {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    Set.BijOn (outerPositionPos κ t) (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1)))
      (Set.Icc (-(4 * κ / Real.pi)) (-(4 * κ / (Real.pi * mkBeta t)))) := by
  have hvmax : 0 ≤ 2 * κ * Real.sqrt (mkBeta t - 1) := by positivity
  have hmono := strictMonoOn_outerPositionPos hκ ht0 ht1
  refine ⟨fun v hv ↦ ⟨outerPositionPos_zero κ t ▸ hmono.monotoneOn
      (Set.left_mem_Icc.mpr hvmax) hv hv.1, outerPositionPos_vmax hκ ht0.le ht1 ▸
    hmono.monotoneOn hv (Set.right_mem_Icc.mpr hvmax) hv.2⟩, hmono.injOn, fun x hx ↦ ?_⟩
  refine intermediate_value_Icc hvmax (by rw [outerPositionPos_def]; fun_prop) ?_
  rwa [outerPositionPos_zero, outerPositionPos_vmax hκ ht0.le ht1]

/-- `outerPosition κ t` is strictly increasing on `(0, 2κ √(mkBeta t - 1)]`. -/
theorem strictMonoOn_outerPosition_pos {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    StrictMonoOn (outerPosition κ t) (Set.Ioc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) :=
  fun _ hv₁ _ hv₂ hlt ↦ by
    rw [outerPosition_eq_pos hv₁.1.le, outerPosition_eq_pos hv₂.1.le]
    exact strictMonoOn_outerPositionPos hκ ht0 ht1 ⟨hv₁.1.le, hv₁.2⟩ ⟨hv₂.1.le, hv₂.2⟩ hlt

/-- `outerPosition κ t` is strictly increasing on `[-2κ √(mkBeta t - 1), 0)`. -/
theorem strictMonoOn_outerPosition_neg {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    StrictMonoOn (outerPosition κ t) (Set.Ico (-(2 * κ * Real.sqrt (mkBeta t - 1))) 0) :=
  fun v₁ hv₁ v₂ hv₂ hlt ↦ by
    rw [outerPosition_eq_neg_pos hv₁.2, outerPosition_eq_neg_pos hv₂.2]
    linarith [strictMonoOn_outerPositionPos hκ ht0 ht1 (a := -v₂) (b := -v₁)
      ⟨by linarith [hv₂.2], by linarith [hv₂.1]⟩ ⟨by linarith [hv₁.2], by linarith [hv₁.1]⟩
      (by linarith)]

/-- Outer rarefaction velocity `mkVVOuter κ x t` solving `outerPosition κ t v = x` on
`4κ / (π β(t)) < |x| < 4κ / π`. -/
noncomputable def mkVVOuter (κ x t : ℝ) : ℝ :=
  if x < 0 then
    Function.invFunOn (outerPositionPos κ t) (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) x
  else
    -Function.invFunOn (outerPositionPos κ t) (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) (-x)

/-- Unfolding identity for `mkVVOuter`. -/
theorem mkVVOuter_def : mkVVOuter = fun κ x t ↦
    if x < 0 then
      Function.invFunOn (outerPositionPos κ t) (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) x
    else -Function.invFunOn (outerPositionPos κ t)
      (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) (-x) := (rfl)

/-- Pointwise evaluation identity for `mkVVOuter`. -/
theorem mkVVOuter_apply (κ x t : ℝ) : mkVVOuter κ x t =
    if x < 0 then
      Function.invFunOn (outerPositionPos κ t) (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) x
    else -Function.invFunOn (outerPositionPos κ t)
      (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) (-x) := (rfl)

/-- Odd spatial reflection `mkVVOuter κ (-x) t = -mkVVOuter κ x t` for `x ≠ 0`. -/
theorem mkVVOuter_neg_x {κ x t : ℝ} (hx : x ≠ 0) : mkVVOuter κ (-x) t = -mkVVOuter κ x t := by
  rw [mkVVOuter_apply, mkVVOuter_apply, neg_neg]
  split_ifs <;> first | (ring; done) | (exfalso; apply hx; linarith)

/-- Global piecewise velocity `v(x, t)` across inner, outer rarefaction, and far-outer regions
(Eq. `6.4`). -/
noncomputable def mkVVelocity (κ x t : ℝ) : ℝ :=
  if |x| ≤ 4 * κ / (Real.pi * mkBeta t) then mkVVInner x t
  else if |x| < 4 * κ / Real.pi then mkVVOuter κ x t else 0

/-- Unfolding identity for `mkVVelocity`. -/
theorem mkVVelocity_def : mkVVelocity = fun κ x t ↦
    if |x| ≤ 4 * κ / (Real.pi * mkBeta t) then mkVVInner x t
    else if |x| < 4 * κ / Real.pi then mkVVOuter κ x t else 0 := (rfl)

/-- Pointwise evaluation identity for `mkVVelocity`. -/
theorem mkVVelocity_apply (κ x t : ℝ) : mkVVelocity κ x t =
    if |x| ≤ 4 * κ / (Real.pi * mkBeta t) then mkVVInner x t
    else if |x| < 4 * κ / Real.pi then mkVVOuter κ x t else 0 := (rfl)

private lemma outerPosition_mkVVOuter_neg {κ y t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1)
    (hy1 : -(4 * κ / Real.pi) < y) (hy2 : y < -(4 * κ / (Real.pi * mkBeta t))) :
    outerPosition κ t (mkVVOuter κ y t) = y ∧
      0 < mkVVOuter κ y t ∧ mkVVOuter κ y t < 2 * κ * Real.sqrt (mkBeta t - 1) := by
  have hβ0 : 0 < mkBeta t := by linarith [one_lt_mkBeta ht0 ht1]
  have hy_neg : y < 0 := lt_of_lt_of_le hy2 (neg_nonpos.mpr (by positivity))
  have hbij := bijOn_outerPositionPos hκ ht0 ht1
  have hv_eq : mkVVOuter κ y t = Function.invFunOn (outerPositionPos κ t)
      (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) y :=
    mkVVOuter_apply _ _ _ ▸ ite_eq_left_iff.mpr fun h ↦ absurd hy_neg h
  have hv_mem := hbij.surjOn.mapsTo_invFunOn ⟨hy1.le, hy2.le⟩
  have hv_sol : outerPositionPos κ t (mkVVOuter κ y t) = y :=
    hv_eq ▸ hbij.surjOn.rightInvOn_invFunOn ⟨hy1.le, hy2.le⟩
  have hv_pos : 0 < mkVVOuter κ y t := lt_of_le_of_ne (hv_eq ▸ hv_mem.1) fun h0 ↦ by
    rw [← h0, outerPositionPos_zero] at hv_sol; linarith
  have hv_lt : mkVVOuter κ y t < 2 * κ * Real.sqrt (mkBeta t - 1) :=
    lt_of_le_of_ne (hv_eq ▸ hv_mem.2) fun hm ↦ by
      rw [hm, outerPositionPos_vmax hκ ht0.le ht1] at hv_sol; linarith
  exact ⟨by rw [outerPosition_eq_pos hv_pos.le, hv_sol], hv_pos, hv_lt⟩

/-- On the outer rarefaction region `4κ / (π β(t)) < |x| < 4κ / π`, `mkVVOuter κ x t` solves
`outerPosition κ t (mkVVOuter κ x t) = x` and satisfies `0 < |mkVVOuter κ x t| < 2κ √(β(t) - 1)`
with sign opposite to `x`. -/
theorem outerPosition_mkVVOuter {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx_lo : 4 * κ / (Real.pi * mkBeta t) < |x|) (hx_hi : |x| < 4 * κ / Real.pi) :
    outerPosition κ t (mkVVOuter κ x t) = x ∧
      (x < 0 → 0 < mkVVOuter κ x t ∧ mkVVOuter κ x t < 2 * κ * Real.sqrt (mkBeta t - 1)) ∧
      (0 < x → -(2 * κ * Real.sqrt (mkBeta t - 1)) < mkVVOuter κ x t ∧ mkVVOuter κ x t < 0) := by
  have hx0 : x ≠ 0 := fun h0 ↦ by
    subst h0; simp only [abs_zero] at hx_lo
    have := one_lt_mkBeta ht0 ht1; linarith [show 0 < 4 * κ / (Real.pi * mkBeta t) by positivity]
  rcases lt_or_gt_of_ne hx0 with hx_lt | hx_gt
  · rw [abs_of_neg hx_lt] at hx_lo hx_hi
    obtain ⟨hsol, hpos, hlt⟩ :=
      outerPosition_mkVVOuter_neg hκ ht0 ht1 (y := x) (by linarith) (by linarith)
    exact ⟨hsol, fun _ ↦ ⟨hpos, hlt⟩, fun h ↦ absurd h hx_lt.not_gt⟩
  · rw [abs_of_pos hx_gt] at hx_lo hx_hi
    obtain ⟨hsol, hpos, hlt⟩ :=
      outerPosition_mkVVOuter_neg hκ ht0 ht1 (y := -x) (by linarith) (by linarith)
    have hneg : mkVVOuter κ x t = -mkVVOuter κ (-x) t := by rw [mkVVOuter_neg_x hx0]; ring
    exact ⟨by rw [hneg, outerPosition_neg hpos.ne', hsol, neg_neg],
      fun h ↦ by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

private lemma continuousOn_invFunOn_Icc {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hmono : StrictMonoOn f (Set.Icc a b))
    (hbij : Set.BijOn f (Set.Icc a b) (Set.Icc (f a) (f b))) :
    ContinuousOn (Function.invFunOn f (Set.Icc a b)) (Set.Icc (f a) (f b)) := by
  let g := Function.invFunOn f (Set.Icc a b)
  have hg_mono : StrictMonoOn g (Set.Icc (f a) (f b)) := fun _ hy₁ _ hy₂ hlt ↦ by
    by_contra hle
    have hm := hmono.monotoneOn (hbij.surjOn.mapsTo_invFunOn hy₂)
      (hbij.surjOn.mapsTo_invFunOn hy₁) (not_lt.mp hle)
    rw [hbij.surjOn.rightInvOn_invFunOn hy₁, hbij.surjOn.rightInvOn_invFunOn hy₂] at hm; linarith
  have himg : Set.Icc a b ⊆ g '' Set.Icc (f a) (f b) :=
    fun x hx ↦ ⟨f x, hbij.mapsTo hx, hbij.injOn.leftInvOn_invFunOn hx⟩
  have hfab := hmono (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  intro y hy; rcases eq_or_lt_of_le hy.1 with rfl | hya
  · exact (hg_mono.continuousWithinAt_right_of_image_mem_nhdsWithin (Icc_mem_nhdsGE hfab)
      (Filter.mem_of_superset (by rw [show g (f a) = a from hbij.injOn.leftInvOn_invFunOn
        (Set.left_mem_Icc.mpr hab.le)]; exact Icc_mem_nhdsGE hab) himg)).mono
      Set.Icc_subset_Ici_self
  · rcases eq_or_lt_of_le hy.2 with rfl | hyb
    · exact (hg_mono.continuousWithinAt_left_of_image_mem_nhdsWithin (Icc_mem_nhdsLE hfab)
        (Filter.mem_of_superset (by rw [show g (f b) = b from hbij.injOn.leftInvOn_invFunOn
          (Set.right_mem_Icc.mpr hab.le)]; exact Icc_mem_nhdsLE hab) himg)).mono
        Set.Icc_subset_Iic_self
    · have hgy := hbij.surjOn.mapsTo_invFunOn hy; have hsol := hbij.surjOn.rightInvOn_invFunOn hy
      exact (hg_mono.continuousAt_of_image_mem_nhds (Icc_mem_nhds hya hyb)
        (Filter.mem_of_superset (Icc_mem_nhds
          (lt_of_le_of_ne hgy.1 fun h ↦ by dsimp [g] at h; rw [← h] at hsol; linarith)
          (lt_of_le_of_ne hgy.2 fun h ↦ by dsimp [g] at h; rw [h] at hsol; linarith))
          himg)).continuousWithinAt

private lemma continuousOn_outerPositionPos_inv {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t)
    (ht1 : t < 1) :
    ContinuousOn
      (Function.invFunOn (outerPositionPos κ t) (Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))))
      (Set.Icc (-(4 * κ / Real.pi)) (-(4 * κ / (Real.pi * mkBeta t)))) := by
  have hvmax : 0 < 2 * κ * Real.sqrt (mkBeta t - 1) :=
    mul_pos (by positivity) (Real.sqrt_pos.mpr (by linarith [one_lt_mkBeta ht0 ht1]))
  have hbij := bijOn_outerPositionPos hκ ht0 ht1
  rw [← outerPositionPos_zero κ t, ← outerPositionPos_vmax hκ ht0.le ht1] at hbij ⊢
  exact continuousOn_invFunOn_Icc hvmax (strictMonoOn_outerPositionPos hκ ht0 ht1) hbij

private lemma outer_bounds_lt {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    4 * κ / (Real.pi * mkBeta t) < 4 * κ / Real.pi := by
  have hβ1 := one_lt_mkBeta ht0 ht1
  rw [div_lt_div_iff₀ (mul_pos Real.pi_pos (by linarith)) Real.pi_pos]
  nlinarith [mul_pos hκ Real.pi_pos]

private lemma tendsto_mkVVOuter_pos_of_filter {κ t x₀ v₀ : ℝ} (hκ : 0 < κ) (ht0 : 0 < t)
    (ht1 : t < 1) {F : Filter ℝ}
    (hx₀ : -x₀ ∈ Set.Icc (-(4 * κ / Real.pi)) (-(4 * κ / (Real.pi * mkBeta t))))
    (hv₀ : v₀ ∈ Set.Icc 0 (2 * κ * Real.sqrt (mkBeta t - 1))) (hval : outerPositionPos κ t v₀ = -x₀)
    (htend : Tendsto (fun y : ℝ ↦ -y) F (𝓝 (-x₀)))
    (hmem : ∀ᶠ y in F, y ∈ Set.Ioo (4 * κ / (Real.pi * mkBeta t)) (4 * κ / Real.pi)) :
    Tendsto (fun x ↦ mkVVOuter κ x t) F (𝓝 (-v₀)) := by
  have hw : Tendsto (fun y : ℝ ↦ -y) F
      (𝓝[Set.Icc (-(4 * κ / Real.pi)) (-(4 * κ / (Real.pi * mkBeta t)))] (-x₀)) :=
    tendsto_nhdsWithin_iff.mpr ⟨htend, by
      filter_upwards [hmem] with y hy; exact ⟨by linarith [hy.2], by linarith [hy.1]⟩⟩
  have hc := (((continuousOn_outerPositionPos_inv hκ ht0 ht1 (-x₀) hx₀).tendsto).comp hw).neg
  have hinv := (bijOn_outerPositionPos hκ ht0 ht1).injOn.leftInvOn_invFunOn hv₀
  rw [hval] at hinv; rw [hinv] at hc
  refine hc.congr' (by
    filter_upwards [hmem] with y hy
    have := one_lt_mkBeta ht0 ht1; have hy_pos : 0 < y := lt_trans (by positivity) hy.1
    dsimp only [Function.comp_def]
    rw [mkVVOuter_apply, ite_eq_right_iff.mpr fun h ↦ absurd hy_pos h.not_gt])

/-- Boundary matching at `x → (4κ / (π β(t)))⁺`:
`mkVVOuter κ x t → -2κ √(β(t) - 1) = mkVVInner (4κ / (π β(t))) t`. -/
theorem tendsto_mkVVOuter_inner_pos {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun x ↦ mkVVOuter κ x t) (𝓝[>] (4 * κ / (Real.pi * mkBeta t)))
      (𝓝 (mkVVInner (4 * κ / (Real.pi * mkBeta t)) t)) ∧
    mkVVInner (4 * κ / (Real.pi * mkBeta t)) t = -(2 * κ * Real.sqrt (mkBeta t - 1)) := by
  have hβ1 := one_lt_mkBeta ht0 ht1; have hlt := outer_bounds_lt hκ ht0 ht1
  have hinner_eq : mkVVInner (4 * κ / (Real.pi * mkBeta t)) t =
      -(2 * κ * Real.sqrt (mkBeta t - 1)) := by
    rw [mkVVInner_apply]; field_simp [Real.pi_ne_zero, (by linarith : mkBeta t ≠ 0)]; ring
  refine ⟨hinner_eq ▸ tendsto_mkVVOuter_pos_of_filter hκ ht0 ht1 ⟨by linarith, le_rfl⟩
    ⟨by positivity, le_rfl⟩ (outerPositionPos_vmax hκ ht0.le ht1)
    (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) (Ioo_mem_nhdsGT hlt),
    hinner_eq⟩

/-- Boundary matching at `x → (-4κ / (π β(t)))⁻`:
`mkVVOuter κ x t → 2κ √(β(t) - 1) = mkVVInner (-4κ / (π β(t))) t`. -/
theorem tendsto_mkVVOuter_inner_neg {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun x ↦ mkVVOuter κ x t) (𝓝[<] (-(4 * κ / (Real.pi * mkBeta t))))
      (𝓝 (mkVVInner (-(4 * κ / (Real.pi * mkBeta t))) t)) ∧
    mkVVInner (-(4 * κ / (Real.pi * mkBeta t))) t = 2 * κ * Real.sqrt (mkBeta t - 1) := by
  have hpos := tendsto_mkVVOuter_inner_pos hκ ht0 ht1
  have hinner_eq : mkVVInner (-(4 * κ / (Real.pi * mkBeta t))) t =
      2 * κ * Real.sqrt (mkBeta t - 1) := by
    rw [mkVVInner_apply]
    field_simp [Real.pi_ne_zero, (by linarith [one_lt_mkBeta ht0 ht1] : mkBeta t ≠ 0)]; ring
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[<] (-(4 * κ / (Real.pi * mkBeta t))))
      (𝓝[>] (4 * κ / (Real.pi * mkBeta t))) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [neg_neg] using
        (continuous_neg.tendsto (-(4 * κ / (Real.pi * mkBeta t)))).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with x hx
         exact Set.mem_Ioi.mpr (by linarith [hx.out])⟩
  have htend := (hpos.1.comp hneg).neg; rw [hpos.2, neg_neg] at htend
  refine ⟨hinner_eq ▸ htend.congr' (by
    filter_upwards [self_mem_nhdsWithin] with x hx
    have h4 : 0 < 4 * κ / (Real.pi * mkBeta t) := by have := one_lt_mkBeta ht0 ht1; positivity
    dsimp only [Function.comp_def]; rw [mkVVOuter_neg_x (by linarith [Set.mem_Iio.mp hx])]; ring),
    hinner_eq⟩

/-- Boundary matching at `x → (4κ / π)⁻`: `mkVVOuter κ x t → 0`. -/
theorem tendsto_mkVVOuter_outer_pos {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun x ↦ mkVVOuter κ x t) (𝓝[<] (4 * κ / Real.pi)) (𝓝 0) :=
  (neg_zero (G := ℝ)) ▸ tendsto_mkVVOuter_pos_of_filter hκ ht0 ht1
    ⟨le_rfl, by linarith [outer_bounds_lt hκ ht0 ht1]⟩ ⟨le_rfl, by positivity⟩
    (outerPositionPos_zero κ t) (continuous_neg.continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (Ioo_mem_nhdsLT (outer_bounds_lt hκ ht0 ht1))

/-- Boundary matching at `x → (-4κ / π)⁺`: `mkVVOuter κ x t → 0`. -/
theorem tendsto_mkVVOuter_outer_neg {κ t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1) :
    Tendsto (fun x ↦ mkVVOuter κ x t) (𝓝[>] (-(4 * κ / Real.pi))) (𝓝 0) := by
  have hneg : Tendsto (fun x : ℝ ↦ -x) (𝓝[>] (-(4 * κ / Real.pi)))
      (𝓝[<] (4 * κ / Real.pi)) :=
    tendsto_nhdsWithin_iff.mpr ⟨by
      simpa only [neg_neg] using
        (continuous_neg.tendsto (-(4 * κ / Real.pi))).mono_left nhdsWithin_le_nhds,
      by filter_upwards [self_mem_nhdsWithin] with x hx
         exact Set.mem_Iio.mpr (by linarith [hx.out])⟩
  have htend := ((tendsto_mkVVOuter_outer_pos hκ ht0 ht1).comp hneg).neg; rw [neg_zero] at htend
  exact htend.congr' (by
    filter_upwards [Ioo_mem_nhdsGT (neg_lt_zero.mpr (by positivity))] with x hx
    dsimp only [Function.comp_def]; rw [mkVVOuter_neg_x hx.2.ne]; ring)

private lemma mkVVOuter_hasDerivAt_space_neg {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx1 : -(4 * κ / Real.pi) < x) (hx2 : x < -(4 * κ / (Real.pi * mkBeta t))) :
    HasDerivAt (fun y ↦ mkVVOuter κ y t)
      ((t - mkVTimeOfBeta (1 + (mkVVOuter κ x t / (2 * κ)) ^ 2))⁻¹) x := by
  have hβ1 := one_lt_mkBeta ht0 ht1; have h4 : 0 < 4 * κ / (Real.pi * mkBeta t) := by positivity
  obtain ⟨_, hv_pos, hv_lt⟩ := outerPosition_mkVVOuter_neg hκ ht0 ht1 hx1 hx2
  have hτ_lt := outerPosition_deriv_pos_lt hκ ht0 ht1 (by rw [abs_of_pos hv_pos]; exact hv_lt)
  have hcont : ContinuousAt (fun y ↦ mkVVOuter κ y t) x :=
    ((continuousOn_outerPositionPos_inv hκ ht0 ht1).continuousAt
      (Filter.mem_of_superset (Ioo_mem_nhds hx1 hx2) Set.Ioo_subset_Icc_self)).congr (by
        filter_upwards [Iio_mem_nhds (by linarith : x < 0)] with y hy
        rw [mkVVOuter_apply, ite_eq_left_iff.mpr fun h ↦ absurd (Set.mem_Iio.mp hy) h])
  exact (hasDerivAt_outerPosition hκ hv_pos.ne').of_local_left_inverse hcont (by linarith)
    (by filter_upwards [Ioo_mem_nhds hx1 hx2] with y hy
        exact (outerPosition_mkVVOuter_neg hκ ht0 ht1 hy.1 hy.2).1)

private lemma continuousAt_neg_innerBound {κ t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    ContinuousAt (fun s ↦ -(4 * κ / (Real.pi * mkBeta s))) t :=
  (continuousAt_const.div (continuousAt_const.mul (continuousAt_mkBeta ht0 ht1))
    (mul_ne_zero Real.pi_ne_zero (by linarith [one_lt_mkBeta ht0 ht1]))).neg

private lemma mkVVOuter_continuousAt_time_neg {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx1 : -(4 * κ / Real.pi) < x) (hx2 : x < -(4 * κ / (Real.pi * mkBeta t))) :
    ContinuousAt (fun s ↦ mkVVOuter κ x s) t := by
  obtain ⟨hsol, hv0_pos, hv0_lt⟩ := outerPosition_mkVVOuter_neg hκ ht0 ht1 hx1 hx2
  set v₀ := mkVVOuter κ x t; have hβc := continuousAt_mkBeta ht0 ht1
  have hmono := strictMonoOn_outerPositionPos hκ ht0 ht1
  rw [Metric.continuousAt_iff]; intro ε hε
  set δv := min (ε / 2) (min (v₀ / 2) ((2 * κ * Real.sqrt (mkBeta t - 1) - v₀) / 2))
  have hδv : 0 < δv := lt_min (by positivity) (lt_min (by positivity) (by linarith))
  have hδ1 : δv ≤ v₀ / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hδ2 : δv ≤ (2 * κ * Real.sqrt (mkBeta t - 1) - v₀) / 2 :=
    (min_le_right _ _).trans (min_le_right _ _)
  have hsolp : outerPositionPos κ t v₀ = x := by rwa [← outerPosition_eq_pos hv0_pos.le]
  have hc (v : ℝ) : ContinuousAt (fun s ↦ outerPositionPos κ s v) t := by
    rw [outerPositionPos_def]; fun_prop
  have hev : ∀ᶠ s in 𝓝 t, s ∈ Set.Ioo 0 1 ∧ x < -(4 * κ / (Real.pi * mkBeta s)) ∧
      outerPositionPos κ s (v₀ - δv) < x ∧ x < outerPositionPos κ s (v₀ + δv) ∧
      v₀ + δv < 2 * κ * Real.sqrt (mkBeta s - 1) := by
    have hL : outerPositionPos κ t (v₀ - δv) < x :=
      hsolp ▸ hmono ⟨by linarith, by linarith⟩ ⟨hv0_pos.le, hv0_lt.le⟩ (by linarith)
    have hR : x < outerPositionPos κ t (v₀ + δv) :=
      hsolp ▸ hmono ⟨hv0_pos.le, hv0_lt.le⟩ ⟨by linarith, by linarith⟩ (by linarith)
    have hV : v₀ + δv < 2 * κ * Real.sqrt (mkBeta t - 1) := by linarith
    filter_upwards [Ioo_mem_nhds ht0 ht1,
      (continuousAt_neg_innerBound ht0 ht1).eventually (Ioi_mem_nhds hx2),
      (hc (v₀ - δv)).eventually (Iio_mem_nhds hL), (hc (v₀ + δv)).eventually (Ioi_mem_nhds hR),
      (continuousAt_const.mul (hβc.sub continuousAt_const).sqrt).eventually (Ioi_mem_nhds hV)]
      with s a b c d e
    exact ⟨a, b, c, d, e⟩
  rcases Metric.eventually_nhds_iff.mp hev with ⟨δ, hδ, hball⟩
  refine ⟨δ, hδ, fun {s} hs ↦ ?_⟩; rcases hball hs with ⟨hsI, hs_lo, hsL, hsR, hsV⟩
  obtain ⟨hs_sol, hvs_pos, hvs_lt⟩ := outerPosition_mkVVOuter_neg hκ hsI.1 hsI.2 hx1 hs_lo
  have hms := strictMonoOn_outerPositionPos hκ hsI.1 hsI.2
  have hps : outerPositionPos κ s (mkVVOuter κ x s) = x := by
    rwa [← outerPosition_eq_pos hvs_pos.le]
  have h1 := (hms.lt_iff_lt (a := v₀ - δv) (b := mkVVOuter κ x s) ⟨by linarith, by linarith⟩
    ⟨hvs_pos.le, hvs_lt.le⟩).mp (by linarith)
  have h2 := (hms.lt_iff_lt (a := mkVVOuter κ x s) (b := v₀ + δv) ⟨hvs_pos.le, hvs_lt.le⟩
    ⟨by linarith, by linarith⟩).mp (by linarith)
  have := min_le_left (ε / 2) (min (v₀ / 2) ((2 * κ * Real.sqrt (mkBeta t - 1) - v₀) / 2))
  rw [Real.dist_eq, abs_lt]; exact ⟨by linarith, by linarith⟩

private lemma mkVVOuter_hasDerivAt_time_neg {κ x t : ℝ} (hκ : 0 < κ) (ht0 : 0 < t) (ht1 : t < 1)
    (hx1 : -(4 * κ / Real.pi) < x) (hx2 : x < -(4 * κ / (Real.pi * mkBeta t))) :
    HasDerivAt (fun s ↦ mkVVOuter κ x s)
      (-mkVVOuter κ x t / (t - mkVTimeOfBeta (1 + (mkVVOuter κ x t / (2 * κ)) ^ 2))) t := by
  obtain ⟨hsol, hv_pos, hv_lt⟩ := outerPosition_mkVVOuter_neg hκ ht0 ht1 hx1 hx2
  let v₀ := mkVVOuter κ x t; set τ := mkVTimeOfBeta (1 + (v₀ / (2 * κ)) ^ 2)
  have hτ_lt := outerPosition_deriv_pos_lt hκ ht0 ht1 (by rw [abs_of_pos hv_pos]; exact hv_lt)
  let g : ℝ → ℝ := fun v ↦ (x + (v * t - outerPosition κ t v)) / v
  have hg_deriv : HasDerivAt g ((τ - t) / v₀) v₀ := by
    have hF : HasDerivAt (fun v ↦ v * t - outerPosition κ t v) τ v₀ :=
      (((hasDerivAt_id v₀).mul_const t).sub (hasDerivAt_outerPosition hκ hv_pos.ne')).congr_deriv
        (by dsimp [τ]; ring)
    refine ((((hasDerivAt_const v₀ x).add hF).congr_deriv (zero_add _)).div
      (hasDerivAt_id v₀) hv_pos.ne').congr_deriv ?_
    simp only [id_eq, mul_one, Pi.add_apply]
    rw [show x + (v₀ * t - outerPosition κ t v₀) = v₀ * t by linarith]; field_simp [hv_pos.ne']
  have hg_inv : ∀ᶠ s in 𝓝 t, g (mkVVOuter κ x s) = s := by
    filter_upwards [Ioo_mem_nhds ht0 ht1,
      (continuousAt_neg_innerBound ht0 ht1).eventually (Ioi_mem_nhds hx2)] with s hsI hs_lo
    obtain ⟨hs_sol, hvs_pos, _⟩ := outerPosition_mkVVOuter_neg hκ hsI.1 hsI.2 hx1 hs_lo
    have hdiff : outerPosition κ t (mkVVOuter κ x s) - outerPosition κ s (mkVVOuter κ x s) =
        mkVVOuter κ x s * (t - s) := by simp only [outerPosition_apply]; ring
    dsimp [g]; rw [show x + (mkVVOuter κ x s * t - outerPosition κ t (mkVVOuter κ x s)) =
      mkVVOuter κ x s * s by linarith]; field_simp [hvs_pos.ne']
  refine (hg_deriv.of_local_left_inverse (mkVVOuter_continuousAt_time_neg hκ ht0 ht1 hx1 hx2)
    (div_ne_zero (by linarith) hv_pos.ne') hg_inv).congr_deriv ?_
  change ((τ - t) / v₀)⁻¹ = -v₀ / (t - τ)
  rw [inv_div, div_eq_div_iff (by linarith) (by linarith)]; ring

/-- On any open space-time rectangle `Ω × I` inside the outer rarefaction region
`4κ / (π β(t)) < |x| < 4κ / π` with `I ⊆ (0, 1)`, `(0, mkVVOuter κ)` satisfies
`IsInviscidHydroSolutionOn` (inviscid Burgers equation `∂_t v + v ∂_x v = 0`, Eq. `6.4`). -/
theorem mkV_outer_solves_burgers {κ : ℝ} (hκ : 0 < κ) {Ω I : Set ℝ}
    (hI_sub : I ⊆ Set.Ioo 0 1)
    (h_outer : ∀ x ∈ Ω, ∀ t ∈ I,
      4 * κ / (Real.pi * mkBeta t) < |x| ∧ |x| < 4 * κ / Real.pi) :
    IsInviscidHydroSolutionOn (fun _ _ ↦ 0) (mkVVOuter κ) Ω I := by
  rw [isInviscidHydroSolutionOn_def]; intro x hx t ht
  have htI := hI_sub ht; have hxy := h_outer x hx t ht
  have h4 : 0 < 4 * κ / (Real.pi * mkBeta t) := by have := one_lt_mkBeta htI.1 htI.2; positivity
  have hx0 : x ≠ 0 := fun h0 ↦ by subst h0; simp only [abs_zero] at hxy; linarith
  have hsol := outerPosition_mkVVOuter hκ htI.1 htI.2 hxy.1 hxy.2
  have ⟨hvx, hvt⟩ : HasDerivAt (fun y ↦ mkVVOuter κ y t)
      ((t - mkVTimeOfBeta (1 + (mkVVOuter κ x t / (2 * κ)) ^ 2))⁻¹) x ∧
      HasDerivAt (fun s ↦ mkVVOuter κ x s)
        (-mkVVOuter κ x t / (t - mkVTimeOfBeta (1 + (mkVVOuter κ x t / (2 * κ)) ^ 2))) t := by
    rcases lt_or_gt_of_ne hx0 with hx_neg | hx_pos
    · rw [abs_of_neg hx_neg] at hxy
      exact ⟨mkVVOuter_hasDerivAt_space_neg hκ htI.1 htI.2 (by linarith) (by linarith),
        mkVVOuter_hasDerivAt_time_neg hκ htI.1 htI.2 (by linarith) (by linarith)⟩
    · rw [abs_of_pos hx_pos] at hxy
      have hsq : (-mkVVOuter κ x t / (2 * κ)) ^ 2 = (mkVVOuter κ x t / (2 * κ)) ^ 2 := by ring
      refine ⟨(((mkVVOuter_hasDerivAt_space_neg hκ htI.1 htI.2 (x := -x) (by linarith)
          (by linarith)).comp x (hasDerivAt_id x).neg).neg).congr_of_eventuallyEq (by
            filter_upwards [Ioi_mem_nhds hx_pos] with y hy
            dsimp only [Function.comp_def, Pi.neg_apply, id_eq]
            rw [mkVVOuter_neg_x hy.ne']; ring) |>.congr_deriv (by
              rw [mkVVOuter_neg_x hx_pos.ne', hsq]; ring),
        ((mkVVOuter_hasDerivAt_time_neg hκ htI.1 htI.2 (x := -x) (by linarith)
          (by linarith)).neg).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ by
            dsimp only [Pi.neg_apply]; rw [mkVVOuter_neg_x hx_pos.ne']; ring)
          |>.congr_deriv (by rw [mkVVOuter_neg_x hx_pos.ne', hsq]; ring)⟩
  refine ⟨differentiableAt_const _, differentiableAt_const _,
    hvx.differentiableAt, hvt.differentiableAt, by simp, ?_⟩
  rw [hvt.deriv, hvx.deriv, deriv_const']
  have hvd : |mkVVOuter κ x t| < 2 * κ * Real.sqrt (mkBeta t - 1) := by
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · rw [abs_of_pos (hsol.2.1 hlt).1]; exact (hsol.2.1 hlt).2
    · rw [abs_of_neg (hsol.2.2 hgt).2]; linarith [(hsol.2.2 hgt).1]
  have hτ_lt := outerPosition_deriv_pos_lt hκ htI.1 htI.2 hvd
  field_simp [(by linarith : t - mkVTimeOfBeta (1 + (mkVVOuter κ x t / (2 * κ)) ^ 2) ≠ 0)]; ring

/-- Non-vacuity witness for the outer rarefaction Burgers solution: for any `κ > 0`, at
`t₀ = mkVTimeOfBeta 2`, `(5κ / (2π), 7κ / (2π)) × (mkVTimeOfBeta 2, 1)` lies strictly inside
the outer region `4κ / (π β(t)) < x < 4κ / π`. -/
theorem mkV_outer_nonvacuity_witness {κ : ℝ} (hκ : 0 < κ) :
    IsInviscidHydroSolutionOn (fun _ _ ↦ 0) (mkVVOuter κ)
      (Set.Ioo (5 * κ / (2 * Real.pi)) (7 * κ / (2 * Real.pi)))
      (Set.Ioo (mkVTimeOfBeta 2) 1) := by
  have ht2_mem := mkVTimeOfBeta_bijOn.mapsTo (Set.mem_Ici.mpr (show (1 : ℝ) ≤ 2 by norm_num))
  have hsub : Set.Ioo (mkVTimeOfBeta 2) 1 ⊆ Set.Ioo 0 1 :=
    fun _ ht ↦ ⟨lt_of_le_of_lt ht2_mem.1 ht.1, ht.2⟩
  refine mkV_outer_solves_burgers hκ hsub fun x hx t ht ↦ ?_
  have htI := hsub ht; have hpi := Real.pi_pos
  have hβ_gt : 2 < mkBeta t := mkBeta_two ▸ strictMonoOn_mkBeta ht2_mem ⟨htI.1.le, htI.2⟩ ht.1
  rw [abs_of_pos (lt_trans (by positivity) hx.1)]
  exact ⟨(by rw [div_lt_div_iff₀ (mul_pos hpi (by linarith)) (by positivity)];
              nlinarith [mul_pos hκ hpi] :
      4 * κ / (Real.pi * mkBeta t) < 5 * κ / (2 * Real.pi)).trans hx.1,
    hx.2.trans (by rw [div_lt_div_iff₀ (by positivity) hpi]; nlinarith [mul_pos hκ hpi])⟩

/-- In the far-outer region `|x| > 4κ / π`, both `mkVRho κ x t = 0` and `mkVVelocity κ x t = 0`,
solving `IsInviscidHydroSolutionOn` trivially (Eqs. `6.3`–`6.4`). -/
theorem mkV_far_outer_solves_inviscid {κ : ℝ} (hκ : 0 < κ) {Ω I : Set ℝ}
    (hI_open : IsOpen I) (hΩ_open : IsOpen Ω) (hI_sub : I ⊆ Set.Ioo 0 1)
    (h_far : ∀ x ∈ Ω, ∀ t ∈ I, 4 * κ / Real.pi < |x|) :
    IsInviscidHydroSolutionOn (fun _ _ ↦ 0) (fun _ _ ↦ 0) Ω I ∧
      IsInviscidHydroSolutionOn (mkVRho κ) (mkVVelocity κ) Ω I := by
  refine ⟨by rw [isInviscidHydroSolutionOn_def]; exact fun _ _ _ _ ↦ ⟨differentiableAt_const _,
    differentiableAt_const _, differentiableAt_const _, differentiableAt_const _,
    by simp, by simp⟩, ?_⟩
  rw [isInviscidHydroSolutionOn_def]; intro x hx t ht
  have hbd : ∀ s ∈ I, 4 * κ / (Real.pi * mkBeta s) ≤ 4 * κ / Real.pi := fun s hs ↦
    div_le_div_of_nonneg_left (by positivity) Real.pi_pos
      (le_mul_of_one_le_right Real.pi_pos.le (mkBeta_spec (hI_sub hs).1.le (hI_sub hs).2).1)
  have hzero : ∀ y ∈ Ω, ∀ s ∈ I, mkVRho κ y s = 0 ∧ mkVVelocity κ y s = 0 := fun y hy s hs ↦ by
    have hf := h_far y hy s hs
    exact ⟨mkVRho_outer ((hbd s hs).trans hf.le), mkVVelocity_apply _ _ _ ▸
      (ite_eq_right_iff.mpr fun h ↦ by linarith [(hbd s hs).trans_lt hf]).trans
        (ite_eq_right_iff.mpr fun h ↦ by linarith)⟩
  have d0 := fun {p : ℝ} {f : ℝ → ℝ} (hf : f =ᶠ[𝓝 p] fun _ ↦ 0) ↦
    (hasDerivAt_const p (0 : ℝ)).congr_of_eventuallyEq hf
  have hρx := d0 (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ (hzero y hy t ht).1)
  have hρt := d0 (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ (hzero x hx s hs).1)
  have hvx := d0 (Filter.eventually_of_mem (hΩ_open.mem_nhds hx) fun y hy ↦ (hzero y hy t ht).2)
  have hvt := d0 (Filter.eventually_of_mem (hI_open.mem_nhds ht) fun s hs ↦ (hzero x hx s hs).2)
  exact ⟨hρx.differentiableAt, hρt.differentiableAt, hvx.differentiableAt, hvt.differentiableAt,
    by rw [hρt.deriv, deriv_fun_mul hρx.differentiableAt hvx.differentiableAt, hρx.deriv, hvx.deriv,
      (hzero x hx t ht).1, (hzero x hx t ht).2]; ring,
    by rw [hvt.deriv, hvx.deriv, hρx.deriv]; ring⟩

end OuterRarefaction

end Papers.arxiv_2307_09030
