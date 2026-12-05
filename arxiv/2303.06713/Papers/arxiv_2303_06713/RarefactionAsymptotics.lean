module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christos Sourdis, "Uniqueness for the
   Dafermos regularization viscous wave fan profiles for Riemann solutions of scalar hyperbolic
   conservation laws", arXiv:2303.06713, https://arxiv.org/abs/2303.06713. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_06713/README.md.
-/

public import Papers.arxiv_2303_06713.Basic
public import Papers.arxiv_2303_06713.Existence
public import Papers.arxiv_2303_06713.UnboundedBurgers

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dafermos Regularization: Rarefaction Wave Asymptotics for Burgers Equation

This module formalizes Proposition 2 (`procorner`) of arXiv:2303.06713 and its rarefaction-wave
convergence consequence (`main.tex`, line 155): the odd reflection symmetry of rarefaction Burgers
Dafermos profiles (`uL < uR`), the boundary-layer approximation `√ε U((ξ - uL) / √ε) + uL` on
`(-∞, (uL + uR) / 2]` proved via the sliding method, the sharp exponential remainder
`√ε O(exp(-(uR - uL) / (2 √ε)))` (along with the `uR - uL ≥ 2` specialization and a counterexample
refuting the unscaled `exp(-1 / √ε)` asymptotic bound when `0 < uR - uL < 2`), uniform `O(√ε)`
convergence to the inviscid rarefaction wave profile, and non-vacuity witnesses for
`SatisfiesViscousWaveFanCriterion` and `IsDafermosProfileOn`.

## Main declarations

* `Papers.arxiv_2303_06713.burgers_profile_symm`,
  `Papers.arxiv_2303_06713.burgers_profile_midpoint`: reflection symmetry
  `u(uL + uR - ξ) + u(ξ) = uL + uR` and midpoint value `u((uL + uR) / 2) = (uL + uR) / 2`.
* `Papers.arxiv_2303_06713.burgersRarefactionApprox`: rescaled boundary-layer profile
  `√ε * burgersUnitWave ((ξ - uL) / √ε) + uL`.
* `Papers.arxiv_2303_06713.burgers_rarefaction_asymptotics`: sharp uniform asymptotic expansion
  on `(-∞, (uL + uR) / 2]` with remainder `O(√ε * exp(-(uR - uL) / (2 * √ε)))`.
* `Papers.arxiv_2303_06713.burgers_rarefaction_asymptotics_of_two_le_sub`: corollary with the
  unscaled exponent `exp(-1 / √ε)` when `uL + 2 ≤ uR`.
* `Papers.arxiv_2303_06713.burgers_rarefaction_unscaled_remainder_counterexample`,
  `Papers.arxiv_2303_06713.not_burgers_rarefaction_unscaled_remainder`: `ε → 0⁺` counterexample
  and direct negation showing that the unscaled `O(√ε exp(-1 / √ε))` remainder bound fails for
  `uL = 0, uR = 1`.
* `Papers.arxiv_2303_06713.burgersRarefactionWave`,
  `Papers.arxiv_2303_06713.burgers_rarefaction_uniform_convergence`,
  `Papers.arxiv_2303_06713.satisfiesViscousWaveFanCriterion_burgersRarefactionWave`: inviscid
  Burgers rarefaction wave profile, uniform `O(√ε)` convergence on `ℝ`, and verification of the
  viscous wave fan profile criterion.
* `Papers.arxiv_2303_06713.exists_isDafermosProfileOn_burgers_lt`,
  `Papers.arxiv_2303_06713.exists_isDafermosProfileOn_neg_burgers_gt`: non-vacuity witnesses for
  `IsDafermosProfileOn` in the convex (`uL < uR`) and concave (`uR < uL`) regimes.

## Source correspondence

* `main.tex`: Proposition `\ref{procorner}`, identity
  `\eqref{eqsyms}`, rarefaction-wave convergence remark (line 155), Corollary `\ref{cor}`, and
  Remark `\ref{remconvex}`.

## Formalization Notes

* In `main.tex` (Proposition `\ref{procorner}`, lines 143–153),
  the remainder exponent is written as `e^{-1/\sqrt{\varepsilon}}` rather than
  `e^{-(u_R - u_L)/(2\sqrt{\varepsilon})}`; see `burgers_rarefaction_asymptotics`,
  `burgers_rarefaction_unscaled_remainder_counterexample`, and
  `not_burgers_rarefaction_unscaled_remainder`.
-/

public section

namespace Papers.arxiv_2303_06713

open Filter Set
open scoped Topology intervalIntegral

/-! ### Reflection symmetry of Burgers Dafermos profiles -/

private theorem contDiff_reflect_sub {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (c : ℝ) :
    ContDiff ℝ 2 (fun ξ : ℝ ↦ c - u (c - ξ)) :=
  contDiff_const.sub (hu.comp (contDiff_const.sub contDiff_id))

private theorem deriv_reflect_sub {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (c ξ : ℝ) :
    deriv (fun t : ℝ ↦ c - u (c - t)) ξ = deriv u (c - ξ) := by
  have hd_u : HasDerivAt u (deriv u (c - ξ)) (c - ξ) :=
    (hu.differentiable (by norm_num) (c - ξ)).hasDerivAt
  have hd_in : HasDerivAt (fun t : ℝ ↦ c - t) (-1) ξ := (hasDerivAt_id ξ).const_sub c
  have hd_tot : HasDerivAt (fun t : ℝ ↦ c - u (c - t)) (-(deriv u (c - ξ) * (-1))) ξ :=
    (hd_u.comp ξ hd_in).const_sub c
  simpa using hd_tot.deriv

private theorem iteratedDeriv_two_reflect_sub {u : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (c ξ : ℝ) :
    iteratedDeriv 2 (fun t : ℝ ↦ c - u (c - t)) ξ = -iteratedDeriv 2 u (c - ξ) := by
  have hdu_c1 : ContDiff ℝ 1 (deriv u) := by
    have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) u := hu
    exact (contDiff_succ_iff_deriv.mp h).2.2
  have hfun : deriv (fun t : ℝ ↦ c - u (c - t)) = fun t : ℝ ↦ deriv u (c - t) :=
    funext (deriv_reflect_sub hu c)
  have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u (c - ξ)) (c - ξ) := by
    have h1 : iteratedDeriv 2 u (c - ξ) = deriv (deriv u) (c - ξ) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h1]
    exact (hdu_c1.differentiable one_ne_zero (c - ξ)).hasDerivAt
  have hd_in : HasDerivAt (fun t : ℝ ↦ c - t) (-1) ξ := (hasDerivAt_id ξ).const_sub c
  have hcomp : HasDerivAt (fun t : ℝ ↦ deriv u (c - t)) (iteratedDeriv 2 u (c - ξ) * (-1)) ξ :=
    hd_du.comp ξ hd_in
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfun, hcomp.deriv]
  ring

/-- Odd reflection symmetry (`\eqref{eqsyms}`) of any Burgers Dafermos profile `u` for `ε > 0`:
`u (uL + uR - ξ) + u ξ = uL + uR` for all `ξ ∈ ℝ`. -/
theorem burgers_profile_symm {ε uL uR : ℝ} {u : ℝ → ℝ}
    (hε : 0 < ε) (hu : IsBurgersDafermosProfile ε uL uR u) (ξ : ℝ) :
    u (uL + uR - ξ) + u ξ = uL + uR := by
  let v : ℝ → ℝ := fun t ↦ (uL + uR) - u (uL + uR - t)
  have hv_prof : IsBurgersDafermosProfile ε uL uR v := by
    refine ⟨contDiff_reflect_sub hu.1 (uL + uR), fun t ↦ ?_, ?_, ?_⟩
    · rw [iteratedDeriv_two_reflect_sub hu.1 (uL + uR) t, deriv_reflect_sub hu.1 (uL + uR) t]
      have hode := hu.2.1 (uL + uR - t)
      dsimp [v]
      linarith
    · have hsub : Tendsto (fun t : ℝ ↦ uL + uR - t) atBot atTop := by
        simpa [sub_eq_add_neg] using
          (tendsto_const_nhds (x := uL + uR)).add_atTop tendsto_neg_atBot_atTop
      have hlim : Tendsto v atBot (𝓝 (uL + uR - uR)) :=
        tendsto_const_nhds.sub (hu.2.2.2.comp hsub)
      simpa [add_sub_cancel_right] using hlim
    · have hsub : Tendsto (fun t : ℝ ↦ uL + uR - t) atTop atBot := by
        simpa [sub_eq_add_neg] using
          (tendsto_const_nhds (x := uL + uR)).add_atBot tendsto_neg_atTop_atBot
      have hlim : Tendsto v atTop (𝓝 (uL + uR - uL)) :=
        tendsto_const_nhds.sub (hu.2.2.1.comp hsub)
      simpa [add_sub_cancel_left] using hlim
  have hf : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  have heq : v = u := eq_of_isDafermosProfile hf hε
    ((isBurgersDafermosProfile_iff ε uL uR v).mp hv_prof)
    ((isBurgersDafermosProfile_iff ε uL uR u).mp hu)
  have hξ : v ξ = u ξ := congrFun heq ξ
  dsimp [v] at hξ
  linarith

/-- At the midpoint `ξ = (uL + uR) / 2`, every Burgers Dafermos profile (`ε > 0`) takes the
value `(uL + uR) / 2`. -/
theorem burgers_profile_midpoint {ε uL uR : ℝ} {u : ℝ → ℝ}
    (hε : 0 < ε) (hu : IsBurgersDafermosProfile ε uL uR u) :
    u ((uL + uR) / 2) = (uL + uR) / 2 := by
  have h := burgers_profile_symm hε hu ((uL + uR) / 2)
  have hmid : uL + uR - (uL + uR) / 2 = (uL + uR) / 2 := by ring
  rw [hmid] at h
  linarith

/-! ### Rescaled boundary-layer profile `burgersRarefactionApprox` -/

/-- The rescaled boundary-layer rarefaction approximation
`v_ε(ξ) = √ε * U((ξ - uL) / √ε) + uL` built from `burgersUnitWave`. -/
@[expose] noncomputable def burgersRarefactionApprox (ε uL ξ : ℝ) : ℝ :=
  Real.sqrt ε * burgersUnitWave ((ξ - uL) / Real.sqrt ε) + uL

theorem burgersRarefactionApprox_def (ε uL ξ : ℝ) :
    burgersRarefactionApprox ε uL ξ =
      Real.sqrt ε * burgersUnitWave ((ξ - uL) / Real.sqrt ε) + uL :=
  rfl

theorem contDiff_burgersRarefactionApprox (ε uL : ℝ) :
    ContDiff ℝ 2 (burgersRarefactionApprox ε uL) := by
  have hlin : ContDiff ℝ 2 (fun ξ : ℝ ↦ (ξ - uL) / Real.sqrt ε) :=
    (contDiff_id.sub contDiff_const).div_const _
  exact (contDiff_const.mul (contDiff_burgersUnitWave.comp hlin)).add contDiff_const

theorem deriv_burgersRarefactionApprox {ε : ℝ} (hε : 0 < ε) (uL ξ : ℝ) :
    deriv (burgersRarefactionApprox ε uL) ξ =
      deriv burgersUnitWave ((ξ - uL) / Real.sqrt ε) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hU : HasDerivAt burgersUnitWave (deriv burgersUnitWave ((ξ - uL) / Real.sqrt ε))
      ((ξ - uL) / Real.sqrt ε) :=
    (contDiff_burgersUnitWave.differentiable (by norm_num) _).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - uL) / Real.sqrt ε) (Real.sqrt ε)⁻¹ ξ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id ξ).sub_const uL).div_const (Real.sqrt ε)
  have htot : HasDerivAt (burgersRarefactionApprox ε uL)
      (Real.sqrt ε * (deriv burgersUnitWave ((ξ - uL) / Real.sqrt ε) * (Real.sqrt ε)⁻¹)) ξ :=
    ((hU.comp ξ hlin).const_mul (Real.sqrt ε)).add_const uL
  rw [htot.deriv]
  field_simp [hs.ne']

theorem iteratedDeriv_two_burgersRarefactionApprox {ε : ℝ} (hε : 0 < ε) (uL ξ : ℝ) :
    iteratedDeriv 2 (burgersRarefactionApprox ε uL) ξ =
      (Real.sqrt ε)⁻¹ * iteratedDeriv 2 burgersUnitWave ((ξ - uL) / Real.sqrt ε) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hdU_c1 : ContDiff ℝ 1 (deriv burgersUnitWave) := by
    have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) burgersUnitWave := contDiff_burgersUnitWave
    exact (contDiff_succ_iff_deriv.mp h).2.2
  have hfun : deriv (burgersRarefactionApprox ε uL) =
      fun t : ℝ ↦ deriv burgersUnitWave ((t - uL) / Real.sqrt ε) :=
    funext (deriv_burgersRarefactionApprox hε uL)
  have hd2U : HasDerivAt (deriv burgersUnitWave)
      (iteratedDeriv 2 burgersUnitWave ((ξ - uL) / Real.sqrt ε))
      ((ξ - uL) / Real.sqrt ε) := by
    have h1 : iteratedDeriv 2 burgersUnitWave ((ξ - uL) / Real.sqrt ε) =
        deriv (deriv burgersUnitWave) ((ξ - uL) / Real.sqrt ε) := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h1]
    exact (hdU_c1.differentiable one_ne_zero _).hasDerivAt
  have hlin : HasDerivAt (fun t : ℝ ↦ (t - uL) / Real.sqrt ε) (Real.sqrt ε)⁻¹ ξ := by
    simpa [div_eq_mul_inv] using ((hasDerivAt_id ξ).sub_const uL).div_const (Real.sqrt ε)
  have hcomp : HasDerivAt (fun t : ℝ ↦ deriv burgersUnitWave ((t - uL) / Real.sqrt ε))
      (iteratedDeriv 2 burgersUnitWave ((ξ - uL) / Real.sqrt ε) * (Real.sqrt ε)⁻¹) ξ := by
    simpa [Function.comp_def] using hd2U.comp ξ hlin
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfun, hcomp.deriv,
    mul_comm]

theorem burgersRarefactionApprox_ode {ε : ℝ} (hε : 0 < ε) (uL ξ : ℝ) :
    ε * iteratedDeriv 2 (burgersRarefactionApprox ε uL) ξ =
      (burgersRarefactionApprox ε uL ξ - ξ) * deriv (burgersRarefactionApprox ε uL) ξ := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  rw [iteratedDeriv_two_burgersRarefactionApprox hε uL ξ,
    deriv_burgersRarefactionApprox hε uL ξ, burgersUnitWave_ode, burgersRarefactionApprox_def]
  have hsq : Real.sqrt ε * Real.sqrt ε = ε := Real.mul_self_sqrt hε.le
  have hsub : Real.sqrt ε * burgersUnitWave ((ξ - uL) / Real.sqrt ε) + uL - ξ =
      Real.sqrt ε * (burgersUnitWave ((ξ - uL) / Real.sqrt ε) - (ξ - uL) / Real.sqrt ε) := by
    field_simp [hs.ne']
    ring
  rw [hsub]
  calc
    ε * ((Real.sqrt ε)⁻¹ *
        ((burgersUnitWave ((ξ - uL) / Real.sqrt ε) - (ξ - uL) / Real.sqrt ε) *
          deriv burgersUnitWave ((ξ - uL) / Real.sqrt ε)))
        = (Real.sqrt ε * Real.sqrt ε) * ((Real.sqrt ε)⁻¹ *
            ((burgersUnitWave ((ξ - uL) / Real.sqrt ε) - (ξ - uL) / Real.sqrt ε) *
              deriv burgersUnitWave ((ξ - uL) / Real.sqrt ε))) := by rw [hsq]
    _ = Real.sqrt ε * (burgersUnitWave ((ξ - uL) / Real.sqrt ε) - (ξ - uL) / Real.sqrt ε) *
          deriv burgersUnitWave ((ξ - uL) / Real.sqrt ε) := by
        field_simp [hs.ne']

theorem deriv_burgersRarefactionApprox_mem_Ioo {ε : ℝ} (hε : 0 < ε) (uL ξ : ℝ) :
    deriv (burgersRarefactionApprox ε uL) ξ ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [deriv_burgersRarefactionApprox hε uL ξ]
  exact deriv_burgersUnitWave_mem_Ioo _

theorem strictMono_burgersRarefactionApprox {ε : ℝ} (hε : 0 < ε) (uL : ℝ) :
    StrictMono (burgersRarefactionApprox ε uL) :=
  strictMono_of_deriv_pos fun ξ ↦ (deriv_burgersRarefactionApprox_mem_Ioo hε uL ξ).1

theorem tendsto_burgersRarefactionApprox_atBot {ε : ℝ} (hε : 0 < ε) (uL : ℝ) :
    Tendsto (burgersRarefactionApprox ε uL) atBot (𝓝 uL) := by
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hlin : Tendsto (fun ξ : ℝ ↦ (ξ - uL) / Real.sqrt ε) atBot atBot :=
    (tendsto_id.atBot_add tendsto_const_nhds).atBot_div_const hs
  have hlim := ((tendsto_burgersUnitWave_atBot.comp hlin).const_mul (Real.sqrt ε)).add_const uL
  rw [mul_zero, zero_add] at hlim
  exact hlim

/-! ### Sliding comparison on `(-∞, (uL + uR) / 2]` -/

private theorem iteratedDeriv_two_nonneg_of_isLocalMin_Iic {ψ : ℝ → ℝ} {ξ₀ : ℝ}
    (hψ : ContDiff ℝ 2 ψ) (hmin : IsLocalMin ψ ξ₀) :
    0 ≤ iteratedDeriv 2 ψ ξ₀ := by
  by_contra hlt
  push Not at hlt
  have hderiv0 : deriv ψ ξ₀ = 0 := hmin.deriv_eq_zero
  have hd2 : HasDerivAt (deriv ψ) (iteratedDeriv 2 ψ ξ₀) ξ₀ := by
    have h1 : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) ψ := hψ
    have h2 : iteratedDeriv 2 ψ ξ₀ = deriv (deriv ψ) ξ₀ := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [h2]
    exact ((contDiff_succ_iff_deriv.mp h1).2.2.differentiable one_ne_zero ξ₀).hasDerivAt
  have hslope : Tendsto (fun x ↦ (deriv ψ x - deriv ψ ξ₀) / (x - ξ₀))
      (nhdsWithin ξ₀ (Set.Iio ξ₀)) (𝓝 (iteratedDeriv 2 ψ ξ₀)) := by
    refine (hd2.tendsto_slope.mono_left (nhdsLT_le_nhdsNE ξ₀)).congr fun x ↦ ?_
    rw [slope_def_field]
  have hev_neg : ∀ᶠ x in nhdsWithin ξ₀ (Set.Iio ξ₀),
      (deriv ψ x - deriv ψ ξ₀) / (x - ξ₀) < 0 :=
    hslope.eventually (gt_mem_nhds hlt)
  obtain ⟨r, hr_pos, hr_mem⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨s, hs_pos, hs_mem⟩ :=
    Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev_neg)
  let δ := min r s / 2
  have hδ_pos : 0 < δ := half_pos (lt_min hr_pos hs_pos)
  have hpos_on : ∀ x ∈ Set.Ico (ξ₀ - δ) ξ₀, 0 < deriv ψ x := by
    intro x hx
    have hlt_s : dist x ξ₀ < s := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]
      have hle_δ : ξ₀ - x ≤ δ := by linarith [hx.1]
      dsimp [δ] at hle_δ
      linarith [min_le_right r s, hs_pos]
    have hq := hs_mem hlt_s hx.2
    rw [hderiv0, sub_zero] at hq
    exact (div_neg_iff.mp hq).elim
      (fun h ↦ h.1) (fun h ↦ absurd (sub_neg.mpr hx.2) h.2.not_gt)
  have hcont_ψ : ContinuousOn ψ (Set.Icc (ξ₀ - δ) ξ₀) := hψ.continuous.continuousOn
  have hdiff_ψ : ∀ x ∈ Set.Ioo (ξ₀ - δ) ξ₀, HasDerivAt ψ (deriv ψ x) x :=
    fun x _ ↦ (hψ.differentiable (by norm_num) x).hasDerivAt
  obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope ψ (deriv ψ) (sub_lt_self ξ₀ hδ_pos)
    hcont_ψ hdiff_ψ
  have hc_pos : 0 < deriv ψ c := hpos_on c ⟨hc.1.le, hc.2⟩
  have hψ_lt : ψ (ξ₀ - δ) < ψ ξ₀ := by
    have hnum : ψ ξ₀ - ψ (ξ₀ - δ) = deriv ψ c * (ξ₀ - (ξ₀ - δ)) := by
      rw [hmv, div_mul_cancel₀ _ (sub_ne_zero.mpr (sub_lt_self ξ₀ hδ_pos).ne')]
    linarith [mul_pos hc_pos (by linarith : 0 < ξ₀ - (ξ₀ - δ))]
  have hmem_ball : dist (ξ₀ - δ) ξ₀ < r := by
    rw [Real.dist_eq, abs_of_neg (by linarith)]
    dsimp [δ]
    linarith [min_le_left r s, hr_pos]
  exact absurd (hr_mem hmem_ball) hψ_lt.not_ge

private theorem pos_on_Iic_of_interior_localMin {ψ : ℝ → ℝ} {m : ℝ}
    (hψ_cont : Continuous ψ)
    (hψ_bot : Tendsto ψ atBot (𝓝 0))
    (hψ_m : 0 < ψ m)
    (hno_min : ∀ ξ₀ < m, IsLocalMin ψ ξ₀ → ¬ ψ ξ₀ ≤ 0) :
    ∀ ξ ≤ m, 0 < ψ ξ := by
  by_contra hnot
  push Not at hnot
  obtain ⟨ξ₁, hξ₁_le, hψ₁⟩ := hnot
  have hξ₁_lt : ξ₁ < m := lt_of_le_of_ne hξ₁_le fun h ↦ by
    rw [h] at hψ₁
    linarith
  rcases eq_or_lt_of_le hψ₁ with hzero | hneg
  · by_cases hneg_ex : ∃ ξ₂ ≤ m, ψ ξ₂ < 0
    · obtain ⟨ξ₂, hξ₂_le, hψ₂⟩ := hneg_ex
      have hhalf : ψ ξ₂ / 2 < 0 := by linarith
      obtain ⟨R, hR⟩ := eventually_atBot.mp (hψ_bot.eventually (lt_mem_nhds hhalf))
      let a := min R ξ₂
      have ham : a ≤ m := le_trans (min_le_right R ξ₂) hξ₂_le
      obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := isCompact_Icc.exists_isMinOn
        (nonempty_Icc.mpr ham) hψ_cont.continuousOn
      have hξ₂_in : ξ₂ ∈ Set.Icc a m := ⟨min_le_right R ξ₂, hξ₂_le⟩
      have hψ₀_neg : ψ ξ₀ < 0 := (hξ₀_min hξ₂_in).trans_lt hψ₂
      have hξ₀_lt : ξ₀ < m := lt_of_le_of_ne hξ₀_mem.2 fun h ↦ by
        rw [h] at hψ₀_neg
        linarith
      have hmin_Iic : IsMinOn ψ (Set.Iic m) ξ₀ := by
        intro x hx
        by_cases hxa : a ≤ x
        · exact hξ₀_min ⟨hxa, hx⟩
        · push Not at hxa
          have hxR : x ≤ R := le_trans hxa.le (min_le_left R ξ₂)
          have h1 := hR x hxR
          have hle₀ : ψ ξ₀ ≤ ψ ξ₂ := hξ₀_min hξ₂_in
          exact hle₀.trans (by linarith)
      exact hno_min ξ₀ hξ₀_lt (hmin_Iic.isLocalMin (Iic_mem_nhds hξ₀_lt)) hψ₀_neg.le
    · push Not at hneg_ex
      have hmin_Iic : IsMinOn ψ (Set.Iic m) ξ₁ := fun x hx ↦ by
        change ψ ξ₁ ≤ ψ x
        rw [hzero]
        exact hneg_ex x hx
      exact hno_min ξ₁ hξ₁_lt (hmin_Iic.isLocalMin (Iic_mem_nhds hξ₁_lt)) hψ₁
  · have hhalf : ψ ξ₁ / 2 < 0 := by linarith
    obtain ⟨R, hR⟩ := eventually_atBot.mp (hψ_bot.eventually (lt_mem_nhds hhalf))
    let a := min R ξ₁
    have ham : a ≤ m := le_trans (min_le_right R ξ₁) hξ₁_le
    obtain ⟨ξ₀, hξ₀_mem, hξ₀_min⟩ := isCompact_Icc.exists_isMinOn
      (nonempty_Icc.mpr ham) hψ_cont.continuousOn
    have hξ₁_in : ξ₁ ∈ Set.Icc a m := ⟨min_le_right R ξ₁, hξ₁_le⟩
    have hψ₀_neg : ψ ξ₀ < 0 := (hξ₀_min hξ₁_in).trans_lt hneg
    have hξ₀_lt : ξ₀ < m := lt_of_le_of_ne hξ₀_mem.2 fun h ↦ by
      rw [h] at hψ₀_neg
      linarith
    have hmin_Iic : IsMinOn ψ (Set.Iic m) ξ₀ := by
      intro x hx
      by_cases hxa : a ≤ x
      · exact hξ₀_min ⟨hxa, hx⟩
      · push Not at hxa
        have hxR : x ≤ R := le_trans hxa.le (min_le_left R ξ₁)
        have h1 := hR x hxR
        have hle₀ : ψ ξ₀ ≤ ψ ξ₁ := hξ₀_min hξ₁_in
        exact hle₀.trans (by linarith)
    exact hno_min ξ₀ hξ₀_lt (hmin_Iic.isLocalMin (Iic_mem_nhds hξ₀_lt)) hψ₀_neg.le

private theorem shift_ode_le_deriv_at_localMin {w u : ℝ → ℝ} {ε lam ξ₀ : ℝ}
    (hε : 0 < ε)
    (hw : ContDiff ℝ 2 w) (hu : ContDiff ℝ 2 u)
    (hsub_ineq : ε * iteratedDeriv 2 w (ξ₀ + lam) - (w (ξ₀ + lam) - ξ₀) * deriv w (ξ₀ + lam) <
      ε * iteratedDeriv 2 u ξ₀ - (u ξ₀ - ξ₀) * deriv u ξ₀)
    (hmin : IsLocalMin (fun ξ ↦ w (ξ + lam) - u ξ) ξ₀) :
    0 < (w (ξ₀ + lam) - u ξ₀) * deriv u ξ₀ := by
  let ψ : ℝ → ℝ := fun ξ ↦ w (ξ + lam) - u ξ
  have hw_shift : ContDiff ℝ 2 (fun ξ ↦ w (ξ + lam)) :=
    hw.comp (contDiff_id.add contDiff_const)
  have hψ_c2 : ContDiff ℝ 2 ψ := hw_shift.sub hu
  have hd1 : deriv ψ ξ₀ = 0 := hmin.deriv_eq_zero
  have hd2 : 0 ≤ iteratedDeriv 2 ψ ξ₀ := iteratedDeriv_two_nonneg_of_isLocalMin_Iic hψ_c2 hmin
  have hd1_eq : deriv w (ξ₀ + lam) = deriv u ξ₀ := by
    have h1 : deriv (fun ξ ↦ w (ξ + lam)) ξ₀ = deriv w (ξ₀ + lam) := by
      rw [deriv_comp_add_const]
    have hd_s : HasDerivAt (fun ξ ↦ w (ξ + lam)) (deriv w (ξ₀ + lam)) ξ₀ := by
      rw [← h1]
      exact (hw_shift.differentiable (by norm_num) ξ₀).hasDerivAt
    have hd_u : HasDerivAt u (deriv u ξ₀) ξ₀ := (hu.differentiable (by norm_num) ξ₀).hasDerivAt
    have hsub : deriv ψ ξ₀ = deriv w (ξ₀ + lam) - deriv u ξ₀ := (hd_s.fun_sub hd_u).deriv
    rw [hd1] at hsub
    linarith
  have hd2_eq : iteratedDeriv 2 ψ ξ₀ = iteratedDeriv 2 w (ξ₀ + lam) - iteratedDeriv 2 u ξ₀ := by
    have h1 : ContDiff ℝ 1 (deriv w) := by
      have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) w := hw
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have h2 : ContDiff ℝ 1 (deriv u) := by
      have h : ContDiff ℝ ((1 : ℕ) + 1 : ℕ) u := hu
      exact (contDiff_succ_iff_deriv.mp h).2.2
    have hfun : deriv ψ = fun ξ ↦ deriv w (ξ + lam) - deriv u ξ := funext fun ξ ↦ by
      have hd_s : HasDerivAt (fun x ↦ w (x + lam)) (deriv w (ξ + lam)) ξ := by
        simpa [Function.comp_def] using (hw.differentiable (by norm_num) (ξ + lam)).hasDerivAt.comp
          ξ ((hasDerivAt_id ξ).add_const lam)
      have hd_u : HasDerivAt u (deriv u ξ) ξ := (hu.differentiable (by norm_num) ξ).hasDerivAt
      exact (hd_s.fun_sub hd_u).deriv
    have hd_ds : HasDerivAt (fun ξ ↦ deriv w (ξ + lam)) (iteratedDeriv 2 w (ξ₀ + lam)) ξ₀ := by
      have hdw2 : HasDerivAt (deriv w) (iteratedDeriv 2 w (ξ₀ + lam)) (ξ₀ + lam) := by
        have hw2 : iteratedDeriv 2 w (ξ₀ + lam) = deriv (deriv w) (ξ₀ + lam) := by
          rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
        rw [hw2]
        exact (h1.differentiable one_ne_zero (ξ₀ + lam)).hasDerivAt
      simpa [Function.comp_def] using hdw2.comp ξ₀ ((hasDerivAt_id ξ₀).add_const lam)
    have hd_du : HasDerivAt (deriv u) (iteratedDeriv 2 u ξ₀) ξ₀ := by
      have hu2 : iteratedDeriv 2 u ξ₀ = deriv (deriv u) ξ₀ := by
        rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [hu2]
      exact (h2.differentiable one_ne_zero ξ₀).hasDerivAt
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hfun,
      (hd_ds.fun_sub hd_du).deriv]
  have h1 : 0 ≤ ε * iteratedDeriv 2 ψ ξ₀ := mul_nonneg hε.le hd2
  rw [hd2_eq, mul_sub] at h1
  rw [hd1_eq] at hsub_ineq
  nlinarith

private theorem isBurgersDafermosProfile_le_rarefactionApprox {ε uL uR : ℝ} {u : ℝ → ℝ}
    (hε : 0 < ε) (hlt : uL < uR) (hu : IsBurgersDafermosProfile ε uL uR u)
    {ξ : ℝ} (hξ : ξ ≤ (uL + uR) / 2) :
    u ξ ≤ burgersRarefactionApprox ε uL ξ := by
  let v := burgersRarefactionApprox ε uL
  let m := (uL + uR) / 2
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hv_m : m < v m := by
    have hz_pos : 0 < (m - uL) / Real.sqrt ε := by
      dsimp [m]
      exact div_pos (by linarith) hs
    have hU := (max_lt_iff.mp (max_lt_burgersUnitWave ((m - uL) / Real.sqrt ε))).2
    dsimp [v, burgersRarefactionApprox]
    have h1 : (m - uL) / Real.sqrt ε * Real.sqrt ε = m - uL := div_mul_cancel₀ _ hs.ne'
    nlinarith
  have hstrict : ∀ lam : ℝ, 0 < lam → ∀ x ≤ m, u x < v (x + lam) := by
    intro lam hlam
    let ψ : ℝ → ℝ := fun x ↦ v (x + lam) - u x
    have hψ_cont : Continuous ψ :=
      ((contDiff_burgersRarefactionApprox ε uL).continuous.comp
        (continuous_id.add continuous_const)).sub hu.1.continuous
    have hψ_bot : Tendsto ψ atBot (𝓝 0) := by
      simpa [sub_self] using ((tendsto_burgersRarefactionApprox_atBot hε uL).comp
        (tendsto_id.atBot_add tendsto_const_nhds)).sub hu.2.2.1
    have hψ_m : 0 < ψ m := by
      have hvm : v m < v (m + lam) :=
        strictMono_burgersRarefactionApprox hε uL (by linarith)
      have hum : u m = m := burgers_profile_midpoint hε hu
      dsimp [ψ]
      linarith
    have hno_min : ∀ ξ₀ < m, IsLocalMin ψ ξ₀ → ¬ ψ ξ₀ ≤ 0 := by
      intro ξ₀ _ hmin hle0
      have hv_ode := burgersRarefactionApprox_ode hε uL (ξ₀ + lam)
      have hv_pos : 0 < deriv v (ξ₀ + lam) :=
        (deriv_burgersRarefactionApprox_mem_Ioo hε uL (ξ₀ + lam)).1
      have hsub_ineq : ε * iteratedDeriv 2 v (ξ₀ + lam) - (v (ξ₀ + lam) - ξ₀) * deriv v (ξ₀ + lam) <
          ε * iteratedDeriv 2 u ξ₀ - (u ξ₀ - ξ₀) * deriv u ξ₀ := by
        rw [hv_ode, hu.2.1 ξ₀]
        nlinarith
      have hprod := shift_ode_le_deriv_at_localMin hε
        (contDiff_burgersRarefactionApprox ε uL) hu.1 hsub_ineq hmin
      have hdu_pos : 0 < deriv u ξ₀ := by
        have hf : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
        exact deriv_pos_of_isDafermosProfile_lt hf hε hlt
          ((isBurgersDafermosProfile_iff ε uL uR u).mp hu) ξ₀
      nlinarith
    exact fun x hx ↦ sub_pos.mp (pos_on_Iic_of_interior_localMin hψ_cont hψ_bot hψ_m hno_min x hx)
  have hlim : Tendsto (fun n : ℕ ↦ v (ξ + 1 / ((n : ℝ) + 1))) atTop (𝓝 (v ξ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hcomp := (contDiff_burgersRarefactionApprox ε uL).continuous.continuousAt.tendsto.comp
      ((tendsto_const_nhds (x := ξ)).add h1)
    simpa [v, Function.comp_def] using hcomp
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦
    (hstrict (1 / ((n : ℝ) + 1)) (by positivity) ξ hξ).le)

private theorem rarefactionApprox_sub_le_isBurgersDafermosProfile {ε uL uR mu : ℝ} {u : ℝ → ℝ}
    (hε : 0 < ε) (hmu : 0 < mu) (hu : IsBurgersDafermosProfile ε uL uR u)
    (hcap : burgersRarefactionApprox ε uL ((uL + uR) / 2 - mu) ≤ (uL + uR) / 2)
    {ξ : ℝ} (hξ : ξ ≤ (uL + uR) / 2) :
    burgersRarefactionApprox ε uL (ξ - mu) ≤ u ξ := by
  let v := burgersRarefactionApprox ε uL
  let m := (uL + uR) / 2
  have hcap' : v (m - mu) ≤ m := hcap
  have hstrict : ∀ lam : ℝ, mu < lam → ∀ x ≤ m, v (x - lam) < u x := by
    intro lam hlam
    let v_shift : ℝ → ℝ := fun x ↦ v (x - lam)
    let ψ : ℝ → ℝ := fun x ↦ u x - v_shift x
    have hv_shift_c2 : ContDiff ℝ 2 v_shift :=
      (contDiff_burgersRarefactionApprox ε uL).comp (contDiff_id.sub contDiff_const)
    have hψ_cont : Continuous ψ := hu.1.continuous.sub hv_shift_c2.continuous
    have hψ_bot : Tendsto ψ atBot (𝓝 0) := by
      have hsub_bot : Tendsto (fun x : ℝ ↦ x - lam) atBot atBot :=
        tendsto_id.atBot_add tendsto_const_nhds
      simpa [sub_self, v_shift] using
        hu.2.2.1.sub ((tendsto_burgersRarefactionApprox_atBot hε uL).comp hsub_bot)
    have hψ_m : 0 < ψ m := by
      have hvm : v (m - lam) < v (m - mu) :=
        strictMono_burgersRarefactionApprox hε uL (by linarith)
      have hum : u m = m := burgers_profile_midpoint hε hu
      dsimp [ψ, v_shift]
      linarith
    have hno_min : ∀ ξ₀ < m, IsLocalMin ψ ξ₀ → ¬ ψ ξ₀ ≤ 0 := by
      intro ξ₀ _ hmin hle0
      have hv_ode := burgersRarefactionApprox_ode hε uL (ξ₀ - lam)
      have hdv_shift : deriv v_shift ξ₀ = deriv v (ξ₀ - lam) := by
        dsimp [v_shift]
        rw [deriv_comp_sub_const]
      have hd2v_shift : iteratedDeriv 2 v_shift ξ₀ = iteratedDeriv 2 v (ξ₀ - lam) := by
        dsimp [v_shift]
        rw [iteratedDeriv_comp_sub_const]
      have hv_pos : 0 < deriv v_shift ξ₀ := by
        rw [hdv_shift]
        exact (deriv_burgersRarefactionApprox_mem_Ioo hε uL (ξ₀ - lam)).1
      have hlam_pos : 0 < lam := hmu.trans hlam
      have hsub_ineq : ε * iteratedDeriv 2 u (ξ₀ + 0) - (u (ξ₀ + 0) - ξ₀) * deriv u (ξ₀ + 0) <
          ε * iteratedDeriv 2 v_shift ξ₀ - (v_shift ξ₀ - ξ₀) * deriv v_shift ξ₀ := by
        simp only [add_zero]
        rw [hd2v_shift, hdv_shift, hv_ode, hu.2.1 ξ₀]
        dsimp [v_shift]
        nlinarith
      have hmin' : IsLocalMin (fun ξ ↦ u (ξ + 0) - v_shift ξ) ξ₀ := by
        simpa [add_zero] using hmin
      have hprod := shift_ode_le_deriv_at_localMin hε hu.1 hv_shift_c2 hsub_ineq hmin'
      simp only [add_zero] at hprod
      nlinarith
    exact fun x hx ↦ sub_pos.mp (pos_on_Iic_of_interior_localMin hψ_cont hψ_bot hψ_m hno_min x hx)
  have hlim : Tendsto (fun n : ℕ ↦ v (ξ - (mu + 1 / ((n : ℝ) + 1)))) atTop (𝓝 (v (ξ - mu))) := by
    have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have h2 : Tendsto (fun n : ℕ ↦ ξ - (mu + 1 / ((n : ℝ) + 1))) atTop (𝓝 (ξ - mu)) := by
      simpa using (tendsto_const_nhds (x := ξ)).sub ((tendsto_const_nhds (x := mu)).add h1)
    have hcomp := (contDiff_burgersRarefactionApprox ε uL).continuous.continuousAt.tendsto.comp h2
    simpa [v, Function.comp_def] using hcomp
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
    (hstrict (mu + 1 / ((n : ℝ) + 1)) (by linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity])
      ξ hξ).le)

/-! ### Sharp rarefaction asymptotic expansion (Proposition 2) and counterexample -/

private theorem exists_rarefaction_remainder_bound {uL uR : ℝ} (hlt : uL < uR) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ u : ℝ → ℝ, IsBurgersDafermosProfile ε uL uR u →
        ∀ ξ ≤ (uL + uR) / 2,
          |u ξ - burgersRarefactionApprox ε uL ξ| ≤
            C * Real.sqrt ε * Real.exp (-(uR - uL) / (2 * Real.sqrt ε)) := by
  obtain ⟨C₁, hC₁, hup⟩ := burgersUnitWave_sub_id_upper
  set δ := (uR - uL) / 2
  have hδ : 0 < δ := by dsimp [δ]; linarith
  set B := max (1 : ℝ) (Real.log (2 * C₁ / Real.log 2))
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  set ε₀ := (δ / B) ^ 2
  have hε₀ : 0 < ε₀ := sq_pos_of_pos (div_pos hδ hB)
  refine ⟨2 * C₁, ε₀, by positivity, hε₀, fun ε hε u hu ξ hξ ↦ ?_⟩
  have hε_pos : 0 < ε := hε.1
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε_pos
  have hs_le : Real.sqrt ε ≤ δ / B := by
    have hsq : Real.sqrt ε ≤ Real.sqrt ((δ / B) ^ 2) := Real.sqrt_le_sqrt hε.2
    rwa [Real.sqrt_sq (div_pos hδ hB).le] at hsq
  set z₀ := δ / Real.sqrt ε
  have hz₀_ge_B : B ≤ z₀ := by
    rw [le_div_iff₀ hs]
    have h1 := mul_le_mul_of_nonneg_right hs_le hB.le
    rw [div_mul_cancel₀ _ hB.ne'] at h1
    linarith
  have hz₀_ge_1 : 1 ≤ z₀ := le_trans (le_max_left _ _) hz₀_ge_B
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hexp_z₀ : 2 * C₁ * Real.exp (-z₀) ≤ Real.log 2 := by
    have hlog_le : Real.log (2 * C₁ / Real.log 2) ≤ z₀ :=
      le_trans (le_max_right _ _) hz₀_ge_B
    have hdiv_le : 2 * C₁ / Real.log 2 ≤ Real.exp z₀ := by
      rw [← Real.log_le_iff_le_exp (div_pos (by positivity) hlog2_pos)]
      exact hlog_le
    rw [div_le_iff₀ hlog2_pos] at hdiv_le
    have hexp_cancel : Real.exp z₀ * Real.exp (-z₀) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    calc 2 * C₁ * Real.exp (-z₀)
        = (2 * C₁) * Real.exp (-z₀) := rfl
      _ ≤ (Real.exp z₀ * Real.log 2) * Real.exp (-z₀) :=
          mul_le_mul_of_nonneg_right hdiv_le (Real.exp_pos _).le
      _ = Real.log 2 * (Real.exp z₀ * Real.exp (-z₀)) := by ring
      _ = Real.log 2 := by rw [hexp_cancel, mul_one]
  set η := 2 * C₁ * Real.exp (-z₀)
  have hη_pos : 0 < η := by positivity
  have hlog2_le_one : Real.log 2 ≤ 1 :=
    (Real.log_le_iff_le_exp zero_lt_two).mpr (by linarith [Real.add_one_le_exp (1 : ℝ)])
  have hη_le_1 : η ≤ 1 := hexp_z₀.trans hlog2_le_one
  set mu := Real.sqrt ε * η
  have hmu_pos : 0 < mu := mul_pos hs hη_pos
  have hcap : burgersRarefactionApprox ε uL ((uL + uR) / 2 - mu) ≤ (uL + uR) / 2 := by
    have harg : ((uL + uR) / 2 - mu - uL) / Real.sqrt ε = z₀ - η := by
      dsimp [mu, z₀, δ]
      field_simp [hs.ne']
      ring
    have hz_nonneg : 0 ≤ z₀ - η := by linarith
    have hU := hup (z₀ - η) hz_nonneg
    have hexp_bound : Real.exp (-(z₀ - η)) ≤ 2 * Real.exp (-z₀) := by
      have heq : -(z₀ - η) = -z₀ + η := by ring
      rw [heq, Real.exp_add, mul_comm]
      have heη : Real.exp η ≤ 2 := (Real.le_log_iff_exp_le zero_lt_two).mp hexp_z₀
      exact mul_le_mul_of_nonneg_right heη (Real.exp_pos _).le
    dsimp [burgersRarefactionApprox]
    rw [harg]
    have h1 : Real.sqrt ε * burgersUnitWave (z₀ - η) + uL ≤
        Real.sqrt ε * (z₀ - η + C₁ * (2 * Real.exp (-z₀))) + uL := by
      have hmul := mul_le_mul_of_nonneg_left
        (show burgersUnitWave (z₀ - η) ≤ z₀ - η + C₁ * (2 * Real.exp (-z₀)) by
          nlinarith [hC₁]) hs.le
      linarith
    have h2 : Real.sqrt ε * (z₀ - η + C₁ * (2 * Real.exp (-z₀))) + uL = (uL + uR) / 2 := by
      dsimp [η, z₀, δ]
      field_simp [hs.ne']
      ring
    linarith
  have hup_xi := isBurgersDafermosProfile_le_rarefactionApprox hε_pos hlt hu hξ
  have hlow_xi := rarefactionApprox_sub_le_isBurgersDafermosProfile hε_pos hmu_pos hu hcap hξ
  have hmvt : burgersRarefactionApprox ε uL ξ - burgersRarefactionApprox ε uL (ξ - mu) ≤ mu := by
    obtain ⟨c, _, hmv⟩ := exists_deriv_eq_slope (burgersRarefactionApprox ε uL)
      (sub_lt_self ξ hmu_pos) (contDiff_burgersRarefactionApprox ε uL).continuous.continuousOn
      ((contDiff_burgersRarefactionApprox ε uL).differentiable (by norm_num)).differentiableOn
    have hder : deriv (burgersRarefactionApprox ε uL) c ≤ 1 :=
      (deriv_burgersRarefactionApprox_mem_Ioo hε_pos uL c).2.le
    have hdiv : (burgersRarefactionApprox ε uL ξ - burgersRarefactionApprox ε uL (ξ - mu)) /
        (ξ - (ξ - mu)) ≤ 1 := hmv ▸ hder
    have hsub_mu : ξ - (ξ - mu) = mu := by ring
    rw [hsub_mu, div_le_one hmu_pos] at hdiv
    exact hdiv
  rw [abs_of_nonpos (sub_nonpos.mpr hup_xi), neg_sub]
  have hmu_eq : mu = 2 * C₁ * Real.sqrt ε * Real.exp (-(uR - uL) / (2 * Real.sqrt ε)) := by
    have harg : -z₀ = -(uR - uL) / (2 * Real.sqrt ε) := by
      dsimp [z₀, δ]
      ring
    dsimp [mu, η]
    rw [harg]
    ring
  linarith

/-- Sharp repaired Proposition 2 (`procorner`): for `uL < uR`, the unique Burgers Dafermos
profile `u` satisfies `u(ξ) = √ε U((ξ - uL) / √ε) + uL + O(√ε exp(-(uR - uL) / (2 √ε)))`
uniformly for `ξ ≤ (uL + uR) / 2`, together with the odd reflection symmetry
`u(uL + uR - ξ) + u(ξ) = uL + uR` on `ℝ`. -/
theorem burgers_rarefaction_asymptotics {uL uR : ℝ} (hlt : uL < uR) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ u : ℝ → ℝ, IsBurgersDafermosProfile ε uL uR u →
        (∀ ξ ≤ (uL + uR) / 2,
          |u ξ - burgersRarefactionApprox ε uL ξ| ≤
            C * Real.sqrt ε * Real.exp (-(uR - uL) / (2 * Real.sqrt ε))) ∧
        (∀ ξ : ℝ, u (uL + uR - ξ) + u ξ = uL + uR) := by
  obtain ⟨C, ε₀, hC, hε₀, hbound⟩ := exists_rarefaction_remainder_bound hlt
  exact ⟨C, ε₀, hC, hε₀, fun ε hε u hu ↦
    ⟨hbound ε hε u hu, burgers_profile_symm hε.1 hu⟩⟩

/-- Corollary of Proposition 2 (`procorner`) when `uL + 2 ≤ uR` (including the normalized case
`uL = -1, uR = 1`): the uniform remainder on `(-∞, (uL + uR) / 2]` satisfies the unscaled
`O(√ε exp(-1 / √ε))` estimate. -/
theorem burgers_rarefaction_asymptotics_of_two_le_sub {uL uR : ℝ} (hgap : uL + 2 ≤ uR) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ u : ℝ → ℝ, IsBurgersDafermosProfile ε uL uR u →
        ∀ ξ ≤ (uL + uR) / 2,
          |u ξ - burgersRarefactionApprox ε uL ξ| ≤
            C * Real.sqrt ε * Real.exp (-1 / Real.sqrt ε) := by
  have hlt : uL < uR := by linarith
  obtain ⟨C, ε₀, hC, hε₀, hbound⟩ := exists_rarefaction_remainder_bound hlt
  refine ⟨C, ε₀, hC, hε₀, fun ε hε u hu ξ hξ ↦ ?_⟩
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
  have hexp : Real.exp (-(uR - uL) / (2 * Real.sqrt ε)) ≤ Real.exp (-1 / Real.sqrt ε) := by
    refine Real.exp_le_exp.mpr ?_
    rw [div_le_div_iff₀ (by positivity) hs]
    nlinarith
  exact (hbound ε hε u hu ξ hξ).trans
    (mul_le_mul_of_nonneg_left hexp (by positivity))

/-- Counterexample showing that for `0 < uR - uL < 2` (specifically `uL = 0, uR = 1`), the
normalized remainder `exp(1 / √ε) * |u_ε(1/2) - v_ε(1/2)| / √ε` is not uniformly bounded as
`ε → 0⁺`: for every `ε₀ > 0` and `M ∈ ℝ`, there exist `ε ∈ (0, ε₀]` and a Burgers Dafermos profile
`u` at viscosity `ε` where it exceeds `M`. -/
theorem burgers_rarefaction_unscaled_remainder_counterexample
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (M : ℝ) :
    ∃ ε ∈ Set.Ioc 0 ε₀, ∃ u : ℝ → ℝ, IsBurgersDafermosProfile ε 0 1 u ∧
      M < Real.exp (1 / Real.sqrt ε) *
        (|u (1 / 2) - burgersRarefactionApprox ε 0 (1 / 2)| / Real.sqrt ε) := by
  have hU0 : 0 < burgersUnitWave 0 :=
    lt_of_le_of_lt (le_max_left 0 0) (max_lt_burgersUnitWave 0)
  set B := max (max 1 (1 / Real.sqrt ε₀)) (2 * Real.log (max 1 (M / burgersUnitWave 0) + 1))
  have hB_ge1 : 1 ≤ B := le_trans (le_max_left _ _) (le_max_left _ _)
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB_ge1
  have hB_ge_inv : 1 / Real.sqrt ε₀ ≤ B := le_trans (le_max_right _ _) (le_max_left _ _)
  set ε := (1 / B) ^ 2
  have hε : 0 < ε := sq_pos_of_pos (div_pos zero_lt_one hB)
  have hε_le : ε ≤ ε₀ := by
    have hs0 : 0 < Real.sqrt ε₀ := Real.sqrt_pos.mpr hε₀
    have hinv : 1 / B ≤ Real.sqrt ε₀ := by
      rw [div_le_iff₀ hB]
      have h1 := (div_le_iff₀ hs0).mp hB_ge_inv
      linarith
    calc ε = (1 / B) ^ 2 := rfl
      _ ≤ (Real.sqrt ε₀) ^ 2 := by nlinarith [div_pos zero_lt_one hB]
      _ = ε₀ := Real.sq_sqrt hε₀.le
  have hs : Real.sqrt ε = 1 / B := Real.sqrt_sq (div_pos zero_lt_one hB).le
  obtain ⟨u, hu⟩ := exists_isBurgersDafermosProfile (uL := 0) (uR := 1) hε
  refine ⟨ε, ⟨hε, hε_le⟩, u, hu, ?_⟩
  have hum : u (1 / 2) = 1 / 2 := by
    have h := burgers_profile_midpoint hε hu
    norm_num at h
    exact h
  have hvm_sub : burgersUnitWave 0 * Real.exp (-B / 2) ≤
      (burgersRarefactionApprox ε 0 (1 / 2) - 1 / 2) / Real.sqrt ε := by
    have harg : ((1 / 2 : ℝ) - 0) / Real.sqrt ε = B / 2 := by
      rw [hs]
      field_simp [hB.ne']
      ring
    have hlow := burgersUnitWave_sub_id_lower (show 0 ≤ B / 2 by positivity)
    dsimp [burgersRarefactionApprox]
    rw [harg, hs]
    have heq : (1 / B * burgersUnitWave (B / 2) + 0 - 1 / 2) / (1 / B) =
        burgersUnitWave (B / 2) - B / 2 := by
      field_simp [hB.ne']
      ring
    rw [heq]
    have hneg : -(B / 2) = -B / 2 := by ring
    rwa [hneg] at hlow
  have habs : burgersUnitWave 0 * Real.exp (-B / 2) ≤
      |u (1 / 2) - burgersRarefactionApprox ε 0 (1 / 2)| / Real.sqrt ε := by
    have hpos_v : 0 ≤ burgersRarefactionApprox ε 0 (1 / 2) - 1 / 2 := by
      have h1 : 0 ≤ burgersUnitWave 0 * Real.exp (-B / 2) := by positivity
      have h2 := (div_nonneg_iff.mp (h1.trans hvm_sub)).resolve_right
        (fun h ↦ absurd h.2 (Real.sqrt_pos.mpr hε).not_ge)
      exact h2.1
    rw [hum, abs_of_nonpos (sub_nonpos.mpr (by linarith)), neg_sub]
    exact hvm_sub
  have hexp_eq : Real.exp (1 / Real.sqrt ε) * Real.exp (-B / 2) = Real.exp (B / 2) := by
    rw [hs, ← Real.exp_add]
    congr 1
    field_simp [hB.ne']
    ring
  have hexp_gt : max 1 (M / burgersUnitWave 0) + 1 ≤ Real.exp (B / 2) := by
    have hlog_le : Real.log (max 1 (M / burgersUnitWave 0) + 1) ≤ B / 2 := by
      have hle := le_max_right (max (1 : ℝ) (1 / Real.sqrt ε₀))
        (2 * Real.log (max 1 (M / burgersUnitWave 0) + 1))
      dsimp [B]
      linarith
    rw [← Real.log_le_iff_le_exp (by positivity)]
    exact hlog_le
  calc
    M ≤ burgersUnitWave 0 * max 1 (M / burgersUnitWave 0) := by
      have h1 : M / burgersUnitWave 0 ≤ max 1 (M / burgersUnitWave 0) := le_max_right _ _
      exact (div_le_iff₀' hU0).mp h1
    _ < burgersUnitWave 0 * (max 1 (M / burgersUnitWave 0) + 1) := by
      nlinarith
    _ ≤ burgersUnitWave 0 * Real.exp (B / 2) :=
      mul_le_mul_of_nonneg_left hexp_gt hU0.le
    _ = Real.exp (1 / Real.sqrt ε) * (burgersUnitWave 0 * Real.exp (-B / 2)) := by
      rw [← hexp_eq]
      ring
    _ ≤ Real.exp (1 / Real.sqrt ε) *
          (|u (1 / 2) - burgersRarefactionApprox ε 0 (1 / 2)| / Real.sqrt ε) :=
      mul_le_mul_of_nonneg_left habs (Real.exp_pos _).le

/-- Direct negation of the unscaled `O(√ε exp(-1 / √ε))` asymptotic remainder bound for Burgers
Dafermos profiles when `uL = 0, uR = 1`. -/
theorem not_burgers_rarefaction_unscaled_remainder :
    ¬ ∃ C ε₀ : ℝ, 0 < ε₀ ∧
        ∀ ε ∈ Set.Ioc 0 ε₀, ∀ u : ℝ → ℝ, IsBurgersDafermosProfile ε 0 1 u →
          ∀ ξ ≤ (0 + 1 : ℝ) / 2,
            |u ξ - burgersRarefactionApprox ε 0 ξ| ≤
              C * Real.sqrt ε * Real.exp (-1 / Real.sqrt ε) := by
  rintro ⟨C, ε₀, hε₀, hbound⟩
  obtain ⟨ε, hε, u, hu, hgt⟩ :=
    burgers_rarefaction_unscaled_remainder_counterexample hε₀ (max C 0)
  have hle := hbound ε hε u hu (1 / 2) (by norm_num)
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
  have hdiv : |u (1 / 2) - burgersRarefactionApprox ε 0 (1 / 2)| / Real.sqrt ε ≤
      C * Real.exp (-1 / Real.sqrt ε) := by
    rw [div_le_iff₀ hs]
    calc |u (1 / 2) - burgersRarefactionApprox ε 0 (1 / 2)|
        ≤ C * Real.sqrt ε * Real.exp (-1 / Real.sqrt ε) := hle
      _ = C * Real.exp (-1 / Real.sqrt ε) * Real.sqrt ε := by ring
  have hmul : Real.exp (1 / Real.sqrt ε) *
      (|u (1 / 2) - burgersRarefactionApprox ε 0 (1 / 2)| / Real.sqrt ε) ≤ C := by
    calc Real.exp (1 / Real.sqrt ε) *
          (|u (1 / 2) - burgersRarefactionApprox ε 0 (1 / 2)| / Real.sqrt ε)
        ≤ Real.exp (1 / Real.sqrt ε) * (C * Real.exp (-1 / Real.sqrt ε)) :=
          mul_le_mul_of_nonneg_left hdiv (Real.exp_pos _).le
      _ = C * (Real.exp (1 / Real.sqrt ε) * Real.exp (-1 / Real.sqrt ε)) := by ring
      _ = C := by
          rw [← Real.exp_add, show 1 / Real.sqrt ε + -1 / Real.sqrt ε = 0 by ring,
            Real.exp_zero, mul_one]
  linarith [le_max_left C 0]

/-! ### Rarefaction wave convergence and non-vacuity witnesses -/

/-- The inviscid Burgers rarefaction wave Riemann profile for `uL < uR`:
`u*(ξ) = uL` for `ξ ≤ uL`, `ξ` for `uL ≤ ξ ≤ uR`, and `uR` for `uR ≤ ξ`. -/
@[expose] def burgersRarefactionWave (uL uR ξ : ℝ) : ℝ :=
  max uL (min ξ uR)

/-- Definition lemma for `burgersRarefactionWave`. -/
@[simp, grind =]
theorem burgersRarefactionWave_def (uL uR ξ : ℝ) :
    burgersRarefactionWave uL uR ξ = max uL (min ξ uR) :=
  rfl

private theorem burgersRarefactionWave_symm {uL uR : ℝ} (hlt : uL < uR) (ξ : ℝ) :
    burgersRarefactionWave uL uR (uL + uR - ξ) + burgersRarefactionWave uL uR ξ = uL + uR := by
  simp only [burgersRarefactionWave_def]
  rcases le_total ξ uL with h1 | h1
  · rw [min_eq_left (h1.trans hlt.le), max_eq_left h1,
      min_eq_right (by linarith), max_eq_right hlt.le, add_comm]
  · rcases le_total ξ uR with h2 | h2
    · rw [min_eq_left h2, max_eq_right h1,
        min_eq_left (by linarith), max_eq_right (by linarith)]
      ring
    · rw [min_eq_right h2, max_eq_right hlt.le,
        min_eq_left (by linarith), max_eq_left (by linarith)]

/-- Uniform `O(√ε)` convergence of Burgers Dafermos profiles to the inviscid rarefaction wave
`burgersRarefactionWave uL uR` on all of `ℝ` when `uL < uR`. -/
theorem burgers_rarefaction_uniform_convergence {uL uR : ℝ} (hlt : uL < uR) :
    ∃ C ε₀ : ℝ, 0 < C ∧ 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioc 0 ε₀, ∀ u : ℝ → ℝ, IsBurgersDafermosProfile ε uL uR u →
        ∀ ξ : ℝ, |u ξ - burgersRarefactionWave uL uR ξ| ≤ C * Real.sqrt ε := by
  obtain ⟨C₁, ε₀, hC₁, hε₀, hasym⟩ := burgers_rarefaction_asymptotics hlt
  obtain ⟨C₂, hC₂, hU_up⟩ := burgersUnitWave_lt_max_add_exp
  refine ⟨C₁ + C₂, ε₀, by positivity, hε₀, fun ε hε u hu ↦ ?_⟩
  have hs : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε.1
  have hleft : ∀ ξ ≤ (uL + uR) / 2,
      |u ξ - burgersRarefactionWave uL uR ξ| ≤ (C₁ + C₂) * Real.sqrt ε := by
    intro ξ hξ
    have hrem := (hasym ε hε u hu).1 ξ hξ
    have hexp1 : Real.exp (-(uR - uL) / (2 * Real.sqrt ε)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
    have h1 : |u ξ - burgersRarefactionApprox ε uL ξ| ≤ C₁ * Real.sqrt ε :=
      hrem.trans (by nlinarith [mul_pos hC₁ hs])
    set z := (ξ - uL) / Real.sqrt ε
    have hwave : burgersRarefactionWave uL uR ξ = Real.sqrt ε * max 0 z + uL := by
      rw [burgersRarefactionWave_def, min_eq_left (by linarith : ξ ≤ uR)]
      rcases le_total ξ uL with h | h
      · have hz : z ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hs.le
        rw [max_eq_left h, max_eq_left hz, mul_zero, zero_add]
      · have hz : 0 ≤ z := div_nonneg (by linarith) hs.le
        rw [max_eq_right h, max_eq_right hz]
        dsimp [z]
        field_simp [hs.ne']
        ring
    have hU_diff : |burgersUnitWave z - max 0 z| ≤ C₂ := by
      have hlo : 0 < burgersUnitWave z - max 0 z := sub_pos.mpr (max_lt_burgersUnitWave z)
      have hhi : burgersUnitWave z - max 0 z < C₂ * Real.exp (-|z|) := by linarith [hU_up z]
      have hexp2 : Real.exp (-|z|) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (abs_nonneg z))
      rw [abs_of_pos hlo]
      nlinarith
    have h2 : |burgersRarefactionApprox ε uL ξ - burgersRarefactionWave uL uR ξ| ≤
        C₂ * Real.sqrt ε := by
      rw [burgersRarefactionApprox_def, hwave]
      have hsub : Real.sqrt ε * burgersUnitWave z + uL - (Real.sqrt ε * max 0 z + uL) =
          Real.sqrt ε * (burgersUnitWave z - max 0 z) := by ring
      rw [hsub, abs_mul, abs_of_pos hs]
      nlinarith
    calc |u ξ - burgersRarefactionWave uL uR ξ|
        = |(u ξ - burgersRarefactionApprox ε uL ξ) +
            (burgersRarefactionApprox ε uL ξ - burgersRarefactionWave uL uR ξ)| := by ring_nf
      _ ≤ |u ξ - burgersRarefactionApprox ε uL ξ| +
            |burgersRarefactionApprox ε uL ξ - burgersRarefactionWave uL uR ξ| := abs_add_le _ _
      _ ≤ C₁ * Real.sqrt ε + C₂ * Real.sqrt ε := add_le_add h1 h2
      _ = (C₁ + C₂) * Real.sqrt ε := by ring
  intro ξ
  rcases le_total ξ ((uL + uR) / 2) with hξ | hξ
  · exact hleft ξ hξ
  · have hξ' : uL + uR - ξ ≤ (uL + uR) / 2 := by linarith
    have hsym_u := burgers_profile_symm hε.1 hu ξ
    have hsym_w := burgersRarefactionWave_symm hlt ξ
    have heq : u ξ - burgersRarefactionWave uL uR ξ =
        -(u (uL + uR - ξ) - burgersRarefactionWave uL uR (uL + uR - ξ)) := by linarith
    rw [heq, abs_neg]
    exact hleft (uL + uR - ξ) hξ'

/-- For `uL < uR`, the inviscid Burgers rarefaction wave `burgersRarefactionWave uL uR` satisfies
the viscous wave fan profile criterion (`SatisfiesViscousWaveFanCriterion`). -/
theorem satisfiesViscousWaveFanCriterion_burgersRarefactionWave {uL uR : ℝ} (hlt : uL < uR) :
    SatisfiesViscousWaveFanCriterion (fun y ↦ y ^ 2 / 2) uL uR
      (burgersRarefactionWave uL uR) := by
  have hcont_w : Continuous (burgersRarefactionWave uL uR) := by
    change Continuous (fun ξ : ℝ ↦ max uL (min ξ uR))
    exact continuous_const.max (continuous_id.min continuous_const)
  refine ⟨hcont_w.locallyIntegrable, ?_⟩
  let w : ℝ → ℝ → ℝ := fun ε ↦
    if h : 0 < ε then Classical.choose (exists_isBurgersDafermosProfile (uL := uL) (uR := uR) h)
    else fun _ ↦ 0
  have hw_prof : ∀ ε, 0 < ε → IsBurgersDafermosProfile ε uL uR (w ε) := by
    intro ε hε
    dsimp only [w]
    split_ifs
    exact Classical.choose_spec (exists_isBurgersDafermosProfile (uL := uL) (uR := uR) hε)
  refine ⟨w, fun ε hε ↦ (isBurgersDafermosProfile_iff ε uL uR (w ε)).mp (hw_prof ε hε), ?_⟩
  obtain ⟨C, ε₀, _, hε₀, hconv⟩ := burgers_rarefaction_uniform_convergence hlt
  intro a b hab
  refine squeeze_zero' (g := fun ε ↦ (b - a) * (C * Real.sqrt ε)) ?_ ?_ ?_
  · exact Eventually.of_forall fun ε ↦
      intervalIntegral.integral_nonneg hab fun ξ _ ↦ abs_nonneg _
  · filter_upwards [Ioc_mem_nhdsGT hε₀] with ε hε
    have hcont_diff : Continuous (fun ξ ↦ |w ε ξ - burgersRarefactionWave uL uR ξ|) :=
      ((hw_prof ε hε.1).1.continuous.sub hcont_w).abs
    have hle : ∫ ξ in a..b, |w ε ξ - burgersRarefactionWave uL uR ξ| ≤
        ∫ _ in a..b, C * Real.sqrt ε :=
      intervalIntegral.integral_mono_on hab (hcont_diff.intervalIntegrable a b)
        intervalIntegrable_const fun ξ _ ↦ hconv ε hε (w ε) (hw_prof ε hε.1) ξ
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle
    exact hle
  · have hsqrt : Tendsto Real.sqrt (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0) := by
      simpa [Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [mul_zero] using (hsqrt.const_mul C).const_mul (b - a)

/-- Non-vacuity witness for `IsDafermosProfileOn` in the convex Burgers regime `uL < uR`:
for every `ε > 0` and `uL < uR`, there exists a `C^2` Dafermos profile taking values strictly
inside `(uL, uR)`. -/
theorem exists_isDafermosProfileOn_burgers_lt {ε uL uR : ℝ} (hε : 0 < ε) (hlt : uL < uR) :
    ∃ u : ℝ → ℝ, IsDafermosProfileOn (fun y ↦ y ^ 2 / 2) ε uL uR u := by
  have hf : ContDiff ℝ 1 (fun y : ℝ ↦ y ^ 2 / 2) := (contDiff_id.pow 2).div_const 2
  obtain ⟨u, hu⟩ := exists_isDafermosProfile (uL := uL) (uR := uR) hf hε
  refine ⟨u, (isDafermosProfileOn_iff _ ε uL uR u).mpr ⟨hu, fun ξ ↦ ?_⟩⟩
  simpa [min_eq_left hlt.le, max_eq_right hlt.le] using range_subset_Ioo_of_lt hf hε hlt hu ξ

/-- Non-vacuity witness for `IsDafermosProfileOn` in the concave reversed Burgers regime `uR < uL`:
for every `ε > 0` and `uR < uL`, there exists a `C^2` Dafermos profile for `f(y) = -(y ^ 2 / 2)`
taking values strictly inside `(uR, uL)`. -/
theorem exists_isDafermosProfileOn_neg_burgers_gt {ε uL uR : ℝ} (hε : 0 < ε) (hgt : uR < uL) :
    ∃ u : ℝ → ℝ, IsDafermosProfileOn (fun y ↦ -(y ^ 2 / 2)) ε uL uR u := by
  have hf : ContDiff ℝ 1 (fun y : ℝ ↦ -(y ^ 2 / 2)) := ((contDiff_id.pow 2).div_const 2).neg
  obtain ⟨u, hu⟩ := exists_isDafermosProfile (uL := uL) (uR := uR) hf hε
  refine ⟨u, (isDafermosProfileOn_iff _ ε uL uR u).mpr ⟨hu, fun ξ ↦ ?_⟩⟩
  simpa [min_eq_right hgt.le, max_eq_left hgt.le] using range_subset_Ioo_of_gt hf hε hgt hu ξ

end Papers.arxiv_2303_06713
