module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Bennett, Colin Cooper, Alan Frieze,
   "Rainbow Greedy Matching Algorithms", arXiv:2307.00657, https://arxiv.org/abs/2307.00657.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

/-!
# GREEDY Rainbow Matching ODE and Asymptotics

This module formalizes Section 2.1 (closed-form solution of the differential equation for the
GREEDY rainbow matching algorithm) and Section 2.2 (asymptotics for the first positive root `τ₀`
of `M(τ) = 0`) of Bennett, Cooper, and Frieze, *Rainbow Greedy Matching Algorithms*
(arXiv:2307.00657).

## Main definitions
* `greedyODEF`: the right-hand side `-1 - 4 * M / (1 - 2 * τ) - M / (κ - τ)` of the GREEDY ODE.
* `greedyFκ`, `greedyFκ_def`: reduced factor `f_κ(τ)` from the general solution for `κ ≠ 1 / 2`.
* `greedyM`: the closed-form solution `M(τ)` to the initial value problem with `M(0) = c / 2`.
* `greedyTau0`: the unique positive root `τ₀ ∈ (0, min (1 / 2) κ)` of `greedyM c κ τ = 0`.

## Main results
* `hasDerivAt_greedyM`: `greedyM c κ` solves the GREEDY ODE on `(-∞, min (1 / 2) κ)`.
* `exists_unique_greedyTau0` & `greedyTau0_half`: existence, uniqueness, and exact `κ = 1 / 2`
  value.
* `lemma_k_near_half` & `lemma_k_near_half_isBigO`: asymptotic behavior as
  `κ = (1 + ε) / 2 → 1 / 2`.
* `lemma_k_large_all`, `lemma_k_large`, & `tendsto_greedyTau0_atTop`: asymptotic expansion for
  `κ ≥ 1`.
* `lemma_k_small`: two-sided exponential bounds for `κ < 1 / (2 * c)` and `c > 5`.
-/

namespace Papers.arxiv_2307_00657

open Filter Set Topology

public section

/-- Right-hand side of the GREEDY differential equation
`dM/dτ = -1 - 4 * M / (1 - 2 * τ) - M / (κ - τ)`. -/
noncomputable def greedyODEF (κ τ M : ℝ) : ℝ :=
  -1 - 4 * M / (1 - 2 * τ) - M / (κ - τ)

@[simp]
lemma greedyODEF_apply (κ τ M : ℝ) :
    greedyODEF κ τ M = -1 - 4 * M / (1 - 2 * τ) - M / (κ - τ) := by
  rw [greedyODEF]

/-- Reduced factor `f_κ(τ)` in the general solution of the GREEDY ODE for `κ ≠ 1 / 2`. -/
noncomputable def greedyFκ (c κ τ : ℝ) : ℝ :=
  c * (2 * κ - 1) ^ 2 / (2 * κ) + Real.log ((κ - τ) / (κ * (1 - 2 * τ))) -
    2 * (2 * κ - 1) * τ / (1 - 2 * τ)

lemma greedyFκ_def (c κ τ : ℝ) :
    greedyFκ c κ τ = c * (2 * κ - 1) ^ 2 / (2 * κ) +
      Real.log ((κ - τ) / (κ * (1 - 2 * τ))) - 2 * (2 * κ - 1) * τ / (1 - 2 * τ) := by
  rw [greedyFκ]

/-- Closed-form solution `M(τ)` to the GREEDY initial value problem with `M(0) = c / 2`. -/
noncomputable def greedyM (c κ τ : ℝ) : ℝ :=
  if κ = 1 / 2 then
    ((2 * c + 1) * (1 - 2 * τ) ^ 3 - (1 - 2 * τ)) / 4
  else
    ((κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2) * greedyFκ c κ τ

/-- Closed-form GREEDY ODE solution at `κ = 1 / 2` (`main.tex:411`). -/
lemma greedyM_half_eq (c τ : ℝ) :
    greedyM c (1 / 2) τ = ((2 * c + 1) * (1 - 2 * τ) ^ 3 - (1 - 2 * τ)) / 4 := by
  unfold greedyM
  simp

lemma greedyM_ne_half_eq {c κ τ : ℝ} (hκ : κ ≠ 1 / 2) :
    greedyM c κ τ = ((κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2) * greedyFκ c κ τ := by
  unfold greedyM
  split_ifs with h
  · exact absurd h hκ
  · rfl

lemma greedyFκ_zero {c κ : ℝ} (hκ : 0 < κ) :
    greedyFκ c κ 0 = c * (2 * κ - 1) ^ 2 / (2 * κ) := by
  have hκ0 : κ ≠ 0 := hκ.ne'
  simp [greedyFκ, div_self hκ0]

/-- Initial condition `M(0) = c / 2` for all `c > 0` and `κ > 0`. -/
theorem greedyM_zero {c κ : ℝ} (_hc : 0 < c) (hκ : 0 < κ) :
    greedyM c κ 0 = c / 2 := by
  by_cases h : κ = 1 / 2
  · subst h
    rw [greedyM_half_eq]
    ring
  · rw [greedyM_ne_half_eq h, greedyFκ_zero hκ]
    have h2 : (2 * κ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by intro h0; exact h (by linarith))
    have hκ0 : κ ≠ 0 := hκ.ne'
    have hsimp : (κ - 0) * (1 - 2 * 0) ^ 2 = κ := by ring
    rw [hsimp, div_mul_div_comm, div_eq_div_iff (mul_ne_zero h2 (by positivity)) (by norm_num)]
    ring

/-- Derivative of `greedyFκ c κ` on `(-∞, min (1 / 2) κ)`. -/
theorem hasDerivAt_greedyFκ {c κ τ : ℝ} (hκ : 0 < κ) (hτ1 : τ < 1 / 2) (hτ2 : τ < κ) :
    HasDerivAt (greedyFκ c κ) (-(2 * κ - 1) ^ 2 / ((κ - τ) * (1 - 2 * τ) ^ 2)) τ := by
  have h1 : 1 - 2 * τ ≠ 0 := by linarith
  have h2 : κ - τ ≠ 0 := by linarith
  have hκ0 : κ ≠ 0 := hκ.ne'
  have hq : (κ - τ) / (κ * (1 - 2 * τ)) ≠ 0 := by
    have : 0 < κ - τ := by linarith
    have : 0 < 1 - 2 * τ := by linarith
    positivity
  have hd_num : HasDerivAt (fun t ↦ κ - t) (-1) τ := by
    simpa using (hasDerivAt_id τ).const_sub κ
  have hd_12 : HasDerivAt (fun t ↦ 1 - 2 * t) (-2) τ := by
    simpa using ((hasDerivAt_id τ).const_mul 2).const_sub 1
  have hd_den : HasDerivAt (fun t ↦ κ * (1 - 2 * t)) (-2 * κ) τ := by
    convert hd_12.const_mul κ using 1
    ring
  have hd_frac : HasDerivAt (fun t ↦ (κ - t) / (κ * (1 - 2 * t)))
      ((-1 * (κ * (1 - 2 * τ)) - (κ - τ) * (-2 * κ)) / (κ * (1 - 2 * τ)) ^ 2) τ :=
    hd_num.div hd_den (mul_ne_zero hκ0 h1)
  have hd_log := hd_frac.log hq
  have hd_rat : HasDerivAt (fun t ↦ 2 * (2 * κ - 1) * t / (1 - 2 * t))
      ((2 * (2 * κ - 1) * (1 - 2 * τ) - 2 * (2 * κ - 1) * τ * (-2)) / (1 - 2 * τ) ^ 2) τ := by
    have hnum : HasDerivAt (fun t ↦ 2 * (2 * κ - 1) * t) (2 * (2 * κ - 1)) τ := by
      simpa using (hasDerivAt_id τ).const_mul (2 * (2 * κ - 1))
    exact hnum.div hd_12 h1
  have hd_all : HasDerivAt
      (fun t ↦ c * (2 * κ - 1) ^ 2 / (2 * κ) +
        Real.log ((κ - t) / (κ * (1 - 2 * t))) - 2 * (2 * κ - 1) * t / (1 - 2 * t))
      (0 + ((-1 * (κ * (1 - 2 * τ)) - (κ - τ) * (-2 * κ)) / (κ * (1 - 2 * τ)) ^ 2) /
          ((κ - τ) / (κ * (1 - 2 * τ))) -
        (2 * (2 * κ - 1) * (1 - 2 * τ) - 2 * (2 * κ - 1) * τ * (-2)) / (1 - 2 * τ) ^ 2) τ :=
    ((hasDerivAt_const τ (c * (2 * κ - 1) ^ 2 / (2 * κ))).add hd_log).sub hd_rat
  have hfun : greedyFκ c κ = fun t ↦ c * (2 * κ - 1) ^ 2 / (2 * κ) +
      Real.log ((κ - t) / (κ * (1 - 2 * t))) - 2 * (2 * κ - 1) * t / (1 - 2 * t) := by
    funext t
    rw [greedyFκ]
  rw [hfun]
  convert hd_all using 1
  field_simp [h1, h2, hκ0]
  ring

/-- `greedyM c κ` satisfies the GREEDY differential equation `\eqref{dmdt}`. -/
theorem hasDerivAt_greedyM {c κ : ℝ} (_hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (hτ1 : τ < 1 / 2) (hτ2 : τ < κ) :
    HasDerivAt (greedyM c κ) (greedyODEF κ τ (greedyM c κ τ)) τ := by
  have h1 : 1 - 2 * τ ≠ 0 := by linarith
  have h2 : κ - τ ≠ 0 := by linarith
  by_cases hhalf : κ = 1 / 2
  · subst hhalf
    have hfun : greedyM c (1 / 2) = fun t ↦ ((2 * c + 1) * (1 - 2 * t) ^ 3 - (1 - 2 * t)) / 4 := by
      funext t
      exact greedyM_half_eq c t
    rw [hfun]
    have hlin : HasDerivAt (fun t ↦ 1 - 2 * t) (-2) τ := by
      simpa using ((hasDerivAt_id τ).const_mul 2).const_sub 1
    have hcube : HasDerivAt (fun t ↦ (2 * c + 1) * (1 - 2 * t) ^ 3)
        ((2 * c + 1) * (3 * (1 - 2 * τ) ^ 2 * (-2))) τ := by
      have hp : HasDerivAt (fun t ↦ (1 - 2 * t) ^ 3) (3 * (1 - 2 * τ) ^ 2 * (-2)) τ := by
        have hmul := (hlin.mul hlin).mul hlin
        have heq : (fun t : ℝ ↦ (1 - 2 * t) ^ 3) =
            fun t ↦ (1 - 2 * t) * (1 - 2 * t) * (1 - 2 * t) := by
          funext t; ring
        rw [heq]
        convert hmul using 1
        simp only [Pi.mul_apply]
        ring
      exact hp.const_mul (2 * c + 1)
    have hd : HasDerivAt (fun t ↦ ((2 * c + 1) * (1 - 2 * t) ^ 3 - (1 - 2 * t)) / 4)
        (((2 * c + 1) * (3 * (1 - 2 * τ) ^ 2 * (-2)) - (-2)) / 4) τ :=
      (hcube.sub hlin).div_const 4
    convert hd using 1
    simp only [greedyODEF_apply]
    field_simp [h1, h2]
    ring
  · have h2k : 2 * κ - 1 ≠ 0 := by
      intro h0
      exact hhalf (by linarith)
    have h2ksq : (2 * κ - 1) ^ 2 ≠ 0 := pow_ne_zero 2 h2k
    have h1sq : (1 - 2 * τ) ^ 2 ≠ 0 := pow_ne_zero 2 h1
    have hfun : greedyM c κ = fun t ↦
        ((κ - t) * (1 - 2 * t) ^ 2 / (2 * κ - 1) ^ 2) * greedyFκ c κ t := by
      funext t
      exact greedyM_ne_half_eq hhalf
    rw [hfun]
    have hlin1 : HasDerivAt (fun t ↦ κ - t) (-1) τ := by
      simpa using (hasDerivAt_id τ).const_sub κ
    have hlin2 : HasDerivAt (fun t ↦ 1 - 2 * t) (-2) τ := by
      simpa using ((hasDerivAt_id τ).const_mul 2).const_sub 1
    have hsq : HasDerivAt (fun t ↦ (1 - 2 * t) ^ 2) (2 * (1 - 2 * τ) * (-2)) τ := by
      have heq : (fun t : ℝ ↦ (1 - 2 * t) ^ 2) = fun t ↦ (1 - 2 * t) * (1 - 2 * t) := by
        funext t; ring
      rw [heq]
      convert hlin2.mul hlin2 using 1
      ring
    have hpre : HasDerivAt (fun t ↦ (κ - t) * (1 - 2 * t) ^ 2 / (2 * κ - 1) ^ 2)
        (((-1) * (1 - 2 * τ) ^ 2 + (κ - τ) * (2 * (1 - 2 * τ) * (-2))) / (2 * κ - 1) ^ 2) τ :=
      (hlin1.mul hsq).div_const ((2 * κ - 1) ^ 2)
    have hf := hasDerivAt_greedyFκ (c := c) hκ hτ1 hτ2
    have hd : HasDerivAt (fun t ↦ ((κ - t) * (1 - 2 * t) ^ 2 / (2 * κ - 1) ^ 2) * greedyFκ c κ t)
        ((((-1) * (1 - 2 * τ) ^ 2 + (κ - τ) * (2 * (1 - 2 * τ) * (-2))) / (2 * κ - 1) ^ 2) *
            greedyFκ c κ τ +
          ((κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2) *
            (-(2 * κ - 1) ^ 2 / ((κ - τ) * (1 - 2 * τ) ^ 2))) τ :=
      hpre.mul hf
    convert hd using 1
    simp only [greedyODEF_apply]
    have hcancel : (κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2 *
        (-(2 * κ - 1) ^ 2 / ((κ - τ) * (1 - 2 * τ) ^ 2)) = -1 := by
      rw [div_mul_div_comm]
      have hden : (2 * κ - 1) ^ 2 * ((κ - τ) * (1 - 2 * τ) ^ 2) ≠ 0 :=
        mul_ne_zero h2ksq (mul_ne_zero h2 h1sq)
      rw [div_eq_iff hden]
      ring
    rw [hcancel]
    have hterm1 : 4 * ((κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2 * greedyFκ c κ τ) /
        (1 - 2 * τ) = (4 * (κ - τ) * (1 - 2 * τ) / (2 * κ - 1) ^ 2) * greedyFκ c κ τ := by
      rw [div_eq_iff h1]
      ring
    have hterm2 : (κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2 * greedyFκ c κ τ / (κ - τ) =
        ((1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2) * greedyFκ c κ τ := by
      rw [div_eq_iff h2]
      ring
    rw [hterm1, hterm2]
    ring

/-- For `κ ≠ 1 / 2`, `greedyFκ c κ` is strictly decreasing on `(-∞, min (1 / 2) κ)`. -/
theorem greedyFκ_strictAntiOn {c κ : ℝ} (hκ : 0 < κ) (hne : κ ≠ 1 / 2) :
    StrictAntiOn (greedyFκ c κ) (Iio (min (1 / 2) κ)) := by
  have h2k : (2 * κ - 1) ^ 2 > 0 := sq_pos_of_ne_zero (by intro h0; exact hne (by linarith))
  refine strictAntiOn_of_deriv_neg (convex_Iio _) ?_ ?_
  · intro τ hτ
    have hτ1 : τ < 1 / 2 := lt_of_lt_of_le hτ (min_le_left _ _)
    have hτ2 : τ < κ := lt_of_lt_of_le hτ (min_le_right _ _)
    exact (hasDerivAt_greedyFκ hκ hτ1 hτ2).continuousAt.continuousWithinAt
  · intro τ hτ
    rw [interior_Iio] at hτ
    have hτ1 : τ < 1 / 2 := lt_of_lt_of_le hτ (min_le_left _ _)
    have hτ2 : τ < κ := lt_of_lt_of_le hτ (min_le_right _ _)
    rw [(hasDerivAt_greedyFκ hκ hτ1 hτ2).deriv]
    have hden : 0 < (κ - τ) * (1 - 2 * τ) ^ 2 := by
      have h1 : 0 < κ - τ := by linarith
      have h2 : 0 < 1 - 2 * τ := by linarith
      positivity
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr h2k) hden

private lemma tendsto_greedyFκ_at_min {c κ : ℝ} (hκ : 0 < κ) (hne : κ ≠ 1 / 2) :
    Tendsto (greedyFκ c κ) (𝓝[<] min (1 / 2) κ) atBot := by
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmin : min (1 / 2) κ = κ := min_eq_right hlt.le
    rw [hmin]
    have hsub : Tendsto (fun τ : ℝ ↦ κ - τ) (𝓝[<] κ) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun τ : ℝ ↦ κ - τ) := continuous_const.sub continuous_id
        have h0 : Tendsto (fun τ : ℝ ↦ κ - τ) (𝓝[<] κ) (𝓝 (κ - κ)) :=
          (hcont.continuousAt (x := κ)).tendsto.mono_left nhdsWithin_le_nhds
        rwa [sub_self] at h0
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        exact sub_pos.mpr hτ
    have hden : Tendsto (fun τ : ℝ ↦ κ * (1 - 2 * τ)) (𝓝[<] κ) (𝓝 (κ * (1 - 2 * κ))) := by
      have : Continuous (fun τ : ℝ ↦ κ * (1 - 2 * τ)) :=
        continuous_const.mul (continuous_const.sub (continuous_const.mul continuous_id))
      exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    have hpos : 0 < κ * (1 - 2 * κ) := by
      have : 0 < 1 - 2 * κ := by linarith
      positivity
    have hdiv : Tendsto (fun τ : ℝ ↦ (κ - τ) / (κ * (1 - 2 * τ))) (𝓝[<] κ) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have h0 : Tendsto (fun τ : ℝ ↦ (κ - τ) / (κ * (1 - 2 * τ))) (𝓝[<] κ)
            (𝓝 (0 / (κ * (1 - 2 * κ)))) :=
          (hsub.mono_right nhdsWithin_le_nhds).div hden hpos.ne'
        rwa [zero_div] at h0
      · filter_upwards [self_mem_nhdsWithin,
          nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with τ hτ1 hτ2
        have h1 : 0 < κ - τ := sub_pos.mpr hτ1
        have h2 : 0 < 1 - 2 * τ := by linarith [mem_Iio.mp hτ2]
        change 0 < (κ - τ) / (κ * (1 - 2 * τ))
        positivity
    have hlog : Tendsto (fun τ : ℝ ↦ Real.log ((κ - τ) / (κ * (1 - 2 * τ))))
        (𝓝[<] κ) atBot := Real.tendsto_log_nhdsGT_zero.comp hdiv
    have hrat : Tendsto (fun τ : ℝ ↦ 2 * (2 * κ - 1) * τ / (1 - 2 * τ))
        (𝓝[<] κ) (𝓝 (2 * (2 * κ - 1) * κ / (1 - 2 * κ))) := by
      have h12 : 1 - 2 * κ ≠ 0 := by linarith
      have hc : ContinuousAt (fun τ : ℝ ↦ 2 * (2 * κ - 1) * τ / (1 - 2 * τ)) κ :=
        (continuousAt_const.mul continuousAt_id).div
          (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) h12
      exact hc.tendsto.mono_left nhdsWithin_le_nhds
    have h1 := (tendsto_const_nhds (x := c * (2 * κ - 1) ^ 2 / (2 * κ))).add_atBot hlog
    have h2 := Tendsto.atBot_add h1 (hrat.neg)
    exact h2.congr fun τ ↦ by rw [greedyFκ]; ring
  · have hmin : min (1 / 2) κ = 1 / 2 := min_eq_left hgt.le
    rw [hmin]
    have h_eq : ∀ᶠ τ in 𝓝[<] (1 / 2 : ℝ),
        greedyFκ c κ τ = c * (2 * κ - 1) ^ 2 / (2 * κ) + 2 * κ -
          2 * κ * ((κ - τ) / (κ * (1 - 2 * τ))) +
          Real.log ((κ - τ) / (κ * (1 - 2 * τ))) := by
      filter_upwards [self_mem_nhdsWithin] with τ hτ
      have h1 : 1 - 2 * τ ≠ 0 := by linarith [mem_Iio.mp hτ]
      have hκ0 : κ ≠ 0 := hκ.ne'
      simp only [greedyFκ]
      have halg : 2 * (2 * κ - 1) * τ / (1 - 2 * τ) =
          2 * κ * ((κ - τ) / (κ * (1 - 2 * τ))) - 2 * κ := by
        field_simp [h1, hκ0]
        ring
      linarith
    rw [tendsto_congr' h_eq]
    have hsub : Tendsto (fun τ : ℝ ↦ 1 - 2 * τ) (𝓝[<] (1 / 2 : ℝ)) (𝓝[>] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hcont : Continuous (fun τ : ℝ ↦ 1 - 2 * τ) :=
          continuous_const.sub (continuous_const.mul continuous_id)
        have h0 : Tendsto (fun τ : ℝ ↦ 1 - 2 * τ) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (1 - 2 * (1 / 2))) :=
          (hcont.continuousAt (x := (1 / 2 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
        rwa [show (1 : ℝ) - 2 * (1 / 2) = 0 by ring] at h0
      · filter_upwards [self_mem_nhdsWithin] with τ hτ
        have : τ < 1 / 2 := hτ
        change 0 < 1 - 2 * τ
        linarith
    have hu : Tendsto (fun τ : ℝ ↦ (κ - τ) / (κ * (1 - 2 * τ))) (𝓝[<] (1 / 2 : ℝ)) atTop := by
      have hnum : Tendsto (fun τ : ℝ ↦ κ - τ) (𝓝[<] (1 / 2 : ℝ)) (𝓝 (κ - 1 / 2)) := by
        have : Continuous (fun τ : ℝ ↦ κ - τ) := continuous_const.sub continuous_id
        exact this.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      have hden : Tendsto (fun τ : ℝ ↦ κ * (1 - 2 * τ)) (𝓝[<] (1 / 2 : ℝ)) (𝓝[>] 0) := by
        rw [tendsto_nhdsWithin_iff]
        refine ⟨?_, ?_⟩
        · have h0 := (tendsto_const_nhds (x := κ)).mul (hsub.mono_right nhdsWithin_le_nhds)
          simpa using h0
        · filter_upwards [self_mem_nhdsWithin] with τ hτ
          have : 0 < 1 - 2 * τ := by linarith [mem_Iio.mp hτ]
          change 0 < κ * (1 - 2 * τ)
          positivity
      have hinv : Tendsto (fun τ : ℝ ↦ (κ * (1 - 2 * τ))⁻¹) (𝓝[<] (1 / 2 : ℝ)) atTop :=
        tendsto_inv_nhdsGT_zero.comp hden
      have hpos : 0 < κ - 1 / 2 := by linarith
      simpa [div_eq_mul_inv] using hnum.pos_mul_atTop hpos hinv
    have hbound : ∀ᶠ τ in 𝓝[<] (1 / 2 : ℝ),
        c * (2 * κ - 1) ^ 2 / (2 * κ) + 2 * κ -
          2 * κ * ((κ - τ) / (κ * (1 - 2 * τ))) +
          Real.log ((κ - τ) / (κ * (1 - 2 * τ))) ≤
        c * (2 * κ - 1) ^ 2 / (2 * κ) + 2 * κ - Real.log κ -
          κ * ((κ - τ) / (κ * (1 - 2 * τ))) := by
      filter_upwards [hu.eventually_gt_atTop 0] with τ hpos
      have hku : 0 < κ * ((κ - τ) / (κ * (1 - 2 * τ))) := mul_pos hκ hpos
      have hlog : Real.log ((κ - τ) / (κ * (1 - 2 * τ))) =
          Real.log (κ * ((κ - τ) / (κ * (1 - 2 * τ)))) - Real.log κ := by
        rw [Real.log_mul hκ.ne' hpos.ne']
        ring
      have hle : Real.log (κ * ((κ - τ) / (κ * (1 - 2 * τ)))) ≤
          κ * ((κ - τ) / (κ * (1 - 2 * τ))) := by
        linarith [Real.log_le_sub_one_of_pos hku]
      linarith
    refine tendsto_atBot_mono' _ hbound ?_
    have hlin : Tendsto (fun τ : ℝ ↦ -(κ * ((κ - τ) / (κ * (1 - 2 * τ)))))
        (𝓝[<] (1 / 2 : ℝ)) atBot :=
      tendsto_neg_atTop_atBot.comp (hu.const_mul_atTop hκ)
    simpa [sub_eq_add_neg] using tendsto_const_nhds.add_atBot hlin

/-- Existence and uniqueness of the root `τ₀ ∈ (0, min (1 / 2) κ)` of `greedyM c κ τ = 0`. -/
theorem exists_unique_greedyTau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    ∃! τ₀, 0 < τ₀ ∧ τ₀ < min (1 / 2) κ ∧ greedyM c κ τ₀ = 0 := by
  by_cases hhalf : κ = 1 / 2
  · subst hhalf
    have hmin : min (1 / 2 : ℝ) (1 / 2) = 1 / 2 := min_self _
    rw [hmin]
    set τ₀ : ℝ := (1 - 1 / Real.sqrt (2 * c + 1)) / 2
    have h2c1 : 1 < 2 * c + 1 := by linarith
    have hs : 1 < Real.sqrt (2 * c + 1) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ < Real.sqrt (2 * c + 1) := Real.sqrt_lt_sqrt (by norm_num) h2c1
    have hs0 : 0 < Real.sqrt (2 * c + 1) := by linarith
    have hinv_lt : 1 / Real.sqrt (2 * c + 1) < 1 := (div_lt_one hs0).mpr hs
    have hinv_pos : 0 < 1 / Real.sqrt (2 * c + 1) := by positivity
    refine ⟨τ₀, ⟨?_, ?_, ?_⟩, ?_⟩
    · dsimp [τ₀]; linarith
    · dsimp [τ₀]; linarith
    · rw [greedyM_half_eq]
      have h12 : 1 - 2 * τ₀ = 1 / Real.sqrt (2 * c + 1) := by dsimp [τ₀]; ring
      rw [h12]
      have hsq : (Real.sqrt (2 * c + 1)) ^ 2 = 2 * c + 1 := Real.sq_sqrt (by linarith)
      have hne : Real.sqrt (2 * c + 1) ≠ 0 := hs0.ne'
      field_simp [hne]
      nlinarith [hsq]
    · rintro τ ⟨hτ0, hτ1, hM⟩
      rw [greedyM_half_eq] at hM
      have h12pos : 0 < 1 - 2 * τ := by linarith
      have hfac : (2 * c + 1) * (1 - 2 * τ) ^ 2 = 1 := by
        have hprod : (1 - 2 * τ) * ((2 * c + 1) * (1 - 2 * τ) ^ 2 - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hprod with h0 | h0
        · linarith
        · linarith
      have hsq : (1 - 2 * τ) ^ 2 = (1 / Real.sqrt (2 * c + 1)) ^ 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
        have : 2 * c + 1 ≠ 0 := by linarith
        field_simp [this]
        linarith
      have h12 : 1 - 2 * τ = 1 / Real.sqrt (2 * c + 1) := by
        nlinarith [h12pos, hinv_pos, hsq]
      dsimp [τ₀]
      linarith
  · have hanti := greedyFκ_strictAntiOn (c := c) hκ hhalf
    have hpos0 : 0 < greedyFκ c κ 0 := by
      rw [greedyFκ_zero hκ]
      have h2k : 0 < (2 * κ - 1) ^ 2 := sq_pos_of_ne_zero (by intro h0; exact hhalf (by linarith))
      positivity
    have hmin_pos : 0 < min (1 / 2) κ := lt_min (by norm_num) hκ
    have htend := tendsto_greedyFκ_at_min (c := c) hκ hhalf
    obtain ⟨b, hb_mem, hb_neg⟩ : ∃ b ∈ Ioo 0 (min (1 / 2) κ), greedyFκ c κ b < 0 := by
      have h1 : ∀ᶠ τ in 𝓝[<] min (1 / 2) κ, greedyFκ c κ τ < 0 := htend.eventually_lt_atBot 0
      have h2 : ∀ᶠ τ in 𝓝[<] min (1 / 2) κ, 0 < τ :=
        nhdsWithin_le_nhds (Ioi_mem_nhds hmin_pos)
      have h3 : ∀ᶠ τ in 𝓝[<] min (1 / 2) κ, τ < min (1 / 2) κ := self_mem_nhdsWithin
      obtain ⟨b, hb1, hb2, hb3⟩ := (h1.and (h2.and h3)).exists
      exact ⟨b, ⟨hb2, hb3⟩, hb1⟩
    have hcont : ContinuousOn (greedyFκ c κ) (Icc 0 b) := by
      intro τ hτ
      have hτlt : τ < min (1 / 2) κ := lt_of_le_of_lt hτ.2 hb_mem.2
      exact (hasDerivAt_greedyFκ hκ (lt_of_lt_of_le hτlt (min_le_left _ _))
        (lt_of_lt_of_le hτlt (min_le_right _ _))).continuousAt.continuousWithinAt
    have hzero_mem : (0 : ℝ) ∈ Icc (greedyFκ c κ b) (greedyFκ c κ 0) :=
      ⟨hb_neg.le, hpos0.le⟩
    obtain ⟨τ₀, hτ₀_mem, hτ₀_eq⟩ := intermediate_value_Icc' hb_mem.1.le hcont hzero_mem
    have hτ₀_pos : 0 < τ₀ := by
      rcases eq_or_lt_of_le hτ₀_mem.1 with rfl | hlt
      · linarith
      · exact hlt
    have hτ₀_lt : τ₀ < min (1 / 2) κ := lt_of_le_of_lt hτ₀_mem.2 hb_mem.2
    refine ⟨τ₀, ⟨hτ₀_pos, hτ₀_lt, ?_⟩, ?_⟩
    · rw [greedyM_ne_half_eq hhalf, hτ₀_eq, mul_zero]
    · rintro τ ⟨hτ0, hτ_lt, hM⟩
      rw [greedyM_ne_half_eq hhalf] at hM
      have hpre_pos : 0 < (κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2 := by
        have h1 : 0 < 1 - 2 * τ := by linarith [lt_of_lt_of_le hτ_lt (min_le_left _ _)]
        have h2 : 0 < κ - τ := by linarith [lt_of_lt_of_le hτ_lt (min_le_right _ _)]
        have h3 : 0 < (2 * κ - 1) ^ 2 := sq_pos_of_ne_zero (by intro h0; exact hhalf (by linarith))
        positivity
      have hf0 : greedyFκ c κ τ = 0 := (mul_eq_zero.mp hM).resolve_left hpre_pos.ne'
      exact hanti.injOn hτ_lt hτ₀_lt (hf0.trans hτ₀_eq.symm)

/-- The unique positive root `τ₀ ∈ (0, min (1 / 2) κ)` of `greedyM c κ τ = 0` for `c > 0`, `κ > 0`.
Returns `0` outside the domain `0 < c ∧ 0 < κ`. -/
noncomputable def greedyTau0 (c κ : ℝ) : ℝ :=
  if h : 0 < c ∧ 0 < κ then
    (exists_unique_greedyTau0 h.1 h.2).choose
  else 0

private lemma greedyTau0_spec {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    0 < greedyTau0 c κ ∧ greedyTau0 c κ < min (1 / 2) κ ∧ greedyM c κ (greedyTau0 c κ) = 0 := by
  have h : 0 < c ∧ 0 < κ := ⟨hc, hκ⟩
  simpa [greedyTau0, h] using (exists_unique_greedyTau0 hc hκ).choose_spec.1

theorem greedyTau0_pos {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) : 0 < greedyTau0 c κ :=
  (greedyTau0_spec hc hκ).1

theorem greedyTau0_lt_min {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) : greedyTau0 c κ < min (1 / 2) κ :=
  (greedyTau0_spec hc hκ).2.1

theorem greedyTau0_lt_half {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) : greedyTau0 c κ < 1 / 2 :=
  lt_of_lt_of_le (greedyTau0_lt_min hc hκ) (min_le_left _ _)

theorem greedyTau0_lt_kappa {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) : greedyTau0 c κ < κ :=
  lt_of_lt_of_le (greedyTau0_lt_min hc hκ) (min_le_right _ _)

theorem greedyM_greedyTau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    greedyM c κ (greedyTau0 c κ) = 0 :=
  (greedyTau0_spec hc hκ).2.2

theorem greedyFκ_greedyTau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) (hne : κ ≠ 1 / 2) :
    greedyFκ c κ (greedyTau0 c κ) = 0 := by
  have hM := greedyM_greedyTau0 hc hκ
  rw [greedyM_ne_half_eq hne] at hM
  have h1 : 0 < 1 - 2 * greedyTau0 c κ := by linarith [greedyTau0_lt_half hc hκ]
  have h2 : 0 < κ - greedyTau0 c κ := by linarith [greedyTau0_lt_kappa hc hκ]
  have h3 : 0 < (2 * κ - 1) ^ 2 := sq_pos_of_ne_zero (by intro h0; exact hne (by linarith))
  have hpre : 0 < (κ - greedyTau0 c κ) * (1 - 2 * greedyTau0 c κ) ^ 2 / (2 * κ - 1) ^ 2 := by
    positivity
  exact (mul_eq_zero.mp hM).resolve_left hpre.ne'

/-- Uniqueness characterization of `greedyTau0 c κ`. -/
theorem greedyTau0_eq_of_zero {c κ τ : ℝ} (hc : 0 < c) (hκ : 0 < κ)
    (h0 : 0 < τ) (hlt : τ < min (1 / 2) κ) (hM : greedyM c κ τ = 0) :
    τ = greedyTau0 c κ := by
  have h : 0 < c ∧ 0 < κ := ⟨hc, hκ⟩
  have huniq := (exists_unique_greedyTau0 hc hκ).choose_spec.2
  simpa [greedyTau0, h] using huniq τ ⟨h0, hlt, hM⟩

/-- Exact formula `\eqref{k=1/2}` for `κ = 1 / 2`. -/
theorem greedyTau0_half {c : ℝ} (hc : 0 < c) :
    greedyTau0 c (1 / 2) = (1 - 1 / Real.sqrt (2 * c + 1)) / 2 := by
  symm
  have h2c1 : 1 < 2 * c + 1 := by linarith
  have hs : 1 < Real.sqrt (2 * c + 1) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ < Real.sqrt (2 * c + 1) := Real.sqrt_lt_sqrt (by norm_num) h2c1
  have hs0 : 0 < Real.sqrt (2 * c + 1) := by linarith
  have hinv_lt : 1 / Real.sqrt (2 * c + 1) < 1 := (div_lt_one hs0).mpr hs
  have hinv_pos : 0 < 1 / Real.sqrt (2 * c + 1) := by positivity
  refine greedyTau0_eq_of_zero hc (by norm_num) (by linarith) (by rw [min_self]; linarith) ?_
  rw [greedyM_half_eq]
  have h12 : 1 - 2 * ((1 - 1 / Real.sqrt (2 * c + 1)) / 2) = 1 / Real.sqrt (2 * c + 1) := by ring
  rw [h12]
  have hsq : (Real.sqrt (2 * c + 1)) ^ 2 = 2 * c + 1 := Real.sq_sqrt (by linarith)
  have hne : Real.sqrt (2 * c + 1) ≠ 0 := hs0.ne'
  field_simp [hne]
  nlinarith [hsq]

/-- `greedyM c κ τ > 0` on `[0, greedyTau0 c κ)`. -/
theorem greedyM_pos_of_lt_greedyTau0 {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (_h0 : 0 ≤ τ) (hτ : τ < greedyTau0 c κ) : 0 < greedyM c κ τ := by
  by_cases hhalf : κ = 1 / 2
  · subst hhalf
    rw [greedyM_half_eq, greedyTau0_half hc] at *
    have hs0 : 0 < Real.sqrt (2 * c + 1) := Real.sqrt_pos.mpr (by linarith)
    have hinv_pos : 0 < 1 / Real.sqrt (2 * c + 1) := by positivity
    have h12gt : 1 / Real.sqrt (2 * c + 1) < 1 - 2 * τ := by linarith
    have h12pos : 0 < 1 - 2 * τ := lt_trans hinv_pos h12gt
    have hsq : 1 / (2 * c + 1) < (1 - 2 * τ) ^ 2 := by
      have h1 : (1 / Real.sqrt (2 * c + 1)) ^ 2 < (1 - 2 * τ) ^ 2 := by
        nlinarith only [hinv_pos, h12gt, h12pos]
      rwa [div_pow, one_pow, Real.sq_sqrt (by linarith)] at h1
    have hfac : 1 < (2 * c + 1) * (1 - 2 * τ) ^ 2 := by
      have hpos : 0 < 2 * c + 1 := by linarith
      rwa [div_lt_iff₀ hpos, mul_comm] at hsq
    nlinarith only [h12pos, hfac]
  · rw [greedyM_ne_half_eq hhalf]
    have hτlt : τ < min (1 / 2) κ := lt_trans hτ (greedyTau0_lt_min hc hκ)
    have h1 : 0 < 1 - 2 * τ := by linarith [lt_of_lt_of_le hτlt (min_le_left _ _)]
    have h2 : 0 < κ - τ := by linarith [lt_of_lt_of_le hτlt (min_le_right _ _)]
    have h3 : 0 < (2 * κ - 1) ^ 2 := sq_pos_of_ne_zero (by intro h0; exact hhalf (by linarith))
    have hpre : 0 < (κ - τ) * (1 - 2 * τ) ^ 2 / (2 * κ - 1) ^ 2 := by positivity
    have hf : 0 < greedyFκ c κ τ := by
      rw [← greedyFκ_greedyTau0 hc hκ hhalf]
      exact greedyFκ_strictAntiOn hκ hhalf hτlt (greedyTau0_lt_min hc hκ) hτ
    exact mul_pos hpre hf

/-- `greedyM c κ` is strictly decreasing on `[0, greedyTau0 c κ]`. -/
theorem greedyM_strictAntiOn {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) :
    StrictAntiOn (greedyM c κ) (Icc 0 (greedyTau0 c κ)) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _) ?_ ?_
  · intro τ hτ
    have hτlt : τ < min (1 / 2) κ := lt_of_le_of_lt hτ.2 (greedyTau0_lt_min hc hκ)
    exact (hasDerivAt_greedyM hc hκ (lt_of_lt_of_le hτlt (min_le_left _ _))
      (lt_of_lt_of_le hτlt (min_le_right _ _))).continuousAt.continuousWithinAt
  · intro τ hτ
    rw [interior_Icc] at hτ
    have hτlt : τ < min (1 / 2) κ := lt_trans hτ.2 (greedyTau0_lt_min hc hκ)
    have hτ1 : τ < 1 / 2 := lt_of_lt_of_le hτlt (min_le_left _ _)
    have hτ2 : τ < κ := lt_of_lt_of_le hτlt (min_le_right _ _)
    rw [(hasDerivAt_greedyM hc hκ hτ1 hτ2).deriv, greedyODEF_apply]
    have hMpos : 0 < greedyM c κ τ := greedyM_pos_of_lt_greedyTau0 hc hκ hτ.1.le hτ.2
    have h1 : 0 < 1 - 2 * τ := by linarith
    have h2 : 0 < κ - τ := by linarith
    have h4 : 0 < 4 * greedyM c κ τ / (1 - 2 * τ) := by positivity
    have h5 : 0 < greedyM c κ τ / (κ - τ) := by positivity
    linarith

/-- On `[0, greedyTau0 c κ]`, `greedyM c κ τ ≤ c / 2`. -/
theorem greedyM_le_c_half {c κ : ℝ} (hc : 0 < c) (hκ : 0 < κ) {τ : ℝ}
    (h0 : 0 ≤ τ) (hτ : τ ≤ greedyTau0 c κ) : greedyM c κ τ ≤ c / 2 := by
  rw [← greedyM_zero hc hκ]
  exact (greedyM_strictAntiOn hc hκ).antitoneOn ⟨le_rfl, (greedyTau0_pos hc hκ).le⟩ ⟨h0, hτ⟩ h0

/-! ### Asymptotics near `κ = 1 / 2` (Lemma `\ref{k1/2}`) -/

private lemma hasDerivAt_poly_sub_log (a : ℝ) {t : ℝ} (ht : 0 < 1 + t) :
    HasDerivAt (fun s : ℝ ↦ s - s ^ 2 / 2 + a * s ^ 3 - Real.log (1 + s))
      (1 - t + 3 * a * t ^ 2 - (1 + t)⁻¹) t := by
  have hs2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
    convert (hasDerivAt_pow 2 t).div_const 2 using 1
    ring
  have hs3 : HasDerivAt (fun s : ℝ ↦ a * s ^ 3) (3 * a * t ^ 2) t := by
    convert (hasDerivAt_pow 3 t).const_mul a using 1
    ring
  have hlog : HasDerivAt (fun s : ℝ ↦ Real.log (1 + s)) (1 + t)⁻¹ t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 1 + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add 1
    simpa [one_div] using h1.log ht.ne'
  exact (((hasDerivAt_id t).sub hs2).add hs3).sub hlog

private lemma log_one_add_le_sub_sq_div_two_of_neg {x : ℝ} (hx1 : -1 < x) (hx0 : x ≤ 0) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 := by
  set φ : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + 0 * t ^ 3 - Real.log (1 + t)
  have hanti : AntitoneOn φ (Icc x 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_poly_sub_log 0 (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_poly_sub_log 0 (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      rw [(hasDerivAt_poly_sub_log 0 ht1).deriv]
      have heq : 1 - t + 3 * 0 * t ^ 2 - (1 + t)⁻¹ = -(t ^ 2 / (1 + t)) := by
        field_simp [ht1.ne']
        ring
      rw [heq]
      have : 0 ≤ t ^ 2 / (1 + t) := by positivity
      linarith
  have hge : φ 0 ≤ φ x := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have h0 : φ 0 = 0 := by simp [φ]
  dsimp [φ] at hge h0
  linarith

private lemma sub_sq_div_two_le_log_one_add_of_nonneg {x : ℝ} (hx0 : 0 ≤ x) :
    x - x ^ 2 / 2 ≤ Real.log (1 + x) := by
  set φ : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + 0 * t ^ 3 - Real.log (1 + t)
  have hanti : AntitoneOn φ (Icc 0 x) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) ?_ ?_ ?_
    · intro t ht
      exact (hasDerivAt_poly_sub_log 0 (by linarith [ht.1])).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_poly_sub_log 0 (by linarith [ht.1])).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht1 : 0 < 1 + t := by linarith [ht.1]
      rw [(hasDerivAt_poly_sub_log 0 ht1).deriv]
      have heq : 1 - t + 3 * 0 * t ^ 2 - (1 + t)⁻¹ = -(t ^ 2 / (1 + t)) := by
        field_simp [ht1.ne']
        ring
      rw [heq]
      have : 0 ≤ t ^ 2 / (1 + t) := by positivity
      linarith
  have hle : φ x ≤ φ 0 := hanti ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
  have h0 : φ 0 = 0 := by simp [φ]
  dsimp [φ] at hle h0
  linarith

private lemma abs_log_one_add_sub_quadratic {x : ℝ} (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - (x - x ^ 2 / 2)| ≤ 2 / 3 * |x| ^ 3 := by
  have hx' := abs_le.mp hx
  rcases le_or_gt 0 x with hx0 | hx0
  · have hlo := sub_sq_div_two_le_log_one_add_of_nonneg hx0
    set ψ : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + (1 / 3) * t ^ 3 - Real.log (1 + t)
    have hmono : MonotoneOn ψ (Icc 0 x) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro t ht
        exact (hasDerivAt_poly_sub_log (1 / 3) (by linarith [ht.1])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_poly_sub_log (1 / 3)
          (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : 0 < 1 + t := by linarith [ht.1]
        rw [(hasDerivAt_poly_sub_log (1 / 3) ht1).deriv]
        have heq : 1 - t + 3 * (1 / 3) * t ^ 2 - (1 + t)⁻¹ = t ^ 3 / (1 + t) := by
          field_simp [ht1.ne']
          ring
        rw [heq]
        have ht0 : 0 ≤ t := ht.1.le
        positivity
    have hhi : ψ 0 ≤ ψ x := hmono ⟨le_rfl, hx0⟩ ⟨hx0, le_rfl⟩ hx0
    have h0 : ψ 0 = 0 := by simp [ψ]
    dsimp [ψ] at hhi h0
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hx0]
    have hx3 : 0 ≤ x ^ 3 := by positivity
    linarith
  · have hhi := log_one_add_le_sub_sq_div_two_of_neg (by linarith) hx0.le
    set ψ : ℝ → ℝ := fun t ↦ t - t ^ 2 / 2 + (2 / 3) * t ^ 3 - Real.log (1 + t)
    have hmono : MonotoneOn ψ (Icc x 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
      · intro t ht
        exact (hasDerivAt_poly_sub_log (2 / 3) (by linarith [ht.1])).continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        exact (hasDerivAt_poly_sub_log (2 / 3)
          (by linarith [ht.1])).differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Icc] at ht
        have ht1 : 0 < 1 + t := by linarith [ht.1]
        rw [(hasDerivAt_poly_sub_log (2 / 3) ht1).deriv]
        have heq : 1 - t + 3 * (2 / 3) * t ^ 2 - (1 + t)⁻¹ = t ^ 2 * (1 + 2 * t) / (1 + t) := by
          field_simp [ht1.ne']
          ring
        rw [heq]
        have h12 : 0 ≤ 1 + 2 * t := by linarith [ht.1]
        positivity
    have hlo : ψ x ≤ ψ 0 := hmono ⟨le_rfl, hx0.le⟩ ⟨hx0.le, le_rfl⟩ hx0.le
    have h0 : ψ 0 = 0 := by simp [ψ]
    dsimp [ψ] at hlo h0
    rw [abs_of_nonpos (by linarith), abs_of_neg hx0]
    have : (-x) ^ 3 = -(x ^ 3) := by ring
    linarith

private lemma sub_log_one_add_strictMonoOn_Ici :
    StrictMonoOn (fun h : ℝ ↦ h - Real.log (1 + h)) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro h hh
    have h1 : 0 < 1 + h := by linarith [mem_Ici.mp hh]
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + h)⁻¹ h := by
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 h := by
        simpa using (hasDerivAt_id h).const_add 1
      simpa [one_div] using hadd.log h1.ne'
    have hd : HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (1 - (1 + h)⁻¹) h :=
      (hasDerivAt_id h).sub hlog
    exact hd.continuousAt.continuousWithinAt
  · intro h hh
    rw [interior_Ici] at hh
    have h0 : 0 < h := hh
    have h1 : 0 < 1 + h := by linarith
    have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 + h)⁻¹ h := by
      have hadd : HasDerivAt (fun t : ℝ ↦ 1 + t) 1 h := by
        simpa using (hasDerivAt_id h).const_add 1
      simpa [one_div] using hadd.log h1.ne'
    have hd : HasDerivAt (fun t : ℝ ↦ t - Real.log (1 + t)) (1 - (1 + h)⁻¹) h :=
      (hasDerivAt_id h).sub hlog
    rw [hd.deriv]
    have heq : 1 - (1 + h)⁻¹ = h / (1 + h) := by field_simp [h1.ne']; ring
    rw [heq]
    positivity

/-- Lemma `\ref{k1/2}` (`main.tex:456-503`): quantitative `O(|ε|)` convergence of `greedyTau0`
at `κ = (1 + ε) / 2` as `ε → 0`. -/
theorem lemma_k_near_half {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∃ ε₀ > 0, ε₀ < 1 / 2 ∧
      ∀ ε : ℝ, 0 < |ε| → |ε| ≤ ε₀ →
        |Real.sqrt (2 * c + 1) * (1 - 2 * greedyTau0 c ((1 + ε) / 2)) - 1| ≤ C * |ε| := by
  set s : ℝ := Real.sqrt (2 * c + 1)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by linarith)
  have hs_sq : s ^ 2 = 2 * c + 1 := Real.sq_sqrt (by linarith)
  set ε₀ : ℝ := min (1 / 4) (1 / (6 * s))
  have hε₀_pos : 0 < ε₀ := lt_min (by norm_num) (by positivity)
  have hε₀_lt : ε₀ < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  set C : ℝ := 3 * (4 * c + 4 / 3 + 36 * s ^ 3) / (2 * c + 1)
  have hC_pos : 0 < C := by positivity
  refine ⟨C, hC_pos, ε₀, hε₀_pos, hε₀_lt, ?_⟩
  intro ε hε_pos hε_le
  have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
  have hε_half : |ε| ≤ 1 / 2 := le_trans hε_le (le_trans (min_le_left _ _) (by norm_num))
  have hε_bound : |ε| ≤ 1 / (6 * s) := le_trans hε_le (min_le_right _ _)
  have hε_abs := abs_le.mp hε_half
  set κ : ℝ := (1 + ε) / 2
  have hκ_pos : 0 < κ := by dsimp [κ]; linarith
  have hκ_ne : κ ≠ 1 / 2 := by
    intro h0
    apply hε_ne
    dsimp [κ] at h0
    linarith
  set τ₀ : ℝ := greedyTau0 c κ
  have h12_pos : 0 < 1 - 2 * τ₀ := by linarith [greedyTau0_lt_half hc hκ_pos]
  have hκτ_pos : 0 < κ - τ₀ := by linarith [greedyTau0_lt_kappa hc hκ_pos]
  set h : ℝ := ε / (1 - 2 * τ₀)
  set α : ℝ := c * ε ^ 2 / (1 + ε) + ε - Real.log (1 + ε)
  have h1h_eq : 1 + h = 2 * (κ - τ₀) / (1 - 2 * τ₀) := by
    dsimp [h, κ]
    field_simp [h12_pos.ne']
    ring
  have h1h_pos : 0 < 1 + h := by
    rw [h1h_eq]
    positivity
  have h1e_pos : 0 < 1 + ε := by linarith
  have hα_eq : h - Real.log (1 + h) = α := by
    have hf0 := greedyFκ_greedyTau0 hc hκ_pos hκ_ne
    dsimp [greedyFκ] at hf0
    have h2k : 2 * κ - 1 = ε := by dsimp [κ]; ring
    have h2k' : 2 * κ = 1 + ε := by dsimp [κ]; ring
    have harg : (κ - τ₀) / (κ * (1 - 2 * τ₀)) = (1 + h) / (1 + ε) := by
      rw [h1h_eq]
      dsimp [κ]
      field_simp [h12_pos.ne', h1e_pos.ne']
    have hlin : 2 * (2 * κ - 1) * τ₀ / (1 - 2 * τ₀) = h - ε := by
      rw [h2k]
      dsimp [h]
      field_simp [h12_pos.ne']
      ring
    rw [h2k, h2k', harg, Real.log_div h1h_pos.ne' h1e_pos.ne'] at hf0
    rw [h2k] at hlin
    dsimp [α]
    linarith
  have hlogε := abs_log_one_add_sub_quadratic hε_half
  have hlogε_bounds := abs_le.mp hlogε
  have hε_cube : |ε| ^ 3 ≤ 1 / 2 * ε ^ 2 := by
    have hsq : |ε| ^ 2 = ε ^ 2 := sq_abs ε
    calc |ε| ^ 3 = |ε| * |ε| ^ 2 := by ring
      _ ≤ 1 / 2 * |ε| ^ 2 := by gcongr
      _ = 1 / 2 * ε ^ 2 := by rw [hsq]
  have hcε2_nn : 0 ≤ c * ε ^ 2 := by positivity
  have hα_lo : (1 / 6) * (2 * c + 1) * ε ^ 2 ≤ α := by
    have hc_lo : (2 / 3) * c * ε ^ 2 ≤ c * ε ^ 2 / (1 + ε) := by
      rw [le_div_iff₀ h1e_pos]
      nlinarith only [hcε2_nn, hε_abs.2]
    dsimp [α]
    linarith only [hlogε_bounds.2, hε_cube, hc_lo, hcε2_nn]
  have hα_hi : α ≤ (2 * c + 1) * ε ^ 2 := by
    have hc_hi : c * ε ^ 2 / (1 + ε) ≤ 2 * c * ε ^ 2 := by
      rw [div_le_iff₀ h1e_pos]
      nlinarith only [hcε2_nn, hε_abs.1]
    have hsq_nn : 0 ≤ ε ^ 2 := sq_nonneg ε
    dsimp [α]
    linarith only [hlogε_bounds.1, hε_cube, hc_hi, hcε2_nn, hsq_nn]
  have hα_small : α ≤ 1 / 36 := by
    have h1 : s * |ε| ≤ 1 / 6 := by
      have := mul_le_mul_of_nonneg_left hε_bound hs_pos.le
      have hne : s ≠ 0 := hs_pos.ne'
      calc s * |ε| ≤ s * (1 / (6 * s)) := this
        _ = 1 / 6 := by field_simp [hne]
    have hsε : (s * |ε|) ^ 2 ≤ (1 / 6) ^ 2 := by
      have hnn : 0 ≤ s * |ε| := mul_nonneg hs_pos.le (abs_nonneg ε)
      nlinarith only [h1, hnn]
    have h2 : (2 * c + 1) * ε ^ 2 = (s * |ε|) ^ 2 := by
      rw [mul_pow, hs_sq, sq_abs]
    linarith only [hα_hi, hsε, h2]
  have hh_half : |h| ≤ 1 / 2 := by
    rcases le_or_gt 0 h with hh0 | hh0
    · rw [abs_of_nonneg hh0]
      by_contra hgt
      push Not at hgt
      have hq : (1 / 2 : ℝ) - Real.log (1 + 1 / 2) < h - Real.log (1 + h) :=
        sub_log_one_add_strictMonoOn_Ici (by norm_num) hh0 hgt
      have hlog12 := (abs_le.mp (abs_log_one_add_sub_quadratic (x := 1 / 2) (by norm_num))).2
      rw [hα_eq] at hq
      norm_num at hq hlog12
      linarith only [hq, hlog12, hα_small]
    · rw [abs_of_neg hh0]
      have hle := log_one_add_le_sub_sq_div_two_of_neg (by linarith) hh0.le
      have hsq : h ^ 2 / 2 ≤ α := by linarith only [hα_eq, hle]
      nlinarith only [hsq, hα_small, hh0]
  have hlogh := abs_log_one_add_sub_quadratic hh_half
  have hlogh_bounds := abs_le.mp hlogh
  have hh_cube : |h| ^ 3 ≤ 1 / 2 * h ^ 2 := by
    have hsq : |h| ^ 2 = h ^ 2 := sq_abs h
    calc |h| ^ 3 = |h| * |h| ^ 2 := by ring
      _ ≤ 1 / 2 * |h| ^ 2 := by gcongr
      _ = 1 / 2 * h ^ 2 := by rw [hsq]
  have hh_sq_lo : (1 / 5) * (2 * c + 1) * ε ^ 2 ≤ h ^ 2 := by
    have h1 : α ≤ (5 / 6) * h ^ 2 := by linarith only [hα_eq, hlogh_bounds.1, hh_cube]
    linarith only [hα_lo, h1]
  have hh_sq_hi : h ^ 2 ≤ 6 * (2 * c + 1) * ε ^ 2 := by
    have h1 : (1 / 6) * h ^ 2 ≤ α := by linarith only [hα_eq, hlogh_bounds.2, hh_cube]
    linarith only [hα_hi, h1]
  have hh_abs_lo : (1 / 3) * s * |ε| ≤ |h| := by
    have hsq_eq : ((1 / 3) * s * |ε|) ^ 2 = (1 / 9) * (2 * c + 1) * ε ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq, sq_abs]; ring
    have h1 : ((1 / 3) * s * |ε|) ^ 2 ≤ |h| ^ 2 := by
      rw [sq_abs, hsq_eq]
      have hnn : 0 ≤ (2 * c + 1) * ε ^ 2 := by positivity
      linarith only [hh_sq_lo, hnn]
    have hnn1 : 0 ≤ (1 / 3) * s * |ε| := by positivity
    have hnn2 : 0 ≤ |h| := abs_nonneg h
    nlinarith only [h1, hnn1, hnn2]
  have hh_abs_hi : |h| ≤ 3 * s * |ε| := by
    have hsq_eq : (3 * s * |ε|) ^ 2 = 9 * (2 * c + 1) * ε ^ 2 := by
      rw [mul_pow, mul_pow, hs_sq, sq_abs]; ring
    have h1 : |h| ^ 2 ≤ (3 * s * |ε|) ^ 2 := by
      rw [sq_abs, hsq_eq]
      have hnn : 0 ≤ (2 * c + 1) * ε ^ 2 := by positivity
      linarith only [hh_sq_hi, hnn]
    have hnn1 : 0 ≤ 3 * s * |ε| := by positivity
    have hnn2 : 0 ≤ |h| := abs_nonneg h
    nlinarith only [h1, hnn1, hnn2]
  have hh_pos : 0 < |h| := lt_of_lt_of_le (by positivity) hh_abs_lo
  have hdiff1 : |2 * α - (2 * c + 1) * ε ^ 2| ≤ (4 * c + 4 / 3) * |ε| ^ 3 := by
    have hsplit : 2 * α - (2 * c + 1) * ε ^ 2 =
        -(2 * c * ε ^ 3 / (1 + ε)) - 2 * (Real.log (1 + ε) - (ε - ε ^ 2 / 2)) := by
      dsimp [α]
      field_simp [h1e_pos.ne']
      ring
    rw [hsplit]
    have h1 : |-(2 * c * ε ^ 3 / (1 + ε))| ≤ 4 * c * |ε| ^ 3 := by
      rw [abs_neg, abs_div, abs_of_pos h1e_pos, abs_mul, abs_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_pos hc, abs_pow]
      rw [div_le_iff₀ h1e_pos]
      have hnn : 0 ≤ c * |ε| ^ 3 := by positivity
      nlinarith [hε_abs.1]
    have h2 : |2 * (Real.log (1 + ε) - (ε - ε ^ 2 / 2))| ≤ (4 / 3) * |ε| ^ 3 := by
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    calc |-(2 * c * ε ^ 3 / (1 + ε)) - 2 * (Real.log (1 + ε) - (ε - ε ^ 2 / 2))|
        ≤ |-(2 * c * ε ^ 3 / (1 + ε))| + |2 * (Real.log (1 + ε) - (ε - ε ^ 2 / 2))| :=
          abs_sub _ _
      _ ≤ 4 * c * |ε| ^ 3 + (4 / 3) * |ε| ^ 3 := add_le_add h1 h2
      _ = (4 * c + 4 / 3) * |ε| ^ 3 := by ring
  have hdiff2 : |2 * α - h ^ 2| ≤ 36 * s ^ 3 * |ε| ^ 3 := by
    have heq : 2 * α - h ^ 2 = -2 * (Real.log (1 + h) - (h - h ^ 2 / 2)) := by linarith
    rw [heq, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hc3 : |h| ^ 3 ≤ (3 * s * |ε|) ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg h) hh_abs_hi 3
    calc 2 * |Real.log (1 + h) - (h - h ^ 2 / 2)|
        ≤ 2 * (2 / 3 * |h| ^ 3) := by linarith
      _ ≤ (4 / 3) * (3 * s * |ε|) ^ 3 := by linarith
      _ = 36 * s ^ 3 * |ε| ^ 3 := by ring
  have hnum : |(2 * c + 1) * ε ^ 2 - h ^ 2| ≤ (4 * c + 4 / 3 + 36 * s ^ 3) * |ε| ^ 3 := by
    calc |(2 * c + 1) * ε ^ 2 - h ^ 2|
        = |((2 * c + 1) * ε ^ 2 - 2 * α) + (2 * α - h ^ 2)| := by ring_nf
      _ ≤ |(2 * c + 1) * ε ^ 2 - 2 * α| + |2 * α - h ^ 2| := abs_add_le _ _
      _ = |2 * α - (2 * c + 1) * ε ^ 2| + |2 * α - h ^ 2| := by rw [abs_sub_comm]
      _ ≤ (4 * c + 4 / 3) * |ε| ^ 3 + 36 * s ^ 3 * |ε| ^ 3 := add_le_add hdiff1 hdiff2
      _ = (4 * c + 4 / 3 + 36 * s ^ 3) * |ε| ^ 3 := by ring
  have hsame : |s * ε + h| = s * |ε| + |h| := by
    rcases le_or_gt 0 ε with hε0 | hε0
    · have hh0 : 0 ≤ h := div_nonneg hε0 h12_pos.le
      rw [abs_of_nonneg (by positivity), abs_of_nonneg hε0, abs_of_nonneg hh0]
    · have hh0 : h ≤ 0 := div_nonpos_of_nonpos_of_nonneg hε0.le h12_pos.le
      have hsε0 : s * ε ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs_pos.le hε0.le
      rw [abs_of_nonpos (by linarith), abs_of_neg hε0, abs_of_nonpos hh0]
      ring
  have hsh_pos : 0 < |s * ε + h| := by rw [hsame]; positivity
  have hratio : |s * (1 - 2 * τ₀) - 1| =
      |(2 * c + 1) * ε ^ 2 - h ^ 2| / (|h| * (s * |ε| + |h|)) := by
    have h1 : s * (1 - 2 * τ₀) - 1 = (s * ε - h) / h := by
      dsimp [h]
      field_simp [h12_pos.ne', hε_ne]
    rw [h1, abs_div, ← hsame, ← abs_mul]
    have h2 : (s * ε - h) * (s * ε + h) = (2 * c + 1) * ε ^ 2 - h ^ 2 := by
      calc (s * ε - h) * (s * ε + h) = s ^ 2 * ε ^ 2 - h ^ 2 := by ring
        _ = (2 * c + 1) * ε ^ 2 - h ^ 2 := by rw [hs_sq]
    have hne : |s * ε + h| ≠ 0 := hsh_pos.ne'
    rw [← mul_div_mul_right _ _ hne, ← abs_mul, h2, abs_mul, mul_comm |h| _]
  rw [hratio]
  have hden : (1 / 3) * (2 * c + 1) * ε ^ 2 ≤ |h| * (s * |ε| + |h|) := by
    have h1 : (1 / 3) * s * |ε| * (s * |ε|) ≤ |h| * (s * |ε| + |h|) := by
      have h2 : s * |ε| ≤ s * |ε| + |h| := by linarith [abs_nonneg h]
      exact mul_le_mul hh_abs_lo h2 (by positivity) (abs_nonneg h)
    have h3 : (1 / 3) * s * |ε| * (s * |ε|) = (1 / 3) * (2 * c + 1) * ε ^ 2 := by
      calc (1 / 3) * s * |ε| * (s * |ε|) = (1 / 3) * s ^ 2 * |ε| ^ 2 := by ring
        _ = (1 / 3) * (2 * c + 1) * ε ^ 2 := by rw [hs_sq, sq_abs]
    linarith
  have hden_pos : 0 < (1 / 3) * (2 * c + 1) * ε ^ 2 := by positivity
  calc |(2 * c + 1) * ε ^ 2 - h ^ 2| / (|h| * (s * |ε| + |h|))
      ≤ ((4 * c + 4 / 3 + 36 * s ^ 3) * |ε| ^ 3) / ((1 / 3) * (2 * c + 1) * ε ^ 2) :=
        div_le_div₀ (by positivity) hnum hden_pos hden
    _ = C * |ε| := by
      have h2c1 : 2 * c + 1 ≠ 0 := by linarith
      have hsq : |ε| ^ 3 = ε ^ 2 * |ε| := by rw [← sq_abs ε]; ring
      rw [hsq]
      dsimp [C]
      field_simp [h2c1, hε_ne]

/-- Big-O formulation of Lemma `\ref{k1/2}` (`main.tex:456-503`). -/
theorem lemma_k_near_half_isBigO {c : ℝ} (hc : 0 < c) :
    (fun ε ↦ Real.sqrt (2 * c + 1) * (1 - 2 * greedyTau0 c ((1 + ε) / 2)) - 1)
      =O[𝓝[≠] 0] id := by
  obtain ⟨C, _, ε₀, hε₀_pos, _, hbound⟩ := lemma_k_near_half hc
  rw [Asymptotics.isBigO_iff]
  refine ⟨C, ?_⟩
  have h1 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), ε ≠ 0 := self_mem_nhdsWithin
  have h2 : ∀ᶠ ε in 𝓝[≠] (0 : ℝ), |ε| ≤ ε₀ := by
    have hmem : Metric.closedBall (0 : ℝ) ε₀ ∈ 𝓝 (0 : ℝ) := Metric.closedBall_mem_nhds 0 hε₀_pos
    filter_upwards [nhdsWithin_le_nhds hmem] with ε hε
    simpa [Real.dist_eq] using hε
  filter_upwards [h1, h2] with ε hne hle
  simpa [Real.norm_eq_abs] using hbound ε (abs_pos.mpr hne) hle

/-! ### Large-`κ` asymptotics (Lemma `\ref{krai}`) -/

private lemma g_large_strictMonoOn {κ β : ℝ} (hκ : 1 ≤ κ) :
    StrictMonoOn (fun z : ℝ ↦ z - β - Real.log z / (2 * κ)) (Ici 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 1) ?_ ?_
  · intro z hz
    have hz1 : 0 < z := by linarith [mem_Ici.mp hz]
    have hd : HasDerivAt (fun t ↦ t - β - Real.log t / (2 * κ)) (1 - 1 / (2 * κ * z)) z := by
      have h1 : HasDerivAt (fun t ↦ t - β) 1 z := (hasDerivAt_id z).sub_const β
      have h2 : HasDerivAt (fun t ↦ Real.log t / (2 * κ)) (z⁻¹ / (2 * κ)) z :=
        (Real.hasDerivAt_log hz1.ne').div_const (2 * κ)
      convert h1.sub h2 using 1
      field_simp [hz1.ne', show (2 : ℝ) * κ ≠ 0 by linarith]
    exact hd.continuousAt.continuousWithinAt
  · intro z hz
    rw [interior_Ici] at hz
    have hz1 : 1 < z := hz
    have hz0 : 0 < z := by linarith
    have hd : HasDerivAt (fun t ↦ t - β - Real.log t / (2 * κ)) (1 - 1 / (2 * κ * z)) z := by
      have h1 : HasDerivAt (fun t ↦ t - β) 1 z := (hasDerivAt_id z).sub_const β
      have h2 : HasDerivAt (fun t ↦ Real.log t / (2 * κ)) (z⁻¹ / (2 * κ)) z :=
        (Real.hasDerivAt_log hz0.ne').div_const (2 * κ)
      convert h1.sub h2 using 1
      field_simp [hz0.ne', show (2 : ℝ) * κ ≠ 0 by linarith]
    rw [hd.deriv]
    have h2kz : 1 < 2 * κ * z := by nlinarith
    have hlt : 1 / (2 * κ * z) < 1 := (div_lt_one (by linarith)).mpr h2kz
    linarith

/-- Strengthened Lemma `\ref{krai}` holding for all `c > 0` and `κ ≥ 1`, with explicit error
bound `|r| ≤ c / κ ^ 2`. -/
theorem lemma_k_large_all {c κ : ℝ} (hc : 0 < c) (hκ : 1 ≤ κ) :
    let r := 1 / (1 - 2 * greedyTau0 c κ) -
      (c + 1 - c / (2 * κ) + Real.log (c + 1) / (2 * κ - 1))
    greedyTau0 c κ = (1 - 1 / (c + 1 - c / (2 * κ) +
      Real.log (c + 1) / (2 * κ - 1) + r)) / 2 ∧
      |r| ≤ c / κ ^ 2 := by
  intro r
  have hκ0 : 0 < κ := by linarith
  have hκ_ne : κ ≠ 1 / 2 := by linarith
  have h2k1 : 0 < 2 * κ - 1 := by linarith
  set τ₀ := greedyTau0 c κ
  have h12 : 0 < 1 - 2 * τ₀ := by linarith [greedyTau0_lt_half hc hκ0]
  have hτ0_pos : 0 < τ₀ := greedyTau0_pos hc hκ0
  have hκτ : 0 < κ - τ₀ := by linarith [greedyTau0_lt_kappa hc hκ0]
  set z₀ : ℝ := (κ - τ₀) / (κ * (1 - 2 * τ₀))
  set β : ℝ := c * ((2 * κ - 1) / (2 * κ)) ^ 2 + 1
  have hz₀_gt1 : 1 < z₀ := by
    dsimp [z₀]
    rw [one_lt_div (by positivity)]
    nlinarith
  have hβ_gt1 : 1 < β := by
    dsimp [β]
    have : 0 < c * ((2 * κ - 1) / (2 * κ)) ^ 2 := by positivity
    linarith
  have hg_zero : z₀ - β - Real.log z₀ / (2 * κ) = 0 := by
    have hf0 := greedyFκ_greedyTau0 hc hκ0 hκ_ne
    dsimp [greedyFκ] at hf0
    have halg : 2 * (2 * κ - 1) * τ₀ / (1 - 2 * τ₀) = 2 * κ * (z₀ - 1) := by
      dsimp [z₀]
      field_simp [h12.ne', hκ0.ne']
      ring
    rw [halg] at hf0
    have hcoeff : c * (2 * κ - 1) ^ 2 / (2 * κ) = 2 * κ * (β - 1) := by
      dsimp [β]
      field_simp [hκ0.ne']
      ring
    have h2k0 : (2 * κ : ℝ) ≠ 0 := by linarith
    have hmul : 2 * κ * (z₀ - β - Real.log z₀ / (2 * κ)) = 0 := by
      have : 2 * κ * (z₀ - β - Real.log z₀ / (2 * κ)) =
          -(c * (2 * κ - 1) ^ 2 / (2 * κ) + Real.log z₀ - 2 * κ * (z₀ - 1)) := by
        rw [hcoeff]
        field_simp [h2k0]
        ring
      rw [this]
      linarith
    exact (mul_eq_zero.mp hmul).resolve_left h2k0
  have hinv_eq : 1 / (1 - 2 * τ₀) = c + 1 - c / (2 * κ) + Real.log z₀ / (2 * κ - 1) := by
    have h2kz : 2 * κ * z₀ - 1 = (2 * κ - 1) / (1 - 2 * τ₀) := by
      dsimp [z₀]
      field_simp [h12.ne', hκ0.ne']
      ring
    have hz_eq : 2 * κ * z₀ = 2 * κ * β + Real.log z₀ := by
      have h2k0 : (2 * κ : ℝ) ≠ 0 := by linarith
      field_simp [h2k0] at hg_zero
      linarith
    have h2kβ : 2 * κ * β - 1 = (2 * κ - 1) * (c + 1 - c / (2 * κ)) := by
      dsimp [β]
      field_simp [hκ0.ne']
      ring
    have h1 : (2 * κ - 1) / (1 - 2 * τ₀) =
        (2 * κ - 1) * (c + 1 - c / (2 * κ)) + Real.log z₀ := by
      linarith [h2kz, hz_eq, h2kβ]
    field_simp [h12.ne', h2k1.ne', hκ0.ne'] at h1 ⊢
    linarith
  have hr_eq : r = (Real.log z₀ - Real.log (c + 1)) / (2 * κ - 1) := by
    dsimp [r]
    rw [hinv_eq]
    ring
  have hmono := g_large_strictMonoOn (β := β) hκ
  have hβ_lt_z₀ : β < z₀ := by
    by_contra hle
    push Not at hle
    have h1 : z₀ - β - Real.log z₀ / (2 * κ) ≤ β - β - Real.log β / (2 * κ) :=
      hmono.monotoneOn hz₀_gt1.le hβ_gt1.le hle
    have hlogβ : 0 < Real.log β := Real.log_pos hβ_gt1
    have hneg : β - β - Real.log β / (2 * κ) < 0 := by
      have : 0 < Real.log β / (2 * κ) := by positivity
      linarith
    linarith
  have hz₀_lt_c1 : z₀ < c + 1 := by
    by_contra hle
    push Not at hle
    have h1 : c + 1 - β - Real.log (c + 1) / (2 * κ) ≤ z₀ - β - Real.log z₀ / (2 * κ) :=
      hmono.monotoneOn (show (1 : ℝ) ≤ c + 1 by linarith) hz₀_gt1.le hle
    have hlogc : Real.log (c + 1) ≤ c := by
      linarith [Real.log_le_sub_one_of_pos (by linarith : (0 : ℝ) < c + 1)]
    have hdiff : c + 1 - β = c * (4 * κ - 1) / (4 * κ ^ 2) := by
      dsimp [β]
      field_simp [hκ0.ne']
      ring
    have hpos : 0 < c + 1 - β - Real.log (c + 1) / (2 * κ) := by
      rw [hdiff]
      have h4 : c / (2 * κ) < c * (4 * κ - 1) / (4 * κ ^ 2) := by
        rw [div_lt_div_iff₀ (by positivity) (by positivity)]
        have hck : 0 < c * κ := mul_pos hc hκ0
        nlinarith
      have h5 : Real.log (c + 1) / (2 * κ) ≤ c / (2 * κ) :=
        div_le_div_of_nonneg_right hlogc (by positivity)
      linarith
    linarith
  refine ⟨?_, ?_⟩
  · have hsum : c + 1 - c / (2 * κ) + Real.log (c + 1) / (2 * κ - 1) + r = 1 / (1 - 2 * τ₀) := by
      dsimp [r]; ring
    rw [hsum, one_div_one_div]
    ring
  · have hlog_hi : Real.log z₀ < Real.log (c + 1) := Real.log_lt_log (by linarith) hz₀_lt_c1
    have hlog_lo : Real.log β < Real.log z₀ := Real.log_lt_log (by linarith) hβ_lt_z₀
    have hr_neg : r < 0 := by
      rw [hr_eq]
      exact div_neg_of_neg_of_pos (by linarith) h2k1
    rw [abs_of_neg hr_neg, hr_eq]
    have hlog_diff : Real.log (c + 1) - Real.log β ≤ c * (4 * κ - 1) / (4 * κ ^ 2) := by
      have h1 : Real.log (c + 1) - Real.log β = Real.log ((c + 1) / β) :=
        (Real.log_div (by linarith) (by linarith)).symm
      rw [h1]
      have h2 : Real.log ((c + 1) / β) ≤ (c + 1) / β - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have h3 : (c + 1) / β - 1 = (c + 1 - β) / β := by
        field_simp [show β ≠ 0 by linarith]
      have h4 : c + 1 - β = c * (4 * κ - 1) / (4 * κ ^ 2) := by
        dsimp [β]
        field_simp [hκ0.ne']
        ring
      have h5 : (c + 1 - β) / β ≤ c + 1 - β := by
        rw [div_le_iff₀ (by linarith)]
        have h4k1 : 0 < 4 * κ - 1 := by linarith
        have hnn : 0 ≤ c + 1 - β := by rw [h4]; positivity
        nlinarith
      linarith
    have hnum_le : -(Real.log z₀ - Real.log (c + 1)) ≤ c * (4 * κ - 1) / (4 * κ ^ 2) := by
      linarith
    have hstep : -((Real.log z₀ - Real.log (c + 1)) / (2 * κ - 1)) ≤
        (c * (4 * κ - 1) / (4 * κ ^ 2)) / (2 * κ - 1) := by
      rw [← neg_div]
      exact div_le_div_of_nonneg_right hnum_le h2k1.le
    refine le_trans hstep ?_
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hck2 : 0 < c * κ ^ 2 := by positivity
    nlinarith

/-- Paper statement of Lemma `\ref{krai}` (`main.tex:505-562`). -/
theorem lemma_k_large {c κ : ℝ} (hκ : 1 ≤ κ)
    (hc : (Real.exp 1 - 1) * (2 * κ / (2 * κ - 1)) ^ 2 ≤ c) :
    let r := 1 / (1 - 2 * greedyTau0 c κ) -
      (c + 1 - c / (2 * κ) + Real.log (c + 1) / (2 * κ - 1))
    greedyTau0 c κ = (1 - 1 / (c + 1 - c / (2 * κ) +
      Real.log (c + 1) / (2 * κ - 1) + r)) / 2 ∧
      |r| ≤ c / κ ^ 2 := by
  have he : 1 < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
    linarith
  have h2k1 : 0 < 2 * κ - 1 := by linarith
  have hc_pos : 0 < c := by
    have hpos : 0 < (Real.exp 1 - 1) * (2 * κ / (2 * κ - 1)) ^ 2 := by
      have : 0 < Real.exp 1 - 1 := by linarith
      have : 0 < 2 * κ := by linarith
      positivity
    linarith
  exact lemma_k_large_all hc_pos hκ

/-- As `κ → +∞`, `greedyTau0 c κ → (1 - 1 / (c + 1)) / 2 = c / (2 * (c + 1))`. -/
theorem tendsto_greedyTau0_atTop {c : ℝ} (hc : 0 < c) :
    Tendsto (fun κ ↦ greedyTau0 c κ) atTop (𝓝 ((1 - 1 / (c + 1)) / 2)) := by
  set r : ℝ → ℝ := fun κ ↦ 1 / (1 - 2 * greedyTau0 c κ) -
    (c + 1 - c / (2 * κ) + Real.log (c + 1) / (2 * κ - 1))
  have hr_tend : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun κ ↦ c / κ ^ 2) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
      simpa [r, Real.norm_eq_abs] using (lemma_k_large_all hc hκ).2
    · have hsq : Tendsto (fun κ : ℝ ↦ κ ^ 2) atTop atTop :=
        tendsto_pow_atTop (by norm_num : 2 ≠ 0)
      simpa using tendsto_const_nhds.div_atTop hsq
  have h1 : Tendsto (fun κ : ℝ ↦ c / (2 * κ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num))
  have h2 : Tendsto (fun κ : ℝ ↦ Real.log (c + 1) / (2 * κ - 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_id.const_mul_atTop (by norm_num)).atTop_add tendsto_const_nhds)
  have hden : Tendsto (fun κ : ℝ ↦ c + 1 - c / (2 * κ) +
      Real.log (c + 1) / (2 * κ - 1) + r κ) atTop (𝓝 (c + 1)) := by
    have h := (((tendsto_const_nhds (x := c + 1)).sub h1).add h2).add hr_tend
    simpa using h
  have hmain : Tendsto (fun κ : ℝ ↦ (1 - 1 / (c + 1 - c / (2 * κ) +
      Real.log (c + 1) / (2 * κ - 1) + r κ)) / 2) atTop (𝓝 ((1 - 1 / (c + 1)) / 2)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div hden (by linarith))).div_const 2
  refine hmain.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with κ hκ
  exact ((lemma_k_large_all hc hκ).1).symm

/-! ### Small-`κ` asymptotics (Lemma `\ref{k->0}`) -/

/-- Lemma `\ref{k->0}` (`main.tex:564-584`): two-sided exponential bounds on `greedyTau0 c κ`
for `c > 5` and `0 < κ < 1 / (2 * c)`. -/
theorem lemma_k_small {c κ : ℝ} (hc : 5 < c) (hκ0 : 0 < κ) (hκ : κ < 1 / (2 * c)) :
    κ * (1 - Real.exp (-c / (2 * κ) + 2 * c)) < greedyTau0 c κ ∧
      greedyTau0 c κ < κ * (1 - Real.exp (-c / (2 * κ))) := by
  have hc0 : 0 < c := by linarith
  have h2cκ : 2 * c * κ < 1 := by
    have h := (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * c)).mp hκ
    linarith
  have hκ_lt : κ < 1 / 10 := by nlinarith
  have hκ_half : κ < 1 / 2 := by linarith
  have hκ_ne : κ ≠ 1 / 2 := hκ_half.ne
  have hmin : min (1 / 2) κ = κ := min_eq_right hκ_half.le
  have hanti := greedyFκ_strictAntiOn (c := c) hκ0 hκ_ne
  have hf_eval : ∀ ε : ℝ,
      let τ := κ * (1 - Real.exp (-c / (2 * κ) + ε))
      τ < 1 / 2 →
      greedyFκ c κ τ = ε - 2 * c + 2 * c * κ - Real.log (1 - 2 * τ) +
        2 * (1 - 2 * κ) * τ / (1 - 2 * τ) := by
    intro ε τ hτ
    have h12 : 0 < 1 - 2 * τ := by linarith
    have hexp : 0 < Real.exp (-c / (2 * κ) + ε) := Real.exp_pos _
    have hκτ : κ - τ = κ * Real.exp (-c / (2 * κ) + ε) := by dsimp [τ]; ring
    have hfrac : (κ - τ) / (κ * (1 - 2 * τ)) = Real.exp (-c / (2 * κ) + ε) / (1 - 2 * τ) := by
      rw [hκτ]
      field_simp [hκ0.ne', h12.ne']
    dsimp [greedyFκ]
    rw [hfrac, Real.log_div hexp.ne' h12.ne', Real.log_exp]
    have hpoly : c * (2 * κ - 1) ^ 2 / (2 * κ) = c / (2 * κ) - 2 * c + 2 * c * κ := by
      field_simp [hκ0.ne']
      ring
    rw [hpoly]
    ring
  set τ₁ := κ * (1 - Real.exp (-c / (2 * κ) + 2 * c))
  have hτ₁_lt : τ₁ < κ := by
    dsimp [τ₁]
    have : 0 < Real.exp (-c / (2 * κ) + 2 * c) := Real.exp_pos _
    nlinarith
  have hτ₁_pos : 0 < τ₁ := by
    dsimp [τ₁]
    have hneg : -c / (2 * κ) + 2 * c < 0 := by
      have h1 : 2 * c < c / (2 * κ) := by
        rw [lt_div_iff₀ (by positivity)]
        nlinarith
      rw [neg_div]
      linarith
    have hlt1 : Real.exp (-c / (2 * κ) + 2 * c) < 1 := Real.exp_lt_one_iff.mpr hneg
    nlinarith
  have hf₁_pos : 0 < greedyFκ c κ τ₁ := by
    rw [hf_eval (2 * c) (by linarith)]
    have h12_pos : 0 < 1 - 2 * τ₁ := by linarith
    have h12_lt1 : 1 - 2 * τ₁ < 1 := by linarith
    have hlog_neg : Real.log (1 - 2 * τ₁) < 0 := Real.log_neg h12_pos h12_lt1
    have hrat_pos : 0 < 2 * (1 - 2 * κ) * τ₁ / (1 - 2 * τ₁) := by
      have : 0 < 1 - 2 * κ := by linarith
      positivity
    have h2cκ_pos : 0 < 2 * c * κ := by positivity
    linarith
  set τ₂ := κ * (1 - Real.exp (-c / (2 * κ)))
  have hτ₂_lt : τ₂ < κ := by
    dsimp [τ₂]
    have : 0 < Real.exp (-c / (2 * κ)) := Real.exp_pos _
    nlinarith
  have hτ₂_pos : 0 < τ₂ := by
    dsimp [τ₂]
    have hlt1 : Real.exp (-c / (2 * κ)) < 1 := by
      refine Real.exp_lt_one_iff.mpr ?_
      rw [neg_div]
      have : 0 < c / (2 * κ) := by positivity
      linarith
    nlinarith
  have hf₂_neg : greedyFκ c κ τ₂ < 0 := by
    have h := hf_eval 0 (by simp only [add_zero]; linarith [hτ₂_lt])
    simp only [add_zero] at h
    rw [h]
    have h12_ge : 4 / 5 < 1 - 2 * τ₂ := by linarith
    have h12_pos : 0 < 1 - 2 * τ₂ := by linarith
    have hlog_bound : -Real.log (1 - 2 * τ₂) ≤ 2 * τ₂ / (1 - 2 * τ₂) := by
      have h1 : -Real.log (1 - 2 * τ₂) = Real.log ((1 - 2 * τ₂)⁻¹) := (Real.log_inv _).symm
      rw [h1]
      have h2 := Real.log_le_sub_one_of_pos (inv_pos.mpr h12_pos)
      have h3 : (1 - 2 * τ₂)⁻¹ - 1 = 2 * τ₂ / (1 - 2 * τ₂) := by
        field_simp [h12_pos.ne']
        ring
      linarith
    have hfrac_lt : 2 * τ₂ / (1 - 2 * τ₂) < 1 / 4 := by
      rw [div_lt_iff₀ h12_pos]
      linarith
    have hrat_le : 2 * (1 - 2 * κ) * τ₂ / (1 - 2 * τ₂) ≤ 2 * τ₂ / (1 - 2 * τ₂) := by
      refine div_le_div_of_nonneg_right ?_ h12_pos.le
      nlinarith
    linarith
  have hf0 := greedyFκ_greedyTau0 hc0 hκ0 hκ_ne
  have hτ0_mem : greedyTau0 c κ ∈ Iio (min (1 / 2) κ) := greedyTau0_lt_min hc0 hκ0
  have hτ₁_mem : τ₁ ∈ Iio (min (1 / 2) κ) := by rw [hmin]; exact hτ₁_lt
  have hτ₂_mem : τ₂ ∈ Iio (min (1 / 2) κ) := by rw [hmin]; exact hτ₂_lt
  constructor
  · by_contra hle
    push Not at hle
    have h1 : greedyFκ c κ τ₁ ≤ greedyFκ c κ (greedyTau0 c κ) :=
      hanti.antitoneOn hτ0_mem hτ₁_mem hle
    linarith
  · by_contra hle
    push Not at hle
    have h1 : greedyFκ c κ (greedyTau0 c κ) ≤ greedyFκ c κ τ₂ :=
      hanti.antitoneOn hτ₂_mem hτ0_mem hle
    linarith

end

end Papers.arxiv_2307_00657
