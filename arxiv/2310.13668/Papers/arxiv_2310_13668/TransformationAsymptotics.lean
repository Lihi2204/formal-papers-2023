module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christof Schötz, "Variance Inequalities for
   Transformed Fréchet Means in Hadamard Spaces", arXiv:2310.13668 (v4),
   https://arxiv.org/abs/2310.13668. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_13668.Defs
public import Papers.arxiv_2310_13668.Transformations
import Papers.arxiv_2310_13668.TransformationExamples
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Difference Bounds and Asymptotics for Transformation Functions

Formalization of difference inequalities (`lmm:ccdiff`, `lem:aux`, `lmm:tranlower`) and
asymptotic derivative/ratio limits (`tau_deriv_div_tau_tendsto_zero`, `lmm:limittran`,
`lmm:limittran:finiteT`) from Section 2 of C. Schötz, *Variance Inequalities for Transformed
Fréchet Means in Hadamard Spaces*, `arXiv:2310.13668v4`.
-/

public section

namespace Papers.arxiv_2310_13668

open Filter MeasureTheory Set Asymptotics
open scoped Topology ENNReal

noncomputable section

/-! ### Difference bounds and asymptotic ratios -/

section DifferenceAndAsymptotics

/-- Lemma `lmm:ccdiff`, lower bound in product form: for `τ ∈ S` and `x, y ≥ 0`,
`|x - y| * ((tauDeriv τ x + tauDeriv τ y) / 2) ≤ |τ x - τ y|`. -/
theorem mul_tauDeriv_add_le_abs_sub {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x - y| * ((tauDeriv τ x + tauDeriv τ y) / 2) ≤ |τ x - τ y| := by
  wlog hyx : y ≤ x
  · rw [abs_sub_comm x y, abs_sub_comm (τ x) (τ y), add_comm (tauDeriv τ x) (tauDeriv τ y)]
    exact this hτ hy hx (le_of_not_ge hyx)
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  rw [abs_of_nonneg (sub_nonneg.2 hlt.le),
    abs_of_nonneg (sub_nonneg.2 (hτ.mono hy hx hlt.le)),
    ← integral_tauDeriv_eq_sub hτ hy hlt.le]
  let L : ℝ → ℝ := fun u ↦ ((x - u) / (x - y)) * tauDeriv τ y + ((u - y) / (x - y)) * tauDeriv τ x
  let P : ℝ → ℝ := fun u ↦
    -((x - u) ^ 2 / (2 * (x - y))) * tauDeriv τ y + ((u - y) ^ 2 / (2 * (x - y))) * tauDeriv τ x
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (L u) u := fun u ↦ by
    have h1 := ((((hasDerivAt_id u).const_sub x).pow 2).div_const
      (2 * (x - y))).neg.mul_const (tauDeriv τ y)
    have h2 := ((((hasDerivAt_id u).sub_const y).pow 2).div_const
      (2 * (x - y))).mul_const (tauDeriv τ x)
    exact (h1.add h2).congr_deriv (by dsimp [L]; field_simp [(sub_pos.2 hlt).ne'])
  have hint_L : IntervalIntegrable L volume y x :=
    (by fun_prop : Continuous L).intervalIntegrable y x
  have hmono : ∫ u in y..x, L u ≤ ∫ u in y..x, tauDeriv τ u := by
    refine intervalIntegral.integral_mono_on hlt.le hint_L
      (intervalIntegrable_tauDeriv hτ hy hlt.le) fun u hu ↦ ?_
    have ha : 0 ≤ (x - u) / (x - y) := div_nonneg (sub_nonneg.2 hu.2) (sub_pos.2 hlt).le
    have hb : 0 ≤ (u - y) / (x - y) := div_nonneg (sub_nonneg.2 hu.1) (sub_pos.2 hlt).le
    have hab : (x - u) / (x - y) + (u - y) / (x - y) = 1 := by
      field_simp [(sub_pos.2 hlt).ne']; ring
    have hconc := (tauDeriv_concaveOn hτ).2 hy hx ha hb hab
    simp only [smul_eq_mul] at hconc
    rw [show ((x - u) / (x - y)) * y + ((u - y) / (x - y)) * x = u by
      field_simp [(sub_pos.2 hlt).ne']; ring] at hconc
    exact hconc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_deriv u) hint_L] at hmono
  have hdiffP : P x - P y = (x - y) * ((tauDeriv τ x + tauDeriv τ y) / 2) := by
    dsimp [P]; field_simp [(sub_pos.2 hlt).ne']; ring
  linarith

/-- Lemma `lmm:ccdiff`, upper bound in product form: for `τ ∈ S` and `x, y ≥ 0`,
`|τ x - τ y| ≤ |x - y| * tauDeriv τ ((x + y) / 2)`. -/
theorem abs_sub_le_mul_tauDeriv_midpoint {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |τ x - τ y| ≤ |x - y| * tauDeriv τ ((x + y) / 2) := by
  wlog hyx : y ≤ x
  · rw [abs_sub_comm x y, abs_sub_comm (τ x) (τ y), add_comm x y]
    exact this hτ hy hx (le_of_not_ge hyx)
  rcases hyx.eq_or_lt with rfl | hlt
  · simp
  rw [abs_of_nonneg (sub_nonneg.2 hlt.le),
    abs_of_nonneg (sub_nonneg.2 (hτ.mono hy hx hlt.le)),
    ← integral_tauDeriv_eq_sub hτ hy hlt.le]
  set m : ℝ := (x + y) / 2
  have hm_pos : 0 < m := by dsimp [m]; linarith
  let L : ℝ → ℝ := fun u ↦ tauDeriv τ m + tauRightSecondDeriv τ m * (u - m)
  let P : ℝ → ℝ := fun u ↦ tauDeriv τ m * u + (1 / 2 : ℝ) * tauRightSecondDeriv τ m * (u - m) ^ 2
  have hP_deriv : ∀ u : ℝ, HasDerivAt P (L u) u := fun u ↦ by
    have h1 := (hasDerivAt_id u).const_mul (tauDeriv τ m)
    have h2 := (((hasDerivAt_id u).sub_const m).pow 2).const_mul
      ((1 / 2 : ℝ) * tauRightSecondDeriv τ m)
    exact (h1.add h2).congr_deriv (by dsimp [L]; ring)
  have hint_L : IntervalIntegrable L volume y x :=
    (by fun_prop : Continuous L).intervalIntegrable y x
  have hmono := intervalIntegral.integral_mono_on hlt.le
    (intervalIntegrable_tauDeriv hτ hy hlt.le) hint_L
    fun u hu ↦ tauDeriv_le_linear_tauRightSecondDeriv hτ hm_pos (hy.trans hu.1)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ hP_deriv u) hint_L] at hmono
  have hdiffP : P x - P y = (x - y) * tauDeriv τ m := by dsimp [P, m]; ring
  linarith

/-- Lemma `lmm:ccdiff`, lower bound: `(tauDeriv τ x + tauDeriv τ y) / 2 ≤ |τ x - τ y| / |x - y|`
for `τ ∈ S`, `x, y ≥ 0`, `x ≠ y`. -/
theorem le_abs_sub_div {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    (tauDeriv τ x + tauDeriv τ y) / 2 ≤ |τ x - τ y| / |x - y| := by
  rw [le_div_iff₀ (abs_pos.2 (sub_ne_zero.2 hxy)), mul_comm]
  exact mul_tauDeriv_add_le_abs_sub hτ hx hy

/-- Lemma `lmm:ccdiff`, upper bound: `|τ x - τ y| / |x - y| ≤ tauDeriv τ ((x + y) / 2)`
for `τ ∈ S`, `x, y ≥ 0`, `x ≠ y`. -/
theorem abs_sub_div_le {τ : ℝ → ℝ} (hτ : IsClassS τ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    |τ x - τ y| / |x - y| ≤ tauDeriv τ ((x + y) / 2) := by
  rw [div_le_iff₀ (abs_pos.2 (sub_ne_zero.2 hxy)), mul_comm]
  exact abs_sub_le_mul_tauDeriv_midpoint hτ hx hy

/-- Upper bound `τ x - τ 0 ≤ x * tauDeriv τ x` for every `τ ∈ S` and `x ≥ 0`. -/
theorem tau_sub_zero_le_mul_tauDeriv {τ : ℝ → ℝ} (hτ : IsClassS τ) {x : ℝ} (hx : 0 ≤ x) :
    τ x - τ 0 ≤ x * tauDeriv τ x := by
  have hup := abs_sub_le_mul_tauDeriv_midpoint hτ hx le_rfl
  rw [sub_zero, abs_of_nonneg hx,
    abs_of_nonneg (sub_nonneg.2 (hτ.mono (mem_Ici.2 le_rfl) hx hx)), add_zero] at hup
  exact hup.trans (mul_le_mul_of_nonneg_left
    (tauDeriv_monotoneOn hτ (mem_Ici.2 (by linarith)) (mem_Ici.2 hx) (by linarith)) hx)

/-- Lower bound `x * tauDeriv τ x ≤ 2 * (τ x - τ 0)` for every `τ ∈ S` and `x ≥ 0`. -/
theorem mul_tauDeriv_le_two_mul_tau_sub_zero {τ : ℝ → ℝ} (hτ : IsClassS τ) {x : ℝ} (hx : 0 ≤ x) :
    x * tauDeriv τ x ≤ 2 * (τ x - τ 0) := by
  have hlo := mul_tauDeriv_add_le_abs_sub hτ hx le_rfl
  rw [sub_zero, abs_of_nonneg hx,
    abs_of_nonneg (sub_nonneg.2 (hτ.mono (mem_Ici.2 le_rfl) hx hx))] at hlo
  have h0 : 0 ≤ tauDeriv τ 0 := tauDeriv_nonneg hτ 0 le_rfl; nlinarith

/-- Lemma `lem:aux`: for nonconstant `τ ∈ S` and every `x > 0`,
`1 ≤ (x * tauDeriv τ x) / (τ x - τ 0) ≤ 2`. -/
theorem nonconstant_isClassS_bounds {τ : ℝ → ℝ} (hτ : IsClassS τ)
    (hnc : ∃ x ∈ Ici (0 : ℝ), τ x ≠ τ 0) {x : ℝ} (hx : x ∈ Ioi (0 : ℝ)) :
    1 ≤ (x * tauDeriv τ x) / (τ x - τ 0) ∧ (x * tauDeriv τ x) / (τ x - τ 0) ≤ 2 := by
  have hmul_pos : 0 < x * tauDeriv τ x := mul_pos hx (tauDeriv_pos_of_nonconstant hτ hnc x hx)
  have h2 := mul_tauDeriv_le_two_mul_tau_sub_zero hτ (mem_Ioi.1 hx).le
  have hsub_pos : 0 < τ x - τ 0 := by linarith
  have h1 := tau_sub_zero_le_mul_tauDeriv hτ (mem_Ioi.1 hx).le
  exact ⟨(one_le_div hsub_pos).2 h1, (div_le_iff₀ hsub_pos).2 h2⟩

/-- Lemma `lmm:tranlower`: for `τ ∈ S₀⁺` and `x, y ≥ 0`,
`τ x + τ y ≤ τ |x - y| + 2 * y * tauDeriv τ x`. -/
theorem tau_add_le_tau_abs_sub_add {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    τ x + τ y ≤ τ |x - y| + 2 * y * tauDeriv τ x := by
  have hS := hτ.toIsClassS
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.2 hyx)]
    have hy_int : τ y = ∫ t in (0 : ℝ)..y, tauDeriv τ t := by
      rw [integral_tauDeriv_eq_sub hS le_rfl hy, hτ.map_zero, sub_zero]
    have hxy_int : τ x - τ (x - y) = ∫ t in (x - y)..x, tauDeriv τ t :=
      (integral_tauDeriv_eq_sub hS (sub_nonneg.2 hyx) (by linarith)).symm
    have h1 : τ y ≤ y * tauDeriv τ x := by
      have hc : ∫ _ in (0 : ℝ)..y, tauDeriv τ x = y * tauDeriv τ x := by simp [smul_eq_mul]
      rw [hy_int, ← hc]
      exact intervalIntegral.integral_mono_on hy (intervalIntegrable_tauDeriv hS le_rfl hy)
        intervalIntegrable_const fun t ht ↦ tauDeriv_monotoneOn hS ht.1 hx (ht.2.trans hyx)
    have h2 : τ x - τ (x - y) ≤ y * tauDeriv τ x := by
      have hc : ∫ _ in (x - y)..x, tauDeriv τ x = y * tauDeriv τ x := by simp [smul_eq_mul]
      rw [hxy_int, ← hc]
      exact intervalIntegral.integral_mono_on (by linarith)
        (intervalIntegrable_tauDeriv hS (sub_nonneg.2 hyx) (by linarith))
        intervalIntegrable_const fun t ht ↦
          tauDeriv_monotoneOn hS (by change 0 ≤ t; linarith [ht.1, sub_nonneg.2 hyx]) hx ht.2
    linarith
  · rw [abs_of_nonpos (sub_nonpos.2 hxy), neg_sub]
    have h_yx : τ y - τ x = ∫ t in (0 : ℝ)..(y - x), tauDeriv τ (t + x) := by
      rw [intervalIntegral.integral_comp_add_right (tauDeriv τ) x, zero_add, sub_add_cancel,
        integral_tauDeriv_eq_sub hS hx hxy]
    have h_sub : τ (y - x) = ∫ t in (0 : ℝ)..(y - x), tauDeriv τ t := by
      rw [integral_tauDeriv_eq_sub hS le_rfl (sub_nonneg.2 hxy), hτ.map_zero, sub_zero]
    have hint_shift : IntervalIntegrable (fun t ↦ tauDeriv τ (t + x)) volume 0 (y - x) :=
      ((continuousOn_tauDeriv_of_isClassS hS).comp (continuous_id.add continuous_const).continuousOn
        (fun t ht ↦ by change 0 ≤ t + x; linarith [ht.1, hx])).intervalIntegrable_of_Icc
        (sub_nonneg.2 hxy)
    have hint_id := intervalIntegrable_tauDeriv hS le_rfl (sub_nonneg.2 hxy)
    have h_diff_le : τ y - τ x - τ (y - x) ≤ (y - x) * tauDeriv τ x := by
      have hc : ∫ _ in (0 : ℝ)..(y - x), tauDeriv τ x = (y - x) * tauDeriv τ x := by
        simp [smul_eq_mul]
      have hdiff_int : τ y - τ x - τ (y - x) =
          ∫ t in (0 : ℝ)..(y - x), (tauDeriv τ (t + x) - tauDeriv τ t) := by
        rw [h_yx, h_sub, intervalIntegral.integral_sub hint_shift hint_id]
      rw [hdiff_int, ← hc]
      exact intervalIntegral.integral_mono_on (sub_nonneg.2 hxy) (hint_shift.sub hint_id)
        intervalIntegrable_const fun t ht ↦ by linarith [tauDeriv_add_le hS ht.1 hx]
    have hx_le := tau_sub_zero_le_mul_tauDeriv hS hx
    rw [hτ.map_zero, sub_zero] at hx_le
    have hxy_mul : (x + y) * tauDeriv τ x ≤ 2 * y * tauDeriv τ x :=
      mul_le_mul_of_nonneg_right (by linarith) (tauDeriv_nonneg hS x hx)
    linarith

private lemma tendsto_tau_atTop_of_nonconstant {τ : ℝ → ℝ} (hτ : IsClassS τ)
    (hnc : ∃ x ∈ Ici (0 : ℝ), τ x ≠ τ 0) :
    Tendsto τ atTop atTop := by
  have hd1 : 0 < tauDeriv τ 1 := tauDeriv_pos_of_nonconstant hτ hnc 1 zero_lt_one
  refine tendsto_atTop.2 fun b ↦ ?_
  filter_upwards [eventually_ge_atTop (max 1 (1 + (b - τ 1) / tauDeriv τ 1))] with x hx
  have hx1 : 1 ≤ x := (le_max_left _ _).trans hx
  have hxb : (b - τ 1) / tauDeriv τ 1 ≤ x - 1 := by linarith [(le_max_right _ _).trans hx]
  have hquad := (tau_add_le_quadratic_tauRightSecondDeriv hτ zero_lt_one (sub_nonneg.2 hx1)).1
  rw [add_sub_cancel] at hquad
  linarith [(div_le_iff₀ hd1).1 hxb]

/-- For every nonconstant `τ ∈ S`, `tauDeriv τ x / τ x → 0` as `x → ∞`. -/
theorem tau_deriv_div_tau_tendsto_zero {τ : ℝ → ℝ} (hτ : IsClassS τ)
    (hnc : ∃ x ∈ Ici (0 : ℝ), τ x ≠ τ 0) :
    Tendsto (fun x ↦ tauDeriv τ x / τ x) atTop (𝓝 0) := by
  have ht_top : Tendsto τ atTop atTop := tendsto_tau_atTop_of_nonconstant hτ hnc
  have hup_tend : Tendsto (fun x : ℝ ↦ (2 / x) * (1 - τ 0 / τ x)) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_id).mul
      (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop ht_top))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ), ht_top.eventually_gt_atTop 0] with x hx htx
    exact div_nonneg (tauDeriv_nonneg hτ x (zero_le_one.trans hx)) htx.le
  · filter_upwards [eventually_ge_atTop (1 : ℝ), ht_top.eventually_gt_atTop 0] with x hx htx
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hbound := mul_tauDeriv_le_two_mul_tau_sub_zero hτ hx_pos.le
    rw [div_le_iff₀ htx,
      show (2 / x) * (1 - τ 0 / τ x) * τ x = 2 * (τ x - τ 0) / x by
        field_simp [hx_pos.ne', htx.ne'],
      le_div_iff₀ hx_pos]
    linarith

/-- Lemma `lmm:limittran`: for `τ ∈ S` not identically zero on `[0, ∞)` and `r ≥ 0`,
`τ (x + r) / τ x → 1` as `x → ∞`. Holds both for nonconstant `τ ∈ S` and for nonzero constant
`τ ∈ S`. -/
theorem tau_add_div_tau_tendsto_one {τ : ℝ → ℝ} (hτ : IsClassS τ)
    (hne : ∃ x ∈ Ici (0 : ℝ), τ x ≠ 0) {r : ℝ} (hr : 0 ≤ r) :
    Tendsto (fun x ↦ τ (x + r) / τ x) atTop (𝓝 1) := by
  by_cases hnc : ∃ x ∈ Ici (0 : ℝ), τ x ≠ τ 0
  · have ht_top : Tendsto τ atTop atTop := tendsto_tau_atTop_of_nonconstant hτ hnc
    have hup_tend :
        Tendsto (fun x ↦ 1 + r * (tauDeriv τ x / τ x) + r * tauDeriv τ (r / 2) / τ x)
          atTop (𝓝 1) := by
      have h1 : Tendsto (fun x ↦ r * (tauDeriv τ x / τ x)) atTop (𝓝 0) := by
        simpa using (tau_deriv_div_tau_tendsto_zero hτ hnc).const_mul r
      simpa using (tendsto_const_nhds.add h1).add (tendsto_const_nhds.div_atTop ht_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup_tend ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ), ht_top.eventually_gt_atTop 0] with x hx htx
      exact (one_le_div htx).2 (hτ.mono (mem_Ici.2 hx) (mem_Ici.2 (by linarith)) (by linarith))
    · filter_upwards [eventually_ge_atTop (0 : ℝ), ht_top.eventually_gt_atTop 0] with x hx htx
      have hdiff := abs_sub_le_mul_tauDeriv_midpoint hτ (by linarith : 0 ≤ x + r) hx
      rw [add_sub_cancel_left, abs_of_nonneg hr,
        abs_of_nonneg (sub_nonneg.2
          (hτ.mono (mem_Ici.2 hx) (mem_Ici.2 (by linarith)) (by linarith)))] at hdiff
      have hmid_eq : (x + r + x) / 2 = x + r / 2 := by ring
      rw [hmid_eq] at hdiff
      have hsubadd := tauDeriv_add_le hτ hx (div_nonneg hr zero_le_two)
      have hnum : τ (x + r) ≤ τ x + r * tauDeriv τ x + r * tauDeriv τ (r / 2) := by
        nlinarith [mul_le_mul_of_nonneg_left hsubadd hr]
      have hdiv := div_le_div_of_nonneg_right hnum htx.le
      rwa [show (τ x + r * tauDeriv τ x + r * tauDeriv τ (r / 2)) / τ x =
        1 + r * (tauDeriv τ x / τ x) + r * tauDeriv τ (r / 2) / τ x by field_simp [htx.ne']] at hdiv
  · push Not at hnc
    obtain ⟨x₀, hx₀, hx₀_ne⟩ := hne
    have h0_ne : τ 0 ≠ 0 := by rwa [hnc x₀ hx₀] at hx₀_ne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    rw [hnc (x + r) (mem_Ici.2 (by linarith)), hnc x (mem_Ici.2 hx), div_self h0_ne]

/-- For `τ ∈ S₀⁺` with bounded derivative on `[0, ∞)`, `T := sSup (tauDeriv τ '' Ici 0)` is
strictly positive. -/
theorem sSup_tauDeriv_pos {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hbdd : BddAbove (tauDeriv τ '' Ici 0)) :
    0 < sSup (tauDeriv τ '' Ici 0) :=
  (hτ.deriv_pos 1 zero_lt_one).trans_le (le_csSup hbdd (mem_image_of_mem _ zero_le_one))

/-- For `τ ∈ S` with bounded derivative on `[0, ∞)`, `tauDeriv τ x → sSup (tauDeriv τ '' Ici 0)`
as `x → ∞`. -/
theorem tendsto_tauDeriv_atTop_sSup {τ : ℝ → ℝ} (hτ : IsClassS τ)
    (hbdd : BddAbove (tauDeriv τ '' Ici 0)) :
    Tendsto (tauDeriv τ) atTop (𝓝 (sSup (tauDeriv τ '' Ici 0))) := by
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hne : (tauDeriv τ '' Ici 0).Nonempty :=
      ⟨tauDeriv τ 0, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup hne hb
    filter_upwards [eventually_ge_atTop x₀] with x hx
    exact hx₀_gt.trans_le (tauDeriv_monotoneOn hτ hx₀ (hx₀.trans hx) hx)
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    exact (le_csSup hbdd (mem_image_of_mem _ hx)).trans_lt hb

/-- For `τ ∈ S₀⁺` with bounded derivative on `[0, ∞)`, `τ x / x → sSup (tauDeriv τ '' Ici 0)`
as `x → ∞`. -/
theorem tau_div_id_tendsto_sSup {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hbdd : BddAbove (tauDeriv τ '' Ici 0)) :
    Tendsto (fun x ↦ τ x / x) atTop (𝓝 (sSup (tauDeriv τ '' Ici 0))) := by
  set T : ℝ := sSup (tauDeriv τ '' Ici 0)
  refine tendsto_order.2 ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · obtain ⟨M, hbM, hMT⟩ := exists_between hb
    have hne : (tauDeriv τ '' Ici 0).Nonempty := ⟨_, mem_image_of_mem _ (mem_Ici.2 le_rfl)⟩
    obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_gt⟩ := exists_lt_of_lt_csSup hne hMT
    have hlim : Tendsto (fun x : ℝ ↦ tauDeriv τ x₀ - tauDeriv τ x₀ * x₀ / x)
        atTop (𝓝 (tauDeriv τ x₀)) := by
      simpa using (tendsto_const_nhds (x := tauDeriv τ x₀)).sub
        ((tendsto_const_nhds (x := tauDeriv τ x₀ * x₀)).div_atTop tendsto_id)
    have hev := hlim (Ioi_mem_nhds (hbM.trans hx₀_gt))
    filter_upwards [hev, eventually_gt_atTop (max x₀ 0)] with x hbx hx_gt
    have hx0_le : x₀ ≤ x := (le_max_left x₀ 0).trans hx_gt.le
    have hx_pos : 0 < x := (le_max_right x₀ 0).trans_lt hx_gt
    have hsub := integral_tauDeriv_eq_sub hτ.toIsClassS hx₀ hx0_le
    have hc : ∫ _ in x₀..x, tauDeriv τ x₀ = (x - x₀) * tauDeriv τ x₀ := by simp [smul_eq_mul]
    have hmono := intervalIntegral.integral_mono_on hx0_le intervalIntegrable_const
      (intervalIntegrable_tauDeriv hτ.toIsClassS hx₀ hx0_le)
      fun u hu ↦ tauDeriv_monotoneOn hτ.toIsClassS hx₀ (hx₀.trans hu.1) hu.1
    rw [hc, hsub] at hmono
    have htau_x0 : 0 ≤ τ x₀ := hτ.map_zero ▸ hτ.mono (mem_Ici.2 le_rfl) hx₀ hx₀
    exact (mem_Ioi.1 hbx).trans_le ((le_div_iff₀ hx_pos).2 (by
      rw [show (tauDeriv τ x₀ - tauDeriv τ x₀ * x₀ / x) * x = (x - x₀) * tauDeriv τ x₀ by
        field_simp [hx_pos.ne']]; linarith))
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    have hsub := integral_tauDeriv_eq_sub hτ.toIsClassS le_rfl hx.le
    rw [hτ.map_zero, sub_zero] at hsub
    have hc : ∫ _ in (0 : ℝ)..x, T = x * T := by simp [smul_eq_mul]
    have hmono := intervalIntegral.integral_mono_on hx.le
      (intervalIntegrable_tauDeriv hτ.toIsClassS le_rfl hx.le) intervalIntegrable_const
      fun u hu ↦ le_csSup hbdd (mem_image_of_mem _ hu.1)
    rw [hsub, hc] at hmono
    exact ((div_le_iff₀ hx).2 (by linarith)).trans_lt hb

private lemma pos_of_isClassS0Plus {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    {x : ℝ} (hx : 0 < x) : 0 < τ x := by
  have h1 := mul_pos hx (hτ.deriv_pos x hx)
  have h2 := mul_tauDeriv_le_two_mul_tau_sub_zero hτ.toIsClassS hx.le
  rw [hτ.map_zero, sub_zero] at h2; linarith

/-- Lemma `lmm:limittran:finiteT`, part 1: for `τ ∈ S₀⁺` with `BddAbove (tauDeriv τ '' Ici 0)`
and `a > 0`, `a * x / τ x → a / sSup (tauDeriv τ '' Ici 0)` as `x → ∞`. -/
theorem mul_div_tau_tendsto_of_bddAbove {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hbdd : BddAbove (tauDeriv τ '' Ici 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ a * x / τ x) atTop (𝓝 (a / sSup (tauDeriv τ '' Ici 0))) := by
  have hT := sSup_tauDeriv_pos hτ hbdd
  refine (tendsto_const_nhds.div (tau_div_id_tendsto_sSup hτ hbdd) hT.ne').congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have hpos := pos_of_isClassS0Plus hτ hx
  have hax : a * x ≠ 0 := (mul_pos ha hx).ne'
  simp only [Pi.div_apply]; field_simp [hx.ne', hpos.ne', hax]

/-- Lemma `lmm:limittran:finiteT`, part 2: for `τ ∈ S₀⁺` with `BddAbove (tauDeriv τ '' Ici 0)`
and `a > 0`, `τ (a * x) / τ x → a` as `x → ∞`. -/
theorem tau_mul_div_tau_tendsto_of_bddAbove {τ : ℝ → ℝ} (hτ : IsClassS0Plus τ)
    (hbdd : BddAbove (tauDeriv τ '' Ici 0)) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x ↦ τ (a * x) / τ x) atTop (𝓝 a) := by
  have hT := sSup_tauDeriv_pos hτ hbdd
  have hnum : Tendsto (fun x ↦ τ (a * x) / (a * x)) atTop (𝓝 (sSup (tauDeriv τ '' Ici 0))) :=
    (tau_div_id_tendsto_sSup hτ hbdd).comp (tendsto_id.const_mul_atTop ha)
  have hquot : Tendsto (fun x ↦ a * ((τ (a * x) / (a * x)) / (τ x / x))) atTop (𝓝 a) := by
    simpa [div_self hT.ne'] using (hnum.div (tau_div_id_tendsto_sSup hτ hbdd) hT.ne').const_mul a
  refine hquot.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  have htx := pos_of_isClassS0Plus hτ hx
  field_simp [hx.ne', ha.ne', htx.ne']

end DifferenceAndAsymptotics

end

end Papers.arxiv_2310_13668
