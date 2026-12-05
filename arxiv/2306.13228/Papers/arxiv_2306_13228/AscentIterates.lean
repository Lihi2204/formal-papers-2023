module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elena Braverman, Alexander Domoshnitsky,
   John Ioannis Stavroulakis, "Semicycles and correlated asymptotics of oscillatory solutions to
   second-order delay differential equations", arXiv:2306.13228 (v1),
   https://arxiv.org/abs/2306.13228, DOI:
   https://doi.org/10.1016/j.jmaa.2023.127875. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13228.DelayCosine

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.UniformSpace.Dini
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Ascent Iterates, Limiting Boundary Value Problem, and Subharmonic Comparison

This module constructs the upper-bound iterates $\beta_n$ and root iterates $\varpi_n$ governing
reversed-time ascent from a zero to an extremum for second-order delay differential equations,
proves their monotonicity and convergence to $\Psi(\rho, \Delta) = \lim_{n \to \infty} \varpi_n$
and $y_{\rho, \Delta}(w) = \lim_{n \to \infty} \beta_n(w)$, establishes the limiting second-order
boundary value problem solved by $y_{\rho, \Delta}$, and proves the subharmonic differential
inequality comparison principle on $[-\Psi(\rho, \Delta), 0]$.

All declarations are proved under standard Lean axioms.

## Main declarations

- `ascentForcing`, `ascentForcing_eq_min`, `continuousOn_ascentForcing`: reversed-time delay
  forcing term and its continuous clamped representation on $(-\infty, 0]$.
- `ascentBeta`, `ascentH`, `ascentRoot`, `ascentBetaDeriv`, `existsUnique_pos_ascentH_eq_one`,
  `antitone_ascentBeta`, `monotone_ascentRoot`: ascent iterates, unique positive root $\varpi_n$,
  regularity, and monotonicity.
- `ascentPsi`, `ascentProfile`, `ascentProfileDeriv`, `ascentPsi_le_pi_div_two`,
  `tendsto_ascentRoot`, `tendsto_ascentBeta`, `tendstoUniformlyOn_ascentBeta`,
  `hasDerivAt_ascentProfile`, `hasDerivWithinAt_ascentProfileDeriv`,
  `ascentProfile_eq_sub_integral`: limiting minimal ascent time $\Psi(\rho, \Delta)$ and boundary
  value problem profile $y_{\rho, \Delta}$.
- `le_ascentProfile_of_subharmonic`, `le_ascentProfile_of_ae_hasDerivAt`: second-order comparison
  principle bounding nonnegative profiles by $y_{\rho, \Delta}$ on $[-\Psi(\rho, \Delta), 0]$.

## Source correspondence

Anchored to `main.tex` (`arXiv:2306.13228v1`):

- `\label{Lemma5.03}`, `\label{7.01}`, `\label{4.53}`, `\label{4.49}`, `\label{4.50}`,
  `\label{4.57}`, `\label{4.58}`: recursive construction of $\beta_n$, unique root $\varpi_n$,
  strict decrease on $[-\varpi_n, 0]$, nonincrease of $\beta_n$, and nondecrease of $\varpi_n$.
- `\label{Theorem8.24}`, `\label{7.11}`, `\label{6.35}`, `\label{8.46}`, `\label{4.22}`,
  `\label{4.14}`, `\label{3.58}`: bound $\Psi(\rho, \Delta) \le \pi / 2$, limiting boundary value
  problem for $y_{\rho, \Delta}$, and comparison $x(w) \le y_{\rho, \Delta}(w)$.
-/

public section

namespace Papers.arxiv_2306_13228

open Filter MeasureTheory Set
open scoped Topology

/-! ### Reversed-time forcing term and continuity on $(-\infty, 0]$ -/

/-- Reversed-time delay forcing term
$\rho r_\Delta(\vartheta_\Delta - w - \Delta)\chi_{[-\Delta, 0]}(w)$. -/
noncomputable def ascentForcing (ρ Δ w : ℝ) : ℝ :=
  ρ * delayCos Δ (delayFirstZero Δ - w - Δ) * (Icc (-Δ) 0).indicator 1 w

/-- Explicit unfolding formula for `ascentForcing`. -/
theorem ascentForcing_def (ρ Δ w : ℝ) :
    ascentForcing ρ Δ w =
      ρ * delayCos Δ (delayFirstZero Δ - w - Δ) * (Icc (-Δ) 0).indicator 1 w := by rfl

/-- At scaling $\rho = 0$, `ascentForcing` vanishes identically. -/
@[simp, grind =]
theorem ascentForcing_zero_left (Δ w : ℝ) : ascentForcing 0 Δ w = 0 := by simp [ascentForcing]

/-- At delay $\Delta = 0$, `ascentForcing` vanishes identically. -/
@[simp, grind =]
theorem ascentForcing_zero_delay (ρ w : ℝ) : ascentForcing ρ 0 w = 0 := by
  by_cases hw : w = 0
  · subst hw; rw [ascentForcing, sub_zero, sub_zero, delayCos_delayFirstZero le_rfl]; ring
  · rw [ascentForcing, indicator_of_notMem (by simp [hw]), mul_zero]

/-- Continuous clamped representation of `ascentForcing` on $(-\infty, 0]$ using
$r_\Delta(\vartheta_\Delta) = 0$. -/
theorem ascentForcing_eq_min {ρ Δ w : ℝ} (hΔ : 0 ≤ Δ) (hw : w ≤ 0) :
    ascentForcing ρ Δ w =
      ρ * delayCos Δ (min (delayFirstZero Δ) (delayFirstZero Δ - w - Δ)) := by
  rcases le_or_gt (-Δ) w with hwΔ | hwΔ
  · have hm : w ∈ Icc (-Δ) 0 := ⟨hwΔ, hw⟩
    rw [ascentForcing, indicator_of_mem hm, Pi.one_apply, mul_one, min_eq_right (by linarith)]
  · have hn : w ∉ Icc (-Δ) 0 := fun h ↦ hwΔ.not_ge h.1
    rw [ascentForcing, indicator_of_notMem hn, mul_zero, min_eq_left (by linarith),
      delayCos_delayFirstZero hΔ, mul_zero]

/-- For $\Delta \ge 0$, `ascentForcing ρ Δ` is continuous on $(-\infty, 0]$. -/
theorem continuousOn_ascentForcing {ρ Δ : ℝ} (hΔ : 0 ≤ Δ) :
    ContinuousOn (ascentForcing ρ Δ) (Iic 0) :=
  (continuous_const.mul <| (continuous_delayCos hΔ).comp <|
    continuous_const.min ((continuous_const.sub continuous_id).sub continuous_const))
      |>.continuousOn.congr fun _ hw ↦ ascentForcing_eq_min hΔ hw

/-- For $\rho \ge 0$ and $\Delta \ge 0$, `ascentForcing ρ Δ` is nonnegative everywhere. -/
theorem ascentForcing_nonneg {ρ Δ w : ℝ} (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δ) :
    0 ≤ ascentForcing ρ Δ w := by
  by_cases hw : w ∈ Icc (-Δ) 0
  · rw [ascentForcing, indicator_of_mem hw, Pi.one_apply, mul_one]
    exact mul_nonneg hρ (delayCos_nonneg_of_le_delayFirstZero hΔ (by linarith [hw.1]))
  · rw [ascentForcing, indicator_of_notMem hw, mul_zero]

/-- For $\rho \ge 0$ and $\Delta \ge 0$, `ascentForcing ρ Δ` is at most $\rho$. -/
theorem ascentForcing_le_rho {ρ Δ w : ℝ} (hρ : 0 ≤ ρ) (hΔ : 0 ≤ Δ) :
    ascentForcing ρ Δ w ≤ ρ := by
  by_cases hw : w ∈ Icc (-Δ) 0
  · rw [ascentForcing, indicator_of_mem hw, Pi.one_apply, mul_one]
    set u := delayFirstZero Δ - w - Δ
    have hle1 : delayCos Δ u ≤ 1 := by
      rcases le_or_gt u 0 with hu0 | hu0
      · rw [delayCos_of_nonpos hΔ hu0]
      · exact ((strictAntiOn_delayCos hΔ).antitoneOn ⟨le_rfl, delayFirstZero_nonneg hΔ⟩
          ⟨hu0.le, by linarith [hw.1]⟩ hu0.le).trans_eq (delayCos_zero hΔ)
    nlinarith
  · rw [ascentForcing, indicator_of_notMem hw, mul_zero]; exact hρ

/-- For $\rho > 0$ and $\Delta > 0$, `ascentForcing ρ Δ` is positive on $(-\Delta, 0]$. -/
theorem ascentForcing_pos {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 < Δ) (hw : w ∈ Ioc (-Δ) 0) :
    0 < ascentForcing ρ Δ w := by
  have hm : w ∈ Icc (-Δ) 0 := ⟨hw.1.le, hw.2⟩
  rw [ascentForcing, indicator_of_mem hm, Pi.one_apply, mul_one]
  exact mul_pos hρ (delayCos_pos_of_lt_delayFirstZero hΔ.le (by linarith [hw.1]))

/-! ### Reusable calculus and concavity helpers on $(-\infty, 0]$ -/

private lemma nonpos_of_uIcc {a b x : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) (hx : x ∈ uIcc a b) :
    x ≤ 0 := by
  rcases le_total a b with h | h <;> [rw [uIcc_of_le h] at hx; rw [uIcc_of_ge h] at hx] <;>
    linarith [hx.2]

private lemma compl_finite_ae {s : Set ℝ} (hs : s.Finite) (a b : ℝ) :
    sᶜ ∈ ae (volume.restrict (Icc a b)) := by
  rw [compl_mem_ae_iff, Measure.restrict_apply hs.measurableSet]
  exact (hs.inter_of_left _).measure_zero _

private lemma ae_restrict_Icc_of_Ioo {a b : ℝ} {P : ℝ → Prop} (h : ∀ w ∈ Ioo a b, P w) :
    ∀ᵐ w ∂volume.restrict (Icc a b), P w := by
  filter_upwards [ae_restrict_mem measurableSet_Icc,
    compl_finite_ae (by simp : ({a, b} : Set ℝ).Finite) a b] with w hw hne
  simp only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] at hne
  exact h w ⟨lt_of_le_of_ne hw.1 (Ne.symm hne.1), lt_of_le_of_ne hw.2 hne.2⟩

private lemma strictAntiOn_of_neg_prim {f d g : ℝ → ℝ} {a : ℝ}
    (hf_c : ContinuousOn f (Icc a 0)) (hg_c : ContinuousOn g (Iic 0))
    (hg_nn : ∀ v ≤ 0, 0 ≤ g v) (hg_pos : ∀ v < 0, 0 < g v)
    (hf_d : ∀ t < 0, HasDerivAt f (d t) t)
    (hd_eq : ∀ t ∈ Ioo a 0, d t = -∫ v in a..t, g v) :
    StrictAntiOn f (Icc a 0) :=
  strictAntiOn_of_hasDerivWithinAt_neg (f' := d) (convex_Icc a 0) hf_c
    (fun t ht ↦ by rw [interior_Icc] at ht; exact (hf_d t ht.2).hasDerivWithinAt)
    (fun t ht ↦ by
      rw [interior_Icc] at ht; rw [hd_eq t ht, Left.neg_neg_iff]
      exact intervalIntegral.integral_pos ht.1 (hg_c.mono fun _ hv ↦ hv.2.trans ht.2.le)
        (fun v hv ↦ hg_nn v (hv.2.trans ht.2.le))
        ⟨(a + t) / 2, ⟨by linarith [ht.1], by linarith [ht.1]⟩,
          hg_pos _ (by linarith [ht.1, ht.2])⟩)

private lemma ac_add_prim {d : ℝ → ℝ} (hd : Continuous d) (c a p q : ℝ) :
    AbsolutelyContinuousOnInterval (fun t ↦ c + ∫ s in a..t, d s) p q := by
  have hc1 : ContDiff ℝ 1 (fun t ↦ c + ∫ s in a..t, d s) := by
    refine contDiff_one_iff_deriv.2 ⟨fun t ↦ ?_, ?_⟩
    · exact ((intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable a t)
        (hd.stronglyMeasurableAtFilter volume (𝓝 t))
        hd.continuousAt).const_add c).differentiableAt
    · have heq : deriv (fun t ↦ c + ∫ s in a..t, d s) = d := funext fun t ↦
        ((intervalIntegral.integral_hasDerivAt_right (hd.intervalIntegrable a t)
          (hd.stronglyMeasurableAtFilter volume (𝓝 t)) hd.continuousAt).const_add c).deriv
      rwa [heq]
  exact hc1.contDiffOn.absolutelyContinuousOnInterval

private lemma doubleIntegral_eq_single {g : ℝ → ℝ} (hg : ContinuousOn g (Iic 0)) {a w : ℝ}
    (ha : a ≤ 0) (hw : w ≤ 0) :
    (∫ s in a..w, ∫ v in a..s, g v) = ∫ v in a..w, (w - v) * g v := by
  let g0 : ℝ → ℝ := fun x ↦ g (min x 0)
  have hg0 : Continuous g0 :=
    hg.comp_continuous (continuous_id.min continuous_const) fun x ↦ min_le_right x 0
  let Ga : ℝ → ℝ := fun s ↦ ∫ v in a..s, g0 v
  have hGa_d : ∀ s : ℝ, HasDerivAt Ga (g0 s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg0.intervalIntegrable a s)
      (hg0.stronglyMeasurableAtFilter volume (𝓝 s)) hg0.continuousAt
  have hGa_c : Continuous Ga := continuous_iff_continuousAt.2 fun s ↦ (hGa_d s).continuousAt
  have hLinear_c : Continuous (fun s ↦ (s - w) * g0 s) :=
    (continuous_id.sub continuous_const).mul hg0
  have hphi_d : ∀ s ∈ uIcc a w,
      HasDerivAt (fun u ↦ (u - w) * Ga u) (Ga s + (s - w) * g0 s) s := fun s _ ↦ by
    simpa [one_mul] using ((hasDerivAt_id s).sub_const w).fun_mul (hGa_d s)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hphi_d
    ((hGa_c.add hLinear_c).intervalIntegrable a w)
  have hsplit := intervalIntegral.integral_add (μ := volume) (hGa_c.intervalIntegrable a w)
    (hLinear_c.intervalIntegrable a w)
  have hz : (w - w) * Ga w - (a - w) * Ga a = 0 := by simp [Ga]
  have h1 : (∫ s in a..w, ∫ v in a..s, g v) = ∫ s in a..w, Ga s :=
    intervalIntegral.integral_congr fun s hs ↦ intervalIntegral.integral_congr fun v hv ↦ by
      simp [g0, min_eq_left (nonpos_of_uIcc ha (nonpos_of_uIcc ha hw hs) hv)]
  have h2 : (∫ v in a..w, (w - v) * g v) = -∫ s in a..w, (s - w) * g0 s := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun v hv ↦ by
      simp only [g0, min_eq_left (nonpos_of_uIcc ha hw hv)]; ring
  change (∫ s in a..w, Ga s + (s - w) * g0 s) = _ at hftc hsplit
  linarith

private lemma step_profile_calculus {g : ℝ → ℝ} {a : ℝ} (hg : ContinuousOn g (Iic 0))
    (ha : a < 0) (h1 : (∫ s in a..0, ∫ v in a..s, g v) = 1) {M : ℝ} (hM0 : 0 ≤ M)
    (hg_bdd : ∀ v ≤ 0, |g v| ≤ M) :
    let d : ℝ → ℝ := fun t ↦ if t ≤ a then 0 else -∫ v in a..(min t 0), g v
    let B : ℝ → ℝ := fun t ↦
      if 0 ≤ t then 0 else if t ≤ a then 1 else 1 - ∫ s in a..t, ∫ v in a..s, g v
    LipschitzWith (Real.toNNReal M) d ∧ (∀ t ≤ 0, B t = 1 + ∫ s in a..t, d s) ∧
      (∀ t < 0, HasDerivAt B (d t) t) ∧ (∀ t ≤ 0, HasDerivWithinAt B (d t) (Iic 0) t) ∧
      (∀ t ∈ Icc a 0, HasDerivWithinAt d (-g t) (Icc a 0) t) := by
  intro d B
  let g0 : ℝ → ℝ := fun x ↦ g (min x 0)
  have hg0 : Continuous g0 :=
    hg.comp_continuous (continuous_id.min continuous_const) fun x ↦ min_le_right x 0
  let Ga : ℝ → ℝ := fun s ↦ ∫ v in a..s, g0 v
  have hGa_d : ∀ s : ℝ, HasDerivAt Ga (g0 s) s := fun s ↦
    intervalIntegral.integral_hasDerivAt_right (hg0.intervalIntegrable a s)
      (hg0.stronglyMeasurableAtFilter volume (𝓝 s)) hg0.continuousAt
  have hd_clamp : ∀ t : ℝ, d t = -Ga (max a (min t 0)) := fun t ↦ by
    by_cases hta : t ≤ a
    · simp [d, hta, Ga]
    · push Not at hta; have hle : a ≤ min t 0 := le_min hta.le ha.le
      rw [max_eq_right hle]; simp only [d, not_le.2 hta, ↓reduceIte, Ga, neg_inj]
      exact intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hle] at hv; simp [g0, min_eq_left (hv.2.trans (min_le_right t 0))]
  have hd_lip : LipschitzWith (Real.toNNReal M) d := by
    rw [lipschitzWith_iff_dist_le_mul]; intro u v
    rw [Real.coe_toNNReal M hM0, hd_clamp u, hd_clamp v, dist_neg_neg, Real.dist_eq]
    let cu : ℝ := max a (min u 0); let cv : ℝ := max a (min v 0)
    have hadj := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hg0.intervalIntegrable a cu) (hg0.intervalIntegrable cu cv)
    have hdiff : Ga cu - Ga cv = -∫ w in cu..cv, g0 w := by dsimp [Ga]; linarith
    rw [hdiff, abs_neg, ← Real.norm_eq_abs]
    have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := M) (a := cu) (b := cv)
      (f := g0) fun w _ ↦ by rw [Real.norm_eq_abs]; exact hg_bdd _ (min_le_right w 0)
    have hcl : |cv - cu| ≤ |u - v| := by
      simpa [cu, cv, Real.dist_eq, abs_sub_comm] using
        ((LipschitzWith.const a).max (LipschitzWith.id.min_const 0)).dist_le_mul u v
    exact hb.trans (mul_le_mul_of_nonneg_left hcl hM0)
  have hd_cont : Continuous d := hd_lip.continuous
  let P : ℝ → ℝ := fun t ↦ 1 + ∫ s in a..t, d s
  have hP_d : ∀ t : ℝ, HasDerivAt P (d t) t := fun t ↦
    (intervalIntegral.integral_hasDerivAt_right (hd_cont.intervalIntegrable a t)
      (hd_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hd_cont.continuousAt).const_add 1
  have hBP : ∀ t ≤ 0, B t = P t := by
    intro t ht
    have hGa_on : ∀ s ∈ Icc a 0, d s = -∫ v in a..s, g v := fun s hs ↦ by
      rw [hd_clamp, min_eq_left hs.2, max_eq_right hs.1]; simp only [Ga, neg_inj]
      exact intervalIntegral.integral_congr fun v hv ↦ by
        rw [uIcc_of_le hs.1] at hv; simp [g0, min_eq_left (hv.2.trans hs.2)]
    rcases ht.eq_or_lt with rfl | ht0
    · have hB0 : B 0 = 0 := by simp [B]
      have hc : (∫ s in a..0, d s) = -∫ s in a..0, ∫ v in a..s, g v := by
        rw [← intervalIntegral.integral_neg]; exact intervalIntegral.integral_congr fun s hs ↦ by
          rw [uIcc_of_le ha.le] at hs; exact hGa_on s hs
      dsimp [P]; linarith
    · by_cases hta : t ≤ a
      · have hB1 : B t = 1 := by simp [B, not_le.2 ht0, hta]
        have hz : (∫ s in a..t, d s) = 0 := by
          trans ∫ _ in a..t, (0 : ℝ)
          · exact intervalIntegral.integral_congr fun s hs ↦ by
              rw [uIcc_of_ge hta] at hs; simp [d, hs.2]
          · exact intervalIntegral.integral_zero
        dsimp [P]; rw [hB1, hz, add_zero]
      · push Not at hta
        have hBt : B t = 1 - ∫ s in a..t, ∫ v in a..s, g v := by
          simp [B, not_le.2 ht0, not_le.2 hta]
        have hc : (∫ s in a..t, d s) = -∫ s in a..t, ∫ v in a..s, g v := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_congr fun s hs ↦ by
            rw [uIcc_of_le hta.le] at hs; exact hGa_on s ⟨hs.1, hs.2.trans ht0.le⟩
        dsimp [P]; linarith
  refine ⟨hd_lip, hBP, fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · refine (hP_d t).congr_of_eventuallyEq ?_
    filter_upwards [Iio_mem_nhds ht] with s hs using hBP s hs.le
  · exact ((hP_d t).hasDerivWithinAt (s := Iic 0)).congr (fun s hs ↦ hBP s hs) (hBP t ht)
  · have hd_ga : ∀ s ∈ Icc a 0, d s = -Ga s := fun s hs ↦ by
      rw [hd_clamp, min_eq_left hs.2, max_eq_right hs.1]
    have hg0_t : -g0 t = -g t := by simp [g0, min_eq_left ht.2]
    rw [← hg0_t]
    exact ((hGa_d t).fun_neg.hasDerivWithinAt (s := Icc a 0)).congr hd_ga (hd_ga t ht)

private lemma nonneg_of_ac_ae_hasDerivAt {a b : ℝ} {f f' f'' : ℝ → ℝ} (hab : a ≤ b)
    (hf : AbsolutelyContinuousOnInterval f a b) (hf' : AbsolutelyContinuousOnInterval f' a b)
    (hfd : ∀ᵐ w ∂volume.restrict (Icc a b), HasDerivAt f (f' w) w)
    (hf'd : ∀ᵐ w ∂volume.restrict (Icc a b), HasDerivAt f' (f'' w) w)
    (hf'' : ∀ᵐ w ∂volume.restrict (Icc a b), f'' w ≤ 0)
    (ha : 0 ≤ f a) (hb : 0 ≤ f b) : ∀ t ∈ Icc a b, 0 ≤ f t := by
  rcases hab.eq_or_lt with rfl | hlt
  · intro t ht; rw [Icc_self, mem_singleton_iff] at ht; rwa [ht]
  · have hanti : AntitoneOn f' (Icc a b) := fun u hu v hv huv ↦ by
      have hsub : uIcc u v ⊆ uIcc a b := by
        rw [uIcc_of_le huv, uIcc_of_le hab]; exact Icc_subset_Icc hu.1 hv.2
      have hae_uv : ∀ᵐ w, w ∈ uIoc u v → HasDerivAt f' (f'' w) w := by
        rw [uIoc_of_le huv, ← ae_restrict_iff' measurableSet_Ioc]
        exact ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2)) hf'd
      have hftc := (hf'.mono hsub).integral_eq_sub_of_ae_hasDerivAt hae_uv
      rw [intervalIntegral.integral_of_le huv] at hftc
      linarith [integral_nonpos_of_ae (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc hu.1 hv.2)) hf'')]
    have hf'_c : ContinuousOn f' (Icc a b) := by simpa [uIcc_of_le hab] using hf'.continuousOn
    let f0' : ℝ → ℝ := fun u ↦ f' (max a (min u b))
    have hf0'_c : Continuous f0' := hf'_c.comp_continuous
      (continuous_const.max (continuous_id.min continuous_const)) fun _ ↦
        ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
    have hf_eq : ∀ t ∈ Icc a b, f t = f a + ∫ u in a..t, f0' u := fun t ht ↦ by
      have hsub : uIcc a t ⊆ uIcc a b := by
        rw [uIcc_of_le ht.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl ht.2
      have hae_at : ∀ᵐ w, w ∈ uIoc a t → HasDerivAt f (f' w) w := by
        rw [uIoc_of_le ht.1, ← ae_restrict_iff' measurableSet_Ioc]
        exact ae_restrict_of_ae_restrict_of_subset
          (Ioc_subset_Icc_self.trans (Icc_subset_Icc le_rfl ht.2)) hfd
      have hftc := (hf.mono hsub).integral_eq_sub_of_ae_hasDerivAt hae_at
      have hc : (∫ u in a..t, f' u) = ∫ u in a..t, f0' u := intervalIntegral.integral_congr
        fun u hu ↦ by
          rw [uIcc_of_le ht.1] at hu
          simp [f0', min_eq_left (hu.2.trans ht.2), max_eq_right hu.1]
      linarith
    have hf_ioo : ∀ t ∈ Ioo a b, HasDerivAt f (f' t) t := fun t ht ↦ by
      have hd := (intervalIntegral.integral_hasDerivAt_right (hf0'_c.intervalIntegrable a t)
        (hf0'_c.stronglyMeasurableAtFilter volume (𝓝 t)) hf0'_c.continuousAt).const_add (f a)
      have hf0_t : f0' t = f' t := by simp [f0', min_eq_left ht.2.le, max_eq_right ht.1.le]
      rw [hf0_t] at hd
      exact hd.congr_of_eventuallyEq
        (Filter.mem_of_superset (Icc_mem_nhds ht.1 ht.2) fun u hu ↦ hf_eq u hu)
    have hconc : ConcaveOn ℝ (Icc a b) f := by
      refine AntitoneOn.concaveOn_of_deriv (convex_Icc a b)
        (by simpa [uIcc_of_le hab] using hf.continuousOn) ?_ ?_
      · rw [interior_Icc]; exact fun u hu ↦ (hf_ioo u hu).differentiableAt.differentiableWithinAt
      · rw [interior_Icc]; intro u hu v hv huv
        rw [(hf_ioo u hu).deriv, (hf_ioo v hv).deriv]
        exact hanti (Ioo_subset_Icc_self hu) (Ioo_subset_Icc_self hv) huv
    intro t ht
    set θ₁ := (b - t) / (b - a); set θ₂ := (t - a) / (b - a)
    have hba : 0 < b - a := sub_pos.2 hlt
    have hθ₁ : 0 ≤ θ₁ := div_nonneg (sub_nonneg.2 ht.2) hba.le
    have hθ₂ : 0 ≤ θ₂ := div_nonneg (sub_nonneg.2 ht.1) hba.le
    have hsum : θ₁ + θ₂ = 1 := by dsimp [θ₁, θ₂]; field_simp; ring
    have hcomb : θ₁ * a + θ₂ * b = t := by dsimp [θ₁, θ₂]; field_simp; ring
    have hineq := hconc.2 ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hθ₁ hθ₂ hsum
    simp only [smul_eq_mul] at hineq
    rw [hcomb] at hineq
    linarith [mul_nonneg hθ₁ ha, mul_nonneg hθ₂ hb]

/-! ### Ascent iterates $\beta_n$, functional $h_n$, and roots $\varpi_n$ -/

private noncomputable def ascentStepH (ρ Δ : ℝ) (β : ℝ → ℝ) (v : ℝ) : ℝ :=
  ∫ s in v..0, ∫ w in v..s, max (β w) (ascentForcing ρ Δ w)

private noncomputable def ascentStepRoot (ρ Δ : ℝ) (β : ℝ → ℝ) : ℝ :=
  sInf {u : ℝ | 0 < u ∧ ascentStepH ρ Δ β (-u) = 1}

/-- Recursive sequence $\beta_n$ of upper-bound ascent profiles on $(-\infty, 0]$. -/
noncomputable def ascentBeta (ρ Δ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n + 1, t =>
      let ϖ := ascentStepRoot ρ Δ (ascentBeta ρ Δ n)
      if 0 ≤ t then 0
      else if t ≤ -ϖ then 1
      else 1 - ∫ s in (-ϖ)..t, ∫ v in (-ϖ)..s, max (ascentBeta ρ Δ n v) (ascentForcing ρ Δ v)

/-- Double-integral functional $h_n(v)$ determining the unique root $\varpi_n$. -/
noncomputable def ascentH (ρ Δ : ℝ) (n : ℕ) (v : ℝ) : ℝ :=
  ∫ s in v..0, ∫ w in v..s, max (ascentBeta ρ Δ n w) (ascentForcing ρ Δ w)

/-- Explicit unfolding formula for `ascentH`. -/
theorem ascentH_def (ρ Δ : ℝ) (n : ℕ) (v : ℝ) :
    ascentH ρ Δ n v =
      ∫ s in v..0, ∫ w in v..s, max (ascentBeta ρ Δ n w) (ascentForcing ρ Δ w) := by rfl

/-- Unique positive root $\varpi_n > 0$ solving $h_n(-\varpi_n) = 1$. -/
noncomputable def ascentRoot (ρ Δ : ℝ) (n : ℕ) : ℝ :=
  sInf {ϖ : ℝ | 0 < ϖ ∧ ascentH ρ Δ n (-ϖ) = 1}

/-- Explicit set-infimum definition of `ascentRoot`. -/
theorem ascentRoot_def (ρ Δ : ℝ) (n : ℕ) :
    ascentRoot ρ Δ n = sInf {ϖ : ℝ | 0 < ϖ ∧ ascentH ρ Δ n (-ϖ) = 1} := by rfl

/-- Explicit derivative $\beta_n'$ of `ascentBeta ρ Δ n` on $(-\infty, 0]$. -/
noncomputable def ascentBetaDeriv (ρ Δ : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t =>
      if t ≤ -ascentRoot ρ Δ n then 0
      else -∫ v in (-ascentRoot ρ Δ n)..(min t 0),
        max (ascentBeta ρ Δ n v) (ascentForcing ρ Δ v)

/-- Explicit unfolding formula for `ascentBetaDeriv` at $n = 0$. -/
@[simp, grind =]
theorem ascentBetaDeriv_zero (ρ Δ t : ℝ) : ascentBetaDeriv ρ Δ 0 t = 0 := by rfl

/-- Explicit unfolding formula for `ascentBetaDeriv` at $n + 1$. -/
theorem ascentBetaDeriv_succ_def (ρ Δ : ℝ) (n : ℕ) (t : ℝ) :
    ascentBetaDeriv ρ Δ (n + 1) t =
      if t ≤ -ascentRoot ρ Δ n then 0
      else -∫ v in (-ascentRoot ρ Δ n)..(min t 0),
        max (ascentBeta ρ Δ n v) (ascentForcing ρ Δ v) := by rfl

/-- Initial iterate $\beta_0$ is identically $1$. -/
@[simp, grind =]
theorem ascentBeta_zero (ρ Δ t : ℝ) : ascentBeta ρ Δ 0 t = 1 := by rfl

/-- Every positive-index iterate $\beta_{n + 1}$ vanishes at $t = 0$. -/
@[simp, grind =]
theorem ascentBeta_zero_right (ρ Δ : ℝ) (n : ℕ) : ascentBeta ρ Δ (n + 1) 0 = 0 := by
  simp [ascentBeta]

/-- For $t \le -\varpi_n$, `ascentBetaDeriv ρ Δ (n + 1) t` vanishes. -/
theorem ascentBetaDeriv_succ_of_le {ρ Δ t : ℝ} {n : ℕ} (ht : t ≤ -ascentRoot ρ Δ n) :
    ascentBetaDeriv ρ Δ (n + 1) t = 0 := by simp [ascentBetaDeriv, ht]

private structure AscentIterInv (ρ Δ : ℝ) (n : ℕ) : Prop where
  cont : ContinuousOn (ascentBeta ρ Δ n) (Iic 0)
  le_one : ∀ t ≤ 0, ascentBeta ρ Δ n t ≤ 1
  pos : ∀ t < 0, 0 < ascentBeta ρ Δ n t
  anti : AntitoneOn (ascentBeta ρ Δ n) (Iic 0)
  tail : ∃ K ≥ 0, ∀ t ≤ -K, ascentBeta ρ Δ n t = 1

private lemma existsUnique_stepRoot_of_inv {ρ Δ : ℝ} {n : ℕ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hinv : AscentIterInv ρ Δ n) :
    ContinuousOn (ascentH ρ Δ n) (Iic 0) ∧ StrictAntiOn (ascentH ρ Δ n) (Iic 0) ∧
      (∃! ϖ : ℝ, 0 < ϖ ∧ ascentH ρ Δ n (-ϖ) = 1) ∧ 0 < ascentRoot ρ Δ n ∧
      ascentH ρ Δ n (-ascentRoot ρ Δ n) = 1 := by
  let g : ℝ → ℝ := fun w ↦ max (ascentBeta ρ Δ n w) (ascentForcing ρ Δ w)
  have hg_c : ContinuousOn g (Iic 0) :=
    ContinuousOn.sup hinv.cont (continuousOn_ascentForcing (ρ := ρ) hΔ)
  let k0 : ℝ → ℝ := fun w ↦ (-w) * g (min w 0)
  have hk0 : Continuous k0 := continuous_id.neg.mul <|
    hg_c.comp_continuous (continuous_id.min continuous_const) fun x ↦ min_le_right x 0
  let H : ℝ → ℝ := fun v ↦ -∫ w in (0 : ℝ)..v, k0 w
  have hH_d : ∀ v : ℝ, HasDerivAt H (v * g (min v 0)) v := fun v ↦ by
    dsimp [H]
    convert (intervalIntegral.integral_hasDerivAt_right (hk0.intervalIntegrable 0 v)
      (hk0.stronglyMeasurableAtFilter volume (𝓝 v)) hk0.continuousAt).fun_neg using 1
    simp [k0]
  have hH_c : Continuous H := continuous_iff_continuousAt.2 fun v ↦ (hH_d v).continuousAt
  have hH_eq : ∀ v ≤ 0, ascentH ρ Δ n v = H v := fun v hv ↦ by
    rw [ascentH, doubleIntegral_eq_single hg_c hv le_rfl, intervalIntegral.integral_symm 0 v]
    simp only [H, neg_inj]
    exact intervalIntegral.integral_congr fun w hw ↦ by
      rw [uIcc_of_ge hv] at hw; simp [k0, min_eq_left hw.2]
  have hcontH : ContinuousOn (ascentH ρ Δ n) (Iic 0) := hH_c.continuousOn.congr hH_eq
  have hstrictH : StrictAntiOn (ascentH ρ Δ n) (Iic 0) :=
    strictAntiOn_of_hasDerivWithinAt_neg (f' := fun v ↦ v * g (min v 0)) (convex_Iic 0) hcontH
      (fun v hv ↦ ((hH_d v).hasDerivWithinAt (s := interior (Iic 0))).congr
        (fun u hu ↦ hH_eq u (interior_subset hu)) (hH_eq v (interior_subset hv)))
      (fun v hv ↦ by
        rw [interior_Iic] at hv; rw [min_eq_left hv.le]
        exact mul_neg_of_neg_of_pos hv ((hinv.pos v hv).trans_le (le_max_left _ _)))
  have hH0 : ascentH ρ Δ n 0 = 0 := by simp [ascentH]
  obtain ⟨K, hK0, hK1⟩ := hinv.tail
  have hbig : 1 ≤ ascentH ρ Δ n (-K - 2) := by
    rw [ascentH, doubleIntegral_eq_single hg_c (by linarith) le_rfl]
    have hi : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 →
        IntervalIntegrable (fun v ↦ (0 - v) * g v) volume a b := fun a b ha hb ↦
      (hk0.intervalIntegrable a b).congr fun v hv ↦ by
        simp [k0, min_eq_left (nonpos_of_uIcc ha hb (uIoc_subset_uIcc hv))]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hi (-K - 2) (-K - 1) (by linarith) (by linarith)) (hi (-K - 1) 0 (by linarith) le_rfl)
    have hnn : 0 ≤ ∫ v in (-K - 1)..0, (0 - v) * g v :=
      intervalIntegral.integral_nonneg (by linarith) fun v hv ↦
        mul_nonneg (by linarith [hv.2]) ((ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _))
    have hle := intervalIntegral.integral_mono_on (by linarith : -K - 2 ≤ -K - 1)
      intervalIntegrable_const (hi (-K - 2) (-K - 1) (by linarith) (by linarith)) fun v hv ↦
        (show (1 : ℝ) ≤ (0 - v) * g v by
          have hg1 : 1 ≤ g v := by rw [← hK1 v (by linarith [hv.2])]; exact le_max_left _ _
          nlinarith [hv.2])
    rw [intervalIntegral.integral_const, smul_eq_mul] at hle; linarith
  obtain ⟨v₀, hv₀, hv₀_eq⟩ := intermediate_value_Icc' (by linarith : -K - 2 ≤ 0)
    (hcontH.mono fun _ hx ↦ hx.2) (by rw [hH0]; exact ⟨zero_le_one, hbig⟩)
  have hv₀_neg : v₀ < 0 := hv₀.2.lt_of_ne fun h ↦ by
    subst h; rw [hH0] at hv₀_eq; norm_num at hv₀_eq
  have hexu : ∃! ϖ : ℝ, 0 < ϖ ∧ ascentH ρ Δ n (-ϖ) = 1 := by
    refine ⟨-v₀, ⟨neg_pos.2 hv₀_neg, by simpa using hv₀_eq⟩, fun u ⟨hu_pos, hu_eq⟩ ↦ ?_⟩
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · linarith [hstrictH (mem_Iic.2 hv₀_neg.le) (mem_Iic.2 (by linarith)) (by linarith : v₀ < -u)]
    · linarith [hstrictH (mem_Iic.2 (by linarith)) (mem_Iic.2 hv₀_neg.le) (by linarith : -u < v₀)]
  have hset_eq : {ϖ : ℝ | 0 < ϖ ∧ ascentH ρ Δ n (-ϖ) = 1} = {-v₀} :=
    Set.ext fun u ↦ ⟨fun hu ↦ hexu.unique hu ⟨neg_pos.2 hv₀_neg, by simpa using hv₀_eq⟩,
      fun hu ↦ (mem_singleton_iff.1 hu) ▸ ⟨neg_pos.2 hv₀_neg, by simpa using hv₀_eq⟩⟩
  have hroot_eq : ascentRoot ρ Δ n = -v₀ := by rw [ascentRoot, hset_eq, csInf_singleton]
  exact ⟨hcontH, hstrictH, hexu, by linarith, by rw [hroot_eq]; simpa using hv₀_eq⟩

private lemma ascentIterInv_all {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    ∀ n : ℕ, AscentIterInv ρ Δ n := by
  intro n; induction n with
  | zero =>
    exact ⟨continuousOn_const, fun _ _ ↦ le_rfl, fun _ _ ↦ zero_lt_one,
      antitoneOn_const, 0, le_rfl, fun _ _ ↦ rfl⟩
  | succ n ih =>
    obtain ⟨_, _, _, hϖ_pos, hϖ_eq⟩ := existsUnique_stepRoot_of_inv hρ hΔ ih
    let g : ℝ → ℝ := fun v ↦ max (ascentBeta ρ Δ n v) (ascentForcing ρ Δ v)
    have hg_c : ContinuousOn g (Iic 0) :=
      ContinuousOn.sup ih.cont (continuousOn_ascentForcing (ρ := ρ) hΔ)
    have hg_nn : ∀ v ≤ 0, 0 ≤ g v := fun _ _ ↦
      (ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _)
    have hg_bdd : ∀ v ≤ 0, |g v| ≤ max 1 ρ := fun v hv ↦ by
      rw [abs_of_nonneg (hg_nn v hv)]
      exact max_le_max (ih.le_one v hv) (ascentForcing_le_rho hρ.le hΔ)
    obtain ⟨hd_lip, hBP, hB_d, _, _⟩ := step_profile_calculus hg_c
      (neg_lt_zero.2 hϖ_pos) hϖ_eq (le_max_of_le_left zero_le_one) hg_bdd
    have hcont_s : ContinuousOn (ascentBeta ρ Δ (n + 1)) (Iic 0) :=
      (continuous_const.add <| intervalIntegral.continuous_primitive
        (fun a b ↦ hd_lip.continuous.intervalIntegrable a b)
        (-ascentRoot ρ Δ n)).continuousOn.congr hBP
    have hd_np : ∀ t ≤ 0, ascentBetaDeriv ρ Δ (n + 1) t ≤ 0 := fun t ht ↦ by
      rw [ascentBetaDeriv_succ_def]; split_ifs with hta
      · exact le_rfl
      · push Not at hta; rw [min_eq_left ht, Left.neg_nonpos_iff]
        exact intervalIntegral.integral_nonneg hta.le fun v hv ↦ hg_nn v (hv.2.trans ht)
    have hanti_s : AntitoneOn (ascentBeta ρ Δ (n + 1)) (Iic 0) :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0) hcont_s
        (fun t ht ↦ by rw [interior_Iic] at ht; exact (hB_d t ht).hasDerivWithinAt)
        (fun t ht ↦ by rw [interior_Iic] at ht; exact hd_np t ht.le)
    have hstrict_s : StrictAntiOn (ascentBeta ρ Δ (n + 1)) (Icc (-ascentRoot ρ Δ n) 0) :=
      strictAntiOn_of_neg_prim (hcont_s.mono fun _ ht ↦ ht.2) hg_c hg_nn
        (fun v hv ↦ (ih.pos v hv).trans_le (le_max_left _ _)) hB_d
        (fun t ht ↦ by
          rw [ite_eq_right_iff.mpr fun h ↦ (not_le.2 ht.1 h).elim, min_eq_left ht.2.le])
    have htail_s : ∀ t ≤ -ascentRoot ρ Δ n, ascentBeta ρ Δ (n + 1) t = 1 := fun t ht ↦ by
      have ht0 : ¬ (0 ≤ t) := not_le.2 (ht.trans_lt (neg_lt_zero.2 hϖ_pos))
      simp [ascentBeta, ht0, show t ≤ -ascentStepRoot ρ Δ (ascentBeta ρ Δ n) from ht]
    refine ⟨hcont_s, fun t ht ↦ ?_, fun t ht ↦ ?_, hanti_s, ascentRoot ρ Δ n, hϖ_pos.le, htail_s⟩
    · rcases le_or_gt t (-ascentRoot ρ Δ n) with hle | hgt
      · rw [htail_s t hle]
      · exact (hanti_s (mem_Iic.2 (by linarith)) ht hgt.le).trans_eq (htail_s _ le_rfl)
    · rcases le_or_gt t (-ascentRoot ρ Δ n) with hle | hgt
      · rw [htail_s t hle]; exact zero_lt_one
      · rw [← ascentBeta_zero_right ρ Δ n]
        exact hstrict_s ⟨hgt.le, ht.le⟩ ⟨by linarith, le_rfl⟩ ht

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentH ρ Δ n` is continuous on $(-\infty, 0]$. -/
theorem continuousOn_ascentH {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    ContinuousOn (ascentH ρ Δ n) (Iic 0) :=
  (existsUnique_stepRoot_of_inv hρ hΔ (ascentIterInv_all hρ hΔ n)).1

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentH ρ Δ n` is strictly decreasing on
$(-\infty, 0]$. -/
theorem strictAntiOn_ascentH {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    StrictAntiOn (ascentH ρ Δ n) (Iic 0) :=
  (existsUnique_stepRoot_of_inv hρ hΔ (ascentIterInv_all hρ hΔ n)).2.1

/-- For $\rho > 0$ and $\Delta \ge 0$, there exists a unique $\varpi > 0$ solving
$h_n(-\varpi) = 1$. -/
theorem existsUnique_pos_ascentH_eq_one {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    ∃! ϖ : ℝ, 0 < ϖ ∧ ascentH ρ Δ n (-ϖ) = 1 :=
  (existsUnique_stepRoot_of_inv hρ hΔ (ascentIterInv_all hρ hΔ n)).2.2.1

/-- For $\rho > 0$ and $\Delta \ge 0$, every root iterate `ascentRoot ρ Δ n` is positive. -/
theorem ascentRoot_pos {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) : 0 < ascentRoot ρ Δ n :=
  (existsUnique_stepRoot_of_inv hρ hΔ (ascentIterInv_all hρ hΔ n)).2.2.2.1

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentRoot ρ Δ n` satisfies $h_n(-\varpi_n) = 1$. -/
theorem ascentH_neg_ascentRoot {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    ascentH ρ Δ n (-ascentRoot ρ Δ n) = 1 :=
  (existsUnique_stepRoot_of_inv hρ hΔ (ascentIterInv_all hρ hΔ n)).2.2.2.2

/-- Uniqueness characterization of `ascentRoot ρ Δ n` from $h_n(-\varpi) = 1$ with
$\varpi > 0$. -/
theorem eq_ascentRoot_of_ascentH_eq_one {ρ Δ ϖ : ℝ} {n : ℕ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hϖ : 0 < ϖ) (h : ascentH ρ Δ n (-ϖ) = 1) : ϖ = ascentRoot ρ Δ n :=
  (existsUnique_pos_ascentH_eq_one hρ hΔ n).unique ⟨hϖ, h⟩
    ⟨ascentRoot_pos hρ hΔ n, ascentH_neg_ascentRoot hρ hΔ n⟩

/-- For $\rho > 0$, $\Delta \ge 0$, and $t \le -\varpi_n$, $\beta_{n + 1}(t) = 1$. -/
theorem ascentBeta_succ_of_le {ρ Δ t : ℝ} {n : ℕ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (ht : t ≤ -ascentRoot ρ Δ n) : ascentBeta ρ Δ (n + 1) t = 1 := by
  have ht0 : ¬ (0 ≤ t) := not_le.2 (ht.trans_lt (neg_lt_zero.2 (ascentRoot_pos hρ hΔ n)))
  simp [ascentBeta, ht0, show t ≤ -ascentStepRoot ρ Δ (ascentBeta ρ Δ n) from ht]

/-- Explicit double-integral representation of $\beta_{n + 1}$ on $[-\varpi_n, 0]$. -/
theorem ascentBeta_succ_of_mem_Icc {ρ Δ t : ℝ} {n : ℕ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (ht : t ∈ Icc (-ascentRoot ρ Δ n) 0) :
    ascentBeta ρ Δ (n + 1) t =
      1 - ∫ s in (-ascentRoot ρ Δ n)..t, ∫ v in (-ascentRoot ρ Δ n)..s,
        max (ascentBeta ρ Δ n v) (ascentForcing ρ Δ v) := by
  rcases ht.2.eq_or_lt with rfl | ht0
  · rw [ascentBeta_zero_right]; have h1 := ascentH_neg_ascentRoot hρ hΔ n
    dsimp [ascentH] at h1; linarith
  · rcases ht.1.eq_or_lt with rfl | hta
    · rw [ascentBeta_succ_of_le hρ hΔ le_rfl]; simp
    · simp only [ascentBeta, not_le.2 ht0, ↓reduceIte,
        show ¬ (t ≤ -ascentStepRoot ρ Δ (ascentBeta ρ Δ n)) from not_le.2 hta]
      rfl

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentBeta ρ Δ n` is continuous on $(-\infty, 0]$. -/
theorem continuousOn_ascentBeta {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    ContinuousOn (ascentBeta ρ Δ n) (Iic 0) := (ascentIterInv_all hρ hΔ n).cont

/-- For $\rho > 0$, $\Delta \ge 0$, and $t < 0$, `ascentBeta ρ Δ n t` is strictly positive. -/
theorem ascentBeta_pos_of_lt_zero {ρ Δ t : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) (ht : t < 0) :
    0 < ascentBeta ρ Δ n t := (ascentIterInv_all hρ hΔ n).pos t ht

/-- For $\rho > 0$, $\Delta \ge 0$, and $t \le 0$, `ascentBeta ρ Δ n t` is nonnegative. -/
theorem ascentBeta_nonneg {ρ Δ t : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) (ht : t ≤ 0) :
    0 ≤ ascentBeta ρ Δ n t := by
  rcases ht.eq_or_lt with rfl | hlt
  · rcases n with _ | n <;> simp
  · exact (ascentBeta_pos_of_lt_zero hρ hΔ n hlt).le

/-- For $\rho > 0$, $\Delta \ge 0$, and $t \le 0$, `ascentBeta ρ Δ n t` is at most $1$. -/
theorem ascentBeta_le_one {ρ Δ t : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) (ht : t ≤ 0) :
    ascentBeta ρ Δ n t ≤ 1 := (ascentIterInv_all hρ hΔ n).le_one t ht

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentBeta ρ Δ n` is nonincreasing on $(-\infty, 0]$. -/
theorem antitoneOn_ascentBeta {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    AntitoneOn (ascentBeta ρ Δ n) (Iic 0) := (ascentIterInv_all hρ hΔ n).anti

private lemma step_calculus_inst {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    LipschitzWith (Real.toNNReal (max 1 ρ)) (ascentBetaDeriv ρ Δ (n + 1)) ∧
      (∀ t ≤ 0, ascentBeta ρ Δ (n + 1) t =
        1 + ∫ s in (-ascentRoot ρ Δ n)..t, ascentBetaDeriv ρ Δ (n + 1) s) ∧
      (∀ t < 0, HasDerivAt (ascentBeta ρ Δ (n + 1)) (ascentBetaDeriv ρ Δ (n + 1) t) t) ∧
      (∀ t ≤ 0, HasDerivWithinAt (ascentBeta ρ Δ (n + 1))
        (ascentBetaDeriv ρ Δ (n + 1) t) (Iic 0) t) ∧
      (∀ t ∈ Icc (-ascentRoot ρ Δ n) 0, HasDerivWithinAt (ascentBetaDeriv ρ Δ (n + 1))
        (-max (ascentBeta ρ Δ n t) (ascentForcing ρ Δ t)) (Icc (-ascentRoot ρ Δ n) 0) t) := by
  refine step_profile_calculus
    (ContinuousOn.sup (continuousOn_ascentBeta hρ hΔ n) (continuousOn_ascentForcing (ρ := ρ) hΔ))
    (neg_lt_zero.2 (ascentRoot_pos hρ hΔ n)) (ascentH_neg_ascentRoot hρ hΔ n)
    (le_max_of_le_left zero_le_one) fun v hv ↦ ?_
  rw [abs_of_nonneg ((ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _))]
  exact max_le_max (ascentBeta_le_one hρ hΔ n hv) (ascentForcing_le_rho hρ.le hΔ)

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentBetaDeriv ρ Δ n` is globally continuous. -/
theorem continuous_ascentBetaDeriv {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    Continuous (ascentBetaDeriv ρ Δ n) := by
  rcases n with _ | n
  · exact continuous_const
  · exact (step_calculus_inst hρ hΔ n).1.continuous

/-- For $\rho > 0$, $\Delta \ge 0$, and $t < 0$, `ascentBeta ρ Δ n` has derivative
`ascentBetaDeriv ρ Δ n t` at $t$. -/
theorem hasDerivAt_ascentBeta_of_lt_zero {ρ Δ t : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ)
    (ht : t < 0) : HasDerivAt (ascentBeta ρ Δ n) (ascentBetaDeriv ρ Δ n t) t := by
  rcases n with _ | n
  · exact hasDerivAt_const t 1
  · exact (step_calculus_inst hρ hΔ n).2.2.1 t ht

/-- For $\rho > 0$, $\Delta \ge 0$, and $t \le 0$, `ascentBeta ρ Δ n` has derivative within
$(-\infty, 0]$ equal to `ascentBetaDeriv ρ Δ n t`. -/
theorem hasDerivWithinAt_ascentBeta {ρ Δ t : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) (ht : t ≤ 0) :
    HasDerivWithinAt (ascentBeta ρ Δ n) (ascentBetaDeriv ρ Δ n t) (Iic 0) t := by
  rcases n with _ | n
  · exact hasDerivWithinAt_const t (Iic 0) 1
  · exact (step_calculus_inst hρ hΔ n).2.2.2.1 t ht

/-- On $[-\varpi_n, 0]$, `ascentBetaDeriv ρ Δ (n + 1)` has derivative within $[-\varpi_n, 0]$
equal to
$-\max\{\beta_n(t), \rho r_\Delta(\vartheta_\Delta - t - \Delta)\chi_{[-\Delta, 0]}(t)\}$. -/
theorem hasDerivWithinAt_ascentBetaDeriv_succ {ρ Δ t : ℝ} {n : ℕ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (ht : t ∈ Icc (-ascentRoot ρ Δ n) 0) :
    HasDerivWithinAt (ascentBetaDeriv ρ Δ (n + 1))
      (-max (ascentBeta ρ Δ n t) (ascentForcing ρ Δ t)) (Icc (-ascentRoot ρ Δ n) 0) t :=
  (step_calculus_inst hρ hΔ n).2.2.2.2 t ht

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentBeta ρ Δ (n + 1)` is strictly decreasing on
$[-\varpi_n, 0]$. -/
theorem strictAntiOn_ascentBeta_succ {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    StrictAntiOn (ascentBeta ρ Δ (n + 1)) (Icc (-ascentRoot ρ Δ n) 0) :=
  strictAntiOn_of_neg_prim ((continuousOn_ascentBeta hρ hΔ (n + 1)).mono fun _ ht ↦ ht.2)
    (ContinuousOn.sup (continuousOn_ascentBeta hρ hΔ n) (continuousOn_ascentForcing (ρ := ρ) hΔ))
    (fun _ _ ↦ (ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _))
    (fun _ hv ↦ (ascentBeta_pos_of_lt_zero hρ hΔ n hv).trans_le (le_max_left _ _))
    (fun _ ht ↦ hasDerivAt_ascentBeta_of_lt_zero hρ hΔ (n + 1) ht)
    (fun t ht ↦ by
      rw [ascentBetaDeriv_succ_def, ite_eq_right_iff.mpr fun h ↦ (not_le.2 ht.1 h).elim,
        min_eq_left ht.2.le])

private lemma le_ascentBeta_succ_of_ae {ρ Δ : ℝ} {n : ℕ} {x x' x'' : ℝ → ℝ} (hρ : 0 < ρ)
    (hΔ : 0 ≤ Δ) (hx_ac : AbsolutelyContinuousOnInterval x (-ascentRoot ρ Δ n) 0)
    (hx'_ac : AbsolutelyContinuousOnInterval x' (-ascentRoot ρ Δ n) 0)
    (hxd : ∀ᵐ w ∂volume.restrict (Icc (-ascentRoot ρ Δ n) 0), HasDerivAt x (x' w) w)
    (hx'd : ∀ᵐ w ∂volume.restrict (Icc (-ascentRoot ρ Δ n) 0), HasDerivAt x' (x'' w) w)
    (ha : x (-ascentRoot ρ Δ n) ≤ 1) (h0 : x 0 ≤ 0)
    (hineq : ∀ᵐ w ∂volume.restrict (Icc (-ascentRoot ρ Δ n) 0),
      -max (ascentBeta ρ Δ n w) (ascentForcing ρ Δ w) ≤ x'' w) :
    ∀ w ∈ Icc (-ascentRoot ρ Δ n) 0, x w ≤ ascentBeta ρ Δ (n + 1) w := by
  let a := -ascentRoot ρ Δ n
  have ha_lt : a < 0 := neg_lt_zero.2 (ascentRoot_pos hρ hΔ n)
  obtain ⟨hd_lip, hBP, hB_d, _, hBd_d⟩ := step_calculus_inst hρ hΔ n
  have hB_ac : AbsolutelyContinuousOnInterval (ascentBeta ρ Δ (n + 1)) a 0 :=
    (ac_add_prim hd_lip.continuous 1 a a 0).congr fun t ht ↦ by
      rw [uIcc_of_le ha_lt.le] at ht; exact (hBP t ht.2).symm
  have hf_d : ∀ᵐ w ∂volume.restrict (Icc a 0),
      HasDerivAt (fun u ↦ ascentBeta ρ Δ (n + 1) u - x u)
        (ascentBetaDeriv ρ Δ (n + 1) w - x' w) w := by
    filter_upwards [ae_restrict_Icc_of_Ioo fun _ h ↦ h, hxd] with w hioo hxd_w
    exact (hB_d w hioo.2).fun_sub hxd_w
  have hf'_d : ∀ᵐ w ∂volume.restrict (Icc a 0),
      HasDerivAt (fun u ↦ ascentBetaDeriv ρ Δ (n + 1) u - x' u)
        (-max (ascentBeta ρ Δ n w) (ascentForcing ρ Δ w) - x'' w) w := by
    filter_upwards [ae_restrict_Icc_of_Ioo fun _ h ↦ h, hx'd] with w hioo hx'd_w
    exact ((hBd_d w ⟨hioo.1.le, hioo.2.le⟩).hasDerivAt (Icc_mem_nhds hioo.1 hioo.2)).fun_sub hx'd_w
  have hnonneg := nonneg_of_ac_ae_hasDerivAt ha_lt.le (hB_ac.sub hx_ac)
    (hd_lip.lipschitzOnWith.absolutelyContinuousOnInterval.sub hx'_ac) hf_d hf'_d
    (hineq.mono fun _ hw ↦ by linarith)
    (by
      change 0 ≤ ascentBeta ρ Δ (n + 1) a - x a
      rw [ascentBeta_succ_of_le hρ hΔ le_rfl]; linarith)
    (by change 0 ≤ ascentBeta ρ Δ (n + 1) 0 - x 0; rw [ascentBeta_zero_right]; linarith)
  intro w hw; have h := hnonneg w hw; simp only [Pi.sub_apply] at h; linarith

private lemma ascentRoot_le_of_ascentBeta_le {ρ Δ : ℝ} {m n : ℕ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hle : ∀ t ≤ 0, ascentBeta ρ Δ n t ≤ ascentBeta ρ Δ m t) :
    ascentRoot ρ Δ m ≤ ascentRoot ρ Δ n := by
  have hm : -ascentRoot ρ Δ m ≤ 0 := by linarith [ascentRoot_pos hρ hΔ m]
  have hgm := ContinuousOn.sup (continuousOn_ascentBeta hρ hΔ m)
    (continuousOn_ascentForcing (ρ := ρ) hΔ)
  have hgn := ContinuousOn.sup (continuousOn_ascentBeta hρ hΔ n)
    (continuousOn_ascentForcing (ρ := ρ) hΔ)
  have hH_le : ascentH ρ Δ n (-ascentRoot ρ Δ m) ≤ ascentH ρ Δ m (-ascentRoot ρ Δ m) := by
    rw [ascentH, ascentH, doubleIntegral_eq_single hgn hm le_rfl,
      doubleIntegral_eq_single hgm hm le_rfl]
    exact intervalIntegral.integral_mono_on hm
      (((continuousOn_const.sub continuousOn_id).mul
        (hgn.mono Icc_subset_Iic_self)).intervalIntegrable_of_Icc hm)
      (((continuousOn_const.sub continuousOn_id).mul
        (hgm.mono Icc_subset_Iic_self)).intervalIntegrable_of_Icc hm)
      fun w hw ↦ mul_le_mul_of_nonneg_left (max_le_max_right _ (hle w hw.2)) (by linarith [hw.2])
  rw [ascentH_neg_ascentRoot hρ hΔ m, ← ascentH_neg_ascentRoot hρ hΔ n] at hH_le
  by_contra hlt
  linarith [strictAntiOn_ascentH hρ hΔ n (mem_Iic.2 hm)
    (mem_Iic.2 (by linarith [ascentRoot_pos hρ hΔ n]))
    (by linarith : -ascentRoot ρ Δ m < -ascentRoot ρ Δ n)]

private lemma ascentBeta_succ_le_self {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    ∀ n : ℕ, ∀ t ≤ 0, ascentBeta ρ Δ (n + 1) t ≤ ascentBeta ρ Δ n t := by
  intro n; induction n with
  | zero => intro t ht; simpa [ascentBeta_zero] using ascentBeta_le_one hρ hΔ 1 ht
  | succ n ih =>
    have hroot : ascentRoot ρ Δ n ≤ ascentRoot ρ Δ (n + 1) :=
      ascentRoot_le_of_ascentBeta_le hρ hΔ ih
    intro t ht; rcases le_or_gt t (-ascentRoot ρ Δ n) with hle | hgt
    · rw [ascentBeta_succ_of_le hρ hΔ hle]; exact ascentBeta_le_one hρ hΔ (n + 2) ht
    · obtain ⟨hd_lip, hBP, hB_d, _, hBd_d⟩ := step_calculus_inst hρ hΔ (n + 1)
      let a := -ascentRoot ρ Δ n
      have ha_lt : a < 0 := neg_lt_zero.2 (ascentRoot_pos hρ hΔ n)
      have hx_ac : AbsolutelyContinuousOnInterval (ascentBeta ρ Δ (n + 2)) a 0 :=
        (ac_add_prim hd_lip.continuous 1 (-ascentRoot ρ Δ (n + 1)) a 0).congr fun u hu ↦ by
          rw [uIcc_of_le ha_lt.le] at hu; exact (hBP u hu.2).symm
      refine le_ascentBeta_succ_of_ae
        (x'' := fun w ↦ -max (ascentBeta ρ Δ (n + 1) w) (ascentForcing ρ Δ w))
        hρ hΔ hx_ac hd_lip.lipschitzOnWith.absolutelyContinuousOnInterval
        (ae_restrict_Icc_of_Ioo fun w hioo ↦ hB_d w hioo.2)
        (ae_restrict_Icc_of_Ioo fun w hioo ↦ by
          have hioo' : w ∈ Ioo (-ascentRoot ρ Δ (n + 1)) 0 := ⟨by linarith [hioo.1], hioo.2⟩
          exact (hBd_d w ⟨hioo'.1.le, hioo'.2.le⟩).hasDerivAt (Icc_mem_nhds hioo'.1 hioo'.2))
        (ascentBeta_le_one hρ hΔ (n + 2) ha_lt.le) (by simp) ?_ t ⟨hgt.le, ht⟩
      filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
      linarith [max_le_max_right (ascentForcing ρ Δ w) (ih w hw.2)]

/-- Pointwise monotonicity of the ascent iterates: for $m \le n$ and $t \le 0$,
$\beta_n(t) \le \beta_m(t)$. -/
theorem antitone_ascentBeta {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) {m n : ℕ} (hmn : m ≤ n)
    {t : ℝ} (ht : t ≤ 0) : ascentBeta ρ Δ n t ≤ ascentBeta ρ Δ m t :=
  antitone_nat_of_succ_le (f := fun k ↦ ascentBeta ρ Δ k t)
    (fun k ↦ ascentBeta_succ_le_self hρ hΔ k t ht) hmn

/-- Monotonicity of the root iterates: $n \mapsto \varpi_n$ is nondecreasing. -/
theorem monotone_ascentRoot {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) : Monotone (ascentRoot ρ Δ) :=
  monotone_nat_of_le_succ fun n ↦
    ascentRoot_le_of_ascentBeta_le hρ hΔ (ascentBeta_succ_le_self hρ hΔ n)

/-! ### Limiting ascent time $\Psi(\rho, \Delta)$ and profile $y_{\rho, \Delta}$ -/

/-- Limiting minimal ascent time $\Psi(\rho, \Delta) = \sup_{n \in \mathbb{N}} \varpi_n$. -/
noncomputable def ascentPsi (ρ Δ : ℝ) : ℝ := ⨆ n : ℕ, ascentRoot ρ Δ n

/-- Explicit supremum definition of `ascentPsi`. -/
theorem ascentPsi_def (ρ Δ : ℝ) : ascentPsi ρ Δ = ⨆ n : ℕ, ascentRoot ρ Δ n := by rfl

/-- Limiting ascent profile $y_{\rho, \Delta}(w) = \inf_{n \in \mathbb{N}} \beta_n(w)$ on
$(-\infty, 0]$ (extended by $0$ on $(0, +\infty)$). -/
noncomputable def ascentProfile (ρ Δ w : ℝ) : ℝ :=
  if 0 < w then 0 else ⨅ n : ℕ, ascentBeta ρ Δ n w

/-- Explicit unfolding formula for `ascentProfile`. -/
theorem ascentProfile_def (ρ Δ w : ℝ) :
    ascentProfile ρ Δ w = if 0 < w then 0 else ⨅ n : ℕ, ascentBeta ρ Δ n w := by rfl

/-- Explicit derivative $y_{\rho, \Delta}'$ of `ascentProfile`. -/
noncomputable def ascentProfileDeriv (ρ Δ w : ℝ) : ℝ :=
  if w ≤ -ascentPsi ρ Δ then 0
  else -∫ v in (-ascentPsi ρ Δ)..(min w 0), max (ascentProfile ρ Δ v) (ascentForcing ρ Δ v)

/-- Explicit unfolding formula for `ascentProfileDeriv`. -/
theorem ascentProfileDeriv_def (ρ Δ w : ℝ) :
    ascentProfileDeriv ρ Δ w =
      if w ≤ -ascentPsi ρ Δ then 0
      else -∫ v in (-ascentPsi ρ Δ)..(min w 0),
        max (ascentProfile ρ Δ v) (ascentForcing ρ Δ v) := by rfl

/-- At $w = 0$, `ascentProfile` vanishes. -/
@[simp, grind =]
theorem ascentProfile_zero (ρ Δ : ℝ) : ascentProfile ρ Δ 0 = 0 := by
  simp only [ascentProfile, lt_irrefl, ↓reduceIte]
  exact le_antisymm
    ((ciInf_le ⟨0, forall_mem_range.2 fun n ↦ by rcases n with _ | n <;> simp⟩ 1).trans (by simp))
    (le_ciInf fun n ↦ by rcases n with _ | n <;> simp)

/-- For $w \le -\Psi(\rho, \Delta)$, `ascentProfileDeriv ρ Δ w` vanishes. -/
theorem ascentProfileDeriv_of_le_neg_ascentPsi {ρ Δ w : ℝ} (hw : w ≤ -ascentPsi ρ Δ) :
    ascentProfileDeriv ρ Δ w = 0 := by simp [ascentProfileDeriv, hw]

/-- At $w = -\Psi(\rho, \Delta)$, `ascentProfileDeriv` vanishes. -/
@[simp, grind =]
theorem ascentProfileDeriv_neg_ascentPsi (ρ Δ : ℝ) :
    ascentProfileDeriv ρ Δ (-ascentPsi ρ Δ) = 0 := ascentProfileDeriv_of_le_neg_ascentPsi le_rfl

private lemma clamped_cos_le_ascentBeta {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    ∀ n : ℕ, ∀ t ≤ 0, Real.cos (max t (-Real.pi / 2) + Real.pi / 2) ≤ ascentBeta ρ Δ n t := by
  let z : ℝ → ℝ := fun t ↦ Real.cos (max t (-Real.pi / 2) + Real.pi / 2)
  let z' : ℝ → ℝ := fun t ↦ -Real.sin (max t (-Real.pi / 2) + Real.pi / 2)
  let z'' : ℝ → ℝ := fun t ↦ if t ≤ -Real.pi / 2 then 0 else -z t
  have hpi0 : -Real.pi / 2 + Real.pi / 2 = 0 := by ring
  have hz_lip : LipschitzWith 1 z := LipschitzWith.of_dist_le_mul fun u v ↦ by
    have h1 := Real.lipschitzWith_cos.dist_le_mul
      (max u (-Real.pi / 2) + Real.pi / 2) (max v (-Real.pi / 2) + Real.pi / 2)
    have h2 := (LipschitzWith.id.max_const (-Real.pi / 2)).dist_le_mul u v
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_right_eq_sub] at h1 h2
    simpa [z, Real.dist_eq] using h1.trans h2
  have hz'_lip : LipschitzWith 1 z' := LipschitzWith.of_dist_le_mul fun u v ↦ by
    have h1 := Real.lipschitzWith_sin.dist_le_mul
      (max u (-Real.pi / 2) + Real.pi / 2) (max v (-Real.pi / 2) + Real.pi / 2)
    have h2 := (LipschitzWith.id.max_const (-Real.pi / 2)).dist_le_mul u v
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, add_sub_add_right_eq_sub] at h1 h2
    simpa [z', Real.dist_eq, dist_neg_neg] using h1.trans h2
  intro n; induction n with
  | zero => intro t _; simpa [ascentBeta_zero] using Real.cos_le_one _
  | succ n ih =>
    intro t ht; rcases le_or_gt t (-ascentRoot ρ Δ n) with hle | hgt
    · rw [ascentBeta_succ_of_le hρ hΔ hle]; exact Real.cos_le_one _
    · have hnull := compl_finite_ae (finite_singleton (-Real.pi / 2)) (-ascentRoot ρ Δ n) 0
      refine le_ascentBeta_succ_of_ae (x'' := z'') hρ hΔ
        hz_lip.lipschitzOnWith.absolutelyContinuousOnInterval
        hz'_lip.lipschitzOnWith.absolutelyContinuousOnInterval ?_ ?_ (Real.cos_le_one _)
        (by simp [z, max_eq_left (by linarith [Real.pi_pos] : -Real.pi / 2 ≤ 0)])
        ?_ t ⟨hgt.le, ht⟩
      · filter_upwards [hnull] with w hw
        rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 hw) with hlt | hgt'
        · have hz0 : z' w = 0 := by simp [z', max_eq_right hlt.le, hpi0]
          rw [hz0]; exact (hasDerivAt_const w 1).congr_of_eventuallyEq
            (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦ by
              simp [z, max_eq_right hu.le, hpi0])
        · have hd : HasDerivAt (fun u ↦ Real.cos (u + Real.pi / 2)) (z' w) w := by
            simpa [z', max_eq_left hgt'.le] using ((hasDerivAt_id' w).add_const (Real.pi / 2)).cos
          exact hd.congr_of_eventuallyEq
            (Filter.mem_of_superset (Ioi_mem_nhds hgt') fun u hu ↦ by simp [z, max_eq_left hu.le])
      · filter_upwards [hnull] with w hw
        rcases lt_or_gt_of_ne (mem_compl_singleton_iff.1 hw) with hlt | hgt'
        · have hz0 : z'' w = 0 := by simp [z'', hlt.le]
          rw [hz0]; exact (hasDerivAt_const w 0).congr_of_eventuallyEq
            (Filter.mem_of_superset (Iio_mem_nhds hlt) fun u hu ↦ by
              simp [z', max_eq_right hu.le, hpi0])
        · have hd : HasDerivAt (fun u ↦ -Real.sin (u + Real.pi / 2)) (z'' w) w := by
            simpa [z'', z, not_le.2 hgt', max_eq_left hgt'.le] using
              (((hasDerivAt_id' w).add_const (Real.pi / 2)).sin).fun_neg
          exact hd.congr_of_eventuallyEq
            (Filter.mem_of_superset (Ioi_mem_nhds hgt') fun u hu ↦ by simp [z', max_eq_left hu.le])
      · filter_upwards [ae_restrict_mem measurableSet_Icc] with w hw
        dsimp [z'']; split_ifs
        · linarith [(ascentForcing_nonneg hρ.le hΔ (w := w)).trans
            (le_max_right (ascentBeta ρ Δ n w) _)]
        · linarith [(ih w hw.2).trans (le_max_left _ (ascentForcing ρ Δ w))]

/-- Cosine lower bound on $[-\pi / 2, 0]$: $\cos(t + \pi / 2) \le \beta_n(t)$. -/
theorem cos_add_pi_div_two_le_ascentBeta {ρ Δ t : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ)
    (ht : t ∈ Icc (-Real.pi / 2) 0) : Real.cos (t + Real.pi / 2) ≤ ascentBeta ρ Δ n t := by
  simpa [max_eq_left ht.1] using clamped_cos_le_ascentBeta hρ hΔ n t ht.2

/-- Every root iterate satisfies $\varpi_n \le \pi / 2$ for $\rho > 0$ and $\Delta \ge 0$. -/
theorem ascentRoot_le_pi_div_two {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    ascentRoot ρ Δ n ≤ Real.pi / 2 := by
  have hpi : -Real.pi / 2 ≤ 0 := by linarith [Real.pi_pos]
  have hcos_cont : Continuous (fun w ↦ Real.cos (w + Real.pi / 2)) := by fun_prop
  have hg_c := ContinuousOn.sup (continuousOn_ascentBeta hρ hΔ n)
    (continuousOn_ascentForcing (ρ := ρ) hΔ)
  have hcos_int : (∫ v in (-Real.pi / 2)..0, (0 - v) * Real.cos (v + Real.pi / 2)) = 1 := by
    rw [← doubleIntegral_eq_single hcos_cont.continuousOn hpi le_rfl]
    have hin : ∀ s : ℝ, (∫ w in (-Real.pi / 2)..s, Real.cos (w + Real.pi / 2)) = Real.cos s :=
      fun s ↦ by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun w _ ↦ by simpa using ((hasDerivAt_id' w).add_const (Real.pi / 2)).sin)
          (hcos_cont.intervalIntegrable _ _)]
        have h0 : -Real.pi / 2 + Real.pi / 2 = 0 := by ring
        rw [h0, Real.sin_zero, sub_zero, Real.sin_add_pi_div_two]
    simp_rw [hin]
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ Real.hasDerivAt_sin s)
      (Real.continuous_cos.intervalIntegrable _ _)]
    have hneg : -Real.pi / 2 = -(Real.pi / 2) := by ring
    rw [hneg, Real.sin_zero, Real.sin_neg, Real.sin_pi_div_two]; ring
  have h1_le : 1 ≤ ascentH ρ Δ n (-Real.pi / 2) := by
    rw [← hcos_int, ascentH, doubleIntegral_eq_single hg_c hpi le_rfl]
    exact intervalIntegral.integral_mono_on hpi
      (((continuous_const.sub continuous_id).mul hcos_cont).intervalIntegrable _ _)
      (((continuousOn_const.sub continuousOn_id).mul
        (hg_c.mono Icc_subset_Iic_self)).intervalIntegrable_of_Icc hpi)
      fun w hw ↦ mul_le_mul_of_nonneg_left
        ((cos_add_pi_div_two_le_ascentBeta hρ hΔ n hw).trans (le_max_left _ _))
        (by linarith [hw.2])
  rw [← ascentH_neg_ascentRoot hρ hΔ n] at h1_le
  by_contra hlt
  linarith [strictAntiOn_ascentH hρ hΔ n
    (mem_Iic.2 (by linarith [ascentRoot_pos hρ hΔ n])) (mem_Iic.2 hpi)
    (by linarith : -ascentRoot ρ Δ n < -Real.pi / 2)]

/-- Every root iterate $\varpi_n$ is at most $\Psi(\rho, \Delta)$. -/
theorem ascentRoot_le_ascentPsi {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) :
    ascentRoot ρ Δ n ≤ ascentPsi ρ Δ :=
  le_ciSup ⟨Real.pi / 2, forall_mem_range.2 (ascentRoot_le_pi_div_two hρ hΔ)⟩ n

/-- The limiting minimal ascent time satisfies $\Psi(\rho, \Delta) \le \pi / 2$. -/
theorem ascentPsi_le_pi_div_two {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    ascentPsi ρ Δ ≤ Real.pi / 2 := ciSup_le (ascentRoot_le_pi_div_two hρ hΔ)

/-- The limiting minimal ascent time $\Psi(\rho, \Delta)$ is strictly positive. -/
theorem ascentPsi_pos {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) : 0 < ascentPsi ρ Δ :=
  (ascentRoot_pos hρ hΔ 0).trans_le (ascentRoot_le_ascentPsi hρ hΔ 0)

/-- The monotone root sequence $\varpi_n$ converges to $\Psi(\rho, \Delta)$ as $n \to \infty$. -/
theorem tendsto_ascentRoot {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    Tendsto (ascentRoot ρ Δ) atTop (𝓝 (ascentPsi ρ Δ)) :=
  tendsto_atTop_ciSup (monotone_ascentRoot hρ hΔ)
    ⟨Real.pi / 2, forall_mem_range.2 (ascentRoot_le_pi_div_two hρ hΔ)⟩

/-- Pointwise convergence of $\beta_n(w)$ to `ascentProfile ρ Δ w` on $(-\infty, 0]$. -/
theorem tendsto_ascentBeta {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hw : w ≤ 0) :
    Tendsto (fun n ↦ ascentBeta ρ Δ n w) atTop (𝓝 (ascentProfile ρ Δ w)) := by
  rw [ascentProfile, ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hw h).elim]
  exact tendsto_atTop_ciInf (fun _ _ hmn ↦ antitone_ascentBeta hρ hΔ hmn hw)
    ⟨0, forall_mem_range.2 fun n ↦ ascentBeta_nonneg hρ hΔ n hw⟩

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfile ρ Δ` is nonnegative everywhere. -/
theorem ascentProfile_nonneg {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) : 0 ≤ ascentProfile ρ Δ w := by
  rw [ascentProfile]; split_ifs with hw
  · exact le_rfl
  · exact le_ciInf fun n ↦ ascentBeta_nonneg hρ hΔ n (not_lt.1 hw)

/-- For $\rho > 0$, $\Delta \ge 0$, and $w \le 0$, `ascentProfile ρ Δ w` is bounded by
$\beta_n(w)$. -/
theorem ascentProfile_le_ascentBeta {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (n : ℕ) (hw : w ≤ 0) :
    ascentProfile ρ Δ w ≤ ascentBeta ρ Δ n w := by
  rw [ascentProfile, ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hw h).elim]
  exact ciInf_le ⟨0, forall_mem_range.2 fun k ↦ ascentBeta_nonneg hρ hΔ k hw⟩ n

/-- For $\rho > 0$, $\Delta \ge 0$, and $w \le 0$, `ascentProfile ρ Δ w` is at most $1$. -/
theorem ascentProfile_le_one {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hw : w ≤ 0) :
    ascentProfile ρ Δ w ≤ 1 :=
  (ascentProfile_le_ascentBeta hρ hΔ 0 hw).trans_eq (ascentBeta_zero ρ Δ w)

/-- For $w \le -\Psi(\rho, \Delta)$, the limiting ascent profile equals $1$. -/
theorem ascentProfile_of_le_neg_ascentPsi {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hw : w ≤ -ascentPsi ρ Δ) : ascentProfile ρ Δ w = 1 := by
  have hw0 : w ≤ 0 := hw.trans (by linarith [ascentPsi_pos hρ hΔ])
  rw [ascentProfile, ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hw0 h).elim]
  have hall : ∀ n : ℕ, ascentBeta ρ Δ n w = 1 := fun n ↦ by
    rcases n with _ | n
    · rfl
    · exact ascentBeta_succ_of_le hρ hΔ (by linarith [ascentRoot_le_ascentPsi hρ hΔ n])
  simp [hall]

/-- Cosine lower bound for the limiting ascent profile on $[-\pi / 2, 0]$. -/
theorem cos_add_pi_div_two_le_ascentProfile {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hw : w ∈ Icc (-Real.pi / 2) 0) : Real.cos (w + Real.pi / 2) ≤ ascentProfile ρ Δ w := by
  rw [ascentProfile, ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hw.2 h).elim]
  exact le_ciInf fun n ↦ cos_add_pi_div_two_le_ascentBeta hρ hΔ n hw

/-- For $\rho > 0$, $\Delta \ge 0$, and $w < 0$, `ascentProfile ρ Δ w` is strictly positive. -/
theorem ascentProfile_pos_of_lt_zero {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hw : w < 0) :
    0 < ascentProfile ρ Δ w := by
  rcases le_or_gt w (-Real.pi / 2) with hle | hgt
  · rw [ascentProfile_of_le_neg_ascentPsi hρ hΔ (by linarith [ascentPsi_le_pi_div_two hρ hΔ])]
    exact zero_lt_one
  · exact (Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩).trans_le
      (cos_add_pi_div_two_le_ascentProfile hρ hΔ ⟨hgt.le, hw.le⟩)

/-- For $\rho > 0$, $\Delta \ge 0$, and $w \in [-\Psi(\rho, \Delta), 0)$,
`ascentProfile ρ Δ w` is strictly positive. -/
theorem ascentProfile_pos {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hw : w ∈ Ico (-ascentPsi ρ Δ) 0) : 0 < ascentProfile ρ Δ w :=
  ascentProfile_pos_of_lt_zero hρ hΔ hw.2

private lemma lipschitzWith_ascentProfile {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    LipschitzWith (Real.toNNReal ((Real.pi / 2) * max 1 ρ)) (ascentProfile ρ Δ) := by
  let L : ℝ := (Real.pi / 2) * max 1 ρ
  have hL : 0 ≤ L := mul_nonneg (by positivity) (le_max_of_le_left zero_le_one)
  have hlip_b : ∀ n : ℕ, ∀ u ≤ 0, ∀ v ≤ 0,
      |ascentBeta ρ Δ n u - ascentBeta ρ Δ n v| ≤ L * |u - v| := fun n u hu v hv ↦ by
    have hnorm := (convex_Iic (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (C := L)
      (fun t ht ↦ hasDerivWithinAt_ascentBeta hρ hΔ n ht)
      (fun t ht ↦ by
        have ht0 : t ≤ 0 := mem_Iic.1 ht
        rcases n with _ | n
        · simpa using hL
        · rw [ascentBetaDeriv_succ_def]; split_ifs with hta
          · simpa using hL
          · push Not at hta; rw [min_eq_left ht0, norm_neg]
            have hb := intervalIntegral.norm_integral_le_of_norm_le_const (C := max 1 ρ)
              (a := -ascentRoot ρ Δ n) (b := t)
              (f := fun w ↦ max (ascentBeta ρ Δ n w) (ascentForcing ρ Δ w)) fun w hw ↦ by
                rw [uIoc_of_le hta.le] at hw
                rw [Real.norm_of_nonneg
                  ((ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _))]
                exact max_le_max (ascentBeta_le_one hρ hΔ n (hw.2.trans ht0))
                  (ascentForcing_le_rho hρ.le hΔ)
            have hlen : |t - -ascentRoot ρ Δ n| ≤ Real.pi / 2 := by
              rw [abs_of_nonneg (by linarith)]; linarith [ascentRoot_le_pi_div_two hρ hΔ n]
            exact hb.trans ((mul_le_mul_of_nonneg_left hlen
              (le_max_of_le_left zero_le_one)).trans_eq (mul_comm (max 1 ρ) (Real.pi / 2))))
      hv hu
    simpa [Real.norm_eq_abs] using hnorm
  have hlip_iic : ∀ u ≤ 0, ∀ v ≤ 0, |ascentProfile ρ Δ u - ascentProfile ρ Δ v| ≤ L * |u - v| :=
    fun u hu v hv ↦ le_of_tendsto
      (((tendsto_ascentBeta hρ hΔ hu).sub (tendsto_ascentBeta hρ hΔ hv)).abs)
      (Filter.Eventually.of_forall fun n ↦ hlip_b n u hu v hv)
  have hclamp : ∀ w : ℝ, ascentProfile ρ Δ w = ascentProfile ρ Δ (min w 0) := fun w ↦ by
    rcases le_or_gt w 0 with hw | hw
    · rw [min_eq_left hw]
    · rw [min_eq_right hw.le, ascentProfile_zero, ascentProfile,
        ite_eq_left_iff.mpr fun h ↦ absurd hw h]
  rw [lipschitzWith_iff_dist_le_mul]; intro u v
  rw [Real.coe_toNNReal L hL, hclamp u, hclamp v, Real.dist_eq, Real.dist_eq]
  have hmin := (LipschitzWith.id.min_const (0 : ℝ)).dist_le_mul u v
  simp only [NNReal.coe_one, one_mul, Real.dist_eq] at hmin
  exact (hlip_iic _ (min_le_right u 0) _ (min_le_right v 0)).trans
    (mul_le_mul_of_nonneg_left hmin hL)

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfile ρ Δ` is globally continuous. -/
theorem continuous_ascentProfile {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    Continuous (ascentProfile ρ Δ) := (lipschitzWith_ascentProfile hρ hΔ).continuous

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfile ρ Δ` is continuous on $(-\infty, 0]$. -/
theorem continuousOn_ascentProfile {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    ContinuousOn (ascentProfile ρ Δ) (Iic 0) := (continuous_ascentProfile hρ hΔ).continuousOn

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfile ρ Δ` is absolutely continuous on every
compact interval. -/
theorem absolutelyContinuousOnInterval_ascentProfile {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (a b : ℝ) : AbsolutelyContinuousOnInterval (ascentProfile ρ Δ) a b :=
  (lipschitzWith_ascentProfile hρ hΔ).lipschitzOnWith.absolutelyContinuousOnInterval

/-- Uniform convergence of the iterates $\beta_n$ to `ascentProfile ρ Δ` on $[-\pi / 2, 0]$. -/
theorem tendstoUniformlyOn_ascentBeta {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    TendstoUniformlyOn (ascentBeta ρ Δ) (ascentProfile ρ Δ) atTop (Icc (-Real.pi / 2) 0) :=
  Antitone.tendstoUniformlyOn_of_forall_tendsto isCompact_Icc
    (fun n ↦ (continuousOn_ascentBeta hρ hΔ n).mono fun _ h ↦ h.2)
    (fun _ hw _ _ hmn ↦ antitone_ascentBeta hρ hΔ hmn hw.2)
    ((continuousOn_ascentProfile hρ hΔ).mono fun _ h ↦ h.2)
    (fun _ hw ↦ tendsto_ascentBeta hρ hΔ hw.2)

/-- Explicit double-integral representation of `ascentProfile ρ Δ` on
$[-\Psi(\rho, \Delta), 0]$. -/
theorem ascentProfile_eq_sub_integral {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hw : w ∈ Icc (-ascentPsi ρ Δ) 0) :
    ascentProfile ρ Δ w =
      1 - ∫ s in (-ascentPsi ρ Δ)..w, ∫ v in (-ascentPsi ρ Δ)..s,
        max (ascentProfile ρ Δ v) (ascentForcing ρ Δ v) := by
  rcases hw.1.eq_or_lt with rfl | hgt
  · rw [ascentProfile_of_le_neg_ascentPsi hρ hΔ le_rfl]; simp
  · let a := -ascentPsi ρ Δ
    let g_inf : ℝ → ℝ := fun v ↦ max (ascentProfile ρ Δ v) (ascentForcing ρ Δ v)
    let g_n : ℕ → ℝ → ℝ := fun n v ↦ max (ascentBeta ρ Δ n v) (ascentForcing ρ Δ v)
    have hg_inf_c := ContinuousOn.sup (continuousOn_ascentProfile hρ hΔ)
      (continuousOn_ascentForcing (ρ := ρ) hΔ)
    have hg_n_c : ∀ n, ContinuousOn (g_n n) (Iic 0) := fun n ↦
      ContinuousOn.sup (continuousOn_ascentBeta hρ hΔ n) (continuousOn_ascentForcing (ρ := ρ) hΔ)
    have ha_pi : -Real.pi / 2 ≤ a := by linarith [ascentPsi_le_pi_div_two hρ hΔ]
    rw [doubleIntegral_eq_single hg_inf_c (hw.1.trans hw.2) hw.2]
    have hfixed : Tendsto (fun n ↦ ∫ v in a..w, (w - v) * g_n n v) atTop
        (𝓝 (∫ v in a..w, (w - v) * g_inf v)) := by
      refine TendstoUniformlyOn.tendsto_intervalIntegral_of_continuousOn
        (Filter.Eventually.of_forall fun n ↦ by
          rw [uIcc_of_le hw.1]
          exact (continuousOn_const.sub continuousOn_id).mul
            ((hg_n_c n).mono fun _ h ↦ h.2.trans hw.2)) ?_
      rw [uIcc_of_le hw.1, Metric.tendstoUniformlyOn_iff]; intro ε hε
      filter_upwards [Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_ascentBeta hρ hΔ)
        (ε / (Real.pi / 2 + 1)) (by positivity)] with n hn v hv
      have hd := hn v ⟨ha_pi.trans hv.1, hv.2.trans hw.2⟩
      rw [Real.dist_eq] at hd ⊢
      have hmax_le : |g_inf v - g_n n v| ≤ |ascentProfile ρ Δ v - ascentBeta ρ Δ n v| := by
        simpa [g_inf, g_n] using abs_max_sub_max_le_max
          (ascentProfile ρ Δ v) (ascentForcing ρ Δ v) (ascentBeta ρ Δ n v) (ascentForcing ρ Δ v)
      calc
        |(w - v) * g_inf v - (w - v) * g_n n v|
            = (w - v) * |g_inf v - g_n n v| := by
              rw [← mul_sub, abs_mul, abs_of_nonneg (sub_nonneg.2 hv.2)]
        _ ≤ (Real.pi / 2 + 1) * |ascentProfile ρ Δ v - ascentBeta ρ Δ n v| :=
              mul_le_mul (by linarith [hv.1, hw.2, ha_pi]) hmax_le (abs_nonneg _) (by positivity)
        _ < (Real.pi / 2 + 1) * (ε / (Real.pi / 2 + 1)) :=
              mul_lt_mul_of_pos_left hd (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    have htail : Tendsto (fun n ↦ ∫ v in a..(-ascentRoot ρ Δ n), (w - v) * g_n n v) atTop
        (𝓝 0) := by
      refine tendsto_zero_iff_norm_tendsto_zero.2 <| squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ ?_) (by
          have ht := (((tendsto_ascentRoot hρ hΔ).neg.sub_const a).abs).const_mul
            ((Real.pi / 2) * max 1 ρ)
          simpa only [a, sub_self, abs_zero, mul_zero] using ht)
      have han : a ≤ -ascentRoot ρ Δ n := by linarith [ascentRoot_le_ascentPsi hρ hΔ n]
      exact intervalIntegral.norm_integral_le_of_norm_le_const (C := (Real.pi / 2) * max 1 ρ)
        (a := a) (b := -ascentRoot ρ Δ n) (f := fun v ↦ (w - v) * g_n n v) fun v hv ↦ by
          rw [uIoc_of_le han] at hv
          have hv0 : v ≤ 0 := hv.2.trans (by linarith [ascentRoot_pos hρ hΔ n])
          rw [Real.norm_eq_abs, abs_mul]
          refine mul_le_mul
            (by rw [abs_le]; constructor <;> linarith [hv.1, hv0, hw.1, hw.2, ha_pi])
            ?_ (abs_nonneg _) (by positivity)
          rw [abs_of_nonneg ((ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _))]
          exact max_le_max (ascentBeta_le_one hρ hΔ n hv0) (ascentForcing_le_rho hρ.le hΔ)
    have hlim_rhs : Tendsto (fun n ↦ 1 - ∫ s in (-ascentRoot ρ Δ n)..w,
        ∫ v in (-ascentRoot ρ Δ n)..s, g_n n v) atTop
        (𝓝 (1 - ∫ v in a..w, (w - v) * g_inf v)) := by
      have hsub := (tendsto_const_nhds (x := (1 : ℝ))).sub (hfixed.sub htail)
      rw [sub_zero] at hsub
      refine hsub.congr' ?_
      filter_upwards [(tendsto_ascentRoot hρ hΔ).neg.eventually (Iio_mem_nhds hgt)] with n hn
      have han0 : -ascentRoot ρ Δ n ≤ 0 := hn.le.trans hw.2
      rw [doubleIntegral_eq_single (hg_n_c n) han0 hw.2]
      have hi : ∀ p q : ℝ, p ≤ q → q ≤ 0 →
          IntervalIntegrable (fun v ↦ (w - v) * g_n n v) volume p q := fun p q hpq hq0 ↦
        ((continuousOn_const.sub continuousOn_id).mul
          ((hg_n_c n).mono fun _ (h : _ ∈ Icc p q) ↦ h.2.trans hq0)).intervalIntegrable_of_Icc hpq
      have hadj := intervalIntegral.integral_add_adjacent_intervals
        (hi a (-ascentRoot ρ Δ n) (by linarith [ascentRoot_le_ascentPsi hρ hΔ n]) han0)
        (hi (-ascentRoot ρ Δ n) w hn.le hw.2)
      linarith
    exact tendsto_nhds_unique ((tendsto_add_atTop_iff_nat 1).2 (tendsto_ascentBeta hρ hΔ hw.2))
      (hlim_rhs.congr' (((tendsto_ascentRoot hρ hΔ).neg.eventually (Iio_mem_nhds hgt)).mono
        fun n hn ↦ (ascentBeta_succ_of_mem_Icc hρ hΔ ⟨hn.le, hw.2⟩).symm))

/-- Total integral normalization of the limiting profile on $[-\Psi(\rho, \Delta), 0]$. -/
theorem integral_max_ascentProfile_eq_one {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    (∫ s in (-ascentPsi ρ Δ)..0, ∫ v in (-ascentPsi ρ Δ)..s,
      max (ascentProfile ρ Δ v) (ascentForcing ρ Δ v)) = 1 := by
  have h0 := ascentProfile_eq_sub_integral hρ hΔ ⟨by linarith [ascentPsi_pos hρ hΔ], le_rfl⟩
  rw [ascentProfile_zero] at h0; linarith

private lemma profile_calculus_inst {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    LipschitzWith (Real.toNNReal (max 1 ρ)) (ascentProfileDeriv ρ Δ) ∧
      (∀ w < 0, HasDerivAt (ascentProfile ρ Δ) (ascentProfileDeriv ρ Δ w) w) ∧
      (∀ w ≤ 0, HasDerivWithinAt (ascentProfile ρ Δ) (ascentProfileDeriv ρ Δ w) (Iic 0) w) ∧
      (∀ w ∈ Icc (-ascentPsi ρ Δ) 0, HasDerivWithinAt (ascentProfileDeriv ρ Δ)
        (-max (ascentProfile ρ Δ w) (ascentForcing ρ Δ w)) (Icc (-ascentPsi ρ Δ) 0) w) := by
  obtain ⟨hd_lip, _, hd_lt, hd_le, hd2⟩ := step_profile_calculus
    (ContinuousOn.sup (continuousOn_ascentProfile hρ hΔ) (continuousOn_ascentForcing (ρ := ρ) hΔ))
    (neg_lt_zero.2 (ascentPsi_pos hρ hΔ)) (integral_max_ascentProfile_eq_one hρ hΔ)
    (le_max_of_le_left zero_le_one) fun v hv ↦ by
      rw [abs_of_nonneg ((ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _))]
      exact max_le_max (ascentProfile_le_one hρ hΔ hv) (ascentForcing_le_rho hρ.le hΔ)
  have hstep : ∀ w ≤ 0, ascentProfile ρ Δ w =
      (if 0 ≤ w then 0 else if w ≤ -ascentPsi ρ Δ then 1
        else 1 - ∫ s in (-ascentPsi ρ Δ)..w, ∫ v in (-ascentPsi ρ Δ)..s,
          max (ascentProfile ρ Δ v) (ascentForcing ρ Δ v)) := fun w hw ↦ by
    rcases hw.eq_or_lt with rfl | hlt
    · simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.2 hlt h).elim]; split_ifs with hpsi
      · exact ascentProfile_of_le_neg_ascentPsi hρ hΔ hpsi
      · push Not at hpsi; exact ascentProfile_eq_sub_integral hρ hΔ ⟨hpsi.le, hlt.le⟩
  exact ⟨hd_lip, fun w hw ↦ (hd_lt w hw).congr_of_eventuallyEq
      (Filter.mem_of_superset (Iio_mem_nhds hw) fun u hu ↦ hstep u hu.le),
    fun w hw ↦ (hd_le w hw).congr (fun u hu ↦ hstep u hu) (hstep w hw), hd2⟩

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfileDeriv ρ Δ` is globally continuous. -/
theorem continuous_ascentProfileDeriv {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    Continuous (ascentProfileDeriv ρ Δ) := (profile_calculus_inst hρ hΔ).1.continuous

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfileDeriv ρ Δ` is absolutely continuous on every
compact interval. -/
theorem absolutelyContinuousOnInterval_ascentProfileDeriv {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (a b : ℝ) : AbsolutelyContinuousOnInterval (ascentProfileDeriv ρ Δ) a b :=
  (profile_calculus_inst hρ hΔ).1.lipschitzOnWith.absolutelyContinuousOnInterval

/-- For $\rho > 0$, $\Delta \ge 0$, and $w < 0$, `ascentProfile ρ Δ` has derivative
`ascentProfileDeriv ρ Δ w` at $w$. -/
theorem hasDerivAt_ascentProfile {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hw : w < 0) :
    HasDerivAt (ascentProfile ρ Δ) (ascentProfileDeriv ρ Δ w) w :=
  (profile_calculus_inst hρ hΔ).2.1 w hw

/-- For $\rho > 0$, $\Delta \ge 0$, and $w \le 0$, `ascentProfile ρ Δ` has derivative within
$(-\infty, 0]$ equal to `ascentProfileDeriv ρ Δ w`. -/
theorem hasDerivWithinAt_ascentProfile {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) (hw : w ≤ 0) :
    HasDerivWithinAt (ascentProfile ρ Δ) (ascentProfileDeriv ρ Δ w) (Iic 0) w :=
  (profile_calculus_inst hρ hΔ).2.2.1 w hw

/-- Second-order boundary value problem equation on $[-\Psi(\rho, \Delta), 0]$:
`ascentProfileDeriv ρ Δ` has derivative within $[-\Psi(\rho, \Delta), 0]$ equal to
$-\max\{y_{\rho, \Delta}(w),
\rho r_\Delta(\vartheta_\Delta - w - \Delta)\chi_{[-\Delta, 0]}(w)\}$. -/
theorem hasDerivWithinAt_ascentProfileDeriv {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hw : w ∈ Icc (-ascentPsi ρ Δ) 0) :
    HasDerivWithinAt (ascentProfileDeriv ρ Δ)
      (-max (ascentProfile ρ Δ w) (ascentForcing ρ Δ w)) (Icc (-ascentPsi ρ Δ) 0) w :=
  (profile_calculus_inst hρ hΔ).2.2.2 w hw

/-- On $(-\Psi(\rho, \Delta), 0)$, `ascentProfileDeriv ρ Δ` has derivative
$-\max\{y_{\rho, \Delta}(w),
\rho r_\Delta(\vartheta_\Delta - w - \Delta)\chi_{[-\Delta, 0]}(w)\}$. -/
theorem hasDerivAt_ascentProfileDeriv {ρ Δ w : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hw : w ∈ Ioo (-ascentPsi ρ Δ) 0) :
    HasDerivAt (ascentProfileDeriv ρ Δ)
      (-max (ascentProfile ρ Δ w) (ascentForcing ρ Δ w)) w :=
  (hasDerivWithinAt_ascentProfileDeriv hρ hΔ ⟨hw.1.le, hw.2.le⟩).hasDerivAt
    (Icc_mem_nhds hw.1 hw.2)

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfile ρ Δ` is nonincreasing on $(-\infty, 0]$. -/
theorem antitoneOn_ascentProfile {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    AntitoneOn (ascentProfile ρ Δ) (Iic 0) := fun _ hu _ hv huv ↦
  le_of_tendsto_of_tendsto (tendsto_ascentBeta hρ hΔ hv) (tendsto_ascentBeta hρ hΔ hu)
    (Filter.Eventually.of_forall fun n ↦ antitoneOn_ascentBeta hρ hΔ n hu hv huv)

/-- For $\rho > 0$ and $\Delta \ge 0$, `ascentProfile ρ Δ` is strictly decreasing on
$[-\Psi(\rho, \Delta), 0]$. -/
theorem strictAntiOn_ascentProfile {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    StrictAntiOn (ascentProfile ρ Δ) (Icc (-ascentPsi ρ Δ) 0) :=
  strictAntiOn_of_neg_prim ((continuousOn_ascentProfile hρ hΔ).mono fun _ hw ↦ hw.2)
    (ContinuousOn.sup (continuousOn_ascentProfile hρ hΔ) (continuousOn_ascentForcing (ρ := ρ) hΔ))
    (fun _ _ ↦ (ascentForcing_nonneg hρ.le hΔ).trans (le_max_right _ _))
    (fun _ hv ↦ (ascentProfile_pos_of_lt_zero hρ hΔ hv).trans_le (le_max_left _ _))
    (fun _ hw ↦ hasDerivAt_ascentProfile hρ hΔ hw)
    (fun w hw ↦ by
      rw [ascentProfileDeriv_def, ite_eq_right_iff.mpr fun h ↦ (not_le.2 hw.1 h).elim,
        min_eq_left hw.2.le])

/-- Left derivative estimate $y_{\rho, \Delta}'(0) \le -1$. -/
theorem ascentProfileDeriv_zero_le_neg_one {ρ Δ : ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ) :
    ascentProfileDeriv ρ Δ 0 ≤ -1 := by
  have hd_y := (hasDerivWithinAt_ascentProfile hρ hΔ le_rfl).mono Iio_subset_Iic_self
  have hd_sin : HasDerivWithinAt (fun w : ℝ ↦ -Real.sin w) (-1) (Iio 0) 0 := by
    simpa using (Real.hasDerivAt_sin 0).fun_neg.hasDerivWithinAt (s := Iio 0)
  rw [hasDerivWithinAt_iff_tendsto_slope' (by simp : (0 : ℝ) ∉ Iio 0)] at hd_y hd_sin
  refine le_of_tendsto_of_tendsto hd_y hd_sin ?_
  filter_upwards [Ioo_mem_nhdsLT (by linarith [Real.pi_pos] : -Real.pi / 2 < 0)] with w hw
  rw [slope_def_field, slope_def_field, ascentProfile_zero, Real.sin_zero, neg_zero,
    sub_zero, sub_zero, sub_zero]
  have hcos : -Real.sin w ≤ ascentProfile ρ Δ w := by
    simpa [Real.cos_add_pi_div_two] using
      cos_add_pi_div_two_le_ascentProfile hρ hΔ ⟨hw.1.le, hw.2.le⟩
  exact div_le_div_of_nonpos_of_le hw.2.le hcos

/-! ### Subharmonic differential inequality comparison on $[-\Psi(\rho, \Delta), 0]$ -/

/-- Comparison principle in almost-everywhere derivative form bounding nonnegative profiles on
$[-\Psi(\rho, \Delta), 0]$ by `ascentProfile ρ Δ`. -/
theorem le_ascentProfile_of_ae_hasDerivAt {ρ Δ : ℝ} {x x' x'' : ℝ → ℝ} (hρ : 0 < ρ)
    (hΔ : 0 ≤ Δ) (hx_ac : AbsolutelyContinuousOnInterval x (-ascentPsi ρ Δ) 0)
    (hx'_ac : AbsolutelyContinuousOnInterval x' (-ascentPsi ρ Δ) 0)
    (hxd : ∀ᵐ w ∂volume.restrict (Icc (-ascentPsi ρ Δ) 0), HasDerivAt x (x' w) w)
    (hx'd : ∀ᵐ w ∂volume.restrict (Icc (-ascentPsi ρ Δ) 0), HasDerivAt x' (x'' w) w)
    (hx_bdd : ∀ w ∈ Icc (-ascentPsi ρ Δ) 0, 0 ≤ x w ∧ x w ≤ 1) (hx_zero : x 0 = 0)
    (hx_ineq : ∀ᵐ w ∂volume.restrict (Icc (-ascentPsi ρ Δ) 0),
      0 ≤ x'' w + max (sSup (x '' Icc w 0)) (ascentForcing ρ Δ w)) :
    ∀ w ∈ Icc (-ascentPsi ρ Δ) 0, x w ≤ ascentProfile ρ Δ w := by
  have hbeta : ∀ n : ℕ, ∀ w ∈ Icc (-ascentPsi ρ Δ) 0, x w ≤ ascentBeta ρ Δ n w := by
    intro n; induction n with
    | zero => intro w hw; simpa [ascentBeta_zero] using (hx_bdd w hw).2
    | succ n ih =>
      have hsub_i : Icc (-ascentRoot ρ Δ n) 0 ⊆ Icc (-ascentPsi ρ Δ) 0 :=
        Icc_subset_Icc (by linarith [ascentRoot_le_ascentPsi hρ hΔ n]) le_rfl
      have hsub_u : uIcc (-ascentRoot ρ Δ n) 0 ⊆ uIcc (-ascentPsi ρ Δ) 0 := by
        rw [uIcc_of_le (by linarith [ascentRoot_pos hρ hΔ n]),
          uIcc_of_le (by linarith [ascentPsi_pos hρ hΔ])]
        exact hsub_i
      intro w hw; rcases le_or_gt w (-ascentRoot ρ Δ n) with hle | hgt
      · rw [ascentBeta_succ_of_le hρ hΔ hle]; exact (hx_bdd w hw).2
      · refine le_ascentBeta_succ_of_ae hρ hΔ (hx_ac.mono hsub_u) (hx'_ac.mono hsub_u)
          (ae_restrict_of_ae_restrict_of_subset hsub_i hxd)
          (ae_restrict_of_ae_restrict_of_subset hsub_i hx'd)
          (hx_bdd _ (hsub_i ⟨le_rfl, by linarith [ascentRoot_pos hρ hΔ n]⟩)).2 hx_zero.le ?_
          w ⟨hgt.le, hw.2⟩
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset hsub_i hx_ineq] with u hu hu_ineq
        have hsup_le : sSup (x '' Icc u 0) ≤ ascentBeta ρ Δ n u := by
          refine csSup_le ((nonempty_Icc.2 hu.2).image x) ?_
          rintro _ ⟨v, hv, rfl⟩
          exact (ih v ⟨(hsub_i hu).1.trans hv.1, hv.2⟩).trans
            (antitoneOn_ascentBeta hρ hΔ n hu.2 hv.2 hv.1)
        linarith [max_le_max_right (ascentForcing ρ Δ u) hsup_le]
  intro w hw
  rw [ascentProfile, ite_eq_right_iff.mpr fun h ↦ (not_lt.2 hw.2 h).elim]
  exact le_ciInf fun n ↦ hbeta n w hw

/-- Subharmonic comparison principle on $[-\Psi(\rho, \Delta), 0]$ in `derivWithin` form bounding
absolutely continuous nonnegative profiles $x \le 1$ by $y_{\rho, \Delta}$. -/
theorem le_ascentProfile_of_subharmonic {ρ Δ : ℝ} {x : ℝ → ℝ} (hρ : 0 < ρ) (hΔ : 0 ≤ Δ)
    (hx_ac : AbsolutelyContinuousOnInterval x (-ascentPsi ρ Δ) 0)
    (hx'_ac : AbsolutelyContinuousOnInterval
      (derivWithin x (Icc (-ascentPsi ρ Δ) 0)) (-ascentPsi ρ Δ) 0)
    (hx_bdd : ∀ w ∈ Icc (-ascentPsi ρ Δ) 0, 0 ≤ x w ∧ x w ≤ 1) (hx_zero : x 0 = 0)
    (hx_ineq : ∀ᵐ w ∂volume.restrict (Icc (-ascentPsi ρ Δ) 0),
      0 ≤ deriv (derivWithin x (Icc (-ascentPsi ρ Δ) 0)) w +
        max (sSup (x '' Icc w 0)) (ascentForcing ρ Δ w)) :
    ∀ w ∈ Icc (-ascentPsi ρ Δ) 0, x w ≤ ascentProfile ρ Δ w := by
  let a := -ascentPsi ρ Δ
  have ha : a < 0 := neg_lt_zero.2 (ascentPsi_pos hρ hΔ)
  let x' := derivWithin x (Icc a 0)
  have hxd_ae : ∀ᵐ w ∂volume.restrict (Icc a 0), HasDerivAt x (x' w) w := by
    have hae_d : ∀ᵐ w ∂volume.restrict (Icc a 0), DifferentiableAt ℝ x w := by
      rw [ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hx_ac.ae_differentiableAt] with w hw hm using hw (by rwa [uIcc_of_le ha.le])
    filter_upwards [ae_restrict_Icc_of_Ioo fun _ h ↦ h, hae_d] with w hioo hdiff
    rw [show x' w = deriv x w from derivWithin_of_mem_nhds (Icc_mem_nhds hioo.1 hioo.2)]
    exact hdiff.hasDerivAt
  have hx'd_ae : ∀ᵐ w ∂volume.restrict (Icc a 0), HasDerivAt x' (deriv x' w) w := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hx'_ac.ae_differentiableAt] with w hw hm
    exact (hw (by rwa [uIcc_of_le ha.le])).hasDerivAt
  exact le_ascentProfile_of_ae_hasDerivAt hρ hΔ hx_ac hx'_ac hxd_ae hx'd_ae hx_bdd hx_zero hx_ineq

end Papers.arxiv_2306_13228
