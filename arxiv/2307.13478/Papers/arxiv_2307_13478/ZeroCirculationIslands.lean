module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil M. Marques, Sílvio Gama, Fernando L.
   Pereira, "Analytic characterization of stability islands on two point vortex systems",
   arXiv:2307.13478 (v1), https://arxiv.org/abs/2307.13478. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2307_13478.ZeroCirculation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stability Islands in the Zero Total Circulation Regime (`arXiv:2307.13478`, Section 2.1)

This module completes the formalization of Section 2.1 of Gil M. Marques, Sílvio Gama, and
Fernando L. Pereira, *"Analytic characterization of stability islands on two point vortex
systems"*, `arXiv:2307.13478v1`, covering the real-axis $t \to +\infty$ asymptotics, the
implicit separatrix curve `\label{eq:frontier_a}`, the quadrant profile $x^2(y)$, the positive
vertical apex $\widetilde{y} > 0$, and the exact integral formulas and rigorous bounds for the
stability island area $A d^2$ and perimeter $(2L + \sqrt{3}) d$ (Table `tb:tab1`).

## Main declarations

* `zeroSumReal_asymptotics_lt_neg_stagnation`, `zeroSumReal_asymptotics_gt_pos_stagnation`, and
  `zeroSumReal_asymptotics_abs_lt_stagnation`: Monotonicity, barrier trapping, and $t \to +\infty$
  limits of real-axis solutions of `\label{eq:real_diff}`.
* `zeroSumSeparatrixPred`, `zeroSumSeparatrixPred_iff_zeroSumModStream_eq_one`, and
  `zeroSumSeparatrixPred_iff_sq_eq`: Implicit separatrix equation `\label{eq:frontier_a}`, its
  four-fold reflection symmetry, equivalence with $\widetilde{\psi}(x, y) = 1$, and quadrant
  representation $x^2(y) = -y^2 + y\coth(y) - \frac{1}{4}$.
* `hasDerivAt_zeroSumIslandProfileSq`, `zeroSumIslandApex`, `zeroSumIslandApex_pos`,
  `zeroSumIslandProfileSq_apex`, `one_lt_zeroSumIslandApex`, and
  `zeroSumIslandApex_lt_thirteen_tenths`: Derivative of the squared profile, existence and
  uniqueness of the positive vertical apex $\widetilde{y} \in (1, 13/10)$, and sign behavior on
  $(0, \widetilde{y})$ and $(\widetilde{y}, \infty)$.
* `zeroSumIslandAreaCoeff`, `zeroSumIslandArea`, `zeroSumIslandArcLength`,
  `zeroSumIslandPerimeter`, `one_lt_zeroSumIslandAreaCoeff`, and
  `four_lt_two_mul_arcLength_add_sqrt_three`: Exact integral formulas for the dimensionless area
  $A \approx 1.425$, island area $A d^2$, quadrant arc length $L \approx 1.506$, and island
  perimeter $(2L + \sqrt{3}) d \approx 4.744\,d$, together with rigorous lower bounds (`1 < A` and
  `4 < 2L + \sqrt{3}`).

## Source correspondence

* `RSPA_Author_tex.tex`, Section 2.1, lines 173–178 (real-axis $t \to +\infty$ asymptotics) and
  lines 235–281 (`\label{eq:frontier_a}`, quadrant profile $x^2(y)$, apex $\widetilde{y}$, area
  $A d^2$, perimeter $(2L + \sqrt{3}) d$, and Table `tb:tab1`).

## Formalization Notes

* None in lines 173–178 or 235–281; see `README.md#formalization-notes` for line 198.
-/

@[expose] public section

namespace Papers.arxiv_2307_13478

open Real Filter Topology MeasureTheory Set

/-! ### Real-axis $t \to +\infty$ asymptotics (`RSPA_Author_tex.tex`, lines 173–178) -/

/-- For $0 < k$, $d \neq 0$, and $x(0) < -\frac{\sqrt{3}}{2}$, a global real-axis solution of
`\label{eq:real_diff}` remains strictly below $-\frac{\sqrt{3}}{2}$ for all $t \ge 0$. -/
theorem zeroSumRealSolution_lt_neg_stagnation {k d : ℝ} (hk : 0 < k) (hd : d ≠ 0) {x : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt x (zeroSumRealField k d (x t)) t)
    (hx0 : x 0 < -(√3 / 2)) {t : ℝ} (ht : 0 ≤ t) :
    x t < -(√3 / 2) := by
  by_contra hnot
  push Not at hnot
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  let S : Set ℝ := Set.Icc 0 t ∩ {s | -(√3 / 2) ≤ x s}
  have hS_comp : IsCompact S := isCompact_Icc.inter_right (isClosed_le continuous_const hx_cont)
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hS_comp.exists_isLeast hS_ne
  have hs₀_ge : -(√3 / 2) ≤ x s₀ := hs₀_mem.2
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_mem.1.1 ?_
    rintro rfl
    linarith
  have hlt_left : ∀ u ∈ Set.Ioo 0 s₀, x u < -(√3 / 2) := by
    intro u hu
    by_contra hu_ge
    push Not at hu_ge
    have huS : u ∈ S := ⟨⟨hu.1.le, hu.2.le.trans hs₀_mem.1.2⟩, hu_ge⟩
    linarith [hs₀_min huS, hu.2]
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope x (fun u ↦ zeroSumRealField k d (x u))
    hs₀_pos hx_cont.continuousOn (fun u _ ↦ hode u)
  have hc_abs : √3 / 2 < |x c| := by
    have hxc := hlt_left c hc_mem
    rw [abs_of_neg (by linarith [Real.sqrt_nonneg 3])]
    linarith
  have hderiv_neg : zeroSumRealField k d (x c) < 0 :=
    zeroSumRealField_neg_of_abs_gt hk hd hc_abs
  rw [eq_div_iff (sub_ne_zero.mpr hs₀_pos.ne')] at hc_eq
  nlinarith

/-- For $0 < k$, $d \neq 0$, and $x(0) > \frac{\sqrt{3}}{2}$, a global real-axis solution of
`\label{eq:real_diff}` remains strictly above $\frac{\sqrt{3}}{2}$ for all $t \ge 0$. -/
theorem zeroSumRealSolution_gt_pos_stagnation {k d : ℝ} (hk : 0 < k) (hd : d ≠ 0) {x : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt x (zeroSumRealField k d (x t)) t)
    (hx0 : √3 / 2 < x 0) {t : ℝ} (ht : 0 ≤ t) :
    √3 / 2 < x t := by
  by_contra hnot
  push Not at hnot
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  let S : Set ℝ := Set.Icc 0 t ∩ {s | x s ≤ √3 / 2}
  have hS_comp : IsCompact S := isCompact_Icc.inter_right (isClosed_le hx_cont continuous_const)
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hS_comp.exists_isLeast hS_ne
  have hs₀_le : x s₀ ≤ √3 / 2 := hs₀_mem.2
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_mem.1.1 ?_
    rintro rfl
    linarith
  have hgt_left : ∀ u ∈ Set.Ico 0 s₀, √3 / 2 < x u := by
    intro u hu
    by_contra hu_le
    push Not at hu_le
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hs₀_mem.1.2⟩, hu_le⟩
    linarith [hs₀_min huS, hu.2]
  have hanti : AntitoneOn x (Set.Ico 0 s₀) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope x
        (fun u ↦ zeroSumRealField k d (x u)) hlt hx_cont.continuousOn (fun u _ ↦ hode u)
      have hc_gt : √3 / 2 < x c := hgt_left c ⟨ha.1.trans hc_mem.1.le, hc_mem.2.trans hb.2⟩
      have hc_abs : √3 / 2 < |x c| := by
        rw [abs_of_pos (by linarith [Real.sqrt_nonneg 3])]
        exact hc_gt
      have hderiv_neg : zeroSumRealField k d (x c) < 0 :=
        zeroSumRealField_neg_of_abs_gt hk hd hc_abs
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc_eq
      nlinarith
  set c : ℝ := k / (2 * Real.pi * d ^ 2)
  have hc_pos : 0 < c := div_pos hk (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hd))
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  set M : ℝ := zeroSumRealIntegral (x 0) + c * s₀
  set δ : ℝ := Real.exp (Real.log (2 * √3) - √3 * (M + x 0)) / 2
  have hδ_pos : 0 < δ := half_pos (Real.exp_pos _)
  have hbound : ∀ u ∈ Set.Ico 0 s₀, √3 / 2 + δ ≤ x u := by
    intro u hu
    have hu_gt : √3 / 2 < x u := hgt_left u hu
    have hu_le : x u ≤ x 0 := hanti ⟨le_rfl, hs₀_pos⟩ hu hu.1
    have hne : ∀ s ∈ Set.uIcc 0 u, x s ≠ √3 / 2 ∧ x s ≠ -(√3 / 2) := by
      intro s hs
      rw [Set.uIcc_of_le hu.1] at hs
      have hs_gt : √3 / 2 < x s := hgt_left s ⟨hs.1, hs.2.trans_lt hu.2⟩
      exact ⟨hs_gt.ne', by linarith⟩
    have hint := zeroSumRealIntegral_eq_linear (fun s _ ↦ hode s) hne
    have hint_le : zeroSumRealIntegral (x u) ≤ M := by
      have : c * u ≤ c * s₀ := mul_le_mul_of_nonneg_left hu.2.le hc_pos.le
      dsimp [M, c] at *
      linarith
    rw [zeroSumRealIntegral_def] at hint_le
    have hp_pos : 0 < 2 * x u + √3 := by linarith
    have hm_pos : 0 < 2 * x u - √3 := by linarith
    rw [abs_of_pos hp_pos, abs_of_pos hm_pos] at hint_le
    have hlog_p : Real.log (2 * √3) ≤ Real.log (2 * x u + √3) :=
      Real.log_le_log (by positivity) (by linarith)
    have hdiff_le : Real.log (2 * √3) - Real.log (2 * x u - √3) ≤ √3 * (M + x 0) := by
      have h1 : (1 / √3) * (Real.log (2 * x u + √3) - Real.log (2 * x u - √3)) ≤ M + x 0 := by
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hsqrt3_pos.le
      have hcancel : √3 * ((1 / √3) * (Real.log (2 * x u + √3) - Real.log (2 * x u - √3))) =
          Real.log (2 * x u + √3) - Real.log (2 * x u - √3) := by
        field_simp [hsqrt3_pos.ne']
      linarith
    have hexp_le : Real.exp (Real.log (2 * √3) - √3 * (M + x 0)) ≤ 2 * x u - √3 := by
      calc
        Real.exp (Real.log (2 * √3) - √3 * (M + x 0))
          ≤ Real.exp (Real.log (2 * x u - √3)) := Real.exp_le_exp.mpr (by linarith)
        _ = 2 * x u - √3 := Real.exp_log hm_pos
    dsimp [δ]
    linarith
  have hlim : Tendsto x (𝓝[<] s₀) (𝓝 (x s₀)) :=
    (hx_cont.tendsto s₀).mono_left nhdsWithin_le_nhds
  have hev : ∀ᶠ u in 𝓝[<] s₀, √3 / 2 + δ ≤ x u := by
    filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with u hu
    exact hbound u ⟨hu.1.le, hu.2⟩
  have : NeBot (𝓝[<] s₀) := nhdsWithin_Iio_neBot le_rfl
  have hxs₀_ge : √3 / 2 + δ ≤ x s₀ := le_of_tendsto_of_tendsto tendsto_const_nhds hlim hev
  linarith

/-- For $0 < k$, $d \neq 0$, and $\lvert x(0)\rvert < \frac{\sqrt{3}}{2}$, a global real-axis
solution of `\label{eq:real_diff}` remains strictly inside
$(-\frac{\sqrt{3}}{2}, \frac{\sqrt{3}}{2})$ for all $t \ge 0$. -/
theorem zeroSumRealSolution_abs_lt_stagnation {k d : ℝ} (hk : 0 < k) (hd : d ≠ 0) {x : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt x (zeroSumRealField k d (x t)) t)
    (hx0 : |x 0| < √3 / 2) {t : ℝ} (ht : 0 ≤ t) :
    |x t| < √3 / 2 := by
  by_contra hnot
  push Not at hnot
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  let S : Set ℝ := Set.Icc 0 t ∩ {s | √3 / 2 ≤ |x s|}
  have hS_comp : IsCompact S :=
    isCompact_Icc.inter_right (isClosed_le continuous_const (continuous_abs.comp hx_cont))
  have hS_ne : S.Nonempty := ⟨t, ⟨ht, le_rfl⟩, hnot⟩
  obtain ⟨s₀, hs₀_mem, hs₀_min⟩ := hS_comp.exists_isLeast hS_ne
  have hs₀_abs_ge : √3 / 2 ≤ |x s₀| := hs₀_mem.2
  have hs₀_pos : 0 < s₀ := by
    refine lt_of_le_of_ne hs₀_mem.1.1 ?_
    rintro rfl
    linarith
  have habs_left : ∀ u ∈ Set.Ico 0 s₀, |x u| < √3 / 2 := by
    intro u hu
    by_contra hu_ge
    push Not at hu_ge
    have huS : u ∈ S := ⟨⟨hu.1, hu.2.le.trans hs₀_mem.1.2⟩, hu_ge⟩
    linarith [hs₀_min huS, hu.2]
  have hmono : MonotoneOn x (Set.Ico 0 s₀) := by
    intro a ha b hb hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope x
        (fun u ↦ zeroSumRealField k d (x u)) hlt hx_cont.continuousOn (fun u _ ↦ hode u)
      have hc_abs : |x c| < √3 / 2 := habs_left c ⟨ha.1.trans hc_mem.1.le, hc_mem.2.trans hb.2⟩
      have hderiv_pos : 0 < zeroSumRealField k d (x c) :=
        zeroSumRealField_pos_of_abs_lt hk hd hc_abs
      rw [eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc_eq
      nlinarith
  have hlim : Tendsto x (𝓝[<] s₀) (𝓝 (x s₀)) :=
    (hx_cont.tendsto s₀).mono_left nhdsWithin_le_nhds
  have : NeBot (𝓝[<] s₀) := nhdsWithin_Iio_neBot le_rfl
  have hxs₀_ge_x0 : x 0 ≤ x s₀ := by
    refine le_of_tendsto_of_tendsto tendsto_const_nhds hlim ?_
    filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with u hu
    exact hmono ⟨le_rfl, hs₀_pos⟩ ⟨hu.1.le, hu.2⟩ hu.1.le
  have hx0_bounds := abs_lt.mp hx0
  have hxs₀_ge_pos : √3 / 2 ≤ x s₀ := by
    rcases le_abs.mp hs₀_abs_ge with hpos | hneg
    · exact hpos
    · linarith
  set c : ℝ := k / (2 * Real.pi * d ^ 2)
  have hc_pos : 0 < c := div_pos hk (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hd))
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  set M : ℝ := zeroSumRealIntegral (x 0) + c * s₀
  set δ : ℝ := Real.exp (Real.log (2 * x 0 + √3) - √3 * (M + √3 / 2)) / 2
  have hδ_pos : 0 < δ := half_pos (Real.exp_pos _)
  have hbound : ∀ u ∈ Set.Ico 0 s₀, x u ≤ √3 / 2 - δ := by
    intro u hu
    have hu_abs := abs_lt.mp (habs_left u hu)
    have hu_ge : x 0 ≤ x u := hmono ⟨le_rfl, hs₀_pos⟩ hu hu.1
    have hne : ∀ s ∈ Set.uIcc 0 u, x s ≠ √3 / 2 ∧ x s ≠ -(√3 / 2) := by
      intro s hs
      rw [Set.uIcc_of_le hu.1] at hs
      have hs_abs := abs_lt.mp (habs_left s ⟨hs.1, hs.2.trans_lt hu.2⟩)
      exact ⟨hs_abs.2.ne, hs_abs.1.ne'⟩
    have hint := zeroSumRealIntegral_eq_linear (fun s _ ↦ hode s) hne
    have hint_le : zeroSumRealIntegral (x u) ≤ M := by
      have : c * u ≤ c * s₀ := mul_le_mul_of_nonneg_left hu.2.le hc_pos.le
      dsimp [M, c] at *
      linarith
    rw [zeroSumRealIntegral_def] at hint_le
    have hp_pos : 0 < 2 * x u + √3 := by linarith
    have hm_pos : 0 < √3 - 2 * x u := by linarith
    have hm_abs : |2 * x u - √3| = √3 - 2 * x u := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [abs_of_pos hp_pos, hm_abs] at hint_le
    have hlog_p : Real.log (2 * x 0 + √3) ≤ Real.log (2 * x u + √3) :=
      Real.log_le_log (by linarith [hx0_bounds.1]) (by linarith [hu_ge])
    have hdiff_le : Real.log (2 * x 0 + √3) - Real.log (√3 - 2 * x u) ≤ √3 * (M + √3 / 2) := by
      have h1 : (1 / √3) * (Real.log (2 * x u + √3) - Real.log (√3 - 2 * x u)) ≤ M + √3 / 2 := by
        linarith [hu_abs.2]
      have h2 := mul_le_mul_of_nonneg_left h1 hsqrt3_pos.le
      have hcancel : √3 * ((1 / √3) * (Real.log (2 * x u + √3) - Real.log (√3 - 2 * x u))) =
          Real.log (2 * x u + √3) - Real.log (√3 - 2 * x u) := by
        field_simp [hsqrt3_pos.ne']
      linarith
    have hexp_le : Real.exp (Real.log (2 * x 0 + √3) - √3 * (M + √3 / 2)) ≤ √3 - 2 * x u := by
      calc
        Real.exp (Real.log (2 * x 0 + √3) - √3 * (M + √3 / 2))
          ≤ Real.exp (Real.log (√3 - 2 * x u)) := Real.exp_le_exp.mpr (by linarith)
        _ = √3 - 2 * x u := Real.exp_log hm_pos
    dsimp [δ]
    linarith
  have hev : ∀ᶠ u in 𝓝[<] s₀, x u ≤ √3 / 2 - δ := by
    filter_upwards [Ioo_mem_nhdsLT hs₀_pos] with u hu
    exact hbound u ⟨hu.1.le, hu.2⟩
  have hxs₀_le : x s₀ ≤ √3 / 2 - δ := le_of_tendsto_of_tendsto hlim tendsto_const_nhds hev
  linarith

/-- Real-axis asymptotics for $x(0) < -\frac{\sqrt{3}}{2}$ (`RSPA_Author_tex.tex`, line 174):
$x$ is strictly decreasing on $[0, \infty)$ and $x(t) \to -\infty$ as $t \to +\infty$. -/
theorem zeroSumReal_asymptotics_lt_neg_stagnation {k d : ℝ} (hk : 0 < k) (hd : d ≠ 0) {x : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt x (zeroSumRealField k d (x t)) t)
    (hx0 : x 0 < -(√3 / 2)) :
    StrictAntiOn x (Set.Ici 0) ∧ Tendsto x atTop atBot := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  have hlt : ∀ t ≥ 0, x t < -(√3 / 2) :=
    fun _ ht ↦ zeroSumRealSolution_lt_neg_stagnation hk hd hode hx0 ht
  refine ⟨?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope x
      (fun u ↦ zeroSumRealField k d (x u)) hab hx_cont.continuousOn (fun u _ ↦ hode u)
    have hxc := hlt c (ha.trans hc_mem.1.le)
    have hc_abs : √3 / 2 < |x c| := by
      rw [abs_of_neg (by linarith [Real.sqrt_nonneg 3])]
      linarith
    have hderiv_neg : zeroSumRealField k d (x c) < 0 :=
      zeroSumRealField_neg_of_abs_gt hk hd hc_abs
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hc_eq
    nlinarith
  · set c : ℝ := k / (2 * Real.pi * d ^ 2)
    have hc_pos : 0 < c := div_pos hk (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hd))
    have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
    have hupper : ∀ᶠ t in atTop, x t ≤ -(zeroSumRealIntegral (x 0) + c * t) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      have hne : ∀ s ∈ Set.uIcc 0 t, x s ≠ √3 / 2 ∧ x s ≠ -(√3 / 2) := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        have hxs := hlt s hs.1
        exact ⟨by linarith [Real.sqrt_nonneg 3], hxs.ne⟩
      have hint := zeroSumRealIntegral_eq_linear (fun s _ ↦ hode s) hne
      have hxt := hlt t ht
      have hp_neg : 2 * x t + √3 < 0 := by linarith
      have hm_neg : 2 * x t - √3 < 0 := by linarith
      have hlog_le : Real.log |2 * x t + √3| ≤ Real.log |2 * x t - √3| := by
        rw [abs_of_neg hp_neg, abs_of_neg hm_neg]
        exact Real.log_le_log (by linarith) (by linarith)
      have hnonpos : (1 / √3) * (Real.log |2 * x t + √3| - Real.log |2 * x t - √3|) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hlog_le)
      rw [zeroSumRealIntegral_def] at hint
      dsimp [c]
      linarith
    have hlim_neg : Tendsto (fun t : ℝ ↦ -(zeroSumRealIntegral (x 0) + c * t)) atTop atBot := by
      refine tendsto_neg_atTop_atBot.comp ?_
      exact tendsto_atTop_add_const_left atTop (zeroSumRealIntegral (x 0))
        (tendsto_id.const_mul_atTop hc_pos)
    exact tendsto_atBot_mono' atTop hupper hlim_neg

/-- Real-axis asymptotics for $x(0) > \frac{\sqrt{3}}{2}$ (`RSPA_Author_tex.tex`, line 175):
$x$ is strictly decreasing on $[0, \infty)$, stays strictly above $\frac{\sqrt{3}}{2}$, and
$x(t) \to \frac{\sqrt{3}}{2}$ as $t \to +\infty$. -/
theorem zeroSumReal_asymptotics_gt_pos_stagnation {k d : ℝ} (hk : 0 < k) (hd : d ≠ 0) {x : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt x (zeroSumRealField k d (x t)) t)
    (hx0 : √3 / 2 < x 0) :
    StrictAntiOn x (Set.Ici 0) ∧ (∀ t ≥ 0, √3 / 2 < x t) ∧ Tendsto x atTop (𝓝 (√3 / 2)) := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  have hgt : ∀ t ≥ 0, √3 / 2 < x t :=
    fun _ ht ↦ zeroSumRealSolution_gt_pos_stagnation hk hd hode hx0 ht
  have hanti : StrictAntiOn x (Set.Ici 0) := by
    intro a ha b hb hab
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope x
      (fun u ↦ zeroSumRealField k d (x u)) hab hx_cont.continuousOn (fun u _ ↦ hode u)
    have hxc := hgt c (ha.trans hc_mem.1.le)
    have hc_abs : √3 / 2 < |x c| := by
      rw [abs_of_pos (by linarith [Real.sqrt_nonneg 3])]
      exact hxc
    have hderiv_neg : zeroSumRealField k d (x c) < 0 :=
      zeroSumRealField_neg_of_abs_gt hk hd hc_abs
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hc_eq
    nlinarith
  refine ⟨hanti, hgt, ?_⟩
  set c : ℝ := k / (2 * Real.pi * d ^ 2)
  have hc_pos : 0 < c := div_pos hk (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hd))
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  set B : ℝ := Real.log (2 * x 0 + √3) - √3 * zeroSumRealIntegral (x 0)
  have hupper : ∀ᶠ t in atTop,
      x t ≤ √3 / 2 + Real.exp (B - (√3 * c) * t) / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hne : ∀ s ∈ Set.uIcc 0 t, x s ≠ √3 / 2 ∧ x s ≠ -(√3 / 2) := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have hxs := hgt s hs.1
      exact ⟨hxs.ne', by linarith⟩
    have hint := zeroSumRealIntegral_eq_linear (fun s _ ↦ hode s) hne
    have hxt_gt : √3 / 2 < x t := hgt t ht
    have hxt_le : x t ≤ x 0 := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact le_rfl
      · exact (hanti (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht_pos).le
    have hp_pos : 0 < 2 * x t + √3 := by linarith
    have hm_pos : 0 < 2 * x t - √3 := by linarith
    rw [zeroSumRealIntegral_def, abs_of_pos hp_pos, abs_of_pos hm_pos] at hint
    have hlog_p : Real.log (2 * x t + √3) ≤ Real.log (2 * x 0 + √3) :=
      Real.log_le_log hp_pos (by linarith)
    have hlog_m : Real.log (2 * x t - √3) ≤ B - (√3 * c) * t := by
      have hlog_mul : (1 / √3) * Real.log (2 * x t + √3) ≤
          (1 / √3) * Real.log (2 * x 0 + √3) :=
        mul_le_mul_of_nonneg_left hlog_p (by positivity)
      have h1 : zeroSumRealIntegral (x 0) + c * t ≤
          (1 / √3) * (Real.log (2 * x 0 + √3) - Real.log (2 * x t - √3)) := by
        dsimp [c] at *
        linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hsqrt3_pos.le
      have hcancel : √3 * ((1 / √3) * (Real.log (2 * x 0 + √3) - Real.log (2 * x t - √3))) =
          Real.log (2 * x 0 + √3) - Real.log (2 * x t - √3) := by
        field_simp [hsqrt3_pos.ne']
      dsimp [B]
      linarith
    have hexp_le : 2 * x t - √3 ≤ Real.exp (B - (√3 * c) * t) := by
      calc
        2 * x t - √3 = Real.exp (Real.log (2 * x t - √3)) := (Real.exp_log hm_pos).symm
        _ ≤ Real.exp (B - (√3 * c) * t) := Real.exp_le_exp.mpr hlog_m
    linarith
  have hlower : ∀ᶠ t in atTop, √3 / 2 ≤ x t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (hgt t ht).le
  have hexp_tendsto : Tendsto (fun t : ℝ ↦ √3 / 2 + Real.exp (B - (√3 * c) * t) / 2)
      atTop (𝓝 (√3 / 2)) := by
    have harg : Tendsto (fun t : ℝ ↦ B - (√3 * c) * t) atTop atBot := by
      have hmul : Tendsto (fun t : ℝ ↦ (√3 * c) * t) atTop atTop :=
        tendsto_id.const_mul_atTop (mul_pos hsqrt3_pos hc_pos)
      exact (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop (-B) hmul)).congr
        fun t ↦ by dsimp; ring
    have hzero := (Real.tendsto_exp_atBot.comp harg).div_const (2 : ℝ)
    simpa using tendsto_const_nhds.add hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp_tendsto hlower hupper

/-- Real-axis asymptotics for $\lvert x(0)\rvert < \frac{\sqrt{3}}{2}$ (`RSPA_Author_tex.tex`,
line 176): $x$ is strictly increasing on $[0, \infty)$, stays inside
$(-\frac{\sqrt{3}}{2}, \frac{\sqrt{3}}{2})$, and $x(t) \to \frac{\sqrt{3}}{2}$ as
$t \to +\infty$. -/
theorem zeroSumReal_asymptotics_abs_lt_stagnation {k d : ℝ} (hk : 0 < k) (hd : d ≠ 0) {x : ℝ → ℝ}
    (hode : ∀ t, HasDerivAt x (zeroSumRealField k d (x t)) t)
    (hx0 : |x 0| < √3 / 2) :
    StrictMonoOn x (Set.Ici 0) ∧ (∀ t ≥ 0, |x t| < √3 / 2) ∧ Tendsto x atTop (𝓝 (√3 / 2)) := by
  have hx_cont : Continuous x := continuous_iff_continuousAt.mpr fun s ↦ (hode s).continuousAt
  have habs : ∀ t ≥ 0, |x t| < √3 / 2 :=
    fun _ ht ↦ zeroSumRealSolution_abs_lt_stagnation hk hd hode hx0 ht
  have hmono : StrictMonoOn x (Set.Ici 0) := by
    intro a ha b hb hab
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope x
      (fun u ↦ zeroSumRealField k d (x u)) hab hx_cont.continuousOn (fun u _ ↦ hode u)
    have hxc := habs c (ha.trans hc_mem.1.le)
    have hderiv_pos : 0 < zeroSumRealField k d (x c) :=
      zeroSumRealField_pos_of_abs_lt hk hd hxc
    rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hc_eq
    nlinarith
  refine ⟨hmono, habs, ?_⟩
  set c : ℝ := k / (2 * Real.pi * d ^ 2)
  have hc_pos : 0 < c := div_pos hk (mul_pos (mul_pos two_pos Real.pi_pos) (sq_pos_of_ne_zero hd))
  have hsqrt3_pos : 0 < √3 := Real.sqrt_pos.mpr (by norm_num)
  set B : ℝ := Real.log (2 * √3) - √3 * (zeroSumRealIntegral (x 0) + x 0)
  have hlower : ∀ᶠ t in atTop,
      √3 / 2 - Real.exp (B - (√3 * c) * t) / 2 ≤ x t := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have hne : ∀ s ∈ Set.uIcc 0 t, x s ≠ √3 / 2 ∧ x s ≠ -(√3 / 2) := by
      intro s hs
      rw [Set.uIcc_of_le ht] at hs
      have hxs := abs_lt.mp (habs s hs.1)
      exact ⟨hxs.2.ne, hxs.1.ne'⟩
    have hint := zeroSumRealIntegral_eq_linear (fun s _ ↦ hode s) hne
    have hxt_abs := abs_lt.mp (habs t ht)
    have hxt_ge : x 0 ≤ x t := by
      rcases eq_or_lt_of_le ht with rfl | ht_pos
      · exact le_rfl
      · exact (hmono (le_rfl : (0 : ℝ) ∈ Set.Ici 0) ht ht_pos).le
    have hp_pos : 0 < 2 * x t + √3 := by linarith
    have hm_pos : 0 < √3 - 2 * x t := by linarith
    have hm_abs : |2 * x t - √3| = √3 - 2 * x t := by
      rw [abs_of_neg (by linarith)]
      ring
    rw [zeroSumRealIntegral_def, abs_of_pos hp_pos, hm_abs] at hint
    have hlog_p : Real.log (2 * x t + √3) ≤ Real.log (2 * √3) :=
      Real.log_le_log hp_pos (by linarith)
    have hlog_m : Real.log (√3 - 2 * x t) ≤ B - (√3 * c) * t := by
      have hlog_mul : (1 / √3) * Real.log (2 * x t + √3) ≤ (1 / √3) * Real.log (2 * √3) :=
        mul_le_mul_of_nonneg_left hlog_p (by positivity)
      have h1 : zeroSumRealIntegral (x 0) + c * t + x 0 ≤
          (1 / √3) * (Real.log (2 * √3) - Real.log (√3 - 2 * x t)) := by
        dsimp [c] at *
        linarith [hxt_ge]
      have h2 := mul_le_mul_of_nonneg_left h1 hsqrt3_pos.le
      have hcancel : √3 * ((1 / √3) * (Real.log (2 * √3) - Real.log (√3 - 2 * x t))) =
          Real.log (2 * √3) - Real.log (√3 - 2 * x t) := by
        field_simp [hsqrt3_pos.ne']
      dsimp [B]
      linarith
    have hexp_le : √3 - 2 * x t ≤ Real.exp (B - (√3 * c) * t) := by
      calc
        √3 - 2 * x t = Real.exp (Real.log (√3 - 2 * x t)) := (Real.exp_log hm_pos).symm
        _ ≤ Real.exp (B - (√3 * c) * t) := Real.exp_le_exp.mpr hlog_m
    linarith
  have hupper : ∀ᶠ t in atTop, x t ≤ √3 / 2 := by
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (abs_lt.mp (habs t ht)).2.le
  have hexp_tendsto : Tendsto (fun t : ℝ ↦ √3 / 2 - Real.exp (B - (√3 * c) * t) / 2)
      atTop (𝓝 (√3 / 2)) := by
    have harg : Tendsto (fun t : ℝ ↦ B - (√3 * c) * t) atTop atBot := by
      have hmul : Tendsto (fun t : ℝ ↦ (√3 * c) * t) atTop atTop :=
        tendsto_id.const_mul_atTop (mul_pos hsqrt3_pos hc_pos)
      exact (tendsto_neg_atTop_atBot.comp (tendsto_atTop_add_const_left atTop (-B) hmul)).congr
        fun t ↦ by dsimp; ring
    have hzero := (Real.tendsto_exp_atBot.comp harg).div_const (2 : ℝ)
    simpa using tendsto_const_nhds.sub hzero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hexp_tendsto tendsto_const_nhds hlower hupper

/-! ### Implicit separatrix curve `\label{eq:frontier_a}` and quadrant profile
(`RSPA_Author_tex.tex`, lines 235–251) -/

/-- Hyperbolic cotangent $\coth(y) = \cosh(y) / \sinh(y)$. -/
noncomputable def coth (y : ℝ) : ℝ :=
  Real.cosh y / Real.sinh y

theorem coth_def (y : ℝ) : coth y = Real.cosh y / Real.sinh y :=
  rfl

lemma coth_eq_exp_div {y : ℝ} (hy : y ≠ 0) :
    coth y = (Real.exp (2 * y) + 1) / (Real.exp (2 * y) - 1) := by
  rw [coth_def, Real.cosh_eq, Real.sinh_eq]
  have hne_sinh : Real.exp y - Real.exp (-y) ≠ 0 := by
    intro h
    apply hy
    have h1 : Real.exp y = Real.exp (-y) := sub_eq_zero.mp h
    have h2 := Real.exp_injective h1
    linarith
  have hne_exp : Real.exp (2 * y) - 1 ≠ 0 := by
    intro h
    apply hy
    have h1 : Real.exp (2 * y) = Real.exp 0 := by linarith [Real.exp_zero]
    have h2 := Real.exp_injective h1
    linarith
  have hexp_pos : Real.exp y ≠ 0 := Real.exp_ne_zero y
  have h2y : Real.exp (2 * y) = Real.exp y * Real.exp y := by
    rw [two_mul, Real.exp_add]
  have hneg : Real.exp (-y) = (Real.exp y)⁻¹ := Real.exp_neg y
  rw [h2y, hneg]
  field_simp [hne_sinh, hne_exp, hexp_pos]

lemma coth_pos {y : ℝ} (hy : 0 < y) : 0 < coth y :=
  div_pos (Real.cosh_pos y) (Real.sinh_pos_iff.mpr hy)

lemma one_lt_coth {y : ℝ} (hy : 0 < y) : 1 < coth y := by
  rw [coth_def, one_lt_div (Real.sinh_pos_iff.mpr hy), Real.sinh_eq, Real.cosh_eq]
  have hpos : 0 < Real.exp (-y) := Real.exp_pos (-y)
  linarith

lemma hasDerivAt_coth {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt coth (1 - (coth y) ^ 2) y := by
  have hsinh_ne : Real.sinh y ≠ 0 := Real.sinh_ne_zero.mpr hy
  have hd : HasDerivAt coth
      ((Real.sinh y * Real.sinh y - Real.cosh y * Real.cosh y) / Real.sinh y ^ 2) y :=
    (Real.hasDerivAt_cosh y).div (Real.hasDerivAt_sinh y) hsinh_ne
  convert hd using 1
  rw [coth_def]
  field_simp [hsinh_ne]

/-- Implicit separatrix curve bounding the stability islands in the
co-moving frame: $[x^2 + (y - 1/2)^2] e^{2y} = x^2 + (y + 1/2)^2$. -/
def zeroSumSeparatrixPred (x y : ℝ) : Prop :=
  (x ^ 2 + (y - 1 / 2) ^ 2) * Real.exp (2 * y) = x ^ 2 + (y + 1 / 2) ^ 2

@[simp]
theorem zeroSumSeparatrixPred_iff (x y : ℝ) :
    zeroSumSeparatrixPred x y ↔
      (x ^ 2 + (y - 1 / 2) ^ 2) * Real.exp (2 * y) = x ^ 2 + (y + 1 / 2) ^ 2 :=
  Iff.rfl

/-- Away from the lower vortex $(0, -1/2)$, `zeroSumSeparatrixPred x y` is equivalent to the level
set $\widetilde{\psi}(x, y) = 1$ (`RSPA_Author_tex.tex`, line 235). -/
theorem zeroSumSeparatrixPred_iff_zeroSumModStream_eq_one {x y : ℝ}
    (hp : x ^ 2 + (y + 1 / 2) ^ 2 ≠ 0) :
    zeroSumSeparatrixPred x y ↔ zeroSumModStream x y = 1 := by
  rw [zeroSumSeparatrixPred_iff, zeroSumModStream_def, mul_right_comm, mul_inv_eq_iff_eq_mul₀ hp,
    one_mul]

/-- Reflection symmetry of the separatrix across the $y$-axis: $(x, y) \mapsto (-x, y)$. -/
theorem zeroSumSeparatrixPred_neg_left (x y : ℝ) :
    zeroSumSeparatrixPred (-x) y ↔ zeroSumSeparatrixPred x y := by
  simp only [zeroSumSeparatrixPred_iff, neg_sq]

/-- Reflection symmetry of the separatrix across the $x$-axis: $(x, y) \mapsto (x, -y)$. -/
theorem zeroSumSeparatrixPred_neg_right (x y : ℝ) :
    zeroSumSeparatrixPred x (-y) ↔ zeroSumSeparatrixPred x y := by
  simp only [zeroSumSeparatrixPred_iff]
  have h1 : (-y - 1 / 2 : ℝ) ^ 2 = (y + 1 / 2) ^ 2 := by ring
  have h2 : (-y + 1 / 2 : ℝ) ^ 2 = (y - 1 / 2) ^ 2 := by ring
  have hexp : Real.exp (2 * -y) = (Real.exp (2 * y))⁻¹ := by
    rw [show (2 * -y : ℝ) = -(2 * y) by ring, Real.exp_neg]
  rw [h1, h2, hexp, mul_inv_eq_iff_eq_mul₀ (Real.exp_ne_zero (2 * y)), eq_comm]

/-- Squared horizontal profile $x^2(y) = -y^2 + y \coth(y) - \frac{1}{4}$ of the stability island
separatrix for $y \neq 0$ (`RSPA_Author_tex.tex`, line 250). -/
noncomputable def zeroSumIslandProfileSq (y : ℝ) : ℝ :=
  -y ^ 2 + y * coth y - 1 / 4

theorem zeroSumIslandProfileSq_def (y : ℝ) :
    zeroSumIslandProfileSq y = -y ^ 2 + y * coth y - 1 / 4 :=
  rfl

/-- Explicit quadrant profile equivalence (`RSPA_Author_tex.tex`, line 250): for $y \neq 0$,
$(x, y)$ lies on the separatrix `\label{eq:frontier_a}` if and only if
$x^2 = -y^2 + y\coth(y) - \frac{1}{4}$. -/
theorem zeroSumSeparatrixPred_iff_sq_eq {x y : ℝ} (hy : y ≠ 0) :
    zeroSumSeparatrixPred x y ↔ x ^ 2 = zeroSumIslandProfileSq y := by
  rw [zeroSumSeparatrixPred_iff, zeroSumIslandProfileSq_def, coth_eq_exp_div hy]
  have hne : Real.exp (2 * y) - 1 ≠ 0 := by
    intro h
    apply hy
    have h1 : Real.exp (2 * y) = Real.exp 0 := by linarith [Real.exp_zero]
    have h2 := Real.exp_injective h1
    linarith
  constructor
  · intro h
    have hmul : x ^ 2 * (Real.exp (2 * y) - 1) =
        (-(y ^ 2 + 1 / 4)) * (Real.exp (2 * y) - 1) + y * (Real.exp (2 * y) + 1) := by
      linarith
    have hdiv := congr_arg (· / (Real.exp (2 * y) - 1)) hmul
    rw [mul_div_cancel_right₀ _ hne] at hdiv
    rw [hdiv]
    calc
      (-(y ^ 2 + 1 / 4) * (Real.exp (2 * y) - 1) + y * (Real.exp (2 * y) + 1)) /
          (Real.exp (2 * y) - 1)
        = (-(y ^ 2 + 1 / 4) * (Real.exp (2 * y) - 1)) / (Real.exp (2 * y) - 1) +
            (y * (Real.exp (2 * y) + 1)) / (Real.exp (2 * y) - 1) := add_div _ _ _
      _ = -y ^ 2 + y * ((Real.exp (2 * y) + 1) / (Real.exp (2 * y) - 1)) - 1 / 4 := by
          rw [mul_div_cancel_right₀ _ hne, mul_div_assoc]
          ring
  · intro h
    have hmul : x ^ 2 * (Real.exp (2 * y) - 1) =
        (-y ^ 2 + y * ((Real.exp (2 * y) + 1) / (Real.exp (2 * y) - 1)) - 1 / 4) *
          (Real.exp (2 * y) - 1) := by
      rw [h]
    field_simp [hne] at hmul
    linarith

/-- Derivative of `zeroSumIslandProfileSq` for $y \neq 0$ (`RSPA_Author_tex.tex`, line 260):
$$\frac{d}{dy}\left(-y^2 + y\coth y - \frac{1}{4}\right) = \coth y - y(1 + \coth^2 y).$$ -/
theorem hasDerivAt_zeroSumIslandProfileSq {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt zeroSumIslandProfileSq (coth y - y * (1 + (coth y) ^ 2)) y := by
  have hd_sq : HasDerivAt (fun u : ℝ ↦ -(u ^ 2)) (-(2 * y)) y :=
    ((hasDerivAt_pow 2 y).neg).congr_deriv (by ring)
  have hd_mul : HasDerivAt (fun u : ℝ ↦ u * coth u) (1 * coth y + y * (1 - (coth y) ^ 2)) y :=
    (hasDerivAt_id y).mul (hasDerivAt_coth hy)
  have hd : HasDerivAt (fun u : ℝ ↦ -(u ^ 2) + u * coth u - 1 / 4)
      (-(2 * y) + (1 * coth y + y * (1 - (coth y) ^ 2))) y :=
    (hd_sq.add hd_mul).sub_const (1 / 4)
  convert hd using 1
  · ext u
    rw [zeroSumIslandProfileSq_def]
  · ring

lemma sinh_lt_mul_cosh {u : ℝ} (hu : 0 < u) :
    Real.sinh u < u * Real.cosh u := by
  let g : ℝ → ℝ := fun s ↦ s * Real.cosh s - Real.sinh s
  have hg_cont : Continuous g := by fun_prop
  have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s) s := by
    intro s
    have hd := ((hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)).sub (Real.hasDerivAt_sinh s)
    convert hd using 1
    · ext t
      simp [g]
    · simp only [id_eq]
      ring
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ s * Real.sinh s)
    hu hg_cont.continuousOn (fun s _ ↦ hg_deriv s)
  have hc_pos : 0 < c * Real.sinh c :=
    mul_pos hc_mem.1 (Real.sinh_pos_iff.mpr hc_mem.1)
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0, sub_zero, sub_zero, eq_div_iff hu.ne'] at hc_eq
  dsimp [g] at hc_eq
  nlinarith

lemma mul_coth_gt_one {y : ℝ} (hy : 0 < y) : 1 < y * coth y := by
  rw [coth_def, mul_div_assoc', one_lt_div (Real.sinh_pos_iff.mpr hy)]
  exact sinh_lt_mul_cosh hy

lemma mul_cosh_le_one_add_sq_mul_sinh {y : ℝ} (hy : 0 ≤ y) :
    y * Real.cosh y ≤ (1 + y ^ 2) * Real.sinh y := by
  rcases eq_or_lt_of_le hy with rfl | hpos
  · simp
  · let g : ℝ → ℝ := fun s ↦ (1 + s ^ 2) * Real.sinh s - s * Real.cosh s
    have hg_cont : Continuous g := by fun_prop
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (s * Real.sinh s + s ^ 2 * Real.cosh s) s := by
      intro s
      have hd1 : HasDerivAt (fun t : ℝ ↦ (1 + t ^ 2) * Real.sinh t)
          ((2 * s) * Real.sinh s + (1 + s ^ 2) * Real.cosh s) s := by
        have hp : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2) (2 * s) s := by
          simpa using ((hasDerivAt_pow 2 s).const_add (1 : ℝ))
        convert hp.mul (Real.hasDerivAt_sinh s) using 1
      have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t)
          (1 * Real.cosh s + s * Real.sinh s) s :=
        (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
      convert hd1.sub hd2 using 1
      ring
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g
      (fun s ↦ s * Real.sinh s + s ^ 2 * Real.cosh s)
      hpos hg_cont.continuousOn (fun s _ ↦ hg_deriv s)
    have hc_pos : 0 < c * Real.sinh c + c ^ 2 * Real.cosh c := by
      have h1 : 0 < c * Real.sinh c := mul_pos hc_mem.1 (Real.sinh_pos_iff.mpr hc_mem.1)
      have h2 : 0 < c ^ 2 * Real.cosh c := mul_pos (sq_pos_of_pos hc_mem.1) (Real.cosh_pos c)
      linarith
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, eq_div_iff hpos.ne'] at hc_eq
    dsimp [g] at hc_eq
    nlinarith

lemma mul_coth_le_one_add_sq {y : ℝ} (hy : 0 < y) : y * coth y ≤ 1 + y ^ 2 := by
  rw [coth_def, mul_div_assoc', div_le_iff₀ (Real.sinh_pos_iff.mpr hy)]
  exact mul_cosh_le_one_add_sq_mul_sinh hy.le

lemma deriv_zeroSumIslandProfileSq_neg {y : ℝ} (hy : 0 < y) :
    coth y - y * (1 + (coth y) ^ 2) < 0 := by
  have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have h2y : Real.sinh (2 * y) < (2 * y) * Real.cosh (2 * y) :=
    sinh_lt_mul_cosh (by linarith)
  have h2_sinh : Real.sinh (2 * y) = 2 * Real.sinh y * Real.cosh y := Real.sinh_two_mul y
  have h2_cosh : Real.cosh (2 * y) = Real.cosh y ^ 2 + Real.sinh y ^ 2 := by
    have h1 := Real.cosh_two_mul y
    have h2 := Real.cosh_sq_sub_sinh_sq y
    linarith
  have hnum_neg : Real.sinh y * Real.cosh y - y * (Real.cosh y ^ 2 + Real.sinh y ^ 2) < 0 := by
    rw [h2_sinh, h2_cosh] at h2y
    linarith
  have hdiv := div_neg_of_neg_of_pos hnum_neg (sq_pos_of_pos hsinh_pos)
  convert hdiv using 1
  rw [coth_def]
  field_simp [hsinh_pos.ne']
  ring

/-- `zeroSumIslandProfileSq` is strictly decreasing on $(0, \infty)$. -/
theorem strictAntiOn_zeroSumIslandProfileSq :
    StrictAntiOn zeroSumIslandProfileSq (Set.Ioi 0) := by
  intro a ha b hb hab
  have hcont : ContinuousOn zeroSumIslandProfileSq (Set.Icc a b) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    exact (hasDerivAt_zeroSumIslandProfileSq hu_pos.ne').continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope zeroSumIslandProfileSq
    (fun u ↦ coth u - u * (1 + (coth u) ^ 2)) hab hcont
    (fun u hu ↦ hasDerivAt_zeroSumIslandProfileSq (lt_trans ha hu.1).ne')
  have hderiv_neg : coth c - c * (1 + (coth c) ^ 2) < 0 :=
    deriv_zeroSumIslandProfileSq_neg (lt_trans ha hc_mem.1)
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hc_eq
  nlinarith

lemma zeroSumIslandProfileSq_one_gt : 1 / 16 < zeroSumIslandProfileSq 1 := by
  rw [zeroSumIslandProfileSq_def, coth_eq_exp_div one_ne_zero, mul_one]
  set E : ℝ := Real.exp 2
  have hE_eq : E = (Real.exp 1) ^ 2 := by
    dsimp [E]
    rw [sq, ← Real.exp_add]
    norm_num
  have hE_gt : 4 < E := by
    rw [hE_eq]
    nlinarith [Real.exp_one_gt_two]
  have hE_lt : E < 74 / 10 := by
    rw [hE_eq]
    have h1 := Real.exp_one_lt_d9
    have h0 := (Real.exp_pos 1).le
    nlinarith
  have hden : 0 < E - 1 := by linarith
  have hquot : 21 / 16 < (E + 1) / (E - 1) := by
    rw [lt_div_iff₀ hden]
    linarith
  linarith

lemma zeroSumIslandProfileSq_thirteen_tenths_neg :
    zeroSumIslandProfileSq (13 / 10) < 0 := by
  rw [zeroSumIslandProfileSq_def, coth_eq_exp_div (by norm_num)]
  set E : ℝ := Real.exp (2 * (13 / 10))
  have h1 : 9 / 4 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
  have h13 : 9 / 4 < Real.exp (13 / 10) :=
    lt_of_lt_of_le h1 (Real.exp_le_exp.mpr (by norm_num))
  have hE_gt : 81 / 16 < E := by
    have hsq : E = (Real.exp (13 / 10)) ^ 2 := by
      dsimp [E]
      rw [sq, ← Real.exp_add]
      ring_nf
    rw [hsq]
    nlinarith [Real.exp_pos (13 / 10)]
  have hden : 0 < E - 1 := by linarith
  have hquot : (E + 1) / (E - 1) < 97 / 65 := by
    rw [div_lt_iff₀ hden]
    linarith
  linarith

/-- Existence of a positive vertical apex $\widetilde{y} > 0$ where
`zeroSumIslandProfileSq y = 0`. -/
theorem exists_zeroSumIslandApex :
    ∃ y : ℝ, 0 < y ∧ zeroSumIslandProfileSq y = 0 := by
  have hcont : ContinuousOn zeroSumIslandProfileSq (Set.Icc (1 : ℝ) (13 / 10)) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le zero_lt_one hu.1
    exact (hasDerivAt_zeroSumIslandProfileSq hu_pos.ne').continuousAt.continuousWithinAt
  have h0_mem : (0 : ℝ) ∈ Set.Icc (zeroSumIslandProfileSq (13 / 10))
      (zeroSumIslandProfileSq 1) :=
    ⟨zeroSumIslandProfileSq_thirteen_tenths_neg.le, by linarith [zeroSumIslandProfileSq_one_gt]⟩
  obtain ⟨y, hy_mem, hy_eq⟩ := intermediate_value_Icc' (by norm_num) hcont h0_mem
  exact ⟨y, lt_of_lt_of_le zero_lt_one hy_mem.1, hy_eq⟩

/-- Positive vertical apex $\widetilde{y} > 0$ of the stability island separatrix, uniquely
characterized by $x^2(\widetilde{y}) = 0$ (`RSPA_Author_tex.tex`, line 250). -/
noncomputable def zeroSumIslandApex : ℝ :=
  Classical.choose exists_zeroSumIslandApex

theorem zeroSumIslandApex_pos : 0 < zeroSumIslandApex :=
  (Classical.choose_spec exists_zeroSumIslandApex).1

@[simp]
theorem zeroSumIslandProfileSq_apex : zeroSumIslandProfileSq zeroSumIslandApex = 0 :=
  (Classical.choose_spec exists_zeroSumIslandApex).2

theorem zeroSumIslandApex_unique {y : ℝ} (hy : 0 < y) (h0 : zeroSumIslandProfileSq y = 0) :
    y = zeroSumIslandApex := by
  refine strictAntiOn_zeroSumIslandProfileSq.injOn hy zeroSumIslandApex_pos ?_
  rw [h0, zeroSumIslandProfileSq_apex]

theorem zeroSumIslandProfileSq_pos_of_lt_apex {y : ℝ} (hy0 : 0 < y)
    (hy : y < zeroSumIslandApex) : 0 < zeroSumIslandProfileSq y := by
  rw [← zeroSumIslandProfileSq_apex]
  exact strictAntiOn_zeroSumIslandProfileSq hy0 zeroSumIslandApex_pos hy

theorem zeroSumIslandProfileSq_neg_of_gt_apex {y : ℝ} (hy : zeroSumIslandApex < y) :
    zeroSumIslandProfileSq y < 0 := by
  rw [← zeroSumIslandProfileSq_apex]
  exact strictAntiOn_zeroSumIslandProfileSq zeroSumIslandApex_pos
    (lt_trans zeroSumIslandApex_pos hy) hy

/-- Rigorous lower bound $1 < \widetilde{y}$ on the vertical apex (`RSPA_Author_tex.tex`,
line 250). -/
theorem one_lt_zeroSumIslandApex : 1 < zeroSumIslandApex := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h0 : zeroSumIslandProfileSq 1 = 0 := heq ▸ zeroSumIslandProfileSq_apex
    linarith [zeroSumIslandProfileSq_one_gt]
  · have hlt_val := strictAntiOn_zeroSumIslandProfileSq zeroSumIslandApex_pos zero_lt_one hlt
    rw [zeroSumIslandProfileSq_apex] at hlt_val
    linarith [zeroSumIslandProfileSq_one_gt]

/-- Rigorous upper bound $\widetilde{y} < 13/10$ on the vertical apex (`RSPA_Author_tex.tex`,
line 250). -/
theorem zeroSumIslandApex_lt_thirteen_tenths : zeroSumIslandApex < 13 / 10 := by
  by_contra hle
  push Not at hle
  rcases eq_or_lt_of_le hle with heq | hlt
  · have h0 : zeroSumIslandProfileSq (13 / 10) = 0 := heq.symm ▸ zeroSumIslandProfileSq_apex
    linarith [zeroSumIslandProfileSq_thirteen_tenths_neg]
  · have hlt_val :=
      strictAntiOn_zeroSumIslandProfileSq (by norm_num) zeroSumIslandApex_pos hlt
    rw [zeroSumIslandProfileSq_apex] at hlt_val
    linarith [zeroSumIslandProfileSq_thirteen_tenths_neg]

/-! ### Area $A d^2$ and perimeter $(2L + \sqrt{3}) d$ integral formulas & bounds
(`RSPA_Author_tex.tex`, lines 252–281, Table `tb:tab1`) -/

/-- Dimensionless area coefficient
$A = 2 \int_0^{\widetilde{y}} \sqrt{-y^2 + y\coth(y) - \frac{1}{4}}\,dy$
of each stability island (`RSPA_Author_tex.tex`, line 253). -/
noncomputable def zeroSumIslandAreaCoeff : ℝ :=
  2 * ∫ y in (0 : ℝ)..zeroSumIslandApex, Real.sqrt (zeroSumIslandProfileSq y)

theorem zeroSumIslandAreaCoeff_def :
    zeroSumIslandAreaCoeff =
      2 * ∫ y in (0 : ℝ)..zeroSumIslandApex, Real.sqrt (zeroSumIslandProfileSq y) :=
  rfl

/-- Area $A d^2$ of each stability island for vortex separation $d$ (`RSPA_Author_tex.tex`,
line 255, Table `tb:tab1`). -/
noncomputable def zeroSumIslandArea (d : ℝ) : ℝ :=
  zeroSumIslandAreaCoeff * d ^ 2

theorem zeroSumIslandArea_def (d : ℝ) :
    zeroSumIslandArea d = zeroSumIslandAreaCoeff * d ^ 2 :=
  rfl

lemma zeroSumIslandProfileSq_le_three_fourths {y : ℝ} (hy : 0 < y) :
    zeroSumIslandProfileSq y ≤ 3 / 4 := by
  rw [zeroSumIslandProfileSq_def]
  linarith [mul_coth_le_one_add_sq hy]

/-- Integrability of $\sqrt{-y^2 + y\coth(y) - \frac{1}{4}}$ on $[0, \widetilde{y}]$. -/
theorem intervalIntegrable_sqrt_zeroSumIslandProfileSq :
    IntervalIntegrable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)) volume
      0 zeroSumIslandApex := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zeroSumIslandApex_pos.le]
  have hcont : ContinuousOn (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y))
      (Set.Ioc 0 zeroSumIslandApex) := by
    intro y hy
    refine Real.continuous_sqrt.continuousAt.comp_continuousWithinAt ?_
    exact (hasDerivAt_zeroSumIslandProfileSq hy.1.ne').continuousAt.continuousWithinAt
  have hmeas : AEStronglyMeasurable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y))
      (volume.restrict (Set.Ioc 0 zeroSumIslandApex)) :=
    hcont.aestronglyMeasurable measurableSet_Ioc
  refine IntegrableOn.of_bound measure_Ioc_lt_top hmeas 1 ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sqrt_le_one]
  linarith [zeroSumIslandProfileSq_le_three_fourths hy.1]

/-- Rigorous lower bound $1 < A$ on the dimensionless stability island area coefficient
(`RSPA_Author_tex.tex`, line 253: $A \approx 1.425$). -/
theorem one_lt_zeroSumIslandAreaCoeff : 1 < zeroSumIslandAreaCoeff := by
  have hint_all := intervalIntegrable_sqrt_zeroSumIslandProfileSq
  have hint_0_1 : IntervalIntegrable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)) volume 0 1 := by
    refine hint_all.mono_set ?_
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le zeroSumIslandApex_pos.le]
    exact Set.Icc_subset_Icc_right one_lt_zeroSumIslandApex.le
  have hint_1_apex : IntervalIntegrable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)) volume
      1 zeroSumIslandApex := by
    refine hint_all.mono_set ?_
    rw [Set.uIcc_of_le one_lt_zeroSumIslandApex.le, Set.uIcc_of_le zeroSumIslandApex_pos.le]
    exact Set.Icc_subset_Icc_left zero_le_one
  have hint_0_half : IntervalIntegrable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)) volume
      0 (1 / 2) :=
    hint_0_1.mono_set (Set.uIcc_subset_uIcc_left (by constructor <;> norm_num))
  have hint_half_1 : IntervalIntegrable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)) volume
      (1 / 2) 1 :=
    hint_0_1.mono_set (Set.uIcc_subset_uIcc_right (by constructor <;> norm_num))
  have hint_half_34 : IntervalIntegrable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)) volume
      (1 / 2) (3 / 4) :=
    hint_half_1.mono_set (Set.uIcc_subset_uIcc_left (by constructor <;> norm_num))
  have hint_34_1 : IntervalIntegrable (fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)) volume
      (3 / 4) 1 :=
    hint_half_1.mono_set (Set.uIcc_subset_uIcc_right (by constructor <;> norm_num))
  have h1_nonneg : 0 ≤ ∫ y in (1 : ℝ)..zeroSumIslandApex,
      Real.sqrt (zeroSumIslandProfileSq y) :=
    intervalIntegral.integral_nonneg one_lt_zeroSumIslandApex.le (fun _ _ ↦ Real.sqrt_nonneg _)
  have h0_half_ge : 7 / 20 ≤ ∫ y in (0 : ℝ)..(1 / 2 : ℝ),
      Real.sqrt (zeroSumIslandProfileSq y) := by
    have hconst : (∫ _ in (0 : ℝ)..(1 / 2 : ℝ), (7 / 10 : ℝ)) = 7 / 20 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      intervalIntegrable_const hint_0_half fun y hy ↦ ?_
    have hsq : (7 / 10 : ℝ) ^ 2 ≤ zeroSumIslandProfileSq y := by
      rw [zeroSumIslandProfileSq_def]
      have h1 := mul_coth_gt_one hy.1
      nlinarith [hy.1, hy.2]
    exact Real.le_sqrt_of_sq_le hsq
  have hhalf_34_ge : 1 / 10 ≤ ∫ y in (1 / 2 : ℝ)..(3 / 4 : ℝ),
      Real.sqrt (zeroSumIslandProfileSq y) := by
    have hconst : (∫ _ in (1 / 2 : ℝ)..(3 / 4 : ℝ), (4 / 10 : ℝ)) = 1 / 10 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      intervalIntegrable_const hint_half_34 fun y hy ↦ ?_
    have hsq : (4 / 10 : ℝ) ^ 2 ≤ zeroSumIslandProfileSq y := by
      rw [zeroSumIslandProfileSq_def]
      have h1 := mul_coth_gt_one (lt_trans (by norm_num) hy.1)
      nlinarith [hy.1, hy.2]
    exact Real.le_sqrt_of_sq_le hsq
  have h34_1_ge : 1 / 16 ≤ ∫ y in (3 / 4 : ℝ)..(1 : ℝ),
      Real.sqrt (zeroSumIslandProfileSq y) := by
    have hconst : (∫ _ in (3 / 4 : ℝ)..(1 : ℝ), (1 / 4 : ℝ)) = 1 / 16 := by
      rw [intervalIntegral.integral_const]
      norm_num
    rw [← hconst]
    refine intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num)
      intervalIntegrable_const hint_34_1 fun y hy ↦ ?_
    have hy_pos : 0 < y := lt_trans (by norm_num) hy.1
    have hge1 : zeroSumIslandProfileSq 1 ≤ zeroSumIslandProfileSq y :=
      (strictAntiOn_zeroSumIslandProfileSq hy_pos zero_lt_one hy.2).le
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ zeroSumIslandProfileSq y := by
      linarith [zeroSumIslandProfileSq_one_gt]
    exact Real.le_sqrt_of_sq_le hsq
  have hsplit_all := intervalIntegral.integral_add_adjacent_intervals hint_0_1 hint_1_apex
  have hsplit_01 := intervalIntegral.integral_add_adjacent_intervals hint_0_half hint_half_1
  have hsplit_h1 := intervalIntegral.integral_add_adjacent_intervals hint_half_34 hint_34_1
  rw [zeroSumIslandAreaCoeff_def, ← hsplit_all, ← hsplit_01, ← hsplit_h1]
  linarith

theorem zeroSumIslandAreaCoeff_pos : 0 < zeroSumIslandAreaCoeff :=
  lt_trans zero_lt_one one_lt_zeroSumIslandAreaCoeff

theorem zeroSumIslandArea_pos {d : ℝ} (hd : d ≠ 0) : 0 < zeroSumIslandArea d :=
  mul_pos zeroSumIslandAreaCoeff_pos (sq_pos_of_ne_zero hd)

/-- First-quadrant separatrix arc length
$$L = \int_0^{\widetilde{y}}
  \sqrt{1 + \frac{(\coth y - y(1 + \coth^2 y))^2}{4y(\coth y - y) - 1}}\,dy$$
(`RSPA_Author_tex.tex`, line 260). -/
noncomputable def zeroSumIslandArcLength : ℝ :=
  ∫ y in (0 : ℝ)..zeroSumIslandApex,
    Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1))

theorem zeroSumIslandArcLength_def :
    zeroSumIslandArcLength =
      ∫ y in (0 : ℝ)..zeroSumIslandApex,
        Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1)) :=
  rfl

/-- Perimeter $(2L + \sqrt{3}) d$ of each stability island for vortex separation $d$
(`RSPA_Author_tex.tex`, line 262, Table `tb:tab1`). -/
noncomputable def zeroSumIslandPerimeter (d : ℝ) : ℝ :=
  (2 * zeroSumIslandArcLength + √3) * d

theorem zeroSumIslandPerimeter_def (d : ℝ) :
    zeroSumIslandPerimeter d = (2 * zeroSumIslandArcLength + √3) * d :=
  rfl

private lemma four_mul_profileSq_eq (y : ℝ) :
    4 * zeroSumIslandProfileSq y = 4 * y * (coth y - y) - 1 := by
  rw [zeroSumIslandProfileSq_def]
  ring

private lemma deriv_zeroSumIslandProfileSq_le_neg_half {y : ℝ} (hy : 1 ≤ y) :
    coth y - y * (1 + (coth y) ^ 2) ≤ -(1 / 2) := by
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy
  have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy_pos
  have hsinh_lt_cosh : Real.sinh (2 * y) < Real.cosh (2 * y) := by
    rw [Real.sinh_eq, Real.cosh_eq]
    linarith [Real.exp_pos (-(2 * y))]
  have h2y_prod : Real.sinh (2 * y) = 2 * Real.sinh y * Real.cosh y := Real.sinh_two_mul y
  have h2y_cosh : Real.cosh (2 * y) = Real.cosh y ^ 2 + Real.sinh y ^ 2 := by
    have h1 := Real.cosh_two_mul y
    have h2 := Real.cosh_sq_sub_sinh_sq y
    linarith
  have hcosh_ge : Real.sinh y ^ 2 ≤ Real.cosh (2 * y) := by
    nlinarith [sq_nonneg (Real.cosh y)]
  have hnum : Real.sinh y * Real.cosh y - y * (Real.cosh y ^ 2 + Real.sinh y ^ 2) ≤
      -(1 / 2) * Real.sinh y ^ 2 := by
    nlinarith [Real.cosh_pos (2 * y)]
  have hdiv := (div_le_iff₀ (sq_pos_of_pos hsinh_pos)).mpr hnum
  convert hdiv using 1
  rw [coth_def]
  field_simp [hsinh_pos.ne']
  ring

private lemma abs_deriv_zeroSumIslandProfileSq_le {y : ℝ} (hy0 : 0 < y) (hy2 : y ≤ 2) :
    |coth y - y * (1 + (coth y) ^ 2)| ≤ 2 * (1 + Real.exp 2) := by
  have hneg := deriv_zeroSumIslandProfileSq_neg hy0
  rw [abs_of_neg hneg]
  have hfac : -(coth y - y * (1 + (coth y) ^ 2)) = y + coth y * (y * coth y - 1) := by ring
  rw [hfac]
  have hsinh_gt : y < Real.sinh y := by
    let g : ℝ → ℝ := fun s ↦ Real.sinh s - s
    have hg_cont : Continuous g := by fun_prop
    have hg_deriv : ∀ s : ℝ, HasDerivAt g (Real.cosh s - 1) s := fun s ↦
      (Real.hasDerivAt_sinh s).sub (hasDerivAt_id s)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g (fun s ↦ Real.cosh s - 1)
      hy0 hg_cont.continuousOn (fun s _ ↦ hg_deriv s)
    have hc_pos : 0 < Real.cosh c - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hc_mem.1.ne')
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, eq_div_iff hy0.ne'] at hc_eq
    dsimp [g] at hc_eq
    nlinarith
  have hcosh_le : Real.cosh y ≤ Real.exp 2 := by
    have h1 : Real.cosh y ≤ Real.exp y := by
      rw [Real.cosh_eq]
      have hneg_le : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      have hone_le : 1 ≤ Real.exp y := Real.one_le_exp hy0.le
      linarith
    exact h1.trans (Real.exp_le_exp.mpr hy2)
  have hcoth_le : coth y ≤ Real.exp 2 / y := by
    rw [coth_def]
    exact div_le_div₀ (Real.exp_pos 2).le hcosh_le hy0 hsinh_gt.le
  have hyc_nonneg : 0 ≤ y * coth y - 1 := sub_nonneg.mpr (mul_coth_gt_one hy0).le
  have hyc_le : y * coth y - 1 ≤ y ^ 2 := by linarith [mul_coth_le_one_add_sq hy0]
  have hprod : coth y * (y * coth y - 1) ≤ (Real.exp 2 / y) * y ^ 2 :=
    mul_le_mul hcoth_le hyc_le hyc_nonneg (by positivity)
  have hcancel : (Real.exp 2 / y) * y ^ 2 = Real.exp 2 * y := by
    field_simp [hy0.ne']
  rw [hcancel] at hprod
  nlinarith [Real.exp_pos 2]

private lemma zeroSumIslandProfileSq_ge_half_dist_apex {y : ℝ} (hy1 : 1 ≤ y)
    (hy : y ≤ zeroSumIslandApex) :
    (1 / 2) * (zeroSumIslandApex - y) ≤ zeroSumIslandProfileSq y := by
  rcases eq_or_lt_of_le hy with rfl | hlt
  · simp
  · have hcont : ContinuousOn zeroSumIslandProfileSq (Set.Icc y zeroSumIslandApex) := by
      intro u hu
      have hu_pos : 0 < u := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one hy1) hu.1
      exact (hasDerivAt_zeroSumIslandProfileSq hu_pos.ne').continuousAt.continuousWithinAt
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope zeroSumIslandProfileSq
      (fun u ↦ coth u - u * (1 + (coth u) ^ 2)) hlt hcont
      (fun u hu ↦ hasDerivAt_zeroSumIslandProfileSq
        (lt_trans (lt_of_lt_of_le zero_lt_one hy1) hu.1).ne')
    have hc_deriv := deriv_zeroSumIslandProfileSq_le_neg_half (hy1.trans hc_mem.1.le)
    rw [zeroSumIslandProfileSq_apex, eq_div_iff (sub_ne_zero.mpr hlt.ne')] at hc_eq
    nlinarith

/-- Integrability of the first-quadrant separatrix arc-length integrand on $[0, \widetilde{y}]$. -/
theorem intervalIntegrable_zeroSumIslandArcIntegrand :
    IntervalIntegrable
      (fun y ↦ Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1)))
      volume 0 zeroSumIslandApex := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zeroSumIslandApex_pos.le]
  set f : ℝ → ℝ := fun y ↦
    Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1))
  have hcont_oo : ContinuousOn f (Set.Ioo 0 zeroSumIslandApex) := by
    intro y hy
    refine Real.continuous_sqrt.continuousAt.comp_continuousWithinAt ?_
    refine continuousAt_const.add ?_ |>.continuousWithinAt
    have hd_coth : ContinuousAt coth y :=
      (hasDerivAt_coth hy.1.ne').continuousAt
    have hnum : ContinuousAt (fun u : ℝ ↦ (coth u - u * (1 + (coth u) ^ 2)) ^ 2) y := by
      fun_prop
    have hden : ContinuousAt (fun u : ℝ ↦ 4 * u * (coth u - u) - 1) y := by
      fun_prop
    have hden_ne : 4 * y * (coth y - y) - 1 ≠ 0 := by
      rw [← four_mul_profileSq_eq]
      exact (mul_pos (by norm_num) (zeroSumIslandProfileSq_pos_of_lt_apex hy.1 hy.2)).ne'
    exact hnum.div hden hden_ne
  have hmeas_oo : AEStronglyMeasurable f (volume.restrict (Set.Ioo 0 zeroSumIslandApex)) :=
    hcont_oo.aestronglyMeasurable measurableSet_Ioo
  have hmeas : AEStronglyMeasurable f (volume.restrict (Set.Ioc 0 zeroSumIslandApex)) := by
    rwa [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  set g : ℝ → ℝ := fun y ↦ -2 * Real.sqrt (zeroSumIslandApex - y)
  set g' : ℝ → ℝ := fun y ↦ 1 / Real.sqrt (zeroSumIslandApex - y)
  have hg_cont : ContinuousOn g (Set.Icc 0 zeroSumIslandApex) := by
    dsimp [g]
    fun_prop
  have hg_deriv : ∀ y ∈ Set.Ioo 0 zeroSumIslandApex, HasDerivAt g (g' y) y := by
    intro y hy
    have hsub : HasDerivAt (fun u : ℝ ↦ zeroSumIslandApex - u) (-1) y := by
      simpa using (hasDerivAt_id y).const_sub zeroSumIslandApex
    have hsqrt := HasDerivAt.sqrt hsub (sub_ne_zero.mpr hy.2.ne')
    convert hsqrt.const_mul (-2 : ℝ) using 1
    dsimp [g']
    have hpos : 0 < Real.sqrt (zeroSumIslandApex - y) := Real.sqrt_pos.mpr (sub_pos.mpr hy.2)
    field_simp [hpos.ne']
  have hg'_int : IntegrableOn g' (Set.Ioc 0 zeroSumIslandApex) :=
    intervalIntegral.integrableOn_deriv_of_nonneg hg_cont hg_deriv (fun _ _ ↦ by positivity)
  set C : ℝ := √2 + (2 * (1 + Real.exp 2)) * (4 * √2)
  refine (hg'_int.const_mul C).mono' hmeas ?_
  rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with y hy
  have hy_lt2 : y ≤ 2 := le_trans hy.2.le (by linarith [zeroSumIslandApex_lt_thirteen_tenths])
  have hprof_pos : 0 < zeroSumIslandProfileSq y :=
    zeroSumIslandProfileSq_pos_of_lt_apex hy.1 hy.2
  have hden_pos : 0 < 4 * y * (coth y - y) - 1 := by
    rw [← four_mul_profileSq_eq]
    linarith
  have hf_nonneg : 0 ≤ f y := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg hf_nonneg]
  have hnum_le : |coth y - y * (1 + (coth y) ^ 2)| ≤ 2 * (1 + Real.exp 2) :=
    abs_deriv_zeroSumIslandProfileSq_le hy.1 hy_lt2
  have hdist_pos : 0 < zeroSumIslandApex - y := sub_pos.mpr hy.2
  have hsqrt_dist_le : Real.sqrt (zeroSumIslandApex - y) ≤ √2 :=
    Real.sqrt_le_sqrt (by linarith [zeroSumIslandApex_lt_thirteen_tenths, hy.1])
  have h1_le : 1 ≤ √2 * g' y := by
    dsimp [g']
    rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hdist_pos)]
    linarith
  have hinv_prof : 1 / Real.sqrt (zeroSumIslandProfileSq y) ≤ (4 * √2) * g' y := by
    dsimp [g']
    by_cases hy1 : y ≤ 1
    · have hge1 : 1 / 16 ≤ zeroSumIslandProfileSq y := by
        have hlt1 : zeroSumIslandProfileSq 1 ≤ zeroSumIslandProfileSq y := by
          rcases eq_or_lt_of_le hy1 with rfl | hlt
          · exact le_rfl
          · exact (strictAntiOn_zeroSumIslandProfileSq hy.1 zero_lt_one hlt).le
        linarith [zeroSumIslandProfileSq_one_gt]
      have hsqrt_ge : 1 / 4 ≤ Real.sqrt (zeroSumIslandProfileSq y) :=
        Real.le_sqrt_of_sq_le (by linarith)
      calc
        1 / Real.sqrt (zeroSumIslandProfileSq y) ≤ 4 := by
          rw [div_le_iff₀ (Real.sqrt_pos.mpr hprof_pos)]
          linarith
        _ ≤ (4 * √2) * (1 / Real.sqrt (zeroSumIslandApex - y)) := by
          rw [mul_one_div, le_div_iff₀ (Real.sqrt_pos.mpr hdist_pos)]
          nlinarith [Real.sqrt_nonneg 2]
    · push Not at hy1
      have hge := zeroSumIslandProfileSq_ge_half_dist_apex hy1.le hy.2.le
      have hsqrt_ge : Real.sqrt ((1 / 2) * (zeroSumIslandApex - y)) ≤
          Real.sqrt (zeroSumIslandProfileSq y) := Real.sqrt_le_sqrt hge
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hprof_pos), mul_one_div,
        div_mul_eq_mul_div, one_le_div (Real.sqrt_pos.mpr hdist_pos)]
      have hprod_sq : Real.sqrt (zeroSumIslandApex - y) ≤
          4 * √2 * Real.sqrt ((1 / 2) * (zeroSumIslandApex - y)) := by
        rw [Real.sqrt_mul (by norm_num)]
        have h2 : √2 * √(1 / 2 : ℝ) = 1 := by
          rw [← Real.sqrt_mul (by norm_num)]
          norm_num
        have heq : 4 * √2 * (√(1 / 2 : ℝ) * Real.sqrt (zeroSumIslandApex - y)) =
            4 * Real.sqrt (zeroSumIslandApex - y) := by
          calc
            4 * √2 * (√(1 / 2 : ℝ) * Real.sqrt (zeroSumIslandApex - y))
              = 4 * (√2 * √(1 / 2 : ℝ)) * Real.sqrt (zeroSumIslandApex - y) := by ring
            _ = 4 * Real.sqrt (zeroSumIslandApex - y) := by rw [h2]; ring
        rw [heq]
        linarith [Real.sqrt_nonneg (zeroSumIslandApex - y)]
      exact hprod_sq.trans (mul_le_mul_of_nonneg_left hsqrt_ge (by positivity))
  have hf_le : f y ≤ 1 + |coth y - y * (1 + (coth y) ^ 2)| *
      (1 / Real.sqrt (zeroSumIslandProfileSq y)) := by
    dsimp [f]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    set A := |coth y - y * (1 + (coth y) ^ 2)|
    set B := Real.sqrt (zeroSumIslandProfileSq y)
    have hB_pos : 0 < B := Real.sqrt_pos.mpr hprof_pos
    have hB_sq : B ^ 2 = zeroSumIslandProfileSq y := Real.sq_sqrt hprof_pos.le
    have hA_sq : A ^ 2 = (coth y - y * (1 + (coth y) ^ 2)) ^ 2 := sq_abs _
    rw [← four_mul_profileSq_eq, ← hB_sq, ← hA_sq]
    have h1 : A ^ 2 / (4 * B ^ 2) = (A / (2 * B)) ^ 2 := by
      ring
    have h2 : A * (1 / B) = A / B := by ring
    rw [h2]
    calc
      1 + A ^ 2 / (4 * B ^ 2)
        = 1 + (A / (2 * B)) ^ 2 := by rw [h1]
      _ ≤ (1 + A / B) ^ 2 := by
          have hAB_nonneg : 0 ≤ A / B := div_nonneg (abs_nonneg _) hB_pos.le
          have hsq_le : (A / (2 * B)) ^ 2 ≤ (A / B) ^ 2 := by
            have hhalf : A / (2 * B) = (A / B) / 2 := by ring
            rw [hhalf]
            nlinarith [sq_nonneg (A / B)]
          nlinarith
  calc
    f y ≤ 1 + |coth y - y * (1 + (coth y) ^ 2)| *
          (1 / Real.sqrt (zeroSumIslandProfileSq y)) := hf_le
    _ ≤ √2 * g' y + (2 * (1 + Real.exp 2)) * ((4 * √2) * g' y) := by
          refine add_le_add h1_le ?_
          exact mul_le_mul hnum_le hinv_prof (by positivity) (by positivity)
    _ = C * g' y := by dsimp [C]; ring

/-- Euclidean chord lower bound: for any $C^1$ curve $(f(y), y)$ on $[a, b]$, the arc length
$\int_a^b \sqrt{1 + (f'(y))^2}\,dy$ is at least the Euclidean chord length
$\sqrt{(f(b) - f(a))^2 + (b - a)^2}$. -/
lemma chord_le_graph_arcLength {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hf_deriv : ∀ y ∈ Set.uIcc a b, HasDerivAt f (f' y) y)
    (hf'_cont : ContinuousOn f' (Set.uIcc a b)) :
    Real.sqrt ((f b - f a) ^ 2 + (b - a) ^ 2) ≤
      ∫ y in a..b, Real.sqrt (1 + (f' y) ^ 2) := by
  set u := f b - f a
  set v := b - a
  set L := Real.sqrt (u ^ 2 + v ^ 2)
  have hL_nonneg : 0 ≤ L := Real.sqrt_nonneg _
  have hint_lin : IntervalIntegrable (fun y ↦ u * f' y + v) volume a b := by
    have hc : ContinuousOn (fun y ↦ u * f' y + v) (Set.uIcc a b) :=
      (continuousOn_const.mul hf'_cont).add continuousOn_const
    exact hc.intervalIntegrable
  have hint_arc : IntervalIntegrable (fun y ↦ Real.sqrt (1 + (f' y) ^ 2)) volume a b :=
    ((continuousOn_const.add (hf'_cont.pow 2)).sqrt).intervalIntegrable
  have hftc : (∫ y in a..b, (u * f' y + v)) = u ^ 2 + v ^ 2 := by
    have hg_deriv : ∀ y ∈ Set.uIcc a b,
        HasDerivAt (fun t ↦ u * f t + v * t) (u * f' y + v) y := by
      intro y hy
      have h1 := ((hf_deriv y hy).const_mul u).add ((hasDerivAt_id y).const_mul v)
      convert h1 using 1
      · ext t; simp
      · ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv hint_lin]
    dsimp [u, v]
    ring
  have hmono : (∫ y in a..b, (u * f' y + v)) ≤
      ∫ y in a..b, L * Real.sqrt (1 + (f' y) ^ 2) := by
    refine intervalIntegral.integral_mono_on hab hint_lin (hint_arc.const_mul L) fun y _ ↦ ?_
    refine le_of_sq_le_sq ?_ (mul_nonneg hL_nonneg (Real.sqrt_nonneg _))
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (u - v * f' y)]
  rw [hftc, intervalIntegral.integral_const_mul] at hmono
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg u) (sq_nonneg v)) with hzero | hpos
  · have hL0 : L = 0 := by
      dsimp [L]
      rw [← hzero, Real.sqrt_zero]
    rw [hL0]
    exact intervalIntegral.integral_nonneg hab (fun _ _ ↦ Real.sqrt_nonneg _)
  · have hL_pos : 0 < L := Real.sqrt_pos.mpr hpos
    have hL_sq : L * L = u ^ 2 + v ^ 2 := Real.mul_self_sqrt hpos.le
    rw [← hL_sq] at hmono
    exact le_of_mul_le_mul_left hmono hL_pos

/-- Rigorous lower bound $4 < 2L + \sqrt{3}$ on the dimensionless stability island perimeter
coefficient (`RSPA_Author_tex.tex`, line 262, Table `tb:tab1`: perimeter $\approx 4.744\,d$). -/
theorem four_lt_two_mul_arcLength_add_sqrt_three :
    4 < 2 * zeroSumIslandArcLength + √3 := by
  set g : ℝ → ℝ := fun y ↦
    Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1))
  have hint_all : IntervalIntegrable g volume 0 zeroSumIslandApex :=
    intervalIntegrable_zeroSumIslandArcIntegrand
  have hsub_0_1 : Set.uIcc (0 : ℝ) 1 ⊆ Set.uIcc 0 zeroSumIslandApex := by
    rw [Set.uIcc_of_le zero_le_one, Set.uIcc_of_le zeroSumIslandApex_pos.le]
    exact Set.Icc_subset_Icc_right one_lt_zeroSumIslandApex.le
  have hsub_1_apex : Set.uIcc (1 : ℝ) zeroSumIslandApex ⊆ Set.uIcc 0 zeroSumIslandApex := by
    rw [Set.uIcc_of_le one_lt_zeroSumIslandApex.le, Set.uIcc_of_le zeroSumIslandApex_pos.le]
    exact Set.Icc_subset_Icc_left zero_le_one
  have hint_0_1 : IntervalIntegrable g volume 0 1 := hint_all.mono_set hsub_0_1
  have hint_1_apex : IntervalIntegrable g volume 1 zeroSumIslandApex :=
    hint_all.mono_set hsub_1_apex
  have hint_0_a : IntervalIntegrable g volume 0 (1 / 100) :=
    hint_0_1.mono_set (Set.uIcc_subset_uIcc_left (by constructor <;> norm_num))
  have hint_a_1 : IntervalIntegrable g volume (1 / 100) 1 :=
    hint_0_1.mono_set (Set.uIcc_subset_uIcc_right (by constructor <;> norm_num))
  have h0_a_nonneg : 0 ≤ ∫ y in (0 : ℝ)..(1 / 100 : ℝ), g y :=
    intervalIntegral.integral_nonneg (by norm_num) (fun _ _ ↦ Real.sqrt_nonneg _)
  have h1_apex_nonneg : 0 ≤ ∫ y in (1 : ℝ)..zeroSumIslandApex, g y :=
    intervalIntegral.integral_nonneg one_lt_zeroSumIslandApex.le (fun _ _ ↦ Real.sqrt_nonneg _)
  let f : ℝ → ℝ := fun y ↦ Real.sqrt (zeroSumIslandProfileSq y)
  let f' : ℝ → ℝ := fun y ↦
    (coth y - y * (1 + (coth y) ^ 2)) / (2 * Real.sqrt (zeroSumIslandProfileSq y))
  have hf_deriv : ∀ y ∈ Set.uIcc (1 / 100 : ℝ) 1, HasDerivAt f (f' y) y := by
    intro y hy
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hprof_ge : 1 / 16 ≤ zeroSumIslandProfileSq y := by
      have hle1 : zeroSumIslandProfileSq 1 ≤ zeroSumIslandProfileSq y := by
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · exact le_rfl
        · exact (strictAntiOn_zeroSumIslandProfileSq hy_pos zero_lt_one hlt).le
      linarith [zeroSumIslandProfileSq_one_gt]
    have hprof_ne : zeroSumIslandProfileSq y ≠ 0 := by linarith
    have hd := HasDerivAt.sqrt (hasDerivAt_zeroSumIslandProfileSq hy_pos.ne') hprof_ne
    convert hd using 1
  have hf'_cont : ContinuousOn f' (Set.uIcc (1 / 100 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num)]
    intro y hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hprof_ge : 1 / 16 ≤ zeroSumIslandProfileSq y := by
      have hle1 : zeroSumIslandProfileSq 1 ≤ zeroSumIslandProfileSq y := by
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · exact le_rfl
        · exact (strictAntiOn_zeroSumIslandProfileSq hy_pos zero_lt_one hlt).le
      linarith [zeroSumIslandProfileSq_one_gt]
    have hsqrt_pos : 0 < Real.sqrt (zeroSumIslandProfileSq y) :=
      Real.sqrt_pos.mpr (by linarith)
    have hd_coth : ContinuousAt coth y := (hasDerivAt_coth hy_pos.ne').continuousAt
    have hd_prof : ContinuousAt zeroSumIslandProfileSq y :=
      (hasDerivAt_zeroSumIslandProfileSq hy_pos.ne').continuousAt
    have hnum : ContinuousAt (fun u : ℝ ↦ coth u - u * (1 + (coth u) ^ 2)) y := by
      fun_prop
    have hden : ContinuousAt (fun u : ℝ ↦ 2 * Real.sqrt (zeroSumIslandProfileSq u)) y := by
      fun_prop
    exact (hnum.div hden (mul_ne_zero two_ne_zero hsqrt_pos.ne')).continuousWithinAt
  have hchord := chord_le_graph_arcLength (by norm_num : (1 / 100 : ℝ) ≤ 1) hf_deriv hf'_cont
  have hgraph_eq : (∫ y in (1 / 100 : ℝ)..1, Real.sqrt (1 + (f' y) ^ 2)) =
      ∫ y in (1 / 100 : ℝ)..1, g y := by
    refine intervalIntegral.integral_congr fun y hy ↦ ?_
    rw [Set.uIcc_of_le (by norm_num)] at hy
    have hy_pos : 0 < y := lt_of_lt_of_le (by norm_num) hy.1
    have hprof_ge : 1 / 16 ≤ zeroSumIslandProfileSq y := by
      have hle1 : zeroSumIslandProfileSq 1 ≤ zeroSumIslandProfileSq y := by
        rcases eq_or_lt_of_le hy.2 with rfl | hlt
        · exact le_rfl
        · exact (strictAntiOn_zeroSumIslandProfileSq hy_pos zero_lt_one hlt).le
      linarith [zeroSumIslandProfileSq_one_gt]
    dsimp [f', g]
    congr 1
    have hsq : (Real.sqrt (zeroSumIslandProfileSq y)) ^ 2 = zeroSumIslandProfileSq y :=
      Real.sq_sqrt (by linarith)
    have h1 : ((coth y - y * (1 + (coth y) ^ 2)) /
        (2 * Real.sqrt (zeroSumIslandProfileSq y))) ^ 2 =
        (coth y - y * (1 + (coth y) ^ 2)) ^ 2 /
          (4 * (Real.sqrt (zeroSumIslandProfileSq y)) ^ 2) := by
      ring
    rw [h1, hsq, four_mul_profileSq_eq]
  have hfa_gt : 86 / 100 ≤ f (1 / 100) := by
    dsimp [f]
    refine Real.le_sqrt_of_sq_le ?_
    rw [zeroSumIslandProfileSq_def]
    have h1 := mul_coth_gt_one (by norm_num : (0 : ℝ) < 1 / 100)
    linarith
  have hfb_lt : f 1 ≤ 26 / 100 := by
    dsimp [f]
    refine (Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩)
    rw [zeroSumIslandProfileSq_def, coth_eq_exp_div one_ne_zero, mul_one]
    set E : ℝ := Real.exp 2
    have hE_eq : E = (Real.exp 1) ^ 2 := by
      dsimp [E]
      rw [sq, ← Real.exp_add]
      norm_num
    have hE_gt : 738 / 100 < E := by
      rw [hE_eq]
      have h1 : 2718 / 1000 < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      nlinarith
    have hden : 0 < E - 1 := by linarith
    have hquot : (E + 1) / (E - 1) ≤ 838 / 638 := by
      rw [div_le_iff₀ hden]
      linarith
    linarith
  have hchord_ge : 115 / 100 ≤ Real.sqrt ((f 1 - f (1 / 100)) ^ 2 + (1 - 1 / 100) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ?_
    have hdiff : 60 / 100 ≤ f (1 / 100) - f 1 := by linarith
    nlinarith
  have hsplit_all := intervalIntegral.integral_add_adjacent_intervals hint_0_1 hint_1_apex
  have hsplit_01 := intervalIntegral.integral_add_adjacent_intervals hint_0_a hint_a_1
  have harc_ge : 115 / 100 ≤ zeroSumIslandArcLength := by
    rw [zeroSumIslandArcLength_def]
    change (115 / 100 : ℝ) ≤ ∫ y in (0 : ℝ)..zeroSumIslandApex, g y
    rw [← hsplit_all, ← hsplit_01, ← hgraph_eq]
    linarith
  have hsqrt3_gt : 17 / 10 < √3 := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num
  linarith

theorem zeroSumIslandArcLength_pos : 0 < zeroSumIslandArcLength := by
  have hsqrt3_lt : √3 < 2 := by
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    norm_num
  linarith [four_lt_two_mul_arcLength_add_sqrt_three]

theorem zeroSumIslandPerimeter_pos {d : ℝ} (hd : 0 < d) : 0 < zeroSumIslandPerimeter d := by
  rw [zeroSumIslandPerimeter_def]
  exact mul_pos (by linarith [four_lt_two_mul_arcLength_add_sqrt_three]) hd

end Papers.arxiv_2307_13478
