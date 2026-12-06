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
public import PaperLib.Analysis.SpecialFunctions.HyperbolicCotangent
public import Papers.arxiv_2307_13478.ZeroCirculation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2307_13478.ZeroCirculationArcQuadrature

/-!
# Stability Islands in the Zero Total Circulation Regime (`arXiv:2307.13478`, Section 2.1)

This module completes the formalization of Section 2.1 of Gil M. Marques, Sílvio Gama, and
Fernando L. Pereira, *"Analytic characterization of stability islands on two point vortex
systems"*, `arXiv:2307.13478v1`, covering the real-axis $t \to +\infty$ asymptotics, the
implicit separatrix curve Eq. (14), the quadrant profile $x^2(y)$, the positive vertical apex
$\widetilde{y} > 0$, and the exact integral formulas and certified 3-decimal-place bounds for the
stability island area $A d^2$ and perimeter $(2L + \sqrt{3}) d$ (Eqs. (16)–(17), Table 1).

## Main declarations

* `zeroSumReal_asymptotics_lt_neg_stagnation`, `zeroSumReal_asymptotics_gt_pos_stagnation`, and
  `zeroSumReal_asymptotics_abs_lt_stagnation`: Monotonicity, barrier trapping, and $t \to +\infty$
  limits of real-axis solutions of Eq. (7).
* `zeroSumSeparatrixPred`, `zeroSumSeparatrixPred_iff_zeroSumModStream_eq_one`, and
  `zeroSumSeparatrixPred_iff_sq_eq`: Implicit separatrix equation Eq. (14), its
  four-fold reflection symmetry, equivalence with $\widetilde{\psi}(x, y) = 1$, and quadrant
  representation $x^2(y) = -y^2 + y\coth(y) - \frac{1}{4}$.
* `hasDerivAt_zeroSumIslandProfileSq`, `zeroSumIslandApex`, `zeroSumIslandApex_pos`,
  `zeroSumIslandProfileSq_apex`, `one_lt_zeroSumIslandApex`,
  `zeroSumIslandApex_lt_thirteen_tenths`, and `zeroSumIslandApex_bounds`: Derivative of the
  squared profile, existence and uniqueness of the positive vertical apex
  $\widetilde{y} \in (1.04362, 1.04363)$, and sign behavior on $(0, \widetilde{y})$ and
  $(\widetilde{y}, \infty)$.
* `zeroSumIslandAreaCoeff`, `zeroSumIslandArea`, `zeroSumIslandArcLength`,
  `zeroSumIslandPerimeter`, `zeroSumIslandAreaCoeff_bounds`, `zeroSumIslandArcLength_bounds`,
  `zeroSumIslandPerimeterCoeff_bounds`, `one_lt_zeroSumIslandAreaCoeff`, and
  `four_lt_two_mul_arcLength_add_sqrt_three`: Exact integral formulas and certified numerical
  enclosures for the dimensionless area $A \in (1.4245, 1.4255)$ ($A \approx 1.425$), island
  area $A d^2$, quadrant arc length $L \in (1.5055, 1.5065)$ ($L \approx 1.506$), and island
  perimeter coefficient $2L + \sqrt{3} \in (4.7435, 4.7445)$ (perimeter $\approx 4.744\,d$).

## Source correspondence

* `RSPA_Author_tex.tex`, Section 2.1, lines 173–178 (real-axis $t \to +\infty$ asymptotics) and
  lines 235–281 (Eq. (14), quadrant profile $x^2(y)$, apex $\widetilde{y}$, area
  $A d^2$, perimeter $(2L + \sqrt{3}) d$, Eqs. (16)–(17), and Table 1).

## Formalization Notes

* None in lines 173–178 or 235–281; see `README.md#formalization-notes` for line 198.
-/

public section

namespace Papers.arxiv_2307_13478

open Real Filter Topology MeasureTheory Set

/-! ### Real-axis $t \to +\infty$ asymptotics (`RSPA_Author_tex.tex`, lines 173–178) -/

/-- For $0 < k$, $d \neq 0$, and $x(0) < -\frac{\sqrt{3}}{2}$, a global real-axis solution of
Eq. (7) remains strictly below $-\frac{\sqrt{3}}{2}$ for all $t \ge 0$. -/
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
Eq. (7) remains strictly above $\frac{\sqrt{3}}{2}$ for all $t \ge 0$. -/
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
solution of Eq. (7) remains strictly inside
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

/-! ### Implicit separatrix curve Eq. (14) and quadrant profile
(`RSPA_Author_tex.tex`, lines 235–251) -/

/-- Hyperbolic cotangent $\coth(y) = \cosh(y) / \sinh(y)$ (re-exported from `Real.coth`). -/
protected noncomputable abbrev coth (y : ℝ) : ℝ :=
  Real.coth y

theorem coth_def (y : ℝ) :
    Papers.arxiv_2307_13478.coth y = Real.cosh y / Real.sinh y :=
  rfl

lemma coth_eq_exp_div {y : ℝ} (hy : y ≠ 0) :
    coth y = (Real.exp (2 * y) + 1) / (Real.exp (2 * y) - 1) := by
  rw [Real.coth_def, Real.cosh_eq, Real.sinh_eq]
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
  Real.coth_pos_of_pos hy

lemma one_lt_coth {y : ℝ} (hy : 0 < y) : 1 < coth y :=
  Real.one_lt_coth_of_pos hy

/-- Implicit separatrix curve bounding the stability islands in the
co-moving frame: $[x^2 + (y - 1/2)^2] e^{2y} = x^2 + (y + 1/2)^2$. -/
@[expose] def zeroSumSeparatrixPred (x y : ℝ) : Prop :=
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
@[expose] noncomputable def zeroSumIslandProfileSq (y : ℝ) : ℝ :=
  -y ^ 2 + y * coth y - 1 / 4

theorem zeroSumIslandProfileSq_def (y : ℝ) :
    zeroSumIslandProfileSq y = -y ^ 2 + y * coth y - 1 / 4 :=
  rfl

/-- Explicit quadrant profile equivalence (`RSPA_Author_tex.tex`, line 250): for $y \neq 0$,
$(x, y)$ lies on the separatrix Eq. (14) if and only if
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

lemma hasDerivAt_coth {y : ℝ} (hy : y ≠ 0) :
    HasDerivAt coth (1 - (coth y) ^ 2) y := by
  refine (Real.hasDerivAt_coth hy).congr_deriv ?_
  rw [neg_div, ← Real.coth_sq_sub_one hy]
  ring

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
  have hm := Real.one_lt_mulCoth_of_ne_zero hu.ne'
  rw [Real.mulCoth_of_ne_zero hu.ne', Real.coth_def, mul_div_assoc',
    one_lt_div (Real.sinh_pos_iff.mpr hu)] at hm
  exact hm

lemma mul_coth_gt_one {y : ℝ} (hy : 0 < y) : 1 < y * coth y := by
  simpa [Real.mulCoth_of_ne_zero hy.ne'] using Real.one_lt_mulCoth_of_ne_zero hy.ne'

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
  rw [Real.coth_def, mul_div_assoc', div_le_iff₀ (Real.sinh_pos_iff.mpr hy)]
  exact mul_cosh_le_one_add_sq_mul_sinh hy.le

lemma deriv_zeroSumIslandProfileSq_neg {y : ℝ} (hy : 0 < y) :
    coth y - y * (1 + (coth y) ^ 2) < 0 := by
  have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have h2y_pos : 0 < 2 * y := by linarith
  have h2y_sinh : 0 < Real.sinh (2 * y) := Real.sinh_pos_iff.mpr h2y_pos
  have h2y : Real.sinh (2 * y) < (2 * y) * Real.cosh (2 * y) := by
    have hm := Real.one_lt_mulCoth_of_ne_zero h2y_pos.ne'
    rw [Real.mulCoth_of_ne_zero h2y_pos.ne', Real.coth_def, mul_div_assoc',
      one_lt_div h2y_sinh] at hm
    exact hm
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
  rw [Real.coth_def]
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

private lemma profileSq_eval_of_exp_le {y E : ℝ} (hy : 0 < y) (hE_gt : 1 < E)
    (hE_le : Real.exp (2 * y) ≤ E) :
    -y ^ 2 + y * ((E + 1) / (E - 1)) - 1 / 4 ≤ zeroSumIslandProfileSq y := by
  rw [zeroSumIslandProfileSq_def, coth_eq_exp_div hy.ne']
  set e : ℝ := Real.exp (2 * y)
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by linarith)
  have hquot : (E + 1) / (E - 1) ≤ (e + 1) / (e - 1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr hE_gt) (sub_pos.mpr he_gt)]
    nlinarith
  nlinarith

private lemma profileSq_eval_of_le_exp {y E : ℝ} (hy : 0 < y) (hE_gt : 1 < E)
    (hE_le : E ≤ Real.exp (2 * y)) :
    zeroSumIslandProfileSq y ≤ -y ^ 2 + y * ((E + 1) / (E - 1)) - 1 / 4 := by
  rw [zeroSumIslandProfileSq_def, coth_eq_exp_div hy.ne']
  set e : ℝ := Real.exp (2 * y)
  have he_gt : 1 < e := Real.one_lt_exp_iff.mpr (by linarith)
  have hquot : (e + 1) / (e - 1) ≤ (E + 1) / (E - 1) := by
    rw [div_le_div_iff₀ (sub_pos.mpr he_gt) (sub_pos.mpr hE_gt)]
    nlinarith
  nlinarith

private lemma zeroSumIslandProfileSq_ytLo_pos :
    0 < zeroSumIslandProfileSq (104362 / 100000) := by
  have hprof := profileSq_eval_of_exp_le (by norm_num) (by norm_num) exp_two_ytLo_le
  norm_num at hprof
  linarith

private lemma zeroSumIslandProfileSq_ytHi_neg :
    zeroSumIslandProfileSq (104363 / 100000) < 0 := by
  have hprof := profileSq_eval_of_le_exp (by norm_num) (by norm_num) exp_two_ytHi_ge
  norm_num at hprof
  linarith

/-- Certified vertical-apex enclosure
$1.04362 < \widetilde{y} < 1.04363$ (`RSPA_Author_tex.tex`, line 250). -/
theorem zeroSumIslandApex_bounds :
    (104362 / 100000 : ℝ) < zeroSumIslandApex ∧ zeroSumIslandApex < 104363 / 100000 := by
  constructor
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : zeroSumIslandProfileSq (104362 / 100000) = 0 :=
        heq ▸ zeroSumIslandProfileSq_apex
      linarith [zeroSumIslandProfileSq_ytLo_pos]
    · have hlt_val := strictAntiOn_zeroSumIslandProfileSq zeroSumIslandApex_pos
        (by norm_num) hlt
      rw [zeroSumIslandProfileSq_apex] at hlt_val
      linarith [zeroSumIslandProfileSq_ytLo_pos]
  · by_contra hle
    push Not at hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · have h0 : zeroSumIslandProfileSq (104363 / 100000) = 0 :=
        heq.symm ▸ zeroSumIslandProfileSq_apex
      linarith [zeroSumIslandProfileSq_ytHi_neg]
    · have hlt_val := strictAntiOn_zeroSumIslandProfileSq (by norm_num)
        zeroSumIslandApex_pos hlt
      rw [zeroSumIslandProfileSq_apex] at hlt_val
      linarith [zeroSumIslandProfileSq_ytHi_neg]

/-! ### Area $A d^2$ and perimeter $(2L + \sqrt{3}) d$ integral formulas & bounds
(`RSPA_Author_tex.tex`, lines 252–281, Table 1) -/

/-- Dimensionless area coefficient
$A = 2 \int_0^{\widetilde{y}} \sqrt{-y^2 + y\coth(y) - \frac{1}{4}}\,dy$
of each stability island (`RSPA_Author_tex.tex`, line 253). -/
@[expose] noncomputable def zeroSumIslandAreaCoeff : ℝ :=
  2 * ∫ y in (0 : ℝ)..zeroSumIslandApex, Real.sqrt (zeroSumIslandProfileSq y)

theorem zeroSumIslandAreaCoeff_def :
    zeroSumIslandAreaCoeff =
      2 * ∫ y in (0 : ℝ)..zeroSumIslandApex, Real.sqrt (zeroSumIslandProfileSq y) :=
  rfl

/-- Area $A d^2$ of each stability island for vortex separation $d$ (`RSPA_Author_tex.tex`,
line 255, Table 1). -/
@[expose] noncomputable def zeroSumIslandArea (d : ℝ) : ℝ :=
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

private noncomputable def islandF (y : ℝ) : ℝ :=
  Real.sqrt (zeroSumIslandProfileSq y)

private noncomputable def islandF' (y : ℝ) : ℝ :=
  (coth y - y * (1 + (coth y) ^ 2)) / (2 * Real.sqrt (zeroSumIslandProfileSq y))

private lemma hasDerivAt_islandF {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) zeroSumIslandApex) :
    HasDerivAt islandF (islandF' y) y := by
  have hprof : zeroSumIslandProfileSq y ≠ 0 :=
    (zeroSumIslandProfileSq_pos_of_lt_apex hy.1 hy.2).ne'
  exact HasDerivAt.sqrt (hasDerivAt_zeroSumIslandProfileSq hy.1.ne') hprof

private lemma islandF'_neg {y : ℝ} (hy : y ∈ Set.Ioo (0 : ℝ) zeroSumIslandApex) :
    islandF' y < 0 := by
  have hnum : coth y - y * (1 + (coth y) ^ 2) < 0 := deriv_zeroSumIslandProfileSq_neg hy.1
  have hden : 0 < 2 * Real.sqrt (zeroSumIslandProfileSq y) :=
    mul_pos two_pos (Real.sqrt_pos.mpr (zeroSumIslandProfileSq_pos_of_lt_apex hy.1 hy.2))
  exact div_neg_of_neg_of_pos hnum hden

private lemma continuousOn_islandF' :
    ContinuousOn islandF' (Set.Ioo (0 : ℝ) zeroSumIslandApex) := by
  intro y hy
  have hsqrt_pos : 0 < Real.sqrt (zeroSumIslandProfileSq y) :=
    Real.sqrt_pos.mpr (zeroSumIslandProfileSq_pos_of_lt_apex hy.1 hy.2)
  have hcoth : ContinuousAt coth y := Real.continuousAt_coth hy.1.ne'
  have hprof : ContinuousAt zeroSumIslandProfileSq y :=
    (hasDerivAt_zeroSumIslandProfileSq hy.1.ne').continuousAt
  have hnum : ContinuousAt (fun u : ℝ ↦ coth u - u * (1 + (coth u) ^ 2)) y := by fun_prop
  have hden : ContinuousAt (fun u : ℝ ↦ 2 * Real.sqrt (zeroSumIslandProfileSq u)) y := by fun_prop
  exact (hnum.div hden (mul_ne_zero two_ne_zero hsqrt_pos.ne')).continuousWithinAt

private lemma mul_cosh_sub_sinh_lt_sinh_cube {y : ℝ} (hy : 0 < y) :
    y * Real.cosh y - Real.sinh y < (Real.sinh y) ^ 3 := by
  have hlt_sinh : ∀ s : ℝ, 0 < s → s < Real.sinh s := by
    intro s hs
    let g0 : ℝ → ℝ := fun t ↦ Real.sinh t - t
    have hg0_cont : Continuous g0 := by fun_prop
    have hg0_deriv : ∀ t : ℝ, HasDerivAt g0 (Real.cosh t - 1) t := fun t ↦
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g0 (fun t ↦ Real.cosh t - 1)
      hs hg0_cont.continuousOn (fun t _ ↦ hg0_deriv t)
    have hc_pos : 0 < Real.cosh c - 1 := sub_pos.mpr (Real.one_lt_cosh.mpr hc_mem.1.ne')
    have h0 : g0 0 = 0 := by simp [g0]
    rw [h0, sub_zero, sub_zero, eq_div_iff hs.ne'] at hc_eq
    dsimp [g0] at hc_eq
    nlinarith
  let h : ℝ → ℝ := fun s ↦ (Real.sinh s) ^ 3 - (s * Real.cosh s - Real.sinh s)
  let h' : ℝ → ℝ := fun s ↦ 3 * (Real.sinh s) ^ 2 * Real.cosh s - s * Real.sinh s
  have hh_cont : Continuous h := by fun_prop
  have hh_deriv : ∀ s : ℝ, HasDerivAt h (h' s) s := by
    intro s
    have hd1 : HasDerivAt (fun t : ℝ ↦ (Real.sinh t) ^ 3)
        (3 * (Real.sinh s) ^ 2 * Real.cosh s) s :=
      ((Real.hasDerivAt_sinh s).pow 3).congr_deriv (by ring)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t * Real.cosh t - Real.sinh t) (s * Real.sinh s) s := by
      have hm := (hasDerivAt_id s).mul (Real.hasDerivAt_cosh s)
      convert hm.sub (Real.hasDerivAt_sinh s) using 1
      · ext t; simp
      · simp only [id_eq]; ring
    exact hd1.sub hd2
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope h h' hy hh_cont.continuousOn
    (fun s _ ↦ hh_deriv s)
  have h2c : 2 * c < Real.sinh (2 * c) := hlt_sinh (2 * c) (by linarith [hc_mem.1])
  have h2prod : Real.sinh (2 * c) = 2 * Real.sinh c * Real.cosh c := Real.sinh_two_mul c
  have hc_sinh : 0 < Real.sinh c := Real.sinh_pos_iff.mpr hc_mem.1
  have hcosh_ge : 1 ≤ Real.cosh c := Real.one_le_cosh c
  have hc_pos : 0 < h' c := by
    dsimp [h']
    have h1 : c < Real.sinh c * Real.cosh c := by linarith
    have h2 : c < 3 * Real.sinh c * Real.cosh c := by
      nlinarith [mul_pos hc_sinh (Real.cosh_pos c)]
    nlinarith
  have hh0 : h 0 = 0 := by simp [h]
  rw [hh0, sub_zero, sub_zero, eq_div_iff hy.ne'] at hc_eq
  dsimp [h] at hc_eq
  nlinarith

private lemma strictAntiOn_deriv_profileSq :
    StrictAntiOn (fun y ↦ coth y - y * (1 + (coth y) ^ 2)) (Set.Ioi 0) := by
  let g' : ℝ → ℝ := fun y ↦ coth y - y * (1 + (coth y) ^ 2)
  let g'' : ℝ → ℝ := fun u ↦
    (1 - (coth u) ^ 2) - ((1 + (coth u) ^ 2) + u * (2 * coth u * (1 - (coth u) ^ 2)))
  have hderiv : ∀ u : ℝ, u ≠ 0 → HasDerivAt g' (g'' u) u := by
    intro u hu
    have hdc := hasDerivAt_coth hu
    have hd_sq : HasDerivAt (fun t : ℝ ↦ 1 + (coth t) ^ 2) (2 * coth u * (1 - (coth u) ^ 2)) u := by
      have hp := hdc.pow 2
      convert hp.const_add (1 : ℝ) using 1
      ring
    have hd_mul := (hasDerivAt_id u).mul hd_sq
    exact (hdc.sub hd_mul).congr_deriv (by dsimp [g'']; ring)
  have hneg : ∀ u : ℝ, 0 < u → g'' u < 0 := by
    intro u hu
    have hsinh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.mpr hu
    have hcube := mul_cosh_sub_sinh_lt_sinh_cube hu
    have hid : Real.cosh u ^ 2 - Real.sinh u ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq u
    have hnum_neg : u * Real.cosh u - Real.sinh u - (Real.sinh u) ^ 3 < 0 := by linarith
    have hdiv := div_neg_of_neg_of_pos hnum_neg (pow_pos hsinh_pos 3)
    have h1c : 1 - (coth u) ^ 2 = -(1 / Real.sinh u ^ 2) := by
      rw [Real.coth_def]
      field_simp [hsinh_pos.ne']
      linarith [hid]
    have hrew : g'' u = 2 * ((u * Real.cosh u - Real.sinh u - (Real.sinh u) ^ 3) /
        (Real.sinh u) ^ 3) := by
      dsimp [g'']
      rw [h1c, Real.coth_def]
      field_simp [hsinh_pos.ne']
      linear_combination -Real.sinh u * hid
    rw [hrew]
    linarith
  intro a ha b hb hab
  have hcont : ContinuousOn g' (Set.Icc a b) := by
    intro u hu
    have hu_pos : 0 < u := lt_of_lt_of_le ha hu.1
    exact (hderiv u hu_pos.ne').continuousAt.continuousWithinAt
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope g' g'' hab hcont
    (fun u hu ↦ hderiv u (lt_trans ha hu.1).ne')
  have hc_neg : g'' c < 0 := hneg c (lt_trans ha hc_mem.1)
  rw [eq_div_iff (sub_ne_zero.mpr hab.ne')] at hc_eq
  nlinarith

private lemma strictAntiOn_islandF' :
    StrictAntiOn islandF' (Set.Ioo (0 : ℝ) zeroSumIslandApex) := by
  intro a ha b hb hab
  have hgp_lt : coth b - b * (1 + (coth b) ^ 2) < coth a - a * (1 + (coth a) ^ 2) :=
    strictAntiOn_deriv_profileSq ha.1 hb.1 hab
  have hngp_a : 0 < -(coth a - a * (1 + (coth a) ^ 2)) :=
    neg_pos.mpr (deriv_zeroSumIslandProfileSq_neg ha.1)
  have hngp_lt : -(coth a - a * (1 + (coth a) ^ 2)) < -(coth b - b * (1 + (coth b) ^ 2)) := by
    linarith
  have hprof_b : 0 < zeroSumIslandProfileSq b := zeroSumIslandProfileSq_pos_of_lt_apex hb.1 hb.2
  have hprof_lt : zeroSumIslandProfileSq b < zeroSumIslandProfileSq a :=
    strictAntiOn_zeroSumIslandProfileSq ha.1 hb.1 hab
  have hsqrt_b : 0 < Real.sqrt (zeroSumIslandProfileSq b) := Real.sqrt_pos.mpr hprof_b
  have hsqrt_lt : Real.sqrt (zeroSumIslandProfileSq b) < Real.sqrt (zeroSumIslandProfileSq a) :=
    Real.sqrt_lt_sqrt hprof_b.le hprof_lt
  have hinv_lt : (1 : ℝ) / (2 * Real.sqrt (zeroSumIslandProfileSq a)) <
      1 / (2 * Real.sqrt (zeroSumIslandProfileSq b)) :=
    one_div_lt_one_div_of_lt (mul_pos two_pos hsqrt_b) (by linarith)
  have hinv_a : 0 < (1 : ℝ) / (2 * Real.sqrt (zeroSumIslandProfileSq a)) :=
    div_pos one_pos
      (mul_pos two_pos (Real.sqrt_pos.mpr (zeroSumIslandProfileSq_pos_of_lt_apex ha.1 ha.2)))
  have hprod : (-(coth a - a * (1 + (coth a) ^ 2))) *
      (1 / (2 * Real.sqrt (zeroSumIslandProfileSq a))) <
      (-(coth b - b * (1 + (coth b) ^ 2))) *
      (1 / (2 * Real.sqrt (zeroSumIslandProfileSq b))) :=
    mul_lt_mul'' hngp_lt hinv_lt hngp_a.le hinv_a.le
  dsimp [islandF']
  linarith [show -(coth a - a * (1 + (coth a) ^ 2)) *
      (1 / (2 * Real.sqrt (zeroSumIslandProfileSq a))) =
      -((coth a - a * (1 + (coth a) ^ 2)) / (2 * Real.sqrt (zeroSumIslandProfileSq a))) by ring,
    show -(coth b - b * (1 + (coth b) ^ 2)) *
      (1 / (2 * Real.sqrt (zeroSumIslandProfileSq b))) =
      -((coth b - b * (1 + (coth b) ^ 2)) / (2 * Real.sqrt (zeroSumIslandProfileSq b))) by ring]

private lemma islandF_node_bounds (i : Fin 49) :
    ((qNode i).flo : ℝ) / qS ≤ islandF (((qNode i).yn : ℝ) / qY) ∧
      islandF (((qNode i).yn : ℝ) / qY) ≤ ((qNode i).fhi : ℝ) / qS := by
  have hqn := checkQNodes_all i
  have hqn' := hqn
  simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hqn'
  rcases hqn' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyn_pos, _⟩, _⟩, _⟩, hflo_pos⟩, hflo_le⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩, _⟩
  have hy_pos : (0 : ℝ) < ((qNode i).yn : ℝ) / qY :=
    div_pos (by exact_mod_cast hyn_pos) (by norm_num [qY_eq])
  have hexp := qNode_exp_bounds i
  have hsq := node_profileSq_bounds (qNode i) hqn rfl (coth_eq_exp_div hy_pos.ne')
    hexp.1 hexp.2 (zeroSumIslandProfileSq_def _)
  have hS : (0 : ℝ) < qS := by norm_num [qS_eq]
  have hfhi_nonneg : (0 : ℝ) ≤ ((qNode i).fhi : ℝ) / qS :=
    div_nonneg (by exact_mod_cast (hflo_pos.le.trans hflo_le)) hS.le
  dsimp [islandF]
  exact ⟨Real.le_sqrt_of_sq_le hsq.1, Real.sqrt_le_iff.mpr ⟨hfhi_nonneg, hsq.2⟩⟩

private lemma islandF'_node_bounds (i : Fin 49) :
    ((qNode i).slo : ℝ) / qS ≤ -islandF' (((qNode i).yn : ℝ) / qY) ∧
      -islandF' (((qNode i).yn : ℝ) / qY) ≤ ((qNode i).shi : ℝ) / qS := by
  have hqn := checkQNodes_all i
  have hqn' := hqn
  simp only [checkQNode_def, Bool.and_eq_true, decide_eq_true_eq] at hqn'
  rcases hqn' with
    ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hyn_pos, _⟩, _⟩, _⟩, hflo_pos⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩, _⟩,
      _⟩, _⟩, _⟩, _⟩
  let y : ℝ := ((qNode i).yn : ℝ) / qY
  have hy_pos : 0 < y := div_pos (by exact_mod_cast hyn_pos) (by norm_num [qY_eq])
  have hf_bds := islandF_node_bounds i
  have hS : (0 : ℝ) < qS := by norm_num [qS_eq]
  have hf_pos : 0 < islandF y :=
    lt_of_lt_of_le (div_pos (by exact_mod_cast hflo_pos) hS) hf_bds.1
  have hexp := qNode_exp_bounds i
  refine node_slope_bounds (qNode i) hqn rfl (coth_eq_exp_div hy_pos.ne')
    hexp.1 hexp.2 hf_bds.1 hf_bds.2 ?_
  change 2 * islandF y * (-islandF' y) = -(coth y - y * (1 + (coth y) ^ 2))
  dsimp [islandF, islandF']
  have hf_ne : Real.sqrt (zeroSumIslandProfileSq y) ≠ 0 := hf_pos.ne'
  field_simp [hf_ne]

/-- Certified numerical enclosure $1.4245 < A < 1.4255$ ($A \approx 1.425$) on the dimensionless
stability island area coefficient (`RSPA_Author_tex.tex`, line 253, Table 1). -/
theorem zeroSumIslandAreaCoeff_bounds :
    (14245 / 10000 : ℝ) < zeroSumIslandAreaCoeff ∧ zeroSumIslandAreaCoeff < 14255 / 10000 := by
  have hb := area_bounds_from_node_bounds
    (f := islandF) (f' := islandF') (yt := zeroSumIslandApex)
    (by norm_num [qYtLo_eq, qYdec_eq]; linarith [zeroSumIslandApex_bounds.1])
    (by norm_num [qYtHi_eq, qYdec_eq]; linarith [zeroSumIslandApex_bounds.2])
    intervalIntegrable_sqrt_zeroSumIslandProfileSq
    (fun _ hy ↦ hasDerivAt_islandF hy)
    strictAntiOn_islandF'
    (fun _ hy ↦ islandF'_neg hy)
    (fun y hy ↦ by
      dsimp [islandF]
      have hsq : (√3 / 2 : ℝ) ^ 2 = 3 / 4 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
      exact Real.sqrt_le_iff.mpr ⟨by positivity, by
        linarith [zeroSumIslandProfileSq_le_three_fourths hy.1, hsq]⟩)
    (fun _ _ ↦ Real.sqrt_nonneg _)
    islandF_node_bounds
    islandF'_node_bounds
  rw [zeroSumIslandAreaCoeff_def]
  exact hb

/-- Rigorous lower bound $1 < A$ on the dimensionless stability island area coefficient
(`RSPA_Author_tex.tex`, line 253: $A \approx 1.425$). -/
theorem one_lt_zeroSumIslandAreaCoeff : 1 < zeroSumIslandAreaCoeff := by
  linarith [zeroSumIslandAreaCoeff_bounds.1]

theorem zeroSumIslandAreaCoeff_pos : 0 < zeroSumIslandAreaCoeff :=
  lt_trans zero_lt_one one_lt_zeroSumIslandAreaCoeff

theorem zeroSumIslandArea_pos {d : ℝ} (hd : d ≠ 0) : 0 < zeroSumIslandArea d :=
  mul_pos zeroSumIslandAreaCoeff_pos (sq_pos_of_ne_zero hd)

/-- First-quadrant separatrix arc length
$$L = \int_0^{\widetilde{y}}
  \sqrt{1 + \frac{(\coth y - y(1 + \coth^2 y))^2}{4y(\coth y - y) - 1}}\,dy$$
(`RSPA_Author_tex.tex`, line 260). -/
@[expose] noncomputable def zeroSumIslandArcLength : ℝ :=
  ∫ y in (0 : ℝ)..zeroSumIslandApex,
    Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1))

theorem zeroSumIslandArcLength_def :
    zeroSumIslandArcLength =
      ∫ y in (0 : ℝ)..zeroSumIslandApex,
        Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1)) :=
  rfl

/-- Perimeter $(2L + \sqrt{3}) d$ of each stability island for vortex separation $d$
(`RSPA_Author_tex.tex`, line 262, Table 1). -/
@[expose] noncomputable def zeroSumIslandPerimeter (d : ℝ) : ℝ :=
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
  rw [Real.coth_def]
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
    rw [Real.coth_def]
    exact div_le_div₀ (Real.exp_pos 2).le hcosh_le hy0 hsinh_gt.le
  have hyc_gt : 1 < y * coth y := by
    simpa [Real.mulCoth_of_ne_zero hy0.ne'] using Real.one_lt_mulCoth_of_ne_zero hy0.ne'
  have hyc_nonneg : 0 ≤ y * coth y - 1 := sub_nonneg.mpr hyc_gt.le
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
    have hd_coth : ContinuousAt coth y := Real.continuousAt_coth hy.1.ne'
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

private lemma zeroSumIslandArcLength_and_perimeter_bounds :
    ((15055 / 10000 : ℝ) < zeroSumIslandArcLength ∧ zeroSumIslandArcLength < 15065 / 10000) ∧
    ((47435 / 10000 : ℝ) < 2 * zeroSumIslandArcLength + √3 ∧
      2 * zeroSumIslandArcLength + √3 < 47445 / 10000) := by
  have htend : Tendsto islandF (𝓝[<] zeroSumIslandApex) (𝓝 0) := by
    have hc : ContinuousAt islandF zeroSumIslandApex := by
      unfold islandF
      exact Real.continuous_sqrt.continuousAt.comp
        (hasDerivAt_zeroSumIslandProfileSq zeroSumIslandApex_pos.ne').continuousAt
    have hlim : Tendsto islandF (𝓝 zeroSumIslandApex) (𝓝 0) := by
      simpa [islandF, zeroSumIslandProfileSq_apex] using hc.tendsto
    exact hlim.mono_left nhdsWithin_le_nhds
  have hb := arcLength_bounds_from_node_bounds
    (f := islandF) (f' := islandF')
    (g := fun y ↦
      Real.sqrt (1 + (coth y - y * (1 + (coth y) ^ 2)) ^ 2 / (4 * y * (coth y - y) - 1)))
    (yt := zeroSumIslandApex)
    (by norm_num [qYtLo_eq, qYdec_eq]; linarith [zeroSumIslandApex_bounds.1])
    (by norm_num [qYtHi_eq, qYdec_eq]; linarith [zeroSumIslandApex_bounds.2])
    intervalIntegrable_zeroSumIslandArcIntegrand
    (fun y hy ↦ by
      have hprof_pos : 0 < zeroSumIslandProfileSq y :=
        zeroSumIslandProfileSq_pos_of_lt_apex hy.1 hy.2
      have hsq : (Real.sqrt (zeroSumIslandProfileSq y)) ^ 2 = zeroSumIslandProfileSq y :=
        Real.sq_sqrt hprof_pos.le
      dsimp [islandF']
      congr 1
      rw [div_pow, mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, hsq, four_mul_profileSq_eq])
    (fun _ hy ↦ hasDerivAt_islandF hy)
    continuousOn_islandF'
    strictAntiOn_islandF'
    (fun _ hy ↦ islandF'_neg hy)
    htend
    islandF_node_bounds
    islandF'_node_bounds
  rw [zeroSumIslandArcLength_def]
  exact hb

/-- Certified numerical enclosure $1.5055 < L < 1.5065$ ($L \approx 1.506$) on the first-quadrant
separatrix arc length (`RSPA_Author_tex.tex`, lines 260–262, Table 1). -/
theorem zeroSumIslandArcLength_bounds :
    (15055 / 10000 : ℝ) < zeroSumIslandArcLength ∧ zeroSumIslandArcLength < 15065 / 10000 :=
  zeroSumIslandArcLength_and_perimeter_bounds.1

/-- Certified numerical enclosure $4.7435 < 2L + \sqrt{3} < 4.7445$ ($\text{perimeter} \approx
4.744\,d$) on the dimensionless stability island perimeter coefficient
(`RSPA_Author_tex.tex`, line 262, Table 1). -/
theorem zeroSumIslandPerimeterCoeff_bounds :
    (47435 / 10000 : ℝ) < 2 * zeroSumIslandArcLength + √3 ∧
      2 * zeroSumIslandArcLength + √3 < 47445 / 10000 :=
  zeroSumIslandArcLength_and_perimeter_bounds.2

/-- Rigorous lower bound $4 < 2L + \sqrt{3}$ on the dimensionless stability island perimeter
coefficient (`RSPA_Author_tex.tex`, line 262, Table 1: perimeter $\approx 4.744\,d$). -/
theorem four_lt_two_mul_arcLength_add_sqrt_three :
    4 < 2 * zeroSumIslandArcLength + √3 := by
  linarith [zeroSumIslandPerimeterCoeff_bounds.1]

theorem zeroSumIslandArcLength_pos : 0 < zeroSumIslandArcLength := by
  have hsqrt3_lt : √3 < 2 := by
    refine Real.sqrt_lt' (by norm_num) |>.mpr ?_
    norm_num
  linarith [four_lt_two_mul_arcLength_add_sqrt_three]

theorem zeroSumIslandPerimeter_pos {d : ℝ} (hd : 0 < d) : 0 < zeroSumIslandPerimeter d := by
  rw [zeroSumIslandPerimeter_def]
  exact mul_pos (by linarith [four_lt_two_mul_arcLength_add_sqrt_three]) hd

end Papers.arxiv_2307_13478
