module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: William Barker, "Existence of Traveling in
   a Nicholson Blowfies Model with Delayed Diffusion Term", arXiv:2304.04847,
   https://arxiv.org/abs/2304.04847v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_04847.Defs
public import Papers.arxiv_2304_04847.CharacteristicRoots
public import Papers.arxiv_2304_04847.GreenZero
public import Papers.arxiv_2304_04847.GreenBounds

import PaperLib.Analysis.Complex.HardySpace.HalfPlane
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Global Positivity of the Small-Delay Green's Kernel

Proves strict global positivity `0 < greenKernel c d r₁ t` for `0 < c`, `0 < d`, and all
sufficiently small delays `r₁ ≥ 0` (`arXiv:2304.04847`, Section 3–4).

- For large `t ≥ T_star`, contour shifting across the simple pole `-η₁(r₁) i` gives a positive
  leading residue term `|d(η₁)|⁻¹ exp(η₁ t)` dominating the `O(exp(-δ_L t))` remainder.
- For large `t ≤ -T_star`, contour shifting across `-η₁⁺(r₁) i` gives a positive leading
  residue term `|d(η₁⁺)|⁻¹ exp(η₁⁺ t)` dominating the `O(exp(-δ_R |t|))` remainder.
- On the compact middle interval `[-T_star, T_star]`, uniform `O(r₁)` convergence to the
  strictly positive undelayed kernel `greenZeroKernel c d` preserves positivity.
-/

namespace Papers.arxiv_2304_04847

open Complex Filter MeasureTheory Metric Set
open scoped Topology Interval

public section

private lemma horizontal_shift_one_pole {G : ℂ → ℂ} {s₀ : ℂ} {y₁ y₂ t X₀ C : ℝ}
    (hy₁ : y₁ < s₀.im) (hy₂ : s₀.im < y₂) (hX₀ : |s₀.re| < X₀) (hG_diff : Differentiable ℂ G)
    (hs₀_zero : G s₀ = 0) (hG_deriv_ne : deriv G s₀ ≠ 0)
    (hG_ne : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → ζ ≠ s₀ → G ζ ≠ 0)
    (hbound_large : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → X₀ ≤ |ζ.re| →
      ‖(G ζ)⁻¹‖ ≤ C / (1 + ζ.re ^ 2))
    (hbound_y₁ : ∀ ξ : ℝ, ‖(G ((ξ : ℂ) + (y₁ : ℂ) * Complex.I))⁻¹‖ ≤ C / (1 + ξ ^ 2))
    (hbound_y₂ : ∀ ξ : ℝ, ‖(G ((ξ : ℂ) + (y₂ : ℂ) * Complex.I))⁻¹‖ ≤ C / (1 + ξ ^ 2)) :
    (∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ : ℂ) + (y₁ : ℂ) * Complex.I) * (t : ℂ)) /
        G ((ξ : ℂ) + (y₁ : ℂ) * Complex.I)) -
      (∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ : ℂ) + (y₂ : ℂ) * Complex.I) * (t : ℂ)) /
        G ((ξ : ℂ) + (y₂ : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I *
        (Complex.exp (Complex.I * s₀ * (t : ℂ)) / deriv G s₀) := by
  set F : ℂ → ℂ := fun ζ ↦ Complex.exp (Complex.I * ζ * (t : ℂ)) / dslope G s₀ ζ
  set Mt : ℝ := Real.exp (max (-y₁ * t) (-y₂ * t))
  have hdslope_diff : Differentiable ℂ (dslope G s₀) := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope univ_mem).mpr hG_diff.differentiableOn)
  have hdslope_ne : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → dslope G s₀ ζ ≠ 0 := by
    intro ζ h1 h2
    by_cases hzs : ζ = s₀
    · subst hzs; rw [dslope_same]; exact hG_deriv_ne
    · rw [dslope_of_ne _ hzs, slope_def_module, smul_eq_mul, hs₀_zero, sub_zero]
      exact mul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hzs)) (hG_ne ζ h1 h2 hzs)
  have hF_diff : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → DifferentiableAt ℂ F ζ := fun ζ h1 h2 ↦
    (((differentiableAt_id.const_mul Complex.I).mul_const (t : ℂ)).cexp).div
      (hdslope_diff ζ) (hdslope_ne ζ h1 h2)
  have hsub_inv_F : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → ζ ≠ s₀ →
      (ζ - s₀)⁻¹ • F ζ = Complex.exp (Complex.I * ζ * (t : ℂ)) / G ζ := by
    intro ζ h1 h2 hzs
    rw [smul_eq_mul, show F ζ = Complex.exp (Complex.I * ζ * (t : ℂ)) / dslope G s₀ ζ by rfl,
      dslope_of_ne _ hzs, slope_def_module, smul_eq_mul, hs₀_zero, sub_zero]
    field_simp [sub_ne_zero.mpr hzs, hG_ne ζ h1 h2 hzs]
  have hint_horiz : ∀ y₀ : ℝ, y₁ ≤ y₀ → y₀ ≤ y₂ → y₀ ≠ s₀.im →
      (∀ ξ : ℝ, ‖(G ((ξ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹‖ ≤ C / (1 + ξ ^ 2)) →
      Integrable (fun ξ : ℝ ↦
        Complex.exp (Complex.I * ((ξ : ℂ) + (y₀ : ℂ) * Complex.I) * (t : ℂ)) /
          G ((ξ : ℂ) + (y₀ : ℂ) * Complex.I)) volume := by
    intro y₀ h1 h2 hne_im hbd
    have hcont : Continuous (fun ξ : ℝ ↦ (G ((ξ : ℂ) + (y₀ : ℂ) * Complex.I))⁻¹) :=
      (hG_diff.continuous.comp (Complex.continuous_ofReal.add continuous_const)).inv₀ fun ξ ↦
        hG_ne _ (by simpa using h1) (by simpa using h2)
          fun h0 ↦ hne_im (by simpa using congrArg Complex.im h0)
    simpa only [div_eq_mul_inv] using
      integrable_exp_mul_of_bound (G := fun ζ ↦ (G ζ)⁻¹) (t := t) hcont hbd
  have hbot := intervalIntegral_tendsto_integral
    (hint_horiz y₁ le_rfl (hy₁.trans hy₂).le hy₁.ne hbound_y₁) tendsto_neg_atTop_atBot tendsto_id
  have htop := intervalIntegral_tendsto_integral
    (hint_horiz y₂ (hy₁.trans hy₂).le le_rfl hy₂.ne' hbound_y₂) tendsto_neg_atTop_atBot tendsto_id
  have hH_bd : ∀ ζ : ℂ, y₁ ≤ ζ.im → ζ.im ≤ y₂ → X₀ ≤ |ζ.re| →
      ‖(ζ - s₀)⁻¹ • F ζ‖ ≤ (Mt * C) / (1 + ζ.re ^ 2) := by
    intro ζ h1 h2 hre
    have hne : ζ ≠ s₀ := fun heq ↦ by linarith [congrArg Complex.re heq ▸ hre, hX₀]
    rw [hsub_inv_F ζ h1 h2 hne, div_eq_mul_inv, norm_mul]
    calc ‖Complex.exp (Complex.I * ζ * (t : ℂ))‖ * ‖(G ζ)⁻¹‖
        ≤ Mt * (C / (1 + ζ.re ^ 2)) := mul_le_mul (norm_exp_I_mul_le_strip h1 h2)
          (hbound_large ζ h1 h2 hre) (norm_nonneg _) (Real.exp_pos _).le
      _ = (Mt * C) / (1 + ζ.re ^ 2) := by ring
  have hvert1 := tendsto_vert_integral_zero (H := fun ζ ↦ (ζ - s₀)⁻¹ • F ζ) (s := id)
    (hy₁.trans hy₂).le
    (by filter_upwards [eventually_ge_atTop X₀] with A hA; exact hA.trans (le_abs_self A))
    tendsto_abs_atTop_atTop hH_bd
  have hvert2 := tendsto_vert_integral_zero (H := fun ζ ↦ (ζ - s₀)⁻¹ • F ζ) (s := fun A ↦ -A)
    (hy₁.trans hy₂).le
    (by filter_upwards [eventually_ge_atTop X₀] with A hA; simpa using hA.trans (le_abs_self A))
    (by simpa using tendsto_abs_atTop_atTop) hH_bd
  have hrect : ∀ᶠ A in atTop,
      (∫ ξ : ℝ in (-A)..A, Complex.exp (Complex.I * ((ξ : ℂ) + (y₁ : ℂ) * Complex.I) * (t : ℂ)) /
          G ((ξ : ℂ) + (y₁ : ℂ) * Complex.I)) -
      (∫ ξ : ℝ in (-A)..A, Complex.exp (Complex.I * ((ξ : ℂ) + (y₂ : ℂ) * Complex.I) * (t : ℂ)) /
          G ((ξ : ℂ) + (y₂ : ℂ) * Complex.I)) +
      Complex.I • (∫ y : ℝ in y₁..y₂,
        ((A : ℂ) + (y : ℂ) * Complex.I - s₀)⁻¹ • F ((A : ℂ) + (y : ℂ) * Complex.I)) -
      Complex.I • (∫ y : ℝ in y₁..y₂,
        (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I - s₀)⁻¹ •
          F (((-A : ℝ) : ℂ) + (y : ℂ) * Complex.I)) =
      2 * (Real.pi : ℂ) * Complex.I *
        (Complex.exp (Complex.I * s₀ * (t : ℂ)) / deriv G s₀) := by
    filter_upwards [eventually_ge_atTop X₀] with A hA
    have ha_lt : -A < s₀.re := by linarith [neg_abs_le s₀.re, hX₀, hA]
    have hb_lt : s₀.re < A := by linarith [le_abs_self s₀.re, hX₀, hA]
    have hcauchy := Complex.integral_boundary_rect_sub_inv_smul (F := F)
      (a := -A) (b := A) (c := y₁) (d := y₂) ha_lt hb_lt hy₁ hy₂
      fun ζ hζ ↦ hF_diff ζ hζ.2.1 hζ.2.2
    have hbot_eq : ∫ ξ : ℝ in (-A)..A,
        ((ξ : ℂ) + (y₁ : ℂ) * Complex.I - s₀)⁻¹ • F ((ξ : ℂ) + (y₁ : ℂ) * Complex.I) =
        ∫ ξ : ℝ in (-A)..A, Complex.exp (Complex.I * ((ξ : ℂ) + (y₁ : ℂ) * Complex.I) * (t : ℂ)) /
            G ((ξ : ℂ) + (y₁ : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun ξ _ ↦ hsub_inv_F _ (by simp)
        (by simp [(hy₁.trans hy₂).le]) fun h0 ↦ hy₁.ne (by simpa using congrArg Complex.im h0)
    have htop_eq : ∫ ξ : ℝ in (-A)..A,
        ((ξ : ℂ) + (y₂ : ℂ) * Complex.I - s₀)⁻¹ • F ((ξ : ℂ) + (y₂ : ℂ) * Complex.I) =
        ∫ ξ : ℝ in (-A)..A, Complex.exp (Complex.I * ((ξ : ℂ) + (y₂ : ℂ) * Complex.I) * (t : ℂ)) /
            G ((ξ : ℂ) + (y₂ : ℂ) * Complex.I) :=
      intervalIntegral.integral_congr fun ξ _ ↦ hsub_inv_F _ (by simp [(hy₁.trans hy₂).le])
        (by simp) fun h0 ↦ hy₂.ne' (by simpa using congrArg Complex.im h0)
    rw [hbot_eq, htop_eq] at hcauchy
    simpa [F, dslope_same, smul_eq_mul] using hcauchy
  simpa using tendsto_nhds_unique_of_eventuallyEq (((hbot.sub htop).add hvert1).sub hvert2)
    tendsto_const_nhds hrect

private lemma eta1Pos_le_five_quarters {c d R₀ : ℝ} (hd : 0 < d)
    (hchar : ∀ r₁ ∈ Ico 0 R₀, charPolyCEReal c d r₁ (eta1Pos c d r₁) = 0 ∧
      3 * quadRootPlus c d / 4 < eta1Pos c d r₁)
    {r₁ : ℝ} (hr₁ : r₁ ∈ Ico 0 R₀) :
    eta1Pos c d r₁ ≤ 5 * quadRootPlus c d / 4 := by
  set lam2 := quadRootPlus c d
  set ρ := min (lam2 / 4) (Real.sqrt (c ^ 2 + 4 * d) / 8)
  set S : Set ℝ := {x ∈ Icc (lam2 - ρ) (lam2 + ρ) | charPolyCEReal c d r₁ x = 0}
  have hne : S.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    have h0 : eta1Pos c d r₁ = 0 := by
      rw [eta1Pos_def]; change sInf S = 0; rw [hemp, Real.sInf_empty]
    linarith [(hchar r₁ hr₁).2, quadRootPlus_pos (c := c) hd]
  obtain ⟨x, hx⟩ := hne
  have hle_x : eta1Pos c d r₁ ≤ x := by
    rw [eta1Pos_def]; exact csInf_le (bddBelow_Icc.mono (sep_subset _ _)) hx
  linarith [hx.1.2, show ρ ≤ lam2 / 4 from min_le_left _ _]

private lemma deriv_charPolyCE_ofReal_abs_le {c d r₁ x M : ℝ}
    (hr₁_nn : 0 ≤ r₁) (hr₁_le : r₁ ≤ 1) (hx : |x| ≤ M) :
    ‖deriv (charPolyCE c d r₁) (x : ℂ)‖ ≤
      2 * M + (|c| + (|c| * M + |d|)) * Real.exp M := by
  have hM : 0 ≤ M := (abs_nonneg x).trans hx
  rw [(hasDerivAt_charPolyCE c d r₁ (x : ℂ)).deriv]
  have h1 : ‖2 * (x : ℂ)‖ ≤ 2 * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖(2 : ℂ)‖ = 2 by norm_num]; linarith
  have hexp : ‖Complex.exp ((r₁ : ℂ) * (x : ℂ))‖ ≤ Real.exp M := by
    rw [← Complex.ofReal_mul, Complex.norm_exp, Complex.ofReal_re]
    exact Real.exp_le_exp.mpr (calc r₁ * x ≤ |r₁ * x| := le_abs_self _
      _ = r₁ * |x| := by rw [abs_mul, abs_of_nonneg hr₁_nn]
      _ ≤ 1 * M := mul_le_mul hr₁_le hx (abs_nonneg _) zero_le_one
      _ = M := one_mul M)
  have h2 : ‖((c : ℂ) + ((c : ℂ) * (x : ℂ) + (d : ℂ)) * (r₁ : ℂ))‖ ≤ |c| + (|c| * M + |d|) := by
    refine (norm_add_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg hr₁_nn]
    have hcx : ‖(c : ℂ) * (x : ℂ) + (d : ℂ)‖ ≤ |c| * M + |d| := by
      refine (norm_add_le _ _).trans ?_
      simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]; gcongr
    nlinarith [norm_nonneg ((c : ℂ) * (x : ℂ) + (d : ℂ))]
  have hmul : ‖((c : ℂ) + ((c : ℂ) * (x : ℂ) + (d : ℂ)) * (r₁ : ℂ)) *
      Complex.exp ((r₁ : ℂ) * (x : ℂ))‖ ≤ (|c| + (|c| * M + |d|)) * Real.exp M := by
    rw [norm_mul]; exact mul_le_mul h2 hexp (norm_nonneg _) (by positivity)
  exact (norm_sub_le _ _).trans (add_le_add h1 hmul)

private lemma exists_exp_lt_of_pos {M δ c_res : ℝ} (hδ : 0 < δ) (hc : 0 < c_res) :
    ∃ T > 0, M * Real.exp (-δ * T) < c_res := by
  have hlim : Tendsto (fun T : ℝ ↦ M * Real.exp (-δ * T)) atTop (𝓝 0) := by
    have harg : Tendsto (fun T : ℝ ↦ -δ * T) atTop atBot :=
      (tendsto_const_mul_atBot_of_neg (neg_lt_zero.mpr hδ)).mpr tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp harg).const_mul M
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp (hlim.eventually (gt_mem_nhds hc))
  exact ⟨max T₀ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), hT₀ _ (le_max_left _ _)⟩

private lemma greenKernel_pole_lower {c d r₁ η d_val y_other X₀ C_max C_line M_x t : ℝ}
    (hr₁_nn : 0 ≤ r₁) (hr₁_le : r₁ ≤ 1) (hX₀ : 2 ≤ X₀) (_hCmax : 0 < C_max)
    (hη_abs : |η| ≤ M_x)
    (hy_sign : (0 < y_other ∧ d_val < 0) ∨ (y_other < 0 ∧ 0 < d_val))
    (hη_in : min 0 y_other < -η ∧ -η < max 0 y_other)
    (hroot : charPolyCEReal c d r₁ η = 0)
    (hderiv_val : deriv (charPolyCE c d r₁) (η : ℂ) = (d_val : ℂ))
    (huniq : ∀ ζ : ℂ, min 0 y_other ≤ ζ.im → ζ.im ≤ max 0 y_other →
      greenDenom c d r₁ ζ = 0 → Complex.I * ζ = (η : ℂ))
    (hlarge : ∀ ζ : ℂ, min 0 y_other ≤ ζ.im → ζ.im ≤ max 0 y_other → X₀ ≤ |ζ.re| →
      (1 + ζ.re ^ 2) / 4 ≤ ‖greenDenom c d r₁ ζ‖)
    (hbd_0 : ∀ ξ : ℝ, ‖(greenDenom c d r₁ (ξ : ℂ))⁻¹‖ ≤ C_max / (1 + ξ ^ 2))
    (hbd_y : ∀ ξ : ℝ, ‖(greenDenom c d r₁ ((ξ : ℂ) + (y_other : ℂ) * Complex.I))⁻¹‖ ≤
      C_line / (1 + ξ ^ 2))
    (hCline_le : C_line ≤ C_max) (h4_le : 4 ≤ C_max)
    (hne_y : ∀ ξ : ℝ, greenDenom c d r₁ ((ξ : ℂ) + (y_other : ℂ) * Complex.I) ≠ 0) :
    (2 * M_x + (|c| + (|c| * M_x + |d|)) * Real.exp M_x)⁻¹ * Real.exp (η * t) -
      (C_line / 2) * Real.exp (-y_other * t) ≤ greenKernel c d r₁ t := by
  set D_max : ℝ := 2 * M_x + (|c| + (|c| * M_x + |d|)) * Real.exp M_x
  set s₀ : ℂ := -(η : ℂ) * Complex.I
  have hIs₀ : Complex.I * s₀ = (η : ℂ) := by
    simp only [s₀]; linear_combination -(η : ℂ) * Complex.I_sq
  have hG_deriv : deriv (greenDenom c d r₁) s₀ = -Complex.I * (d_val : ℂ) := by
    rw [deriv_greenDenom_eq, hIs₀, hderiv_val]
  have hd_ne : d_val ≠ 0 := by rcases hy_sign with ⟨_, h⟩ | ⟨_, h⟩ <;> [exact h.ne; exact h.ne']
  have hbd_yC : ∀ ξ : ℝ,
      ‖(greenDenom c d r₁ ((ξ : ℂ) + (y_other : ℂ) * Complex.I))⁻¹‖ ≤ C_max / (1 + ξ ^ 2) :=
    fun ξ ↦ (hbd_y ξ).trans (div_le_div_of_nonneg_right hCline_le (by positivity))
  have hbd_min : ∀ ξ : ℝ, ‖(greenDenom c d r₁
      ((ξ : ℂ) + ((min (0 : ℝ) y_other : ℝ) : ℂ) * Complex.I))⁻¹‖ ≤ C_max / (1 + ξ ^ 2) := by
    rcases le_total 0 y_other with hy | hy
    · simpa [min_eq_left hy] using hbd_0
    · simpa [min_eq_right hy] using hbd_yC
  have hbd_max : ∀ ξ : ℝ, ‖(greenDenom c d r₁
      ((ξ : ℂ) + ((max (0 : ℝ) y_other : ℝ) : ℂ) * Complex.I))⁻¹‖ ≤ C_max / (1 + ξ ^ 2) := by
    rcases le_total 0 y_other with hy | hy
    · simpa [max_eq_right hy] using hbd_yC
    · simpa [max_eq_left hy] using hbd_0
  have hG_deriv_ne : deriv (greenDenom c d r₁) s₀ ≠ 0 := by
    rw [hG_deriv]
    exact mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero) (Complex.ofReal_ne_zero.mpr hd_ne)
  have hshift := horizontal_shift_one_pole (G := greenDenom c d r₁) (s₀ := s₀)
    (y₁ := min 0 y_other) (y₂ := max 0 y_other) (t := t) (X₀ := X₀) (C := C_max)
    (by simpa [s₀] using hη_in.1) (by simpa [s₀] using hη_in.2)
    (by simp [s₀]; linarith) (differentiable_greenDenom c d r₁)
    (by rw [greenDenom_eq_zero_iff, hIs₀, charPolyCE_ofReal, hroot, Complex.ofReal_zero])
    hG_deriv_ne
    (fun ζ h1 h2 hne h0 ↦ by
      have hq := huniq ζ h1 h2 h0; rw [← hIs₀] at hq
      exact hne (mul_left_cancel₀ Complex.I_ne_zero hq))
    (fun ζ h1 h2 hre ↦ by
      rw [norm_inv]; exact (inv_anti₀ (by positivity) (hlarge ζ h1 h2 hre)).trans
        (by rw [inv_div]; exact div_le_div_of_nonneg_right h4_le (by positivity)))
    hbd_min hbd_max
  have hres_eq : 2 * (Real.pi : ℂ) * Complex.I *
      (Complex.exp (Complex.I * s₀ * (t : ℂ)) / deriv (greenDenom c d r₁) s₀) =
      ((-2 * Real.pi * d_val⁻¹ * Real.exp (η * t) : ℝ) : ℂ) := by
    rw [hG_deriv, show Complex.I * s₀ * (t : ℂ) = (Complex.I * s₀) * (t : ℂ) by ring, hIs₀,
      ← Complex.ofReal_mul, ← Complex.ofReal_exp]
    push_cast; field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hd_ne]
  have hsub := congrArg (fun z : ℂ ↦ (2 * Real.pi)⁻¹ * z.re) hshift
  simp only [Complex.sub_re, hres_eq, Complex.ofReal_re] at hsub
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have h2pi_res : (2 * Real.pi)⁻¹ * (-2 * Real.pi * d_val⁻¹ * Real.exp (η * t)) =
      -(d_val⁻¹ * Real.exp (η * t)) := by field_simp [hpi]
  have hker_eq : greenKernel c d r₁ t = |d_val|⁻¹ * Real.exp (η * t) +
      (2 * Real.pi)⁻¹ * (∫ ξ : ℝ,
        Complex.exp (Complex.I * ((ξ : ℂ) + (y_other : ℂ) * Complex.I) * (t : ℂ)) /
          greenDenom c d r₁ ((ξ : ℂ) + (y_other : ℂ) * Complex.I)).re := by
    have hbot0 : (∫ ξ : ℝ, Complex.exp (Complex.I * ((ξ : ℂ) + (0 : ℂ) * Complex.I) * (t : ℂ)) /
        greenDenom c d r₁ ((ξ : ℂ) + (0 : ℂ) * Complex.I)) =
        ∫ ξ : ℝ, greenIntegrand c d r₁ t ξ := by simp [greenIntegrand_apply]
    rw [greenKernel_apply]
    rcases hy_sign with ⟨hy_pos, hd_neg⟩ | ⟨hy_neg, hd_pos⟩
    · rw [min_eq_left hy_pos.le, max_eq_right hy_pos.le, Complex.ofReal_zero, hbot0] at hsub
      rw [abs_of_neg hd_neg, inv_neg]; linarith
    · rw [min_eq_right hy_neg.le, max_eq_left hy_neg.le, Complex.ofReal_zero, hbot0] at hsub
      rw [abs_of_pos hd_pos]; linarith
  have hd_le : |d_val| ≤ D_max := by
    have h1 := deriv_charPolyCE_ofReal_abs_le (c := c) (d := d) hr₁_nn hr₁_le hη_abs
    rwa [hderiv_val, Complex.norm_real, Real.norm_eq_abs] at h1
  have hres_low : D_max⁻¹ * Real.exp (η * t) ≤ |d_val|⁻¹ * Real.exp (η * t) :=
    mul_le_mul_of_nonneg_right (inv_anti₀ (abs_pos.mpr hd_ne) hd_le) (Real.exp_pos _).le
  have hcont_y : Continuous (fun ξ : ℝ ↦
      (greenDenom c d r₁ ((ξ : ℂ) + (y_other : ℂ) * Complex.I))⁻¹) :=
    ((continuous_greenDenom c d r₁).comp
      (Complex.continuous_ofReal.add continuous_const)).inv₀ hne_y
  have hrem := fourier_line_norm_le (G := fun w ↦ (greenDenom c d r₁ w)⁻¹) (y := y_other) (t := t)
    hcont_y hbd_y
  simp only [← div_eq_mul_inv] at hrem
  linarith [abs_le.mp hrem |>.1]

private lemma exp_tail_lt_of_bound {C_line c_res η σ δ T t : ℝ} (hC : 0 ≤ C_line)
    (hT : (C_line / 2) * Real.exp (-δ * T) < c_res) (hgap : σ * t ≤ η * t - δ * T) :
    (C_line / 2) * Real.exp (σ * t) < c_res * Real.exp (η * t) := by
  have hexp_gap : Real.exp (σ * t) ≤ Real.exp (η * t) * Real.exp (-δ * T) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  calc (C_line / 2) * Real.exp (σ * t)
      ≤ ((C_line / 2) * Real.exp (-δ * T)) * Real.exp (η * t) := by
        have := mul_le_mul_of_nonneg_left hexp_gap (by positivity : 0 ≤ C_line / 2); linarith
    _ < c_res * Real.exp (η * t) := mul_lt_mul_of_pos_right hT (Real.exp_pos _)

/-- Global strict positivity `0 < greenKernel c d r₁ t` for `0 < c`, `0 < d`, and small `r₁ ≥ 0`.
-/
theorem greenKernel_pos (c d : ℝ) (hc : 0 < c) (hd : 0 < d) :
    ∃ R₀ > 0, ∀ r₁ ∈ Ico 0 R₀, ∀ t : ℝ, 0 < greenKernel c d r₁ t := by
  set lam1 := quadRootMinus c d
  set lam2 := quadRootPlus c d
  set σL := 3 * lam1 / 2
  set σR := 3 * lam2 / 2
  have hlam1_neg : lam1 < 0 := quadRootMinus_neg (c := c) hd
  have hlam2_pos : 0 < lam2 := quadRootPlus_pos (c := c) hd
  have hσR_pos : 0 < σR := by dsimp [σR]; linarith
  obtain ⟨R_ce, hR_ce, _, _, _, _, hroots⟩ := ce_strip_roots c d hc hd
  obtain ⟨R_real, hR_real, hne_real⟩ := greenDenom_real_ne_zero c d hd
  set R₁ : ℝ := min (min (R_ce / 2) (R_real / 2)) 1
  have hR₁_pos : 0 < R₁ := lt_min (lt_min (half_pos hR_ce) (half_pos hR_real)) zero_lt_one
  have hIcc_ce : ∀ r₁ ∈ Icc 0 R₁, r₁ ∈ Ico 0 R_ce := fun r₁ hr₁ ↦
    ⟨hr₁.1, hr₁.2.trans_lt (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _))
      (half_lt_self hR_ce))⟩
  have hIcc_real : ∀ r₁ ∈ Icc 0 R₁, ∀ ξ : ℝ, greenDenom c d r₁ (ξ : ℂ) ≠ 0 :=
    fun r₁ hr₁ ξ ↦ hne_real r₁ ⟨hr₁.1, hr₁.2.trans_lt
      (lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hR_real))⟩ ξ
  have hIcc_top_ne : ∀ r₁ ∈ Icc 0 R₁, ∀ ζ : ℂ, -σL ≤ ζ.im → ζ.im ≤ -σL →
      greenDenom c d r₁ ζ ≠ 0 := by
    intro r₁ hr₁ ζ h1 h2 h0
    have him : ζ.im = -σL := le_antisymm h2 h1
    rw [greenDenom_eq_zero_iff] at h0
    have hre : (Complex.I * ζ).re = σL := by simp [Complex.mul_re, him]
    dsimp [σL, lam1] at hre
    have huniq := (hroots r₁ (hIcc_ce r₁ hr₁)).2.2.2.2.1 (Complex.I * ζ)
      (by linarith) (by linarith) h0
    have hre2 : (Complex.I * ζ).re = eta1 c d r₁ := by rw [huniq]; simp
    linarith [(hroots r₁ (hIcc_ce r₁ hr₁)).2.2.1]
  have hIcc_bot_ne : ∀ r₁ ∈ Icc 0 R₁, ∀ ζ : ℂ, -σR ≤ ζ.im → ζ.im ≤ -σR →
      greenDenom c d r₁ ζ ≠ 0 := by
    intro r₁ hr₁ ζ h1 h2 h0
    have him : ζ.im = -σR := le_antisymm h2 h1
    rw [greenDenom_eq_zero_iff] at h0
    have hre : (Complex.I * ζ).re = σR := by simp [Complex.mul_re, him]
    dsimp [σR, lam2] at hre
    have huniq := (hroots r₁ (hIcc_ce r₁ hr₁)).2.2.2.2.2.2.2.2.1 (Complex.I * ζ)
      (by linarith) (by linarith) h0
    have hre2 : (Complex.I * ζ).re = eta1Pos c d r₁ := by rw [huniq]; simp
    linarith [(hroots r₁ (hIcc_ce r₁ hr₁)).2.2.2.2.2.2.2.1]
  obtain ⟨C₀, _, hC₀⟩ := greenDenom_band_lower_bound hR₁_pos.le (y₁ := 0) (y₂ := 0) le_rfl
    fun r₁ hr₁ ζ h1 h2 ↦ by
      have hζeq : ζ = (ζ.re : ℂ) := Complex.ext rfl (le_antisymm h2 h1)
      rw [hζeq]; exact hIcc_real r₁ hr₁ ζ.re
  obtain ⟨C_L, hCL_pos, hCL⟩ := greenDenom_band_lower_bound hR₁_pos.le
    (y₁ := -σL) (y₂ := -σL) le_rfl hIcc_top_ne
  obtain ⟨C_R, hCR_pos, hCR⟩ := greenDenom_band_lower_bound hR₁_pos.le
    (y₁ := -σR) (y₂ := -σR) le_rfl hIcc_bot_ne
  obtain ⟨X_L, hXL_ge, hlarge_L⟩ := greenDenom_large_re_lower (c := c) (d := d)
    hR₁_pos.le (show (0 : ℝ) ≤ -σL by dsimp [σL]; linarith)
  obtain ⟨X_R, hXR_ge, hlarge_R⟩ := greenDenom_large_re_lower (c := c) (d := d)
    hR₁_pos.le (show -σR ≤ (0 : ℝ) by dsimp [σR]; linarith)
  set C_max : ℝ := max 4 (max C₀ (max C_L C_R))
  have hCmax_pos : 0 < C_max := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  set M_x : ℝ := max (-σL) σR
  have hMx_pos : 0 < M_x := lt_of_lt_of_le hσR_pos (le_max_right _ _)
  set c_res : ℝ := (2 * M_x + (|c| + (|c| * M_x + |d|)) * Real.exp M_x)⁻¹
  have hcres_pos : 0 < c_res := inv_pos.mpr (by positivity)
  set δL : ℝ := (-lam1) / 2
  set δR : ℝ := lam2 / 4
  have hδL_pos : 0 < δL := by dsimp [δL]; linarith
  have hδR_pos : 0 < δR := by dsimp [δR]; linarith
  obtain ⟨T₁, hT₁_pos, hT₁_bd⟩ := exists_exp_lt_of_pos (M := C_L / 2) hδL_pos hcres_pos
  obtain ⟨T₂, hT₂_pos, hT₂_bd⟩ := exists_exp_lt_of_pos (M := C_R / 2) hδR_pos hcres_pos
  set T_star : ℝ := max T₁ T₂
  obtain ⟨t_min, _, ht_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, by linarith [hT₁_pos, le_max_left T₁ T₂], by linarith [hT₁_pos, le_max_left T₁ T₂]⟩ :
      (Icc (-T_star) T_star).Nonempty)
    (greenZeroKernel_continuous c d).continuousOn
  set m₀ : ℝ := greenZeroKernel c d t_min
  have hm₀_pos : 0 < m₀ := greenZeroKernel_pos c d hd t_min
  obtain ⟨R₂, hR₂_pos, C_u, hCu_pos, hdiff_u⟩ := greenKernel_uniform_abs_sub_greenZero c d hd
  set R₀ : ℝ := min R₁ (min R₂ (m₀ / (2 * C_u)))
  refine ⟨R₀, lt_min hR₁_pos (lt_min hR₂_pos (div_pos hm₀_pos (by positivity))), fun r₁ hr₁ t ↦ ?_⟩
  have hr₁_1 : r₁ ∈ Icc 0 R₁ := ⟨hr₁.1, hr₁.2.le.trans (min_le_left _ _)⟩
  have hr₁_2 : r₁ ∈ Ico 0 R₂ :=
    ⟨hr₁.1, lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans (min_le_left _ _))⟩
  have hr₁_ce : r₁ ∈ Ico 0 R_ce := hIcc_ce r₁ hr₁_1
  have hr := hroots r₁ hr₁_ce
  have hC₀_bd : ∀ ξ : ℝ, ‖(greenDenom c d r₁ (ξ : ℂ))⁻¹‖ ≤ C_max / (1 + ξ ^ 2) := fun ξ ↦ by
    have h1 := hC₀ r₁ hr₁_1 (ξ : ℂ) (by simp) (by simp)
    simp only [Complex.ofReal_re] at h1
    exact h1.trans (div_le_div_of_nonneg_right
      (le_trans (le_max_left _ _) (le_max_right _ _)) (by positivity))
  rcases le_total T_star t with ht_right | ht_le_right
  · have hy_pos : 0 < -σL := by dsimp [σL]; linarith
    have hη_abs : |eta1 c d r₁| ≤ M_x := by
      have hle_max : -σL ≤ M_x := le_max_left (-σL) σR
      dsimp [σL, lam1] at hle_max
      rw [abs_le]
      exact ⟨by linarith [hr.2.2.1, hle_max], by linarith [hr.2.1, hlam1_neg, hMx_pos]⟩
    have hlow := greenKernel_pole_lower (c := c) (d := d) (r₁ := r₁) (η := eta1 c d r₁)
      (d_val := (deriv (charPolyCE c d r₁) (eta1 c d r₁ : ℂ)).re) (y_other := -σL)
      (X₀ := X_L) (C_max := C_max) (C_line := C_L) (M_x := M_x) (t := t)
      hr₁.1 (hr₁_1.2.trans (min_le_right _ _)) hXL_ge hCmax_pos hη_abs
      (Or.inl ⟨hy_pos, hr.2.2.2.2.2.2.2.2.2.1⟩)
      ⟨by rw [min_eq_left hy_pos.le]; linarith [hr.2.1],
        by rw [max_eq_right hy_pos.le]; dsimp [σL, lam1]; linarith [hr.2.2.1]⟩
      hr.1 (Complex.ext rfl hr.2.2.2.2.2.2.2.2.2.2.1)
      (fun ζ h1 h2 h0 ↦ by
        rw [greenDenom_eq_zero_iff] at h0
        rw [min_eq_left hy_pos.le] at h1; rw [max_eq_right hy_pos.le] at h2
        dsimp [σL, lam1] at h2
        exact hr.2.2.2.2.1 (Complex.I * ζ)
          (by simp [Complex.mul_re]; linarith) (by simp [Complex.mul_re]; linarith) h0)
      (fun ζ h1 h2 hre ↦ hlarge_L r₁ hr₁_1 ζ (by rw [min_eq_left hy_pos.le] at h1; exact h1)
        (by rw [max_eq_right hy_pos.le] at h2; exact h2) hre)
      hC₀_bd (fun ξ ↦ by
        have h := hCL r₁ hr₁_1 ((ξ : ℂ) + ((-σL : ℝ) : ℂ) * Complex.I) (by simp) (by simp)
        simpa using h)
      (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
      (le_max_left _ _) (fun ξ ↦ hIcc_top_ne r₁ hr₁_1 _ (by simp) (by simp))
    have ht_nn : 0 ≤ t := hT₁_pos.le.trans ((le_max_left T₁ T₂).trans ht_right)
    have hgap : σL * t ≤ eta1 c d r₁ * t - δL * T₁ := by
      have h1 : σL ≤ eta1 c d r₁ - δL := by dsimp [σL, δL]; linarith [hr.2.2.2.1]
      have h2 : δL * T₁ ≤ δL * t :=
        mul_le_mul_of_nonneg_left ((le_max_left T₁ T₂).trans ht_right) hδL_pos.le
      nlinarith
    have hrem := exp_tail_lt_of_bound hCL_pos.le hT₁_bd hgap
    rw [neg_neg] at hlow; linarith
  · rcases le_total t (-T_star) with ht_left | ht_ge_left
    · have hy_neg : -σR < 0 := by linarith
      have hη_abs : |eta1Pos c d r₁| ≤ M_x := by
        have hle_max : σR ≤ M_x := le_max_right (-σL) σR
        dsimp [σR, lam2] at hle_max
        rw [abs_le]
        exact ⟨by linarith [hr.2.2.2.2.2.2.1, hlam2_pos, hMx_pos],
          by linarith [hr.2.2.2.2.2.2.2.1, hle_max]⟩
      have hlow := greenKernel_pole_lower (c := c) (d := d) (r₁ := r₁) (η := eta1Pos c d r₁)
        (d_val := (deriv (charPolyCE c d r₁) (eta1Pos c d r₁ : ℂ)).re) (y_other := -σR)
        (X₀ := X_R) (C_max := C_max) (C_line := C_R) (M_x := M_x) (t := t)
        hr₁.1 (hr₁_1.2.trans (min_le_right _ _)) hXR_ge hCmax_pos hη_abs
        (Or.inr ⟨hy_neg, hr.2.2.2.2.2.2.2.2.2.2.2.1⟩)
        ⟨by rw [min_eq_right hy_neg.le]; dsimp [σR, lam2]; linarith [hr.2.2.2.2.2.2.2.1],
          by rw [max_eq_left hy_neg.le]; linarith [hr.2.2.2.2.2.2.1, hlam2_pos]⟩
        hr.2.2.2.2.2.1 (Complex.ext rfl hr.2.2.2.2.2.2.2.2.2.2.2.2)
        (fun ζ h1 h2 h0 ↦ by
          rw [greenDenom_eq_zero_iff] at h0
          rw [min_eq_right hy_neg.le] at h1; rw [max_eq_left hy_neg.le] at h2
          dsimp [σR, lam2] at h1
          exact hr.2.2.2.2.2.2.2.2.1 (Complex.I * ζ)
            (by simp [Complex.mul_re]; linarith) (by simp [Complex.mul_re]; linarith) h0)
        (fun ζ h1 h2 hre ↦ hlarge_R r₁ hr₁_1 ζ (by rw [min_eq_right hy_neg.le] at h1; exact h1)
          (by rw [max_eq_left hy_neg.le] at h2; exact h2) hre)
        hC₀_bd (fun ξ ↦ by
          have h := hCR r₁ hr₁_1 ((ξ : ℂ) + ((-σR : ℝ) : ℂ) * Complex.I) (by simp) (by simp)
          simpa using h)
        (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _))
        (le_max_left _ _) (fun ξ ↦ hIcc_bot_ne r₁ hr₁_1 _ (by simp) (by simp))
      have hη₂_le := eta1Pos_le_five_quarters hd (fun r hrr ↦
        let h := hroots r hrr; ⟨h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩) hr₁_ce
      have hgap : σR * t ≤ eta1Pos c d r₁ * t - δR * T₂ := by
        have h1 : δR ≤ σR - eta1Pos c d r₁ := by dsimp [σR, δR]; linarith
        have h2 : T₂ ≤ -t := by linarith [le_max_right T₁ T₂]
        nlinarith [mul_le_mul h1 h2 hT₂_pos.le (by linarith)]
      have hrem := exp_tail_lt_of_bound hCR_pos.le hT₂_bd hgap
      rw [neg_neg] at hlow; linarith
    · have hm_le : m₀ ≤ greenZeroKernel c d t := ht_min ⟨ht_ge_left, ht_le_right⟩
      have herr := hdiff_u r₁ hr₁_2 t
      have hCu_lt : C_u * r₁ < m₀ / 2 := by
        have hr₁_lt := lt_of_lt_of_le hr₁.2 ((min_le_right _ _).trans (min_le_right _ _))
        calc C_u * r₁ < C_u * (m₀ / (2 * C_u)) := mul_lt_mul_of_pos_left hr₁_lt hCu_pos
          _ = m₀ / 2 := by field_simp [hCu_pos.ne']
      linarith [abs_le.mp herr |>.1]

end

end Papers.arxiv_2304_04847
