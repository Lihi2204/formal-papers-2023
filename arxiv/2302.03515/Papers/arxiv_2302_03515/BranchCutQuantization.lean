module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. V. Sukumar, "Comment on WKB series of
   all orders", arXiv:2302.03515 (v1), https://arxiv.org/abs/2302.03515. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.ContourCycle
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Complex.Basic
public import TauCeti.Analysis.Contour.Cycle.Basic
public import Papers.arxiv_2302_03515.BranchCutSqrt
public import Papers.arxiv_2302_03515.WkbRecursion
public import Papers.arxiv_2302_03515.LowOrderQuantization

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.MetricSpace.Thickening
import TauCeti.Analysis.Contour.Cycle.HomologyCauchy
import TauCeti.Analysis.Contour.Cycle.Winding

/-!
# Order-0 Branch-Cut Contour Integral and Leading WKB Quantization Rule

This module formalizes the order-`0` branch-cut contour integral (`main.tex:57`) and the
leading-order WKB quantization rule (`main.tex:65`) from Section 1 of C. V. Sukumar,
*Comment on WKB series of all orders*, building on the single-valued branch-cut square root
construction in `Papers.«arxiv-2302.03515».BranchCutSqrt`.

## Main declarations

- `n0_branchCut_integral`, `n0_branchCut_integral_wkbT`, `n0_branchCut_potential_integral`,
  `n0_branchCut_integral_exists`, `n0_branchCut_potential_integral_exists`:
  order-`0` contour integral `(1 / (2i)) ∮ S₀ dz = ∫_{x₁}^{x₂} √(-Q(x)) dx` (`main.tex:57`),
  both for a given branch-cut contour `(S₀, C)` and existentially constructing `(V₀, S₀, C)`.
- `leading_wkb_quantization_identity`, `leading_wkb_quantization_iff`,
  `leading_wkb_quantization_rule`, `leading_wkb_quantization_rule_potential`,
  `leading_wkb_quantization_rule_exists`, `leading_wkb_quantization_rule_potential_exists`:
  leading-order WKB quantization identity, `↔` equivalence, and existential neighborhood
  quantization rule `∫_{x₁}^{x₂} √(E - V(x)) dx = (K + 1/2) π` (`main.tex:65`).

All declarations are proved under standard Lean axioms.

Source correspondence: `arXiv:2302.03515v1`, Section 1, lines 55--58 and 63--66.
Formalization notes: None in this module (uses the scaled `n = 1` integral from
`LowOrderQuantization.lean`).
-/

public section

noncomputable section

namespace Papers.arxiv_2302_03515

open Complex Filter MeasureTheory Metric Set Topology TauCeti.Contour
open scoped Interval

section BranchJumpAndIntegral

/-- Order-`0` WKB branch-cut contour integral (`main.tex:57`):
`(1 / (2i)) ∮_C S₀(z) dz = ∫_{x₁}^{x₂} √(-Q(x)) dx`. -/
theorem n0_branchCut_integral (Q S₀ : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1) :
    (1 / (2 * Complex.I)) * Cycle.integral S₀ C =
      ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
  have hx₁U : (x₁ : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₁, le_rfl, hx₁₂.le⟩)
  have hx₂U : (x₂ : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₂, hx₁₂.le, le_rfl⟩)
  obtain ⟨R, hR_an, hQ_fac, hR_ne⟩ := factor_analytic_two_zeros Q U (x₁ : ℂ) (x₂ : ℂ)
    (ofReal_injective.ne hx₁₂.ne) hU hx₁U hx₂U hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂
  have hR_Icc := real_parts_of_factor_analytic hx₁₂ hcut hR_an hQ_fac hR_ne hQ_real hQ_neg
  let V₀ : Set ℂ := U ∩ R ⁻¹' slitPlane
  have hV₀_open : IsOpen V₀ := hR_an.continuousOn.isOpen_inter_preimage hU isOpen_slitPlane
  have hcut_V₀ : wkbBranchCut x₁ x₂ ⊆ V₀ := by
    intro z hz
    rw [mem_wkbBranchCut_iff] at hz
    have hzx : z = (z.re : ℂ) := Complex.ext rfl hz.1
    refine ⟨hcut (mem_wkbBranchCut_iff.mpr hz), ?_⟩
    rw [mem_preimage, hzx, mem_slitPlane_iff]
    exact Or.inl (hR_Icc z.re ⟨hz.2.1, hz.2.2⟩).2
  obtain ⟨δ₁, hδ₁, hthick⟩ :=
    (isCompact_wkbBranchCut x₁ x₂).exists_thickening_subset_open hV₀_open hcut_V₀
  let η : ℝ := δ₁ / 5
  let δ₀ : ℝ := δ₁ / 5
  have hη : 0 < η := by positivity
  have hδ₀ : 0 < δ₀ := by positivity
  let z₀' : ℂ := ⟨x₁ - 2 * η, -2 * δ₀⟩
  let w₀' : ℂ := ⟨x₂ + 2 * η, 2 * δ₀⟩
  have hrect_V₀ : Complex.Rectangle z₀' w₀' ⊆ V₀ := by
    intro z hz
    rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀', w₀']; linarith),
      uIcc_of_le (by dsimp [z₀', w₀']; linarith)] at hz
    dsimp only [z₀', w₀'] at hz
    let p_re : ℝ := max x₁ (min x₂ z.re)
    have hp_cut : (p_re : ℂ) ∈ wkbBranchCut x₁ x₂ := by
      rw [mem_wkbBranchCut_iff]
      exact ⟨ofReal_im p_re, le_max_left _ _, max_le hx₁₂.le (min_le_left _ _)⟩
    have hre_dist : |z.re - p_re| ≤ 2 * η := by
      dsimp only [p_re]
      rcases le_total z.re x₁ with h1 | h1
      · rw [min_eq_right (le_trans h1 hx₁₂.le), max_eq_left h1, abs_of_nonpos (sub_nonpos.mpr h1)]
        linarith [hz.1.1]
      · rcases le_total z.re x₂ with h2 | h2
        · rw [min_eq_right h2, max_eq_right h1, sub_self, abs_zero]
          linarith
        · rw [min_eq_left h2, max_eq_right hx₁₂.le, abs_of_nonneg (sub_nonneg.mpr h2)]
          linarith [hz.1.2]
    have him_dist : |z.im| ≤ 2 * δ₀ := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
    have hdist : dist z (p_re : ℂ) < δ₁ := by
      rw [Complex.dist_eq]
      calc ‖z - (p_re : ℂ)‖
        _ ≤ |z.re - p_re| + |z.im| := by
          simpa [Complex.sub_re, Complex.sub_im] using Complex.norm_le_abs_re_add_abs_im (z - p_re)
        _ ≤ 2 * η + 2 * δ₀ := add_le_add hre_dist him_dist
        _ < δ₁ := by dsimp [η, δ₀]; linarith
    exact hthick (Metric.mem_thickening_iff.mpr ⟨(p_re : ℂ), hp_cut, hdist⟩)
  have hrect_U : Complex.Rectangle z₀' w₀' ⊆ U := hrect_V₀.trans inter_subset_left
  have hopen_rect_V₀ : Complex.openRectangle z₀' w₀' ⊆ V₀ :=
    subset_closure.trans
      (Complex.closure_openRectangle (by dsimp [z₀', w₀']; linarith)
        (by dsimp [z₀', w₀']; linarith)).subset |>.trans hrect_V₀
  have hopen_rect_U : Complex.openRectangle z₀' w₀' ⊆ U :=
    hopen_rect_V₀.trans inter_subset_left
  have hRim_right : ∀ x ∈ Set.Ioo x₂ w₀'.re, (R (x : ℂ)).im = 0 := by
    intro x hx
    have hx_rect : (x : ℂ) ∈ Complex.openRectangle z₀' w₀' := by
      rw [Complex.mem_openRectangle_iff, ofReal_re, ofReal_im]
      dsimp only [z₀', w₀'] at hx ⊢
      exact ⟨⟨by linarith [hx.1], hx.2⟩, by linarith, by linarith⟩
    have hxU : (x : ℂ) ∈ U := hopen_rect_U hx_rect
    have hQ_eq : Q (x : ℂ) = (((x - x₁) * (x - x₂) : ℝ) : ℂ) * R (x : ℂ) := by
      rw [hQ_fac]
      push_cast
      rfl
    have him0 : (Q (x : ℂ)).im = 0 := hQ_real x hxU
    rw [hQ_eq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] at him0
    have hprod_pos : 0 < (x - x₁) * (x - x₂) := mul_pos (by linarith [hx.1]) (by linarith [hx.1])
    exact (mul_eq_zero.mp him0).resolve_left hprod_pos.ne'
  have hS₀_branch :
      ∀ z ∈ Complex.openRectangle z₀' w₀' \ wkbBranchCut x₁ x₂,
        S₀ z = -wkbBranchSqrt R x₁ x₂ z := by
    refine eq_neg_wkbBranchSqrt_on_openRectangle (z₀ := z₀') (w₀ := w₀')
      (by dsimp [z₀']; linarith) hx₁₂ (by dsimp [w₀']; linarith)
      (by dsimp [z₀']; linarith) (by dsimp [w₀']; linarith) R Q S₀
      (hR_an.continuousOn.mono hopen_rect_U)
      (fun z hz ↦ (hopen_rect_V₀ hz).2)
      (fun z _ ↦ hQ_fac z) hRim_right
      (hS₀_diff.continuousOn.mono fun z hz ↦ ⟨hopen_rect_U hz.1, hz.2⟩)
      (fun z hz ↦ hS₀_sq z ⟨hopen_rect_U hz.1, hz.2⟩) hS₀_neg
  let z₀ : ℂ := ⟨x₁ - η, -δ₀⟩
  let w₀ : ℂ := ⟨x₂ + η, δ₀⟩
  have hz₀w₀_sub : Complex.Rectangle z₀ w₀ ⊆ Complex.openRectangle z₀' w₀' := by
    intro z hz
    rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
      uIcc_of_le (by dsimp [z₀, w₀]; linarith)] at hz
    rw [Complex.mem_openRectangle_iff]
    dsimp only [z₀, w₀, z₀', w₀'] at hz ⊢
    exact ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩,
      by linarith [hz.2.1], by linarith [hz.2.2]⟩
  have hQ_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ z ∈ Complex.Rectangle z₀ w₀, ‖Q z‖ ≤ M := by
    have hcomp : IsCompact (Complex.Rectangle z₀ w₀) := isCompact_uIcc.reProdIm isCompact_uIcc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn
      (hQ_an.continuousOn.mono (hz₀w₀_sub.trans hopen_rect_U))
    exact ⟨max M 0, le_max_right _ _, fun z hz ↦ le_trans (hM z hz) (le_max_left _ _)⟩
  obtain ⟨M, hM_nonneg, hM_bound⟩ := hQ_bdd
  have hS₀_bound : ∀ z ∈ Complex.Rectangle z₀ w₀ \ wkbBranchCut x₁ x₂,
      ‖S₀ z‖ ≤ Real.sqrt M := fun z hz ↦ by
    have hzU : z ∈ U \ wkbBranchCut x₁ x₂ := ⟨hopen_rect_U (hz₀w₀_sub hz.1), hz.2⟩
    have hsq : ‖S₀ z‖ ^ 2 ≤ M := by
      rw [← norm_pow, hS₀_sq z hzU]
      exact hM_bound z hz.1
    exact Real.le_sqrt_of_sq_le hsq
  have hC_disj : Disjoint C.trace (wkbBranchCut x₁ x₂) :=
    disjoint_left.mpr fun z hzC ↦ (Cycle.isIn_iff.mp hCU hzC).2
  have hC_wind : ∀ z ∈ wkbBranchCut x₁ x₂, C.windingNumber z = 1 :=
    windingNumber_eq_one_on_wkbBranchCut hx₁₂.le hC_disj hw₁
  have hrect_eq_C : ∀ δ ∈ Set.Ioo 0 δ₀,
      Cycle.integral S₀ C =
        Cycle.integral S₀ (Complex.rectCycle ⟨x₁ - η, -δ⟩ ⟨x₂ + η, δ⟩) := by
    intro δ hδ
    let z_δ : ℂ := ⟨x₁ - η, -δ⟩
    let w_δ : ℂ := ⟨x₂ + η, δ⟩
    have hre_lt : z_δ.re < w_δ.re := by dsimp [z_δ, w_δ]; linarith
    have him_lt : z_δ.im < w_δ.im := by dsimp [z_δ, w_δ]; linarith [hδ.1]
    have hdom := Complex.isDomainContour_rectCycle hre_lt him_lt
    have hcl_sub : closure (Complex.openRectangle z_δ w_δ) ⊆ Complex.Rectangle z₀ w₀ := by
      rw [Complex.closure_openRectangle hre_lt him_lt]
      intro z hz
      rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le hre_lt.le,
        uIcc_of_le him_lt.le] at hz
      rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
        uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
      dsimp only [z_δ, w_δ, z₀, w₀] at hz ⊢
      exact ⟨hz.1, by linarith [hz.2.1, hδ.2], by linarith [hz.2.2, hδ.2]⟩
    have hcut_in : wkbBranchCut x₁ x₂ ⊆ Complex.openRectangle z_δ w_δ := by
      intro z hz
      rw [mem_wkbBranchCut_iff] at hz
      rw [Complex.mem_openRectangle_iff]
      dsimp only [z_δ, w_δ]
      exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
        by linarith [hz.1, hδ.1], by linarith [hz.1, hδ.1]⟩
    have hD_in : (Complex.rectCycle z_δ w_δ).IsIn (U \ wkbBranchCut x₁ x₂) := by
      rw [Cycle.isIn_iff]
      intro z hz
      exact ⟨hopen_rect_U (hz₀w₀_sub (hcl_sub (hdom.trace_subset_closure hz))),
        fun hzc ↦ hdom.not_mem_trace_of_mem (hcut_in hzc) hz⟩
    have hD_null : (Complex.rectCycle z_δ w_δ).IsNullHomologous U :=
      hdom.isNullHomologous_of_closure_subset ((hcl_sub.trans hz₀w₀_sub).trans hopen_rect_U)
    have hwind : ∀ z ∈ wkbBranchCut x₁ x₂,
        C.windingNumber z = (Complex.rectCycle z_δ w_δ).windingNumber z := fun z hz ↦ by
      rw [hC_wind z hz, hdom.windingNumber_eq_one z (hcut_in hz)]
    exact Cycle.integral_eq_of_windingNumber_eq hU (isClosed_wkbBranchCut x₁ x₂) hS₀_diff hCU
      hD_in hnull hD_null hwind
  have hrect_expand : ∀ δ ∈ Set.Ioo 0 δ₀,
      Cycle.integral S₀ C =
        (∫ x : ℝ in (x₁ - η)..(x₂ + η),
            (S₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - S₀ ((x : ℂ) + (δ : ℂ) * I))) +
          I • (∫ y : ℝ in (-δ)..δ, S₀ (((x₂ + η : ℝ) : ℂ) + (y : ℂ) * I)) -
          I • (∫ y : ℝ in (-δ)..δ, S₀ (((x₁ - η : ℝ) : ℂ) + (y : ℂ) * I)) := by
    intro δ hδ
    let z_δ : ℂ := ⟨x₁ - η, -δ⟩
    let w_δ : ℂ := ⟨x₂ + η, δ⟩
    have hre_lt : z_δ.re < w_δ.re := by dsimp [z_δ, w_δ]; linarith
    have him_lt : z_δ.im < w_δ.im := by dsimp [z_δ, w_δ]; linarith [hδ.1]
    have hdom := Complex.isDomainContour_rectCycle hre_lt him_lt
    have hcl_sub : Complex.Rectangle z_δ w_δ ⊆ Complex.Rectangle z₀ w₀ := by
      intro z hz
      rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le hre_lt.le,
        uIcc_of_le him_lt.le] at hz
      rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
        uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
      dsimp only [z_δ, w_δ, z₀, w₀] at hz ⊢
      exact ⟨hz.1, by linarith [hz.2.1, hδ.2], by linarith [hz.2.2, hδ.2]⟩
    have hcut_in : wkbBranchCut x₁ x₂ ⊆ Complex.openRectangle z_δ w_δ := by
      intro z hz
      rw [mem_wkbBranchCut_iff] at hz
      rw [Complex.mem_openRectangle_iff]
      dsimp only [z_δ, w_δ]
      exact ⟨⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩,
        by linarith [hz.1, hδ.1], by linarith [hz.1, hδ.1]⟩
    have hfr_in : frontier (Complex.Rectangle z_δ w_δ) ⊆ U \ wkbBranchCut x₁ x₂ := by
      intro z hz
      rw [← Complex.trace_rectCycle] at hz
      have hz_rect : z ∈ Complex.Rectangle z_δ w_δ := by
        rw [← Complex.closure_openRectangle hre_lt him_lt]
        exact hdom.trace_subset_closure hz
      exact ⟨hopen_rect_U (hz₀w₀_sub (hcl_sub hz_rect)),
        fun hzc ↦ hdom.not_mem_trace_of_mem (hcut_in hzc) hz⟩
    have hcont_fr : ContinuousOn S₀ (frontier (Complex.Rectangle z_δ w_δ)) :=
      hS₀_diff.continuousOn.mono hfr_in
    have hexp := Complex.integral_rectCycle hcont_fr
    dsimp only [z_δ, w_δ] at hexp
    have hbot_int :
        IntervalIntegrable (fun x : ℝ ↦ S₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I)) volume
          (x₁ - η) (x₂ + η) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      refine hS₀_diff.continuousOn.comp
        (continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
      have hmem : (x : ℂ) + ((-δ : ℝ) : ℂ) * I ∈ Complex.Rectangle z₀ w₀ \ wkbBranchCut x₁ x₂ := by
        refine ⟨?_, ?_⟩
        · rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
            uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
          dsimp only [z₀, w₀]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨hx, by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩
        · rw [mem_wkbBranchCut_iff]
          intro h
          simp [hδ.1.ne'] at h
      exact ⟨hopen_rect_U (hz₀w₀_sub hmem.1), hmem.2⟩
    have htop_int :
        IntervalIntegrable (fun x : ℝ ↦ S₀ ((x : ℂ) + (δ : ℂ) * I)) volume
          (x₁ - η) (x₂ + η) := by
      refine ContinuousOn.intervalIntegrable ?_
      rw [uIcc_of_le (by linarith)]
      refine hS₀_diff.continuousOn.comp
        (continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
      have hmem : (x : ℂ) + (δ : ℂ) * I ∈ Complex.Rectangle z₀ w₀ \ wkbBranchCut x₁ x₂ := by
        refine ⟨?_, ?_⟩
        · rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
            uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
          dsimp only [z₀, w₀]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨hx, by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩
        · rw [mem_wkbBranchCut_iff]
          intro h
          simp [hδ.1.ne'] at h
      exact ⟨hopen_rect_U (hz₀w₀_sub hmem.1), hmem.2⟩
    rw [hrect_eq_C δ hδ, hexp, ← intervalIntegral.integral_sub hbot_int htop_int]
  have hright_tend :
      Filter.Tendsto
        (fun δ : ℝ ↦ I • ∫ y : ℝ in (-δ)..δ, S₀ (((x₂ + η : ℝ) : ℂ) + (y : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm :
        Filter.Tendsto
          (fun δ : ℝ ↦ ‖∫ y : ℝ in (-δ)..δ, S₀ (((x₂ + η : ℝ) : ℂ) + (y : ℂ) * I)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlim0 :
          Filter.Tendsto (fun δ : ℝ ↦ 2 * Real.sqrt M * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h :
            Filter.Tendsto (fun δ : ℝ ↦ 2 * Real.sqrt M * δ)
              (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt M * 0)) :=
          ((tendsto_const_nhds (x := 2 * Real.sqrt M)).mul
            (continuousAt_id (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
        rwa [mul_zero] at h
      refine squeeze_zero_norm' ?_ hlim0
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hle :
          ‖∫ y : ℝ in (-δ)..δ, S₀ (((x₂ + η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
            Real.sqrt M * |δ - -δ| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [uIoc_of_le (by linarith [hδ.1])] at hy
        refine hS₀_bound _ ⟨?_, ?_⟩
        · rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
            uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
          dsimp only [z₀, w₀]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨⟨by linarith, le_rfl⟩, by linarith [hy.1, hδ.2], by linarith [hy.2, hδ.2]⟩
        · rw [mem_wkbBranchCut_iff]
          intro h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at h
          linarith [h.2.2]
      refine hle.trans_eq ?_
      rw [show δ - -δ = 2 * δ by ring, abs_of_pos (by linarith [hδ.1])]
      ring
    have hci : Filter.Tendsto (fun _ : ℝ ↦ Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 Complex.I) :=
      tendsto_const_nhds
    simpa using hci.smul (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
  have hleft_tend :
      Filter.Tendsto
        (fun δ : ℝ ↦ I • ∫ y : ℝ in (-δ)..δ, S₀ (((x₁ - η : ℝ) : ℂ) + (y : ℂ) * I))
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hnorm :
        Filter.Tendsto
          (fun δ : ℝ ↦ ‖∫ y : ℝ in (-δ)..δ, S₀ (((x₁ - η : ℝ) : ℂ) + (y : ℂ) * I)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hlim0 :
          Filter.Tendsto (fun δ : ℝ ↦ 2 * Real.sqrt M * δ) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        have h :
            Filter.Tendsto (fun δ : ℝ ↦ 2 * Real.sqrt M * δ)
              (𝓝[>] (0 : ℝ)) (𝓝 (2 * Real.sqrt M * 0)) :=
          ((tendsto_const_nhds (x := 2 * Real.sqrt M)).mul
            (continuousAt_id (x := (0 : ℝ))).tendsto).mono_left nhdsWithin_le_nhds
        rwa [mul_zero] at h
      refine squeeze_zero_norm' ?_ hlim0
      filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hle :
          ‖∫ y : ℝ in (-δ)..δ, S₀ (((x₁ - η : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
            Real.sqrt M * |δ - -δ| := by
        refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy ↦ ?_
        rw [uIoc_of_le (by linarith [hδ.1])] at hy
        refine hS₀_bound _ ⟨?_, ?_⟩
        · rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
            uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
          dsimp only [z₀, w₀]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨⟨le_rfl, by linarith⟩, by linarith [hy.1, hδ.2], by linarith [hy.2, hδ.2]⟩
        · rw [mem_wkbBranchCut_iff]
          intro h
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero] at h
          linarith [h.2.1]
      refine hle.trans_eq ?_
      rw [show δ - -δ = 2 * δ by ring, abs_of_pos (by linarith [hδ.1])]
      ring
    have hci : Filter.Tendsto (fun _ : ℝ ↦ Complex.I) (𝓝[>] (0 : ℝ)) (𝓝 Complex.I) :=
      tendsto_const_nhds
    simpa using hci.smul (tendsto_zero_iff_norm_tendsto_zero.mpr hnorm)
  let F : ℝ → ℝ → ℂ := fun δ x ↦
    S₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I) - S₀ ((x : ℂ) + (δ : ℂ) * I)
  let F_lim : ℝ → ℂ := fun x ↦
    if x ∈ Set.Ioo x₁ x₂ then 2 * Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) else 0
  have hF_tend :
      Filter.Tendsto (fun δ : ℝ ↦ ∫ x : ℝ in (x₁ - η)..(x₂ + η), F δ x)
        (𝓝[>] (0 : ℝ)) (𝓝 (∫ x : ℝ in (x₁ - η)..(x₂ + η), F_lim x)) := by
    refine intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (fun _ ↦ 2 * Real.sqrt M) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      have hcont : ContinuousOn (F δ) (Set.Ioc (x₁ - η) (x₂ + η)) := by
        have hsub_u : Set.Ioc (x₁ - η) (x₂ + η) ⊆ Set.Icc (x₁ - η) (x₂ + η) := Ioc_subset_Icc_self
        refine ContinuousOn.sub ?_ ?_
        · refine hS₀_diff.continuousOn.comp
            (continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
          have hx' := hsub_u hx
          have hmem : (x : ℂ) + ((-δ : ℝ) : ℂ) * I ∈
              Complex.Rectangle z₀ w₀ \ wkbBranchCut x₁ x₂ := by
            refine ⟨?_, ?_⟩
            · rw [Complex.Rectangle, Complex.mem_reProdIm,
                uIcc_of_le (by dsimp [z₀, w₀]; linarith), uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
              dsimp only [z₀, w₀]
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
              exact ⟨hx', by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩
            · rw [mem_wkbBranchCut_iff]
              intro h
              simp [hδ.1.ne'] at h
          exact ⟨hopen_rect_U (hz₀w₀_sub hmem.1), hmem.2⟩
        · refine hS₀_diff.continuousOn.comp
            (continuous_ofReal.add continuous_const).continuousOn fun x hx ↦ ?_
          have hx' := hsub_u hx
          have hmem : (x : ℂ) + (δ : ℂ) * I ∈
              Complex.Rectangle z₀ w₀ \ wkbBranchCut x₁ x₂ := by
            refine ⟨?_, ?_⟩
            · rw [Complex.Rectangle, Complex.mem_reProdIm,
                uIcc_of_le (by dsimp [z₀, w₀]; linarith), uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
              dsimp only [z₀, w₀]
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
              exact ⟨hx', by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩
            · rw [mem_wkbBranchCut_iff]
              intro h
              simp [hδ.1.ne'] at h
          exact ⟨hopen_rect_U (hz₀w₀_sub hmem.1), hmem.2⟩
      rw [uIoc_of_le (by linarith)]
      exact hcont.aestronglyMeasurable measurableSet_Ioc
    · filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      rw [uIoc_of_le (by linarith)] at hx
      have hx' := Ioc_subset_Icc_self hx
      have hm1 : (x : ℂ) + ((-δ : ℝ) : ℂ) * I ∈
          Complex.Rectangle z₀ w₀ \ wkbBranchCut x₁ x₂ := by
        refine ⟨?_, ?_⟩
        · rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
            uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
          dsimp only [z₀, w₀]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨hx', by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩
        · rw [mem_wkbBranchCut_iff]; intro h; simp [hδ.1.ne'] at h
      have hm2 : (x : ℂ) + (δ : ℂ) * I ∈ Complex.Rectangle z₀ w₀ \ wkbBranchCut x₁ x₂ := by
        refine ⟨?_, ?_⟩
        · rw [Complex.Rectangle, Complex.mem_reProdIm, uIcc_of_le (by dsimp [z₀, w₀]; linarith),
            uIcc_of_le (by dsimp [z₀, w₀]; linarith)]
          dsimp only [z₀, w₀]
          simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero, add_im, mul_im, zero_add]
          exact ⟨hx', by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩
        · rw [mem_wkbBranchCut_iff]; intro h; simp [hδ.1.ne'] at h
      calc ‖F δ x‖
        _ ≤ ‖S₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I)‖ + ‖S₀ ((x : ℂ) + (δ : ℂ) * I)‖ := norm_sub_le _ _
        _ ≤ Real.sqrt M + Real.sqrt M := add_le_add (hS₀_bound _ hm1) (hS₀_bound _ hm2)
        _ = 2 * Real.sqrt M := by ring
    · have hne_ae : ∀ᵐ x ∂volume, x ≠ x₁ ∧ x ≠ x₂ := by
        have h1 : ∀ᵐ x ∂volume, x ≠ x₁ := ae_iff.mpr (by simp)
        have h2 : ∀ᵐ x ∂volume, x ≠ x₂ := ae_iff.mpr (by simp)
        exact h1.and h2
      filter_upwards [hne_ae] with x ⟨hne1, hne2⟩ hx
      rw [uIoc_of_le (by linarith)] at hx
      by_cases hx_in : x ∈ Set.Ioo x₁ x₂
      · simp only [F_lim, hx_in, ↓reduceIte]
        have hR_at : ContinuousAt R (x : ℂ) :=
          hR_an.continuousOn.continuousAt (hU.mem_nhds
            (hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x, hx_in.1.le, hx_in.2.le⟩)))
        have hR_x := hR_Icc x ⟨hx_in.1.le, hx_in.2.le⟩
        have ht_neg := tendsto_wkbBranchSqrt_side hx₁₂ hx_in hR_at hR_x.1 hR_x.2 (hQ_fac (x : ℂ))
          (Or.inr rfl)
        have ht_pos := tendsto_wkbBranchSqrt_side hx₁₂ hx_in hR_at hR_x.1 hR_x.2 (hQ_fac (x : ℂ))
          (Or.inl rfl)
        have hev_neg :
            (fun δ : ℝ ↦ S₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I)) =ᶠ[𝓝[>] (0 : ℝ)]
              fun δ : ℝ ↦ -wkbBranchSqrt R x₁ x₂ ((x : ℂ) + ((-1 * δ : ℝ) : ℂ) * I) := by
          filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
          have hmem : (x : ℂ) + ((-δ : ℝ) : ℂ) * I ∈
              Complex.openRectangle z₀' w₀' \ wkbBranchCut x₁ x₂ := by
            refine ⟨?_, ?_⟩
            · rw [Complex.mem_openRectangle_iff]
              dsimp only [z₀', w₀']
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
              exact ⟨⟨by linarith [hx_in.1], by linarith [hx_in.2]⟩,
                by linarith [hδ.2], by linarith [hδ.1, hδ.2]⟩
            · rw [mem_wkbBranchCut_iff]; intro h; simp [hδ.1.ne'] at h
          simpa [neg_one_mul] using hS₀_branch _ hmem
        have hev_pos :
            (fun δ : ℝ ↦ S₀ ((x : ℂ) + (δ : ℂ) * I)) =ᶠ[𝓝[>] (0 : ℝ)]
              fun δ : ℝ ↦ -wkbBranchSqrt R x₁ x₂ ((x : ℂ) + ((1 * δ : ℝ) : ℂ) * I) := by
          filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
          have hmem : (x : ℂ) + (δ : ℂ) * I ∈
              Complex.openRectangle z₀' w₀' \ wkbBranchCut x₁ x₂ := by
            refine ⟨?_, ?_⟩
            · rw [Complex.mem_openRectangle_iff]
              dsimp only [z₀', w₀']
              simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
                mul_one, sub_self, add_zero, add_im, mul_im, zero_add]
              exact ⟨⟨by linarith [hx_in.1], by linarith [hx_in.2]⟩,
                by linarith [hδ.1, hδ.2], by linarith [hδ.2]⟩
            · rw [mem_wkbBranchCut_iff]; intro h; simp [hδ.1.ne'] at h
          simpa [one_mul] using hS₀_branch _ hmem
        have hs_neg : Filter.Tendsto (fun δ : ℝ ↦ S₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I))
            (𝓝[>] (0 : ℝ))
            (𝓝 (Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ))) := by
          have hlim_neg :
              -(((-1 : ℝ) : ℂ) * Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ)) =
                Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [← hlim_neg]
          exact ht_neg.neg.congr' hev_neg.symm
        have hs_pos : Filter.Tendsto (fun δ : ℝ ↦ S₀ ((x : ℂ) + (δ : ℂ) * I))
            (𝓝[>] (0 : ℝ))
            (𝓝 (-Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ))) := by
          have hlim_pos :
              -(((1 : ℝ) : ℂ) * Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ)) =
                -Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
            push_cast
            ring
          rw [← hlim_pos]
          exact ht_pos.neg.congr' hev_pos.symm
        have hsub_lim :
            Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) -
                -Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) =
              2 * Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
          ring
        rw [← hsub_lim]
        exact hs_neg.sub hs_pos
      · simp only [F_lim, hx_in, ↓reduceIte]
        have hx_not_cut : (x : ℂ) ∉ wkbBranchCut x₁ x₂ := by
          rw [mem_wkbBranchCut_iff]
          intro ⟨_, h1, h2⟩
          exact hx_in ⟨lt_of_le_of_ne h1 hne1.symm, lt_of_le_of_ne h2 hne2⟩
        have hx_rect : (x : ℂ) ∈ Complex.openRectangle z₀' w₀' := by
          rw [Complex.mem_openRectangle_iff, ofReal_re, ofReal_im]
          dsimp only [z₀', w₀']
          exact ⟨⟨by linarith [hx.1], by linarith [hx.2]⟩, by linarith, by linarith⟩
        have hS₀_at : ContinuousAt S₀ (x : ℂ) :=
          hS₀_diff.continuousOn.continuousAt
            ((hU.sdiff (isClosed_wkbBranchCut x₁ x₂)).mem_nhds
              ⟨hopen_rect_U hx_rect, hx_not_cut⟩)
        have h1 : Filter.Tendsto (fun δ : ℝ ↦ S₀ ((x : ℂ) + ((-δ : ℝ) : ℂ) * I))
            (𝓝[>] (0 : ℝ)) (𝓝 (S₀ (x : ℂ))) := by
          have hc : Continuous (fun δ : ℝ ↦ (x : ℂ) + ((-δ : ℝ) : ℂ) * I) :=
            continuous_const.add ((continuous_ofReal.comp continuous_neg).mul continuous_const)
          exact hS₀_at.tendsto.comp
            (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        have h2 : Filter.Tendsto (fun δ : ℝ ↦ S₀ ((x : ℂ) + (δ : ℂ) * I))
            (𝓝[>] (0 : ℝ)) (𝓝 (S₀ (x : ℂ))) := by
          have hc : Continuous (fun δ : ℝ ↦ (x : ℂ) + (δ : ℂ) * I) :=
            continuous_const.add (continuous_ofReal.mul continuous_const)
          exact hS₀_at.tendsto.comp
            (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
        have hzero : S₀ (x : ℂ) - S₀ (x : ℂ) = 0 := sub_self _
        rw [← hzero]
        exact h1.sub h2
  have hlim_int :
      ∫ x : ℝ in (x₁ - η)..(x₂ + η), F_lim x =
        2 * Complex.I * ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
    have hF_lim_eq : F_lim = (Set.Ioo x₁ x₂).indicator
        (fun x ↦ 2 * Complex.I * ((Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ)) := by
      ext x
      simp [F_lim, Set.indicator_apply]
    rw [hF_lim_eq, intervalIntegral.integral_of_le (by linarith),
      setIntegral_indicator measurableSet_Ioo,
      inter_eq_self_of_subset_right (Ioo_subset_Ioc_self.trans (Ioc_subset_Ioc (by linarith)
        (by linarith))),
      setIntegral_congr_set Ioo_ae_eq_Ioc,
      ← intervalIntegral.integral_of_le hx₁₂.le,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal]
  have hconst_tend :
      Filter.Tendsto (fun _ : ℝ ↦ Cycle.integral S₀ C) (𝓝[>] (0 : ℝ))
        (𝓝 (2 * Complex.I * ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ))) := by
    have hsum := (hF_tend.add hright_tend).sub hleft_tend
    rw [add_zero, sub_zero, hlim_int] at hsum
    refine hsum.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hδ₀] with δ hδ
    exact (hrect_expand δ hδ).symm
  have hC_val : Cycle.integral S₀ C =
      2 * Complex.I * ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) :=
    tendsto_const_nhds_iff.mp hconst_tend
  rw [hC_val]
  have h2I : 2 * Complex.I ≠ 0 := mul_ne_zero two_ne_zero Complex.I_ne_zero
  field_simp

/-- Order-`0` WKB branch-cut contour integral expressed directly in terms of `wkbT S₀ 0`
(`main.tex:57`). -/
theorem n0_branchCut_integral_wkbT (Q S₀ : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1) :
    (1 / (2 * Complex.I)) * Cycle.integral (wkbT S₀ 0) C =
      ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
  have hcongr : Cycle.integral (wkbT S₀ 0) C = Cycle.integral S₀ C :=
    Cycle.integral_congr fun z _ ↦ wkbT_zero S₀ z
  rw [hcongr]
  exact n0_branchCut_integral Q S₀ U x₁ x₂ hx₁₂ hU hcut hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂ hQ_real
    hQ_neg hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁

private lemma potential_sub_props (V : ℂ → ℂ) (E : ℝ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hV_an : AnalyticOnNhd ℂ V U)
    (hV_zeros : ∀ z ∈ U, V z = (E : ℂ) → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : V (x₁ : ℂ) = (E : ℂ)) (hx₂ : V (x₂ : ℂ) = (E : ℂ))
    (hd₁ : deriv V (x₁ : ℂ) ≠ 0) (hd₂ : deriv V (x₂ : ℂ) ≠ 0)
    (hV_real : ∀ x : ℝ, (x : ℂ) ∈ U → (V (x : ℂ)).im = 0)
    (hV_lt : ∀ x ∈ Set.Ioo x₁ x₂, (V (x : ℂ)).re < E) :
    let Q : ℂ → ℂ := fun z ↦ V z - (E : ℂ)
    AnalyticOnNhd ℂ Q U ∧
      (∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ)) ∧
      Q (x₁ : ℂ) = 0 ∧ Q (x₂ : ℂ) = 0 ∧
      deriv Q (x₁ : ℂ) ≠ 0 ∧ deriv Q (x₂ : ℂ) ≠ 0 ∧
      (∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0) ∧
      (∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0) := by
  intro Q
  refine ⟨hV_an.sub analyticOnNhd_const, fun z hz hqz ↦ hV_zeros z hz (sub_eq_zero.mp hqz),
    sub_eq_zero.mpr hx₁, sub_eq_zero.mpr hx₂, ?_, ?_, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · simpa [Q, deriv_sub_const] using hd₁
  · simpa [Q, deriv_sub_const] using hd₂
  · simpa [Q] using hV_real x hx
  · simpa [Q] using sub_neg.mpr (hV_lt x hx)

/-- Order-`0` WKB branch-cut contour integral specialized to `Q(z) = V(z) - E` (`main.tex:57`). -/
theorem n0_branchCut_potential_integral (V S₀ : ℂ → ℂ) (E : ℝ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hV_an : AnalyticOnNhd ℂ V U)
    (hV_zeros : ∀ z ∈ U, V z = (E : ℂ) → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : V (x₁ : ℂ) = (E : ℂ)) (hx₂ : V (x₂ : ℂ) = (E : ℂ))
    (hd₁ : deriv V (x₁ : ℂ) ≠ 0) (hd₂ : deriv V (x₂ : ℂ) ≠ 0)
    (hV_real : ∀ x : ℝ, (x : ℂ) ∈ U → (V (x : ℂ)).im = 0)
    (hV_lt : ∀ x ∈ Set.Ioo x₁ x₂, (V (x : ℂ)).re < E)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = V z - (E : ℂ))
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1) :
    (1 / (2 * Complex.I)) * Cycle.integral S₀ C =
      ((∫ x in x₁..x₂, Real.sqrt (E - (V (x : ℂ)).re) : ℝ) : ℂ) := by
  obtain ⟨hQ_an, hQ_zeros, hx₁', hx₂', hdQ₁, hdQ₂, hQ_real, hQ_neg⟩ :=
    potential_sub_props V E U x₁ x₂ hV_an hV_zeros hx₁ hx₂ hd₁ hd₂ hV_real hV_lt
  have hint := n0_branchCut_integral (fun z ↦ V z - (E : ℂ)) S₀ U x₁ x₂ hx₁₂ hU hcut
    hQ_an hQ_zeros hx₁' hx₂' hdQ₁ hdQ₂ hQ_real hQ_neg hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁
  simpa using hint

/-- Existential order-`0` WKB branch-cut contour integral (`main.tex:57`): constructing an open
convex rectangle neighborhood `V₀` with `closure V₀ ⊆ U`, a holomorphic branch `S₀` of `√Q`
on `V₀ \ wkbBranchCut x₁ x₂`, and an enclosing contour cycle `C` satisfying
`(1 / (2i)) ∮_C S₀ dz = ∫_{x₁}^{x₂} √(-Q(x)) dx`. -/
theorem n0_branchCut_integral_exists (Q : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0) :
    ∃ V₀ : Set ℂ, IsOpen V₀ ∧ Convex ℝ V₀ ∧ closure V₀ ⊆ U ∧ wkbBranchCut x₁ x₂ ⊆ V₀ ∧
      ∃ S₀ : ℂ → ℂ, DifferentiableOn ℂ S₀ (V₀ \ wkbBranchCut x₁ x₂) ∧
        (∀ z ∈ V₀ \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z ∧ S₀ z ≠ 0) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0) ∧
        ∃ C : Cycle, C.IsIn (V₀ \ wkbBranchCut x₁ x₂) ∧
          C.IsNullHomologous V₀ ∧ C.IsNullHomologous U ∧
          C.windingNumber (x₁ : ℂ) = 1 ∧ C.windingNumber (x₂ : ℂ) = 1 ∧
          (1 / (2 * Complex.I)) * Cycle.integral S₀ C =
            ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) := by
  obtain ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂⟩ :=
    exists_wkbBranchSqrt_rect_on_neighborhood Q U x₁ x₂ hx₁₂ hU hcut hQ_an hQ_zeros
      hx₁ hx₂ hd₁ hd₂ hQ_real hQ_neg
  have hV₀_sub : V₀ ⊆ U := subset_closure.trans hclV₀
  have hint := n0_branchCut_integral Q S₀ V₀ x₁ x₂ hx₁₂ hV₀_open hcutV₀ (hQ_an.mono hV₀_sub)
    (fun z hz ↦ hQ_zeros z (hV₀_sub hz)) hx₁ hx₂ hd₁ hd₂
    (fun x hx ↦ hQ_real x (hV₀_sub hx)) hQ_neg hS₀_diff
    (fun z hz ↦ (hS₀_sq z hz).1) hS₀_neg C hCV₀ hnullV₀ hw₁
  exact ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂, hint⟩

/-- Existential order-`0` WKB branch-cut contour integral specialized to `Q(z) = V(z) - E`
(`main.tex:57`). -/
theorem n0_branchCut_potential_integral_exists (V : ℂ → ℂ) (E : ℝ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hV_an : AnalyticOnNhd ℂ V U)
    (hV_zeros : ∀ z ∈ U, V z = (E : ℂ) → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : V (x₁ : ℂ) = (E : ℂ)) (hx₂ : V (x₂ : ℂ) = (E : ℂ))
    (hd₁ : deriv V (x₁ : ℂ) ≠ 0) (hd₂ : deriv V (x₂ : ℂ) ≠ 0)
    (hV_real : ∀ x : ℝ, (x : ℂ) ∈ U → (V (x : ℂ)).im = 0)
    (hV_lt : ∀ x ∈ Set.Ioo x₁ x₂, (V (x : ℂ)).re < E) :
    ∃ V₀ : Set ℂ, IsOpen V₀ ∧ Convex ℝ V₀ ∧ closure V₀ ⊆ U ∧ wkbBranchCut x₁ x₂ ⊆ V₀ ∧
      ∃ S₀ : ℂ → ℂ, DifferentiableOn ℂ S₀ (V₀ \ wkbBranchCut x₁ x₂) ∧
        (∀ z ∈ V₀ \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = V z - (E : ℂ) ∧ S₀ z ≠ 0) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0) ∧
        ∃ C : Cycle, C.IsIn (V₀ \ wkbBranchCut x₁ x₂) ∧
          C.IsNullHomologous V₀ ∧ C.IsNullHomologous U ∧
          C.windingNumber (x₁ : ℂ) = 1 ∧ C.windingNumber (x₂ : ℂ) = 1 ∧
          (1 / (2 * Complex.I)) * Cycle.integral S₀ C =
            ((∫ x in x₁..x₂, Real.sqrt (E - (V (x : ℂ)).re) : ℝ) : ℂ) := by
  obtain ⟨hQ_an, hQ_zeros, hx₁', hx₂', hdQ₁, hdQ₂, hQ_real, hQ_neg⟩ :=
    potential_sub_props V E U x₁ x₂ hV_an hV_zeros hx₁ hx₂ hd₁ hd₂ hV_real hV_lt
  obtain ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂, hint⟩ :=
    n0_branchCut_integral_exists (fun z ↦ V z - (E : ℂ)) U x₁ x₂ hx₁₂ hU hcut
      hQ_an hQ_zeros hx₁' hx₂' hdQ₁ hdQ₂ hQ_real hQ_neg
  exact ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂, by simpa using hint⟩

end BranchJumpAndIntegral

section LeadingQuantization

/-- Unconditional leading-order WKB contour identity (`main.tex:65`):
`(1 / (2i)) ∮_C (S₀' + S₁') dz = ∫_{x₁}^{x₂} √(-Q(x)) dx - π / 2`. -/
theorem leading_wkb_quantization_identity (Q S₀ : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1) :
    (1 / (2 * Complex.I)) *
        (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
      ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) - ((Real.pi : ℂ) / 2) := by
  have hx₁U : (x₁ : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₁, le_rfl, hx₁₂.le⟩)
  have hx₂U : (x₂ : ℂ) ∈ U := hcut (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₂, hx₁₂.le, le_rfl⟩)
  have hC_disj : Disjoint C.trace (wkbBranchCut x₁ x₂) :=
    disjoint_left.mpr fun z hzC ↦ (Cycle.isIn_iff.mp hCU hzC).2
  have hw₂ : C.windingNumber (x₂ : ℂ) = 1 :=
    windingNumber_eq_one_on_wkbBranchCut hx₁₂.le hC_disj hw₁ (x₂ : ℂ)
      (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₂, hx₁₂.le, le_rfl⟩)
  have hS₀_ne : ∀ y ∈ U \ wkbBranchCut x₁ x₂, (S₀ y) ^ 2 = Q y ∧ S₀ y ≠ 0 := fun y hy ↦ by
    refine ⟨hS₀_sq y hy, fun h0 ↦ ?_⟩
    have hqy : Q y = 0 := by rw [← hS₀_sq y hy, h0, zero_pow two_ne_zero]
    rcases hQ_zeros y hy.1 hqy with rfl | rfl
    · exact hy.2 (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₁, le_rfl, hx₁₂.le⟩)
    · exact hy.2 (mem_wkbBranchCut_iff.mpr ⟨ofReal_im x₂, hx₁₂.le, le_rfl⟩)
  have h0 := n0_branchCut_integral_wkbT Q S₀ U x₁ x₂ hx₁₂ hU hcut hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂
    hQ_real hQ_neg hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁
  have h1 := quantization_n1_wkbT_of_two_simple_zeros Q S₀ U (U \ wkbBranchCut x₁ x₂)
    (x₁ : ℂ) (x₂ : ℂ) (ofReal_injective.ne hx₁₂.ne) hU (hU.sdiff (isClosed_wkbBranchCut x₁ x₂))
    Set.sdiff_subset hx₁U hx₂U hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂ hS₀_ne hS₀_diff C hCU hnull hw₁ hw₂
  rw [mul_add, h0, h1, sub_eq_add_neg]

/-- Equivalence between the two-term WKB quantization condition `(1 / (2i)) ∮_C (S₀' + S₁') = K π`
and the Bohr--Sommerfeld condition `∫_{x₁}^{x₂} √(-Q(x)) dx = (K + 1/2) π` (`main.tex:65`). -/
theorem leading_wkb_quantization_iff (Q S₀ : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ) (K : ℕ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1) :
    ((1 / (2 * Complex.I)) *
        (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
      (K : ℂ) * Real.pi) ↔
      ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi) := by
  have hid := leading_wkb_quantization_identity Q S₀ U x₁ x₂ hx₁₂ hU hcut hQ_an hQ_zeros
    hx₁ hx₂ hd₁ hd₂ hQ_real hQ_neg hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁
  rw [hid, ← Complex.ofReal_inj]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_div,
    Complex.ofReal_one, Complex.ofReal_ofNat]
  constructor <;> intro h <;> linear_combination h

/-- Leading-order WKB quantization rule (`main.tex:65`): combining the `n = 0` branch-cut integral
with the `n = 1` argument-principle integral yields `∫_{x₁}^{x₂} √(-Q(x)) dx = (K + 1/2) π`. -/
theorem leading_wkb_quantization_rule (Q S₀ : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ) (K : ℕ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z)
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1)
    (hquant : (1 / (2 * Complex.I)) *
      (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
        (K : ℂ) * Real.pi) :
    (∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi :=
  (leading_wkb_quantization_iff Q S₀ U x₁ x₂ K hx₁₂ hU hcut hQ_an hQ_zeros hx₁ hx₂ hd₁ hd₂
    hQ_real hQ_neg hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁).mp hquant

/-- Leading-order WKB quantization rule specialized to `Q(z) = V(z) - E` (`main.tex:65`). -/
theorem leading_wkb_quantization_rule_potential (V S₀ : ℂ → ℂ) (E : ℝ) (U : Set ℂ)
    (x₁ x₂ : ℝ) (K : ℕ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hV_an : AnalyticOnNhd ℂ V U)
    (hV_zeros : ∀ z ∈ U, V z = (E : ℂ) → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : V (x₁ : ℂ) = (E : ℂ)) (hx₂ : V (x₂ : ℂ) = (E : ℂ))
    (hd₁ : deriv V (x₁ : ℂ) ≠ 0) (hd₂ : deriv V (x₂ : ℂ) ≠ 0)
    (hV_real : ∀ x : ℝ, (x : ℂ) ∈ U → (V (x : ℂ)).im = 0)
    (hV_lt : ∀ x ∈ Set.Ioo x₁ x₂, (V (x : ℂ)).re < E)
    (hS₀_diff : DifferentiableOn ℂ S₀ (U \ wkbBranchCut x₁ x₂))
    (hS₀_sq : ∀ z ∈ U \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = V z - (E : ℂ))
    (hS₀_neg : ∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0)
    (C : Cycle) (hCU : C.IsIn (U \ wkbBranchCut x₁ x₂))
    (hnull : C.IsNullHomologous U) (hw₁ : C.windingNumber (x₁ : ℂ) = 1)
    (hquant : (1 / (2 * Complex.I)) *
      (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
        (K : ℂ) * Real.pi) :
    (∫ x in x₁..x₂, Real.sqrt (E - (V (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi := by
  obtain ⟨hQ_an, hQ_zeros, hx₁', hx₂', hdQ₁, hdQ₂, hQ_real, hQ_neg⟩ :=
    potential_sub_props V E U x₁ x₂ hV_an hV_zeros hx₁ hx₂ hd₁ hd₂ hV_real hV_lt
  have hrule := leading_wkb_quantization_rule (fun z ↦ V z - (E : ℂ)) S₀ U x₁ x₂ K hx₁₂
    hU hcut hQ_an hQ_zeros hx₁' hx₂' hdQ₁ hdQ₂ hQ_real hQ_neg
    hS₀_diff hS₀_sq hS₀_neg C hCU hnull hw₁ hquant
  simpa using hrule

/-- Existential leading-order WKB quantization rule (`main.tex:65`): constructing `(V₀, S₀, C)`
around `[x₁, x₂]` and proving both the unconditional two-term contour identity and the `↔`
quantization equivalence for every `K : ℕ`. -/
theorem leading_wkb_quantization_rule_exists (Q : ℂ → ℂ) (U : Set ℂ) (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hQ_an : AnalyticOnNhd ℂ Q U)
    (hQ_zeros : ∀ z ∈ U, Q z = 0 → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : Q (x₁ : ℂ) = 0) (hx₂ : Q (x₂ : ℂ) = 0)
    (hd₁ : deriv Q (x₁ : ℂ) ≠ 0) (hd₂ : deriv Q (x₂ : ℂ) ≠ 0)
    (hQ_real : ∀ x : ℝ, (x : ℂ) ∈ U → (Q (x : ℂ)).im = 0)
    (hQ_neg : ∀ x ∈ Set.Ioo x₁ x₂, (Q (x : ℂ)).re < 0) :
    ∃ V₀ : Set ℂ, IsOpen V₀ ∧ Convex ℝ V₀ ∧ closure V₀ ⊆ U ∧ wkbBranchCut x₁ x₂ ⊆ V₀ ∧
      ∃ S₀ : ℂ → ℂ, DifferentiableOn ℂ S₀ (V₀ \ wkbBranchCut x₁ x₂) ∧
        (∀ z ∈ V₀ \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = Q z ∧ S₀ z ≠ 0) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0) ∧
        ∃ C : Cycle, C.IsIn (V₀ \ wkbBranchCut x₁ x₂) ∧
          C.IsNullHomologous V₀ ∧ C.IsNullHomologous U ∧
          C.windingNumber (x₁ : ℂ) = 1 ∧ C.windingNumber (x₂ : ℂ) = 1 ∧
          (1 / (2 * Complex.I)) *
              (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
            ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re) : ℝ) : ℂ) -
              ((Real.pi : ℂ) / 2) ∧
          ∀ K : ℕ,
            ((1 / (2 * Complex.I)) *
                (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
              (K : ℂ) * Real.pi) ↔
              ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi) := by
  obtain ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂⟩ :=
    exists_wkbBranchSqrt_rect_on_neighborhood Q U x₁ x₂ hx₁₂ hU hcut hQ_an hQ_zeros
      hx₁ hx₂ hd₁ hd₂ hQ_real hQ_neg
  have hV₀_sub : V₀ ⊆ U := subset_closure.trans hclV₀
  have hid := leading_wkb_quantization_identity Q S₀ V₀ x₁ x₂ hx₁₂ hV₀_open hcutV₀
    (hQ_an.mono hV₀_sub) (fun z hz ↦ hQ_zeros z (hV₀_sub hz)) hx₁ hx₂ hd₁ hd₂
    (fun x hx ↦ hQ_real x (hV₀_sub hx)) hQ_neg hS₀_diff
    (fun z hz ↦ (hS₀_sq z hz).1) hS₀_neg C hCV₀ hnullV₀ hw₁
  have hiff : ∀ K : ℕ,
      ((1 / (2 * Complex.I)) *
          (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
        (K : ℂ) * Real.pi) ↔
        ((∫ x in x₁..x₂, Real.sqrt (-(Q (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi) :=
    fun K ↦ leading_wkb_quantization_iff Q S₀ V₀ x₁ x₂ K hx₁₂ hV₀_open hcutV₀
      (hQ_an.mono hV₀_sub) (fun z hz ↦ hQ_zeros z (hV₀_sub hz)) hx₁ hx₂ hd₁ hd₂
      (fun x hx ↦ hQ_real x (hV₀_sub hx)) hQ_neg hS₀_diff
      (fun z hz ↦ (hS₀_sq z hz).1) hS₀_neg C hCV₀ hnullV₀ hw₁
  exact ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂, hid, hiff⟩

/-- Existential leading-order WKB quantization rule specialized to `Q(z) = V(z) - E`
(`main.tex:65`). -/
theorem leading_wkb_quantization_rule_potential_exists (V : ℂ → ℂ) (E : ℝ) (U : Set ℂ)
    (x₁ x₂ : ℝ)
    (hx₁₂ : x₁ < x₂) (hU : IsOpen U) (hcut : wkbBranchCut x₁ x₂ ⊆ U)
    (hV_an : AnalyticOnNhd ℂ V U)
    (hV_zeros : ∀ z ∈ U, V z = (E : ℂ) → z = (x₁ : ℂ) ∨ z = (x₂ : ℂ))
    (hx₁ : V (x₁ : ℂ) = (E : ℂ)) (hx₂ : V (x₂ : ℂ) = (E : ℂ))
    (hd₁ : deriv V (x₁ : ℂ) ≠ 0) (hd₂ : deriv V (x₂ : ℂ) ≠ 0)
    (hV_real : ∀ x : ℝ, (x : ℂ) ∈ U → (V (x : ℂ)).im = 0)
    (hV_lt : ∀ x ∈ Set.Ioo x₁ x₂, (V (x : ℂ)).re < E) :
    ∃ V₀ : Set ℂ, IsOpen V₀ ∧ Convex ℝ V₀ ∧ closure V₀ ⊆ U ∧ wkbBranchCut x₁ x₂ ⊆ V₀ ∧
      ∃ S₀ : ℂ → ℂ, DifferentiableOn ℂ S₀ (V₀ \ wkbBranchCut x₁ x₂) ∧
        (∀ z ∈ V₀ \ wkbBranchCut x₁ x₂, (S₀ z) ^ 2 = V z - (E : ℂ) ∧ S₀ z ≠ 0) ∧
        (∀ᶠ t in 𝓝[>] (0 : ℝ), (S₀ (((x₂ + t : ℝ) : ℂ))).re < 0) ∧
        ∃ C : Cycle, C.IsIn (V₀ \ wkbBranchCut x₁ x₂) ∧
          C.IsNullHomologous V₀ ∧ C.IsNullHomologous U ∧
          C.windingNumber (x₁ : ℂ) = 1 ∧ C.windingNumber (x₂ : ℂ) = 1 ∧
          (1 / (2 * Complex.I)) *
              (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
            ((∫ x in x₁..x₂, Real.sqrt (E - (V (x : ℂ)).re) : ℝ) : ℂ) -
              ((Real.pi : ℂ) / 2) ∧
          ∀ K : ℕ,
            ((1 / (2 * Complex.I)) *
                (Cycle.integral (wkbT S₀ 0) C + Cycle.integral (wkbT S₀ 1) C) =
              (K : ℂ) * Real.pi) ↔
              ((∫ x in x₁..x₂, Real.sqrt (E - (V (x : ℂ)).re)) = ((K : ℝ) + 1 / 2) * Real.pi) := by
  obtain ⟨hQ_an, hQ_zeros, hx₁', hx₂', hdQ₁, hdQ₂, hQ_real, hQ_neg⟩ :=
    potential_sub_props V E U x₁ x₂ hV_an hV_zeros hx₁ hx₂ hd₁ hd₂ hV_real hV_lt
  obtain ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂, hid, hiff⟩ :=
    leading_wkb_quantization_rule_exists (fun z ↦ V z - (E : ℂ)) U x₁ x₂ hx₁₂ hU hcut
      hQ_an hQ_zeros hx₁' hx₂' hdQ₁ hdQ₂ hQ_real hQ_neg
  exact ⟨V₀, hV₀_open, hV₀_conv, hclV₀, hcutV₀, S₀, hS₀_diff, hS₀_sq, hS₀_neg,
    C, hCV₀, hnullV₀, hnullU, hw₁, hw₂, by simpa using hid, fun K ↦ by simpa using hiff K⟩

end LeadingQuantization

end Papers.arxiv_2302_03515

end
end
