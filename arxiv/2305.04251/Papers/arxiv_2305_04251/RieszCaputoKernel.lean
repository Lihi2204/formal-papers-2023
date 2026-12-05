module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gianni Pagnini and Claudio Runfola,
   "Mellin definition of the fractional Laplacian", arXiv:2305.04251v1 (main.tex, 2023-05-07),
   https://arxiv.org/abs/2305.04251v1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors or copyright holders is implied.
   See README.md. -/

public import PaperLib.Analysis.SpecialFunctions.FractionalDerivative
public import Papers.arxiv_2305_04251.CaputoKernelDecay
public import Papers.arxiv_2305_04251.CaputoMellin
public import Papers.arxiv_2305_04251.MellinKernelConvolution
public import Papers.arxiv_2305_04251.RieszDerivative

/-!
# Caputo and Riemann--Liouville Kernel Relations (`\ref{Th:DRDC}`, `\ref{Th:DRDRL}`)

This module formalizes the Mellin-space remarks and kernel representations connecting the
one-dimensional Riesz space-fractional derivative `\mathcal{D}_x^\alpha` with the left-sided
Caputo, Riemann--Liouville, and Miller--Ross fractional derivatives from Gianni Pagnini and
Claudio Runfola, *Mellin definition of the fractional Laplacian* (`arXiv:2305.04251`,
`main.tex`, Sections 2, 3.2, and Appendix):

- **Remarks `\ref{rem:RC}` (`\eqref{eq:RC}`) and `\ref{rem:RRL}` (`\eqref{eq:RRL}`)**:
  `Papers.«arxiv-2305.04251».mellin_rieszDeriv_eq_sin_ratio_caputo`,
  `Papers.«arxiv-2305.04251».mellin_rieszDeriv_eq_sin_ratio_caputo_two`,
  `Papers.«arxiv-2305.04251».mellin_rieszDeriv_eq_sin_ratio_riemannLiouville`, and
  `Papers.«arxiv-2305.04251».mellin_rieszDeriv_eq_sin_ratio_riemannLiouville_two`.
- **Theorems `\ref{Th:DRDC}` (`\eqref{eq:DRDC}`) and `\ref{Th:DRDRL}` (`\eqref{eq:DRDRL}`)**:
  `Papers.«arxiv-2305.04251».rieszDeriv_eq_kernel_caputo`,
  `Papers.«arxiv-2305.04251».rieszDeriv_eq_kernel_caputo_two`,
  `Papers.«arxiv-2305.04251».rieszDeriv_one_eq_neg_hilbert_deriv` (`\eqref{eq:hilbert}`),
  `Papers.«arxiv-2305.04251».rieszDeriv_one_eq_kernel_deriv`,
  `Papers.«arxiv-2305.04251».rieszDeriv_one_eq_neg_hilbert_deriv_schwartz`,
  `Papers.«arxiv-2305.04251».rieszDeriv_one_eq_kernel_deriv_schwartz`,
  `Papers.«arxiv-2305.04251».rieszDeriv_two_eq_caputo_limit` (`\eqref{eq:DRDC2}`),
  `Papers.«arxiv-2305.04251».rieszDeriv_eq_kernel_riemannLiouville`,
  `Papers.«arxiv-2305.04251».rieszDeriv_eq_kernel_riemannLiouville_two`,
  `Papers.«arxiv-2305.04251».millerRossDeriv`,
  `Papers.«arxiv-2305.04251».rieszDeriv_eq_kernel_millerRoss`, and
  `Papers.«arxiv-2305.04251».rieszDeriv_eq_kernel_millerRoss_two`.
-/

public section

open Filter MeasureTheory Metric Set Topology
open scoped ContDiff FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2305_04251

/-! ### Remarks `\ref{rem:RC}` (`\eqref{eq:RC}`) and `\ref{rem:RRL}` (`\eqref{eq:RRL}`) -/

section CaputoRieszRatio

private lemma sin_half_pi_ne_zero_of_re_Ioo {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Complex.sin ((Real.pi : ℂ) / 2 * s) ≠ 0 := by
  intro hsin
  rw [Complex.sin_eq_zero_iff] at hsin
  obtain ⟨k, hk⟩ := hsin
  have hre := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re,
    Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero, sub_zero,
    Complex.intCast_re] at hre
  have hk_eq : s.re = 2 * (k : ℝ) :=
    mul_left_cancel₀ Real.pi_pos.ne' (by linarith : Real.pi * s.re = Real.pi * (2 * (k : ℝ)))
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    linarith
  · have : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk0
    linarith

private lemma cos_half_pi_ne_zero_of_re_Ioo {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    Complex.cos ((Real.pi : ℂ) / 2 * s) ≠ 0 := by
  intro hcos
  rw [Complex.cos_eq_zero_iff] at hcos
  obtain ⟨k, hk⟩ := hcos
  have hre := congrArg Complex.re hk
  simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.re_ofNat,
    Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero, sub_zero, Complex.add_re,
    Complex.intCast_re, Complex.im_ofNat, Complex.one_re] at hre
  have hk_eq : s.re = 2 * (k : ℝ) + 1 :=
    mul_left_cancel₀ Real.pi_pos.ne' (by linarith : Real.pi * s.re = Real.pi * (2 * (k : ℝ) + 1))
  rcases le_or_gt k (-1) with hk1 | hk1
  · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
    linarith
  · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mp hk1
    linarith

private lemma schwartz_deriv_bound (η : 𝓢(ℝ, ℂ)) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ y : ℝ, ‖deriv (η : ℝ → ℂ) y‖ ≤ M₁ := by
  obtain ⟨C, hCpos, hC⟩ := η.decay 0 1
  refine ⟨C, hCpos.le, fun y ↦ ?_⟩
  have hy := hC y
  rw [pow_zero, one_mul, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_one] at hy
  exact hy

private lemma schwartz_rpow_decay_bound (η : 𝓢(ℝ, ℂ)) (k : ℕ) :
    ∃ S : ℝ, 0 ≤ S ∧ ∀ y : ℝ, |y| ^ k * ‖(η : ℝ → ℂ) y‖ ≤ S := by
  obtain ⟨C, hCpos, hC⟩ := η.decay k 0
  refine ⟨C, hCpos.le, fun y ↦ ?_⟩
  have hy := hC y
  rw [Real.norm_eq_abs, norm_iteratedFDeriv_eq_norm_iteratedDeriv, iteratedDeriv_zero] at hy
  exact hy

private lemma mellinConvergent_schwartz_of_map_zero_of_re_gt_neg_one
    (η : 𝓢(ℝ, ℂ)) (hη0 : (η : ℝ → ℂ) 0 = 0) {w : ℂ} (hw : -1 < w.re) :
    MellinConvergent (η : ℝ → ℂ) w := by
  rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨M₁, hM₁0, hM₁⟩ := schwartz_deriv_bound η
    have h_val_bound : ∀ r ∈ Ioc (0 : ℝ) 1, ‖(η : ℝ → ℂ) r‖ ≤ M₁ * r := by
      intro r hr
      have hr0 : 0 ≤ r := (mem_Ioc.mp hr).1.le
      have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (f := (η : ℝ → ℂ)) (s := Icc 0 r) (C := M₁)
        (fun y _ ↦ η.differentiableAt.hasDerivAt.hasDerivWithinAt)
        (fun y _ ↦ hM₁ y) (convex_Icc 0 r) (left_mem_Icc.mpr hr0) (right_mem_Icc.mpr hr0)
      rwa [hη0, sub_zero, sub_zero, Real.norm_of_nonneg hr0] at hmvt
    have hint_dom : IntegrableOn (fun r : ℝ ↦ M₁ * r ^ w.re) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' hw).1.const_mul M₁
    have hmeas : AEStronglyMeasurable
        (fun r : ℝ ↦ (r : ℂ) ^ (w - 1) • (η : ℝ → ℂ) r) (volume.restrict (Ioc 0 1)) := by
      refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc)
      refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun r (hr : r ∈ Ioc (0 : ℝ) 1) ↦ Or.inl (by simpa using (mem_Ioc.mp hr).1)).smul
        η.continuous.continuousOn
    refine hint_dom.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    have hr0 : 0 < r := (mem_Ioc.mp hr).1
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.sub_re, Complex.one_re]
    calc r ^ (w.re - 1) * ‖(η : ℝ → ℂ) r‖
        ≤ r ^ (w.re - 1) * (M₁ * r) :=
          mul_le_mul_of_nonneg_left (h_val_bound r hr) (Real.rpow_nonneg hr0.le _)
      _ = M₁ * (r ^ (w.re - 1) * r ^ (1 : ℝ)) := by rw [Real.rpow_one]; ring
      _ = M₁ * r ^ w.re := by rw [← Real.rpow_add hr0]; congr 2; ring
  · let σ₀ : ℝ := max w.re 1
    have hσ₀_pos : 0 < σ₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hbig : MellinConvergent (η : ℝ → ℂ) (σ₀ : ℂ) :=
      mellinConvergent_schwartz_of_re_pos η (by simpa using hσ₀_pos)
    refine ((hbig.mono_set (Ioi_subset_Ioi zero_le_one)).norm).mono' ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn
        fun r (hr : r ∈ Ioi (1 : ℝ)) ↦
          Or.inl (by simpa using zero_lt_one.trans (mem_Ioi.mp hr))).smul
        η.continuous.continuousOn
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
      have hr0 : 0 < r := zero_lt_one.trans hr1
      rw [norm_smul, norm_smul,
        Complex.norm_cpow_eq_rpow_re_of_pos hr0,
        Complex.norm_cpow_eq_rpow_re_of_pos hr0,
        Complex.sub_re, Complex.one_re, Complex.sub_re, Complex.ofReal_re, Complex.one_re]
      refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
      exact Real.rpow_le_rpow_of_exponent_le hr1.le (by linarith [le_max_left w.re 1])

private lemma convex_re_gt (c : ℝ) : Convex ℝ {w : ℂ | c < w.re} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
  · have h1 : a * c < a * x.re := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * y.re := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show (a + b) * c = c by rw [hab, one_mul]]

private lemma convex_re_lt (c : ℝ) : Convex ℝ {w : ℂ | w.re < c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_re, Complex.real_smul, Complex.re_ofReal_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
  · have h1 : a * x.re < a * c := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * y.re ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show (a + b) * c = c by rw [hab, one_mul]]

private lemma convex_im_gt (c : ℝ) : Convex ℝ {w : ℂ | c < w.im} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
  · have h1 : a * c < a * x.im := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * c ≤ b * y.im := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show (a + b) * c = c by rw [hab, one_mul]]

private lemma convex_im_lt (c : ℝ) : Convex ℝ {w : ℂ | w.im < c} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, Complex.add_im, Complex.real_smul, Complex.im_ofReal_mul] at hx hy ⊢
  rcases eq_or_lt_of_le ha with rfl | ha'
  · simp only [zero_mul, zero_add] at hab ⊢; rw [hab, one_mul]; exact hy
  · have h1 : a * x.im < a * c := mul_lt_mul_of_pos_left hx ha'
    have h2 : b * y.im ≤ b * c := mul_le_mul_of_nonneg_left hy.le hb
    linarith [show (a + b) * c = c by rw [hab, one_mul]]

private lemma isPreconnected_re_gt_neg_two_ne_zero :
    IsPreconnected {w : ℂ | -2 < w.re ∧ w ≠ 0} := by
  let A : Set ℂ := {w : ℂ | 0 < w.re}
  let T : Set ℂ := {w : ℂ | -2 < w.re} ∩ {w : ℂ | 0 < w.im}
  let L : Set ℂ := {w : ℂ | -2 < w.re} ∩ {w : ℂ | w.re < 0}
  let B : Set ℂ := {w : ℂ | -2 < w.re} ∩ {w : ℂ | w.im < 0}
  have hA : IsPreconnected A := (convex_re_gt 0).isPreconnected
  have hT : IsPreconnected T := ((convex_re_gt (-2)).inter (convex_im_gt 0)).isPreconnected
  have hL : IsPreconnected L := ((convex_re_gt (-2)).inter (convex_re_lt 0)).isPreconnected
  have hB : IsPreconnected B := ((convex_re_gt (-2)).inter (convex_im_lt 0)).isPreconnected
  have hAT : IsPreconnected (A ∪ T) :=
    IsPreconnected.union (1 + Complex.I) (by simp [A]) (by simp [T]; norm_num) hA hT
  have hATL : IsPreconnected ((A ∪ T) ∪ L) :=
    IsPreconnected.union (-1 + Complex.I) (Or.inr (by simp [T])) (by simp [L]) hAT hL
  have hATLB : IsPreconnected (((A ∪ T) ∪ L) ∪ B) :=
    IsPreconnected.union (1 - Complex.I) (Or.inl (Or.inl (by simp [A])))
      (by simp [B]; norm_num) hATL hB
  have heq : {w : ℂ | -2 < w.re ∧ w ≠ 0} = ((A ∪ T) ∪ L) ∪ B := by
    ext w
    simp only [A, T, L, B, mem_ofPred_eq, mem_union, mem_inter_iff]
    constructor
    · rintro ⟨hw2, hw0⟩
      rcases lt_trichotomy w.re 0 with hre | hre | hre
      · exact Or.inl (Or.inr ⟨hw2, hre⟩)
      · have him : w.im ≠ 0 := fun him0 ↦ hw0 (Complex.ext hre him0)
        rcases lt_or_gt_of_ne him with him_lt | him_gt
        · exact Or.inr ⟨hw2, him_lt⟩
        · exact Or.inl (Or.inl (Or.inr ⟨hw2, him_gt⟩))
      · exact Or.inl (Or.inl (Or.inl hre))
    · rintro (((hre | ⟨hw2, him⟩) | ⟨hw2, hre⟩) | ⟨hw2, him⟩)
      · exact ⟨by linarith, fun h0 ↦ by simp [h0] at hre⟩
      · exact ⟨hw2, fun h0 ↦ by simp [h0] at him⟩
      · exact ⟨hw2, fun h0 ↦ by simp [h0] at hre⟩
      · exact ⟨hw2, fun h0 ↦ by simp [h0] at him⟩
  rwa [heq]

private lemma mellin_deriv_radial_eq_neg_mul_mero
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    {w : ℂ} (hw_re : -2 < w.re) (hw_ne : w ≠ 0) :
    let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
    let η₁ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ψ
    mellin (η₁ : ℝ → ℂ) (w + 1) = -w * mellinRadialMero ψ w := by
  intro ψ η₁
  let U : Set ℂ := {z : ℂ | -2 < z.re ∧ z ≠ 0}
  let F₁ : ℂ → ℂ := fun z ↦ mellin (η₁ : ℝ → ℂ) (z + 1)
  let G₁ : ℂ → ℂ := fun z ↦ -z * mellinRadialMero ψ z
  have hψ_even : ∀ r : ℝ, (ψ : ℝ → ℂ) (-r) = (ψ : ℝ → ℂ) r :=
    radialProfileCLM_even (by decide : 0 < 1) hrad
  have hη₁0 : (η₁ : ℝ → ℂ) 0 = 0 := by
    rw [SchwartzMap.derivCLM_apply, ← iteratedDeriv_one]
    simpa using even_iteratedDeriv_odd_zero hψ_even 0
  have hη₁_bot : (η₁ : ℝ → ℂ) =O[𝓝[>] 0] (· ^ (-(-1 : ℝ))) := by
    obtain ⟨M₁, _, hM₁⟩ := schwartz_deriv_bound η₁
    refine Asymptotics.IsBigO.of_bound M₁ ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := (η₁ : ℝ → ℂ)) (s := Icc 0 t) (C := M₁)
      (fun y _ ↦ η₁.differentiableAt.hasDerivAt.hasDerivWithinAt)
      (fun y _ ↦ hM₁ y) (convex_Icc 0 t) (left_mem_Icc.mpr ht.le) (right_mem_Icc.mpr ht.le)
    rw [hη₁0, sub_zero, sub_zero, Real.norm_of_nonneg ht.le] at hmvt
    rw [neg_neg, Real.rpow_one, Real.norm_of_nonneg ht.le]
    exact hmvt
  have hF₁_an : AnalyticOnNhd ℂ F₁ U := by
    intro z₀ hz₀
    have htop : (η₁ : ℝ → ℂ) =O[atTop] (· ^ (-(z₀.re + 2))) := by
      have h1 := (η₁.isBigO_cocompact_rpow (-(z₀.re + 2))).mono atTop_le_cocompact
      refine h1.congr' EventuallyEq.rfl ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      rw [Real.norm_of_nonneg ht.le]
    have hstrip : AnalyticOnNhd ℂ (mellin (η₁ : ℝ → ℂ))
        (Complex.HadamardThreeLines.verticalStrip (-1) (z₀.re + 2)) :=
      analyticOnNhd_mellin_verticalStrip (η₁.continuous.locallyIntegrable.locallyIntegrableOn _)
        htop hη₁_bot
    have hz₀_mem : z₀ + 1 ∈ Complex.HadamardThreeLines.verticalStrip (-1) (z₀.re + 2) :=
      ⟨by simp; linarith [hz₀.1], by simp⟩
    have hadd : AnalyticAt ℂ (fun z : ℂ ↦ z + 1) z₀ := analyticAt_id.add analyticAt_const
    exact (hstrip (z₀ + 1) hz₀_mem).comp_of_eq hadd rfl
  have hG₁_an : AnalyticOnNhd ℂ G₁ U := by
    have hm_an := analyticOnNhd_mellinRadialMero_of_even hψ_even
    intro z₀ hz₀
    have hz₀_even : z₀ ∈ {s : ℂ | ∀ k : ℕ, s ≠ -(2 * k : ℂ)} := by
      intro k hk
      rcases eq_or_ne k 0 with rfl | hk0
      · exact hz₀.2 (by simpa using hk)
      · have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
        have hre := congrArg Complex.re hk
        simp only [Complex.neg_re, Complex.mul_re, Complex.re_ofNat, Complex.natCast_re,
          Complex.im_ofNat, Complex.natCast_im, mul_zero, sub_zero] at hre
        linarith [hz₀.1]
    exact analyticAt_id.neg.mul (hm_an z₀ hz₀_even)
  have h1_mem : (1 : ℂ) ∈ U := ⟨by norm_num, one_ne_zero⟩
  have hev : F₁ =ᶠ[𝓝 (1 : ℂ)] G₁ := by
    have hopen : IsOpen {z : ℂ | 0 < z.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen.mem_nhds (by simp : (0 : ℝ) < (1 : ℂ).re)] with z (hz : 0 < z.re)
    dsimp only [F₁, G₁]
    have hη₁_eq : (η₁ : ℝ → ℂ) = deriv (ψ : ℝ → ℂ) := by
      ext y; rw [SchwartzMap.derivCLM_apply]
    have hconv0 : MellinConvergent (ψ : ℝ → ℂ) z := mellinConvergent_schwartz_of_re_pos ψ hz
    have hconv1 : MellinConvergent (deriv (ψ : ℝ → ℂ)) (z + 1) := by
      rw [← hη₁_eq]
      exact mellinConvergent_schwartz_of_re_pos η₁ (by simp; linarith)
    rw [hη₁_eq, MeasureTheory.mellin_deriv_add_one ψ.differentiable.differentiableOn hconv0 hconv1,
      smul_eq_mul, mellinRadialMero_eq_mellin ψ hz]
  exact hF₁_an.eqOn_of_preconnected_of_eventuallyEq hG₁_an
    isPreconnected_re_gt_neg_two_ne_zero h1_mem hev ⟨hw_re, hw_ne⟩

private lemma mellin_iteratedDeriv_two_radial_eq_mul_mero
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    {w : ℂ} (hw_re : -2 < w.re) (hw_ne : w ≠ 0) :
    let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
    let η₁ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ψ
    let η₂ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ η₁
    mellin (η₂ : ℝ → ℂ) (w + 2) = w * (w + 1) * mellinRadialMero ψ w := by
  intro ψ η₁ η₂
  have hη₁0 : (η₁ : ℝ → ℂ) 0 = 0 := by
    rw [SchwartzMap.derivCLM_apply, ← iteratedDeriv_one]
    simpa using even_iteratedDeriv_odd_zero (radialProfileCLM_even (by decide : 0 < 1) hrad) 0
  have hη₂_eq : (η₂ : ℝ → ℂ) = deriv (η₁ : ℝ → ℂ) := by
    ext y; rw [SchwartzMap.derivCLM_apply]
  have hconv1 : MellinConvergent (η₁ : ℝ → ℂ) (w + 1) :=
    mellinConvergent_schwartz_of_map_zero_of_re_gt_neg_one η₁ hη₁0 (by simp; linarith)
  have hconv2 : MellinConvergent (deriv (η₁ : ℝ → ℂ)) (w + 1 + 1) := by
    rw [← hη₂_eq, show w + 1 + 1 = w + 2 by ring]
    exact mellinConvergent_schwartz_of_re_pos η₂ (by simp; linarith)
  rw [show w + 2 = w + 1 + 1 by ring, hη₂_eq,
    MeasureTheory.mellin_deriv_add_one η₁.differentiable.differentiableOn hconv1 hconv2,
    smul_eq_mul, mellin_deriv_radial_eq_neg_mul_mero f hrad hw_re hw_ne]
  ring

private lemma single_zero_eq_radialProfile (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) =
      radialProfile (by decide : 0 < 1) f := by
  ext r
  have hunit : radialUnitVec 1 (by decide : 0 < 1) = EuclideanSpace.single (0 : Fin 1) 1 := by
    rw [radialUnitVec_def]; rfl
  have hsmul : r • radialUnitVec 1 (by decide : 0 < 1) =
      EuclideanSpace.single (0 : Fin 1) r := by
    rw [hunit]; ext i; fin_cases i; simp
  simp [radialProfile_apply, hsmul]

/-- **Remark `\ref{rem:RC}` (`\eqref{eq:RC}`, order `0 < α < 1`, ceiling `m = 1`)**:
for any radial Schwartz function `f` on `ℝ` (`n = 1`) and `0 < s.re < α`,
`\mathcal{M}(\mathcal{D}_x^\alpha f)(s) = -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}
\mathcal{M}({}^C D_{0^+}^{1, \alpha} f)(s)`. -/
theorem mellin_rieszDeriv_eq_sin_ratio_caputo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    {s : ℂ} (hs0 : 0 < s.re) (hsα : s.re < α) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    mellin (fun r : ℝ ↦ rieszDeriv α φ r) s =
      -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
          Complex.sin ((Real.pi : ℂ) / 2 * s)) *
        mellin (caputoDerivOrder 1 α 0 φ) s := by
  intro φ
  have hα2 : α < 2 := by linarith
  have hs1 : s.re < 1 := by linarith
  have hsα_ne : s ≠ (α : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hsα1_ne : s ≠ (α : ℂ) - 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have heven : ∀ x : EuclideanSpace ℝ (Fin 1), f (-x) = f x :=
    fun x ↦ (isRadial_iff _).mp hrad (-x) x (norm_neg x)
  have hcor := mellin_rieszDeriv_eq hα0 hα2 f heven hs0 hs1 hsα_ne hsα1_ne
  have hcos_sa : Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) ≠ 0 := by
    intro hcos
    rw [Complex.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hre := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.re_ofNat,
      Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero, sub_zero, Complex.sub_re,
      Complex.add_re, Complex.intCast_re, Complex.im_ofNat, Complex.one_re] at hre
    have hk_eq : s.re - α = 2 * (k : ℝ) + 1 :=
      mul_left_cancel₀ Real.pi_pos.ne'
        (by linarith : Real.pi * (s.re - α) = Real.pi * (2 * (k : ℝ) + 1))
    rcases le_or_gt k (-1) with hk1 | hk1
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast hk1
      linarith
    · have : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mp hk1
      linarith
  have hfac := riesz_gamma_factor_eq_sin_ratio_mul_caputo_factor
    (sin_half_pi_ne_zero_of_re_Ioo hs0 hs1) (cos_half_pi_ne_zero_of_re_Ioo hs0 hs1) hcos_sa
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hre; linarith
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        linarith)
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hre; linarith
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        linarith)
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      rcases eq_or_ne m 0 with rfl | hm0
      · simp at hre; linarith
      · have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm0
        linarith)
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  let η₁ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ψ
  have hprof : φ = radialProfile (by decide : 0 < 1) f := single_zero_eq_radialProfile f
  have hψ_coe : (ψ : ℝ → ℂ) = φ := (coe_radialProfileCLM _ f).trans hprof.symm
  have hη₁_coe : (η₁ : ℝ → ℂ) = iteratedDeriv 1 φ := by
    ext y; rw [SchwartzMap.derivCLM_apply, ← iteratedDeriv_one, hψ_coe]
  have hcap_eq : caputoDerivOrder 1 α 0 φ = riemannLiouvilleIntegral (1 - α) 0 (η₁ : ℝ → ℂ) := by
    ext r; rw [caputoDerivOrder_def, Nat.cast_one, hη₁_coe]
  have harg1 : s + ((1 - α : ℝ) : ℂ) = s - (α : ℂ) + 1 := by push_cast; ring
  have hconv1 : MellinConvergent (η₁ : ℝ → ℂ) (s + ((1 - α : ℝ) : ℂ)) :=
    mellinConvergent_schwartz_of_re_pos η₁ (by simp; linarith)
  have hrl := mellin_riemannLiouvilleIntegral (by linarith : 0 < 1 - α)
    (η₁.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (by linarith) hconv1
  have hw_re : -2 < (s - (α : ℂ)).re := by simp; linarith
  have hw_ne : s - (α : ℂ) ≠ 0 := sub_ne_zero.mpr hsα_ne
  have hm1 := mellin_deriv_radial_eq_neg_mul_mero f hrad hw_re hw_ne
  set z : ℂ := (α : ℂ) - s
  have hz_re : 0 < z.re := by dsimp [z]; simp; linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
  have hz_eq1 : 1 - (s - (α : ℂ) + 1) = z := by dsimp [z]; ring
  have hz_eq2 : 1 - (s - (α : ℂ)) = z + 1 := by dsimp [z]; ring
  have hG_rec : Complex.Gamma (1 - (s - (α : ℂ))) = -(s - (α : ℂ)) * Complex.Gamma z := by
    rw [hz_eq2, Complex.Gamma_add_one z hz_ne]
    congr 1; dsimp [z]; ring
  have hcap : mellin (caputoDerivOrder 1 α 0 φ) s =
      (Complex.Gamma (1 - (s - (α : ℂ))) / Complex.Gamma (1 - s)) *
        mellinRadialMero ψ (s - (α : ℂ)) := by
    rw [hcap_eq, hrl, harg1, hz_eq1, hm1, hG_rec]
    ring
  rw [hcor, hfac, mul_assoc, ← hcap]

/-- **Remark `\ref{rem:RC}` (`\eqref{eq:RC}`, order `1 < α < 2`, ceiling `m = 2`)**:
for any radial Schwartz function `f` on `ℝ` (`n = 1`) and `0 < s.re < α - 1`,
`\mathcal{M}(\mathcal{D}_x^\alpha f)(s) = -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}
\mathcal{M}({}^C D_{0^+}^{2, \alpha} f)(s)`. -/
theorem mellin_rieszDeriv_eq_sin_ratio_caputo_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    {s : ℂ} (hs0 : 0 < s.re) (hsα1 : s.re < α - 1) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    mellin (fun r : ℝ ↦ rieszDeriv α φ r) s =
      -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
          Complex.sin ((Real.pi : ℂ) / 2 * s)) *
        mellin (caputoDerivOrder 2 α 0 φ) s := by
  intro φ
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hs1 : s.re < 1 := by linarith
  have hsα_ne : s ≠ (α : ℂ) := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have hsα1_ne : s ≠ (α : ℂ) - 1 := fun h ↦ by
    have := congrArg Complex.re h; simp at this; linarith
  have heven : ∀ x : EuclideanSpace ℝ (Fin 1), f (-x) = f x :=
    fun x ↦ (isRadial_iff _).mp hrad (-x) x (norm_neg x)
  have hcor := mellin_rieszDeriv_eq hα0 hα2 f heven hs0 hs1 hsα_ne hsα1_ne
  have hcos_sa : Complex.cos ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) ≠ 0 := by
    intro hcos
    rw [Complex.cos_eq_zero_iff] at hcos
    obtain ⟨k, hk⟩ := hcos
    have hre := congrArg Complex.re hk
    simp only [Complex.mul_re, Complex.div_ofNat_re, Complex.ofReal_re, Complex.re_ofNat,
      Complex.div_ofNat_im, Complex.ofReal_im, zero_div, mul_zero, sub_zero, Complex.sub_re,
      Complex.add_re, Complex.intCast_re, Complex.im_ofNat, Complex.one_re] at hre
    have hk_eq : s.re - α = 2 * (k : ℝ) + 1 :=
      mul_left_cancel₀ Real.pi_pos.ne'
        (by linarith : Real.pi * (s.re - α) = Real.pi * (2 * (k : ℝ) + 1))
    rcases le_or_gt k (-2) with hk2 | hk2
    · have : (k : ℝ) ≤ -2 := by exact_mod_cast hk2
      linarith
    · have : (-1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast Int.add_one_le_iff.mp hk2
      linarith
  have hfac := riesz_gamma_factor_eq_sin_ratio_mul_caputo_factor
    (sin_half_pi_ne_zero_of_re_Ioo hs0 hs1) (cos_half_pi_ne_zero_of_re_Ioo hs0 hs1) hcos_sa
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      rcases le_or_gt m 1 with hm1 | hm2
      · have : (m : ℝ) ≤ 1 := by exact_mod_cast hm1
        linarith
      · have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith)
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
    (fun m hm ↦ by
      have hre := congrArg Complex.re hm; simp at hre
      have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m; linarith)
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  let η₁ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ ψ
  let η₂ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ η₁
  have hprof : φ = radialProfile (by decide : 0 < 1) f := single_zero_eq_radialProfile f
  have hψ_coe : (ψ : ℝ → ℂ) = φ := (coe_radialProfileCLM _ f).trans hprof.symm
  have hη₂_coe : (η₂ : ℝ → ℂ) = iteratedDeriv 2 φ := by
    ext y
    dsimp only [η₂, η₁]
    rw [SchwartzMap.derivCLM_apply, iteratedDeriv_succ, iteratedDeriv_one]
    congr 1; ext u; rw [SchwartzMap.derivCLM_apply, hψ_coe]
  have hcap_eq : caputoDerivOrder 2 α 0 φ = riemannLiouvilleIntegral (2 - α) 0 (η₂ : ℝ → ℂ) := by
    ext r; rw [caputoDerivOrder_def, Nat.cast_two, hη₂_coe]
  have harg2 : s + ((2 - α : ℝ) : ℂ) = s - (α : ℂ) + 2 := by push_cast; ring
  have hconv2 : MellinConvergent (η₂ : ℝ → ℂ) (s + ((2 - α : ℝ) : ℂ)) :=
    mellinConvergent_schwartz_of_re_pos η₂ (by simp; linarith)
  have hrl := mellin_riemannLiouvilleIntegral (by linarith : 0 < 2 - α)
    (η₂.continuous.aestronglyMeasurable.mono_measure Measure.restrict_le_self)
    (by linarith) hconv2
  have hw_re : -2 < (s - (α : ℂ)).re := by simp; linarith
  have hw_ne : s - (α : ℂ) ≠ 0 := sub_ne_zero.mpr hsα_ne
  have hm2 := mellin_iteratedDeriv_two_radial_eq_mul_mero f hrad hw_re hw_ne
  set z : ℂ := (α : ℂ) - 1 - s
  have hz_re : 0 < z.re := by dsimp [z]; simp; linarith
  have hz_ne : z ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_re] at hz_re; exact lt_irrefl 0 hz_re
  have hz1_re : 0 < (z + 1).re := by simp; linarith
  have hz1_ne : z + 1 ≠ 0 := fun h0 ↦ by
    rw [h0, Complex.zero_re] at hz1_re; exact lt_irrefl 0 hz1_re
  have hz_eq1 : 1 - (s - (α : ℂ) + 2) = z := by dsimp [z]; ring
  have hz_eq2 : 1 - (s - (α : ℂ)) = z + 1 + 1 := by dsimp [z]; ring
  have hG_rec : Complex.Gamma (1 - (s - (α : ℂ))) =
      (s - (α : ℂ)) * (s - (α : ℂ) + 1) * Complex.Gamma z := by
    rw [hz_eq2, Complex.Gamma_add_one (z + 1) hz1_ne, Complex.Gamma_add_one z hz_ne]
    dsimp [z]; ring
  have hcap : mellin (caputoDerivOrder 2 α 0 φ) s =
      (Complex.Gamma (1 - (s - (α : ℂ))) / Complex.Gamma (1 - s)) *
        mellinRadialMero ψ (s - (α : ℂ)) := by
    rw [hcap_eq, hrl, harg2, hz_eq1, hm2, hG_rec]
    ring
  rw [hcor, hfac, mul_assoc, ← hcap]

/-- **Remark `\ref{rem:RRL}` (`\eqref{eq:RRL}`, order `0 < α < 1`, ceiling `m = 1`)**:
for a radial Schwartz function `f` on `ℝ` (`n = 1`) vanishing at `0` (`f 0 = 0`) and `0 < s.re < α`,
`\mathcal{M}(\mathcal{D}_x^\alpha f)(s) = -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}
\mathcal{M}({}^{RL} D_{0^+}^{1, \alpha} f)(s)`. -/
theorem mellin_rieszDeriv_eq_sin_ratio_riemannLiouville {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    (hf0 : f 0 = 0)
    {s : ℂ} (hs0 : 0 < s.re) (hsα : s.re < α) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    mellin (fun r : ℝ ↦ rieszDeriv α φ r) s =
      -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
          Complex.sin ((Real.pi : ℂ) / 2 * s)) *
        mellin (riemannLiouvilleDerivOrder 1 α 0 φ) s := by
  intro φ
  rw [mellin_rieszDeriv_eq_sin_ratio_caputo hα0 hα1 f hrad hs0 hsα]
  congr 1
  rw [mellin, mellin]
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  have hψ_coe : (ψ : ℝ → ℂ) = φ :=
    (coe_radialProfileCLM _ f).trans (single_zero_eq_radialProfile f).symm
  have hφ_cd : ContDiff ℝ 1 φ := by rw [← hψ_coe]; exact ψ.smooth'.of_le (by simp)
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
    le_rfl (by simpa using hα0) (by simpa using hα1) hr hφ_cd fun j hj ↦ by
      interval_cases j
      have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
        ext i; simp [EuclideanSpace.single]
      simp [φ, h0, hf0]]

/-- **Remark `\ref{rem:RRL}` (`\eqref{eq:RRL}`, order `1 < α < 2`, ceiling `m = 2`)**:
for a radial Schwartz function `f` on `ℝ` (`n = 1`) vanishing at `0` (`f 0 = 0`) and
`0 < s.re < α - 1`,
`\mathcal{M}(\mathcal{D}_x^\alpha f)(s) = -\frac{\sin[\pi(s - \alpha)/2]}{\sin(\pi s / 2)}
\mathcal{M}({}^{RL} D_{0^+}^{2, \alpha} f)(s)`. -/
theorem mellin_rieszDeriv_eq_sin_ratio_riemannLiouville_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    (hf0 : f 0 = 0)
    {s : ℂ} (hs0 : 0 < s.re) (hsα1 : s.re < α - 1) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    mellin (fun r : ℝ ↦ rieszDeriv α φ r) s =
      -(Complex.sin ((Real.pi : ℂ) / 2 * (s - (α : ℂ))) /
          Complex.sin ((Real.pi : ℂ) / 2 * s)) *
        mellin (riemannLiouvilleDerivOrder 2 α 0 φ) s := by
  intro φ
  rw [mellin_rieszDeriv_eq_sin_ratio_caputo_two hα1 hα2 f hrad hs0 hsα1]
  congr 1
  rw [mellin, mellin]
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  have hprof : φ = radialProfile (by decide : 0 < 1) f := single_zero_eq_radialProfile f
  have hψ_coe : (ψ : ℝ → ℂ) = φ := (coe_radialProfileCLM _ f).trans hprof.symm
  have hφ_cd : ContDiff ℝ 2 φ := by rw [← hψ_coe]; exact ψ.smooth'.of_le (by simp)
  have hd1_zero : iteratedDeriv 1 φ 0 = 0 := by
    rw [hprof, ← coe_radialProfileCLM (by decide : 0 < 1) f]
    simpa using even_iteratedDeriv_odd_zero (radialProfileCLM_even (by decide : 0 < 1) hrad) 0
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  rw [MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
    (by decide : 1 ≤ 2) (by norm_num; linarith) (by norm_num; linarith) hr hφ_cd fun j hj ↦ by
      interval_cases j
      · have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
          ext i; simp [EuclideanSpace.single]
        simp [φ, h0, hf0]
      · exact hd1_zero]

end CaputoRieszRatio

/-! ### Theorems `\ref{Th:DRDC}` & `\ref{Th:DRDRL}` and corollaries -/

section KernelTheorems

private lemma continuousOn_rieszDeriv_Ioi {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) :
    ContinuousOn (fun r : ℝ ↦
      rieszDeriv α (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r)
      (Ioi 0) := by
  have hsingle : ∀ r : ℝ,
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))) r =
        EuclideanSpace.single (0 : Fin 1) r := fun r ↦ by
    ext i; fin_cases i; simp
  have hcont_fl : Continuous (fun r : ℝ ↦ fractionalLaplacian α f (EuclideanSpace.single 0 r)) := by
    have hc := (continuous_fractionalLaplacian hα0 f).comp
      ((ContinuousLinearMap.id ℝ ℝ).smulRight
        (EuclideanSpace.single (0 : Fin 1) (1 : ℝ))).continuous
    simpa only [Function.comp_def, hsingle] using hc
  refine hcont_fl.continuousOn.congr fun r _ ↦ ?_
  exact rieszDeriv_eq_fractionalLaplacian_one hα0 hα2 f r

private lemma mellinConvergent_rieszDeriv_of_re_Ioo {α : ℝ} (hα0 : 0 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) :
    MellinConvergent (fun r : ℝ ↦
      rieszDeriv α (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r)
      s := by
  have hn : 0 < 1 := by decide
  have heq : EqOn (fun r : ℝ ↦
      rieszDeriv α (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r)
      (radialProfile hn (fractionalLaplacian α f)) (Ioi 0) := by
    intro r (hr : 0 < r)
    dsimp only
    rw [rieszDeriv_eq_fractionalLaplacian_one hα0 hα2 f r, radialProfile_apply]
    have hnorm_eq : ‖EuclideanSpace.single (0 : Fin 1) r‖ = ‖r • radialUnitVec 1 hn‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, norm_radialUnitVec hn, mul_one]
      simp [hr.le]
    exact (isRadial_iff _).mp hrad.fractionalLaplacian _ _ hnorm_eq
  rw [MellinConvergent, ← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · obtain ⟨C, _, hC⟩ := bounded_fractionalLaplacian hα0 f
    have hdom : IntegrableOn (fun r : ℝ ↦ C * r ^ (s.re - 1)) (Ioc 0 1) :=
      (intervalIntegral.intervalIntegrable_rpow' (by linarith)).1.const_mul C
    have hcont_int : ContinuousOn (fun r : ℝ ↦
        (r : ℂ) ^ (s - 1) •
          rieszDeriv α
            (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r)
        (Ioi 0) :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun _ (hr : 0 < _) ↦
        Or.inl (by simpa using hr)).smul (continuousOn_rieszDeriv_Ioi hα0 hα2 f)
    refine hdom.mono' (hcont_int.aestronglyMeasurable measurableSet_Ioi |>.mono_set
      Ioc_subset_Ioi_self) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    rw [norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hr.1, Complex.sub_re, Complex.one_re,
      rieszDeriv_eq_fractionalLaplacian_one hα0 hα2 f r, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC _) (Real.rpow_nonneg hr.1.le _)
  · have hint_rad : IntegrableOn (radialProfile hn (fractionalLaplacian α f)) (Ioi 0) := by
      have h1 := (integrable_radial_iff hn hrad.fractionalLaplacian).mp
        (integrable_fractionalLaplacian hα0 hα2 f)
      simpa [radialProfile_def] using h1
    have hcont_int : ContinuousOn (fun r : ℝ ↦
        (r : ℂ) ^ (s - 1) •
          rieszDeriv α
            (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r)
        (Ioi 0) :=
      (Complex.continuous_ofReal.continuousOn.cpow_const fun _ (hr : 0 < _) ↦
        Or.inl (by simpa using hr)).smul (continuousOn_rieszDeriv_Ioi hα0 hα2 f)
    refine ((hint_rad.mono_set (Ioi_subset_Ioi zero_le_one)).norm).mono'
      (hcont_int.aestronglyMeasurable measurableSet_Ioi |>.mono_set
        (Ioi_subset_Ioi zero_le_one)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr1 : 1 < r)
    have hr0 : 0 < r := zero_lt_one.trans hr1
    have hval : rieszDeriv α
        (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r =
        radialProfile hn (fractionalLaplacian α f) r := heq hr0
    rw [hval, norm_smul, Complex.norm_cpow_eq_rpow_re_of_pos hr0, Complex.sub_re, Complex.one_re]
    have hpow_le : r ^ (s.re - 1) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos hr1.le (by linarith)
    calc r ^ (s.re - 1) * ‖radialProfile hn (fractionalLaplacian α f) r‖
        ≤ 1 * ‖radialProfile hn (fractionalLaplacian α f) r‖ :=
          mul_le_mul_of_nonneg_right hpow_le (norm_nonneg _)
      _ = ‖radialProfile hn (fractionalLaplacian α f) r‖ := one_mul _

/-- **Theorem `\ref{Th:DRDC}` (`\eqref{eq:DRDC}`, order `0 < α < 1`, ceiling `m = 1`)**:
for any radial Schwartz function `f` on `ℝ` (`n = 1`),
`\mathcal{D}_x^\alpha \phi(r) = (\mathcal{K}_\alpha({}^C D_{0^+}^{1, \alpha} \phi))(r)`
for all `r > 0`. -/
theorem rieszDeriv_eq_kernel_caputo {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ)) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    EqOn (fun r : ℝ ↦ rieszDeriv α φ r) (mellinKernelOp α (caputoDerivOrder 1 α 0 φ)) (Ioi 0) := by
  intro φ
  have hα2 : α < 2 := by linarith
  have hdec := hasMellinKernelDecay_caputoDerivOrder_one_schwartz hα0 hα1 f
  let σ : ℝ := α / 2
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hσα : σ < α := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by linarith
  have hconv_lhs : MellinConvergent (fun r : ℝ ↦ rieszDeriv α φ r) (σ : ℂ) :=
    mellinConvergent_rieszDeriv_of_re_Ioo hα0 hα2 f hrad (by simpa using hσ0) (by simpa using hσ1)
  have hconv_rhs : MellinConvergent (mellinKernelOp α (caputoDerivOrder 1 α 0 φ)) (σ : ℂ) :=
    (hdec.mellin_mellinKernelOp α (by simpa using hσ0) (by simpa using hσα)).1
  refine MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hconv_lhs hconv_rhs
    (continuousOn_rieszDeriv_Ioi hα0 hα2 f) (hdec.continuousOn_mellinKernelOp α) fun y ↦ ?_
  let s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hs0 : 0 < s.re := by simp [s, hσ0]
  have hsα : s.re < α := by simp [s, hσα]
  rw [mellin_rieszDeriv_eq_sin_ratio_caputo hα0 hα1 f hrad hs0 hsα,
    (hdec.mellin_mellinKernelOp α hs0 hsα).2]

/-- **Theorem `\ref{Th:DRDC}` (`\eqref{eq:DRDC}`, order `1 < α < 2`, ceiling `m = 2`)**:
for any radial Schwartz function `f` on `ℝ` (`n = 1`),
`\mathcal{D}_x^\alpha \phi(r) = (\mathcal{K}_\alpha({}^C D_{0^+}^{2, \alpha} \phi))(r)`
for all `r > 0`. -/
theorem rieszDeriv_eq_kernel_caputo_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ)) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    EqOn (fun r : ℝ ↦ rieszDeriv α φ r) (mellinKernelOp α (caputoDerivOrder 2 α 0 φ)) (Ioi 0) := by
  intro φ
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hdec := hasMellinKernelDecay_caputoDerivOrder_two_schwartz hα1 hα2 f
  let σ : ℝ := (α - 1) / 2
  have hσ0 : 0 < σ := by dsimp [σ]; linarith
  have hσα1 : σ < α - 1 := by dsimp [σ]; linarith
  have hσ1 : σ < 1 := by linarith
  have hconv_lhs : MellinConvergent (fun r : ℝ ↦ rieszDeriv α φ r) (σ : ℂ) :=
    mellinConvergent_rieszDeriv_of_re_Ioo hα0 hα2 f hrad (by simpa using hσ0) (by simpa using hσ1)
  have hconv_rhs : MellinConvergent (mellinKernelOp α (caputoDerivOrder 2 α 0 φ)) (σ : ℂ) :=
    (hdec.mellin_mellinKernelOp α (by simpa using hσ0) (by simpa using hσα1)).1
  refine MeasureTheory.eqOn_Ioi_of_mellin_vertical_eq hconv_lhs hconv_rhs
    (continuousOn_rieszDeriv_Ioi hα0 hα2 f) (hdec.continuousOn_mellinKernelOp α) fun y ↦ ?_
  let s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  have hs0 : 0 < s.re := by simp [s, hσ0]
  have hsα1 : s.re < α - 1 := by simp [s, hσα1]
  rw [mellin_rieszDeriv_eq_sin_ratio_caputo_two hα1 hα2 f hrad hs0 hsα1,
    (hdec.mellin_mellinKernelOp α hs0 hsα1).2]

private lemma hasDerivAt_second_diff_div_id {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (x z : ℝ)
    (hz : z ≠ 0) :
    HasDerivAt (fun t : ℝ ↦ (f (x + t) - 2 * f x + f (x - t)) / (t : ℂ))
      (((deriv f (x + z) - deriv f (x - z)) * (z : ℂ) -
          (f (x + z) - 2 * f x + f (x - z))) / ((z : ℂ) ^ 2)) z := by
  have hf1 : Differentiable ℝ f := hf.differentiable (by norm_num)
  have hadd : HasDerivAt (fun t : ℝ ↦ x + t) 1 z := by
    simpa using (hasDerivAt_id z).const_add x
  have hsub : HasDerivAt (fun t : ℝ ↦ x - t) (-1) z := by
    simpa using (hasDerivAt_id z).const_sub x
  have hd_plus : HasDerivAt (fun t : ℝ ↦ f (x + t)) (deriv f (x + z)) z := by
    have h1 := (hf1 (x + z)).hasDerivAt.scomp z hadd
    dsimp only [Function.comp_def] at h1
    simpa only [one_smul] using h1
  have hd_minus : HasDerivAt (fun t : ℝ ↦ f (x - t)) (-deriv f (x - z)) z := by
    have h1 := (hf1 (x - z)).hasDerivAt.scomp z hsub
    dsimp only [Function.comp_def] at h1
    simpa only [neg_smul, one_smul] using h1
  have hd_num : HasDerivAt (fun t : ℝ ↦ f (x + t) - 2 * f x + f (x - t))
      (deriv f (x + z) - deriv f (x - z)) z := by
    convert (hd_plus.sub (hasDerivAt_const z (2 * f x))).add hd_minus using 1
    ring
  have hd_den : HasDerivAt (fun t : ℝ ↦ (t : ℂ)) 1 z := Complex.ofRealCLM.hasDerivAt
  have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz
  convert hd_num.div hd_den hz_c using 1
  ring

private lemma norm_second_diff_le_of_contDiff_two {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    {x z M : ℝ} (hM : ∀ y ∈ Icc (x - z) (x + z), ‖iteratedDeriv 2 f y‖ ≤ M) (hz : 0 ≤ z) :
    ‖f (x + z) - 2 * f x + f (x - z)‖ ≤ 2 * M * z ^ 2 := by
  have hf1 : ContDiff ℝ 1 f := hf.of_le (by norm_num)
  have hf' : Differentiable ℝ (deriv f) := by
    rw [← iteratedDeriv_one]
    exact hf.differentiable_iteratedDeriv 1 (by norm_num)
  let g : ℝ → ℂ := fun t ↦ f (x + t) - 2 * f x + f (x - t)
  let g' : ℝ → ℂ := fun t ↦ deriv f (x + t) - deriv f (x - t)
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hadd : HasDerivAt (fun s : ℝ ↦ x + s) 1 t := by
      simpa using (hasDerivAt_id t).const_add x
    have hsub : HasDerivAt (fun s : ℝ ↦ x - s) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub x
    have hd1 : HasDerivAt (fun s : ℝ ↦ f (x + s)) (deriv f (x + t)) t := by
      have h1 := (hf1.differentiable one_ne_zero (x + t)).hasDerivAt.scomp t hadd
      dsimp only [Function.comp_def] at h1
      simpa only [one_smul] using h1
    have hd2 : HasDerivAt (fun s : ℝ ↦ f (x - s)) (-deriv f (x - t)) t := by
      have h1 := (hf1.differentiable one_ne_zero (x - t)).hasDerivAt.scomp t hsub
      dsimp only [Function.comp_def] at h1
      simpa only [neg_smul, one_smul] using h1
    convert (hd1.sub (hasDerivAt_const t (2 * f x))).add hd2 using 1
    dsimp only [g']; ring
  have hg'_bound : ∀ t ∈ Icc (0 : ℝ) z, ‖g' t‖ ≤ (2 * M) * t := fun t ⟨ht, htz⟩ ↦ by
    have hdiff_g' : ∀ s ∈ Icc (0 : ℝ) t, HasDerivWithinAt g'
        (iteratedDeriv 2 f (x + s) + iteratedDeriv 2 f (x - s)) (Icc 0 t) s := fun s _ ↦ by
      have hadd : HasDerivAt (fun u : ℝ ↦ x + u) 1 s := by
        simpa using (hasDerivAt_id s).const_add x
      have hsub : HasDerivAt (fun u : ℝ ↦ x - u) (-1) s := by
        simpa using (hasDerivAt_id s).const_sub x
      have hp : HasDerivAt (fun u : ℝ ↦ deriv f (x + u)) (iteratedDeriv 2 f (x + s)) s := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        have h1 := (hf' (x + s)).hasDerivAt.scomp s hadd
        dsimp only [Function.comp_def] at h1
        simpa only [one_smul] using h1
      have hm : HasDerivAt (fun u : ℝ ↦ deriv f (x - u)) (-iteratedDeriv 2 f (x - s)) s := by
        rw [iteratedDeriv_succ', iteratedDeriv_one]
        have h1 := (hf' (x - s)).hasDerivAt.scomp s hsub
        dsimp only [Function.comp_def] at h1
        simpa only [neg_smul, one_smul] using h1
      convert (hp.sub hm).hasDerivWithinAt using 1
      ring
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * M) hdiff_g'
      (fun s hs ↦ (norm_add_le _ _).trans
        (by linarith [hM (x + s) ⟨by linarith [hs.1, hz], by linarith [hs.2, htz]⟩,
          hM (x - s) ⟨by linarith [hs.2, htz], by linarith [hs.1, hz]⟩]))
      (convex_Icc 0 t) (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht)
    have hg'0 : g' 0 = 0 := by simp [g']
    rw [hg'0, sub_zero, sub_zero, Real.norm_of_nonneg ht] at hmvt
    exact hmvt
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x ⟨by linarith, by linarith⟩)
  have hmvt_g := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 2 * M * z)
    (fun t _ ↦ (hg_deriv t).hasDerivWithinAt)
    (fun t ht ↦ (hg'_bound t ht).trans
      (mul_le_mul_of_nonneg_left ht.2 (by positivity)))
    (convex_Icc 0 z) (left_mem_Icc.mpr hz) (right_mem_Icc.mpr hz)
  have hg0 : g 0 = 0 := by simp [g]; ring
  rw [hg0, sub_zero, sub_zero, Real.norm_of_nonneg hz] at hmvt_g
  calc ‖g z‖ ≤ 2 * M * z * z := hmvt_g
    _ = 2 * M * z ^ 2 := by ring

/-- **Hilbert transform corollary (`\eqref{eq:hilbert}`)**: for every `C²` function `f : ℝ → ℂ`
satisfying mild boundedness and derivative decay `∃ C, (∀ y, ‖f y‖ ≤ C) ∧ (∀ y, |y| * ‖f' y‖ ≤ C)`
(covering Schwartz functions, compactly supported `C²` functions, and Feller's Cauchy density
`(1 + y^2)⁻¹`) and every `x : ℝ`,
`\mathcal{D}_x^1 f(x) = -\mathcal{H}(f')(x) = -\frac{1}{\pi}\frac{d}{dx}
  \int_{-\infty}^{+\infty} \frac{f(y)}{x - y}\,dy`. -/
theorem rieszDeriv_one_eq_neg_hilbert_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hdec : ∃ C : ℝ, (∀ y : ℝ, ‖f y‖ ≤ C) ∧ (∀ y : ℝ, |y| * ‖deriv f y‖ ≤ C)) (x : ℝ) :
    rieszDeriv 1 f x = -Complex.hilbertTransformPV (deriv f) x := by
  obtain ⟨C, hCf, hCf'⟩ := hdec
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hCf x)
  have hf_succ : ContDiff ℝ ((1 : ℕ∞) + 1) f := by
    convert hf using 1
    norm_num
  have hf1 : ContDiff ℝ 1 (deriv f) := (contDiff_succ_iff_deriv.mp hf_succ).2.2
  rw [rieszDeriv_def, hilbertTransformPV_eq_folded_integral_of_inv_decay hf1 hC0 hCf' x]
  have hconst : ((Real.Gamma (1 + 1) / Real.pi * Real.sin (Real.pi * 1 / 2) : ℝ) : ℂ) =
      (Real.pi : ℂ)⁻¹ := by
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, mul_one, Real.sin_pi_div_two, mul_one,
      one_div, Complex.ofReal_inv]
  rw [hconst, ← mul_neg, ← integral_neg]
  congr 1
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((hf.continuous_iteratedDeriv 2 le_rfl).continuousOn (s := Icc (x - 1) (x + 1)))
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x ⟨by linarith, by linarith⟩)
  let g : ℝ → ℂ := fun z ↦ f (x + z) - 2 * f x + f (x - z)
  let F₁ : ℝ → ℂ := fun z ↦ g z / ((z ^ (1 + (1 : ℝ)) : ℝ) : ℂ)
  let F₂ : ℝ → ℂ := fun z ↦ -((deriv f (x - z) - deriv f (x + z)) / (z : ℂ))
  have hg_bound : ∀ z : ℝ, ‖g z‖ ≤ 4 * C := fun z ↦ by
    calc ‖g z‖ ≤ ‖f (x + z) - 2 * f x‖ + ‖f (x - z)‖ := norm_add_le _ _
      _ ≤ (‖f (x + z)‖ + ‖2 * f x‖) + ‖f (x - z)‖ := by gcongr; exact norm_sub_le _ _
      _ ≤ (C + 2 * C) + C := by
          rw [norm_mul, Complex.norm_ofNat]
          linarith [hCf (x + z), hCf x, hCf (x - z)]
      _ = 4 * C := by ring
  have hF₁_int : IntegrableOn F₁ (Ioi 0) := by
    have hcont : ContinuousOn F₁ (Ioi 0) := by
      have hg_cont : Continuous g :=
        ((hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).add
          (hf.continuous.comp (continuous_const.sub continuous_id))
      refine hg_cont.continuousOn.div ?_ fun z (hz : 0 < z) ↦
        Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hz _).ne'
      exact Complex.continuous_ofReal.continuousOn.comp
        (continuousOn_id.rpow_const fun _ (hz : 0 < _) ↦ Or.inl hz.ne') (mapsTo_univ _ _)
    have h1 : IntegrableOn (fun _ : ℝ ↦ 2 * M) (Ioc 0 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have h2 : IntegrableOn (fun z : ℝ ↦ (4 * C) * z ^ (-2 : ℝ)) (Ioi 1) :=
      (integrableOn_Ioi_rpow_of_lt (by norm_num) zero_lt_one).const_mul _
    rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
    refine IntegrableOn.union ?_ ?_
    · refine h1.mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi |>.mono_set Ioc_subset_Ioi_self) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      dsimp only [F₁]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz.1.le _),
        show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]
      exact (div_le_iff₀ (sq_pos_of_pos hz.1)).mpr
        (norm_second_diff_le_of_contDiff_two hf
          (fun y hy ↦ hM y ⟨by linarith [hy.1, hz.2], by linarith [hy.2, hz.2]⟩) hz.1.le)
    · refine h2.mono'
        (hcont.aestronglyMeasurable measurableSet_Ioi |>.mono_set (Ioi_subset_Ioi zero_le_one)) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 1 < z)
      have hz0 : 0 < z := zero_lt_one.trans hz
      dsimp only [F₁]
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg hz0.le _),
        show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast,
        show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hz0.le, Real.rpow_natCast,
        div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hg_bound z) (inv_nonneg.mpr (sq_nonneg z))
  have hF₂_int : IntegrableOn F₂ (Ioi 0) :=
    (integrableOn_folded_Ioi_of_inv_decay hf1 hC0 hCf' x).neg
  have hdiff_int : IntegrableOn (fun z : ℝ ↦ F₂ z - F₁ z) (Ioi 0) := hF₂_int.sub hF₁_int
  have hsub_eq : ∀ z : ℝ, 0 < z →
      F₂ z - F₁ z =
        ((deriv f (x + z) - deriv f (x - z)) * (z : ℂ) -
          (f (x + z) - 2 * f x + f (x - z))) / ((z : ℂ) ^ 2) := by
    intro z hz
    dsimp only [F₂, F₁, g]
    have hz_c : (z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
    have hpow : (((z ^ (1 + (1 : ℝ)) : ℝ) : ℂ)) = (z : ℂ) ^ 2 := by
      rw [show (1 : ℝ) + 1 = (2 : ℕ) by norm_num, Real.rpow_natCast, Complex.ofReal_pow]
    rw [hpow]
    field_simp [hz_c]
    ring
  have hab_eval : ∀ a b : ℝ, 0 < a → a < b →
      (∫ z in Ioc a b, (F₂ z - F₁ z)) = g b / (b : ℂ) - g a / (a : ℂ) := by
    intro a b ha hab
    rw [← intervalIntegral.integral_of_le hab.le]
    have hcongr : ∀ z ∈ uIcc a b,
        F₂ z - F₁ z =
          ((deriv f (x + z) - deriv f (x - z)) * (z : ℂ) -
            (f (x + z) - 2 * f x + f (x - z))) / ((z : ℂ) ^ 2) := by
      intro z hz
      rw [uIcc_of_le hab.le] at hz
      exact hsub_eq z (ha.trans_le hz.1)
    rw [intervalIntegral.integral_congr hcongr]
    have hcont_d : ContinuousOn (fun z : ℝ ↦
        ((deriv f (x + z) - deriv f (x - z)) * (z : ℂ) -
          (f (x + z) - 2 * f x + f (x - z))) / ((z : ℂ) ^ 2)) (uIcc a b) := by
      rw [uIcc_of_le hab.le]
      refine (((((hf1.continuous.comp (continuous_const.add continuous_id)).sub
        (hf1.continuous.comp (continuous_const.sub continuous_id))).mul
        Complex.continuous_ofReal).sub
        (((hf.continuous.comp (continuous_const.add continuous_id)).sub continuous_const).add
          (hf.continuous.comp (continuous_const.sub continuous_id)))).continuousOn).div
        (Complex.continuous_ofReal.pow 2).continuousOn fun z hz ↦
          pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr (ha.trans_le hz.1).ne')
    have hderiv_uIcc : ∀ z ∈ uIcc a b,
        HasDerivAt (fun t : ℝ ↦ (f (x + t) - 2 * f x + f (x - t)) / (t : ℂ))
          (((deriv f (x + z) - deriv f (x - z)) * (z : ℂ) -
            (f (x + z) - 2 * f x + f (x - z))) / ((z : ℂ) ^ 2)) z := by
      intro z hz
      rw [uIcc_of_le hab.le] at hz
      exact hasDerivAt_second_diff_div_id hf x z (ha.trans_le hz.1).ne'
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_uIcc hcont_d.intervalIntegrable
  have hlim_b : ∀ b : ℝ, 0 < b →
      (∫ z in Ioc 0 b, (F₂ z - F₁ z)) = g b / (b : ℂ) := by
    intro b hb
    have hdom_b : IntegrableOn (fun z : ℝ ↦ F₂ z - F₁ z) (Ioc 0 b) :=
      hdiff_int.mono_set Ioc_subset_Ioi_self
    have htend_int : Tendsto
        (fun a : ℝ ↦ ∫ z in Ioc 0 b, (Ioc a b).indicator (fun w ↦ F₂ w - F₁ w) z)
        (𝓝[>] 0) (𝓝 (∫ z in Ioc 0 b, (F₂ z - F₁ z))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ ‖F₂ z - F₁ z‖)
        (Eventually.of_forall fun _ ↦ hdom_b.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hdom_b.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsGT hz.1] with a ha
      exact (indicator_of_mem (mem_Ioc.mpr ⟨ha.2, (mem_Ioc.mp hz).2⟩) (fun w ↦ F₂ w - F₁ w)).symm
    have htend_rhs : Tendsto (fun a : ℝ ↦ g b / (b : ℂ) - g a / (a : ℂ))
        (𝓝[>] 0) (𝓝 (g b / (b : ℂ) - 0)) := by
      refine tendsto_const_nhds.sub ?_
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have hid0 : Tendsto (fun a : ℝ ↦ a) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have htend_lin : Tendsto (fun a : ℝ ↦ (2 * M) * a) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using hid0.const_mul (2 * M)
      refine squeeze_zero_norm' ?_ htend_lin
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with a ha
      have ha0 : 0 < a := ha.1
      rw [norm_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg ha0.le]
      have hb2 := norm_second_diff_le_of_contDiff_two hf
        (fun y hy ↦ hM y ⟨by linarith [hy.1, ha.2], by linarith [hy.2, ha.2]⟩) ha0.le
      calc ‖g a‖ / a ≤ (2 * M * a ^ 2) / a := by gcongr
        _ = 2 * M * a := by field_simp [ha0.ne']
    have hev_a :
        (fun a : ℝ ↦ ∫ z in Ioc 0 b, (Ioc a b).indicator (fun w ↦ F₂ w - F₁ w) z) =ᶠ[𝓝[>] 0]
        fun a : ℝ ↦ g b / (b : ℂ) - g a / (a : ℂ) := by
      filter_upwards [Ioo_mem_nhdsGT hb] with a ha
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr (Ioc_subset_Ioc_left ha.1.le),
        hab_eval a b ha.1 ha.2]
    rw [sub_zero] at htend_rhs
    exact tendsto_nhds_unique (htend_int.congr' hev_a) htend_rhs
  have hzero_all : (∫ z in Ioi (0 : ℝ), (F₂ z - F₁ z)) = 0 := by
    have htend_b : Tendsto
        (fun b : ℝ ↦ ∫ z in Ioi (0 : ℝ), (Ioc 0 b).indicator (fun w ↦ F₂ w - F₁ w) z)
        atTop (𝓝 (∫ z in Ioi (0 : ℝ), (F₂ z - F₁ z))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z ↦ ‖F₂ z - F₁ z‖)
        (Eventually.of_forall fun _ ↦ hdiff_int.aestronglyMeasurable.indicator measurableSet_Ioc)
        (Eventually.of_forall fun _ ↦ Eventually.of_forall fun _ ↦ norm_indicator_le_norm_self _ _)
        hdiff_int.norm ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with z (hz : 0 < z)
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop z] with b hb
      exact (indicator_of_mem (mem_Ioc.mpr ⟨hz, hb.le⟩) (fun w ↦ F₂ w - F₁ w)).symm
    have htend_gb : Tendsto (fun b : ℝ ↦ g b / (b : ℂ)) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have htend_inv : Tendsto (fun b : ℝ ↦ (4 * C) * b⁻¹) atTop (𝓝 0) := by
        simpa using tendsto_inv_atTop_zero.const_mul (4 * C)
      refine squeeze_zero_norm' ?_ htend_inv
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [norm_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hb.le, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (hg_bound b) (inv_nonneg.mpr hb.le)
    have hev_b :
        (fun b : ℝ ↦ ∫ z in Ioi (0 : ℝ), (Ioc 0 b).indicator (fun w ↦ F₂ w - F₁ w) z) =ᶠ[atTop]
        fun b : ℝ ↦ g b / (b : ℂ) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with b hb
      rw [setIntegral_indicator measurableSet_Ioc, inter_eq_right.mpr Ioc_subset_Ioi_self,
        hlim_b b hb]
    exact tendsto_nhds_unique (htend_b.congr' hev_b) htend_gb
  rw [integral_sub hF₂_int hF₁_int, sub_eq_zero] at hzero_all
  exact hzero_all.symm

private lemma even_deriv_eq_sign_mul_abs {f : ℝ → ℂ} (hf : Differentiable ℝ f)
    (heven : ∀ y : ℝ, f (-y) = f y) (y : ℝ) :
    deriv f y = (Real.sign y : ℂ) * deriv f |y| := by
  have hodd : ∀ t : ℝ, deriv f (-t) = -deriv f t := by
    intro t
    have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) t := by
      simpa using hasDerivAt_neg t
    have hcomp : HasDerivAt (fun u : ℝ ↦ f (-u)) ((-1 : ℝ) • deriv f (-t)) t :=
      (hf (-t)).hasDerivAt.scomp t hneg
    have heq : (fun u : ℝ ↦ f (-u)) = f := funext heven
    rw [heq] at hcomp
    have h1 : (-1 : ℝ) • deriv f (-t) = deriv f t := hcomp.unique (hf t).hasDerivAt
    rw [neg_smul, one_smul] at h1
    calc deriv f (-t) = -(-deriv f (-t)) := (neg_neg _).symm
      _ = -deriv f t := by rw [h1]
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · rw [Real.sign_of_neg hy, abs_of_neg hy, Complex.ofReal_neg, Complex.ofReal_one, neg_one_mul,
      hodd y, neg_neg]
  · have h0 := hodd 0
    rw [neg_zero] at h0
    have hd0 : deriv f 0 = 0 := by
      have : (2 : ℂ) * deriv f 0 = 0 := by linear_combination h0
      exact mul_eq_zero.mp this |>.resolve_left two_ne_zero
    simp [hd0]
  · rw [Real.sign_of_pos hy, abs_of_pos hy, Complex.ofReal_one, one_mul]

/-- **Hilbert transform corollary in kernel form (`\eqref{eq:hilbert}`)**: for every symmetric
(`f(-y) = f(y)`) `C²` function `f : ℝ → ℂ` satisfying mild boundedness and derivative decay
`∃ C, (∀ y, ‖f y‖ ≤ C) ∧ (∀ y, |y| * ‖f' y‖ ≤ C)`,
`\mathcal{D}_x^1 f(x) = (\mathcal{K}_1(f'))(x) =
  -\mathcal{H}(y \mapsto \mathrm{sgn}(y) f'(|y|))(x)`. -/
theorem rieszDeriv_one_eq_kernel_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f)
    (hdec : ∃ C : ℝ, (∀ y : ℝ, ‖f y‖ ≤ C) ∧ (∀ y : ℝ, |y| * ‖deriv f y‖ ≤ C))
    (heven : ∀ y : ℝ, f (-y) = f y) (x : ℝ) :
    rieszDeriv 1 f x = mellinKernelOp 1 (deriv f) x := by
  rw [rieszDeriv_one_eq_neg_hilbert_deriv hf hdec x, mellinKernelOp_one]
  congr 2
  ext y
  exact even_deriv_eq_sign_mul_abs (hf.differentiable (by norm_num)) heven y

/-- **Hilbert transform corollary for 1D Schwartz functions (`\eqref{eq:hilbert}`)**:
for every `f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)` and `x : ℝ`,
`\mathcal{D}_x^1 \phi(x) = -\mathcal{H}(\phi')(x)`. -/
theorem rieszDeriv_one_eq_neg_hilbert_deriv_schwartz
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (x : ℝ) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    rieszDeriv 1 φ x = -Complex.hilbertTransformPV (deriv φ) x := by
  intro φ
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  have hψ_coe : (ψ : ℝ → ℂ) = φ :=
    (coe_radialProfileCLM _ f).trans (single_zero_eq_radialProfile f).symm
  have hφ_cd : ContDiff ℝ 2 φ := by rw [← hψ_coe]; exact ψ.smooth'.of_le (by simp)
  obtain ⟨C₀, _, hC₀⟩ := schwartz_rpow_decay_bound ψ 0
  obtain ⟨C₁, _, hC₁⟩ := schwartz_rpow_decay_bound (SchwartzMap.derivCLM ℂ ℂ ψ) 1
  refine rieszDeriv_one_eq_neg_hilbert_deriv hφ_cd ⟨max C₀ C₁, fun y ↦ ?_, fun y ↦ ?_⟩ x
  · rw [← hψ_coe]
    have hy := hC₀ y
    rw [pow_zero, one_mul] at hy
    exact hy.trans (le_max_left _ _)
  · rw [← hψ_coe]
    have hy := hC₁ y
    rw [pow_one, SchwartzMap.derivCLM_apply] at hy
    exact hy.trans (le_max_right _ _)

/-- **Hilbert transform kernel corollary for radial 1D Schwartz functions (`\eqref{eq:hilbert}`)**:
for every radial `f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)` and `x : ℝ`,
`\mathcal{D}_x^1 \phi(x) = (\mathcal{K}_1(\phi'))(x)`. -/
theorem rieszDeriv_one_eq_kernel_deriv_schwartz
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    (x : ℝ) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    rieszDeriv 1 φ x = mellinKernelOp 1 (deriv φ) x := by
  intro φ
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  have hψ_coe : (ψ : ℝ → ℂ) = φ :=
    (coe_radialProfileCLM _ f).trans (single_zero_eq_radialProfile f).symm
  have hφ_cd : ContDiff ℝ 2 φ := by rw [← hψ_coe]; exact ψ.smooth'.of_le (by simp)
  have heven : ∀ y : ℝ, φ (-y) = φ y := fun y ↦ by
    rw [← hψ_coe]
    exact radialProfileCLM_even (by decide : 0 < 1) hrad y
  rw [rieszDeriv_one_eq_neg_hilbert_deriv_schwartz f x, mellinKernelOp_one]
  congr 2
  ext y
  exact even_deriv_eq_sign_mul_abs (hφ_cd.differentiable (by norm_num)) heven y

/-- **One-dimensional `\alpha = 2` Laplacian identification**:
for `f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)`, `\mathcal{L}_2 f(e_0 r) = \phi''(r)`. -/
theorem fractionalLaplacian_two_one_eq_iteratedDeriv_two
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (r : ℝ) :
    fractionalLaplacian 2 f (EuclideanSpace.single 0 r) =
      iteratedDeriv 2
        (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r := by
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  let η₂ : 𝓢(ℝ, ℂ) := SchwartzMap.derivCLM ℂ ℂ (SchwartzMap.derivCLM ℂ ℂ ψ)
  have hψ_coe : (ψ : ℝ → ℂ) =
      fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y) :=
    (coe_radialProfileCLM _ f).trans (single_zero_eq_radialProfile f).symm
  have hη₂_coe : (η₂ : ℝ → ℂ) = iteratedDeriv 2
      (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) := by
    ext y
    dsimp only [η₂]
    rw [SchwartzMap.derivCLM_apply, iteratedDeriv_succ, iteratedDeriv_one]
    congr 1
    ext z
    rw [SchwartzMap.derivCLM_apply, hψ_coe]
  let e : ℝ ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun y ↦ EuclideanSpace.single 0 y
      invFun := fun v ↦ v 0
      left_inv := fun y ↦ by simp
      right_inv := fun v ↦ by ext i; fin_cases i; simp
      map_add' := fun y₁ y₂ ↦ by ext i; fin_cases i; simp [EuclideanSpace.single]
      map_smul' := fun c y ↦ by ext i; fin_cases i; simp [EuclideanSpace.single]
      norm_map' := fun y ↦ by
        rw [EuclideanSpace.norm_eq, Finset.univ_unique]
        simp [EuclideanSpace.single, Real.sqrt_sq_eq_abs] }
  have he_apply : ∀ y : ℝ, e y = EuclideanSpace.single 0 y := fun _ ↦ rfl
  have hf_comp : (f : EuclideanSpace ℝ (Fin 1) → ℂ) ∘ e = (ψ : ℝ → ℂ) := by
    ext y; simp [he_apply, hψ_coe]
  have hfourier_eq : ∀ ξ : ℝ, 𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) (e ξ) = 𝓕 (ψ : ℝ → ℂ) ξ :=
    fun ξ ↦ by
      rw [← Real.fourier_comp_linearIsometry e (f : EuclideanSpace ℝ (Fin 1) → ℂ) ξ, hf_comp]
  have hsym_eq : ∀ ξ : ℝ,
      -(TauCeti.PDE.fractionalLaplacianSymbol ((2 : ℝ) / 2) (e ξ) : ℂ) *
          𝓕 (f : EuclideanSpace ℝ (Fin 1) → ℂ) (e ξ) =
        𝓕 (η₂ : ℝ → ℂ) ξ := by
    intro ξ
    rw [hfourier_eq, TauCeti.PDE.fractionalLaplacianSymbol_apply, show (2 : ℝ) / 2 = 1 by norm_num,
      e.norm_map, Real.norm_eq_abs]
    have hsq : (2 * Real.pi * |ξ|) ^ (2 * (1 : ℝ)) = (2 * Real.pi * ξ) ^ (2 : ℕ) := by
      rw [mul_one, Real.rpow_two, mul_pow, sq_abs]; ring
    rw [hsq]
    have hd1 := Real.fourier_deriv (ψ.integrable) (ψ.differentiable)
      ((SchwartzMap.derivCLM ℂ ℂ ψ).integrable)
    have hd2 := Real.fourier_deriv ((SchwartzMap.derivCLM ℂ ℂ ψ).integrable)
      ((SchwartzMap.derivCLM ℂ ℂ ψ).differentiable) (η₂.integrable)
    have hcoe1 : (⇑((SchwartzMap.derivCLM ℂ ℂ) ψ)) = deriv (ψ : ℝ → ℂ) := by
      ext y; rw [SchwartzMap.derivCLM_apply]
    rw [hcoe1] at hd2
    have hη₂_f : 𝓕 (η₂ : ℝ → ℂ) ξ = 𝓕 (deriv (deriv (ψ : ℝ → ℂ))) ξ := by
      congr 1 with y
    rw [hη₂_f, hd2, hd1]
    dsimp only
    simp only [smul_eq_mul]
    push_cast
    calc -(((2 * Real.pi * (ξ : ℂ)) ^ 2)) * 𝓕 (ψ : ℝ → ℂ) ξ
        = (2 * Real.pi * Complex.I * (ξ : ℂ)) *
            ((2 * Real.pi * Complex.I * (ξ : ℂ)) * 𝓕 (ψ : ℝ → ℂ) ξ) := by
          have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
          linear_combination -(4 * (Real.pi : ℂ) ^ 2 * (ξ : ℂ) ^ 2 * 𝓕 (ψ : ℝ → ℂ) ξ) * hi2
      _ = _ := rfl
  rw [fractionalLaplacian_def, ← he_apply r,
    ← Real.fourierInv_comp_linearIsometry e _ r, ← hη₂_coe]
  have hcongr : (fun κ : EuclideanSpace ℝ (Fin 1) ↦
      -(TauCeti.PDE.fractionalLaplacianSymbol ((2 : ℝ) / 2) κ : ℂ) * 𝓕 f κ) ∘ e =
      𝓕 (η₂ : ℝ → ℂ) := by
    ext ξ; exact hsym_eq ξ
  have hinv : 𝓕⁻ (𝓕 (η₂ : ℝ → ℂ)) r = η₂ r := by
    have h1 := DFunLike.congr_fun
      (FourierTransform.fourierInv_fourier_eq (F := 𝓢(ℝ, ℂ)) η₂) r
    rwa [SchwartzMap.fourierInv_coe, SchwartzMap.fourier_coe] at h1
  rw [hcongr, hinv]

/-- **Left-hand limit `\alpha \to 2^-` of `\mathcal{D}_x^\alpha \phi(r)`**:
for `f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)` and `r : ℝ`,
`\lim_{\alpha \to 2^-} \mathcal{D}_x^\alpha \phi(r) = \mathcal{L}_2 f(e_0 r) = \phi''(r)`. -/
theorem tendsto_rieszDeriv_nhdsLT_two (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (r : ℝ) :
    Tendsto
      (fun α : ℝ ↦ rieszDeriv α
        (fun y : ℝ ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)) r)
      (𝓝[<] (2 : ℝ)) (𝓝 (fractionalLaplacian 2 f (EuclideanSpace.single 0 r))) := by
  let x : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 r
  let g : ℝ → EuclideanSpace ℝ (Fin 1) → ℂ := fun α κ ↦
    𝐞 (⟪κ, x⟫) • (-(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * (𝓕 f) κ)
  let dom : EuclideanSpace ℝ (Fin 1) → ℝ := fun κ ↦
    (1 + (2 * Real.pi * ‖κ‖) ^ 2) * ‖(𝓕 f) κ‖
  have hdom_int : Integrable dom := by
    have h1 : Integrable (fun κ : EuclideanSpace ℝ (Fin 1) ↦ ‖(𝓕 f) κ‖) :=
      ((𝓕 f).integrable (μ := volume)).norm
    have h2 : Integrable (fun κ : EuclideanSpace ℝ (Fin 1) ↦
        (2 * Real.pi * ‖κ‖) ^ 2 * ‖(𝓕 f) κ‖) := by
      have hi := ((𝓕 f).integrable_pow_mul volume 2).const_mul ((2 * Real.pi) ^ 2)
      refine hi.congr (Eventually.of_forall fun κ ↦ ?_)
      dsimp only
      ring
    refine (h1.add h2).congr (Eventually.of_forall fun κ ↦ ?_)
    dsimp only [Pi.add_apply, dom]; ring
  have htend_fl : Tendsto (fun α : ℝ ↦ fractionalLaplacian α f x) (𝓝[<] (2 : ℝ))
      (𝓝 (fractionalLaplacian 2 f x)) := by
    have hfl_eq : ∀ α : ℝ, fractionalLaplacian α f x = ∫ κ : EuclideanSpace ℝ (Fin 1), g α κ := by
      intro α
      rw [fractionalLaplacian_def, Real.fourierInv_eq]
    simp_rw [hfl_eq]
    refine tendsto_integral_filter_of_dominated_convergence dom
      (Filter.eventually_of_mem (Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)) fun α hα ↦ ?_)
      ?_ hdom_int (Eventually.of_forall fun κ ↦ ?_)
    · have hsym_cont : Continuous fun κ : EuclideanSpace ℝ (Fin 1) ↦
          TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ := by
        simp_rw [TauCeti.PDE.fractionalLaplacianSymbol_apply]
        exact (continuous_const.mul continuous_norm).rpow_const
          fun _ ↦ Or.inr (by linarith [hα.1])
      have hcont : Continuous fun κ : EuclideanSpace ℝ (Fin 1) ↦
          Complex.exp (2 * Real.pi * (⟪κ, x⟫ : ℂ) * Complex.I) *
            (-(TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ : ℂ) * (𝓕 f) κ) := by
        have h1 : Continuous fun κ : EuclideanSpace ℝ (Fin 1) ↦ (𝓕 f) κ := (𝓕 f).continuous
        fun_prop
      refine hcont.aestronglyMeasurable.congr (Eventually.of_forall fun κ ↦ ?_)
      dsimp only [g]
      simp [Circle.smul_def, Real.fourierChar_apply]
    · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with α hα
      refine Eventually.of_forall fun κ ↦ ?_
      dsimp only [g, dom]
      rw [Circle.norm_smul, norm_mul, norm_neg, Complex.norm_real,
        TauCeti.PDE.fractionalLaplacianSymbol_apply,
        Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
      have hpow : (2 * Real.pi * ‖κ‖) ^ (2 * (α / 2)) ≤ 1 + (2 * Real.pi * ‖κ‖) ^ 2 := by
        by_cases hle : 2 * Real.pi * ‖κ‖ ≤ 1
        · have h1 := Real.rpow_le_one (by positivity) hle (by linarith [hα.1] : 0 ≤ 2 * (α / 2))
          linarith [sq_nonneg (2 * Real.pi * ‖κ‖)]
        · push Not at hle
          have h1 : (2 * Real.pi * ‖κ‖) ^ (2 * (α / 2)) ≤ (2 * Real.pi * ‖κ‖) ^ (2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hle.le (by linarith [hα.2])
          rw [Real.rpow_two] at h1
          linarith
      exact mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
    · dsimp only [g]
      have hsym_lim : Tendsto (fun α : ℝ ↦ TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ)
          (𝓝[<] (2 : ℝ)) (𝓝 (TauCeti.PDE.fractionalLaplacianSymbol ((2 : ℝ) / 2) κ)) := by
        by_cases hκ : κ = 0
        · subst hκ
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [Ioo_mem_nhdsLT (by norm_num : (1 : ℝ) < 2)] with α hα
          rw [TauCeti.PDE.fractionalLaplacianSymbol_apply,
            TauCeti.PDE.fractionalLaplacianSymbol_apply, norm_zero, mul_zero,
            Real.zero_rpow (by linarith [hα.1] : 2 * (α / 2) ≠ 0),
            Real.zero_rpow (by norm_num : 2 * ((2 : ℝ) / 2) ≠ 0)]
        · have hbase : 0 < 2 * Real.pi * ‖κ‖ := by
            have : 0 < ‖κ‖ := norm_pos_iff.mpr hκ
            positivity
          have hc : Continuous (fun α : ℝ ↦ TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ) := by
            have hfun : (fun α : ℝ ↦ TauCeti.PDE.fractionalLaplacianSymbol (α / 2) κ) =
                fun α : ℝ ↦ (2 * Real.pi * ‖κ‖) ^ α := by
              ext α
              rw [TauCeti.PDE.fractionalLaplacianSymbol_apply]
              congr 1; ring
            rw [hfun]
            exact Real.continuous_const_rpow hbase.ne'
          exact hc.continuousWithinAt
      exact (continuous_const.smul continuous_id).continuousAt.tendsto.comp
        ((Complex.continuous_ofReal.continuousAt.tendsto.comp hsym_lim).neg.mul tendsto_const_nhds)
  refine htend_fl.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT zero_lt_two] with α hα
  exact (rieszDeriv_eq_fractionalLaplacian_one hα.1 hα.2 f r).symm

/-- **`\alpha = 2` limit theorem (`\eqref{eq:DRDC2}`)**: at `\alpha = 2`, the Mellin kernel
operator `mellinKernelOp 2` reduces to the identity (`\mathcal{K}_2(g) = g`),
`\mathcal{L}_2 f(e_0 r) = \phi''(r)`, and as `\alpha \to 2^-`, both
`\mathcal{K}_2({}^C D_{0^+}^{2, \alpha} \phi)(r)` and `\mathcal{D}_x^\alpha \phi(r)` converge to
`\mathcal{L}_2 f(e_0 r) = \phi''(r)` for every `r > 0`. -/
theorem rieszDeriv_two_eq_caputo_limit (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ))
    {r : ℝ} (hr : 0 < r) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    fractionalLaplacian 2 f (EuclideanSpace.single 0 r) = iteratedDeriv 2 φ r ∧
      mellinKernelOp 2 (iteratedDeriv 2 φ) r = iteratedDeriv 2 φ r ∧
      Tendsto (fun α : ℝ ↦ mellinKernelOp 2 (caputoDerivOrder 2 α 0 φ) r)
        (𝓝[<] (2 : ℝ)) (𝓝 (fractionalLaplacian 2 f (EuclideanSpace.single 0 r))) ∧
      Tendsto (fun α : ℝ ↦ rieszDeriv α φ r)
        (𝓝[<] (2 : ℝ)) (𝓝 (fractionalLaplacian 2 f (EuclideanSpace.single 0 r))) := by
  intro φ
  have hfl2 := fractionalLaplacian_two_one_eq_iteratedDeriv_two f r
  have hk2 := mellinKernelOp_two (iteratedDeriv 2 φ) r
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  have hψ_coe : (ψ : ℝ → ℂ) = φ :=
    (coe_radialProfileCLM _ f).trans (single_zero_eq_radialProfile f).symm
  have hφ_cd : ContDiff ℝ 2 φ := by rw [← hψ_coe]; exact ψ.smooth'.of_le (by simp)
  have hcap_lim : Tendsto (fun α : ℝ ↦ mellinKernelOp 2 (caputoDerivOrder 2 α 0 φ) r)
      (𝓝[<] (2 : ℝ)) (𝓝 (fractionalLaplacian 2 f (EuclideanSpace.single 0 r))) := by
    rw [hfl2]
    have hlim := MeasureTheory.tendsto_caputoDerivOrder_nhdsLT (m := 2) (a := 0) (x := r) (f := φ)
      hr (hφ_cd.continuous_iteratedDeriv 2 le_rfl).continuousOn
    simpa only [mellinKernelOp_two, Nat.cast_two] using hlim
  exact ⟨hfl2, hk2, hcap_lim, tendsto_rieszDeriv_nhdsLT_two f r⟩

/-- **Theorem `\ref{Th:DRDRL}` (`\eqref{eq:DRDRL}`, order `0 < α < 1`, ceiling `m = 1`)**:
for a radial Schwartz function `f` on `ℝ` (`n = 1`) vanishing at `0` (`f 0 = 0`),
`\mathcal{D}_x^\alpha \phi(r) = (\mathcal{K}_\alpha({}^{RL} D_{0^+}^{1, \alpha} \phi))(r)`
for all `r > 0`. -/
theorem rieszDeriv_eq_kernel_riemannLiouville {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    (hf0 : f 0 = 0) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    EqOn (fun r : ℝ ↦ rieszDeriv α φ r)
      (mellinKernelOp α (riemannLiouvilleDerivOrder 1 α 0 φ)) (Ioi 0) := by
  intro φ r (hr : 0 < r)
  rw [rieszDeriv_eq_kernel_caputo hα0 hα1 f hrad hr, mellinKernelOp_def, mellinKernelOp_def]
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  have hψ_coe : (ψ : ℝ → ℂ) = φ :=
    (coe_radialProfileCLM _ f).trans (single_zero_eq_radialProfile f).symm
  have hφ_cd : ContDiff ℝ 1 φ := by rw [← hψ_coe]; exact ψ.smooth'.of_le (by simp)
  have hrl_eq : ∀ ξ : ℝ, 0 < ξ →
      riemannLiouvilleDerivOrder 1 α 0 φ ξ = caputoDerivOrder 1 α 0 φ ξ := fun ξ hξ ↦
    MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
      le_rfl (by simpa using hα0) (by simpa using hα1) hξ hφ_cd fun j hj ↦ by
        interval_cases j
        have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
          ext i; simp [EuclideanSpace.single]
        simp [φ, h0, hf0]
  have hfun_eq : (fun y : ℝ ↦ (Real.sign y : ℂ) * riemannLiouvilleDerivOrder 1 α 0 φ |y|) =
      fun y : ℝ ↦ (Real.sign y : ℂ) * caputoDerivOrder 1 α 0 φ |y| := by
    ext y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [hrl_eq |y| (abs_pos.mpr hy)]
  rw [hrl_eq r hr, hfun_eq]

/-- **Theorem `\ref{Th:DRDRL}` (`\eqref{eq:DRDRL}`, order `1 < α < 2`, ceiling `m = 2`)**:
for a radial Schwartz function `f` on `ℝ` (`n = 1`) vanishing at `0` (`f 0 = 0`, with `\phi'(0) = 0`
by radial symmetry),
`\mathcal{D}_x^\alpha \phi(r) = (\mathcal{K}_\alpha({}^{RL} D_{0^+}^{2, \alpha} \phi))(r)`
for all `r > 0`. -/
theorem rieszDeriv_eq_kernel_riemannLiouville_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    (hf0 : f 0 = 0) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    EqOn (fun r : ℝ ↦ rieszDeriv α φ r)
      (mellinKernelOp α (riemannLiouvilleDerivOrder 2 α 0 φ)) (Ioi 0) := by
  intro φ r (hr : 0 < r)
  rw [rieszDeriv_eq_kernel_caputo_two hα1 hα2 f hrad hr, mellinKernelOp_def,
    mellinKernelOp_def]
  let ψ : 𝓢(ℝ, ℂ) := radialProfileCLM (by decide : 0 < 1) f
  have hprof : φ = radialProfile (by decide : 0 < 1) f := single_zero_eq_radialProfile f
  have hψ_coe : (ψ : ℝ → ℂ) = φ := (coe_radialProfileCLM _ f).trans hprof.symm
  have hφ_cd : ContDiff ℝ 2 φ := by rw [← hψ_coe]; exact ψ.smooth'.of_le (by simp)
  have hd1_zero : iteratedDeriv 1 φ 0 = 0 := by
    rw [hprof, ← coe_radialProfileCLM (by decide : 0 < 1) f]
    simpa using even_iteratedDeriv_odd_zero (radialProfileCLM_even (by decide : 0 < 1) hrad) 0
  have hrl_eq : ∀ ξ : ℝ, 0 < ξ →
      riemannLiouvilleDerivOrder 2 α 0 φ ξ = caputoDerivOrder 2 α 0 φ ξ := fun ξ hξ ↦
    MeasureTheory.riemannLiouvilleDerivOrder_eq_caputoDerivOrder_of_iteratedDeriv_eq_zero
      (by decide : 1 ≤ 2) (by norm_num; linarith) (by norm_num; linarith) hξ hφ_cd fun j hj ↦ by
        interval_cases j
        · have h0 : EuclideanSpace.single (0 : Fin 1) (0 : ℝ) = 0 := by
            ext i; simp [EuclideanSpace.single]
          simp [φ, h0, hf0]
        · exact hd1_zero
  have hfun_eq : (fun y : ℝ ↦ (Real.sign y : ℂ) * riemannLiouvilleDerivOrder 2 α 0 φ |y|) =
      fun y : ℝ ↦ (Real.sign y : ℂ) * caputoDerivOrder 2 α 0 φ |y| := by
    ext y
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    · rw [hrl_eq |y| (abs_pos.mpr hy)]
  rw [hrl_eq r hr, hfun_eq]

/-- Left-sided Miller--Ross sequential fractional derivative of order `α` (`m - 1 < α < m`,
`1 ≤ m`) anchored at `a` (`\cite[Section 2.10.5]{podlubny-1999}`):
`({}^{MR} D_{a^+}^{m, \alpha} \phi)(x) =
  \frac{d^{m-1}}{dx^{m-1}} ({}^{RL} D_{a^+}^{1, \alpha - (m - 1)} \phi)(x)`. -/
@[expose]
noncomputable def millerRossDeriv (m : ℕ) (α a : ℝ) (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  iteratedDeriv (m - 1) (riemannLiouvilleDerivOrder 1 (α - ((m : ℝ) - 1)) a φ) x

/-- For `1 ≤ m`, `millerRossDeriv m α a φ` coincides definitionally with
`riemannLiouvilleDerivOrder m α a φ`. -/
theorem millerRossDeriv_eq_riemannLiouvilleDerivOrder {m : ℕ} (hm : 1 ≤ m) (α a : ℝ)
    (φ : ℝ → ℂ) :
    millerRossDeriv m α a φ = riemannLiouvilleDerivOrder m α a φ := by
  ext x
  dsimp only [millerRossDeriv]
  have hord : ((1 : ℕ) : ℝ) - (α - ((m : ℝ) - 1)) = (m : ℝ) - α := by push_cast; ring
  have hiter : ∀ k : ℕ,
      iteratedDeriv k (iteratedDeriv 1 (riemannLiouvilleIntegral ((m : ℝ) - α) a φ)) =
        iteratedDeriv (k + 1) (riemannLiouvilleIntegral ((m : ℝ) - α) a φ) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [iteratedDeriv_succ, ih, ← iteratedDeriv_succ]
  rw [show riemannLiouvilleDerivOrder 1 (α - ((m : ℝ) - 1)) a φ =
      iteratedDeriv 1 (riemannLiouvilleIntegral ((m : ℝ) - α) a φ) from by
      ext y; rw [MeasureTheory.riemannLiouvilleDerivOrder_def, hord],
    MeasureTheory.riemannLiouvilleDerivOrder_def m,
    congrFun (hiter (m - 1)) x, Nat.sub_add_cancel hm]

/-- **Miller--Ross corollary (order `0 < α < 1`, ceiling `m = 1`)**: for a radial Schwartz
function `f` on `ℝ` (`n = 1`) vanishing at `0` (`f 0 = 0`),
`\mathcal{D}_x^\alpha \phi(r) = (\mathcal{K}_\alpha({}^{MR} D_{0^+}^{1, \alpha} \phi))(r)`
for all `r > 0`. -/
theorem rieszDeriv_eq_kernel_millerRoss {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    (hf0 : f 0 = 0) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    EqOn (fun r : ℝ ↦ rieszDeriv α φ r)
      (mellinKernelOp α (millerRossDeriv 1 α 0 φ)) (Ioi 0) := by
  intro φ
  rw [millerRossDeriv_eq_riemannLiouvilleDerivOrder le_rfl]
  exact rieszDeriv_eq_kernel_riemannLiouville hα0 hα1 f hrad hf0

/-- **Miller--Ross corollary (order `1 < α < 2`, ceiling `m = 2`)**: for a radial Schwartz
function `f` on `ℝ` (`n = 1`) vanishing at `0` (`f 0 = 0`, with `\phi'(0) = 0` by radial symmetry),
`\mathcal{D}_x^\alpha \phi(r) = (\mathcal{K}_\alpha({}^{MR} D_{0^+}^{2, \alpha} \phi))(r)`
for all `r > 0`. -/
theorem rieszDeriv_eq_kernel_millerRoss_two {α : ℝ} (hα1 : 1 < α) (hα2 : α < 2)
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ)) (hrad : IsRadial (f : EuclideanSpace ℝ (Fin 1) → ℂ))
    (hf0 : f 0 = 0) :
    let φ : ℝ → ℂ := fun y ↦ (f : EuclideanSpace ℝ (Fin 1) → ℂ) (EuclideanSpace.single 0 y)
    EqOn (fun r : ℝ ↦ rieszDeriv α φ r)
      (mellinKernelOp α (millerRossDeriv 2 α 0 φ)) (Ioi 0) := by
  intro φ
  rw [millerRossDeriv_eq_riemannLiouvilleDerivOrder (by decide : 1 ≤ 2)]
  exact rieszDeriv_eq_kernel_riemannLiouville_two hα1 hα2 f hrad hf0

end KernelTheorems

end Papers.arxiv_2305_04251
