module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Devine, Paschalis Karageorgis,
   "Monotonic convergence of positive radial solutions for general quasilinear elliptic
   systems", arXiv:2307.00585, https://arxiv.org/abs/2307.00585, DOI:
   https://doi.org/10.1088/1361-6544/ad2633. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_00585.Comparison

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Asymptotic Comparison for General Quasilinear Systems

Formalization of Section 4 of Devine and Karageorgis (`arXiv:2307.00585v1`):
large-radius divergence of the comparison profile, L'Hôpital/Cauchy-MVT equivalence of the
solution and derivative limits, necessity of the subcritical coupling inequality `\eqref{cond}`,
and convergence $\mathcal{U}(r), \mathcal{V}(r), \mathcal{W}(r), \mathcal{Y}(r) \to 1$ as
$r \to \infty$.

## Main declarations

- `asymptotic_comparison`: Theorem 4.1, showing that for global positive radial
  solutions on $\mathbb{R}^n$ (`Ioi 0`), the four comparison quotients $\mathcal{U}, \mathcal{V},
  \mathcal{W}, \mathcal{Y}$ all tend to $1$ as $r \to \infty$.

## Source correspondence

- `main.tex`: Section 4, Theorem 4.1, and equations `\eqref{U>W}`, `\eqref{cond}`,
  `\eqref{LHR}`, `\eqref{iden}`,
  `\eqref{lim1}`, and `\eqref{lim2}` (`arXiv:2307.00585v1`).
-/

@[expose] public section

namespace Papers.arxiv_2307_00585

open Filter MeasureTheory Set Topology

private lemma hypB1_swap' {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ}
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃) :
    HypB1 f₁ f₂ h₁ h₂ h₃ g₁ g₂ g₃ where
  f₁_cont := hb1.f₁_cont
  f₂_cont := hb1.f₂_cont
  g₁_cont := hb1.h₁_cont
  g₂_cont := hb1.h₂_cont
  g₃_cont := hb1.h₃_cont
  h₁_cont := hb1.g₁_cont
  h₂_cont := hb1.g₂_cont
  h₃_cont := hb1.g₃_cont
  f₁_mono := hb1.f₁_mono
  f₂_mono := hb1.f₂_mono
  g₁_mono := hb1.h₁_mono
  g₂_mono := hb1.h₂_mono
  g₃_mono := hb1.h₃_mono
  h₁_mono := hb1.g₁_mono
  h₂_mono := hb1.g₂_mono
  h₃_mono := hb1.g₃_mono
  f₁_pos := hb1.f₁_pos
  f₂_pos := hb1.f₂_pos
  g₁_pos := hb1.h₁_pos
  g₂_pos := hb1.h₂_pos
  g₃_pos := hb1.h₃_pos
  h₁_pos := hb1.g₁_pos
  h₂_pos := hb1.g₂_pos
  h₃_pos := hb1.g₃_pos

private lemma isRadialSysSolution_Ioi_to_Ioo' {p α R : ℝ} {n : ℕ}
    {f₁ f₂ g₁ g₂ g₃ : ℝ → ℝ} {u v : ℝ → ℝ}
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioi 0) u v) :
    IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioo 0 R) u v where
  u_cont := hsol.u_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  v_cont := hsol.v_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  u_deriv_cont := hsol.u_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  v_deriv_cont := hsol.v_deriv_cont.mono (fun x hx ↦ hx.elim (fun h ↦ by simp [h])
    (fun hx' ↦ mem_insert_of_mem 0 hx'.1))
  u_diff := hsol.u_diff.mono Ioo_subset_Ioi_self
  v_diff := hsol.v_diff.mono Ioo_subset_Ioi_self
  u_deriv_zero := hsol.u_deriv_zero
  v_deriv_zero := hsol.v_deriv_zero
  u_pos := fun s hs ↦ hsol.u_pos s hs.1
  v_pos := fun s hs ↦ hsol.v_pos s hs.1
  u_nontriv := fun s hs ↦ hsol.u_nontriv s hs.1
  v_nontriv := fun s hs ↦ hsol.v_nontriv s hs.1
  eq₁ := fun s hs ↦ hsol.eq₁ s hs.1
  eq₂ := fun s hs ↦ hsol.eq₂ s hs.1

private lemma antitoneOn_Ioi_deriv_nonpos {f : ℝ → ℝ} {r : ℝ}
    (hf : AntitoneOn f (Ioi 0)) (hr : r ∈ Ioi 0) (hdiff : DifferentiableAt ℝ f r) :
    deriv f r ≤ 0 := by
  refine le_of_tendsto hdiff.hasDerivAt.tendsto_slope_zero_right ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [smul_eq_mul]
  have hle : f (r + t) ≤ f r := hf hr (add_pos hr ht) (lt_add_of_pos_right r ht).le
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.le) (sub_nonpos.mpr hle)

private lemma tendsto_atTop_of_strictAntiOn_bddBelow {f : ℝ → ℝ} {b : ℝ}
    (hanti : StrictAntiOn f (Ioi 0)) (hbdd : ∀ r ∈ Ioi 0, b ≤ f r) :
    ∃ L : ℝ, b ≤ L ∧ Tendsto f atTop (𝓝 L) := by
  let S : Set ℝ := f '' Ioi 0
  have hS_ne : S.Nonempty := ⟨f 1, 1, zero_lt_one, rfl⟩
  have hS_bdd : BddBelow S := ⟨b, fun y ⟨r, hr, hyr⟩ ↦ hyr ▸ hbdd r hr⟩
  refine ⟨sInf S, le_csInf hS_ne fun y ⟨r, hr, hyr⟩ ↦ hyr ▸ hbdd r hr, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨y, ⟨R₀, hR₀, rfl⟩, hy_lt⟩ := Real.lt_sInf_add_pos hS_ne hε
  refine ⟨R₀, fun r hr ↦ ?_⟩
  have hrpos : 0 < r := lt_of_lt_of_le hR₀ hr
  have h_ge : sInf S ≤ f r := csInf_le hS_bdd ⟨r, hrpos, rfl⟩
  have h_le : f r ≤ f R₀ := hanti.antitoneOn hR₀ hrpos hr
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h_ge)]
  linarith

private lemma tendsto_div_of_tendsto_deriv_div {f g f' g' : ℝ → ℝ} {L : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_deriv : ∀ r ∈ Ioi 0, HasDerivAt f (f' r) r)
    (hg_deriv : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r)
    (hg_pos : ∀ r ∈ Ioi 0, 0 < g r)
    (hg'_pos : ∀ r ∈ Ioi 0, 0 < g' r)
    (hg_atTop : Tendsto g atTop atTop)
    (hlim : Tendsto (fun r ↦ f' r / g' r) atTop (𝓝 L)) :
    Tendsto (fun r ↦ f r / g r) atTop (𝓝 L) := by
  rw [Metric.tendsto_atTop] at hlim ⊢
  intro ε hε
  obtain ⟨R₀, hR₀⟩ := hlim (ε / 2) (half_pos hε)
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₁_ge : R₀ ≤ R₁ := le_max_left _ _
  have h_prod_lim : Tendsto (fun r ↦ (f R₁ - L * g R₁) / g r) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hg_atTop
  rw [Metric.tendsto_atTop] at h_prod_lim
  obtain ⟨R₂, hR₂⟩ := h_prod_lim (ε / 2) (half_pos hε)
  refine ⟨max (R₁ + 1) R₂, fun r hr ↦ ?_⟩
  have hr_gt_R₁ : R₁ < r := lt_of_lt_of_le (lt_add_one R₁) (le_trans (le_max_left _ _) hr)
  have hr_pos : 0 < r := lt_trans hR₁_pos hr_gt_R₁
  have hsub : Icc R₁ r ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hR₁_pos hx.1
  obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hr_gt_R₁
    (hf_cont.mono hsub) (fun x hx ↦ hf_deriv x (hsub (Ioo_subset_Icc_self hx)))
    g g' (hg_cont.mono hsub) (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)))
  have hc_ge : R₀ ≤ c := le_trans hR₁_ge hc.1.le
  have hc_dist := hR₀ c hc_ge
  rw [Real.dist_eq] at hc_dist
  have hg_diff_pos : 0 < g r - g R₁ := by
    obtain ⟨d, hd, hdmvt⟩ := exists_hasDerivAt_eq_slope g g' hr_gt_R₁
      (hg_cont.mono hsub) (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)))
    have hd_pos : 0 < g' d := hg'_pos d (lt_trans hR₁_pos hd.1)
    have hslope : 0 < (g r - g R₁) / (r - R₁) := hdmvt ▸ hd_pos
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hr_gt_R₁)).mp hslope
  have hratio_eq : (f r - f R₁) / (g r - g R₁) = f' c / g' c := by
    have hg'c_ne : g' c ≠ 0 := (hg'_pos c (lt_trans hR₁_pos hc.1)).ne'
    have hgr_ne : g r - g R₁ ≠ 0 := hg_diff_pos.ne'
    field_simp [hg'c_ne, hgr_ne] at hcmvt ⊢
    linarith
  have h_id : f r / g r - L =
      ((g r - g R₁) / g r) * (f' c / g' c - L) + (f R₁ - L * g R₁) / g r := by
    rw [← hratio_eq]
    field_simp [(hg_pos r hr_pos).ne', hg_diff_pos.ne']
    ring
  have h_fac_nonneg : 0 ≤ (g r - g R₁) / g r :=
    div_nonneg hg_diff_pos.le (hg_pos r hr_pos).le
  have h_fac_le_one : (g r - g R₁) / g r ≤ 1 := by
    rw [div_le_one (hg_pos r hr_pos)]
    linarith [hg_pos R₁ hR₁_pos]
  have h_term2 := hR₂ r (le_trans (le_max_right _ _) hr)
  rw [Real.dist_eq, sub_zero] at h_term2
  have hmul_le : ((g r - g R₁) / g r) * |f' c / g' c - L| ≤ 1 * |f' c / g' c - L| :=
    mul_le_mul_of_nonneg_right h_fac_le_one (abs_nonneg _)
  rw [Real.dist_eq, h_id]
  calc |((g r - g R₁) / g r) * (f' c / g' c - L) + (f R₁ - L * g R₁) / g r|
      ≤ |((g r - g R₁) / g r) * (f' c / g' c - L)| + |(f R₁ - L * g R₁) / g r| := abs_add_le _ _
    _ = ((g r - g R₁) / g r) * |f' c / g' c - L| + |(f R₁ - L * g R₁) / g r| := by
        rw [abs_mul, abs_of_nonneg h_fac_nonneg]
    _ < ε := by linarith

private lemma not_eventually_ratio_le_of_tendsto {f g f' g' : ℝ → ℝ} {L δ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_deriv : ∀ r ∈ Ioi 0, HasDerivAt f (f' r) r)
    (hg_deriv : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r)
    (hg_pos : ∀ r ∈ Ioi 0, 0 < g r)
    (hg'_pos : ∀ r ∈ Ioi 0, 0 < g' r)
    (hg_atTop : Tendsto g atTop atTop)
    (hlim : Tendsto (fun r ↦ f r / g r) atTop (𝓝 L))
    (hδ : 0 < δ)
    (hev : ∀ᶠ r in atTop, f' r / g' r ≤ L - δ) : False := by
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₁_ge : R₀ ≤ R₁ := le_max_left _ _
  have h_bound : ∀ᶠ r in atTop, f r / g r ≤
      (L - δ) + (f R₁ - (L - δ) * g R₁) / g r := by
    filter_upwards [eventually_gt_atTop R₁] with r hr_gt
    have hr_pos : 0 < r := lt_trans hR₁_pos hr_gt
    have hsub : Icc R₁ r ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hR₁_pos hx.1
    obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hr_gt
      (hf_cont.mono hsub) (fun x hx ↦ hf_deriv x (hsub (Ioo_subset_Icc_self hx)))
      g g' (hg_cont.mono hsub) (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)))
    have hg_diff_pos : 0 < g r - g R₁ := by
      obtain ⟨d, hd, hdmvt⟩ := exists_hasDerivAt_eq_slope g g' hr_gt
        (hg_cont.mono hsub) (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)))
      have hd_pos : 0 < g' d := hg'_pos d (lt_trans hR₁_pos hd.1)
      have hslope : 0 < (g r - g R₁) / (r - R₁) := hdmvt ▸ hd_pos
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hr_gt)).mp hslope
    have hratio_eq : (f r - f R₁) / (g r - g R₁) = f' c / g' c := by
      have hg'c_ne : g' c ≠ 0 := (hg'_pos c (lt_trans hR₁_pos hc.1)).ne'
      have hgr_ne : g r - g R₁ ≠ 0 := hg_diff_pos.ne'
      field_simp [hg'c_ne, hgr_ne] at hcmvt ⊢
      linarith
    have hc_le : f' c / g' c ≤ L - δ := hR₀ c (le_trans hR₁_ge hc.1.le)
    rw [← hratio_eq] at hc_le
    have hmul := mul_le_mul_of_nonneg_right hc_le hg_diff_pos.le
    rw [div_mul_cancel₀ _ hg_diff_pos.ne'] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (hg_pos r hr_pos).le
    have h_id : f r / g r = (f r - f R₁) / g r + f R₁ / g r := by
      field_simp [(hg_pos r hr_pos).ne']
      ring
    have h_rhs : ((L - δ) * (g r - g R₁)) / g r + f R₁ / g r =
        (L - δ) + (f R₁ - (L - δ) * g R₁) / g r := by
      field_simp [(hg_pos r hr_pos).ne']
      ring
    linarith
  have h_rhs_lim : Tendsto (fun r ↦ (L - δ) + (f R₁ - (L - δ) * g R₁) / g r)
      atTop (𝓝 (L - δ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hg_atTop)
  have hle : L ≤ L - δ := le_of_tendsto_of_tendsto hlim h_rhs_lim h_bound
  linarith

private lemma not_eventually_ratio_ge_of_tendsto {f g f' g' : ℝ → ℝ} {L δ : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) (hg_cont : ContinuousOn g (Ioi 0))
    (hf_deriv : ∀ r ∈ Ioi 0, HasDerivAt f (f' r) r)
    (hg_deriv : ∀ r ∈ Ioi 0, HasDerivAt g (g' r) r)
    (hg_pos : ∀ r ∈ Ioi 0, 0 < g r)
    (hg'_pos : ∀ r ∈ Ioi 0, 0 < g' r)
    (hg_atTop : Tendsto g atTop atTop)
    (hlim : Tendsto (fun r ↦ f r / g r) atTop (𝓝 L))
    (hδ : 0 < δ)
    (hev : ∀ᶠ r in atTop, L + δ ≤ f' r / g' r) : False := by
  rw [eventually_atTop] at hev
  obtain ⟨R₀, hR₀⟩ := hev
  set R₁ : ℝ := max R₀ 1
  have hR₁_pos : 0 < R₁ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hR₁_ge : R₀ ≤ R₁ := le_max_left _ _
  have h_bound : ∀ᶠ r in atTop,
      (L + δ) + (f R₁ - (L + δ) * g R₁) / g r ≤ f r / g r := by
    filter_upwards [eventually_gt_atTop R₁] with r hr_gt
    have hr_pos : 0 < r := lt_trans hR₁_pos hr_gt
    have hsub : Icc R₁ r ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le hR₁_pos hx.1
    obtain ⟨c, hc, hcmvt⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f f' hr_gt
      (hf_cont.mono hsub) (fun x hx ↦ hf_deriv x (hsub (Ioo_subset_Icc_self hx)))
      g g' (hg_cont.mono hsub) (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)))
    have hg_diff_pos : 0 < g r - g R₁ := by
      obtain ⟨d, hd, hdmvt⟩ := exists_hasDerivAt_eq_slope g g' hr_gt
        (hg_cont.mono hsub) (fun x hx ↦ hg_deriv x (hsub (Ioo_subset_Icc_self hx)))
      have hd_pos : 0 < g' d := hg'_pos d (lt_trans hR₁_pos hd.1)
      have hslope : 0 < (g r - g R₁) / (r - R₁) := hdmvt ▸ hd_pos
      exact (div_pos_iff_of_pos_right (sub_pos.mpr hr_gt)).mp hslope
    have hratio_eq : (f r - f R₁) / (g r - g R₁) = f' c / g' c := by
      have hg'c_ne : g' c ≠ 0 := (hg'_pos c (lt_trans hR₁_pos hc.1)).ne'
      have hgr_ne : g r - g R₁ ≠ 0 := hg_diff_pos.ne'
      field_simp [hg'c_ne, hgr_ne] at hcmvt ⊢
      linarith
    have hc_ge : L + δ ≤ f' c / g' c := hR₀ c (le_trans hR₁_ge hc.1.le)
    rw [← hratio_eq] at hc_ge
    have hmul := mul_le_mul_of_nonneg_right hc_ge hg_diff_pos.le
    rw [div_mul_cancel₀ _ hg_diff_pos.ne'] at hmul
    have hdiv := div_le_div_of_nonneg_right hmul (hg_pos r hr_pos).le
    have h_id : f r / g r = (f r - f R₁) / g r + f R₁ / g r := by
      field_simp [(hg_pos r hr_pos).ne']
      ring
    have h_lhs : ((L + δ) * (g r - g R₁)) / g r + f R₁ / g r =
        (L + δ) + (f R₁ - (L + δ) * g R₁) / g r := by
      field_simp [(hg_pos r hr_pos).ne']
      ring
    linarith
  have h_lhs_lim : Tendsto (fun r ↦ (L + δ) + (f R₁ - (L + δ) * g R₁) / g r)
      atTop (𝓝 (L + δ)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_nhds.div_atTop hg_atTop)
  have hge : L + δ ≤ L := le_of_tendsto_of_tendsto h_lhs_lim hlim h_bound
  linarith

private lemma tendsto_quotientQ_comp {g h : ℝ → ℝ} {k L : ℝ} {φ ψ : ℝ → ℝ}
    (hg_mono : MonotoneOn g (Ici 0))
    (hh_pos : ∀ t ∈ Ioi 0, 0 < h t)
    (hq_tendsto : ∀ s ≥ 1, Tendsto (quotientQ g h s) atTop (𝓝 (s ^ k)))
    (hL : 1 ≤ L)
    (hφ_ge : ∀ᶠ r in atTop, L ≤ φ r)
    (hφ_lim : Tendsto φ atTop (𝓝 L))
    (hψ_atTop : Tendsto ψ atTop atTop) :
    Tendsto (fun r ↦ quotientQ g h (φ r) (ψ r)) atTop (𝓝 (L ^ k)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hL_pos : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hcont_rpow : ContinuousAt (fun s : ℝ ↦ s ^ k) L :=
    Real.continuousAt_rpow_const L k (Or.inl hL_pos.ne')
  obtain ⟨δ, hδpos, hδ⟩ := Metric.tendsto_nhds_nhds.mp hcont_rpow (ε / 2) (half_pos hε)
  set s₀ : ℝ := L + δ / 2
  have hs₀_gt : L < s₀ := by dsimp only [s₀]; linarith
  have hs₀_ge1 : 1 ≤ s₀ := le_trans hL hs₀_gt.le
  have hs₀_rpow : |s₀ ^ k - L ^ k| < ε / 2 := by
    have hd : dist s₀ L < δ := by
      rw [Real.dist_eq, show s₀ - L = δ / 2 by ring, abs_of_pos (half_pos hδpos)]
      exact half_lt_self hδpos
    simpa [Real.dist_eq] using hδ hd
  have hlim_L : Tendsto (fun r ↦ quotientQ g h L (ψ r)) atTop (𝓝 (L ^ k)) :=
    (hq_tendsto L hL).comp hψ_atTop
  have hlim_s₀ : Tendsto (fun r ↦ quotientQ g h s₀ (ψ r)) atTop (𝓝 (s₀ ^ k)) :=
    (hq_tendsto s₀ hs₀_ge1).comp hψ_atTop
  rw [Metric.tendsto_atTop] at hlim_L hlim_s₀
  obtain ⟨R₁, hR₁⟩ := hlim_L (ε / 2) (half_pos hε)
  obtain ⟨R₂, hR₂⟩ := hlim_s₀ (ε / 2) (half_pos hε)
  rw [Metric.tendsto_atTop] at hφ_lim
  obtain ⟨R₃, hR₃⟩ := hφ_lim (δ / 2) (half_pos hδpos)
  rw [eventually_atTop] at hφ_ge
  obtain ⟨R₄, hR₄⟩ := hφ_ge
  obtain ⟨R₅, hR₅⟩ := eventually_atTop.mp ((tendsto_atTop.mp hψ_atTop) 1)
  refine ⟨max (max R₁ R₂) (max (max R₃ R₄) R₅), fun r hr ↦ ?_⟩
  have hr₁ : R₁ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hr)
  have hr₂ : R₂ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hr)
  have hr₃ : R₃ ≤ r := le_trans (le_max_left _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) hr))
  have hr₄ : R₄ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_left _ _)
    (le_trans (le_max_right _ _) hr))
  have hr₅ : R₅ ≤ r := le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hr)
  have hψ_pos : 0 < ψ r := lt_of_lt_of_le zero_lt_one (hR₅ r hr₅)
  have hφ_low : L ≤ φ r := hR₄ r hr₄
  have hφ_high : φ r ≤ s₀ := by
    have hd := hR₃ r hr₃
    rw [Real.dist_eq, abs_lt] at hd
    dsimp only [s₀]
    linarith
  have hq_low : quotientQ g h L (ψ r) ≤ quotientQ g h (φ r) (ψ r) := by
    rw [quotientQ_def, quotientQ_def]
    refine div_le_div_of_nonneg_right ?_ (hh_pos (ψ r) hψ_pos).le
    exact hg_mono (mul_nonneg hL_pos.le hψ_pos.le)
      (mul_nonneg (lt_of_lt_of_le hL_pos hφ_low).le hψ_pos.le)
      (mul_le_mul_of_nonneg_right hφ_low hψ_pos.le)
  have hq_high : quotientQ g h (φ r) (ψ r) ≤ quotientQ g h s₀ (ψ r) := by
    rw [quotientQ_def, quotientQ_def]
    refine div_le_div_of_nonneg_right ?_ (hh_pos (ψ r) hψ_pos).le
    exact hg_mono (mul_nonneg (lt_of_lt_of_le hL_pos hφ_low).le hψ_pos.le)
      (mul_nonneg (lt_of_lt_of_le zero_lt_one hs₀_ge1).le hψ_pos.le)
      (mul_le_mul_of_nonneg_right hφ_high hψ_pos.le)
  have hdL := hR₁ r hr₁
  have hds₀ := hR₂ r hr₂
  rw [Real.dist_eq, abs_lt] at hdL hds₀ ⊢
  rw [abs_lt] at hs₀_rpow
  constructor <;> linarith

/-- **Theorem 4.1 (Asymptotic comparison)**: assume `(B1)`–`(B4)`, $p > 1$,
$n \ge 2$, and $\alpha \ge 0$. If $(u, v)$ and $(u_0, v_0)$ are non-constant global positive radial
solutions of `\eqref{Sys1}` and `\eqref{Sys2}` in $\mathbb{R}^n$ with $u(0) > 0$, $v(0) > 0$,
and `(u₀, v₀)` satisfying `\eqref{origin}`, then
$\lim_{r \to \infty} u(r)/u_0(r) = \lim_{r \to \infty} v(r)/v_0(r) =
\lim_{r \to \infty} u'(r)/u_0'(r) = \lim_{r \to \infty} v'(r)/v_0'(r) = 1$. -/
theorem asymptotic_comparison {p α k₁ k₂ k₃ : ℝ} {n : ℕ}
    {f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃ : ℝ → ℝ} {u v u₀ v₀ : ℝ → ℝ}
    (hp : 1 < p) (hn : 2 ≤ n) (hα : 0 ≤ α)
    (hb1 : HypB1 f₁ f₂ g₁ g₂ g₃ h₁ h₂ h₃)
    (hb2 : HypB2 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb3 : HypB3 g₁ g₂ g₃ h₁ h₂ h₃)
    (hb4 : HypB4 g₁ g₂ g₃ h₁ h₂ h₃ k₁ k₂ k₃)
    (hsol : IsRadialSysSolution p n α f₁ f₂ g₁ g₂ g₃ (Ioi 0) u v)
    (hsol₀ : IsRadialSysSolution p n α f₁ f₂ h₁ h₂ h₃ (Ioi 0) u₀ v₀)
    (hu0 : 0 < u 0) (hv0 : 0 < v 0)
    (horig : OriginDecayCond u₀ v₀) :
    Tendsto (quotientU u u₀) atTop (𝓝 1) ∧
      Tendsto (quotientV v v₀) atTop (𝓝 1) ∧
      Tendsto (quotientW u u₀) atTop (𝓝 1) ∧
      Tendsto (quotientY v v₀) atTop (𝓝 1) := by
  have hb5 : HypB5 g₁ g₂ g₃ h₁ h₂ h₃ :=
    hypB5_of_hypB3_hypB4 hb1.h₁_pos hb1.h₂_pos hb1.h₃_pos hb3 hb4
  have hα_lt : α < p - 1 := by
    by_contra hge
    push Not at hge
    exact radial_solution_nonexistence hp hn hge zero_lt_one hb1
      (isRadialSysSolution_Ioi_to_Ioo' hsol)
  have hδ : 0 < deltaConst n p α := deltaConst_pos hn hp hα_lt
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.sub_pos_of_lt hn)
  obtain ⟨hu_pos, hv_pos⟩ :=
    radial_solution_mono hp hn hα hb1 isRadialInterval_Ioi isOpen_Ioi hsol
  obtain ⟨hu₀_pos, hv₀_pos⟩ :=
    radial_solution_mono hp hn hα (hypB1_swap' hb1) isRadialInterval_Ioi isOpen_Ioi hsol₀
  obtain ⟨hdu_diff, hdv_diff⟩ :=
    radial_solution_deriv2_diff hp isRadialInterval_Ioi isOpen_Ioi hsol hu_pos hv_pos
  obtain ⟨hdu₀_diff, hdv₀_diff⟩ :=
    radial_solution_deriv2_diff hp isRadialInterval_Ioi isOpen_Ioi hsol₀ hu₀_pos hv₀_pos
  have hconv : ∀ r ∈ Ioi 0,
      ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ r * g₁ (v r) ≤
        deriv (fun s ↦ deriv u s ^ (p - 1 - α)) r ∧
      (1 / (n : ℝ)) * f₂ r * g₂ (v r) * g₃ (deriv u r) ≤
        deriv (fun s ↦ deriv v s ^ (p - 1)) r ∧
      0 < deriv (deriv u) r ∧
      0 < deriv (deriv v) r := by
    intro r hr
    have h_eq : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    have hc := radial_solution_convex hp hn hα hα_lt hb1 isRadialInterval_Ioi isOpen_Ioi
      (by rw [h_eq]; exact convex_Ici 0) (by rw [h_eq, interior_Ici]) hsol
    exact ⟨(hc.1 r hr).1, (hc.2.1 r hr).1, hc.2.2.1 r hr, hc.2.2.2.1 r hr⟩
  have hconv₀ : ∀ r ∈ Ioi 0,
      ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ r * h₁ (v₀ r) ≤
        deriv (fun s ↦ deriv u₀ s ^ (p - 1 - α)) r ∧
      (1 / (n : ℝ)) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r) ≤
        deriv (fun s ↦ deriv v₀ s ^ (p - 1)) r ∧
      0 < deriv (deriv u₀) r ∧
      0 < deriv (deriv v₀) r := by
    intro r hr
    have h_eq : insert (0 : ℝ) (Ioi 0) = Ici 0 := by
      ext x; simp [le_iff_eq_or_lt, eq_comm]
    have hc := radial_solution_convex hp hn hα hα_lt (hypB1_swap' hb1) isRadialInterval_Ioi
      isOpen_Ioi (by rw [h_eq]; exact convex_Ici 0) (by rw [h_eq, interior_Ici]) hsol₀
    exact ⟨(hc.1 r hr).1, (hc.2.1 r hr).1, hc.2.2.1 r hr, hc.2.2.2.1 r hr⟩
  have hcomp := comparison_lemma_Ioi hp hn hα hb1 hb2 hb5 hsol hsol₀
    (by rw [horig.u₀_zero]; exact hu0) (by rw [horig.v₀_zero]; exact hv0)
  have hmono := monotonic_comparison_Ioi hp hn hα hb1 hb2 hb3 hb5 hsol hsol₀ hu0 hv0 horig
  have hu₀_pos_val : ∀ r ∈ Ioi 0, 0 < u₀ r := fun r hr ↦ by
    rw [← horig.u₀_zero]; exact hsol₀.u_nontriv r hr
  have hv₀_pos_val : ∀ r ∈ Ioi 0, 0 < v₀ r := fun r hr ↦ by
    rw [← horig.v₀_zero]; exact hsol₀.v_nontriv r hr
  have hU_gt : ∀ r ∈ Ioi 0, 1 < quotientU u u₀ r := fun r hr ↦ by
    rw [quotientU_def, one_lt_div (hu₀_pos_val r hr)]; exact (hcomp r hr).1
  have hV_gt : ∀ r ∈ Ioi 0, 1 < quotientV v v₀ r := fun r hr ↦ by
    rw [quotientV_def, one_lt_div (hv₀_pos_val r hr)]; exact (hcomp r hr).2.1
  have hW_gt : ∀ r ∈ Ioi 0, 1 < quotientW u u₀ r := fun r hr ↦ by
    rw [quotientW_def, one_lt_div (hu₀_pos r hr)]; exact (hcomp r hr).2.2.1
  have hY_gt : ∀ r ∈ Ioi 0, 1 < quotientY v v₀ r := fun r hr ↦ by
    rw [quotientY_def, one_lt_div (hv₀_pos r hr)]; exact (hcomp r hr).2.2.2
  obtain ⟨U_inf, hU_inf_ge, hU_lim⟩ :=
    tendsto_atTop_of_strictAntiOn_bddBelow hmono.1 (fun r hr ↦ (hU_gt r hr).le)
  obtain ⟨V_inf, hV_inf_ge, hV_lim⟩ :=
    tendsto_atTop_of_strictAntiOn_bddBelow hmono.2.1 (fun r hr ↦ (hV_gt r hr).le)
  obtain ⟨W_inf, hW_inf_ge, hW_lim⟩ :=
    tendsto_atTop_of_strictAntiOn_bddBelow hmono.2.2.1 (fun r hr ↦ (hW_gt r hr).le)
  obtain ⟨Y_inf, hY_inf_ge, hY_lim⟩ :=
    tendsto_atTop_of_strictAntiOn_bddBelow hmono.2.2.2 (fun r hr ↦ (hY_gt r hr).le)
  have hu₀_atTop : Tendsto u₀ atTop atTop := by
    have h_lin : Tendsto (fun r : ℝ ↦ u₀ 1 + deriv u₀ 1 * (r - 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((tendsto_const_nhds.pos_mul_atTop (hu₀_pos 1 zero_lt_one))
          (tendsto_id.atTop_add tendsto_const_nhds))
    refine tendsto_atTop_mono' atTop ?_ h_lin
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hsub : Icc 1 r ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope u₀ (deriv u₀) hr
      (hsol₀.u_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub hx)))
      (fun x hx ↦ (hsol₀.u_diff.differentiableAt
        (isOpen_Ioi.mem_nhds (hsub (Ioo_subset_Icc_self hx)))).hasDerivAt)
    have hdu₀_mono : deriv u₀ 1 ≤ deriv u₀ c :=
      (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
        (hsol₀.u_deriv_cont.mono (subset_insert 0 _))
        (fun x hx ↦ (hconv₀ x (interior_subset hx)).2.2.1)).monotoneOn zero_lt_one
        (lt_trans zero_lt_one hc.1) hc.1.le
    have hslope : deriv u₀ 1 ≤ (u₀ r - u₀ 1) / (r - 1) := hcmvt ▸ hdu₀_mono
    have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hr).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hr).ne'] at hmul
    linarith
  have hv₀_atTop : Tendsto v₀ atTop atTop := by
    have h_lin : Tendsto (fun r : ℝ ↦ v₀ 1 + deriv v₀ 1 * (r - 1)) atTop atTop :=
      tendsto_const_nhds.add_atTop
        ((tendsto_const_nhds.pos_mul_atTop (hv₀_pos 1 zero_lt_one))
          (tendsto_id.atTop_add tendsto_const_nhds))
    refine tendsto_atTop_mono' atTop ?_ h_lin
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
    have hsub : Icc 1 r ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
    obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope v₀ (deriv v₀) hr
      (hsol₀.v_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub hx)))
      (fun x hx ↦ (hsol₀.v_diff.differentiableAt
        (isOpen_Ioi.mem_nhds (hsub (Ioo_subset_Icc_self hx)))).hasDerivAt)
    have hdv₀_mono : deriv v₀ 1 ≤ deriv v₀ c :=
      (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
        (hsol₀.v_deriv_cont.mono (subset_insert 0 _))
        (fun x hx ↦ (hconv₀ x (interior_subset hx)).2.2.2)).monotoneOn zero_lt_one
        (lt_trans zero_lt_one hc.1) hc.1.le
    have hslope : deriv v₀ 1 ≤ (v₀ r - v₀ 1) / (r - 1) := hcmvt ▸ hdv₀_mono
    have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hr).le
    rw [div_mul_cancel₀ _ (sub_pos.mpr hr).ne'] at hmul
    linarith
  have hdu₀_atTop : Tendsto (deriv u₀) atTop atTop := by
    set cu : ℝ := ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ 1 * h₁ (v₀ 1)
    have hcu_pos : 0 < cu := by
      have hd : 0 < (n : ℝ) * (p - 1 - α) + α := by nlinarith [sub_pos.mpr hα_lt]
      exact mul_pos (mul_pos (div_pos (sub_pos.mpr hα_lt) hd) (hb1.f₁_pos 1 zero_lt_one))
        (hb1.h₁_pos (v₀ 1) (hv₀_pos_val 1 zero_lt_one))
    have hpow_atTop : Tendsto (fun r : ℝ ↦ deriv u₀ r ^ (p - 1 - α)) atTop atTop := by
      have h_lin : Tendsto (fun r : ℝ ↦ deriv u₀ 1 ^ (p - 1 - α) + cu * (r - 1)) atTop atTop :=
        tendsto_const_nhds.add_atTop
          ((tendsto_const_nhds.pos_mul_atTop hcu_pos)
            (tendsto_id.atTop_add tendsto_const_nhds))
      refine tendsto_atTop_mono' atTop ?_ h_lin
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hsub : Icc 1 r ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
      have hdiff_pow : ∀ x ∈ Ioo 1 r,
          HasDerivAt (fun s ↦ deriv u₀ s ^ (p - 1 - α))
            (deriv (fun s ↦ deriv u₀ s ^ (p - 1 - α)) x) x := fun x hx ↦
        ((Real.hasDerivAt_rpow_const (Or.inl (hu₀_pos x (lt_trans zero_lt_one hx.1)).ne')
          (p := p - 1 - α)).comp x
          (hdu₀_diff.differentiableAt (isOpen_Ioi.mem_nhds
            (lt_trans zero_lt_one hx.1))).hasDerivAt).differentiableAt.hasDerivAt
      have hcont_pow : ContinuousOn (fun s ↦ deriv u₀ s ^ (p - 1 - α)) (Icc 1 r) :=
        (Real.continuous_rpow_const (sub_pos.mpr hα_lt).le).comp_continuousOn
          (hsol₀.u_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub hx)))
      obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ deriv u₀ s ^ (p - 1 - α)) (deriv (fun s ↦ deriv u₀ s ^ (p - 1 - α)))
        hr hcont_pow hdiff_pow
      have hcpos : 0 < c := lt_trans zero_lt_one hc.1
      have hv₀_ge : v₀ 1 ≤ v₀ c :=
        (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hsol₀.v_diff.continuousOn
          (fun x hx ↦ hv₀_pos x (interior_subset hx))).monotoneOn zero_lt_one hcpos hc.1.le
      have hcu_le : cu ≤ deriv (fun s ↦ deriv u₀ s ^ (p - 1 - α)) c := by
        have h1 : cu ≤ ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ c * h₁ (v₀ c) := by
          have hd : 0 < (n : ℝ) * (p - 1 - α) + α := by nlinarith [sub_pos.mpr hα_lt]
          have hcoeff : 0 ≤ (p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α) :=
            div_nonneg (sub_pos.mpr hα_lt).le hd.le
          have hprod := mul_le_mul (hb1.f₁_mono zero_le_one hcpos.le hc.1.le)
            (hb1.h₁_mono (hv₀_pos_val 1 zero_lt_one).le (hv₀_pos_val c hcpos).le hv₀_ge)
            (hb1.h₁_pos (v₀ 1) (hv₀_pos_val 1 zero_lt_one)).le (hb1.f₁_pos c hcpos).le
          dsimp only [cu]
          calc ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ 1 * h₁ (v₀ 1)
              = ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * (f₁ 1 * h₁ (v₀ 1)) := by ring
            _ ≤ ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * (f₁ c * h₁ (v₀ c)) :=
                mul_le_mul_of_nonneg_left hprod hcoeff
            _ = ((p - 1 - α) / ((n : ℝ) * (p - 1 - α) + α)) * f₁ c * h₁ (v₀ c) := by ring
        exact le_trans h1 (hconv₀ c hcpos).1
      have hslope : cu ≤ (deriv u₀ r ^ (p - 1 - α) - deriv u₀ 1 ^ (p - 1 - α)) / (r - 1) :=
        hcmvt ▸ hcu_le
      have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hr).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hr).ne'] at hmul
      linarith
    have hinv_pos : 0 < 1 / (p - 1 - α) := one_div_pos.mpr (sub_pos.mpr hα_lt)
    have hcomp := (tendsto_rpow_atTop hinv_pos).comp hpow_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (hu₀_pos r hr).le, mul_one_div_cancel (sub_pos.mpr hα_lt).ne',
      Real.rpow_one]
  have hdv₀_atTop : Tendsto (deriv v₀) atTop atTop := by
    set cv : ℝ := (1 / (n : ℝ)) * f₂ 1 * h₂ (v₀ 1) * h₃ (deriv u₀ 1)
    have hcv_pos : 0 < cv :=
      mul_pos (mul_pos (mul_pos (one_div_pos.mpr hn_pos) (hb1.f₂_pos 1 zero_lt_one))
        (hb1.h₂_pos (v₀ 1) (hv₀_pos_val 1 zero_lt_one)))
        (hb1.h₃_pos (deriv u₀ 1) (hu₀_pos 1 zero_lt_one))
    have hpow_atTop : Tendsto (fun r : ℝ ↦ deriv v₀ r ^ (p - 1)) atTop atTop := by
      have h_lin : Tendsto (fun r : ℝ ↦ deriv v₀ 1 ^ (p - 1) + cv * (r - 1)) atTop atTop :=
        tendsto_const_nhds.add_atTop
          ((tendsto_const_nhds.pos_mul_atTop hcv_pos)
            (tendsto_id.atTop_add tendsto_const_nhds))
      refine tendsto_atTop_mono' atTop ?_ h_lin
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with r hr
      have hsub : Icc 1 r ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
      have hdiff_pow : ∀ x ∈ Ioo 1 r,
          HasDerivAt (fun s ↦ deriv v₀ s ^ (p - 1))
            (deriv (fun s ↦ deriv v₀ s ^ (p - 1)) x) x := fun x hx ↦
        ((Real.hasDerivAt_rpow_const (Or.inl (hv₀_pos x (lt_trans zero_lt_one hx.1)).ne')
          (p := p - 1)).comp x
          (hdv₀_diff.differentiableAt (isOpen_Ioi.mem_nhds
            (lt_trans zero_lt_one hx.1))).hasDerivAt).differentiableAt.hasDerivAt
      have hcont_pow : ContinuousOn (fun s ↦ deriv v₀ s ^ (p - 1)) (Icc 1 r) :=
        (Real.continuous_rpow_const (sub_pos.mpr hp).le).comp_continuousOn
          (hsol₀.v_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub hx)))
      obtain ⟨c, hc, hcmvt⟩ := exists_hasDerivAt_eq_slope
        (fun s ↦ deriv v₀ s ^ (p - 1)) (deriv (fun s ↦ deriv v₀ s ^ (p - 1)))
        hr hcont_pow hdiff_pow
      have hcpos : 0 < c := lt_trans zero_lt_one hc.1
      have hv₀_ge : v₀ 1 ≤ v₀ c :=
        (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ)) hsol₀.v_diff.continuousOn
          (fun x hx ↦ hv₀_pos x (interior_subset hx))).monotoneOn zero_lt_one hcpos hc.1.le
      have hdu₀_ge : deriv u₀ 1 ≤ deriv u₀ c :=
        (strictMonoOn_of_deriv_pos (convex_Ioi (0 : ℝ))
          (hsol₀.u_deriv_cont.mono (subset_insert 0 _))
          (fun x hx ↦ (hconv₀ x (interior_subset hx)).2.2.1)).monotoneOn zero_lt_one
          (lt_trans zero_lt_one hc.1) hc.1.le
      have hcv_le : cv ≤ deriv (fun s ↦ deriv v₀ s ^ (p - 1)) c := by
        have h12 : f₂ 1 * h₂ (v₀ 1) ≤ f₂ c * h₂ (v₀ c) :=
          mul_le_mul (hb1.f₂_mono zero_le_one hcpos.le hc.1.le)
            (hb1.h₂_mono (hv₀_pos_val 1 zero_lt_one).le (hv₀_pos_val c hcpos).le hv₀_ge)
            (hb1.h₂_pos (v₀ 1) (hv₀_pos_val 1 zero_lt_one)).le (hb1.f₂_pos c hcpos).le
        have h123 : f₂ 1 * h₂ (v₀ 1) * h₃ (deriv u₀ 1) ≤
            f₂ c * h₂ (v₀ c) * h₃ (deriv u₀ c) :=
          mul_le_mul h12
            (hb1.h₃_mono (hu₀_pos 1 zero_lt_one).le (hu₀_pos c hcpos).le hdu₀_ge)
            (hb1.h₃_pos (deriv u₀ 1) (hu₀_pos 1 zero_lt_one)).le
            (mul_nonneg (hb1.f₂_pos c hcpos).le (hb1.h₂_pos (v₀ c) (hv₀_pos_val c hcpos)).le)
        have h1 : cv ≤ (1 / (n : ℝ)) * f₂ c * h₂ (v₀ c) * h₃ (deriv u₀ c) := by
          dsimp only [cv]
          calc (1 / (n : ℝ)) * f₂ 1 * h₂ (v₀ 1) * h₃ (deriv u₀ 1)
              = (1 / (n : ℝ)) * (f₂ 1 * h₂ (v₀ 1) * h₃ (deriv u₀ 1)) := by ring
            _ ≤ (1 / (n : ℝ)) * (f₂ c * h₂ (v₀ c) * h₃ (deriv u₀ c)) :=
                mul_le_mul_of_nonneg_left h123 (one_div_nonneg.mpr hn_pos.le)
            _ = (1 / (n : ℝ)) * f₂ c * h₂ (v₀ c) * h₃ (deriv u₀ c) := by ring
        exact le_trans h1 (hconv₀ c hcpos).2.1
      have hslope : cv ≤ (deriv v₀ r ^ (p - 1) - deriv v₀ 1 ^ (p - 1)) / (r - 1) :=
        hcmvt ▸ hcv_le
      have hmul := mul_le_mul_of_nonneg_right hslope (sub_pos.mpr hr).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hr).ne'] at hmul
      linarith
    have hinv_pos : 0 < 1 / (p - 1) := one_div_pos.mpr (sub_pos.mpr hp)
    have hcomp := (tendsto_rpow_atTop hinv_pos).comp hpow_atTop
    refine hcomp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
    dsimp only [Function.comp_def]
    rw [← Real.rpow_mul (hv₀_pos r hr).le, mul_one_div_cancel (sub_pos.mpr hp).ne',
      Real.rpow_one]
  have hUW_eq : U_inf = W_inf :=
    tendsto_nhds_unique hU_lim
      (tendsto_div_of_tendsto_deriv_div hsol.u_diff.continuousOn hsol₀.u_diff.continuousOn
        (fun r hr ↦ (hsol.u_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        (fun r hr ↦ (hsol₀.u_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        hu₀_pos_val hu₀_pos hu₀_atTop hW_lim)
  have hVY_eq : V_inf = Y_inf :=
    tendsto_nhds_unique hV_lim
      (tendsto_div_of_tendsto_deriv_div hsol.v_diff.continuousOn hsol₀.v_diff.continuousOn
        (fun r hr ↦ (hsol.v_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        (fun r hr ↦ (hsol₀.v_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        hv₀_pos_val hv₀_pos hv₀_atTop hY_lim)
  have hV_ge_lim : ∀ r ∈ Ioi 0, V_inf ≤ quotientV v v₀ r := fun r hr ↦
    le_of_tendsto hV_lim (by
      filter_upwards [eventually_gt_atTop r] with t ht
      exact hmono.2.1.antitoneOn hr (lt_trans hr ht) ht.le)
  have hW_ge_lim : ∀ r ∈ Ioi 0, W_inf ≤ quotientW u u₀ r := fun r hr ↦
    le_of_tendsto hW_lim (by
      filter_upwards [eventually_gt_atTop r] with t ht
      exact hmono.2.2.1.antitoneOn hr (lt_trans hr ht) ht.le)
  have hq₁_lim : Tendsto (fun r ↦ quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r))
      atTop (𝓝 (V_inf ^ k₁)) :=
    tendsto_quotientQ_comp hb1.g₁_mono hb1.h₁_pos hb4.q₁_tendsto hV_inf_ge
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact hV_ge_lim r hr)
      hV_lim hv₀_atTop
  have hq₂_lim : Tendsto (fun r ↦ quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r))
      atTop (𝓝 (V_inf ^ k₂)) :=
    tendsto_quotientQ_comp hb1.g₂_mono hb1.h₂_pos hb4.q₂_tendsto hV_inf_ge
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact hV_ge_lim r hr)
      hV_lim hv₀_atTop
  have hq₃_lim : Tendsto (fun r ↦ quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r))
      atTop (𝓝 (W_inf ^ k₃)) :=
    tendsto_quotientQ_comp hb1.g₃_mono hb1.h₃_pos hb4.q₃_tendsto hW_inf_ge
      (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr; exact hW_ge_lim r hr)
      hW_lim hdu₀_atTop
  have hq₂₃_lim : Tendsto (fun r ↦ quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
      quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r))
      atTop (𝓝 (V_inf ^ k₂ * W_inf ^ k₃)) := hq₂_lim.mul hq₃_lim
  have hW_pow_id : ∀ r ∈ Ioi 0,
      quotientW u u₀ r ^ (p - 2 - α) * (deriv (deriv u) r / deriv (deriv u₀) r) -
        quotientW u u₀ r ^ (p - 1 - α) =
      (1 + ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u₀ r ^ (p - 1 - α) /
        (r ^ (n - 1) * ((p - 1) * deriv u₀ r ^ (p - 1 - α - 1) * deriv (deriv u₀) r))) *
        (quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r) - quotientW u u₀ r ^ (p - 1 - α)) := by
    intro r hr
    have hdu_pos : 0 < deriv u r := hu_pos r hr
    have hdu₀_pos : 0 < deriv u₀ r := hu₀_pos r hr
    have hd2u₀_pos : 0 < deriv (deriv u₀) r := (hconv₀ r hr).2.2.1
    have hW_pos : 0 < quotientW u u₀ r := lt_trans zero_lt_one (hW_gt r hr)
    have expand_eq : ∀ w : ℝ → ℝ, ∀ g_val : ℝ,
        (∀ s ∈ Ioi 0, 0 < deriv w s) →
        DifferentiableOn ℝ (deriv w) (Ioi 0) →
        HasDerivAt (fun s ↦ s ^ (n - 1) * deriv w s ^ (p - 1))
          (r ^ (n - 1) * f₁ r * g_val * deriv w r ^ α) r →
        ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv w r ^ (p - 1 - α) +
          r ^ (n - 1) * ((p - 1) * deriv w r ^ (p - 1 - α - 1) * deriv (deriv w) r) =
          r ^ (n - 1) * f₁ r * g_val := by
      intro w g_val hw_pos hdw_diff heq
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1)) r :=
        hasDerivAt_pow (n - 1) r
      have h2 : HasDerivAt (fun s ↦ deriv w s ^ (p - 1))
          ((p - 1) * deriv w r ^ (p - 1 - 1) * deriv (deriv w) r) r := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (Or.inl (hw_pos r hr).ne') (p := p - 1)).comp r
            (hdw_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
      have hprod := (h1.fun_mul h2).unique heq
      have hpow1 : deriv w r ^ (p - 1) = deriv w r ^ (p - 1 - α) * deriv w r ^ α := by
        rw [← Real.rpow_add (hw_pos r hr)]
        congr 1; ring
      have hpow2 : deriv w r ^ (p - 1 - 1) = deriv w r ^ (p - 1 - α - 1) * deriv w r ^ α := by
        rw [← Real.rpow_add (hw_pos r hr)]
        congr 1; ring
      rw [hpow1, hpow2] at hprod
      have hfac : (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv w r ^ (p - 1 - α) +
          r ^ (n - 1) * ((p - 1) * deriv w r ^ (p - 1 - α - 1) * deriv (deriv w) r)) *
          deriv w r ^ α = (r ^ (n - 1) * f₁ r * g_val) * deriv w r ^ α := by
        linear_combination hprod
      exact mul_right_cancel₀ (Real.rpow_pos_of_pos (hw_pos r hr) _).ne' hfac
    have heq1 := hasDerivAt_rpow_u_of_pos isOpen_Ioi hsol hu_pos hr
    have heq0 := hasDerivAt_rpow_u_of_pos isOpen_Ioi hsol₀ hu₀_pos hr
    have hd1 := expand_eq u (g₁ (v r)) hu_pos hdu_diff heq1
    have hd0 := expand_eq u₀ (h₁ (v₀ r)) hu₀_pos hdu₀_diff heq0
    set A₁ : ℝ := ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u₀ r ^ (p - 1 - α)
    set B₁ : ℝ := r ^ (n - 1) * ((p - 1) * deriv u₀ r ^ (p - 1 - α - 1) * deriv (deriv u₀) r)
    set W : ℝ := quotientW u u₀ r
    set Z₁ : ℝ := W ^ (p - 2 - α) * (deriv (deriv u) r / deriv (deriv u₀) r)
    set Q₁ : ℝ := quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r)
    have hB₁_pos : 0 < B₁ :=
      mul_pos (pow_pos hr _) (mul_pos (mul_pos (sub_pos.mpr hp)
        (Real.rpow_pos_of_pos hdu₀_pos _)) hd2u₀_pos)
    have hW_pow1 : deriv u r ^ (p - 1 - α) = W ^ (p - 1 - α) * deriv u₀ r ^ (p - 1 - α) := by
      have hwu : deriv u r = W * deriv u₀ r := by
        dsimp only [W]; rw [quotientW_def, div_mul_cancel₀ _ hdu₀_pos.ne']
      rw [hwu, Real.mul_rpow hW_pos.le hdu₀_pos.le]
    have hW_pow2 : deriv u r ^ (p - 1 - α - 1) * deriv (deriv u) r =
        Z₁ * (deriv u₀ r ^ (p - 1 - α - 1) * deriv (deriv u₀) r) := by
      have hwu : deriv u r = W * deriv u₀ r := by
        dsimp only [W]; rw [quotientW_def, div_mul_cancel₀ _ hdu₀_pos.ne']
      have hsub_exp : p - 1 - α - 1 = p - 2 - α := by ring
      rw [hwu, Real.mul_rpow hW_pos.le hdu₀_pos.le, hsub_exp]
      dsimp only [Z₁]
      field_simp [hd2u₀_pos.ne']
    have h_lhs1 : ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u r ^ (p - 1 - α) +
        r ^ (n - 1) * ((p - 1) * deriv u r ^ (p - 1 - α - 1) * deriv (deriv u) r) =
        A₁ * W ^ (p - 1 - α) + B₁ * Z₁ := by
      rw [hW_pow1, mul_assoc (p - 1), hW_pow2]
      dsimp only [A₁, B₁]
      ring
    have h_rhs1 : r ^ (n - 1) * f₁ r * g₁ (v r) = Q₁ * (A₁ + B₁) := by
      rw [hd0]
      dsimp only [Q₁]
      rw [quotientQ_def, quotientV_def, div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne']
      field_simp [(hb1.h₁_pos (v₀ r) (hv₀_pos_val r hr)).ne']
    have h_alg : A₁ * W ^ (p - 1 - α) + B₁ * Z₁ = Q₁ * (A₁ + B₁) := by
      rw [← h_lhs1, ← h_rhs1, hd1]
    have h_diff : B₁ * (Z₁ - W ^ (p - 1 - α)) = (A₁ + B₁) * (Q₁ - W ^ (p - 1 - α)) := by
      linear_combination h_alg
    have h_div := congrArg (· / B₁) h_diff
    rw [mul_div_cancel_left₀ _ hB₁_pos.ne'] at h_div
    have h_fac : (A₁ + B₁) / B₁ = 1 + A₁ / B₁ := by
      field_simp [hB₁_pos.ne']
      ring
    rw [mul_div_right_comm, h_fac] at h_div
    exact h_div
  have hW_pow_eq : W_inf ^ (p - 1 - α) = V_inf ^ k₁ := by
    have hW_pos : 0 < W_inf := lt_of_lt_of_le zero_lt_one hW_inf_ge
    have hW_pow_lim : Tendsto (fun r ↦ quotientW u u₀ r ^ (p - 1 - α)) atTop
        (𝓝 (W_inf ^ (p - 1 - α))) :=
      (Real.continuousAt_rpow_const W_inf (p - 1 - α) (Or.inl hW_pos.ne')).tendsto.comp hW_lim
    have hW_pow2_lim : Tendsto (fun r ↦ quotientW u u₀ r ^ (p - 2 - α)) atTop
        (𝓝 (W_inf ^ (p - 2 - α))) :=
      (Real.continuousAt_rpow_const W_inf (p - 2 - α) (Or.inl hW_pos.ne')).tendsto.comp hW_lim
    have hW_pow2_pos : 0 < W_inf ^ (p - 2 - α) := Real.rpow_pos_of_pos hW_pos _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set ε : ℝ := (V_inf ^ k₁ - W_inf ^ (p - 1 - α)) / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      set δ : ℝ := ε / W_inf ^ (p - 2 - α)
      have hδ_pos : 0 < δ := div_pos hε hW_pow2_pos
      have hev_ge : ∀ᶠ r in atTop, W_inf + δ / 4 ≤ deriv (deriv u) r / deriv (deriv u₀) r := by
        have h1 : ∀ᶠ r in atTop, 2 * ε ≤
            quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r) - quotientW u u₀ r ^ (p - 1 - α) :=
          (hq₁_lim.sub hW_pow_lim).eventually (Ici_mem_nhds (by dsimp only [ε]; linarith))
        have h2 : ∀ᶠ r in atTop,
            ε / quotientW u u₀ r ^ (p - 2 - α) ≤ 2 * ε / quotientW u u₀ r ^ (p - 2 - α) := by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
          exact div_le_div_of_nonneg_right (by linarith)
            (Real.rpow_nonneg (lt_trans zero_lt_one (hW_gt r hr)).le _)
        have h3 : Tendsto (fun r ↦ ε / quotientW u u₀ r ^ (p - 2 - α)) atTop (𝓝 δ) :=
          tendsto_const_nhds.div hW_pow2_lim hW_pow2_pos.ne'
        have h4 : ∀ᶠ r in atTop, δ / 2 ≤ ε / quotientW u u₀ r ^ (p - 2 - α) :=
          h3.eventually (Ici_mem_nhds (half_lt_self hδ_pos))
        have h5 : ∀ᶠ r in atTop, W_inf - δ / 4 ≤ quotientW u u₀ r :=
          hW_lim.eventually (Ici_mem_nhds (by linarith))
        filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h2, h4, h5] with r hr h1r h2r h4r h5r
        have hWp2 : 0 < quotientW u u₀ r ^ (p - 2 - α) :=
          Real.rpow_pos_of_pos (lt_trans zero_lt_one (hW_gt r hr)) _
        have hfac_ge1 : 1 ≤ 1 + ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u₀ r ^ (p - 1 - α) /
            (r ^ (n - 1) * ((p - 1) * deriv u₀ r ^ (p - 1 - α - 1) * deriv (deriv u₀) r)) := by
          have hnum_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u₀ r ^ (p - 1 - α) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _))
              (Real.rpow_nonneg (hu₀_pos r hr).le _)
          have hden_pos : 0 < r ^ (n - 1) * ((p - 1) * deriv u₀ r ^ (p - 1 - α - 1) *
              deriv (deriv u₀) r) :=
            mul_pos (pow_pos hr _) (mul_pos (mul_pos (sub_pos.mpr hp)
              (Real.rpow_pos_of_pos (hu₀_pos r hr) _)) (hconv₀ r hr).2.2.1)
          linarith [div_nonneg hnum_nn hden_pos.le]
        have hid := hW_pow_id r hr
        have hZ_ge : 2 * ε ≤ quotientW u u₀ r ^ (p - 2 - α) *
            (deriv (deriv u) r / deriv (deriv u₀) r) - quotientW u u₀ r ^ (p - 1 - α) := by
          rw [hid]
          nlinarith only [h1r, hfac_ge1, hε]
        have hW_rel : quotientW u u₀ r ^ (p - 1 - α) =
            quotientW u u₀ r ^ (p - 2 - α) * quotientW u u₀ r := by
          rw [← Real.rpow_add_one (lt_trans zero_lt_one (hW_gt r hr)).ne']
          congr 1; ring
        rw [hW_rel, ← mul_sub] at hZ_ge
        have hdiv_ge := (div_le_iff₀' hWp2).mpr hZ_ge
        linarith
      exact absurd hev_ge (not_eventually_ratio_ge_of_tendsto
        (hsol.u_deriv_cont.mono (subset_insert 0 _)) (hsol₀.u_deriv_cont.mono (subset_insert 0 _))
        (fun r hr ↦ (hdu_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        (fun r hr ↦ (hdu₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        hu₀_pos (fun r hr ↦ (hconv₀ r hr).2.2.1) hdu₀_atTop hW_lim (by positivity))
    · set ε : ℝ := (W_inf ^ (p - 1 - α) - V_inf ^ k₁) / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      set δ : ℝ := ε / W_inf ^ (p - 2 - α)
      have hδ_pos : 0 < δ := div_pos hε hW_pow2_pos
      have hev_le : ∀ᶠ r in atTop, deriv (deriv u) r / deriv (deriv u₀) r ≤ W_inf - δ / 4 := by
        have h1 : ∀ᶠ r in atTop,
            quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r) - quotientW u u₀ r ^ (p - 1 - α) ≤ -2 * ε :=
          (hq₁_lim.sub hW_pow_lim).eventually (Iic_mem_nhds (by dsimp only [ε]; linarith))
        have h3 : Tendsto (fun r ↦ ε / quotientW u u₀ r ^ (p - 2 - α)) atTop (𝓝 δ) :=
          tendsto_const_nhds.div hW_pow2_lim hW_pow2_pos.ne'
        have h4 : ∀ᶠ r in atTop, δ / 2 ≤ ε / quotientW u u₀ r ^ (p - 2 - α) :=
          h3.eventually (Ici_mem_nhds (half_lt_self hδ_pos))
        have h5 : ∀ᶠ r in atTop, quotientW u u₀ r ≤ W_inf + δ / 4 :=
          hW_lim.eventually (Iic_mem_nhds (by linarith))
        filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h4, h5] with r hr h1r h4r h5r
        have hWp2 : 0 < quotientW u u₀ r ^ (p - 2 - α) :=
          Real.rpow_pos_of_pos (lt_trans zero_lt_one (hW_gt r hr)) _
        have hfac_ge1 : 1 ≤ 1 + ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u₀ r ^ (p - 1 - α) /
            (r ^ (n - 1) * ((p - 1) * deriv u₀ r ^ (p - 1 - α - 1) * deriv (deriv u₀) r)) := by
          have hnum_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv u₀ r ^ (p - 1 - α) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _))
              (Real.rpow_nonneg (hu₀_pos r hr).le _)
          have hden_pos : 0 < r ^ (n - 1) * ((p - 1) * deriv u₀ r ^ (p - 1 - α - 1) *
              deriv (deriv u₀) r) :=
            mul_pos (pow_pos hr _) (mul_pos (mul_pos (sub_pos.mpr hp)
              (Real.rpow_pos_of_pos (hu₀_pos r hr) _)) (hconv₀ r hr).2.2.1)
          linarith [div_nonneg hnum_nn hden_pos.le]
        have hid := hW_pow_id r hr
        have hZ_le : quotientW u u₀ r ^ (p - 2 - α) *
            (deriv (deriv u) r / deriv (deriv u₀) r) - quotientW u u₀ r ^ (p - 1 - α) ≤ -2 * ε := by
          rw [hid]
          nlinarith only [h1r, hfac_ge1, hε]
        have hW_rel : quotientW u u₀ r ^ (p - 1 - α) =
            quotientW u u₀ r ^ (p - 2 - α) * quotientW u u₀ r := by
          rw [← Real.rpow_add_one (lt_trans zero_lt_one (hW_gt r hr)).ne']
          congr 1; ring
        rw [hW_rel, ← mul_sub] at hZ_le
        have hdiv_le := (le_div_iff₀' hWp2).mpr hZ_le
        have h2e : -2 * ε / quotientW u u₀ r ^ (p - 2 - α) ≤
            -(ε / quotientW u u₀ r ^ (p - 2 - α)) := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hWp2.le
        linarith
      exact absurd hev_le (not_eventually_ratio_le_of_tendsto
        (hsol.u_deriv_cont.mono (subset_insert 0 _)) (hsol₀.u_deriv_cont.mono (subset_insert 0 _))
        (fun r hr ↦ (hdu_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        (fun r hr ↦ (hdu₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        hu₀_pos (fun r hr ↦ (hconv₀ r hr).2.2.1) hdu₀_atTop hW_lim (by positivity))
  have hY_pow_id : ∀ r ∈ Ioi 0,
      quotientY v v₀ r ^ (p - 2) * (deriv (deriv v) r / deriv (deriv v₀) r) -
        quotientY v v₀ r ^ (p - 1) =
      (1 + ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v₀ r ^ (p - 1) /
        (r ^ (n - 1) * ((p - 1) * deriv v₀ r ^ (p - 1 - 1) * deriv (deriv v₀) r))) *
        (quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
          quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r) - quotientY v v₀ r ^ (p - 1)) := by
    intro r hr
    have hdv_pos : 0 < deriv v r := hv_pos r hr
    have hdv₀_pos : 0 < deriv v₀ r := hv₀_pos r hr
    have hd2v₀_pos : 0 < deriv (deriv v₀) r := (hconv₀ r hr).2.2.2
    have hY_pos : 0 < quotientY v v₀ r := lt_trans zero_lt_one (hY_gt r hr)
    have expand_eq : ∀ w : ℝ → ℝ, (∀ s ∈ Ioi 0, 0 < deriv w s) →
        DifferentiableOn ℝ (deriv w) (Ioi 0) →
        deriv (fun s ↦ s ^ (n - 1) * deriv w s ^ (p - 1)) r =
          ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv w r ^ (p - 1) +
            r ^ (n - 1) * ((p - 1) * deriv w r ^ (p - 1 - 1) * deriv (deriv w) r) := by
      intro w hw_pos hdw_diff
      have h1 : HasDerivAt (fun s : ℝ ↦ s ^ (n - 1)) (((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1)) r :=
        hasDerivAt_pow (n - 1) r
      have h2 : HasDerivAt (fun s ↦ deriv w s ^ (p - 1))
          ((p - 1) * deriv w r ^ (p - 1 - 1) * deriv (deriv w) r) r := by
        simpa [Function.comp_def] using
          (Real.hasDerivAt_rpow_const (Or.inl (hw_pos r hr).ne') (p := p - 1)).comp r
            (hdw_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
      exact (h1.fun_mul h2).deriv
    have heq1 : HasDerivAt (fun s ↦ s ^ (n - 1) * deriv v s ^ (p - 1))
        (r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ (deriv u r)) r := by
      have h := hsol.eq₂ r hr
      rw [abs_of_pos (hu_pos r hr)] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      rw [abs_of_pos (hv_pos s hs)]
      have hsplit : deriv v s ^ (p - 1) = deriv v s * deriv v s ^ (p - 2) := by
        nth_rw 2 [← Real.rpow_one (deriv v s)]
        rw [← Real.rpow_add (hv_pos s hs)]
        congr 1; ring
      rw [hsplit]; ring
    have heq0 : HasDerivAt (fun s ↦ s ^ (n - 1) * deriv v₀ s ^ (p - 1))
        (r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)) r := by
      have h := hsol₀.eq₂ r hr
      rw [abs_of_pos (hu₀_pos r hr)] at h
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [isOpen_Ioi.mem_nhds hr] with s hs
      rw [abs_of_pos (hv₀_pos s hs)]
      have hsplit : deriv v₀ s ^ (p - 1) = deriv v₀ s * deriv v₀ s ^ (p - 2) := by
        nth_rw 2 [← Real.rpow_one (deriv v₀ s)]
        rw [← Real.rpow_add (hv₀_pos s hs)]
        congr 1; ring
      rw [hsplit]; ring
    have hd1 : ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v r ^ (p - 1) +
        r ^ (n - 1) * ((p - 1) * deriv v r ^ (p - 1 - 1) * deriv (deriv v) r) =
        r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ (deriv u r) := by
      rw [← expand_eq v hv_pos hdv_diff, heq1.deriv]
    have hd0 : ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v₀ r ^ (p - 1) +
        r ^ (n - 1) * ((p - 1) * deriv v₀ r ^ (p - 1 - 1) * deriv (deriv v₀) r) =
        r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r) := by
      rw [← expand_eq v₀ hv₀_pos hdv₀_diff, heq0.deriv]
    set A₂ : ℝ := ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v₀ r ^ (p - 1)
    set B₂ : ℝ := r ^ (n - 1) * ((p - 1) * deriv v₀ r ^ (p - 1 - 1) * deriv (deriv v₀) r)
    set Y : ℝ := quotientY v v₀ r
    set Z₂ : ℝ := Y ^ (p - 2) * (deriv (deriv v) r / deriv (deriv v₀) r)
    set Q₂₃ : ℝ := quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
      quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r)
    have hB₂_pos : 0 < B₂ :=
      mul_pos (pow_pos hr _) (mul_pos (mul_pos (sub_pos.mpr hp)
        (Real.rpow_pos_of_pos hdv₀_pos _)) hd2v₀_pos)
    have hY_pow1 : deriv v r ^ (p - 1) = Y ^ (p - 1) * deriv v₀ r ^ (p - 1) := by
      have hyv : deriv v r = Y * deriv v₀ r := by
        dsimp only [Y]; rw [quotientY_def, div_mul_cancel₀ _ hdv₀_pos.ne']
      rw [hyv, Real.mul_rpow hY_pos.le hdv₀_pos.le]
    have hY_pow2 : deriv v r ^ (p - 1 - 1) * deriv (deriv v) r =
        Z₂ * (deriv v₀ r ^ (p - 1 - 1) * deriv (deriv v₀) r) := by
      have hyv : deriv v r = Y * deriv v₀ r := by
        dsimp only [Y]; rw [quotientY_def, div_mul_cancel₀ _ hdv₀_pos.ne']
      have hsub_exp : p - 1 - 1 = p - 2 := by ring
      rw [hyv, Real.mul_rpow hY_pos.le hdv₀_pos.le, hsub_exp]
      dsimp only [Z₂]
      field_simp [hd2v₀_pos.ne']
    have h_lhs2 : ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v r ^ (p - 1) +
        r ^ (n - 1) * ((p - 1) * deriv v r ^ (p - 1 - 1) * deriv (deriv v) r) =
        A₂ * Y ^ (p - 1) + B₂ * Z₂ := by
      rw [hY_pow1, mul_assoc (p - 1), hY_pow2]
      dsimp only [A₂, B₂]
      ring
    have h_rhs2 : r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ (deriv u r) = Q₂₃ * (A₂ + B₂) := by
      rw [hd0]
      dsimp only [Q₂₃]
      rw [quotientQ_def, quotientQ_def, quotientV_def, quotientW_def,
        div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne',
        div_mul_cancel₀ (deriv u r) (hu₀_pos r hr).ne']
      field_simp [(hb1.h₂_pos (v₀ r) (hv₀_pos_val r hr)).ne',
        (hb1.h₃_pos (deriv u₀ r) (hu₀_pos r hr)).ne']
    have h_alg : A₂ * Y ^ (p - 1) + B₂ * Z₂ = Q₂₃ * (A₂ + B₂) := by
      rw [← h_lhs2, ← h_rhs2, hd1]
    have h_diff : B₂ * (Z₂ - Y ^ (p - 1)) = (A₂ + B₂) * (Q₂₃ - Y ^ (p - 1)) := by
      linear_combination h_alg
    have h_div := congrArg (· / B₂) h_diff
    rw [mul_div_cancel_left₀ _ hB₂_pos.ne'] at h_div
    have h_fac : (A₂ + B₂) / B₂ = 1 + A₂ / B₂ := by
      field_simp [hB₂_pos.ne']
      ring
    rw [mul_div_right_comm, h_fac] at h_div
    exact h_div
  have hY_pow_eq : Y_inf ^ (p - 1) = V_inf ^ k₂ * W_inf ^ k₃ := by
    have hY_pos : 0 < Y_inf := lt_of_lt_of_le zero_lt_one hY_inf_ge
    have hY_pow_lim : Tendsto (fun r ↦ quotientY v v₀ r ^ (p - 1)) atTop
        (𝓝 (Y_inf ^ (p - 1))) :=
      (Real.continuousAt_rpow_const Y_inf (p - 1) (Or.inl hY_pos.ne')).tendsto.comp hY_lim
    have hY_pow2_lim : Tendsto (fun r ↦ quotientY v v₀ r ^ (p - 2)) atTop
        (𝓝 (Y_inf ^ (p - 2))) :=
      (Real.continuousAt_rpow_const Y_inf (p - 2) (Or.inl hY_pos.ne')).tendsto.comp hY_lim
    have hY_pow2_pos : 0 < Y_inf ^ (p - 2) := Real.rpow_pos_of_pos hY_pos _
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · set ε : ℝ := (V_inf ^ k₂ * W_inf ^ k₃ - Y_inf ^ (p - 1)) / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      set δ : ℝ := ε / Y_inf ^ (p - 2)
      have hδ_pos : 0 < δ := div_pos hε hY_pow2_pos
      have hev_ge : ∀ᶠ r in atTop, Y_inf + δ / 4 ≤ deriv (deriv v) r / deriv (deriv v₀) r := by
        have h1 : ∀ᶠ r in atTop, 2 * ε ≤
            quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
              quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r) - quotientY v v₀ r ^ (p - 1) :=
          (hq₂₃_lim.sub hY_pow_lim).eventually (Ici_mem_nhds (by dsimp only [ε]; linarith))
        have h3 : Tendsto (fun r ↦ ε / quotientY v v₀ r ^ (p - 2)) atTop (𝓝 δ) :=
          tendsto_const_nhds.div hY_pow2_lim hY_pow2_pos.ne'
        have h4 : ∀ᶠ r in atTop, δ / 2 ≤ ε / quotientY v v₀ r ^ (p - 2) :=
          h3.eventually (Ici_mem_nhds (half_lt_self hδ_pos))
        have h5 : ∀ᶠ r in atTop, Y_inf - δ / 4 ≤ quotientY v v₀ r :=
          hY_lim.eventually (Ici_mem_nhds (by linarith))
        filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h4, h5] with r hr h1r h4r h5r
        have hYp2 : 0 < quotientY v v₀ r ^ (p - 2) :=
          Real.rpow_pos_of_pos (lt_trans zero_lt_one (hY_gt r hr)) _
        have hfac_ge1 : 1 ≤ 1 + ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v₀ r ^ (p - 1) /
            (r ^ (n - 1) * ((p - 1) * deriv v₀ r ^ (p - 1 - 1) * deriv (deriv v₀) r)) := by
          have hnum_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v₀ r ^ (p - 1) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _))
              (Real.rpow_nonneg (hv₀_pos r hr).le _)
          have hden_pos : 0 < r ^ (n - 1) * ((p - 1) * deriv v₀ r ^ (p - 1 - 1) *
              deriv (deriv v₀) r) :=
            mul_pos (pow_pos hr _) (mul_pos (mul_pos (sub_pos.mpr hp)
              (Real.rpow_pos_of_pos (hv₀_pos r hr) _)) (hconv₀ r hr).2.2.2)
          linarith [div_nonneg hnum_nn hden_pos.le]
        have hid := hY_pow_id r hr
        have hZ_ge : 2 * ε ≤ quotientY v v₀ r ^ (p - 2) *
            (deriv (deriv v) r / deriv (deriv v₀) r) - quotientY v v₀ r ^ (p - 1) := by
          rw [hid]
          nlinarith only [h1r, hfac_ge1, hε]
        have hY_rel : quotientY v v₀ r ^ (p - 1) =
            quotientY v v₀ r ^ (p - 2) * quotientY v v₀ r := by
          rw [← Real.rpow_add_one (lt_trans zero_lt_one (hY_gt r hr)).ne']
          congr 1; ring
        rw [hY_rel, ← mul_sub] at hZ_ge
        have hdiv_ge := (div_le_iff₀' hYp2).mpr hZ_ge
        have h2e : ε / quotientY v v₀ r ^ (p - 2) ≤ 2 * ε / quotientY v v₀ r ^ (p - 2) := by
          gcongr; linarith
        linarith
      exact absurd hev_ge (not_eventually_ratio_ge_of_tendsto
        (hsol.v_deriv_cont.mono (subset_insert 0 _)) (hsol₀.v_deriv_cont.mono (subset_insert 0 _))
        (fun r hr ↦ (hdv_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        (fun r hr ↦ (hdv₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        hv₀_pos (fun r hr ↦ (hconv₀ r hr).2.2.2) hdv₀_atTop hY_lim (by positivity))
    · set ε : ℝ := (Y_inf ^ (p - 1) - V_inf ^ k₂ * W_inf ^ k₃) / 3
      have hε : 0 < ε := by dsimp only [ε]; linarith
      set δ : ℝ := ε / Y_inf ^ (p - 2)
      have hδ_pos : 0 < δ := div_pos hε hY_pow2_pos
      have hev_le : ∀ᶠ r in atTop, deriv (deriv v) r / deriv (deriv v₀) r ≤ Y_inf - δ / 4 := by
        have h1 : ∀ᶠ r in atTop,
            quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
              quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r) -
                quotientY v v₀ r ^ (p - 1) ≤ -2 * ε :=
          (hq₂₃_lim.sub hY_pow_lim).eventually (Iic_mem_nhds (by dsimp only [ε]; linarith))
        have h3 : Tendsto (fun r ↦ ε / quotientY v v₀ r ^ (p - 2)) atTop (𝓝 δ) :=
          tendsto_const_nhds.div hY_pow2_lim hY_pow2_pos.ne'
        have h4 : ∀ᶠ r in atTop, δ / 2 ≤ ε / quotientY v v₀ r ^ (p - 2) :=
          h3.eventually (Ici_mem_nhds (half_lt_self hδ_pos))
        have h5 : ∀ᶠ r in atTop, quotientY v v₀ r ≤ Y_inf + δ / 4 :=
          hY_lim.eventually (Iic_mem_nhds (by linarith))
        filter_upwards [eventually_gt_atTop (0 : ℝ), h1, h4, h5] with r hr h1r h4r h5r
        have hYp2 : 0 < quotientY v v₀ r ^ (p - 2) :=
          Real.rpow_pos_of_pos (lt_trans zero_lt_one (hY_gt r hr)) _
        have hfac_ge1 : 1 ≤ 1 + ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v₀ r ^ (p - 1) /
            (r ^ (n - 1) * ((p - 1) * deriv v₀ r ^ (p - 1 - 1) * deriv (deriv v₀) r)) := by
          have hnum_nn : 0 ≤ ((n - 1 : ℕ) : ℝ) * r ^ (n - 1 - 1) * deriv v₀ r ^ (p - 1) :=
            mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hr.le _))
              (Real.rpow_nonneg (hv₀_pos r hr).le _)
          have hden_pos : 0 < r ^ (n - 1) * ((p - 1) * deriv v₀ r ^ (p - 1 - 1) *
              deriv (deriv v₀) r) :=
            mul_pos (pow_pos hr _) (mul_pos (mul_pos (sub_pos.mpr hp)
              (Real.rpow_pos_of_pos (hv₀_pos r hr) _)) (hconv₀ r hr).2.2.2)
          linarith [div_nonneg hnum_nn hden_pos.le]
        have hid := hY_pow_id r hr
        have hZ_le : quotientY v v₀ r ^ (p - 2) *
            (deriv (deriv v) r / deriv (deriv v₀) r) - quotientY v v₀ r ^ (p - 1) ≤ -2 * ε := by
          rw [hid]
          nlinarith only [h1r, hfac_ge1, hε]
        have hY_rel : quotientY v v₀ r ^ (p - 1) =
            quotientY v v₀ r ^ (p - 2) * quotientY v v₀ r := by
          rw [← Real.rpow_add_one (lt_trans zero_lt_one (hY_gt r hr)).ne']
          congr 1; ring
        rw [hY_rel, ← mul_sub] at hZ_le
        have hdiv_le := (le_div_iff₀' hYp2).mpr hZ_le
        have h2e : -2 * ε / quotientY v v₀ r ^ (p - 2) ≤
            -(ε / quotientY v v₀ r ^ (p - 2)) := by
          rw [← neg_div]
          exact div_le_div_of_nonneg_right (by linarith) hYp2.le
        linarith
      exact absurd hev_le (not_eventually_ratio_le_of_tendsto
        (hsol.v_deriv_cont.mono (subset_insert 0 _)) (hsol₀.v_deriv_cont.mono (subset_insert 0 _))
        (fun r hr ↦ (hdv_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        (fun r hr ↦ (hdv₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt)
        hv₀_pos (fun r hr ↦ (hconv₀ r hr).2.2.2) hdv₀_atTop hY_lim (by positivity))
  have hcond : k₁ * k₃ < (p - 1 - k₂) * (p - 1 - α) := by
    have hY_le_V : ∀ r ∈ Ioi 0, quotientY v v₀ r ≤ quotientV v v₀ r := by
      intro r hr
      have h_anti := antitoneOn_Ioi_deriv_nonpos hmono.2.1.antitoneOn hr
        (((hsol.v_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt.fun_div
          (hsol₀.v_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
          (hv₀_pos_val r hr).ne').differentiableAt)
      have hqV_fn : quotientV v v₀ = fun s ↦ v s / v₀ s := funext (quotientV_def v v₀)
      rw [hqV_fn, ((hsol.v_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt.fun_div
        (hsol₀.v_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
        (hv₀_pos_val r hr).ne').deriv] at h_anti
      have hnum_nonpos : deriv v r * v₀ r - v r * deriv v₀ r ≤ 0 := by
        by_contra hgt
        push Not at hgt
        linarith [div_pos hgt (sq_pos_of_ne_zero (hv₀_pos_val r hr).ne')]
      rw [quotientY_def, quotientV_def, div_le_div_iff₀ (hv₀_pos r hr) (hv₀_pos_val r hr)]
      linarith
    have hW_ode_rel : ∀ r ∈ Ioi 0,
        (deriv (quotientW u u₀) r ≤ 0 →
          quotientY v v₀ r ^ k₁ ≤ quotientW u u₀ r ^ (p - 1 - α)) ∧
        (deriv (quotientW u u₀) r < 0 →
          quotientY v v₀ r ^ k₁ < quotientW u u₀ r ^ (p - 1 - α)) := by
      intro r hr
      have hd1 := hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioi isOpen_Ioi
        hsol hu_pos hv_pos hr
      have hd0 := hasDerivAt_rpow_delta_u_rpow hp hn hα_lt isRadialInterval_Ioi isOpen_Ioi
        hsol₀ hu₀_pos hv₀_pos hr
      have hW_hd : HasDerivAt (quotientW u u₀)
          ((deriv (deriv u) r * deriv u₀ r - deriv u r * deriv (deriv u₀) r) /
            deriv u₀ r ^ 2) r :=
        (hdu_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt.fun_div
          (hdu₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
          (hu₀_pos r hr).ne'
      have hW_pow_hd : HasDerivAt (fun t ↦ quotientW u u₀ t ^ (p - 1 - α))
          ((p - 1 - α) * quotientW u u₀ r ^ (p - 1 - α - 1) * deriv (quotientW u u₀) r) r := by
        simpa [Function.comp_def, hW_hd.deriv] using
          (Real.hasDerivAt_rpow_const (Or.inl (lt_trans zero_lt_one (hW_gt r hr)).ne')
            (p := p - 1 - α)).comp r hW_hd
      have heq_nhds : (fun t ↦ (t ^ deltaConst n p α * deriv u₀ t ^ (p - 1 - α)) *
          quotientW u u₀ t ^ (p - 1 - α)) =ᶠ[𝓝 r]
          (fun t ↦ t ^ deltaConst n p α * deriv u t ^ (p - 1 - α)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
        rw [quotientW_def, Real.div_rpow (hu_pos t ht).le (hu₀_pos t ht).le, mul_assoc,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hu₀_pos t ht) _).ne']
      have heq_d := (hd1.congr_of_eventuallyEq heq_nhds).unique (hd0.fun_mul hW_pow_hd)
      have hA_pos : 0 < r ^ deltaConst n p α * deriv u₀ r ^ (p - 1 - α) :=
        mul_pos (Real.rpow_pos_of_pos hr _) (Real.rpow_pos_of_pos (hu₀_pos r hr) _)
      have hA'_pos : 0 < (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α *
          f₁ r * h₁ (v₀ r) :=
        mul_pos (mul_pos (mul_pos (div_pos hδ hn1_pos) (Real.rpow_pos_of_pos hr _))
          (hb1.f₁_pos r hr)) (hb1.h₁_pos (v₀ r) (hv₀_pos_val r hr))
      have h_rhs : (deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α *
          f₁ r * g₁ (v r) =
          ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α *
            f₁ r * h₁ (v₀ r)) * quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r) := by
        rw [quotientQ_def, quotientV_def, div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne']
        field_simp [(hb1.h₁_pos (v₀ r) (hv₀_pos_val r hr)).ne']
      rw [h_rhs] at heq_d
      have hq1 := quotientQ_ge_rpow (k := k₁) (hv₀_pos_val r hr)
        (hb3.q₁_anti (quotientV v v₀ r) (hV_gt r hr).le)
        (hb4.q₁_tendsto (quotientV v v₀ r) (hV_gt r hr).le)
      have hYV := Real.rpow_le_rpow (lt_trans zero_lt_one (hY_gt r hr)).le
        (hY_le_V r hr) hb4.k₁_nonneg
      have hbase : quotientY v v₀ r ^ k₁ ≤ quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r) :=
        le_trans hYV hq1
      have hpos_coeff : 0 < (p - 1 - α) * quotientW u u₀ r ^ (p - 1 - α - 1) :=
        mul_pos (sub_pos.mpr hα_lt)
          (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hW_gt r hr)) _)
      refine ⟨fun hnonpos ↦ ?_, fun hneg ↦ ?_⟩
      · have hterm : (r ^ deltaConst n p α * deriv u₀ r ^ (p - 1 - α)) *
            ((p - 1 - α) * quotientW u u₀ r ^ (p - 1 - α - 1) *
              deriv (quotientW u u₀) r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hA_pos.le
            (mul_nonpos_of_nonneg_of_nonpos hpos_coeff.le hnonpos)
        have hle_mul : ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α *
            f₁ r * h₁ (v₀ r)) * quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r) ≤
            ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α *
              f₁ r * h₁ (v₀ r)) * quotientW u u₀ r ^ (p - 1 - α) := by
          linarith only [heq_d, hterm]
        exact le_trans hbase (le_of_mul_le_mul_left hle_mul hA'_pos)
      · have hterm : (r ^ deltaConst n p α * deriv u₀ r ^ (p - 1 - α)) *
            ((p - 1 - α) * quotientW u u₀ r ^ (p - 1 - α - 1) *
              deriv (quotientW u u₀) r) < 0 :=
          mul_neg_of_pos_of_neg hA_pos (mul_neg_of_pos_of_neg hpos_coeff hneg)
        have hlt_mul : ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α *
            f₁ r * h₁ (v₀ r)) * quotientQ g₁ h₁ (quotientV v v₀ r) (v₀ r) <
            ((deltaConst n p α / ((n - 1 : ℕ) : ℝ)) * r ^ deltaConst n p α *
              f₁ r * h₁ (v₀ r)) * quotientW u u₀ r ^ (p - 1 - α) := by
          linarith only [heq_d, hterm]
        exact lt_of_le_of_lt hbase (lt_of_mul_lt_mul_left hlt_mul hA'_pos.le)
    have hY_ode_rel : ∀ r ∈ Ioi 0,
        (deriv (quotientY v v₀) r ≤ 0 →
          quotientY v v₀ r ^ k₂ * quotientW u u₀ r ^ k₃ ≤ quotientY v v₀ r ^ (p - 1)) ∧
        (deriv (quotientY v v₀) r < 0 →
          quotientY v v₀ r ^ k₂ * quotientW u u₀ r ^ k₃ < quotientY v v₀ r ^ (p - 1)) := by
      intro r hr
      have hd1 := hasDerivAt_rpow_v_of_pos isOpen_Ioi hsol hu_pos hv_pos hr
      have hd0 := hasDerivAt_rpow_v_of_pos isOpen_Ioi hsol₀ hu₀_pos hv₀_pos hr
      have hY_hd : HasDerivAt (quotientY v v₀)
          ((deriv (deriv v) r * deriv v₀ r - deriv v r * deriv (deriv v₀) r) /
            deriv v₀ r ^ 2) r :=
        (hdv_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt.fun_div
          (hdv₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hr)).hasDerivAt
          (hv₀_pos r hr).ne'
      have hY_pow_hd : HasDerivAt (fun t ↦ quotientY v v₀ t ^ (p - 1))
          ((p - 1) * quotientY v v₀ r ^ (p - 1 - 1) * deriv (quotientY v v₀) r) r := by
        simpa [Function.comp_def, hY_hd.deriv] using
          (Real.hasDerivAt_rpow_const (Or.inl (lt_trans zero_lt_one (hY_gt r hr)).ne')
            (p := p - 1)).comp r hY_hd
      have heq_nhds : (fun t ↦ (t ^ (n - 1) * deriv v₀ t ^ (p - 1)) *
          quotientY v v₀ t ^ (p - 1)) =ᶠ[𝓝 r]
          (fun t ↦ t ^ (n - 1) * deriv v t ^ (p - 1)) := by
        filter_upwards [isOpen_Ioi.mem_nhds hr] with t ht
        rw [quotientY_def, Real.div_rpow (hv_pos t ht).le (hv₀_pos t ht).le, mul_assoc,
          mul_div_cancel₀ _ (Real.rpow_pos_of_pos (hv₀_pos t ht) _).ne']
      have heq_d := (hd1.congr_of_eventuallyEq heq_nhds).unique (hd0.fun_mul hY_pow_hd)
      have hB_pos : 0 < r ^ (n - 1) * deriv v₀ r ^ (p - 1) :=
        mul_pos (pow_pos hr _) (Real.rpow_pos_of_pos (hv₀_pos r hr) _)
      have hB'_pos : 0 < r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r) :=
        mul_pos (mul_pos (mul_pos (pow_pos hr _) (hb1.f₂_pos r hr))
          (hb1.h₂_pos (v₀ r) (hv₀_pos_val r hr))) (hb1.h₃_pos (deriv u₀ r) (hu₀_pos r hr))
      have h_rhs : r ^ (n - 1) * f₂ r * g₂ (v r) * g₃ (deriv u r) =
          (r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)) *
            (quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
              quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r)) := by
        rw [quotientQ_def, quotientQ_def, quotientV_def, quotientW_def,
          div_mul_cancel₀ (v r) (hv₀_pos_val r hr).ne',
          div_mul_cancel₀ (deriv u r) (hu₀_pos r hr).ne']
        field_simp [(hb1.h₂_pos (v₀ r) (hv₀_pos_val r hr)).ne',
          (hb1.h₃_pos (deriv u₀ r) (hu₀_pos r hr)).ne']
      rw [h_rhs] at heq_d
      have hq2 := quotientQ_ge_rpow (k := k₂) (hv₀_pos_val r hr)
        (hb3.q₂_anti (quotientV v v₀ r) (hV_gt r hr).le)
        (hb4.q₂_tendsto (quotientV v v₀ r) (hV_gt r hr).le)
      have hq3 := quotientQ_ge_rpow (k := k₃) (hu₀_pos r hr)
        (hb3.q₃_anti (quotientW u u₀ r) (hW_gt r hr).le)
        (hb4.q₃_tendsto (quotientW u u₀ r) (hW_gt r hr).le)
      have hYV := Real.rpow_le_rpow (lt_trans zero_lt_one (hY_gt r hr)).le
        (hY_le_V r hr) hb4.k₂_nonneg
      have hbase : quotientY v v₀ r ^ k₂ * quotientW u u₀ r ^ k₃ ≤
          quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
            quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r) :=
        mul_le_mul (le_trans hYV hq2) hq3
          (Real.rpow_nonneg (lt_trans zero_lt_one (hW_gt r hr)).le _)
          (le_trans (Real.rpow_nonneg (lt_trans zero_lt_one (hY_gt r hr)).le _)
            (le_trans hYV hq2))
      have hpos_coeff : 0 < (p - 1) * quotientY v v₀ r ^ (p - 1 - 1) :=
        mul_pos (sub_pos.mpr hp)
          (Real.rpow_pos_of_pos (lt_trans zero_lt_one (hY_gt r hr)) _)
      refine ⟨fun hnonpos ↦ ?_, fun hneg ↦ ?_⟩
      · have hterm : (r ^ (n - 1) * deriv v₀ r ^ (p - 1)) *
            ((p - 1) * quotientY v v₀ r ^ (p - 1 - 1) * deriv (quotientY v v₀) r) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hB_pos.le
            (mul_nonpos_of_nonneg_of_nonpos hpos_coeff.le hnonpos)
        have hle_mul : (r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)) *
            (quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
              quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r)) ≤
            (r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)) *
              quotientY v v₀ r ^ (p - 1) := by
          linarith only [heq_d, hterm]
        exact le_trans hbase (le_of_mul_le_mul_left hle_mul hB'_pos)
      · have hterm : (r ^ (n - 1) * deriv v₀ r ^ (p - 1)) *
            ((p - 1) * quotientY v v₀ r ^ (p - 1 - 1) * deriv (quotientY v v₀) r) < 0 :=
          mul_neg_of_pos_of_neg hB_pos (mul_neg_of_pos_of_neg hpos_coeff hneg)
        have hlt_mul : (r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)) *
            (quotientQ g₂ h₂ (quotientV v v₀ r) (v₀ r) *
              quotientQ g₃ h₃ (quotientW u u₀ r) (deriv u₀ r)) <
            (r ^ (n - 1) * f₂ r * h₂ (v₀ r) * h₃ (deriv u₀ r)) *
              quotientY v v₀ r ^ (p - 1) := by
          linarith only [heq_d, hterm]
        exact lt_of_le_of_lt hbase (lt_of_mul_lt_mul_left hlt_mul hB'_pos.le)
    have hsub12 : Icc (1 : ℝ) 2 ⊆ Ioi 0 := fun x hx ↦ lt_of_lt_of_le zero_lt_one hx.1
    obtain ⟨r₁, hr₁_mem, hr₁_mvt⟩ := exists_hasDerivAt_eq_slope (quotientW u u₀)
      (deriv (quotientW u u₀)) (by norm_num : (1 : ℝ) < 2)
      ((hsol.u_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub12 hx))).div
        (hsol₀.u_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub12 hx)))
        (fun x hx ↦ (hu₀_pos x (hsub12 hx)).ne'))
      (fun x hx ↦ ((hdu_diff.differentiableAt (isOpen_Ioi.mem_nhds
        (hsub12 (Ioo_subset_Icc_self hx)))).hasDerivAt.fun_div
        (hdu₀_diff.differentiableAt (isOpen_Ioi.mem_nhds
          (hsub12 (Ioo_subset_Icc_self hx)))).hasDerivAt
        (hu₀_pos x (hsub12 (Ioo_subset_Icc_self hx))).ne').differentiableAt.hasDerivAt)
    have hr₁ : r₁ ∈ Ioi 0 := lt_trans zero_lt_one hr₁_mem.1
    have hW_r₁_neg : deriv (quotientW u u₀) r₁ < 0 := by
      have hltW := hmono.2.2.1 (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0)
        (by norm_num)
      linarith only [hr₁_mvt, hltW]
    obtain ⟨r₂, hr₂_mem, hr₂_mvt⟩ := exists_hasDerivAt_eq_slope (quotientY v v₀)
      (deriv (quotientY v v₀)) (by norm_num : (1 : ℝ) < 2)
      ((hsol.v_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub12 hx))).div
        (hsol₀.v_deriv_cont.mono (fun x hx ↦ mem_insert_of_mem 0 (hsub12 hx)))
        (fun x hx ↦ (hv₀_pos x (hsub12 hx)).ne'))
      (fun x hx ↦ ((hdv_diff.differentiableAt (isOpen_Ioi.mem_nhds
        (hsub12 (Ioo_subset_Icc_self hx)))).hasDerivAt.fun_div
        (hdv₀_diff.differentiableAt (isOpen_Ioi.mem_nhds
          (hsub12 (Ioo_subset_Icc_self hx)))).hasDerivAt
        (hv₀_pos x (hsub12 (Ioo_subset_Icc_self hx))).ne').differentiableAt.hasDerivAt)
    have hr₂ : r₂ ∈ Ioi 0 := lt_trans zero_lt_one hr₂_mem.1
    have hY_r₂_neg : deriv (quotientY v v₀) r₂ < 0 := by
      have hltY := hmono.2.2.2 (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0)
        (by norm_num)
      linarith only [hr₂_mvt, hltY]
    have hk₂_lt : k₂ < p - 1 := by
      have hlt := (hY_ode_rel r₂ hr₂).2 hY_r₂_neg
      have hW_ge1 : 1 ≤ quotientW u u₀ r₂ ^ k₃ :=
        Real.one_le_rpow (hW_gt r₂ hr₂).le hb4.k₃_nonneg
      have hY_nn : 0 ≤ quotientY v v₀ r₂ ^ k₂ :=
        Real.rpow_nonneg (lt_trans zero_lt_one (hY_gt r₂ hr₂)).le _
      have hlt2 : quotientY v v₀ r₂ ^ k₂ < quotientY v v₀ r₂ ^ (p - 1) := by
        nlinarith only [hlt, hW_ge1, hY_nn]
      exact (Real.rpow_lt_rpow_left_iff (hY_gt r₂ hr₂)).mp hlt2
    rcases eq_or_lt_of_le hb4.k₃_nonneg with hk₃0 | hk₃_pos
    · rw [← hk₃0, mul_zero]
      exact mul_pos (sub_pos.mpr hk₂_lt) (sub_pos.mpr hα_lt)
    · have h1 := (hW_ode_rel r₁ hr₁).2 hW_r₁_neg
      have hY_r₁_nonpos : deriv (quotientY v v₀) r₁ ≤ 0 :=
        antitoneOn_Ioi_deriv_nonpos hmono.2.2.2.antitoneOn hr₁
          (((hdv_diff.differentiableAt (isOpen_Ioi.mem_nhds hr₁)).hasDerivAt.fun_div
            (hdv₀_diff.differentiableAt (isOpen_Ioi.mem_nhds hr₁)).hasDerivAt
            (hv₀_pos r₁ hr₁).ne').differentiableAt)
      have h2 := (hY_ode_rel r₁ hr₁).1 hY_r₁_nonpos
      have hY_r₁_gt1 := hY_gt r₁ hr₁
      have hW_r₁_gt1 := hW_gt r₁ hr₁
      have hY_pow_sub : quotientY v v₀ r₁ ^ (p - 1) =
          quotientY v v₀ r₁ ^ k₂ * quotientY v v₀ r₁ ^ (p - 1 - k₂) := by
        rw [← Real.rpow_add (lt_trans zero_lt_one hY_r₁_gt1)]
        ring_nf
      rw [hY_pow_sub] at h2
      have h3 : quotientW u u₀ r₁ ^ k₃ ≤ quotientY v v₀ r₁ ^ (p - 1 - k₂) :=
        le_of_mul_le_mul_left h2 (Real.rpow_pos_of_pos (lt_trans zero_lt_one hY_r₁_gt1) _)
      have h4 := Real.rpow_le_rpow (Real.rpow_nonneg (lt_trans zero_lt_one hW_r₁_gt1).le _) h3
        (sub_pos.mpr hα_lt).le
      have h5 := Real.rpow_lt_rpow (Real.rpow_pos_of_pos (lt_trans zero_lt_one hY_r₁_gt1) _).le h1
        hk₃_pos
      rw [← Real.rpow_mul (lt_trans zero_lt_one hW_r₁_gt1).le,
        ← Real.rpow_mul (lt_trans zero_lt_one hY_r₁_gt1).le] at h4
      rw [← Real.rpow_mul (lt_trans zero_lt_one hY_r₁_gt1).le,
        ← Real.rpow_mul (lt_trans zero_lt_one hW_r₁_gt1).le] at h5
      have h6 : quotientY v v₀ r₁ ^ (k₁ * k₃) <
          quotientY v v₀ r₁ ^ ((p - 1 - k₂) * (p - 1 - α)) := by
        have hcomm : k₃ * (p - 1 - α) = (p - 1 - α) * k₃ := mul_comm _ _
        rw [hcomm] at h4
        exact lt_of_lt_of_le h5 h4
      exact (Real.rpow_lt_rpow_left_iff hY_r₁_gt1).mp h6
  have hV_eq_one : V_inf = 1 := by
    by_contra hne
    have hV_gt1 : 1 < V_inf := lt_of_le_of_ne hV_inf_ge (Ne.symm hne)
    have hV_pos : 0 < V_inf := lt_trans zero_lt_one hV_gt1
    have hW_pos : 0 < W_inf := lt_of_lt_of_le zero_lt_one hW_inf_ge
    have h1 : V_inf ^ (p - 1 - k₂) = W_inf ^ k₃ := by
      have hy : V_inf ^ (p - 1) = V_inf ^ k₂ * W_inf ^ k₃ := by
        simpa [hVY_eq] using hY_pow_eq
      have hsplit : V_inf ^ (p - 1) = V_inf ^ k₂ * V_inf ^ (p - 1 - k₂) := by
        rw [← Real.rpow_add hV_pos]
        congr 1; ring
      rw [hsplit] at hy
      exact mul_left_cancel₀ (Real.rpow_pos_of_pos hV_pos _).ne' hy
    have h2 : V_inf ^ ((p - 1 - k₂) * (p - 1 - α)) = V_inf ^ (k₁ * k₃) := by
      calc V_inf ^ ((p - 1 - k₂) * (p - 1 - α))
          = (V_inf ^ (p - 1 - k₂)) ^ (p - 1 - α) := Real.rpow_mul hV_pos.le _ _
        _ = (W_inf ^ k₃) ^ (p - 1 - α) := by rw [h1]
        _ = W_inf ^ (k₃ * (p - 1 - α)) := (Real.rpow_mul hW_pos.le _ _).symm
        _ = W_inf ^ ((p - 1 - α) * k₃) := by rw [mul_comm k₃ (p - 1 - α)]
        _ = (W_inf ^ (p - 1 - α)) ^ k₃ := Real.rpow_mul hW_pos.le _ _
        _ = (V_inf ^ k₁) ^ k₃ := by rw [hW_pow_eq]
        _ = V_inf ^ (k₁ * k₃) := (Real.rpow_mul hV_pos.le _ _).symm
    have hlt := (Real.rpow_lt_rpow_left_iff hV_gt1).mpr hcond
    linarith
  have hY_eq_one : Y_inf = 1 := hVY_eq.symm.trans hV_eq_one
  have hW_eq_one : W_inf = 1 := by
    by_contra hne
    have hW_gt1 : 1 < W_inf := lt_of_le_of_ne hW_inf_ge (Ne.symm hne)
    have hW_pow1 : W_inf ^ (p - 1 - α) = 1 := by
      rw [hW_pow_eq, hV_eq_one, Real.one_rpow]
    have hgt : 1 < W_inf ^ (p - 1 - α) := Real.one_lt_rpow hW_gt1 (sub_pos.mpr hα_lt)
    linarith
  have hU_eq_one : U_inf = 1 := hUW_eq.trans hW_eq_one
  exact ⟨hU_eq_one ▸ hU_lim, hV_eq_one ▸ hV_lim, hW_eq_one ▸ hW_lim, hY_eq_one ▸ hY_lim⟩

end Papers.arxiv_2307_00585

end
