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
public import Papers.arxiv_2310_13668.GeometryDefs
public import Papers.arxiv_2310_13668.GConvexity

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Convex.Continuous

/-!
# Characterization and Second-Order Bounds for $\mathcal{G}$-Convex Functions

Formalization of the second half of Section 4.1 (`prp:gconv:characterization`,
`lmm:gconv:second:deriv`) and Appendix B.2 of Christof Schötz,
*Variance Inequalities for Transformed Fréchet Means in Hadamard Spaces* (`arXiv:2310.13668v4`),
including the secant characterization of $\mathcal{G}$-convexity and `HasSecondTaylorAt`.
-/

public section

open Filter MeasureTheory Set
open scoped Topology ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13668

noncomputable section

private lemma isGConvexOn_secant_le {I : Set ℝ} {f g : ℝ → ℝ} (hI : Convex ℝ I)
    (hf : IsGConvexOn f I) (hg : IsInClassG g) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (hg₁ : g t₁ = f t₁) (hg₂ : g t₂ = f t₂) :
    ∀ t ∈ Icc t₁ t₂, f t ≤ g t := fun t ht ↦ by
  rcases eq_or_lt_of_le ht.1 with rfl | h1t; · exact hg₁.symm.le
  rcases eq_or_lt_of_le ht.2 with rfl | ht2; · exact hg₂.symm.le
  by_contra! hgt
  obtain ⟨g', hg', hg't, hg'_le⟩ := (isGConvexOn_iff.1 hf) t (hI.ordConnected.out ht₁ ht₂ ht)
  have heq := eq_of_isInClassG_wiggle hg' hg h1t ht2
    (hg₁ ▸ hg'_le t₁ ht₁) (hg't ▸ hgt.le) (hg₂ ▸ hg'_le t₂ ht₂); subst heq; linarith

private lemma isGConvexOn_secant_exists {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : IsGConvexOn f I) {t₁ t₂ : ℝ} (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) :
    ∃ g, IsInClassG g ∧ g t₁ = f t₁ ∧ g t₂ = f t₂ ∧ ∀ t ∈ Icc t₁ t₂, f t ≤ g t := by
  obtain ⟨g, hg, h1, h2⟩ := exists_isInClassG_eq_pair_of_lipschitz
    (lipschitzOnWith_one_of_isGConvexOn hf) (nonneg_of_isGConvexOn hf) ht₁ ht₂
    (abs_sub_le_add_of_isGConvexOn hf ht₁ ht₂)
  exact ⟨g, hg, h1, h2, isGConvexOn_secant_le hI hf hg ht₁ ht₂ h1 h2⟩

private lemma convexOn_of_secant_inClassG {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hsec : ∀ x ∈ I, ∀ y ∈ I, x < y →
      ∃ g, IsInClassG g ∧ g x = f x ∧ g y = f y ∧ ∀ t ∈ Icc x y, f t ≤ g t) : ConvexOn ℝ I f := by
  refine ⟨hI, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have aux {u v p q : ℝ} (hu : u ∈ I) (hv : v ∈ I) (huv : u < v) (hp : 0 ≤ p) (hq : 0 ≤ q)
      (hpq : p + q = 1) : f (p * u + q * v) ≤ p * f u + q * f v := by
    obtain ⟨g, hg, hgu, hgv, htop⟩ := hsec u hu v hv huv
    rcases isInClassG_iff.1 hg with ⟨t₀, h, _, rfl⟩
    have hconv := (convexOn_univ_inClassG t₀ h).2 (mem_univ u) (mem_univ v) hp hq hpq
    simp only [smul_eq_mul, hgu, hgv] at hconv
    have hmem : p * u + q * v ∈ Icc u v :=
      ⟨by linarith [mul_le_mul_of_nonneg_left huv.le hq,
            show p * u + q * u = u by rw [← add_mul, hpq, one_mul]],
       by linarith [mul_le_mul_of_nonneg_left huv.le hp,
            show p * v + q * v = v by rw [← add_mul, hpq, one_mul]]⟩
    linarith [htop _ hmem]
  simp only [smul_eq_mul]; rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact aux hx hy hxy ha hb hab
  · rw [← add_mul, hab, one_mul, ← add_mul, hab, one_mul]
  · rw [add_comm (a * x), add_comm (a * f x)]; exact aux hy hx hyx hb ha (by linarith)

/-- Every $\mathcal{G}$-convex function on a convex set $I \subseteq \mathbb{R}$ is convex
(`prp:gconv:fun` (iii)). -/
theorem convexOn_of_isGConvexOn {I : Set ℝ} (hI : Convex ℝ I) {f : ℝ → ℝ}
    (hf : IsGConvexOn f I) : ConvexOn ℝ I f :=
  convexOn_of_secant_inClassG hI fun _ hx _ hy _ ↦ isGConvexOn_secant_exists hI hf hx hy

private lemma secant_upper_lower_outside {I : Set ℝ} {f g : ℝ → ℝ}
    (hsec : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ < t₂ →
      ∃ g, IsInClassG g ∧ g t₁ = f t₁ ∧ g t₂ = f t₂ ∧ ∀ t ∈ Icc t₁ t₂, f t ≤ g t)
    (hg : IsInClassG g) {a b x : ℝ} (ha : a ∈ I) (hb : b ∈ I) (hab : a < b)
    (hga : g a = f a) (hgb : g b = f b) (hx : x ∈ I) (hx_not : x ∉ Icc a b) : g x ≤ f x := by
  by_contra! hgt; rw [mem_Icc, not_and_or, not_le, not_le] at hx_not
  rcases hx_not with hxa | hbx
  · obtain ⟨g', hg', _, _, hg'_top⟩ := hsec x hx b hb (hxa.trans hab)
    have := eq_of_isInClassG_wiggle hg' hg hxa hab (by linarith)
      (by rw [hga]; exact hg'_top a ⟨hxa.le, hab.le⟩) (by linarith); subst this; linarith
  · obtain ⟨g', hg', _, _, hg'_top⟩ := hsec a ha x hx (hab.trans hbx)
    have := eq_of_isInClassG_wiggle hg' hg hab hbx (by linarith)
      (by rw [hgb]; exact hg'_top b ⟨hab.le, hbx.le⟩) (by linarith); subst this; linarith

/-- Any $\mathcal{G}$-interpolant matching $f$ at $t_1 < t_2$ lies above $f$ on $[t_1, t_2]$ and
below $f$ on $I \setminus [t_1, t_2]$ (`prp:gconv:characterization` (i)). -/
theorem isGConvexOn_secant_le_and_ge {I : Set ℝ} (hI : Convex ℝ I) {f g : ℝ → ℝ}
    (hf : IsGConvexOn f I) (hg : IsInClassG g) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ I) (ht₂ : t₂ ∈ I) (ht₁₂ : t₁ < t₂) (hg₁ : g t₁ = f t₁) (hg₂ : g t₂ = f t₂) :
    (∀ t ∈ Icc t₁ t₂, f t ≤ g t) ∧ (∀ t ∈ I \ Icc t₁ t₂, g t ≤ f t) :=
  ⟨isGConvexOn_secant_le hI hf hg ht₁ ht₂ hg₁ hg₂, fun _ ⟨htI, ht_not⟩ ↦
    secant_upper_lower_outside (fun _ ha _ hb _ ↦ isGConvexOn_secant_exists hI hf ha hb)
      hg ht₁ ht₂ ht₁₂ hg₁ hg₂ htI ht_not⟩

private lemma hasRightDerivAt_of_convexOn_of_lipschitzOnWith {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ I f) (hf_lip : LipschitzOnWith 1 f I)
    {t : ℝ} (ht : t ∈ rightTrim I) : ∃ d, HasRightDerivAt f d t := by
  obtain ⟨htI, s₂, hs₂, hts₂⟩ := mem_rightTrim_iff.1 ht
  have hsub : Ioo t s₂ ⊆ {y ∈ I | t < y} :=
    fun y hy ↦ ⟨hI.ordConnected.out htI hs₂ ⟨hy.1.le, hy.2.le⟩, hy.1⟩
  have hbdd : BddBelow (slope f t '' Ioo t s₂) := ⟨-1, by
    rintro _ ⟨y, hy, rfl⟩
    have hd := hf_lip.dist_le_mul y (hsub hy).1 t htI
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_pos (sub_pos.2 hy.1)] at hd
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hy.1)]; linarith [(abs_le.1 hd).1]⟩
  refine ⟨sInf (slope f t '' Ioo t s₂), ?_⟩
  rw [hasRightDerivAt_iff, hasDerivWithinAt_iff_tendsto_slope,
    sdiff_singleton_eq_self self_notMem_Ioi]
  exact ((hf_conv.monotoneOn_slope_gt htI).mono hsub).tendsto_nhdsWithin_Ioo_right
    (nonempty_Ioo.2 hts₂) hbdd

private lemma hasLeftDerivAt_of_convexOn_of_lipschitzOnWith {I : Set ℝ} (hI : Convex ℝ I)
    {f : ℝ → ℝ} (hf_conv : ConvexOn ℝ I f) (hf_lip : LipschitzOnWith 1 f I)
    {t : ℝ} (ht : t ∈ leftTrim I) : ∃ d, HasLeftDerivAt f d t := by
  obtain ⟨htI, s₁, hs₁, hs₁t⟩ := mem_leftTrim_iff.1 ht
  have hsub : Ioo s₁ t ⊆ {y ∈ I | y < t} :=
    fun y hy ↦ ⟨hI.ordConnected.out hs₁ htI ⟨hy.1.le, hy.2.le⟩, hy.2⟩
  have hbdd : BddAbove (slope f t '' Ioo s₁ t) := ⟨1, by
    rintro _ ⟨y, hy, rfl⟩
    have hd := hf_lip.dist_le_mul t htI y (hsub hy).1
    simp only [NNReal.coe_one, one_mul, Real.dist_eq, abs_of_pos (sub_pos.2 hy.2)] at hd
    rw [slope_comm, slope_def_field, div_le_one (sub_pos.2 hy.2)]; linarith [(abs_le.1 hd).2]⟩
  refine ⟨sSup (slope f t '' Ioo s₁ t), ?_⟩
  rw [hasLeftDerivAt_iff, hasDerivWithinAt_iff_tendsto_slope,
    sdiff_singleton_eq_self self_notMem_Iio]
  exact ((hf_conv.monotoneOn_slope_lt htI).mono hsub).tendsto_nhdsWithin_Ioo_left
    (nonempty_Ioo.2 hs₁t) hbdd

private lemma inClassG_params_eq_of_values {g : ℝ → ℝ} (hg : IsInClassG g)
    {t₁ t₂ : ℝ} (ht : t₁ < t₂) :
    let m := ((g t₂ + g t₁) / 2) * ((g t₂ - g t₁) / (t₂ - t₁))
    let s := (t₂ + t₁) / 2 - m; let h2 := (g t₂ ^ 2 + g t₁ ^ 2) / 2 - ((t₂ - t₁) / 2) ^ 2 - m ^ 2
    ∀ t, g t = Real.sqrt ((t - s) ^ 2 + h2) := by
  rcases isInClassG_iff.1 hg with ⟨s₀, h, hh, rfl⟩
  obtain ⟨hs_eq, -⟩ := inClassG_pair_params (s := s₀) (h := h) ht.ne hh rfl rfl
  have h1_sq := inClassG_sq_eq (s := s₀) (h := h) (t := t₁) rfl; have hne := sub_ne_zero.2 ht.ne'
  set m := ((inClassG s₀ h t₂ + inClassG s₀ h t₁) / 2) *
    ((inClassG s₀ h t₂ - inClassG s₀ h t₁) / (t₂ - t₁))
  have hs_m : s₀ = (t₂ + t₁) / 2 - m := by
    (conv_lhs => rw [hs_eq]); dsimp [m]; field_simp [hne]; ring
  have hh_m : h ^ 2 = (inClassG s₀ h t₂ ^ 2 + inClassG s₀ h t₁ ^ 2) / 2 -
      ((t₂ - t₁) / 2) ^ 2 - m ^ 2 := by
    rw [show h ^ 2 = inClassG s₀ h t₁ ^ 2 - (t₁ - ((t₂ + t₁) / 2 - m)) ^ 2 by rw [← hs_m]; linarith]
    dsimp [m]; field_simp [hne]; ring
  intro _ s h2 t; dsimp only [s, h2]; rw [← hs_m, ← hh_m, inClassG_def]

/-- Secant characterization of $\mathcal{G}$-convexity (`prp:gconv:characterization` (ii)). -/
theorem isGConvexOn_of_secant_upper {I : Set ℝ} {f : ℝ → ℝ}
    (hI : Convex ℝ I) (hI_nt : I.Nontrivial)
    (hsec : ∀ t₁ ∈ I, ∀ t₂ ∈ I, t₁ < t₂ →
      ∃ g, IsInClassG g ∧ g t₁ = f t₁ ∧ g t₂ = f t₂ ∧ ∀ t ∈ Icc t₁ t₂, f t ≤ g t) :
    (∀ t ∈ rightTrim I, ∃ d, HasRightDerivAt f d t) ∧
      (∀ t ∈ leftTrim I, ∃ d, HasLeftDerivAt f d t) ∧
      (∀ t₀ ∈ I, ∀ v₀ ∈ semiDerivs f I t₀,
        let g : ℝ → ℝ := fun s ↦
          Real.sqrt (f t₀ ^ 2 + 2 * (s - t₀) * f t₀ * v₀ + (s - t₀) ^ 2)
        IsInClassG g ∧ g t₀ = f t₀ ∧ ∀ t ∈ I, g t ≤ f t) ∧
      IsGConvexOn f I := by
  have hg_nn {g : ℝ → ℝ} (hg : IsInClassG g) (u : ℝ) : 0 ≤ g u := by
    rcases isInClassG_iff.1 hg with ⟨_, _, _, rfl⟩; exact inClassG_nonneg _ _ _
  have hf_nonneg : ∀ t ∈ I, 0 ≤ f t := fun t ht ↦ by
    obtain ⟨s, hs, hst⟩ := hI_nt.exists_ne t; rcases lt_or_gt_of_ne hst with h | h
    · obtain ⟨_, hg, -, hq, -⟩ := hsec s hs t ht h; exact hq ▸ hg_nn hg t
    · obtain ⟨_, hg, hq, -, -⟩ := hsec t ht s hs h; exact hq ▸ hg_nn hg t
  have hf_lip : LipschitzOnWith 1 f I := LipschitzOnWith.of_dist_le_mul fun t₁ ht₁ t₂ ht₂ ↦ by
    rw [NNReal.coe_one, one_mul, Real.dist_eq, Real.dist_eq]
    wlog h12 : t₁ ≤ t₂ generalizing t₁ t₂ ht₁ ht₂
    · simpa [abs_sub_comm] using this t₂ ht₂ t₁ ht₁ (le_of_not_ge h12)
    rcases h12.eq_or_lt with rfl | hlt; · simp
    obtain ⟨_, hg, h1, h2, -⟩ := hsec t₁ ht₁ t₂ ht₂ hlt
    rcases isInClassG_iff.1 hg with ⟨s, h, _, rfl⟩
    simpa [Real.dist_eq, h1, h2] using (lipschitzWith_one_inClassG s h).dist_le_mul t₁ t₂
  have hf_conv := convexOn_of_secant_inClassG hI hsec
  have h_right : ∀ t ∈ rightTrim I, ∃ d, HasRightDerivAt f d t :=
    fun _ ↦ hasRightDerivAt_of_convexOn_of_lipschitzOnWith hI hf_conv hf_lip
  have h_left : ∀ t ∈ leftTrim I, ∃ d, HasLeftDerivAt f d t :=
    fun _ ↦ hasLeftDerivAt_of_convexOn_of_lipschitzOnWith hI hf_conv hf_lip
  have h_tan : ∀ t₀ ∈ I, ∀ v₀ ∈ semiDerivs f I t₀,
      let g : ℝ → ℝ := fun s ↦ Real.sqrt (f t₀ ^ 2 + 2 * (s - t₀) * f t₀ * v₀ + (s - t₀) ^ 2)
      IsInClassG g ∧ g t₀ = f t₀ ∧ ∀ t ∈ I, g t ≤ f t := fun t₀ ht₀ v₀ hv₀ ↦ by
    obtain ⟨tP, tM, hp_mem, hm_mem, hlt_seq, _, hp_lim, hm_lim, hsl_lim⟩ :=
      exists_seq_slope_tendsto_of_mem_semiDerivs hI hI_nt ht₀
        (fun h ↦ h_right t₀ h) (fun h ↦ h_left t₀ h) hv₀
    have hv_sq : v₀ ^ 2 ≤ 1 := by
      have : |v₀| ≤ 1 := le_of_tendsto hsl_lim.abs (Eventually.of_forall fun n ↦ by
        have hpos := sub_pos.2 (hlt_seq n); rw [abs_div, abs_of_pos hpos, div_le_one hpos]
        simpa [Real.dist_eq, abs_of_pos hpos] using
          hf_lip.dist_le_mul (tP n) (hp_mem n) (tM n) (hm_mem n))
      rw [← sq_abs v₀]; nlinarith [abs_nonneg v₀]
    set sInf := t₀ - f t₀ * v₀; set hInf := Real.sqrt ((1 - v₀ ^ 2) * f t₀ ^ 2)
    have h_sq_h : hInf ^ 2 = (1 - v₀ ^ 2) * f t₀ ^ 2 :=
      Real.sq_sqrt (mul_nonneg (sub_nonneg.2 hv_sq) (sq_nonneg _))
    have hg_eq (s : ℝ) : Real.sqrt (f t₀ ^ 2 + 2 * (s - t₀) * f t₀ * v₀ + (s - t₀) ^ 2) =
        inClassG sInf hInf s := by rw [inClassG_def, h_sq_h]; congr 1; dsimp [sInf]; ring
    have hg_t0 : Real.sqrt (f t₀ ^ 2 + 2 * (t₀ - t₀) * f t₀ * v₀ + (t₀ - t₀) ^ 2) = f t₀ := by
      simpa using Real.sqrt_sq (hf_nonneg t₀ ht₀)
    refine ⟨isInClassG_iff.2 ⟨sInf, hInf, Real.sqrt_nonneg _, funext hg_eq⟩, hg_t0, fun x hxI ↦ ?_⟩
    rcases eq_or_ne x t₀ with rfl | hx_ne; · exact hg_t0.le
    choose g_n hg_n_inG hg_n_m hg_n_p _ using
      fun n : ℕ ↦ hsec (tM n) (hm_mem n) (tP n) (hp_mem n) (hlt_seq n)
    have hfc := hf_lip.continuousOn.continuousWithinAt ht₀
    have hfp := hfc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hp_lim, Eventually.of_forall hp_mem⟩)
    have hfm := hfc.tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hm_lim, Eventually.of_forall hm_mem⟩)
    have hm_t : Tendsto (fun n ↦ ((f (tP n) + f (tM n)) / 2) *
        ((f (tP n) - f (tM n)) / (tP n - tM n))) atTop (𝓝 (f t₀ * v₀)) := by
      simpa [show ((f t₀ + f t₀) / 2) * v₀ = f t₀ * v₀ by ring] using
        ((hfp.add hfm).div_const 2).mul hsl_lim
    have h_lim_eq : (x - ((t₀ + t₀) / 2 - f t₀ * v₀)) ^ 2 + ((f t₀ ^ 2 + f t₀ ^ 2) / 2 -
        ((t₀ - t₀) / 2) ^ 2 - (f t₀ * v₀) ^ 2) = (x - sInf) ^ 2 + hInf ^ 2 := by
      rw [h_sq_h]; dsimp [sInf]; ring
    have hgn : Tendsto (fun n ↦ g_n n x) atTop (𝓝 (Real.sqrt ((x - sInf) ^ 2 + hInf ^ 2))) :=
      (Real.continuous_sqrt.continuousAt.tendsto.comp (h_lim_eq ▸
        ((tendsto_const_nhds.sub (((hp_lim.add hm_lim).div_const 2).sub hm_t)).pow 2).add
          ((((hfp.pow 2).add (hfm.pow 2)).div_const 2).sub
            (((hp_lim.sub hm_lim).div_const 2).pow 2) |>.sub (hm_t.pow 2)))).congr fun n ↦
        (by have hp := inClassG_params_eq_of_values (hg_n_inG n) (hlt_seq n) x
            rwa [hg_n_m n, hg_n_p n] at hp : g_n n x = _).symm
    dsimp only; rw [hg_eq x, inClassG_def]
    refine le_of_tendsto hgn (Filter.Eventually.mono ?_ fun n hn ↦ secant_upper_lower_outside
      hsec (hg_n_inG n) (hm_mem n) (hp_mem n) (hlt_seq n) (hg_n_m n) (hg_n_p n) hxI hn)
    rcases lt_or_gt_of_ne hx_ne with h | h
    · exact (hm_lim.eventually (Ioi_mem_nhds h)).mono fun _ hn hm ↦ lt_irrefl x (hn.trans_le hm.1)
    · exact (hp_lim.eventually (Iio_mem_nhds h)).mono fun _ hn hm ↦ lt_irrefl x (hm.2.trans_lt hn)
  refine ⟨h_right, h_left, h_tan, isGConvexOn_iff.2 fun t₀ ht₀ ↦ ?_⟩
  by_cases hrt : t₀ ∈ rightTrim I
  · refine ⟨_, h_tan t₀ ht₀ (rightDeriv f t₀) ?_⟩
    by_cases hlt : t₀ ∈ leftTrim I
    · rw [semiDerivs_of_mem_interiorInterval (mem_interiorInterval_iff.2 ⟨hlt, hrt⟩)]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rw [semiDerivs_of_mem_rightTrim_not_leftTrim hrt hlt, mem_singleton_iff]
  · have hlt := mem_leftTrim_of_not_rightTrim hI_nt ht₀ hrt
    exact ⟨_, h_tan t₀ ht₀ (leftDeriv f t₀)
      (by rw [semiDerivs_of_mem_leftTrim_not_rightTrim hlt hrt, mem_singleton_iff])⟩

/-- Second-order Taylor expansion predicate at $s$ with first derivative $f'$ and second
derivative $f''$. -/
def HasSecondTaylorAt (f : ℝ → ℝ) (s f' f'' : ℝ) : Prop :=
  (fun u ↦ f (s + u) - f s - f' * u - (1 / 2 : ℝ) * f'' * u ^ 2) =o[𝓝 0] (fun u ↦ u ^ 2)

/-- Definitional equality for `HasSecondTaylorAt`. -/
lemma hasSecondTaylorAt_def (f : ℝ → ℝ) (s f' f'' : ℝ) :
    HasSecondTaylorAt f s f' f'' =
      ((fun u ↦ f (s + u) - f s - f' * u - (1 / 2 : ℝ) * f'' * u ^ 2) =o[𝓝 0] (fun u ↦ u ^ 2)) :=
  by rw [HasSecondTaylorAt]

/-- Equivalence unfolding `HasSecondTaylorAt`. -/
lemma hasSecondTaylorAt_iff {f : ℝ → ℝ} {s f' f'' : ℝ} :
    HasSecondTaylorAt f s f' f'' ↔
      (fun u ↦ f (s + u) - f s - f' * u - (1 / 2 : ℝ) * f'' * u ^ 2) =o[𝓝 0] (fun u ↦ u ^ 2) :=
  by rw [HasSecondTaylorAt]

/-- A second-order Taylor expansion at $s$ implies `HasDerivAt f f' s`. -/
lemma HasSecondTaylorAt.hasDerivAt {f : ℝ → ℝ} {s f' f'' : ℝ}
    (ht : HasSecondTaylorAt f s f' f'') : HasDerivAt f f' s := by
  rw [hasSecondTaylorAt_iff] at ht; rw [hasDerivAt_iff_isLittleO_nhds_zero]
  have hsq : (fun u : ℝ ↦ u ^ 2) =o[𝓝 0] id := Asymptotics.isLittleO_iff.2 fun c hc ↦
    Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hc) fun u hu ↦ by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hu
      simpa [Real.norm_eq_abs, abs_pow, sq] using mul_le_mul_of_nonneg_right hu.le (abs_nonneg u)
  exact ((ht.trans hsq).add (hsq.const_mul_left ((1 / 2 : ℝ) * f''))).congr'
    (Eventually.of_forall fun _ ↦ by simp only [smul_eq_mul]; ring)
    (Eventually.of_forall fun _ ↦ rfl)

/-- Difference of two second-order Taylor expansions. -/
lemma HasSecondTaylorAt.sub {f g : ℝ → ℝ} {s f' f'' g' g'' : ℝ}
    (hf : HasSecondTaylorAt f s f' f'') (hg : HasSecondTaylorAt g s g' g'') :
    HasSecondTaylorAt (fun x ↦ f x - g x) s (f' - g') (f'' - g'') := by
  rw [hasSecondTaylorAt_iff] at hf hg ⊢
  exact (hf.sub hg).congr' (Eventually.of_forall fun _ ↦ by ring) (Eventually.of_forall fun _ ↦ rfl)

/-- A function differentiable in a neighborhood of $s$ whose derivative is differentiable at $s$
admits a second-order Taylor expansion at $s$. -/
theorem hasSecondTaylorAt_of_twice_diff {f : ℝ → ℝ} {s f'' : ℝ}
    (hdiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t) (hf'' : HasDerivAt (deriv f) f'' s) :
    HasSecondTaylorAt f s (deriv f s) f'' := by
  rw [hasSecondTaylorAt_iff, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.eventually_nhds_iff.1 hdiff
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hf'') hc)
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hu; simp only [Real.norm_eq_abs, norm_pow]
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  let φ (v : ℝ) : ℝ := f (s + v) - f s - deriv f s * v - (1 / 2 : ℝ) * f'' * v ^ 2
  have hφ_deriv (v : ℝ) (hv : |v| ≤ |u|) :
      HasDerivAt φ (deriv f (s + v) - deriv f s - f'' * v) v := by
    have hd1 := ((hball₁ (by
      rw [dist_self_add_left, Real.norm_eq_abs]
      exact hv.trans_lt (hu.trans_le (min_le_left _ _)))).hasDerivAt.comp v
      ((hasDerivAt_id' v).const_add s)).sub_const (f s)
    convert (hd1.sub ((hasDerivAt_id' v).const_mul (deriv f s))).sub
      (((hasDerivAt_id' v).fun_pow 2).const_mul ((1 / 2 : ℝ) * f'')) using 1
    · ext x; simp [φ]
    · ring
  have hd_on {a b : ℝ} (hab : a < b) (ha : |a| ≤ |u|) (hb : |b| ≤ |u|) :
      ∃ w ∈ Ioo a b, φ b - φ a = (b - a) * (deriv f (s + w) - deriv f s - f'' * w) := by
    have hd x (hx : x ∈ Icc a b) :=
      hφ_deriv x (abs_le.2 ⟨(abs_le.1 ha).1.trans hx.1, hx.2.trans (abs_le.1 hb).2⟩)
    obtain ⟨w, hw, hm⟩ := exists_hasDerivAt_eq_slope φ _ hab (fun x hx ↦
      (hd x hx).continuousAt.continuousWithinAt) (fun x hx ↦ hd x (Ioo_subset_Icc_self hx))
    exact ⟨w, hw, by rw [hm]; field_simp [(sub_pos.2 hab).ne']⟩
  obtain ⟨w, hw_abs, hφ_eq⟩ :
      ∃ w, |w| < |u| ∧ φ u = u * (deriv f (s + w) - deriv f s - f'' * w) := by
    rcases lt_or_gt_of_ne hu0 with hn | hp
    · obtain ⟨w, hw, hm⟩ := hd_on hn le_rfl (by simp)
      exact ⟨w, abs_lt.2 ⟨by linarith [hw.1, abs_of_neg hn], by linarith [hw.2, abs_of_neg hn]⟩,
        by rw [show φ 0 = 0 by simp [φ], zero_sub] at hm; linear_combination -hm⟩
    · obtain ⟨w, hw, hm⟩ := hd_on hp (by simp) le_rfl
      exact ⟨w, abs_lt.2 ⟨by linarith [hw.1, abs_of_pos hp], by linarith [hw.2, abs_of_pos hp]⟩,
        by rw [show φ 0 = 0 by simp [φ], sub_zero, sub_zero] at hm; exact hm⟩
  have hb := hball₂ (by
    rw [Real.dist_eq, sub_zero]; exact hw_abs.trans (hu.trans_le (min_le_right _ _)))
  simp only [Real.norm_eq_abs, smul_eq_mul] at hb; rw [mul_comm w f''] at hb
  change |φ u| ≤ c * |u| ^ 2; rw [hφ_eq, abs_mul]
  exact (mul_le_mul_of_nonneg_left (hb.trans (mul_le_mul_of_nonneg_left hw_abs.le hc.le))
    (abs_nonneg _)).trans_eq (by ring)

private lemma hasDerivAt_of_convexOn_of_hasDerivAt_rightDeriv {I : Set ℝ} {f : ℝ → ℝ}
    (hf : ConvexOn ℝ I f) {s f'' : ℝ} (hs : s ∈ interior I)
    (hf'' : HasDerivAt (rightDeriv f) f'' s) : HasDerivAt f (rightDeriv f s) s := by
  have hRL : rightDeriv f s ≤ leftDeriv f s := by
    refine le_of_tendsto (hf''.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Iio s))) ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_interior.mem_nhds hs), self_mem_nhdsWithin]
      with y hy hy_lt
    exact (rightDeriv_def f y ▸ hf.rightDeriv_le_slope_of_mem_interior hy (interior_subset hs)
      hy_lt).trans (leftDeriv_def f s ▸ hf.slope_le_leftDeriv_of_mem_interior (interior_subset hy)
        hs hy_lt)
  have h_eq : leftDeriv f s = rightDeriv f s := le_antisymm
    (by rw [leftDeriv_def, rightDeriv_def]; exact hf.leftDeriv_le_rightDeriv_of_mem_interior hs) hRL
  simpa [Iic_union_Ici, hasDerivWithinAt_univ] using
    (show HasDerivWithinAt f (rightDeriv f s) (Iio s) s by
      rw [← h_eq, leftDeriv_def]
      exact hf.hasDerivWithinAt_leftDeriv_of_mem_interior hs).Iic_of_Iio.union
      (show HasDerivWithinAt f (rightDeriv f s) (Ioi s) s by
        rw [rightDeriv_def]; exact hf.hasDerivWithinAt_rightDeriv_of_mem_interior hs).Ici_of_Ioi

/-- For a convex function on $I$, differentiability of $\partial_+ f$ at $s \in \mathrm{int}(I)$
implies differentiability of $f$ at $s$ and a second-order Taylor expansion at $s$. -/
theorem hasSecondTaylorAt_of_hasDerivAt_rightDeriv {I : Set ℝ} {f : ℝ → ℝ} {s f'' : ℝ}
    (hf : ConvexOn ℝ I f) (hs : s ∈ interior I) (hf'' : HasDerivAt (rightDeriv f) f'' s) :
    HasDerivAt f (rightDeriv f s) s ∧ HasSecondTaylorAt f s (rightDeriv f s) f'' := by
  refine ⟨hasDerivAt_of_convexOn_of_hasDerivAt_rightDeriv hf hs hf'', ?_⟩
  rw [hasSecondTaylorAt_iff, Asymptotics.isLittleO_iff]; intro c hc
  obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hs)
  obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1
    (Asymptotics.isLittleO_iff.1 (hasDerivAt_iff_isLittleO_nhds_zero.1 hf'') (half_pos hc))
  refine Metric.eventually_nhds_iff.2 ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun u hu ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hu; simp only [Real.norm_eq_abs, norm_pow]
  rcases eq_or_ne u 0 with rfl | hu0; · simp
  obtain ⟨N, hN⟩ := exists_nat_gt (|f''| / c); set M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < M := by positivity
  have hM_bound : |f''| / (2 * (M : ℝ)) ≤ c / 2 := by
    have h1 := (div_lt_iff₀ hc).1 (hN.trans (Nat.cast_lt.2 (Nat.lt_succ_self N)))
    exact (div_le_iff₀ (by positivity)).2 (by linarith)
  set h : ℝ := u / M; let v (k : ℕ) : ℝ := (k : ℝ) * h
  have hv_abs (k : ℕ) (hk : k ≤ M) : |v k| ≤ |u| := by
    dsimp [v, h]; rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg k), abs_div, abs_of_pos hM_pos]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)).trans_eq
      (mul_div_cancel₀ _ hM_pos.ne')
  have hv_mem (k : ℕ) (hk : k ≤ M) : s + v k ∈ interior I := hball₁ (by
    rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs]
    exact (hv_abs k hk).trans_lt (hu.trans_le (min_le_left _ _)))
  have herr_h (k : ℕ) (hk : k ≤ M) :
      |h * (rightDeriv f (s + v k) - rightDeriv f s - f'' * v k)| ≤ |h| * ((c / 2) * |u|) := by
    have hb := hball₂ (by
      rw [Real.dist_eq, sub_zero]; exact (hv_abs k hk).trans_lt (hu.trans_le (min_le_right _ _)))
    simp only [Real.norm_eq_abs, smul_eq_mul] at hb; rw [mul_comm (v k) f''] at hb; rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (hb.trans (mul_le_mul_of_nonneg_left (hv_abs k hk) (by positivity))) (abs_nonneg _)
  have hseg {a b : ℝ} (ha : a ∈ interior I) (hb : b ∈ interior I) (hab : a < b) :
      (b - a) * rightDeriv f a ≤ f b - f a ∧ f b - f a ≤ (b - a) * rightDeriv f b := by
    have h1 := rightDeriv_def f a ▸
      hf.rightDeriv_le_slope_of_mem_interior ha (interior_subset hb) hab
    have h2 := (leftDeriv_def f b ▸
      hf.slope_le_leftDeriv_of_mem_interior (interior_subset ha) hb hab).trans
      (leftDeriv_def f b ▸ rightDeriv_def f b ▸ hf.leftDeriv_le_rightDeriv_of_mem_interior hb)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hab)] at h1
    rw [slope_def_field, div_le_iff₀ (sub_pos.2 hab)] at h2; exact ⟨by linarith, by linarith⟩
  let P (k : ℕ) : ℝ := f (s + v k) - f s - rightDeriv f s * v k - (1 / 2 : ℝ) * f'' * v k ^ 2
  have hP_step (k : ℕ) (hk : k < M) :
      |P (k + 1) - P k| ≤ |h| * ((c / 2) * |u|) + (1 / 2 : ℝ) * |f''| * h ^ 2 := by
    have hvk1 : v (k + 1) = v k + h := by dsimp [v]; push_cast; ring
    have hstep : h * rightDeriv f (s + v k) ≤ f (s + v (k + 1)) - f (s + v k) ∧
        f (s + v (k + 1)) - f (s + v k) ≤ h * rightDeriv f (s + v (k + 1)) := by
      rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
      · have hs' := hseg (hv_mem (k + 1) hk) (hv_mem k hk.le)
          (by linarith [hvk1, div_neg_of_neg_of_pos hu_neg hM_pos])
        rw [show (s + v k) - (s + v (k + 1)) = -h by linarith [hvk1]] at hs'
        exact ⟨by linarith [hs'.2], by linarith [hs'.1]⟩
      · have hs' := hseg (hv_mem k hk.le) (hv_mem (k + 1) hk)
          (by linarith [hvk1, div_pos hu_pos hM_pos])
        rwa [show (s + v (k + 1)) - (s + v k) = h by linarith [hvk1]] at hs'
    have he0 := abs_le.1 (herr_h k hk.le); have he1 := abs_le.1 (herr_h (k + 1) hk)
    have hfh := mul_le_mul_of_nonneg_right (le_abs_self f'') (sq_nonneg h)
    have hfh' := mul_le_mul_of_nonneg_right (neg_le_abs f'') (sq_nonneg h)
    rw [show P (k + 1) - P k = (f (s + v (k + 1)) - f (s + v k)) -
        h * rightDeriv f s - (1 / 2 : ℝ) * f'' * (v (k + 1) ^ 2 - v k ^ 2) by
      dsimp [P]; rw [hvk1]; ring]
    refine abs_le.2 ⟨?_, ?_⟩
    · rw [show v (k + 1) ^ 2 - v k ^ 2 = 2 * h * v k + h ^ 2 by rw [hvk1]; ring]
      linarith [he0.1, hstep.1, hfh, hfh']
    · rw [show v (k + 1) ^ 2 - v k ^ 2 = 2 * h * v (k + 1) - h ^ 2 by rw [hvk1]; ring]
      linarith [he1.2, hstep.2, hfh, hfh']
  rw [← show P M = f (s + u) - f s - rightDeriv f s * u - (1 / 2 : ℝ) * f'' * u ^ 2 by
    dsimp [P]; rw [show v M = u by dsimp [v, h]; exact mul_div_cancel₀ _ hM_pos.ne']]
  calc |P M| ≤ (M : ℝ) * (|h| * ((c / 2) * |u|) + (1 / 2 : ℝ) * |f''| * h ^ 2) := by
        rw [← sub_zero (P M), ← show P 0 = 0 by simp [P, v], ← Finset.sum_range_sub P M]
        exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun k hk ↦
          hP_step k (Finset.mem_range.1 hk)).trans_eq
          (by simp [Finset.sum_const, nsmul_eq_mul]; ring))
    _ = (c / 2 + |f''| / (2 * M)) * |u| ^ 2 := by
        rw [show h = u / M from rfl, abs_div, abs_of_pos hM_pos, div_pow, sq_abs]
        field_simp [hM_pos.ne']; rw [sq_abs]; ring
    _ ≤ c * |u| ^ 2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

/-- Second-derivative lower bound $f''(s) \ge (1 - f'(s)^2)/f(s)$ for $\mathcal{G}$-convex
functions via `HasSecondTaylorAt` (`lmm:gconv:second:deriv`). -/
theorem pos_and_secondDeriv_ge_of_hasSecondTaylorAt {I : Set ℝ} {f : ℝ → ℝ} {s f' f'' : ℝ}
    (hI : Convex ℝ I) (hf : IsGConvexOn f I) (hs : s ∈ interiorInterval I)
    (htay : HasSecondTaylorAt f s f' f'') : 0 < f s ∧ (1 - f' ^ 2) / f s ≤ f'' := by
  have hs_int : s ∈ interior I := by rwa [← interiorInterval_eq_interior hI]
  have hsI : s ∈ I := interior_subset hs_int
  have hf_pos : 0 < f s := by
    rcases (nonneg_of_isGConvexOn hf s hsI).eq_or_lt with hf0 | hfpos
    · have hd := htay.hasDerivAt.congr_of_eventuallyEq (Filter.eventually_of_mem
        (isOpen_interior.mem_nhds hs_int) fun t ht ↦
          (eq_abs_sub_of_isGConvexOn_eq_zero hf hsI hf0.symm t (interior_subset ht)).symm)
      have hside (S : Set ℝ) (c : ℝ) (hS : UniqueDiffWithinAt ℝ S s)
          (hc : ∀ t ∈ S, |t - s| = c * (t - s)) : f' = c :=
        (hd.hasDerivWithinAt.derivWithin hS).symm.trans
          (((((hasDerivWithinAt_id s S).sub_const s).const_mul c).congr_of_eventuallyEq
            (eventually_nhdsWithin_of_forall hc) (by simp)).derivWithin hS |>.trans (by ring))
      have h1 := hside (Ioi s) 1 (uniqueDiffWithinAt_Ioi s) fun _ ht ↦ by
        rw [abs_of_pos (sub_pos.2 ht), one_mul]
      have h2 := hside (Iio s) (-1) (uniqueDiffWithinAt_Iio s) fun _ ht ↦ by
        rw [abs_of_neg (sub_neg.2 ht), neg_one_mul]
      linarith
    · exact hfpos
  refine ⟨hf_pos, ?_⟩
  obtain ⟨g, hg, hgs, hg_le⟩ := (isGConvexOn_iff.1 hf) s hsI
  rcases isInClassG_iff.1 hg with ⟨t₀, h, _, rfl⟩
  have hg_pos : 0 < inClassG t₀ h s := by rwa [hgs]
  have hg_tay := hasSecondTaylorAt_of_twice_diff ((eventually_inClassG_pos hg_pos).mono fun _ ht ↦
    (hasDerivAt_inClassG (by rw [inClassG_def]; exact Real.sqrt_pos.2 ht)).differentiableAt)
    (hasDerivAt_deriv_inClassG hg_pos)
  set g' := deriv (inClassG t₀ h) s; set g'' := (1 - g' ^ 2) / inClassG t₀ h s
  have hderiv_zero : f' - g' = 0 := IsLocalMin.hasDerivAt_eq_zero
    (Filter.eventually_of_mem (isOpen_interior.mem_nhds hs_int) fun t ht ↦ by
      linarith [hg_le t (interior_subset ht), hgs]) (htay.sub hg_tay).hasDerivAt
  have hdd_nonneg : 0 ≤ f'' - g'' := by
    by_contra! hneg
    obtain ⟨δ₁, hδ₁, hball₁⟩ := Metric.mem_nhds_iff.1 (isOpen_interior.mem_nhds hs_int)
    obtain ⟨δ₂, hδ₂, hball₂⟩ := Metric.eventually_nhds_iff.1 (Asymptotics.isLittleO_iff.1
      (hasSecondTaylorAt_iff.1 (htay.sub hg_tay)) (by linarith : 0 < -(f'' - g'') / 4))
    set δ := min δ₁ δ₂; have hδ : 0 < δ := lt_min hδ₁ hδ₂
    have hb1 := hball₂ (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hδ)]
      exact (half_lt_self hδ).trans_le (min_le_right _ _))
    have hb2 := interior_subset <| hball₁ (by
      rw [Metric.mem_ball, dist_self_add_left, Real.norm_eq_abs, abs_of_pos (half_pos hδ)]
      exact (half_lt_self hδ).trans_le (min_le_left _ _))
    simp only [Real.norm_eq_abs, norm_pow, sub_eq_zero.2 hgs.symm, hderiv_zero,
      zero_mul, sub_zero, sq_abs] at hb1
    nlinarith [sq_pos_of_pos (half_pos hδ), (abs_le.1 hb1).2, hg_le (s + δ / 2) hb2]
  have hg''_eq : g'' = (1 - f' ^ 2) / f s := by dsimp [g'']; rw [sub_eq_zero.1 hderiv_zero, hgs]
  linarith

/-- Second-derivative lower bound for $\mathcal{G}$-convex functions assuming differentiability
of $\partial_+ f$ at $s \in \mathring{I}$ (`lmm:gconv:second:deriv`). -/
theorem pos_and_secondDeriv_ge_of_hasDerivAt_rightDeriv {I : Set ℝ} {f : ℝ → ℝ} {s f'' : ℝ}
    (hI : Convex ℝ I) (hf : IsGConvexOn f I) (hs : s ∈ interiorInterval I)
    (hf'' : HasDerivAt (rightDeriv f) f'' s) : 0 < f s ∧ (1 - rightDeriv f s ^ 2) / f s ≤ f'' :=
  pos_and_secondDeriv_ge_of_hasSecondTaylorAt hI hf hs
    (hasSecondTaylorAt_of_hasDerivAt_rightDeriv (convexOn_of_isGConvexOn hI hf)
      (by rwa [← interiorInterval_eq_interior hI]) hf'').2

/-- Second-derivative lower bound for twice-differentiable $\mathcal{G}$-convex functions at
$s \in \mathring{I}$ (`lmm:gconv:second:deriv`). -/
theorem pos_and_secondDeriv_ge_of_twice_diff {I : Set ℝ} {f : ℝ → ℝ} {s f'' : ℝ}
    (hI : Convex ℝ I) (hf : IsGConvexOn f I) (hs : s ∈ interiorInterval I)
    (hdiff : ∀ᶠ t in 𝓝 s, DifferentiableAt ℝ f t) (hf'' : HasDerivAt (deriv f) f'' s) :
    0 < f s ∧ (1 - deriv f s ^ 2) / f s ≤ f'' :=
  pos_and_secondDeriv_ge_of_hasSecondTaylorAt hI hf hs (hasSecondTaylorAt_of_twice_diff hdiff hf'')


end

end Papers.arxiv_2310_13668
