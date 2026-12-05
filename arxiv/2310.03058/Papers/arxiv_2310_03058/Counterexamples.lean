module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aniket Banerjee, Urvashi Verma, Satyam
   Narayan Srivastava, Rana D. Parshad, "An \"adaptive\" approach to control explosive aphid
   populations", arXiv:2310.03058 (v2), https://arxiv.org/abs/2310.03058v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03058.Defs
public import Papers.arxiv_2310_03058.VNLMBlowup
public import Papers.arxiv_2310_03058.CounterexampleBounds

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Counterexamples to Explicit-Threshold Finite-Time Blow-Up Claims in the VNLM

This module formalizes concrete counterexamples and standard-Lean-axioms disproofs for the three
explicit-threshold finite-time blow-up statements (`thm:t1`, `Lem:l12`, and `thm:t13`) in
Sections 2.2.2 and 2.2.4 of `arXiv:2310.03058v2`, together with a standing-hypothesis non-vacuity
witness.

Specifically, for $a = 2$, $r = 65$, $k_{\max} = 2$, $k_{\min} = 1$, $d = 1/15$, and $x_0 = 4000$
(with $T = 1$), all standing positivity hypotheses hold and $x_0$ strictly exceeds both
$k_{\max}(r/(a k_{\min}) + 1) = 67$ and $k_{\max}(r/(a k_{\min}) + 1)(T^2/a^2) = 67/4$,
yet the VCM system (`eq:1`–`eq:22a`) admits a unique global classical solution $(h, x)$ on
$[0, \infty)$ that remains uniformly bounded ($0 < x(t) \le 4000$ and $0 \le h(t) \le H_{\max}$
for all $t \ge 0$), precluding finite-time blow-up of either $x$ or $h$.

## Main declarations

* `vnlm_counterexample_global_bounded`: existence of a uniformly bounded global VCM solution for
  $(a, r, k_{\max}, k_{\min}, d, x_0) = (2, 65, 2, 1, 1/15, 4000)$.
* `vnlm_threshold_blowup_x_false`: disproof of Theorem `thm:t1` (`sn-article.tex:341-348`).
* `vnlm_threshold_maximal_blowup_x_false`: disproof of Theorem `thm:t1` for maximal solutions.
* `vnlm_threshold_blowup_h_false`: disproof of Lemma `Lem:l12` (`sn-article.tex:355-363`).
* `vnlm_time_threshold_blowup_false`: disproof of Theorem `thm:t13` (`sn-article.tex:431-439`).
* `vnlm_threshold_standing_nonvacuity`: standing-hypothesis non-vacuity witness.

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Sections 2.2.2 and 2.2.4:
  Theorem `thm:t1` (`sn-article.tex:341-348`), Lemma `Lem:l12` (`sn-article.tex:355-363`),
  and Theorem `thm:t13` (`sn-article.tex:431-439`).
-/

public section

open Filter Set Metric
open scoped Topology

namespace Papers.arxiv_2310_03058

/-! ### Stages 3–5: Crossing, Reaching $x < 1$ with $h > 65$, and Uniform Boundedness -/

private lemma ceK_continuousOn (s : Set ℝ) : ContinuousOn ceK s := by
  intro u _
  have hd : HasDerivAt ceK (-(Real.pi / 30) * Real.sin (Real.pi * u / 15)) u :=
    (hasDerivAt_carryingCapacity 2 1 (1 / 15) u).congr_deriv (by ring)
  exact hd.continuousAt.continuousWithinAt

/-- Stage 3 (crossing lemma): if $20 < T$, then $x(t) \le k(t)$ for all
$t \in [20, \min(T, 30))$. -/
theorem vnlm_ce_crossing_lemma {h x : ℝ → ℝ} {T : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (h20 : 20 < T) :
    ∀ t ∈ Ico 20 T, t < 30 → x t ≤ ceK t := by
  intro t ht ht30
  by_contra hnot
  push Not at hnot
  have hx20_le : x 20 ≤ ceK 20 := by
    rw [ceK_at_20]
    exact (vnlm_ce_stage2_le_20 hsol hx_pos hh_mono).2 h20 |>.2
  obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hsub : Icc 20 t ⊆ Ico 0 T :=
    fun u hu ↦ ⟨le_trans (by norm_num) hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  obtain ⟨τ, hτ, hgτ, hg_pos⟩ := ce_last_le (f := fun u ↦ x u - ceK u) (c := 0)
    ((hcx.mono hsub).sub (ceK_continuousOn (Icc 20 t))) ht.1 (by linarith) (by linarith)
  have hd_x : HasDerivAt x ((65 - h τ) * x τ * (1 - x τ / ceK τ)) τ :=
    (ce_deriv_of_mem hsol ⟨lt_of_lt_of_le (by norm_num) hτ.1, lt_trans hτ.2 ht.2⟩).2
  have hxeq : x τ = ceK τ := by
    have : x τ - ceK τ = 0 := hgτ
    linarith
  have hd_x0 : HasDerivAt x 0 τ := by
    convert hd_x using 1
    rw [hxeq, div_self (ceK_pos τ).ne', sub_self, mul_zero]
  have hd_k : HasDerivAt ceK (-(Real.pi / 30) * Real.sin (Real.pi * τ / 15)) τ :=
    (hasDerivAt_carryingCapacity 2 1 (1 / 15) τ).congr_deriv (by ring)
  have hd_g : HasDerivAt (fun u ↦ x u - ceK u) (Real.pi / 30 * Real.sin (Real.pi * τ / 15)) τ :=
    (hd_x0.sub hd_k).congr_deriv (by ring)
  have hsin_neg : Real.sin (Real.pi * τ / 15) < 0 := by
    have heq : Real.pi * τ / 15 = (Real.pi * τ / 15 - Real.pi) + Real.pi := by ring
    rw [heq, Real.sin_add_pi, neg_lt_zero]
    exact Real.sin_pos_of_pos_of_lt_pi (by nlinarith [hτ.1, Real.pi_pos])
      (by nlinarith [hτ.2, ht30, Real.pi_pos])
  have hdg_neg : Real.pi / 30 * Real.sin (Real.pi * τ / 15) < 0 :=
    mul_neg_of_pos_of_neg (by positivity) hsin_neg
  have hev_neg : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      δ⁻¹ * ((x (τ + δ) - ceK (τ + δ)) - (x τ - ceK τ)) < 0 :=
    hd_g.tendsto_slope_zero_right.eventually (Iio_mem_nhds hdg_neg)
  have hev_mem : Ioo (0 : ℝ) (t - τ) ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT (sub_pos.mpr hτ.2)
  obtain ⟨δ, hδ_neg, hδ_mem⟩ := (hev_neg.and hev_mem).exists
  have hdiff_neg : (x (τ + δ) - ceK (τ + δ)) - (x τ - ceK τ) < 0 := by
    have hmul := mul_lt_mul_of_pos_left hδ_neg hδ_mem.1
    have h0 : δ * (δ⁻¹ * ((x (τ + δ) - ceK (τ + δ)) - (x τ - ceK τ))) =
        (x (τ + δ) - ceK (τ + δ)) - (x τ - ceK τ) := by
      field_simp [hδ_mem.1.ne']
    linarith
  have hg_gt : 0 < x (τ + δ) - ceK (τ + δ) :=
    hg_pos (τ + δ) ⟨by linarith [hδ_mem.1], by linarith [hδ_mem.2]⟩
  have hτ0 : x τ - ceK τ = 0 := hgτ
  linarith

private lemma vnlm_ce_antitone_when_gt_65_le_k {h x : ℝ → ℝ} {T a b : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b < T)
    (hha : 65 ≤ h a) (hxk : ∀ s ∈ Icc a b, x s ≤ ceK s) :
    AntitoneOn x (Icc a b) := by
  obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hsub : Icc a b ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans ha hu.1, lt_of_le_of_lt hu.2 hb⟩
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (f' := fun u ↦ (65 - h u) * x u * (1 - x u / ceK u)) (hcx.mono hsub)
    (fun u hu ↦ ?_) (fun u hu ↦ ?_)
  · rw [interior_Icc] at hu
    exact (ce_deriv_of_mem hsol ⟨lt_of_le_of_lt ha hu.1, lt_trans hu.2 hb⟩).2.hasDerivWithinAt
  · rw [interior_Icc] at hu
    have hu_Icc : u ∈ Icc a b := Ioo_subset_Icc_self hu
    have hu_Ico : u ∈ Ico 0 T := hsub hu_Icc
    have hh_u : 65 ≤ h u := le_trans hha (hh_mono ⟨ha, lt_of_le_of_lt hab hb⟩ hu_Ico hu_Icc.1)
    have h1sub : 0 ≤ 1 - x u / ceK u :=
      sub_nonneg.mpr ((div_le_one (ceK_pos u)).mpr (hxk u hu_Icc))
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hh_u) (hx_pos u hu_Ico).le) h1sub

private lemma vnlm_ce_upper_trap_post65 {h x : ℝ → ℝ} {T t₀ t₁ M : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ht₀ : 0 ≤ t₀) (ht₀₁ : t₀ ≤ t₁) (ht₁ : t₁ < T)
    (hh_ge : 65 ≤ h t₀) (hx₀M : x t₀ ≤ M)
    (hMk : ∀ s ∈ Icc t₀ t₁, M < ceK s) :
    ∀ s ∈ Icc t₀ t₁, x s ≤ M := by
  have hxk : ∀ s ∈ Icc t₀ t₁, x s ≤ ceK s := by
    intro s hs
    by_contra hnot
    push Not at hnot
    obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
    have hsub : Icc t₀ s ⊆ Ico 0 T :=
      fun u hu ↦ ⟨le_trans ht₀ hu.1, lt_of_le_of_lt (le_trans hu.2 hs.2) ht₁⟩
    obtain ⟨σ, hσ, hxeq, hle_k⟩ := ce_first_hit (f := fun u ↦ x u - ceK u) (c := 0)
      ((hcx.mono hsub).sub (ceK_continuousOn (Icc t₀ s))) hs.1
      (by linarith [hMk t₀ ⟨le_rfl, ht₀₁⟩]) (by linarith)
    have hant := vnlm_ce_antitone_when_gt_65_le_k hsol hx_pos hh_mono ht₀ hσ.1.le
      (lt_of_le_of_lt (le_trans hσ.2 hs.2) ht₁) hh_ge
      (fun u hu ↦ by have : x u - ceK u ≤ 0 := hle_k u hu; linarith)
    have hxσ_le := hant (left_mem_Icc.mpr hσ.1.le) (right_mem_Icc.mpr hσ.1.le) hσ.1.le
    have hkσ_gt := hMk σ ⟨hσ.1.le, le_trans hσ.2 hs.2⟩
    have hσ_eq : x σ - ceK σ = 0 := hxeq
    linarith
  have hant := vnlm_ce_antitone_when_gt_65_le_k hsol hx_pos hh_mono ht₀ ht₀₁ ht₁ hh_ge hxk
  intro s hs
  exact le_trans (hant ⟨le_rfl, ht₀₁⟩ hs hs.1) hx₀M

private lemma vnlm_ce_le_381_from_263 {h x : ℝ → ℝ} {T t : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ s ∈ Ico 0 T, 0 < x s) (hh_mono : MonotoneOn h (Ico 0 T))
    (ht_lt : t < T) (ht_le : t ≤ 65 / 2) :
    ∀ s ∈ Icc (263 / 10 : ℝ) t, x s ≤ 381 / 200 := by
  intro s hs
  have h263_lt : 263 / 10 < T := lt_of_le_of_lt (le_trans hs.1 hs.2) ht_lt
  have h20_lt : 20 < T := lt_trans (by norm_num) h263_lt
  have hh263 : 65 < h (263 / 10) := vnlm_ce_h_gt_65_at_263_div_10 hsol hx_pos hh_mono h263_lt
  have hx263_le : x (263 / 10) ≤ 381 / 200 := by
    have hcross := vnlm_ce_crossing_lemma hsol hx_pos hh_mono h20_lt
      (263 / 10) ⟨by norm_num, h263_lt⟩ (by norm_num)
    exact le_trans hcross ceK_263_div_10_le
  have hlt30 : ∀ u ∈ Ico (263 / 10 : ℝ) (min T 30), x u ≤ 381 / 200 := by
    intro u hu
    have hu30 : u < 30 := lt_of_lt_of_le hu.2 (min_le_right _ _)
    have huT : u < T := lt_of_lt_of_le hu.2 (min_le_left _ _)
    have hxk : ∀ w ∈ Icc (263 / 10 : ℝ) u, x w ≤ ceK w := fun w hw ↦
      vnlm_ce_crossing_lemma hsol hx_pos hh_mono h20_lt w
        ⟨le_trans (by norm_num) hw.1, lt_of_le_of_lt hw.2 huT⟩ (lt_of_le_of_lt hw.2 hu30)
    have hant := vnlm_ce_antitone_when_gt_65_le_k hsol hx_pos hh_mono (by norm_num) hu.1 huT
      hh263.le hxk
    exact le_trans (hant ⟨le_rfl, hu.1⟩ ⟨hu.1, le_rfl⟩ hu.1) hx263_le
  rcases lt_or_ge s 30 with hs30 | hs30
  · exact hlt30 s ⟨hs.1, lt_min (lt_of_le_of_lt hs.2 ht_lt) hs30⟩
  · have h30_lt : 30 < T := lt_of_le_of_lt (le_trans hs30 hs.2) ht_lt
    have hx30_le : x 30 ≤ 381 / 200 := by
      obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
      have hsub : Icc (263 / 10 : ℝ) 30 ⊆ Ico 0 T :=
        fun u hu ↦ ⟨le_trans (by norm_num) hu.1, lt_of_le_of_lt hu.2 h30_lt⟩
      have hcont : ContinuousWithinAt x (Ioo (263 / 10 : ℝ) 30) 30 :=
        ((hcx.mono hsub).continuousWithinAt ⟨by norm_num, le_rfl⟩).mono Ioo_subset_Icc_self
      have hne : (𝓝[Ioo (263 / 10 : ℝ) 30] 30).NeBot := by
        rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo (by norm_num)]
        exact right_mem_Icc.mpr (by norm_num)
      exact le_of_tendsto hcont.tendsto
        (eventually_mem_nhdsWithin.mono fun u hu ↦ hlt30 u ⟨hu.1.le,
          lt_min (lt_trans hu.2 h30_lt) hu.2⟩)
    have hh30_ge : 65 ≤ h 30 :=
      le_trans hh263.le (hh_mono ⟨by norm_num, h263_lt⟩ ⟨by norm_num, h30_lt⟩ (by norm_num))
    exact vnlm_ce_upper_trap_post65 hsol hx_pos hh_mono (by norm_num) hs30
      (lt_of_le_of_lt hs.2 ht_lt) hh30_ge hx30_le
      (fun u hu ↦ lt_of_lt_of_le (by norm_num)
        (ceK_ge_27_14_late ⟨le_trans (by norm_num) hu.1, le_trans hu.2 (le_trans hs.2 ht_le)⟩))
      s ⟨hs30, le_rfl⟩

/-- Stage 4: if $65 / 2 < T$, then there exists $t_2 \in [20, 65 / 2]$ with
$65 < h(t_2)$ and $x(t_2) < 1$. -/
theorem vnlm_ce_reach_trapping {h x : ℝ → ℝ} {T : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (hT : 65 / 2 < T) :
    ∃ t₂ ∈ Icc (20 : ℝ) (65 / 2), 65 < h t₂ ∧ x t₂ < 1 := by
  by_contra hnot
  push Not at hnot
  have h263_lt : 263 / 10 < T := lt_trans (by norm_num) hT
  have hh263 : 65 < h (263 / 10) := vnlm_ce_h_gt_65_at_263_div_10 hsol hx_pos hh_mono h263_lt
  have hx_ge1 : ∀ s ∈ Icc (263 / 10 : ℝ) (65 / 2), 1 ≤ x s :=
    fun s hs ↦ hnot s ⟨le_trans (by norm_num) hs.1, hs.2⟩
      (lt_of_lt_of_le hh263 (hh_mono ⟨by norm_num, h263_lt⟩
        ⟨le_trans (by norm_num) hs.1, lt_of_le_of_lt hs.2 hT⟩ hs.1))
  have hx_le_381 : ∀ s ∈ Icc (263 / 10 : ℝ) (65 / 2), x s ≤ 381 / 200 :=
    vnlm_ce_le_381_from_263 hsol hx_pos hh_mono hT le_rfl
  have hh285_ge : 69 ≤ h (57 / 2) := by
    have hg := vnlm_ce_h_growth_ge (t₀ := 263 / 10) (t₁ := 57 / 2) (L := 1) hsol
      (by norm_num) (by norm_num) (lt_trans (by norm_num) hT)
      (fun s hs ↦ hx_ge1 s ⟨hs.1, le_trans hs.2 (by norm_num)⟩)
    linarith
  have hh305_ge : 73 ≤ h (61 / 2) := by
    have hg := vnlm_ce_h_growth_ge (t₀ := 57 / 2) (t₁ := 61 / 2) (L := 1) hsol
      (by norm_num) (by norm_num) (lt_trans (by norm_num) hT)
      (fun s hs ↦ hx_ge1 s ⟨le_trans (by norm_num) hs.1, le_trans hs.2 (by norm_num)⟩)
    linarith
  have hslope1 : ∀ s ∈ Icc (57 / 2 : ℝ) (61 / 2),
      (65 - h s) * x s * (1 - x s / ceK s) ≤ -4 * (1 - (381 / 200) / (27 / 14)) := by
    intro s hs
    have hs_big : s ∈ Icc (263 / 10 : ℝ) (65 / 2) :=
      ⟨le_trans (by norm_num) hs.1, le_trans hs.2 (by norm_num)⟩
    have hh_s : 4 ≤ h s - 65 := by
      have := hh_mono ⟨by norm_num, lt_trans (by norm_num) hT⟩
        ⟨le_trans (by norm_num) hs.1, lt_of_le_of_lt hs.2 (lt_trans (by norm_num) hT)⟩ hs.1
      linarith
    have hxs_ge1 : 1 ≤ x s := hx_ge1 s hs_big
    have hxs_le : x s ≤ 381 / 200 := hx_le_381 s hs_big
    have hks_ge : 27 / 14 ≤ ceK s := ceK_ge_27_14_late ⟨hs.1, le_trans hs.2 (by norm_num)⟩
    have hfrac_le : x s / ceK s ≤ (381 / 200) / (27 / 14) := by gcongr
    have h1sub_ge : 1 - (381 / 200) / (27 / 14) ≤ 1 - x s / ceK s := by linarith
    have hpos1 : 4 * (1 - (381 / 200) / (27 / 14)) ≤ (h s - 65) * x s * (1 - x s / ceK s) := by
      have hm1 : 4 * 1 ≤ (h s - 65) * x s := by nlinarith
      nlinarith [show 0 ≤ 1 - (381 / 200 : ℝ) / (27 / 14) by norm_num]
    linarith
  obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hx305_le : x (61 / 2) ≤ 181 / 100 := by
    let C₁ : ℝ := -4 * (1 - (381 / 200) / (27 / 14))
    let φ₁ : ℝ → ℝ := fun s ↦ x s - C₁ * s
    have hsub1 : Icc (57 / 2 : ℝ) (61 / 2) ⊆ Ico 0 T :=
      fun u hu ↦ ⟨le_trans (by norm_num) hu.1, lt_of_le_of_lt hu.2 (lt_trans (by norm_num) hT)⟩
    have hφ₁_ant : AntitoneOn φ₁ (Icc (57 / 2 : ℝ) (61 / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (57 / 2) (61 / 2))
        (f' := fun u ↦ (65 - h u) * x u * (1 - x u / ceK u) - C₁)
        ((hcx.mono hsub1).sub (continuousOn_const.mul continuousOn_id))
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Icc] at hu
        have dx := (ce_deriv_of_mem hsol ⟨lt_of_lt_of_le (by norm_num) hu.1.le,
          lt_trans hu.2 (lt_trans (by norm_num) hT)⟩).2
        have dlin : HasDerivAt (fun s : ℝ ↦ C₁ * s) C₁ u := by
          simpa using (hasDerivAt_id u).const_mul C₁
        exact (dx.sub dlin).hasDerivWithinAt
      · rw [interior_Icc] at hu
        linarith [hslope1 u (Ioo_subset_Icc_self hu)]
    have hle := hφ₁_ant (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
      (by norm_num)
    have hx285_le := hx_le_381 (57 / 2) ⟨by norm_num, by norm_num⟩
    dsimp only [φ₁, C₁] at hle
    linarith
  have hslope2 : ∀ s ∈ Icc (61 / 2 : ℝ) (65 / 2),
      (65 - h s) * x s * (1 - x s / ceK s) ≤ -8 * (1 - (181 / 100) / (27 / 14)) := by
    intro s hs
    have hs_big : s ∈ Icc (263 / 10 : ℝ) (65 / 2) := ⟨le_trans (by norm_num) hs.1, hs.2⟩
    have hh_s : 8 ≤ h s - 65 := by
      have := hh_mono ⟨by norm_num, lt_trans (by norm_num) hT⟩
        ⟨le_trans (by norm_num) hs.1, lt_of_le_of_lt hs.2 hT⟩ hs.1
      linarith
    have hxs_ge1 : 1 ≤ x s := hx_ge1 s hs_big
    have hxs_le : x s ≤ 181 / 100 :=
      vnlm_ce_upper_trap_post65 hsol hx_pos hh_mono (by norm_num)
        (by norm_num) hT (by linarith) hx305_le
        (fun u hu ↦ lt_of_lt_of_le (by norm_num)
          (ceK_ge_27_14_late ⟨le_trans (by norm_num) hu.1, hu.2⟩)) s hs
    have hks_ge : 27 / 14 ≤ ceK s := ceK_ge_27_14_late ⟨le_trans (by norm_num) hs.1, hs.2⟩
    have hfrac_le : x s / ceK s ≤ (181 / 100) / (27 / 14) := by gcongr
    have h1sub_ge : 1 - (181 / 100) / (27 / 14) ≤ 1 - x s / ceK s := by linarith
    have hpos2 : 8 * (1 - (181 / 100) / (27 / 14)) ≤ (h s - 65) * x s * (1 - x s / ceK s) := by
      have hm1 : 8 * 1 ≤ (h s - 65) * x s := by nlinarith
      nlinarith [show 0 ≤ 1 - (181 / 100 : ℝ) / (27 / 14) by norm_num]
    linarith
  have hx325_lt : x (65 / 2) < 1 := by
    let C₂ : ℝ := -8 * (1 - (181 / 100) / (27 / 14))
    let φ₂ : ℝ → ℝ := fun s ↦ x s - C₂ * s
    have hsub2 : Icc (61 / 2 : ℝ) (65 / 2) ⊆ Ico 0 T :=
      fun u hu ↦ ⟨le_trans (by norm_num) hu.1, lt_of_le_of_lt hu.2 hT⟩
    have hφ₂_ant : AntitoneOn φ₂ (Icc (61 / 2 : ℝ) (65 / 2)) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc (61 / 2) (65 / 2))
        (f' := fun u ↦ (65 - h u) * x u * (1 - x u / ceK u) - C₂)
        ((hcx.mono hsub2).sub (continuousOn_const.mul continuousOn_id))
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Icc] at hu
        have dx := (ce_deriv_of_mem hsol ⟨lt_of_lt_of_le (by norm_num) hu.1.le,
          lt_trans hu.2 hT⟩).2
        have dlin : HasDerivAt (fun s : ℝ ↦ C₂ * s) C₂ u := by
          simpa using (hasDerivAt_id u).const_mul C₂
        exact (dx.sub dlin).hasDerivWithinAt
      · rw [interior_Icc] at hu
        linarith [hslope2 u (Ioo_subset_Icc_self hu)]
    have hle := hφ₂_ant (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
      (by norm_num)
    dsimp only [φ₂, C₂] at hle
    linarith
  have hx325_ge := hx_ge1 (65 / 2) ⟨by norm_num, le_rfl⟩
  linarith

/-- Stage 5: once $t_2 \in [0, T)$ satisfies $65 < h(t_2)$ and $x(t_2) < 1$, $x$ decays
exponentially on $[t_2, T)$ and both $x$ and $h$ are uniformly bounded on $[t_2, T)$. -/
theorem vnlm_ce_permanent_trap {h x : ℝ → ℝ} {T t₂ : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T))
    (ht₂0 : 0 ≤ t₂) (ht₂T : t₂ < T) (hh_gt : 65 < h t₂) (hx_lt1 : x t₂ < 1) :
    ∀ t ∈ Ico t₂ T, x t < 1 ∧ h t ≤ h t₂ + 2 / ((h t₂ - 65) * (1 - x t₂)) := by
  let μ : ℝ := (h t₂ - 65) * (1 - x t₂)
  have hμ_pos : 0 < μ := mul_pos (sub_pos.mpr hh_gt) (sub_pos.mpr hx_lt1)
  have hx_le_t2 : ∀ t ∈ Ico t₂ T, x t ≤ x t₂ := by
    intro t ht
    exact vnlm_ce_upper_trap_post65 hsol hx_pos hh_mono ht₂0 ht.1 ht.2 hh_gt.le le_rfl
      (fun u _ ↦ lt_of_lt_of_le hx_lt1 (ceK_ge_one u)) t ⟨ht.1, le_rfl⟩
  obtain ⟨_, _, _, hch, hcx, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  intro t ht
  have hsub : Icc t₂ t ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans ht₂0 hu.1, lt_of_le_of_lt hu.2 ht.2⟩
  let φ : ℝ → ℝ := fun s ↦ x s * Real.exp (μ * (s - t₂))
  have hφ_cont : ContinuousOn φ (Icc t₂ t) :=
    (hcx.mono hsub).mul
      ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousOn)
  have hφ_ant : AntitoneOn φ (Icc t₂ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₂ t)
      (f' := fun u ↦ ((65 - h u) * (1 - x u / ceK u) + μ) * x u * Real.exp (μ * (u - t₂)))
      hφ_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have dx := (ce_deriv_of_mem hsol ⟨lt_of_le_of_lt ht₂0 hu.1, lt_trans hu.2 ht.2⟩).2
      have dexp : HasDerivAt (fun v ↦ Real.exp (μ * (v - t₂)))
          (μ * Real.exp (μ * (u - t₂))) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ μ * (v - t₂)) μ u := by
          simpa using ((hasDerivAt_id u).sub_const t₂).const_mul μ
        exact hlin.exp.congr_deriv (mul_comm _ _)
      have hprod := dx.mul dexp
      convert hprod.hasDerivWithinAt using 1
      ring
    · rw [interior_Icc] at hu
      have hu_Icc : u ∈ Icc t₂ t := Ioo_subset_Icc_self hu
      have hu_Ico : u ∈ Ico 0 T := hsub hu_Icc
      have hu_Ico2 : u ∈ Ico t₂ T := ⟨hu_Icc.1, hu_Ico.2⟩
      have hhu_ge : h t₂ - 65 ≤ h u - 65 := by
        linarith [hh_mono ⟨ht₂0, ht₂T⟩ hu_Ico hu_Icc.1]
      have hxu_le : x u ≤ x t₂ := hx_le_t2 u hu_Ico2
      have h1sub_ge : 1 - x t₂ ≤ 1 - x u / ceK u := by
        have : x u / ceK u ≤ x u := div_le_self (hx_pos u hu_Ico).le (ceK_ge_one u)
        linarith
      have hprod_ge : μ ≤ (h u - 65) * (1 - x u / ceK u) :=
        mul_le_mul hhu_ge h1sub_ge (sub_pos.mpr hx_lt1).le (by linarith)
      have hbrack : (65 - h u) * (1 - x u / ceK u) + μ ≤ 0 := by linarith
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hbrack (hx_pos u hu_Ico).le) (Real.exp_pos _).le
  have hx_exp : ∀ s ∈ Icc t₂ t, x s ≤ Real.exp (-μ * (s - t₂)) := by
    intro s hs
    have hle := hφ_ant (left_mem_Icc.mpr ht.1) hs hs.1
    dsimp only [φ] at hle
    rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle
    have hx_le1 : x s * Real.exp (μ * (s - t₂)) ≤ 1 := le_trans hle hx_lt1.le
    have := mul_le_mul_of_nonneg_right hx_le1 (Real.exp_pos (-μ * (s - t₂))).le
    rwa [mul_assoc, ← Real.exp_add, show μ * (s - t₂) + -μ * (s - t₂) = 0 by ring,
      Real.exp_zero, mul_one, one_mul] at this
  let ψ : ℝ → ℝ := fun s ↦ h s + (2 / μ) * Real.exp (-μ * (s - t₂))
  have hψ_cont : ContinuousOn ψ (Icc t₂ t) :=
    (hch.mono hsub).add
      (continuousOn_const.mul
        ((continuous_const.mul (continuous_id.sub continuous_const)).rexp.continuousOn))
  have hψ_ant : AntitoneOn ψ (Icc t₂ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₂ t)
      (f' := fun u ↦ 2 * (x u - Real.exp (-μ * (u - t₂))))
      hψ_cont (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have dh := (ce_deriv_of_mem hsol ⟨lt_of_le_of_lt ht₂0 hu.1, lt_trans hu.2 ht.2⟩).1
      have dexp : HasDerivAt (fun v ↦ (2 / μ) * Real.exp (-μ * (v - t₂)))
          (-2 * Real.exp (-μ * (u - t₂))) u := by
        have hlin : HasDerivAt (fun v : ℝ ↦ -μ * (v - t₂)) (-μ) u := by
          simpa using ((hasDerivAt_id u).sub_const t₂).const_mul (-μ)
        have hd := (hlin.exp.congr_deriv (mul_comm _ _)).const_mul (2 / μ)
        convert hd using 1
        field_simp [hμ_pos.ne']
      exact (dh.add dexp).congr_deriv (by ring) |>.hasDerivWithinAt
    · rw [interior_Icc] at hu
      linarith [hx_exp u (Ioo_subset_Icc_self hu)]
  have hle_ψ := hψ_ant (left_mem_Icc.mpr ht.1) (right_mem_Icc.mpr ht.1) ht.1
  dsimp only [ψ] at hle_ψ
  rw [sub_self, mul_zero, Real.exp_zero, mul_one] at hle_ψ
  have hexp_pos : 0 < (2 / μ) * Real.exp (-μ * (t - t₂)) :=
    mul_pos (div_pos (by norm_num) hμ_pos) (Real.exp_pos _)
  exact ⟨lt_of_le_of_lt (hx_le_t2 t ht) hx_lt1, by linarith⟩

private lemma vnlm_ce_pre325_bounds {h x : ℝ → ℝ} {T : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T)
    (hx_pos : ∀ t ∈ Ico 0 T, 0 < x t) (hh_mono : MonotoneOn h (Ico 0 T)) :
    ∀ t ∈ Ico 0 T, t ≤ 65 / 2 → x t ≤ 4000 ∧ h t ≤ 115 := by
  have h20 := vnlm_ce_stage2_le_20 hsol hx_pos hh_mono
  intro t ht ht325
  rcases le_or_gt t 20 with ht20 | ht20
  · obtain ⟨hht, hxt⟩ := h20.1 t ht ht20
    exact ⟨hxt, by linarith⟩
  · have h20_lt : 20 < T := lt_trans ht20 ht.2
    have hx_le2 : ∀ u ∈ Icc 20 t, x u ≤ 2 := by
      intro u hu
      rcases lt_or_ge u (263 / 10) with hu263 | hu263
      · have hcross := vnlm_ce_crossing_lemma hsol hx_pos hh_mono h20_lt u
          ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩ (lt_trans hu263 (by norm_num))
        exact le_trans hcross (ceK_le_two u)
      · exact le_trans (vnlm_ce_le_381_from_263 hsol hx_pos hh_mono ht.2 ht325 u ⟨hu263, hu.2⟩)
          (by norm_num)
    have hh_diff := vnlm_ce_h_growth_le hsol (by norm_num) ht20.le ht.2 hx_le2
    have hh20 := (h20.2 h20_lt).1
    exact ⟨le_trans (hx_le2 t ⟨ht20.le, le_rfl⟩) (by norm_num), by linarith⟩

/-- Every finite-interval VNLM solution for $(2, 65, 2, 1, 1/15, 4000)$ has bounded norm on
$[0, T)$. -/
theorem vnlm_ce_sol_bddAbove {h x : ℝ → ℝ} {T : ℝ}
    (hsol : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T) :
    BddAbove (Set.range fun t : Ico 0 T ↦ ‖(h t, x t)‖) := by
  have ⟨hx_pos, hh_mono, _⟩ := vnlm_pos_of_pos_init (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsol
  obtain ⟨_, hh0, _, _, _, _⟩ := (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol
  have hh_nonneg : ∀ t ∈ Ico 0 T, 0 ≤ h t := by
    intro t ht
    rw [← hh0]
    exact hh_mono ⟨le_rfl, (isVNLMSol_def _ _ _ _ _ _ _ _ _).mp hsol |>.1⟩ ht ht.1
  have hpre := vnlm_ce_pre325_bounds hsol hx_pos hh_mono
  rcases le_or_gt T (65 / 2) with hT325 | hT325
  · refine ⟨4000, ?_⟩
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    dsimp only
    obtain ⟨hxt, hht⟩ := hpre t ht (le_trans ht.2.le hT325)
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hh_nonneg t ht), abs_of_pos (hx_pos t ht)]
    exact max_le (by linarith) hxt
  · obtain ⟨t₂, ht₂_Icc, hh_gt, hx_lt1⟩ := vnlm_ce_reach_trapping hsol hx_pos hh_mono hT325
    let H_ub : ℝ := max 115 (h t₂ + 2 / ((h t₂ - 65) * (1 - x t₂)))
    have hperm := vnlm_ce_permanent_trap hsol hx_pos hh_mono (le_trans (by norm_num) ht₂_Icc.1)
      (lt_of_le_of_lt ht₂_Icc.2 hT325) hh_gt hx_lt1
    refine ⟨max H_ub 4000, ?_⟩
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    dsimp only
    rw [Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (hh_nonneg t ht), abs_of_pos (hx_pos t ht)]
    rcases le_or_gt t t₂ with htt₂ | ht₂t
    · obtain ⟨hxt, hht⟩ := hpre t ht (le_trans htt₂ ht₂_Icc.2)
      exact max_le (le_trans hht (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans hxt (le_max_right _ _))
    · obtain ⟨hxt, hht⟩ := hperm t ⟨ht₂t.le, ht.2⟩
      exact max_le (le_trans hht (le_trans (le_max_right _ _) (le_max_left _ _)))
        (le_trans hxt.le (le_trans (by norm_num) (le_max_right _ _)))

/-! ### Global Bounded Counterexample and Disproofs of `thm:t1`, `Lem:l12`, and `thm:t13` -/

/-- For $(a, r, k_{\max}, k_{\min}, d, x_0) = (2, 65, 2, 1, 1/15, 4000)$, there exists a global
classical VNLM solution $(h, x)$ on $[0, \infty)$ that remains uniformly bounded. -/
theorem vnlm_counterexample_global_bounded :
    ∃ h x : ℝ → ℝ, IsGlobalVNLMSol 2 65 2 1 (1 / 15) 4000 h x ∧
      (∃ Bx Bh : ℝ, ∀ t ≥ 0, |x t| ≤ Bx ∧ |h t| ≤ Bh) := by
  have hglob_ex : ∃ h x : ℝ → ℝ, IsGlobalVNLMSol 2 65 2 1 (1 / 15) 4000 h x := by
    rcases vnlm_exists_maximal_or_global 2 65 2 1 (1 / 15) 4000 (by norm_num) (by norm_num) with
      hglob | ⟨Tstar, _, h, x, hmax, hunb⟩
    · exact hglob
    · exfalso
      exact hunb (vnlm_ce_sol_bddAbove ((isMaximalVNLMSol_def _ _ _ _ _ _ _ _ _).mp hmax).1)
  obtain ⟨h, x, hglob⟩ := hglob_ex
  have hsol33 : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x 33 := hglob.toIsVNLMSol (by norm_num)
  have ⟨hx_pos33, hh_mono33, _⟩ := vnlm_pos_of_pos_init (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsol33
  obtain ⟨t₂, ht₂_Icc, hh_gt, hx_lt1⟩ :=
    vnlm_ce_reach_trapping hsol33 hx_pos33 hh_mono33 (by norm_num)
  let Bh : ℝ := max 115 (h t₂ + 2 / ((h t₂ - 65) * (1 - x t₂)))
  refine ⟨h, x, hglob, 4000, Bh, fun t ht0 ↦ ?_⟩
  let T : ℝ := max (t + 1) 33
  have hT : 0 < T := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hsolT : IsVNLMSol 2 65 2 1 (1 / 15) 4000 h x T := hglob.toIsVNLMSol hT
  have ⟨hx_posT, hh_monoT, _⟩ := vnlm_pos_of_pos_init (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) hsolT
  obtain ⟨hh0, _, _, _, _⟩ := (isGlobalVNLMSol_def _ _ _ _ _ _ _ _).mp hglob
  have htT : t ∈ Ico 0 T := ⟨ht0, lt_of_lt_of_le (by linarith) (le_max_left _ _)⟩
  have hh_nonneg : 0 ≤ h t := by
    rw [← hh0]
    exact hh_monoT ⟨le_rfl, hT⟩ htT ht0
  rw [abs_of_pos (hx_posT t htT), abs_of_nonneg hh_nonneg]
  rcases le_or_gt t t₂ with htt₂ | ht₂t
  · obtain ⟨hxt, hht⟩ := vnlm_ce_pre325_bounds hsolT hx_posT hh_monoT t htT
      (le_trans htt₂ ht₂_Icc.2)
    exact ⟨hxt, le_trans hht (le_max_left _ _)⟩
  · have ht₂T : t₂ < T :=
      lt_of_le_of_lt ht₂_Icc.2 (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
    obtain ⟨hxt, hht⟩ := vnlm_ce_permanent_trap hsolT hx_posT hh_monoT
      (le_trans (by norm_num) ht₂_Icc.1) ht₂T hh_gt hx_lt1 t ⟨ht₂t.le, htT.2⟩
    exact ⟨le_trans hxt.le (by norm_num), le_trans hht (le_max_right _ _)⟩

/-- **Disproof of Theorem `thm:t1`** (`sn-article.tex:341-348`): the explicit threshold
$x_0 > k_{\max}(r/(a k_{\min}) + 1)$ does not guarantee finite-time blow-up of $x$. -/
theorem vnlm_threshold_blowup_x_false :
    ¬ (∀ a r kmax kmin d x0 : ℝ,
      0 < a → 0 < r → 0 < kmin → kmin < kmax → 0 < d →
      vnlmThreshold a r kmax kmin < x0 →
      ∃ Tstar > 0, ∃ h x : ℝ → ℝ,
        IsVNLMSol a r kmax kmin d x0 h x Tstar ∧ LimsupBlowsUpAt x Tstar) := by
  intro hclaim
  have hthresh : vnlmThreshold 2 65 2 1 < 4000 := by
    rw [vnlmThreshold_def]
    norm_num
  obtain ⟨Tstar, hTstar, h, x, hsol, hblow⟩ :=
    hclaim 2 65 2 1 (1 / 15) 4000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hthresh
  obtain ⟨hglob, xglob, hIsGlob, Bx, _, hbdd⟩ := vnlm_counterexample_global_bounded
  have heq := (vnlm_local_existence_unique 2 65 2 1 (1 / 15) 4000 (by norm_num)
    (by norm_num)).2 Tstar h x hglob xglob hsol (hIsGlob.toIsVNLMSol hTstar)
  have hbdd_x : ∀ t ∈ Ico 0 Tstar, |x t| ≤ Bx := by
    intro t ht
    rw [heq.2 ht]
    exact (hbdd t ht.1).1
  exact not_limsupBlowsUpAt_of_bddAbove_abs hTstar hbdd_x hblow

/-- **Disproof of Theorem `thm:t1`** (`sn-article.tex:341-348`) for maximal VCM solutions. -/
theorem vnlm_threshold_maximal_blowup_x_false :
    ¬ (∀ a r kmax kmin d x0 : ℝ,
      0 < a → 0 < r → 0 < kmin → kmin < kmax → 0 < d →
      vnlmThreshold a r kmax kmin < x0 →
      ∃ Tstar > 0, ∃ h x : ℝ → ℝ,
        IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar ∧ LimsupBlowsUpAt x Tstar) := by
  intro hclaim
  apply vnlm_threshold_blowup_x_false
  intro a r kmax kmin d x0 ha hr hkmin hk hd hx0
  obtain ⟨Tstar, hTstar, h, x, hmax, hblow⟩ := hclaim a r kmax kmin d x0 ha hr hkmin hk hd hx0
  exact ⟨Tstar, hTstar, h, x, ((isMaximalVNLMSol_def _ _ _ _ _ _ _ _ _).mp hmax).1, hblow⟩

/-- **Disproof of Lemma `Lem:l12`** (`sn-article.tex:355-363`): the explicit threshold
$x_0 > k_{\max}(r/(a k_{\min}) + 1)$ does not guarantee finite-time blow-up of $h$. -/
theorem vnlm_threshold_blowup_h_false :
    ¬ (∀ a r kmax kmin d x0 : ℝ,
      0 < a → 0 < r → 0 < kmin → kmin < kmax → 0 < d →
      vnlmThreshold a r kmax kmin < x0 →
      ∃ Tstar > 0, ∃ h x : ℝ → ℝ,
        IsVNLMSol a r kmax kmin d x0 h x Tstar ∧ LimsupBlowsUpAt h Tstar) := by
  intro hclaim
  have hthresh : vnlmThreshold 2 65 2 1 < 4000 := by
    rw [vnlmThreshold_def]
    norm_num
  obtain ⟨Tstar, hTstar, h, x, hsol, hblow⟩ :=
    hclaim 2 65 2 1 (1 / 15) 4000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) hthresh
  obtain ⟨hglob, xglob, hIsGlob, _, Bh, hbdd⟩ := vnlm_counterexample_global_bounded
  have heq := (vnlm_local_existence_unique 2 65 2 1 (1 / 15) 4000 (by norm_num)
    (by norm_num)).2 Tstar h x hglob xglob hsol (hIsGlob.toIsVNLMSol hTstar)
  have hbdd_h : ∀ t ∈ Ico 0 Tstar, |h t| ≤ Bh := by
    intro t ht
    rw [heq.1 ht]
    exact (hbdd t ht.1).2
  exact not_limsupBlowsUpAt_of_bddAbove_abs hTstar hbdd_h hblow

/-- **Disproof of Theorem `thm:t13`** (`sn-article.tex:431-439`, `arXiv:2310.03058v2`): the
explicit threshold $x_0 > k_{\max}(r/(a k_{\min}) + 1) \cdot (T^2 / a^2)$ does not guarantee
finite-time blow-up of $x$. -/
theorem vnlm_time_threshold_blowup_false :
    ¬ (∀ a r kmax kmin d T x0 : ℝ,
      0 < a → 0 < r → 0 < kmin → kmin < kmax → 0 < d → 0 < T →
      vnlmThreshold a r kmax kmin * (T ^ 2 / a ^ 2) < x0 →
      ∃ Tstar > 0, ∃ h x : ℝ → ℝ,
        IsVNLMSol a r kmax kmin d x0 h x Tstar ∧ LimsupBlowsUpAt x Tstar) := by
  intro hclaim
  have hthresh : vnlmThreshold 2 65 2 1 * ((1 : ℝ) ^ 2 / 2 ^ 2) < 4000 := by
    rw [vnlmThreshold_def]
    norm_num
  obtain ⟨Tstar, hTstar, h, x, hsol, hblow⟩ :=
    hclaim 2 65 2 1 (1 / 15) 1 4000 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hthresh
  obtain ⟨hglob, xglob, hIsGlob, Bx, _, hbdd⟩ := vnlm_counterexample_global_bounded
  have heq := (vnlm_local_existence_unique 2 65 2 1 (1 / 15) 4000 (by norm_num)
    (by norm_num)).2 Tstar h x hglob xglob hsol (hIsGlob.toIsVNLMSol hTstar)
  have hbdd_x : ∀ t ∈ Ico 0 Tstar, |x t| ≤ Bx := by
    intro t ht
    rw [heq.2 ht]
    exact (hbdd t ht.1).1
  exact not_limsupBlowsUpAt_of_bddAbove_abs hTstar hbdd_x hblow

/-- Standing-hypothesis non-vacuity witness showing the exact parameter hypotheses of `thm:t1`,
`Lem:l12`, and `thm:t13` (`sn-article.tex:341-363, 431-439`) are jointly inhabited together with
a genuine global VCM solution. -/
theorem vnlm_threshold_standing_nonvacuity :
    ∃ a r kmax kmin d T x0 : ℝ,
      0 < a ∧ 0 < r ∧ 0 < kmin ∧ kmin < kmax ∧ 0 < d ∧ 0 < T ∧
      vnlmThreshold a r kmax kmin < x0 ∧
      vnlmThreshold a r kmax kmin * (T ^ 2 / a ^ 2) < x0 ∧
      ∃ h x : ℝ → ℝ, IsGlobalVNLMSol a r kmax kmin d x0 h x := by
  obtain ⟨h, x, hglob, _⟩ := vnlm_counterexample_global_bounded
  refine ⟨2, 65, 2, 1, 1 / 15, 1, 4000, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by norm_num, ?_, ?_, h, x, hglob⟩
  · rw [vnlmThreshold_def]; norm_num
  · rw [vnlmThreshold_def]; norm_num

end Papers.arxiv_2310_03058
