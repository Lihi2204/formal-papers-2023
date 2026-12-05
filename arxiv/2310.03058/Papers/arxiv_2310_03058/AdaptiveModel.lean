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

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Papers.arxiv_2310_03058.AppendixODE
import Papers.arxiv_2310_03058.KindlmannClassical
import Papers.arxiv_2310_03058.VNLMBlowup

/-!
# Section 3 Adaptive Behavior Model (`arXiv:2310.03058v2`)

This module formalizes Section 3 ("Adaptive behavior model", `sn-article.tex:601-673`) of
`arXiv:2310.03058v2` under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
refutation of the claimed blow-up lower bound and $2r$ remark (`adaptive_blowup_lower_bound_false`,
`adaptive_switch_2r_unsafe`), sharp repaired lower bound (`vnlm_blowup_time_lower_bound`), full
well-posedness of the switched adaptive system (`adaptive_model_well_posed`,
`adaptive_model_well_posed_of_safe_switch`), and joint non-vacuity (`adaptive_model_nonvacuity`).

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Section 3 (`L601-673`).
-/

public section

open Filter Set Metric
open scoped Topology

namespace Papers.arxiv_2310_03058

/-! ### Section 3.1: Refutation of Claimed Blow-Up Lower Bound and $2r$ Switching Remark -/

private lemma first_hit_ge {f : ℝ → ℝ} {a b c : ℝ} (hf : ContinuousOn f (Icc a b))
    (hab : a ≤ b) (hfa : f a < c) (hfb : c ≤ f b) :
    ∃ τ ∈ Ioc a b, f τ = c ∧ ∀ u ∈ Icc a τ, f u ≤ c := by
  let A : Set ℝ := Icc a b ∩ f ⁻¹' Ici c
  have hA_bdd : BddBelow A := ⟨a, fun _ hv ↦ hv.1.1⟩
  let τ : ℝ := sInf A
  have hτ_mem : τ ∈ A := (hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
    ⟨b, ⟨⟨hab, le_rfl⟩, hfb⟩⟩ hA_bdd
  have hτ_gt : a < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
    have hτc : c ≤ f τ := hτ_mem.2
    rw [← h0] at hτc
    linarith
  have hf_lt : ∀ u ∈ Ioo a τ, f u < c := fun u hu ↦ by
    by_contra! hge
    exact not_lt_of_ge (csInf_le hA_bdd ⟨⟨hu.1.le, le_trans hu.2.le hτ_mem.1.2⟩, hge⟩) hu.2
  have : (𝓝[Ioo a τ] τ).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo hτ_gt.ne]
    exact right_mem_Icc.mpr hτ_gt.le
  have hcont_at : ContinuousWithinAt f (Ioo a τ) τ :=
    (hf.continuousWithinAt hτ_mem.1).mono fun u hu ↦ ⟨hu.1.le, le_trans hu.2.le hτ_mem.1.2⟩
  have hfτ_le : f τ ≤ c := le_of_tendsto hcont_at.tendsto
    (eventually_mem_nhdsWithin.mono fun w hw ↦ (hf_lt w hw).le)
  have hfτ_eq : f τ = c := le_antisymm hfτ_le hτ_mem.2
  refine ⟨τ, ⟨hτ_gt, hτ_mem.1.2⟩, hfτ_eq, fun u hu ↦ ?_⟩
  rcases eq_or_lt_of_le hu.1 with rfl | hu_gt
  · exact hfa.le
  · rcases eq_or_lt_of_le hu.2 with rfl | hu_lt
    · exact hfτ_eq.le
    · exact (hf_lt u ⟨hu_gt, hu_lt⟩).le

private lemma ce_persist_60 {h x : ℝ → ℝ} {T t₀ : ℝ}
    (hsol : IsVNLMSol 1 1 2 1 1 200 h x T)
    (ht₀ : t₀ ∈ Ico 0 T) (hht₀ : 1 ≤ h t₀) (hxt₀ : 60 ≤ x t₀) :
    ∀ t ∈ Ico t₀ T, 60 ≤ x t := by
  obtain ⟨hx_pos, hh_mono, _⟩ :=
    vnlm_pos_of_pos_init zero_le_one zero_lt_one (by norm_num) (by norm_num) hsol
  obtain ⟨_, _, _, _, hcx, _⟩ := (isVNLMSol_def 1 1 2 1 1 200 h x T).mp hsol
  by_contra! hex
  obtain ⟨s₁, hs₁_mem, hs₁_lt⟩ := hex
  have hsub : Icc t₀ s₁ ⊆ Ico 0 T := fun u hu ↦ ⟨le_trans ht₀.1 hu.1, lt_of_le_of_lt hu.2 hs₁_mem.2⟩
  let S : Set ℝ := {s ∈ Icc t₀ s₁ | 60 ≤ x s}
  have hS_bdd : BddAbove S := ⟨s₁, fun s hs ↦ hs.1.2⟩
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S :=
    ((hcx.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csSup_mem
      ⟨t₀, ⟨⟨le_rfl, hs₁_mem.1⟩, hxt₀⟩⟩ hS_bdd
  have hs₀_lt : s₀ < s₁ :=
    lt_of_le_of_ne hs₀_mem.1.2 (fun hEq ↦ by linarith [hEq ▸ hs₀_mem.2])
  have hev : ∀ᶠ u in nhdsWithin s₀ (Icc s₀ s₁), 2 < x u := (tendsto_order.mp
    ((hcx.mono hsub s₀ hs₀_mem.1).mono (Icc_subset_Icc_left hs₀_mem.1.1)).tendsto).1
    2 (by linarith [hs₀_mem.2])
  obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hev)
  let s₂ : ℝ := min s₁ (s₀ + η / 2)
  have hs₀_lt_s₂ : s₀ < s₂ := lt_min hs₀_lt (by linarith)
  have hs₂_le_s₁ : s₂ ≤ s₁ := min_le_left _ _
  have hx_mono : MonotoneOn x (Icc s₀ s₂) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc s₀ s₂)
      (f' := fun u ↦ (1 - h u) * x u * (1 - x u / carryingCapacity 2 1 1 u))
      ((hcx.mono hsub).mono (Icc_subset_Icc hs₀_mem.1.1 hs₂_le_s₁))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact (hsol.hasDerivAt_of_mem_Ioo ⟨lt_of_le_of_lt (le_trans ht₀.1 hs₀_mem.1.1) hu.1,
        lt_trans (lt_of_lt_of_le hu.2 hs₂_le_s₁) hs₁_mem.2⟩).2.hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_Ico : u ∈ Ico 0 T := ⟨le_trans ht₀.1 (le_trans hs₀_mem.1.1 hu.1.le),
        lt_trans (lt_of_lt_of_le hu.2 hs₂_le_s₁) hs₁_mem.2⟩
      have hgt2 : 2 < x u := hball (by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1.le)]
        linarith [le_trans hu.2.le (min_le_right s₁ (s₀ +
          η / 2))]) ⟨hu.1.le, le_trans hu.2.le hs₂_le_s₁⟩
      have hratio : 1 < x u / carryingCapacity 2 1 1 u :=
        (one_lt_div (carryingCapacity_pos zero_lt_one (by norm_num))).mpr
          (lt_of_le_of_lt (carryingCapacity_le_kmax (by norm_num)) hgt2)
      exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
          (le_trans hht₀ (hh_mono ht₀ hu_Ico (le_trans hs₀_mem.1.1 hu.1.le))))
          (hx_pos u hu_Ico).le)
        (sub_nonpos.mpr hratio.le)
  have hs₂_ge : 60 ≤ x s₂ := le_trans hs₀_mem.2
    (hx_mono (left_mem_Icc.mpr hs₀_lt_s₂.le) (right_mem_Icc.mpr hs₀_lt_s₂.le) hs₀_lt_s₂.le)
  exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨le_trans hs₀_mem.1.1 hs₀_lt_s₂.le, hs₂_le_s₁⟩, hs₂_ge⟩)
    hs₀_lt_s₂

private lemma ce_x_lb_while_h_le_one {h x : ℝ → ℝ} {T s : ℝ}
    (hsol : IsVNLMSol 1 1 2 1 1 200 h x T) (hs : s ≤ T) (hs_pos : 0 < s)
    (hh_le : ∀ u ∈ Ico 0 s, h u ≤ 1) :
    ∀ u ∈ Ico 0 s, 200 / (1 + 200 * u) ≤ x u := by
  have hnonneg := vnlm_nonneg_of_pos_init zero_le_one zero_lt_one (by norm_num) (by norm_num) hsol
  have hx_pos := (vnlm_pos_of_pos_init zero_le_one zero_lt_one (by norm_num) (by norm_num) hsol).1
  obtain ⟨_, _, hx0_eq, _, hcx, _⟩ := (isVNLMSol_def 1 1 2 1 1 200 h x T).mp hsol
  have hsub : Ico 0 s ⊆ Ico 0 T := Ico_subset_Ico_right hs
  let ψ : ℝ → ℝ := fun u ↦ (x u)⁻¹ - u
  have hψ_ant : AntitoneOn ψ (Ico 0 s) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ico 0 s)
      (f' := fun u ↦ -((1 - h u) * x u * (1 - x u / carryingCapacity 2 1 1 u)) / (x u) ^ 2 - 1)
      (((hcx.mono hsub).inv₀ fun u hu ↦ (hx_pos u (hsub hu)).ne').sub continuousOn_id)
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Ico] at hu
      have hu_Ioo : u ∈ Ioo 0 T := ⟨hu.1, lt_of_lt_of_le hu.2 hs⟩
      exact (((hsol.hasDerivAt_of_mem_Ioo hu_Ioo).2.inv
        (hx_pos u (Ioo_subset_Ico_self hu_Ioo)).ne').sub
        (hasDerivAt_id u)).congr_deriv (by ring) |>.hasDerivWithinAt
    · rw [interior_Ico] at hu
      have hu_T : u ∈ Ico 0 T := hsub (Ioo_subset_Ico_self hu)
      have hxu_pos : 0 < x u := hx_pos u hu_T
      have hku_ge : 1 ≤ carryingCapacity 2 1 1 u := kmin_le_carryingCapacity (by norm_num)
      have hku_pos : 0 < carryingCapacity 2 1 1 u := lt_of_lt_of_le zero_lt_one hku_ge
      have hdiv_le : (1 - h u) / carryingCapacity 2 1 1 u ≤ 1 :=
        (div_le_div_of_nonneg_right (by linarith [(hnonneg u hu_T).1]) hku_pos.le).trans
          ((div_le_div_of_nonneg_left zero_le_one zero_lt_one hku_ge).trans (div_one 1).le)
      have heq : -((1 - h u) * x u * (1 - x u / carryingCapacity 2 1 1 u)) / (x u) ^ 2 - 1 =
          -(1 - h u) / x u + ((1 - h u) / carryingCapacity 2 1 1 u - 1) := by
        field_simp [hxu_pos.ne', hku_pos.ne']; ring
      rw [heq]
      have ht1 : -(1 - h u) / x u ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith [hh_le u (Ioo_subset_Ico_self hu)]) hxu_pos.le
      linarith
  intro u hu
  have hle := hψ_ant ⟨le_rfl, hs_pos⟩ hu hu.1
  dsimp only [ψ] at hle; rw [hx0_eq, sub_zero] at hle
  have hxu_pos : 0 < x u := hx_pos u (hsub hu)
  rw [div_le_iff₀ (by positivity [hu.1])]
  have hmul := mul_le_mul_of_nonneg_left (show (x u)⁻¹ ≤ (1 + 200 * u) / 200 by linarith)
    (mul_pos (by norm_num : (0 : ℝ) < 200) hxu_pos).le
  have hl : 200 * x u * (x u)⁻¹ = 200 := by field_simp [hxu_pos.ne']
  linarith

private lemma adaptive_ce_no_sol_at_one_fifth {T : ℝ} {h x : ℝ → ℝ}
    (hT : 1 / 5 ≤ T) (hsol : IsVNLMSol 1 1 2 1 1 200 h x T) : False := by
  have hx_pos := (vnlm_pos_of_pos_init zero_le_one zero_lt_one (by norm_num) (by norm_num) hsol).1
  have hh_mono :=
    (vnlm_pos_of_pos_init zero_le_one zero_lt_one (by norm_num) (by norm_num) hsol).2.1
  obtain ⟨_, hh0, _, hch, hcx, _⟩ := (isVNLMSol_def 1 1 2 1 1 200 h x T).mp hsol
  have ht1_lt : (1 / 100 : ℝ) < T := by linarith
  have hhit : ∃ t_hit ∈ Ico (0 : ℝ) (1 / 100), 1 < h t_hit := by
    by_contra! hh_le
    have hx_lb := ce_x_lb_while_h_le_one hsol ht1_lt.le (by norm_num) hh_le
    let φ : ℝ → ℝ := fun u ↦ h u - Real.log (1 + 200 * u)
    have hden_pos : ∀ u ∈ Ico (0 : ℝ) (1 / 100), 0 < 1 + 200 * u := fun u hu ↦ by positivity [hu.1]
    have hφ_mono : MonotoneOn φ (Ico 0 (1 / 100)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 (1 / 100))
        (f' := fun u ↦ 1 * x u - 200 / (1 + 200 * u))
        ((hch.mono (Ico_subset_Ico_right ht1_lt.le)).sub
          (ContinuousOn.log (continuousOn_const.add (continuousOn_const.mul continuousOn_id))
            fun u hu ↦ (hden_pos u hu).ne'))
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Ico] at hu
        have hlin : HasDerivAt (fun s : ℝ ↦ 1 + 200 * s) 200 u := by
          simpa using ((hasDerivAt_id u).const_mul 200).const_add 1
        exact ((hsol.hasDerivAt_of_mem_Ioo ⟨hu.1, lt_trans hu.2 ht1_lt⟩).1.sub
          (hlin.log (hden_pos u (Ioo_subset_Ico_self hu)).ne')).hasDerivWithinAt
      · rw [interior_Ico] at hu; linarith [hx_lb u (Ioo_subset_Ico_self hu)]
    have hch_at : ContinuousWithinAt h (Ico 0 (1 / 100)) (1 / 100) :=
      (hch (1 / 100) ⟨by norm_num, ht1_lt⟩).mono (Ico_subset_Ico_right ht1_lt.le)
    have : (nhdsWithin (1 / 100 : ℝ) (Ico 0 (1 / 100))).NeBot :=
      right_nhdsWithin_Ico_neBot (by norm_num)
    have hlhs_cont : ContinuousAt (fun u ↦ Real.log (1 + 200 * u)) (1 / 100) :=
      ContinuousAt.log (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
        (by norm_num)
    have hlim_lb : Real.log (1 + 200 * (1 / 100)) ≤ h (1 / 100) :=
      le_of_tendsto_of_tendsto hlhs_cont.continuousWithinAt hch_at
        (eventually_nhdsWithin_of_forall fun u hu ↦ by
          have hle := hφ_mono ⟨le_rfl, by norm_num⟩ hu hu.1
          dsimp only [φ] at hle; rw [hh0, mul_zero, add_zero, Real.log_one, sub_zero] at hle
          linarith)
    have hlim_ub : h (1 / 100) ≤ 1 :=
      le_of_tendsto hch_at (eventually_nhdsWithin_of_forall fun u hu ↦ hh_le u hu)
    have hlog3 : (1 : ℝ) < Real.log (1 + 200 * (1 / 100)) :=
      (Real.lt_log_iff_exp_lt (by norm_num)).mpr (by linarith [Real.exp_one_lt_d9])
    linarith
  obtain ⟨t_hit, ht_hit_mem, hht_hit⟩ := hhit
  obtain ⟨t_h, ht_h_mem, hht_h, hh_before⟩ :=
    first_hit_ge (hch.mono (Icc_subset_Ico_right (lt_trans ht_hit_mem.2 ht1_lt))) ht_hit_mem.1
      (by rw [hh0]; norm_num) hht_hit.le
  have ht_h_lt1 : t_h < 1 / 100 := lt_of_le_of_lt ht_h_mem.2 ht_hit_mem.2
  have ht_h_T : t_h < T := lt_trans ht_h_lt1 ht1_lt
  have hcx_at : ContinuousWithinAt x (Ico 0 t_h) t_h :=
    (hcx t_h ⟨ht_h_mem.1.le, ht_h_T⟩).mono (Ico_subset_Ico_right ht_h_T.le)
  have : (nhdsWithin t_h (Ico 0 t_h)).NeBot := right_nhdsWithin_Ico_neBot ht_h_mem.1
  have hrhs_cont : ContinuousAt (fun u ↦ 200 / (1 + 200 * u)) t_h :=
    continuousAt_const.div (continuousAt_const.add (continuousAt_const.mul continuousAt_id))
      (by positivity [ht_h_mem.1])
  have hx_t_h_lb : 200 / (1 + 200 * t_h) ≤ x t_h := le_of_tendsto_of_tendsto
    hrhs_cont.continuousWithinAt hcx_at
    (eventually_nhdsWithin_of_forall fun u hu ↦ ce_x_lb_while_h_le_one hsol ht_h_T.le ht_h_mem.1
      (fun w hw ↦ hh_before w ⟨hw.1, hw.2.le⟩) u hu)
  have hx_t_h_ge : 60 ≤ x t_h := by
    have hfrac : (200 / 3 : ℝ) ≤ 200 / (1 + 200 * t_h) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity [ht_h_mem.1]) (by linarith)
    linarith
  have hpersist : ∀ u ∈ Ico t_h T, 60 ≤ x u :=
    ce_persist_60 hsol ⟨ht_h_mem.1.le, ht_h_T⟩ hht_h.ge hx_t_h_ge
  let t2 : ℝ := t_h + 1 / 60
  have ht2_gt : t_h < t2 := by dsimp [t2]; linarith
  have ht2_T : t2 < T := by dsimp [t2]; linarith
  have hht2_ge : 2 ≤ h t2 := by
    let φ2 : ℝ → ℝ := fun u ↦ h u - 60 * u
    have hsub2 : Icc t_h t2 ⊆ Ico 0 T :=
      fun u hu ↦ ⟨le_trans ht_h_mem.1.le hu.1, lt_of_le_of_lt hu.2 ht2_T⟩
    have hφ2_mono : MonotoneOn φ2 (Icc t_h t2) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc t_h t2)
        (f' := fun u ↦ 1 * x u - 60) ((hch.mono hsub2).sub (continuousOn_const.mul continuousOn_id))
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Icc] at hu
        exact (((hsol.hasDerivAt_of_mem_Ioo ⟨lt_trans ht_h_mem.1 hu.1, lt_trans hu.2 ht2_T⟩).1.sub
          ((hasDerivAt_id u).const_mul 60)).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Icc] at hu; linarith [hpersist u ⟨hu.1.le, lt_trans hu.2 ht2_T⟩]
    have hle := hφ2_mono (left_mem_Icc.mpr ht2_gt.le) (right_mem_Icc.mpr ht2_gt.le) ht2_gt.le
    dsimp only [φ2, t2] at hle; linarith
  let t3 : ℝ := t2 + 1 / 15
  have ht3_gt : t2 < t3 := by dsimp [t3]; linarith
  have ht3_T : t3 < T := by dsimp [t3, t2]; linarith
  let ψ2 : ℝ → ℝ := fun u ↦ (x u)⁻¹ + (1 / 4) * u
  have hsub3 : Icc t2 t3 ⊆ Ico 0 T :=
    fun u hu ↦ ⟨le_trans (le_trans ht_h_mem.1.le ht2_gt.le) hu.1, lt_of_le_of_lt hu.2 ht3_T⟩
  have hψ2_ant : AntitoneOn ψ2 (Icc t2 t3) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t2 t3)
      (f' := fun u ↦ -((1 - h u) * x u * (1 - x u / carryingCapacity 2 1 1 u)) / (x u) ^ 2 + 1 / 4)
      (((hcx.mono hsub3).inv₀ fun u hu ↦ (hx_pos u (hsub3 hu)).ne').add
        (continuousOn_const.mul continuousOn_id))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      have hu_Ioo : u ∈ Ioo 0 T :=
        ⟨lt_of_le_of_lt (le_trans ht_h_mem.1.le ht2_gt.le) hu.1, lt_trans hu.2 ht3_T⟩
      exact (((hsol.hasDerivAt_of_mem_Ioo hu_Ioo).2.inv
        (hx_pos u (Ioo_subset_Ico_self hu_Ioo)).ne').add
        ((hasDerivAt_id u).const_mul (1 / 4))).congr_deriv (by ring) |>.hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_T : u ∈ Ico 0 T := hsub3 (Ioo_subset_Icc_self hu)
      have hxu_pos : 0 < x u := hx_pos u hu_T
      have hxu_ge : 60 ≤ x u := hpersist u ⟨le_trans ht2_gt.le hu.1.le, hu_T.2⟩
      have hhu_ge : 2 ≤ h u :=
        le_trans hht2_ge (hh_mono ⟨le_trans ht_h_mem.1.le ht2_gt.le, ht2_T⟩ hu_T hu.1.le)
      have hdiv_ge : x u / 2 ≤ x u / carryingCapacity 2 1 1 u :=
        div_le_div_of_nonneg_left hxu_pos.le (carryingCapacity_pos zero_lt_one (by norm_num))
          (carryingCapacity_le_kmax (by norm_num))
      have hderiv_ge : (1 / 4) * (x u) ^ 2 ≤
          (h u - 1) * x u * (x u / carryingCapacity 2 1 1 u - 1) := by
        have h2 : (1 * x u) * (x u / 4) ≤
            ((h u - 1) * x u) * (x u / carryingCapacity 2 1 1 u - 1) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) hxu_pos.le) (by linarith)
            (by positivity) (mul_nonneg (by linarith) hxu_pos.le)
        linarith
      have hdiv_ge' : 1 / 4 ≤ (h u - 1) * x u * (x u / carryingCapacity 2 1 1 u - 1) / (x u) ^ 2 :=
        (le_div_iff₀ (pow_pos hxu_pos 2)).mpr hderiv_ge
      have heq : -((1 - h u) * x u * (1 - x u / carryingCapacity 2 1 1 u)) / (x u) ^ 2 =
          -((h u - 1) * x u * (x u / carryingCapacity 2 1 1 u - 1) / (x u) ^ 2) := by ring
      linarith
  have hle := hψ2_ant (left_mem_Icc.mpr ht3_gt.le) (right_mem_Icc.mpr ht3_gt.le) ht3_gt.le
  dsimp only [ψ2, t3] at hle
  have hinv_t2 : (x t2)⁻¹ ≤ 1 / 60 := by
    rw [inv_eq_one_div]; exact div_le_div_of_nonneg_left zero_le_one (by norm_num)
      (hpersist t2 ⟨ht2_gt.le, ht2_T⟩)
  have hinv_t3_pos : 0 < (x (t2 + 1 / 15))⁻¹ :=
    inv_pos.mpr (hx_pos _ (hsub3 (right_mem_Icc.mpr ht3_gt.le)))
  linarith

private lemma adaptive_ce_maximal_le_one_fifth :
    ∃ Tstar > 0, ∃ h x : ℝ → ℝ,
      IsMaximalVNLMSol 1 1 2 1 1 200 h x Tstar ∧ Tstar ≤ 1 / 5 := by
  rcases vnlm_exists_maximal_or_global 1 1 2 1 1 200 zero_lt_one (by norm_num) with
    ⟨h, x, hglob⟩ | ⟨Tstar, hTstar, h, x, hmax, _⟩
  · exact False.elim (adaptive_ce_no_sol_at_one_fifth le_rfl (hglob.toIsVNLMSol (by norm_num)))
  · refine ⟨Tstar, hTstar, h, x, hmax, ?_⟩
    by_contra! hgt
    obtain ⟨hsol, _⟩ := (isMaximalVNLMSol_def 1 1 2 1 1 200 h x Tstar).mp hmax
    exact adaptive_ce_no_sol_at_one_fifth hgt.le hsol

/-- Formal standard-Lean-axioms disproof of the Section 3 Lemma (`sn-article.tex:629-631`):
under all standing positivity hypotheses, a maximal VNLM solution need not exist past
$T^* = r + \sqrt{r^2 + 2a / x_0^2}$. -/
theorem adaptive_blowup_lower_bound_false :
    ¬ (∀ a r kmax kmin d x0 Tstar : ℝ,
      0 < a → 0 < r → 0 < kmin → kmin < kmax → 0 < d → 0 < x0 →
      ∀ h x : ℝ → ℝ, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar →
        adaptiveClaimedTStar a r x0 < Tstar) := by
  intro hclaim
  obtain ⟨Tstar, _, h, x, hmax, hle⟩ := adaptive_ce_maximal_le_one_fifth
  have hlt := hclaim 1 1 2 1 1 200 Tstar zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one (by norm_num) h x hmax
  rw [adaptiveClaimedTStar_def] at hlt
  have hsqrt : 1 < Real.sqrt (1 ^ 2 + 2 * 1 / 200 ^ 2) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  linarith

/-- Formal standard-Lean-axioms disproof of the Section 3 Remark (`sn-article.tex:654-656`):
the switching time $t_{\mathrm{ub}} = 2r$ can strictly exceed the maximal VNLM existence time
$T^*$ under all standing hypotheses. -/
theorem adaptive_switch_2r_unsafe :
    ¬ (∀ a r kmax kmin d x0 Tstar : ℝ,
      0 < a → 0 < r → 0 < kmin → kmin < kmax → 0 < d → 0 < x0 →
      ∀ h x : ℝ → ℝ, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar →
        2 * r < Tstar) := by
  intro hclaim
  obtain ⟨Tstar, _, h, x, hmax, hle⟩ := adaptive_ce_maximal_le_one_fifth
  linarith [hclaim 1 1 2 1 1 200 Tstar zero_lt_one zero_lt_one zero_lt_one
    (by norm_num) zero_lt_one (by norm_num) h x hmax]

/-! ### Section 3.2: Sharp Repaired Blow-Up Time Lower Bound -/

private lemma vnlm_x_le_max_on_Icc {a r kmax kmin d x0 T t₁ : ℝ} {h x : ℝ → ℝ}
    (ha : 0 ≤ a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T) (ht₁ : t₁ ∈ Ico 0 T)
    (hh_le : ∀ u ∈ Icc 0 t₁, h u ≤ r) :
    ∀ u ∈ Icc 0 t₁, x u ≤ max x0 kmax := by
  have hx_pos := (vnlm_pos_of_pos_init ha hkmin hk hx0 hsol).1
  obtain ⟨_, _, hx0_eq, _, hcx, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  intro t ht; by_contra! ht_gt
  have hsub : Icc 0 t ⊆ Ico 0 T := fun u hu ↦ ⟨hu.1, lt_of_le_of_lt (le_trans hu.2 ht.2) ht₁.2⟩
  let S : Set ℝ := {s ∈ Icc 0 t | x s ≤ max x0 kmax}
  have hS_bdd : BddAbove S := ⟨t, fun s hs ↦ hs.1.2⟩
  have hS_closed : IsClosed S :=
    (hcx.mono hsub).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let s₀ : ℝ := sSup S
  have hs₀_mem : s₀ ∈ S :=
    hS_closed.csSup_mem ⟨0, ⟨⟨le_rfl, ht.1⟩, by rw [hx0_eq]; exact le_max_left _ _⟩⟩ hS_bdd
  have hs₀_lt : s₀ < t :=
    lt_of_le_of_ne hs₀_mem.1.2 (fun heq ↦ by linarith [heq ▸ hs₀_mem.2])
  have hx_ant : AntitoneOn x (Icc s₀ t) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc s₀ t)
      (f' := fun u ↦ (r - h u) * x u * (1 - x u / carryingCapacity kmax kmin d u))
      ((hcx.mono hsub).mono (Icc_subset_Icc_left hs₀_mem.1.1))
      (fun u hu ↦ ?_) (fun u hu ↦ ?_)
    · rw [interior_Icc] at hu
      exact (hsol.hasDerivAt_of_mem_Ioo ⟨lt_of_le_of_lt hs₀_mem.1.1 hu.1,
        lt_of_le_of_lt (le_trans hu.2.le ht.2) ht₁.2⟩).2.hasDerivWithinAt
    · rw [interior_Icc] at hu
      have hu_Ico : u ∈ Ico 0 T :=
        ⟨le_trans hs₀_mem.1.1 hu.1.le, lt_of_le_of_lt (le_trans hu.2.le ht.2) ht₁.2⟩
      have hu_gt : max x0 kmax < x u := by
        by_contra! hle
        exact not_lt_of_ge (le_csSup hS_bdd ⟨⟨le_trans hs₀_mem.1.1 hu.1.le, hu.2.le⟩, hle⟩) hu.1
      have hratio : 1 < x u / carryingCapacity kmax kmin d u :=
        (one_lt_div (carryingCapacity_pos hkmin hk)).mpr
          (lt_of_le_of_lt (carryingCapacity_le_kmax hk)
            (lt_of_le_of_lt (le_max_right x0 kmax) hu_gt))
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (sub_nonneg.mpr (hh_le u ⟨hu_Ico.1, le_trans hu.2.le ht.2⟩))
          (hx_pos u hu_Ico).le)
        (sub_nonpos.mpr hratio.le)
  linarith [hx_ant (left_mem_Icc.mpr hs₀_lt.le) (right_mem_Icc.mpr hs₀_lt.le) hs₀_lt.le,
    hs₀_mem.2]

private lemma vnlm_bounds_up_to_safe_bound {a r kmax kmin d x0 T : ℝ} {h x : ℝ → ℝ}
    (ha : 0 < a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0)
    (hsol : IsVNLMSol a r kmax kmin d x0 h x T) :
    ∀ t ∈ Ico 0 T, t ≤ vnlmSafeLowerBound a r kmax x0 →
      0 ≤ h t ∧ h t ≤ r ∧ 0 < x t ∧ x t ≤ max x0 kmax := by
  have hnonneg := vnlm_nonneg_of_pos_init ha.le hkmin hk hx0 hsol
  have hx_pos := (vnlm_pos_of_pos_init ha.le hkmin hk hx0 hsol).1
  obtain ⟨_, hh0, _, hch, _, _⟩ := (isVNLMSol_def a r kmax kmin d x0 h x T).mp hsol
  have hh_le_all : ∀ t ∈ Ico 0 T, t ≤ vnlmSafeLowerBound a r kmax x0 → h t ≤ r := by
    intro t ht ht_lb; by_contra! hgt
    obtain ⟨t_hit, ht_hit_mem, hht_hit, hh_before⟩ :=
      first_hit_ge (hch.mono (Icc_subset_Ico_right ht.2)) ht.1 (by rw [hh0]; exact hr) hgt.le
    have ht_hit_T : t_hit < T := lt_of_le_of_lt ht_hit_mem.2 ht.2
    have hx_le := vnlm_x_le_max_on_Icc ha.le hkmin hk hx0 hsol ⟨ht_hit_mem.1.le, ht_hit_T⟩ hh_before
    let M : ℝ := max x0 kmax
    have hM_pos : 0 < M := lt_of_lt_of_le hx0 (le_max_left _ _)
    let φ : ℝ → ℝ := fun u ↦ h u - (a * M) * u
    have hφ_ant : AntitoneOn φ (Icc 0 t_hit) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t_hit)
        (f' := fun u ↦ a * x u - a * M)
        ((hch.mono (Icc_subset_Ico_right ht_hit_T)).sub (continuousOn_const.mul continuousOn_id))
        (fun u hu ↦ ?_) (fun u hu ↦ ?_)
      · rw [interior_Icc] at hu
        exact (((hsol.hasDerivAt_of_mem_Ioo ⟨hu.1, lt_trans hu.2 ht_hit_T⟩).1.sub
          ((hasDerivAt_id u).const_mul (a * M))).congr_deriv (by ring)).hasDerivWithinAt
      · rw [interior_Icc] at hu; nlinarith [ha, hx_le u (Ioo_subset_Icc_self hu)]
    have hle := hφ_ant (left_mem_Icc.mpr ht_hit_mem.1.le) (right_mem_Icc.mpr ht_hit_mem.1.le)
      ht_hit_mem.1.le
    dsimp only [φ] at hle; rw [hh0, mul_zero, sub_zero] at hle
    have ht_hit_lt_lb : t_hit < vnlmSafeLowerBound a r kmax x0 :=
      lt_of_le_of_ne (le_trans ht_hit_mem.2 ht_lb) fun hEq ↦ by
        have ht_eq : t_hit = t := le_antisymm ht_hit_mem.2 (by linarith)
        rw [ht_eq] at hht_hit; linarith
    have hmul : a * M * t_hit < a * M * vnlmSafeLowerBound a r kmax x0 :=
      mul_lt_mul_of_pos_left ht_hit_lt_lb (mul_pos ha hM_pos)
    rw [vnlmSafeLowerBound_def] at hmul
    have hcancel : a * M * (r / (a * M)) = r := by field_simp [ha.ne', hM_pos.ne']
    linarith
  intro t ht ht_lb
  exact ⟨(hnonneg t ht).1, hh_le_all t ht ht_lb, hx_pos t ht,
    vnlm_x_le_max_on_Icc ha.le hkmin hk hx0 hsol ht
      (fun u hu ↦ hh_le_all u ⟨hu.1, lt_of_le_of_lt hu.2 ht.2⟩ (le_trans hu.2 ht_lb))
      t ⟨ht.1, le_rfl⟩⟩

/-- Sharp repaired Section 3 Lemma (`sn-article.tex:629-631`): for all $a, r, k_{\min}, x_0 > 0$
and $k_{\min} \le k_{\max}$, every maximal VNLM solution exists strictly past
`vnlmSafeLowerBound a r kmax x0` $= r / (a \max(x_0, k_{\max}))$, and a local VNLM solution
strictly exceeding this bound exists. -/
theorem vnlm_blowup_time_lower_bound (a r kmax kmin d x0 : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (hx0 : 0 < x0) :
    (∀ Tstar h x, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar →
      vnlmSafeLowerBound a r kmax x0 < Tstar) ∧
      (∃ T > vnlmSafeLowerBound a r kmax x0, ∃ h x, IsVNLMSol a r kmax kmin d x0 h x T) := by
  have hmax_lt : ∀ Tstar h x, IsMaximalVNLMSol a r kmax kmin d x0 h x Tstar →
      vnlmSafeLowerBound a r kmax x0 < Tstar := by
    intro Tstar h x hmax
    obtain ⟨hsol, _⟩ := (isMaximalVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hmax
    by_contra! hle
    have hbounds := vnlm_bounds_up_to_safe_bound ha hr hkmin hk hx0 hsol
    refine maximal_ode_unbounded (vnlmRhs_contDiff (a := a) (r := r) (d := d) hkmin hk)
      ((isMaximalVNLMSol_iff_isMaximalODESolOn a r kmax kmin d x0 h x Tstar).mp hmax)
      ⟨max r (max x0 kmax), ?_⟩
    rintro _ ⟨⟨t, ht⟩, rfl⟩
    have hb := hbounds t ht (le_trans ht.2.le hle)
    dsimp only; rw [Prod.norm_def]
    simp only [Real.norm_eq_abs, abs_of_nonneg hb.1, abs_of_nonneg hb.2.2.1.le]
    exact max_le_max hb.2.1 hb.2.2.2
  refine ⟨hmax_lt, ?_⟩
  rcases vnlm_exists_maximal_or_global a r kmax kmin d x0 hkmin hk with
    ⟨h, x, hglob⟩ | ⟨Tstar, _, h, x, hmax, _⟩
  · have hlb_nn : 0 ≤ vnlmSafeLowerBound a r kmax x0 := by
      rw [vnlmSafeLowerBound_def]; positivity [ha.le, hr.le, hx0.le]
    exact ⟨vnlmSafeLowerBound a r kmax x0 + 1, by linarith, h, x, hglob.toIsVNLMSol (by linarith)⟩
  · obtain ⟨hsol, _⟩ := (isMaximalVNLMSol_def a r kmax kmin d x0 h x Tstar).mp hmax
    exact ⟨Tstar, hmax_lt Tstar h x hmax, h, x, hsol⟩

/-! ### Section 3.3: Adaptive Model Well-Posedness (`sn-article.tex:658-673`) -/

private lemma adaptiveSol_of_vnlm_kindlmann {a r kmax kmin d x0 tub T : ℝ}
    {hv xv hk xk : ℝ → ℝ} (htub : 0 < tub) (hT : tub < T)
    (hvcm : IsVNLMSol a r kmax kmin d x0 hv xv T)
    (hkind : IsKindlmannSolFrom a r tub (hv tub) (xv tub) hk xk) :
    IsAdaptiveSol a r kmax kmin d x0 tub
      (fun t ↦ if t ≤ tub then hv t else hk t)
      (fun t ↦ if t ≤ tub then xv t else xk t) ∧
      EqOn (fun t ↦ if t ≤ tub then hv t else hk t) hv (Icc 0 tub) ∧
      EqOn (fun t ↦ if t ≤ tub then xv t else xk t) xv (Icc 0 tub) ∧
      EqOn (fun t ↦ if t ≤ tub then hv t else hk t) hk (Ici tub) ∧
      EqOn (fun t ↦ if t ≤ tub then xv t else xk t) xk (Ici tub) := by
  let h : ℝ → ℝ := fun t ↦ if t ≤ tub then hv t else hk t
  let x : ℝ → ℝ := fun t ↦ if t ≤ tub then xv t else xk t
  obtain ⟨_, hh0, hx0_eq, hchv, hcxv, hdv⟩ := (isVNLMSol_def a r kmax kmin d x0 hv xv T).mp hvcm
  obtain ⟨hkt0, xkt0, hchk, hcxk, hdk⟩ :=
    (isKindlmannSolFrom_def a r tub (hv tub) (xv tub) hk xk).mp hkind
  have hh_l : EqOn h hv (Icc 0 tub) := fun t ht ↦ by simp [h, ht.2]
  have hx_l : EqOn x xv (Icc 0 tub) := fun t ht ↦ by simp [x, ht.2]
  have hh_r : EqOn h hk (Ici tub) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hgt
    · simp [h, hkt0]
    · simp [h, not_le.mpr hgt]
  have hx_r : EqOn x xk (Ici tub) := fun t ht ↦ by
    rcases eq_or_lt_of_le ht with rfl | hgt
    · simp [x, xkt0]
    · simp [x, not_le.mpr hgt]
  have hunion : Icc 0 tub ∪ Ici tub = Ici 0 := Icc_union_Ici_eq_Ici htub.le
  have hch : ContinuousOn h (Ici 0) := by
    rw [← hunion]
    exact ((hchv.mono (Icc_subset_Ico_right hT)).congr hh_l).union_of_isClosed
      (hchk.congr hh_r) isClosed_Icc isClosed_Ici
  have hcx : ContinuousOn x (Ici 0) := by
    rw [← hunion]
    exact ((hcxv.mono (Icc_subset_Ico_right hT)).congr hx_l).union_of_isClosed
      (hcxk.congr hx_r) isClosed_Icc isClosed_Ici
  exact ⟨(isAdaptiveSol_def a r kmax kmin d x0 tub h x).mpr
    ⟨htub, by simp [h, htub.le, hh0], by simp [x, htub.le, hx0_eq], hch, hcx,
      fun t ht ↦ by
        obtain ⟨dhv, dxv⟩ := hdv t ⟨ht.1, lt_of_le_of_lt ht.2 hT⟩
        exact ⟨by simpa [hx_l ht] using (dhv.mono Icc_subset_Ici_self).congr hh_l (hh_l ht),
          by simpa [hh_l ht, hx_l ht] using (dxv.mono Icc_subset_Ici_self).congr hx_l (hx_l ht)⟩,
      fun t ht ↦ by
        obtain ⟨dhk, dxk⟩ := hdk t ht
        exact ⟨by simpa [hx_r ht] using dhk.congr hh_r (hh_r ht),
          by simpa [hh_r ht, hx_r ht] using dxk.congr hx_r (hx_r ht)⟩⟩,
    hh_l, hx_l, hh_r, hx_r⟩

private lemma adaptiveSol_toIsVNLMSol {a r kmax kmin d x0 tub : ℝ} {h x : ℝ → ℝ}
    (hadapt : IsAdaptiveSol a r kmax kmin d x0 tub h x) :
    IsVNLMSol a r kmax kmin d x0 h x tub := by
  obtain ⟨htub, hh0, hx0_eq, hch, hcx, hdv, _⟩ :=
    (isAdaptiveSol_def a r kmax kmin d x0 tub h x).mp hadapt
  refine (isVNLMSol_def a r kmax kmin d x0 h x tub).mpr
    ⟨htub, hh0, hx0_eq, hch.mono Ico_subset_Ici_self, hcx.mono Ico_subset_Ici_self, fun t ht ↦ ?_⟩
  have hnhds : Icc 0 tub ∈ nhdsWithin t (Ici 0) :=
    mem_nhdsWithin.mpr ⟨Iio tub, isOpen_Iio, ht.2, fun _ hu ↦ ⟨hu.2, hu.1.le⟩⟩
  obtain ⟨dh, dx⟩ := hdv t (Ico_subset_Icc_self ht)
  exact ⟨dh.mono_of_mem_nhdsWithin hnhds, dx.mono_of_mem_nhdsWithin hnhds⟩

private lemma adaptiveSol_toIsKindlmannSolFrom {a r kmax kmin d x0 tub : ℝ} {h x : ℝ → ℝ}
    (hadapt : IsAdaptiveSol a r kmax kmin d x0 tub h x) :
    IsKindlmannSolFrom a r tub (h tub) (x tub) h x := by
  obtain ⟨htub, _, _, hch, hcx, _, hdk⟩ := (isAdaptiveSol_def a r kmax kmin d x0 tub h x).mp hadapt
  exact (isKindlmannSolFrom_def a r tub (h tub) (x tub) h x).mpr
    ⟨rfl, rfl, hch.mono (Ici_subset_Ici.mpr htub.le), hcx.mono (Ici_subset_Ici.mpr htub.le), hdk⟩

private lemma prod_abs_le_of_norm_le {u : ℝ × ℝ} {M : ℝ} (hu : ‖u‖ ≤ M) :
    |u.1| ≤ M ∧ |u.2| ≤ M := by
  rw [Prod.norm_def, Real.norm_eq_abs] at hu
  exact ⟨le_trans (le_max_left _ _) hu, le_trans (le_max_right _ _) hu⟩

private lemma vnlmRhs_uniform_bounds (a r kmax kmin d tub M : ℝ)
    (hkmin : 0 < kmin) (hk : kmin ≤ kmax) (htub : 0 ≤ tub) (hM : 0 ≤ M) :
    ∃ Cp L₁ : ℝ, 0 ≤ Cp ∧ 0 < L₁ ∧
      ∀ a' r' kmax' kmin' d' δ t : ℝ, ∀ u u' : ℝ × ℝ,
        kmin' ≤ kmax' → 0 ≤ δ → δ ≤ kmin / 2 → δ ≤ 1 →
        |a' - a| ≤ δ → |r' - r| ≤ δ → |kmax' - kmax| ≤ δ →
        |kmin' - kmin| ≤ δ → |d' - d| ≤ δ →
        t ∈ Icc 0 tub → ‖u‖ ≤ M → ‖u'‖ ≤ M →
        ‖vnlmRhs a' r' kmax' kmin' d' t u - vnlmRhs a r kmax kmin d t u‖ ≤ Cp * δ ∧
        ‖vnlmRhs a' r' kmax' kmin' d' t u' - vnlmRhs a' r' kmax' kmin' d' t u‖ ≤ L₁ * ‖u' - u‖ := by
  let Ck : ℝ := 3 + (kmax - kmin) * Real.pi * tub / 2
  let Cp : ℝ := max M (M * (1 + 2 * M / kmin) + (|r| + M) * M ^ 2 * (2 / kmin ^ 2) * Ck)
  let L₁ : ℝ := max (|a| + 1) (M * (1 + 2 * M / kmin) + (|r| + 1 + M) * (1 + 4 * M / kmin)) + 1
  refine ⟨Cp, L₁, le_trans hM (le_max_left _ _), by positivity, fun a' r' kmax' kmin' d' δ t u u'
      hk' hδ _ hδ_1 ha_d hr_d hkmax_d hkmin_d hd_d ht hu hu' ↦ ?_⟩
  obtain ⟨hu1, hu2⟩ := prod_abs_le_of_norm_le hu
  obtain ⟨_, hu'2⟩ := prod_abs_le_of_norm_le hu'
  obtain ⟨hdu1, hdu2⟩ := prod_abs_le_of_norm_le (le_refl ‖u' - u‖)
  have hk'_ge : kmin / 2 ≤ carryingCapacity kmax' kmin' d' t :=
    le_trans (by linarith [neg_le_of_abs_le hkmin_d]) (kmin_le_carryingCapacity hk')
  have hk_ge : kmin ≤ carryingCapacity kmax kmin d t := kmin_le_carryingCapacity hk
  have hk'_pos : 0 < carryingCapacity kmax' kmin' d' t := by linarith
  have hk_pos : 0 < carryingCapacity kmax kmin d t := by linarith
  have ha_b : |a'| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub a' a]
  have hr_b : |r'| ≤ |r| + 1 := by linarith [abs_sub_abs_le_abs_sub r' r]
  have hk_diff : |carryingCapacity kmax' kmin' d' t - carryingCapacity kmax kmin d t| ≤ Ck * δ := by
    rw [carryingCapacity_def, carryingCapacity_def]
    set c' : ℝ := (Real.cos (d' * Real.pi * t) + 1) / 2
    set c : ℝ := (Real.cos (d * Real.pi * t) + 1) / 2
    have hc'_nn : 0 ≤ c' := by dsimp [c']; linarith [Real.neg_one_le_cos (d' * Real.pi * t)]
    have hc'_le : c' ≤ 1 := by dsimp [c']; linarith [Real.cos_le_one (d' * Real.pi * t)]
    have hc_diff : |c' - c| ≤ Real.pi * tub * δ / 2 := by
      have heq : c' - c = (Real.cos (d' * Real.pi * t) - Real.cos (d * Real.pi * t)) / 2 := by
        dsimp [c', c]; ring
      rw [heq, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      have harg : |d' * Real.pi * t - d * Real.pi * t| = |d' - d| * (Real.pi * t) := by
        rw [show d' * Real.pi * t - d * Real.pi * t = (d' - d) * (Real.pi * t) by ring, abs_mul,
          abs_of_nonneg (mul_nonneg Real.pi_pos.le ht.1)]
      have hmul := mul_le_mul hd_d (mul_le_mul_of_nonneg_left ht.2 Real.pi_pos.le)
        (mul_nonneg Real.pi_pos.le ht.1) hδ
      linarith [Real.abs_cos_sub_cos_le (d' * Real.pi * t) (d * Real.pi * t)]
    rw [show ((kmax' - kmin') * c' + kmin') - ((kmax - kmin) * c + kmin) =
      ((kmax' - kmax) - (kmin' - kmin)) * c' + (kmax - kmin) * (c' - c) + (kmin' - kmin) by ring]
    have h1 : |((kmax' - kmax) - (kmin' - kmin)) * c'| ≤ 2 * δ := by
      rw [abs_mul, abs_of_nonneg hc'_nn]
      exact (mul_le_mul (abs_sub _ _) hc'_le hc'_nn (by positivity)).trans (by linarith)
    have h2 : |(kmax - kmin) * (c' - c)| ≤ ((kmax - kmin) * Real.pi * tub / 2) * δ := by
      rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hk)]
      exact (mul_le_mul_of_nonneg_left hc_diff (sub_nonneg.mpr hk)).trans (by ring_nf; rfl)
    have htri := abs_add_le (((kmax' - kmax) - (kmin' - kmin)) * c' + (kmax - kmin) * (c' - c))
      (kmin' - kmin)
    have htri2 := abs_add_le (((kmax' - kmax) - (kmin' - kmin)) * c') ((kmax - kmin) * (c' - c))
    dsimp [Ck]; linarith
  have hinv_diff :
      |(carryingCapacity kmax kmin d t)⁻¹ - (carryingCapacity kmax' kmin' d' t)⁻¹| ≤
        (2 / kmin ^ 2) * (Ck * δ) := by
    rw [show (carryingCapacity kmax kmin d t)⁻¹ - (carryingCapacity kmax' kmin' d' t)⁻¹ =
      (carryingCapacity kmax' kmin' d' t - carryingCapacity kmax kmin d t) /
        (carryingCapacity kmax' kmin' d' t * carryingCapacity kmax kmin d t) by
        field_simp [hk'_pos.ne', hk_pos.ne'],
      abs_div, abs_of_pos (mul_pos hk'_pos hk_pos), div_eq_mul_inv]
    have hprod_ge : kmin ^ 2 / 2 ≤
        carryingCapacity kmax' kmin' d' t * carryingCapacity kmax kmin d t := by nlinarith
    have hinv_le : (carryingCapacity kmax' kmin' d' t * carryingCapacity kmax kmin d t)⁻¹ ≤
        2 / kmin ^ 2 := by
      rw [inv_eq_one_div]
      exact (div_le_div_of_nonneg_left zero_le_one (by positivity) hprod_ge).trans (by ring_nf; rfl)
    exact (mul_le_mul hk_diff hinv_le (inv_nonneg.mpr (mul_pos hk'_pos hk_pos).le)
      (by positivity)).trans (by ring_nf; rfl)
  have hf1 : ∀ w : ℝ, |w| ≤ M → |1 - w / carryingCapacity kmax' kmin' d' t| ≤ 1 + 2 * M / kmin :=
    fun w hw ↦ calc |1 - w / carryingCapacity kmax' kmin' d' t|
        ≤ |1| + |w / carryingCapacity kmax' kmin' d' t| := abs_sub _ _
      _ = 1 + |w| / carryingCapacity kmax' kmin' d' t := by
        rw [abs_one, abs_div, abs_of_pos hk'_pos]
      _ ≤ 1 + M / (kmin / 2) := by gcongr
      _ = 1 + 2 * M / kmin := by ring
  have hf2 : |1 - (u'.2 + u.2) / carryingCapacity kmax' kmin' d' t| ≤ 1 + 4 * M / kmin := by
    calc |1 - (u'.2 + u.2) / carryingCapacity kmax' kmin' d' t|
        ≤ |1| + |(u'.2 + u.2) / carryingCapacity kmax' kmin' d' t| := abs_sub _ _
      _ = 1 + |u'.2 + u.2| / carryingCapacity kmax' kmin' d' t := by
          rw [abs_one, abs_div, abs_of_pos hk'_pos]
      _ ≤ 1 + (M + M) / (kmin / 2) := by gcongr; exact (abs_add_le _ _).trans (add_le_add hu'2 hu2)
      _ = 1 + 4 * M / kmin := by ring
  constructor
  · rw [Prod.norm_def, Real.norm_eq_abs]; simp only [Prod.fst_sub, Prod.snd_sub, vnlmRhs_fst,
    vnlmRhs_snd]
    refine max_le ?_ ?_
    · rw [show a' * u.2 - a * u.2 = (a' - a) * u.2 by ring, abs_mul]
      exact (mul_le_mul ha_d hu2 (abs_nonneg _) hδ).trans
        ((mul_comm δ M).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hδ))
    · rw [show (r' - u.1) * u.2 * (1 - u.2 / carryingCapacity kmax' kmin' d' t) -
          (r - u.1) * u.2 * (1 - u.2 / carryingCapacity kmax kmin d t) =
          (r' - r) * u.2 * (1 - u.2 / carryingCapacity kmax' kmin' d' t) + (r - u.1) * u.2 ^ 2 *
            ((carryingCapacity kmax kmin d t)⁻¹ - (carryingCapacity kmax' kmin' d' t)⁻¹) by
          rw [div_eq_mul_inv, div_eq_mul_inv]; ring]
      have ht1 : |(r' - r) * u.2 * (1 - u.2 / carryingCapacity kmax' kmin' d' t)| ≤
          M * (1 + 2 * M / kmin) * δ := by
        rw [abs_mul, abs_mul]
        exact (mul_le_mul (mul_le_mul hr_d hu2 (abs_nonneg _) hδ) (hf1 u.2 hu2) (abs_nonneg _)
          (by positivity)).trans (le_of_eq (by ring))
      have ht2 : |(r - u.1) * u.2 ^ 2 *
            ((carryingCapacity kmax kmin d t)⁻¹ - (carryingCapacity kmax' kmin' d' t)⁻¹)| ≤
          (|r| + M) * M ^ 2 * (2 / kmin ^ 2) * Ck * δ := by
        rw [abs_mul, abs_mul, abs_pow]
        have h1 : |r - u.1| ≤ |r| + M := (abs_sub _ _).trans (by linarith [hu1])
        have h2 : |u.2| ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu2 2
        exact (mul_le_mul (mul_le_mul h1 h2 (sq_nonneg _) (by positivity))
          hinv_diff (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      have hsum_le :
          M * (1 + 2 * M / kmin) * δ + (|r| + M) * M ^ 2 * (2 / kmin ^ 2) * Ck * δ =
            (M * (1 + 2 * M / kmin) + (|r| + M) * M ^ 2 * (2 / kmin ^ 2) * Ck) * δ := by
        ring
      exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans
        (hsum_le.le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hδ))
  · have hL1_a : |a| + 1 ≤ L₁ := by
      dsimp [L₁]; linarith [le_max_left (|a| + 1)
        (M * (1 + 2 * M / kmin) + (|r| + 1 + M) * (1 + 4 * M / kmin))]
    have hL1_b : M * (1 + 2 * M / kmin) + (|r| + 1 + M) * (1 + 4 * M / kmin) ≤ L₁ := by
      dsimp [L₁]; linarith [le_max_right (|a| + 1)
        (M * (1 + 2 * M / kmin) + (|r| + 1 + M) * (1 + 4 * M / kmin))]
    rw [Prod.norm_def, Real.norm_eq_abs]; simp only [Prod.fst_sub, Prod.snd_sub, vnlmRhs_fst,
      vnlmRhs_snd]
    refine max_le ?_ ?_
    · rw [show a' * u'.2 - a' * u.2 = a' * (u'.2 - u.2) by ring, abs_mul]
      exact (mul_le_mul ha_b hdu2 (abs_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hL1_a (norm_nonneg _))
    · rw [show (r' - u'.1) * u'.2 * (1 - u'.2 / carryingCapacity kmax' kmin' d' t) -
          (r' - u.1) * u.2 * (1 - u.2 / carryingCapacity kmax' kmin' d' t) =
          -(u'.1 - u.1) * u'.2 * (1 - u'.2 / carryingCapacity kmax' kmin' d' t) +
          (r' - u.1) * (u'.2 - u.2) * (1 - (u'.2 +
            u.2) / carryingCapacity kmax' kmin' d' t) by ring]
      have ht1 : |-(u'.1 - u.1) * u'.2 * (1 - u'.2 / carryingCapacity kmax' kmin' d' t)| ≤
          M * (1 + 2 * M / kmin) * ‖u' - u‖ := by
        rw [abs_mul, abs_mul, abs_neg]
        exact (mul_le_mul (mul_le_mul hdu1 hu'2 (abs_nonneg _) (norm_nonneg _)) (hf1 u'.2 hu'2)
          (abs_nonneg _) (by positivity)).trans (le_of_eq (by ring))
      have ht2 : |(r' - u.1) * (u'.2 - u.2) *
            (1 - (u'.2 + u.2) / carryingCapacity kmax' kmin' d' t)| ≤
          (|r| + 1 + M) * (1 + 4 * M / kmin) * ‖u' - u‖ := by
        rw [abs_mul, abs_mul]
        have h1 : |r' - u.1| ≤ |r| + 1 + M := (abs_sub _ _).trans (by linarith [hu1, hr_b])
        exact (mul_le_mul (mul_le_mul h1 hdu2
          (abs_nonneg _) (by positivity)) hf2 (abs_nonneg _)
            (by positivity)).trans (le_of_eq (by ring))
      exact ((abs_add_le _ _).trans (add_le_add ht1 ht2)).trans
        (by nlinarith [mul_le_mul_of_nonneg_right hL1_b (norm_nonneg (u' - u))])

private lemma gronwallBound_mul_delta_eq {δ L C s : ℝ} (hL : L ≠ 0) :
    gronwallBound δ L (C * δ) s = (Real.exp (L * s) + C / L * (Real.exp (L * s) - 1)) * δ := by
  rw [gronwallBound_of_K_ne_0 hL]; ring

private lemma vnlm_perturbed_exists_and_near
    {a r kmax kmin d x0 a' r' kmax' kmin' d' x0' tub T : ℝ}
    {hv xv : ℝ → ℝ} {R Cp L₁ A₁ δ : ℝ}
    (hkmin' : 0 < kmin') (hk' : kmin' ≤ kmax') (htub : 0 < tub) (hT : tub < T)
    (hv_sol : IsVNLMSol a r kmax kmin d x0 hv xv T)
    (hR_bound : ∀ t ∈ Icc 0 tub, ‖(hv t, xv t)‖ ≤ R) (hCp_nn : 0 ≤ Cp) (hL1_pos : 0 < L₁)
    (hlip : ∀ a' r' kmax' kmin' d' δ t : ℝ, ∀ u u' : ℝ × ℝ,
      kmin' ≤ kmax' → 0 ≤ δ → δ ≤ kmin / 2 → δ ≤ 1 → |a' - a| ≤ δ → |r' - r| ≤ δ →
      |kmax' - kmax| ≤ δ → |kmin' - kmin| ≤ δ → |d' - d| ≤ δ → t ∈ Icc 0 tub →
      ‖u‖ ≤ R + 1 → ‖u'‖ ≤ R + 1 →
      ‖vnlmRhs a' r' kmax' kmin' d' t u - vnlmRhs a r kmax kmin d t u‖ ≤ Cp * δ ∧
      ‖vnlmRhs a' r' kmax' kmin' d' t u' - vnlmRhs a' r' kmax' kmin' d' t u‖ ≤ L₁ * ‖u' - u‖)
    (hA1_eq : A₁ = Real.exp (L₁ * tub) + Cp / L₁ * (Real.exp (L₁ * tub) - 1) + 1)
    (hδ : 0 < δ) (hδ_k : δ ≤ kmin / 2) (hδ_1 : δ ≤ 1) (hA1_δ : A₁ * δ ≤ 1 / 2)
    (ha_d : |a' - a| ≤ δ) (hr_d : |r' - r| ≤ δ) (hkmax_d : |kmax' - kmax| ≤ δ)
    (hkmin_d : |kmin' - kmin| ≤ δ) (hd_d : |d' - d| ≤ δ) (hx0_d : |x0' - x0| ≤ δ) :
    ∃ T' > tub, ∃ hv' xv' : ℝ → ℝ, IsVNLMSol a' r' kmax' kmin' d' x0' hv' xv' T' ∧
      (∀ t ∈ Icc 0 tub, ‖(hv' t, xv' t)‖ ≤ R + 1) ∧
      (∀ t ∈ Icc 0 tub, ‖(hv' t - hv t, xv' t - xv t)‖ ≤ A₁ * δ) := by
  have hgron : ∀ T' τ : ℝ, ∀ hv' xv' : ℝ → ℝ,
      0 ≤ τ → τ ≤ tub → τ < T' → IsVNLMSol a' r' kmax' kmin' d' x0' hv' xv' T' →
      (∀ t ∈ Icc 0 τ, ‖(hv' t, xv' t)‖ ≤ R + 1) →
      ∀ t ∈ Icc 0 τ, ‖(hv' t - hv t, xv' t - xv t)‖ ≤ gronwallBound δ L₁ (Cp * δ) t := by
    intro T' τ hv' xv' _ hτ_tub hτ_T' hv'_sol h_in_box t ht
    obtain ⟨_, hh0, hx0_eq, hch, hcx, hdv⟩ := (isVNLMSol_def a r kmax kmin d x0 hv xv T).mp hv_sol
    obtain ⟨_, hh0', hx0'_eq, hch', hcx', hdv'⟩ :=
      (isVNLMSol_def a' r' kmax' kmin' d' x0' hv' xv' T').mp hv'_sol
    let f : ℝ → ℝ × ℝ := fun s ↦ (hv' s - hv s, xv' s - xv s)
    let f' : ℝ → ℝ × ℝ := fun s ↦
      vnlmRhs a' r' kmax' kmin' d' s (hv' s, xv' s) - vnlmRhs a r kmax kmin d s (hv s, xv s)
    have hgb := norm_le_gronwallBound_of_norm_deriv_right_le
      (((hch'.mono (Icc_subset_Ico_right hτ_T')).sub
        (hch.mono (Icc_subset_Ico_right (lt_of_le_of_lt hτ_tub hT)))).prodMk
        ((hcx'.mono (Icc_subset_Ico_right hτ_T')).sub
          (hcx.mono (Icc_subset_Ico_right (lt_of_le_of_lt hτ_tub hT)))))
      (fun s hs ↦ by
        obtain ⟨dh, dx⟩ := hdv s ⟨hs.1, lt_trans (lt_of_lt_of_le hs.2 hτ_tub) hT⟩
        obtain ⟨dh', dx'⟩ := hdv' s ⟨hs.1, lt_trans hs.2 hτ_T'⟩
        have d1 : HasDerivWithinAt (fun z ↦ (hv z, xv z))
            (vnlmRhs a r kmax kmin d s (hv s, xv s)) (Ici s) s := by
          simpa [vnlmRhs_def] using
            (dh.mono (Ici_subset_Ici.mpr hs.1)).prodMk (dx.mono (Ici_subset_Ici.mpr hs.1))
        have d2 : HasDerivWithinAt (fun z ↦ (hv' z, xv' z))
            (vnlmRhs a' r' kmax' kmin' d' s (hv' s, xv' s)) (Ici s) s := by
          simpa [vnlmRhs_def] using
            (dh'.mono (Ici_subset_Ici.mpr hs.1)).prodMk (dx'.mono (Ici_subset_Ici.mpr hs.1))
        exact d2.sub d1)
      (by
        change ‖(hv' 0 - hv 0, xv' 0 - xv 0)‖ ≤ δ
        rw [hh0, hh0', hx0_eq, hx0'_eq, sub_self, Prod.norm_def]
        simp only [Real.norm_eq_abs, abs_zero]
        exact max_le hδ.le hx0_d)
      (fun s hs ↦ by
        have hs_tub : s ∈ Icc 0 tub := ⟨hs.1, le_trans hs.2.le hτ_tub⟩
        have h12 := hlip a' r' kmax' kmin' d' δ s (hv s, xv s) (hv' s, xv' s) hk' hδ.le hδ_k hδ_1
          ha_d hr_d hkmax_d hkmin_d hd_d hs_tub (le_trans (hR_bound s hs_tub) (by linarith))
          (h_in_box s (Ico_subset_Icc_self hs))
        change ‖vnlmRhs a' r' kmax' kmin' d' s (hv' s, xv' s) -
            vnlmRhs a r kmax kmin d s (hv s, xv s)‖ ≤ L₁ * ‖f s‖ + Cp * δ
        rw [show vnlmRhs a' r' kmax' kmin' d' s (hv' s, xv' s) -
            vnlmRhs a r kmax kmin d s (hv s, xv s) =
            (vnlmRhs a' r' kmax' kmin' d' s (hv' s, xv' s) -
              vnlmRhs a' r' kmax' kmin' d' s (hv s, xv s)) +
            (vnlmRhs a' r' kmax' kmin' d' s (hv s, xv s) -
              vnlmRhs a r kmax kmin d s (hv s, xv s)) by abel]
        exact (norm_add_le _ _).trans (add_le_add h12.2 h12.1))
      t ht
    rwa [sub_zero] at hgb
  have hA1_gt1 : 1 < A₁ := by
    have hexp : 1 < Real.exp (L₁ * tub) := Real.one_lt_exp_iff.mpr (mul_pos hL1_pos htub)
    have : 0 ≤ Cp / L₁ * (Real.exp (L₁ * tub) - 1) :=
      mul_nonneg (div_nonneg hCp_nn hL1_pos.le) (sub_nonneg.mpr hexp.le)
    rw [hA1_eq]; linarith
  have hδ_lt_one : δ < 1 := by nlinarith
  have hgb_tub : gronwallBound δ L₁ (Cp * δ) tub = (A₁ - 1) * δ := by
    rw [gronwallBound_mul_delta_eq hL1_pos.ne',
      show Real.exp (L₁ * tub) + Cp / L₁ * (Real.exp (L₁ * tub) - 1) = A₁ - 1 by rw [hA1_eq]; ring]
  have hstay : ∀ T' > 0, ∀ hv' xv' : ℝ → ℝ, IsVNLMSol a' r' kmax' kmin' d' x0' hv' xv' T' →
      ∀ t ∈ Ico 0 T', t ≤ tub → ‖(hv' t, xv' t)‖ < R + 1 := by
    intro T' _ hv' xv' hv'_sol t₁ ht₁ ht₁_tub; by_contra! hM_le
    obtain ⟨_, hh0', hx0'_eq, hch', hcx', _⟩ :=
      (isVNLMSol_def a' r' kmax' kmin' d' x0' hv' xv' T').mp hv'_sol
    have hcont : ContinuousOn (fun s ↦ ‖(hv' s, xv' s)‖) (Icc 0 t₁) :=
      ((hch'.mono (Icc_subset_Ico_right ht₁.2)).prodMk
        (hcx'.mono (Icc_subset_Ico_right ht₁.2))).norm
    let S : Set ℝ := {s ∈ Icc 0 t₁ | R + 1 ≤ ‖(hv' s, xv' s)‖}
    have hS_bdd : BddBelow S := ⟨0, fun s hs ↦ hs.1.1⟩
    let τ : ℝ := sInf S
    have hτ_mem : τ ∈ S := (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici).csInf_mem
      ⟨t₁, ⟨⟨ht₁.1, le_rfl⟩, hM_le⟩⟩ hS_bdd
    have hτ_pos : 0 < τ := lt_of_le_of_ne hτ_mem.1.1 fun h0 ↦ by
      obtain ⟨_, hh0, hx0_eq, _, _, _⟩ := (isVNLMSol_def a r kmax kmin d x0 hv xv T).mp hv_sol
      have hv'_0 : ‖(hv' 0 - hv 0, xv' 0 - xv 0)‖ ≤ δ := by
        simp only [hh0', hh0, hx0'_eq, hx0_eq, sub_self, Prod.norm_def, Real.norm_eq_abs, abs_zero]
        exact max_le hδ.le hx0_d
      have htri : ‖(hv' 0, xv' 0)‖ ≤ ‖(hv 0, xv 0)‖ + ‖(hv' 0 - hv 0, xv' 0 - xv 0)‖ := by
        rw [show (hv' 0, xv' 0) = (hv 0, xv 0) + (hv' 0 - hv 0, xv' 0 - xv 0) by ext <;> simp]
        exact norm_add_le _ _
      linarith [hR_bound 0 ⟨le_rfl, htub.le⟩, h0 ▸ hτ_mem.2]
    have h_before : ∀ s ∈ Ico 0 τ, ‖(hv' s, xv' s)‖ < R + 1 := fun s hs ↦ by
      by_contra! hge
      exact not_lt_of_ge (csInf_le hS_bdd ⟨⟨hs.1, le_trans hs.2.le hτ_mem.1.2⟩, hge⟩) hs.2
    have h_in_box : ∀ s ∈ Icc 0 τ, ‖(hv' s, xv' s)‖ ≤ R + 1 := fun s hs ↦ by
      rcases eq_or_lt_of_le hs.2 with rfl | hlt
      · have : (nhdsWithin τ (Ico 0 τ)).NeBot := right_nhdsWithin_Ico_neBot hτ_pos
        exact le_of_tendsto ((hcont.continuousWithinAt hτ_mem.1).mono
          (Ico_subset_Icc_self.trans (Icc_subset_Icc_right hτ_mem.1.2)))
          (eventually_nhdsWithin_of_forall fun u hu ↦ (h_before u hu).le)
      · exact (h_before s ⟨hs.1, hlt⟩).le
    have hτ_tub : τ ≤ tub := le_trans hτ_mem.1.2 ht₁_tub
    have hgb := hgron T' τ hv' xv' hτ_pos.le hτ_tub (lt_of_le_of_lt hτ_mem.1.2 ht₁.2)
      hv'_sol h_in_box τ ⟨hτ_pos.le, le_rfl⟩
    have hgb_mono := gronwallBound_mono hδ.le (mul_nonneg hCp_nn hδ.le) hL1_pos.le hτ_tub
    have htri : ‖(hv' τ, xv' τ)‖ ≤ ‖(hv τ, xv τ)‖ + ‖(hv' τ - hv τ, xv' τ - xv τ)‖ := by
      rw [show (hv' τ, xv' τ) = (hv τ, xv τ) + (hv' τ - hv τ, xv' τ - xv τ) by ext <;> simp]
      exact norm_add_le _ _
    linarith [hR_bound τ ⟨hτ_pos.le, hτ_tub⟩, hτ_mem.2]
  have hex_vcm : ∃ T' > tub, ∃ hv' xv' : ℝ → ℝ, IsVNLMSol a' r' kmax' kmin' d' x0' hv' xv' T' := by
    rcases vnlm_exists_maximal_or_global a' r' kmax' kmin' d' x0' hkmin' hk' with
      ⟨hv', xv', hglob⟩ | ⟨Tstar', hTstar', hv', xv', hmax', hunb'⟩
    · exact ⟨tub + 1, by linarith, hv', xv', hglob.toIsVNLMSol (by linarith)⟩
    · obtain ⟨hsol', _⟩ := (isMaximalVNLMSol_def a' r' kmax' kmin' d' x0' hv' xv' Tstar').mp hmax'
      have hgt : tub < Tstar' := by
        by_contra! hle
        refine hunb' ⟨R + 1, ?_⟩
        rintro _ ⟨⟨t, ht⟩, rfl⟩
        exact (hstay Tstar' hTstar' hv' xv' hsol' t ht (le_trans ht.2.le hle)).le
      exact ⟨Tstar', hgt, hv', xv', hsol'⟩
  obtain ⟨T', hT', hv', xv', hv'_sol⟩ := hex_vcm
  have h_in_tub : ∀ t ∈ Icc 0 tub, ‖(hv' t, xv' t)‖ ≤ R + 1 := fun t ht ↦
    (hstay T' (lt_trans htub hT') hv' xv' hv'_sol t ⟨ht.1, lt_of_le_of_lt ht.2 hT'⟩ ht.2).le
  have hgb := hgron T' tub hv' xv' htub.le le_rfl hT' hv'_sol h_in_tub
  refine ⟨T', hT', hv', xv', hv'_sol, h_in_tub, fun t ht ↦ ?_⟩
  have hgb_mono := gronwallBound_mono hδ.le (mul_nonneg hCp_nn hδ.le) hL1_pos.le ht.2
  linarith [hgb t ht, hδ]

private lemma kindlmann_gronwall_on_Icc {a r a' r' tub tend M₂ L₂ A₁ δ : ℝ}
    {h x h' x' : ℝ → ℝ} (hM2_pos : 0 ≤ M₂) (hδ : 0 < δ)
    (ha_d : |a' - a| ≤ δ) (hr_d : |r' - r| ≤ δ)
    (hL2_eq : L₂ = max (|a| + 1) (|r| + 1 + 2 * M₂) + 1) (hδ_1 : δ ≤ 1)
    (hch : ContinuousOn h (Ici tub)) (hcx : ContinuousOn x (Ici tub))
    (hch' : ContinuousOn h' (Ici tub)) (hcx' : ContinuousOn x' (Ici tub))
    (hdk : ∀ t ≥ tub, HasDerivWithinAt h (a * x t) (Ici tub) t ∧
      HasDerivWithinAt x ((r - h t) * x t) (Ici tub) t)
    (hdk' : ∀ t ≥ tub, HasDerivWithinAt h' (a' * x' t) (Ici tub) t ∧
      HasDerivWithinAt x' ((r' - h' t) * x' t) (Ici tub) t)
    (hbdd : ∀ t ≥ tub, ‖(h t, x t)‖ ≤ M₂) (hbdd' : ∀ t ≥ tub, ‖(h' t, x' t)‖ ≤ M₂)
    (ht0_diff : ‖(h' tub - h tub, x' tub - x tub)‖ ≤ A₁ * δ) :
    ∀ t ∈ Icc tub tend,
      ‖(h' t - h t, x' t - x t)‖ ≤ gronwallBound (A₁ * δ) L₂ (M₂ * δ) (t - tub) := by
  let g : ℝ → ℝ × ℝ := fun t ↦ (h' t - h t, x' t - x t)
  have hsub : Icc tub tend ⊆ Ici tub := fun _ ht ↦ ht.1
  have ha_b : |a'| ≤ |a| + 1 := by linarith [abs_sub_abs_le_abs_sub a' a]
  have hr_b : |r'| ≤ |r| + 1 := by linarith [abs_sub_abs_le_abs_sub r' r]
  refine norm_le_gronwallBound_of_norm_deriv_right_le
    (((hch'.mono hsub).sub (hch.mono hsub)).prodMk ((hcx'.mono hsub).sub (hcx.mono hsub)))
    (fun t ht ↦ (((hdk' t ht.1).1.mono (Ici_subset_Ici.mpr ht.1)).sub
      ((hdk t ht.1).1.mono (Ici_subset_Ici.mpr ht.1))).prodMk
      (((hdk' t ht.1).2.mono (Ici_subset_Ici.mpr ht.1)).sub
        ((hdk t ht.1).2.mono (Ici_subset_Ici.mpr ht.1))))
    ht0_diff (fun t ht ↦ ?_)
  obtain ⟨hh_M, hx_M⟩ := prod_abs_le_of_norm_le (hbdd t ht.1)
  obtain ⟨_, hx'_M⟩ := prod_abs_le_of_norm_le (hbdd' t ht.1)
  obtain ⟨hdg1, hdg2⟩ := prod_abs_le_of_norm_le (le_refl ‖g t‖)
  have hL2_ge1 : |a| + 1 ≤ L₂ := by rw [hL2_eq]; linarith [le_max_left (|a| + 1) (|r| + 1 + 2 * M₂)]
  have hL2_ge2 : |r| + 1 + 2 * M₂ ≤ L₂ := by
    rw [hL2_eq]; linarith [le_max_right (|a| + 1) (|r| + 1 + 2 * M₂)]
  rw [Prod.norm_def, Real.norm_eq_abs]; refine max_le ?_ ?_
  · rw [show a' * x' t - a * x t = a' * (x' t - x t) + (a' - a) * x t by ring]
    have ht1 : |a' * (x' t - x t)| ≤ L₂ * ‖g t‖ := by
      rw [abs_mul]; exact (mul_le_mul ha_b hdg2 (abs_nonneg _) (by positivity)).trans
        (mul_le_mul_of_nonneg_right hL2_ge1 (norm_nonneg _))
    have ht2 : |(a' - a) * x t| ≤ M₂ * δ := by
      rw [abs_mul]; exact (mul_le_mul ha_d hx_M (abs_nonneg _) hδ.le).trans (mul_comm δ M₂).le
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)
  · rw [show (r' - h' t) * x' t - (r - h t) * x t =
        (-(h' t - h t) * x' t + (r' - h t) * (x' t - x t)) + (r' - r) * x t by ring]
    have ht1 : |-(h' t - h t) * x' t + (r' - h t) * (x' t - x t)| ≤ L₂ * ‖g t‖ := by
      have ha1 : |-(h' t - h t) * x' t| ≤ M₂ * ‖g t‖ := by
        rw [abs_mul, abs_neg]; exact (mul_le_mul hdg1 hx'_M (abs_nonneg _) (norm_nonneg _)).trans
          (mul_comm _ _).le
      have ha2 : |(r' - h t) * (x' t - x t)| ≤ (|r| + 1 + M₂) * ‖g t‖ := by
        rw [abs_mul]; exact mul_le_mul (le_trans (abs_sub _ _) (by linarith)) hdg2
          (abs_nonneg _) (by positivity)
      exact ((abs_add_le _ _).trans (add_le_add ha1 ha2)).trans
        (by linarith [mul_le_mul_of_nonneg_right hL2_ge2 (norm_nonneg (g t))])
    have ht2 : |(r' - r) * x t| ≤ M₂ * δ := by
      rw [abs_mul]; exact (mul_le_mul hr_d hx_M (abs_nonneg _) hδ.le).trans (mul_comm δ M₂).le
    exact (abs_add_le _ _).trans (add_le_add ht1 ht2)

private lemma kindlmann_perturbed_uniform_bound
    {a r M Bh₂ Bx₂ M₂ tub δ aa rr hh0 xx0 : ℝ} {hh xx : ℝ → ℝ}
    (ha : 0 < a) (hδ_a : δ ≤ a / 2) (hδ_1 : δ ≤ 1)
    (hBh2_eq : Bh₂ = M + Real.sqrt ((|r| + 1 + M) ^ 2 + 2 * (a + 1) * M) + (|r| + 1 + M))
    (hBx2_eq : Bx₂ = M + (|r| + 1 + M) ^ 2 / a) (hM2_eq : M₂ = max Bh₂ Bx₂)
    (hxx0_pos : 0 < xx0) (haa_d : |aa - a| ≤ δ) (hrr_d : |rr - r| ≤ δ)
    (h0_M : ‖(hh0, xx0)‖ ≤ M)
    (hkb : ∀ t ≥ tub, 0 < xx t ∧ hh0 ≤ hh t ∧
      hh t ≤ hh0 + Real.sqrt ((rr - hh0) ^ 2 + 2 * aa * xx0) + (rr - hh0) ∧
      xx t ≤ xx0 + (rr - hh0) ^ 2 / (2 * aa)) :
    ∀ t ≥ tub, ‖(hh t, xx t)‖ ≤ M₂ := by
  intro t ht
  obtain ⟨hxx_pos, hhh_ge, hhh_le, hxx_le⟩ := hkb t ht
  obtain ⟨hh0_M, hxx0_M⟩ := prod_abs_le_of_norm_le h0_M
  have haa_ge : a / 2 ≤ aa := by linarith [neg_le_of_abs_le haa_d]
  have haa_le : aa ≤ a + 1 := by linarith [le_abs_self (aa - a)]
  have hdiff_abs : |rr - hh0| ≤ |r| + 1 + M :=
    le_trans (abs_sub _ _) (by linarith [abs_sub_abs_le_abs_sub rr r])
  have hdiff_sq : (rr - hh0) ^ 2 ≤ (|r| + 1 + M) ^ 2 := by
    rw [← sq_abs (rr - hh0)]; exact pow_le_pow_left₀ (abs_nonneg _) hdiff_abs 2
  have hsqrt_le : Real.sqrt ((rr - hh0) ^ 2 + 2 * aa * xx0) ≤
      Real.sqrt ((|r| + 1 + M) ^ 2 + 2 * (a + 1) * M) := Real.sqrt_le_sqrt (by
    linarith [mul_le_mul (show 2 * aa ≤ 2 * (a + 1) by linarith)
      (le_trans (le_abs_self _) hxx0_M) hxx0_pos.le (by linarith)])
  have hdiv_le : (rr - hh0) ^ 2 / (2 * aa) ≤ (|r| + 1 + M) ^ 2 / a :=
    div_le_div₀ (sq_nonneg _) hdiff_sq ha (by linarith)
  have hhh_abs : |hh t| ≤ Bh₂ := by
    rw [hBh2_eq, abs_le]
    have h1 := neg_le_of_abs_le hh0_M
    have h2 := le_trans (le_abs_self _) hh0_M
    have h3 := le_trans (le_abs_self _) hdiff_abs
    have hsq_nn : 0 ≤ Real.sqrt ((|r| + 1 + M) ^ 2 + 2 * (a + 1) * M) := Real.sqrt_nonneg _
    constructor <;> linarith [abs_nonneg (rr - hh0)]
  have hxx_abs : |xx t| ≤ Bx₂ := by
    rw [hBx2_eq, abs_of_pos hxx_pos]; linarith [le_trans (le_abs_self _) hxx0_M]
  rw [hM2_eq, Prod.norm_def, Real.norm_eq_abs]
  exact max_le (le_trans hhh_abs (le_max_left _ _)) (le_trans hxx_abs (le_max_right _ _))

/-- Full Section 3 Well-Posedness Theorem (`sn-article.tex:658-673`) for the adaptive switched
behavior model (`model:part1`–`model:part2`): given existence of a VCM solution past
$t_{\mathrm{ub}}$, the switched system admits a unique global positive bounded adaptive solution
$(h, x)$ on $[0, \infty)$ depending continuously on initial data and all parameters on
$[0, t_{\mathrm{end}}]$ for every $t_{\mathrm{end}} \ge t_{\mathrm{ub}}$ (valid for arbitrary
$r \in \mathbb{R}$). -/
theorem adaptive_model_well_posed (a r kmax kmin d x0 tub : ℝ)
    (ha : 0 < a) (hkmin : 0 < kmin) (hk : kmin ≤ kmax)
    (hx0 : 0 < x0) (htub : 0 < tub)
    (hvcm : ∃ T > tub, ∃ hv xv : ℝ → ℝ, IsVNLMSol a r kmax kmin d x0 hv xv T) :
    (∃ h x : ℝ → ℝ,
      IsAdaptiveSol a r kmax kmin d x0 tub h x ∧
      (∀ t ≥ 0, 0 < x t ∧ 0 ≤ h t) ∧
      (∃ Bx Bh : ℝ, ∀ t ≥ 0, |x t| ≤ Bx ∧ |h t| ≤ Bh) ∧
      (∀ tend ≥ tub, ∀ ε > 0, ∃ δ > 0,
        ∀ a' r' kmax' kmin' d' x0' : ℝ,
          0 < a' → 0 < kmin' → kmin' ≤ kmax' → 0 < x0' →
          |a' - a| < δ → |r' - r| < δ → |kmax' - kmax| < δ →
          |kmin' - kmin| < δ → |d' - d| < δ → |x0' - x0| < δ →
          ∃ h' x' : ℝ → ℝ, IsAdaptiveSol a' r' kmax' kmin' d' x0' tub h' x' ∧
            ∀ t ∈ Icc 0 tend, |h' t - h t| < ε ∧ |x' t - x t| < ε)) ∧
    (∀ h₁ x₁ h₂ x₂ : ℝ → ℝ,
      IsAdaptiveSol a r kmax kmin d x0 tub h₁ x₁ →
      IsAdaptiveSol a r kmax kmin d x0 tub h₂ x₂ →
      ∀ t ≥ 0, h₁ t = h₂ t ∧ x₁ t = x₂ t) := by
  obtain ⟨T, hT, hv, xv, hv_sol⟩ := hvcm
  have hv_nonneg := vnlm_nonneg_of_pos_init ha.le hkmin hk hx0 hv_sol
  have hv_pos := (vnlm_pos_of_pos_init ha.le hkmin hk hx0 hv_sol).1
  have hxv_tub_pos : 0 < xv tub := hv_pos tub ⟨htub.le, hT⟩
  have hhv_tub_nn : 0 ≤ hv tub := (hv_nonneg tub ⟨htub.le, hT⟩).1
  let hk_fn : ℝ → ℝ := fun t ↦ hv tub + kindlmannClassicalH a (r - hv tub) (xv tub) (t - tub)
  let xk_fn : ℝ → ℝ := fun t ↦ kindlmannClassicalX a (r - hv tub) (xv tub) (t - tub)
  obtain ⟨hk_sol, hk_bounds, hk_uniq⟩ :=
    kindlmannSolFrom_exists_unique_bounded (a := a) (r := r) (t0 := tub) (h0 := hv tub)
      (x0 := xv tub) ha hxv_tub_pos
  obtain ⟨hadapt, hh_left, hx_left, hh_right, hx_right⟩ :=
    adaptiveSol_of_vnlm_kindlmann (hk := hk_fn) (xk := xk_fn) htub hT hv_sol hk_sol
  let h : ℝ → ℝ := fun t ↦ if t ≤ tub then hv t else hk_fn t
  let x : ℝ → ℝ := fun t ↦ if t ≤ tub then xv t else xk_fn t
  change IsAdaptiveSol a r kmax kmin d x0 tub h x at hadapt
  change EqOn h hv (Icc 0 tub) at hh_left; change EqOn x xv (Icc 0 tub) at hx_left
  change EqOn h hk_fn (Ici tub) at hh_right; change EqOn x xk_fn (Ici tub) at hx_right
  have hpos_all : ∀ t ≥ 0, 0 < x t ∧ 0 ≤ h t := fun t ht ↦ by
    rcases le_or_gt t tub with hle | hgt
    · rw [hh_left ⟨ht, hle⟩, hx_left ⟨ht, hle⟩]
      exact ⟨hv_pos t ⟨ht, lt_of_le_of_lt hle hT⟩, (hv_nonneg t ⟨ht, lt_of_le_of_lt hle hT⟩).1⟩
    · rw [hh_right hgt.le, hx_right hgt.le]
      exact ⟨(hk_bounds t hgt.le).1, le_trans hhv_tub_nn (hk_bounds t hgt.le).2.1⟩
  obtain ⟨_, _, _, hchv, hcxv, _⟩ := (isVNLMSol_def a r kmax kmin d x0 hv xv T).mp hv_sol
  obtain ⟨R₀, hR₀⟩ := (isCompact_Icc.image_of_continuousOn
    ((hchv.mono (Icc_subset_Ico_right hT)).prodMk
      (hcxv.mono (Icc_subset_Ico_right hT)))).isBounded.exists_norm_le
  let R : ℝ := max R₀ 0
  have hR_bound : ∀ t ∈ Icc 0 tub, ‖(hv t, xv t)‖ ≤ R := fun t ht ↦
    (hR₀ (hv t, xv t) ⟨t, ht, rfl⟩).trans (le_max_left _ _)
  have hbdd_all : ∃ Bx Bh : ℝ, ∀ t ≥ 0, |x t| ≤ Bx ∧ |h t| ≤ Bh := by
    refine ⟨max R (xv tub + (r - hv tub) ^ 2 / (2 * a)),
      max R (hv tub + Real.sqrt ((r - hv tub) ^ 2 + 2 * a * xv tub) + (r - hv tub)), fun t ht ↦ ?_⟩
    rcases le_or_gt t tub with hle | hgt
    · rw [hh_left ⟨ht, hle⟩, hx_left ⟨ht, hle⟩]
      obtain ⟨h1, h2⟩ := prod_abs_le_of_norm_le (hR_bound t ⟨ht, hle⟩)
      exact ⟨le_trans h2 (le_max_left _ _), le_trans h1 (le_max_left _ _)⟩
    · rw [hh_right hgt.le, hx_right hgt.le]
      have hb := hk_bounds t hgt.le
      rw [abs_of_nonneg hb.1.le, abs_of_nonneg (le_trans hhv_tub_nn hb.2.1)]
      exact ⟨le_trans hb.2.2.2 (le_max_right _ _), le_trans hb.2.2.1 (le_max_right _ _)⟩
  have huniq : ∀ h₁ x₁ h₂ x₂ : ℝ → ℝ, IsAdaptiveSol a r kmax kmin d x0 tub h₁ x₁ →
      IsAdaptiveSol a r kmax kmin d x0 tub h₂ x₂ → ∀ t ≥ 0, h₁ t = h₂ t ∧ x₁ t = x₂ t := by
    have huniq_ref : ∀ h₁ x₁ : ℝ → ℝ, IsAdaptiveSol a r kmax kmin d x0 tub h₁ x₁ →
        ∀ t ≥ 0, h₁ t = h t ∧ x₁ t = x t := by
      intro h₁ x₁ had₁
      have huniq_v := (vnlm_local_existence_unique a r kmax kmin d x0 hkmin hk).2 tub
        h₁ x₁ hv xv (adaptiveSol_toIsVNLMSol had₁) (hv_sol.mono htub hT.le)
      obtain ⟨_, _, _, hch₁, hcx₁, _, _⟩ := (isAdaptiveSol_def a r kmax kmin d x0 tub h₁ x₁).mp had₁
      have : (nhdsWithin tub (Ico 0 tub)).NeBot := right_nhdsWithin_Ico_neBot htub
      have hh₁_tub : h₁ tub = hv tub := tendsto_nhds_unique_of_eventuallyEq
        ((hch₁ tub htub.le).mono Ico_subset_Ici_self)
        ((hchv tub ⟨htub.le, hT⟩).mono (Ico_subset_Ico_right hT.le))
        (eventually_nhdsWithin_of_forall fun u hu ↦ huniq_v.1 hu)
      have hx₁_tub : x₁ tub = xv tub := tendsto_nhds_unique_of_eventuallyEq
        ((hcx₁ tub htub.le).mono Ico_subset_Ici_self)
        ((hcxv tub ⟨htub.le, hT⟩).mono (Ico_subset_Ico_right hT.le))
        (eventually_nhdsWithin_of_forall fun u hu ↦ huniq_v.2 hu)
      have hkind₁ : IsKindlmannSolFrom a r tub (hv tub) (xv tub) h₁ x₁ := by
        have hk0 := adaptiveSol_toIsKindlmannSolFrom had₁; rwa [hh₁_tub, hx₁_tub] at hk0
      intro t ht
      rcases lt_or_ge t tub with hlt | hge
      · rw [hh_left ⟨ht, hlt.le⟩, hx_left ⟨ht, hlt.le⟩]
        exact ⟨huniq_v.1 ⟨ht, hlt⟩, huniq_v.2 ⟨ht, hlt⟩⟩
      · rw [hh_right hge, hx_right hge]; exact hk_uniq h₁ x₁ hkind₁ t hge
    intro h₁ x₁ h₂ x₂ had₁ had₂ t ht
    exact ⟨(huniq_ref h₁ x₁ had₁ t ht).1.trans (huniq_ref h₂ x₂ had₂ t ht).1.symm,
      (huniq_ref h₁ x₁ had₁ t ht).2.trans (huniq_ref h₂ x₂ had₂ t ht).2.symm⟩
  refine ⟨⟨h, x, hadapt, hpos_all, hbdd_all, fun tend htend ε hε ↦ ?_⟩, huniq⟩
  let M : ℝ := R + 1
  have hM_pos : 0 ≤ M := by linarith [le_max_right R₀ 0]
  obtain ⟨Cp, L₁, hCp_nn, hL1_pos, hlip⟩ :=
    vnlmRhs_uniform_bounds a r kmax kmin d tub M hkmin hk htub.le hM_pos
  let A₁ : ℝ := Real.exp (L₁ * tub) + Cp / L₁ * (Real.exp (L₁ * tub) - 1) + 1
  have hA1_pos : 0 < A₁ := by
    have hexp : 1 < Real.exp (L₁ * tub) := Real.one_lt_exp_iff.mpr (mul_pos hL1_pos htub)
    have : 0 ≤ Cp / L₁ * (Real.exp (L₁ * tub) - 1) :=
      mul_nonneg (div_nonneg hCp_nn hL1_pos.le) (sub_nonneg.mpr hexp.le)
    dsimp [A₁]; linarith
  let Bh₂ : ℝ := M + Real.sqrt ((|r| + 1 + M) ^ 2 + 2 * (a + 1) * M) + (|r| + 1 + M)
  let Bx₂ : ℝ := M + (|r| + 1 + M) ^ 2 / a
  let M₂ : ℝ := max Bh₂ Bx₂
  have hM2_pos : 0 ≤ M₂ := le_trans (by positivity) (le_max_left _ _)
  let L₂ : ℝ := max (|a| + 1) (|r| + 1 + 2 * M₂) + 1
  have hL2_pos : 0 < L₂ := by
    have : 0 ≤ max (|a| + 1) (|r| + 1 + 2 * M₂) := le_max_of_le_left (by positivity)
    linarith
  let B : ℝ :=
    A₁ * Real.exp (L₂ * (tend - tub)) + M₂ / L₂ * (Real.exp (L₂ * (tend - tub)) - 1) + 1
  have hexp2_ge : 1 ≤ Real.exp (L₂ * (tend - tub)) :=
    Real.one_le_exp (mul_nonneg hL2_pos.le (sub_nonneg.mpr htend))
  have hB_gt_A1 : A₁ < B := by
    have h1 : A₁ ≤ A₁ * Real.exp (L₂ * (tend - tub)) := le_mul_of_one_le_right hA1_pos.le hexp2_ge
    have h2 : 0 ≤ M₂ / L₂ * (Real.exp (L₂ * (tend - tub)) - 1) :=
      mul_nonneg (div_nonneg hM2_pos hL2_pos.le) (sub_nonneg.mpr hexp2_ge)
    dsimp [B]; linarith
  have hB_pos : 0 < B := lt_trans hA1_pos hB_gt_A1
  let δ : ℝ := min (kmin / 2) (min (a / 2) (min (1 / 2) (min (1 / (2 * A₁)) (ε / (2 * B)))))
  have hδ_pos : 0 < δ := lt_min (by positivity) (lt_min (by positivity) (lt_min (by norm_num)
    (lt_min (by positivity) (by positivity))))
  have hδ_k : δ ≤ kmin / 2 := min_le_left _ _
  have hδ_a : δ ≤ a / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_half : δ ≤ 1 / 2 :=
    le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
  have hδ_1 : δ ≤ 1 := by linarith
  have hA1_δ : A₁ * δ ≤ 1 / 2 := by
    have hle : δ ≤ 1 / (2 * A₁) := le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _)))
    have hcancel : A₁ * (1 / (2 * A₁)) = 1 / 2 := by field_simp [hA1_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hle hA1_pos.le]
  have hB_δ : B * δ ≤ ε / 2 := by
    have hle : δ ≤ ε / (2 * B) := le_trans (min_le_right _ _)
      (le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _)))
    have hcancel : B * (ε / (2 * B)) = ε / 2 := by field_simp [hB_pos.ne']
    nlinarith [mul_le_mul_of_nonneg_left hle hB_pos.le]
  have hB_δ_lt : B * δ < ε := by linarith
  have hA1_δ_lt : A₁ * δ < ε := lt_of_lt_of_le (mul_lt_mul_of_pos_right hB_gt_A1 hδ_pos) hB_δ_lt.le
  refine ⟨δ, hδ_pos, fun a' r' kmax' kmin' d' x0' ha' hkmin' hk' hx0'
    ha_d hr_d hkmax_d hkmin_d hd_d hx0_d ↦ ?_⟩
  obtain ⟨T', hT', hv', xv', hv'_sol, h_in_box, hv'_near⟩ :=
    vnlm_perturbed_exists_and_near hkmin' hk' htub hT hv_sol hR_bound hCp_nn hL1_pos
      hlip rfl hδ_pos hδ_k hδ_1 hA1_δ ha_d.le hr_d.le hkmax_d.le hkmin_d.le hd_d.le hx0_d.le
  have hxv'_tub_pos : 0 < xv' tub :=
    (vnlm_pos_of_pos_init ha'.le hkmin' hk' hx0' hv'_sol).1 tub ⟨htub.le, hT'⟩
  let hk'_fn : ℝ → ℝ := fun t ↦ hv' tub + kindlmannClassicalH a' (r' - hv' tub) (xv' tub) (t - tub)
  let xk'_fn : ℝ → ℝ := fun t ↦ kindlmannClassicalX a' (r' - hv' tub) (xv' tub) (t - tub)
  obtain ⟨hk'_sol, hk'_bounds, _⟩ :=
    kindlmannSolFrom_exists_unique_bounded (a := a') (r := r') (t0 := tub) (h0 := hv' tub)
      (x0 := xv' tub) ha' hxv'_tub_pos
  obtain ⟨hadapt', hh'_left, hx'_left, hh'_right, hx'_right⟩ :=
    adaptiveSol_of_vnlm_kindlmann (hk := hk'_fn) (xk := xk'_fn) htub hT' hv'_sol hk'_sol
  let h' : ℝ → ℝ := fun t ↦ if t ≤ tub then hv' t else hk'_fn t
  let x' : ℝ → ℝ := fun t ↦ if t ≤ tub then xv' t else xk'_fn t
  change IsAdaptiveSol a' r' kmax' kmin' d' x0' tub h' x' at hadapt'
  change EqOn h' hv' (Icc 0 tub) at hh'_left; change EqOn x' xv' (Icc 0 tub) at hx'_left
  change EqOn h' hk'_fn (Ici tub) at hh'_right; change EqOn x' xk'_fn (Ici tub) at hx'_right
  have hbdd_ref : ∀ t ≥ tub, ‖(h t, x t)‖ ≤ M₂ := kindlmann_perturbed_uniform_bound ha
    hδ_a hδ_1 rfl rfl rfl hxv_tub_pos (by rw [sub_self, abs_zero]; exact hδ_pos.le)
    (by rw [sub_self, abs_zero]; exact hδ_pos.le)
    (le_trans (hR_bound tub ⟨htub.le, le_rfl⟩) (by dsimp [M]; linarith))
    fun t ht ↦ by rw [hh_right ht, hx_right ht]; exact hk_bounds t ht
  have hbdd_pert : ∀ t ≥ tub, ‖(h' t, x' t)‖ ≤ M₂ := kindlmann_perturbed_uniform_bound ha
    hδ_a hδ_1 rfl rfl rfl hxv'_tub_pos ha_d.le hr_d.le (h_in_box tub ⟨htub.le, le_rfl⟩)
    fun t ht ↦ by rw [hh'_right ht, hx'_right ht]; exact hk'_bounds t ht
  obtain ⟨_, _, _, hch_all, hcx_all, _, hdk_all⟩ :=
    (isAdaptiveSol_def a r kmax kmin d x0 tub h x).mp hadapt
  obtain ⟨_, _, _, hch'_all, hcx'_all, _, hdk'_all⟩ :=
    (isAdaptiveSol_def a' r' kmax' kmin' d' x0' tub h' x').mp hadapt'
  have hgron2 := kindlmann_gronwall_on_Icc (tend := tend) hM2_pos hδ_pos ha_d.le hr_d.le rfl hδ_1
    (hch_all.mono (Ici_subset_Ici.mpr htub.le)) (hcx_all.mono (Ici_subset_Ici.mpr htub.le))
    (hch'_all.mono (Ici_subset_Ici.mpr htub.le)) (hcx'_all.mono (Ici_subset_Ici.mpr htub.le))
    hdk_all hdk'_all hbdd_ref hbdd_pert (by
      rw [hh'_left ⟨htub.le, le_rfl⟩, hx'_left ⟨htub.le, le_rfl⟩,
        hh_left ⟨htub.le, le_rfl⟩, hx_left ⟨htub.le, le_rfl⟩]
      exact hv'_near tub ⟨htub.le, le_rfl⟩)
  refine ⟨h', x', hadapt', fun t ht ↦ ?_⟩
  have hnorm_lt : ‖(h' t - h t, x' t - x t)‖ < ε := by
    rcases le_or_gt t tub with hle | hgt
    · rw [hh'_left ⟨ht.1, hle⟩, hx'_left ⟨ht.1, hle⟩, hh_left ⟨ht.1, hle⟩, hx_left ⟨ht.1, hle⟩]
      exact lt_of_le_of_lt (hv'_near t ⟨ht.1, hle⟩) hA1_δ_lt
    · have hgb := hgron2 t ⟨hgt.le, ht.2⟩
      have hgb_mono := gronwallBound_mono (mul_nonneg hA1_pos.le hδ_pos.le)
        (mul_nonneg hM2_pos hδ_pos.le) hL2_pos.le (sub_le_sub_right ht.2 tub)
      have heq_mul : gronwallBound (A₁ * δ) L₂ (M₂ * δ) (tend - tub) = (B - 1) * δ := by
        have hC : M₂ * δ = (M₂ / A₁) * (A₁ * δ) := by field_simp [hA1_pos.ne']
        rw [hC, gronwallBound_mul_delta_eq hL2_pos.ne']
        dsimp [B]; field_simp [hA1_pos.ne', hL2_pos.ne']; ring
      linarith
  rw [Prod.norm_def, Real.norm_eq_abs] at hnorm_lt
  exact ⟨lt_of_le_of_lt (le_max_left _ _) hnorm_lt, lt_of_le_of_lt (le_max_right _ _) hnorm_lt⟩

/-- Corollary of `vnlm_blowup_time_lower_bound` and `adaptive_model_well_posed`: for every
switching time $0 < t_{\mathrm{ub}} \le r / (a \max(x_0, k_{\max}))$, the Section 3 adaptive
switched behavior model is globally well-posed on $[0, \infty)$. -/
theorem adaptive_model_well_posed_of_safe_switch (a r kmax kmin d x0 tub : ℝ)
    (ha : 0 < a) (hr : 0 < r) (hkmin : 0 < kmin) (hk : kmin ≤ kmax)
    (hx0 : 0 < x0) (htub : 0 < tub) (htub_le : tub ≤ vnlmSafeLowerBound a r kmax x0) :
    (∃ h x : ℝ → ℝ,
      IsAdaptiveSol a r kmax kmin d x0 tub h x ∧
      (∀ t ≥ 0, 0 < x t ∧ 0 ≤ h t) ∧
      (∃ Bx Bh : ℝ, ∀ t ≥ 0, |x t| ≤ Bx ∧ |h t| ≤ Bh) ∧
      (∀ tend ≥ tub, ∀ ε > 0, ∃ δ > 0,
        ∀ a' r' kmax' kmin' d' x0' : ℝ,
          0 < a' → 0 < kmin' → kmin' ≤ kmax' → 0 < x0' →
          |a' - a| < δ → |r' - r| < δ → |kmax' - kmax| < δ →
          |kmin' - kmin| < δ → |d' - d| < δ → |x0' - x0| < δ →
          ∃ h' x' : ℝ → ℝ, IsAdaptiveSol a' r' kmax' kmin' d' x0' tub h' x' ∧
            ∀ t ∈ Icc 0 tend, |h' t - h t| < ε ∧ |x' t - x t| < ε)) ∧
    (∀ h₁ x₁ h₂ x₂ : ℝ → ℝ,
      IsAdaptiveSol a r kmax kmin d x0 tub h₁ x₁ →
      IsAdaptiveSol a r kmax kmin d x0 tub h₂ x₂ →
      ∀ t ≥ 0, h₁ t = h₂ t ∧ x₁ t = x₂ t) := by
  obtain ⟨_, T, hT_gt, hv, xv, hv_sol⟩ :=
    vnlm_blowup_time_lower_bound a r kmax kmin d x0 ha hr hkmin hk hx0
  exact adaptive_model_well_posed a r kmax kmin d x0 tub ha hkmin hk hx0 htub
    ⟨T, lt_of_le_of_lt htub_le hT_gt, hv, xv, hv_sol⟩

/-- Concrete joint non-vacuity witness showing that
$(a, r, k_{\max}, k_{\min}, d, x_0, t_{\mathrm{ub}}) = (1, 1, 2, 1, 1, 1, 1/4)$ satisfies all
hypotheses of `adaptive_model_well_posed_of_safe_switch` and `adaptive_blowup_lower_bound_false`,
together with an adaptive solution witness and a maximal VNLM counterexample witness for
$(1, 1, 2, 1, 1, 200)$. -/
theorem adaptive_model_nonvacuity :
    (0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧ (1 : ℝ) < 2 ∧ 0 < (1 : ℝ) ∧ 0 < (1 : ℝ) ∧
      0 < (1 / 4 : ℝ) ∧ (1 / 4 : ℝ) ≤ vnlmSafeLowerBound 1 1 2 1) ∧
    (∃ h x : ℝ → ℝ,
      IsAdaptiveSol 1 1 2 1 1 1 (1 / 4) h x ∧
      (∀ t ≥ 0, 0 < x t ∧ 0 ≤ h t) ∧
      (∃ Bx Bh : ℝ, ∀ t ≥ 0, |x t| ≤ Bx ∧ |h t| ≤ Bh)) ∧
    (∃ Tstar > 0, ∃ hm xm : ℝ → ℝ,
      IsMaximalVNLMSol 1 1 2 1 1 200 hm xm Tstar ∧
      Tstar ≤ adaptiveClaimedTStar 1 1 200) := by
  have hsafe : (1 / 4 : ℝ) ≤ vnlmSafeLowerBound 1 1 2 1 := by
    rw [vnlmSafeLowerBound_def]; norm_num
  obtain ⟨⟨h, x, had, hpos, hbdd, _⟩, _⟩ :=
    adaptive_model_well_posed_of_safe_switch 1 1 2 1 1 1 (1 / 4) zero_lt_one zero_lt_one
      zero_lt_one (by norm_num) zero_lt_one (by norm_num) hsafe
  obtain ⟨Tstar, hTstar, hm, xm, hmax, hle⟩ := adaptive_ce_maximal_le_one_fifth
  have hgt_two : 2 < adaptiveClaimedTStar 1 1 200 := by
    rw [adaptiveClaimedTStar_def]
    have hsqrt : 1 < Real.sqrt (1 ^ 2 + 2 * 1 / 200 ^ 2) :=
      (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    linarith
  exact ⟨⟨zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one, zero_lt_one,
      by norm_num, hsafe⟩, ⟨h, x, had, hpos, hbdd⟩, ⟨Tstar, hTstar, hm, xm, hmax, by linarith⟩⟩

end Papers.arxiv_2310_03058
