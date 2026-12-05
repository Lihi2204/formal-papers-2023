module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tiago M. P. de Abreu, Ricardo Miranda
   Martins, "Sharp estimates for the number of limit cycles in discontinuous generalized
   Li\'enard equations", arXiv:2307.09599, https://arxiv.org/abs/2307.09599. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BrouwerDegree.Basic
public import Papers.arxiv_2307_09599.GeneralAveragingFlow
public import Papers.arxiv_2307_09599.GeneralAveragingGronwall

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# General Finite-Dimensional Discontinuous First-Order Averaging Theorem

Proves continuity of the discontinuous first-order averaged function $F_0$ on $\overline{C}$ and
the general finite-dimensional discontinuous first-order averaging theorem (Theorem 3,
`\label{aver-theo-2}`, `main.tex:140-178`) under standard Lean
axioms via crossing-time separation, piecewise Gronwall dependence, a uniform switching-tube
partition error bound, and `TauCeti.brouwerDegree`.

## Main declarations

* `Papers.«arxiv-2307.09599».continuousOn_discontinuousAvgFunc`: continuity of
  `discontinuousAvgFunc h F₁ F₂ T` on $\overline{C}$ under hypotheses `H1` and `H2`.
* `Papers.«arxiv-2307.09599».first_order_averaging_discontinuous_general`: full
  finite-dimensional Theorem 3 (`\label{aver-theo-2}`), establishing $T$-periodic solutions
  $x(\cdot, \varepsilon)$ converging at $t = 0$ to $a$ as $\varepsilon \to 0$.

## Source correspondence

* `main.tex` (`arXiv:2307.09599`):
  - Section 2 (`\eqref{ns-aver-syst}`, `\eqref{ns-averaged-func}`, `\label{aver-theo-2}`,
    `main.tex:140-178`): `continuousOn_discontinuousAvgFunc`,
    `first_order_averaging_discontinuous_general`.

-/

public section

noncomputable section

open Filter MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2307_09599

/-! ### 1. Uniform Switching-Tube Partition, Averaging Error, and Continuity of `F₀` -/

private lemma same_sign_piecewiseSwitchingFn_sub_norm_le {E : Type*} [NormedAddCommGroup E]
    {h : ℝ → E → ℝ} {F₁ F₂ : ℝ → E → E} {s : Set E} {KF : ℝ≥0}
    {Mhx ρ t : ℝ} {y z : E} (hy_s : y ∈ s) (hz_s : z ∈ s)
    (hF_lip : LipschitzOnWith KF (F₁ t) s ∧ LipschitzOnWith KF (F₂ t) s)
    (hy_bd : ‖y - z‖ ≤ ρ) (hh_diff : |h t y - h t z| ≤ Mhx * ρ) (hh_big : Mhx * ρ < |h t z|) :
    ‖piecewiseSwitchingFn h F₁ F₂ t y - piecewiseSwitchingFn h F₁ F₂ t z‖ ≤ (KF : ℝ) * ρ := by
  rcases lt_trichotomy (h t z) 0 with hzn | hz0 | hzp
  · rw [abs_of_neg hzn] at hh_big
    have hyn : h t y < 0 := by linarith [(abs_le.mp hh_diff).2]
    rw [piecewiseSwitchingFn_eq_of_neg hyn, piecewiseSwitchingFn_eq_of_neg hzn, ← dist_eq_norm]
    exact (hF_lip.2.dist_le_mul y hy_s z hz_s).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy_bd) KF.coe_nonneg)
  · rw [hz0, abs_zero] at hh_big; exfalso; linarith [abs_nonneg (h t y - h t z), hh_diff]
  · rw [abs_of_pos hzp] at hh_big
    have hyp : 0 < h t y := by linarith [(abs_le.mp hh_diff).1]
    rw [piecewiseSwitchingFn_eq_of_pos hyp, piecewiseSwitchingFn_eq_of_pos hzp, ← dist_eq_norm]
    exact (hF_lip.1.dist_le_mul y hy_s z hz_s).trans
      (mul_le_mul_of_nonneg_left (by simpa [dist_eq_norm] using hy_bd) KF.coe_nonneg)

private lemma integral_piecewiseSwitchingFn_sub_norm_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {D C B : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    {F₁ F₂ : ℝ → E → E} {r₀ δ₀ c MF Mht Mhx T : ℝ} {KF : ℝ≥0}
    (hT : 0 < T) (hδ₀ : 0 < δ₀) (hc : 0 < c) (hMF : 0 ≤ MF) (hMht : 0 ≤ Mht) (hMhx : 0 ≤ Mhx)
    (hB_sub : B ⊆ D) (hBall_sub : ∀ z ∈ closure C, Metric.closedBall z r₀ ⊆ B)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    (h_trans : ∀ t : ℝ, ∀ x ∈ B, |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)|)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hF_lip : ∀ z ∈ closure C, ∀ t : ℝ, LipschitzOnWith KF (F₁ t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall z r₀)) :
    let N_part : ℕ := Nat.floor (T * (Mht + 1) / δ₀) + 1
    ∀ (t₀ : ℝ) {z : E} {y : ℝ → E} {ρ : ℝ}, z ∈ closure C → 0 < ρ → ρ ≤ r₀ →
      (Mhx + 1) * ρ ≤ δ₀ / 2 → ContinuousOn y (Set.Icc t₀ (t₀ + T)) →
      (∀ t ∈ Set.Icc t₀ (t₀ + T), ‖y t - z‖ ≤ ρ) →
      ‖∫ t in t₀..(t₀ + T),
        (piecewiseSwitchingFn h F₁ F₂ t (y t) - piecewiseSwitchingFn h F₁ F₂ t z)‖ ≤
        (T * (KF : ℝ) + (N_part : ℝ) * (4 * MF * (Mhx + 1) / c)) * ρ := by
  dsimp only; let N_part : ℕ := Nat.floor (T * (Mht + 1) / δ₀) + 1
  have hN_pos : (0 : ℝ) < N_part := by positivity
  let w_part : ℝ := T / N_part; have hw_pos : 0 < w_part := div_pos hT hN_pos
  have hw_Mht : Mht * w_part ≤ δ₀ := by
    have hfl : T * (Mht + 1) / δ₀ < N_part := by
      dsimp only [N_part]; push_cast; exact Nat.lt_floor_add_one _
    have h1 : (Mht + 1) * w_part < δ₀ := by
      dsimp only [w_part]; rw [mul_div_assoc', div_lt_iff₀ hN_pos]; rw [div_lt_iff₀ hδ₀] at hfl
      linarith
    nlinarith
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  intro t₀ z y ρ hz hρ_pos hρ_ball hρ_tube hy_cont hy_bd
  have hz_ball : z ∈ Metric.closedBall z r₀ := Metric.mem_closedBall_self (hρ_pos.le.trans hρ_ball)
  have hz_B : z ∈ B := hBall_sub z hz hz_ball
  have hy_ball : ∀ t ∈ Set.Icc t₀ (t₀ + T), y t ∈ Metric.closedBall z r₀ := fun t ht ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm]; exact (hy_bd t ht).trans hρ_ball
  let g : ℝ → E := fun t ↦ piecewiseSwitchingFn h F₁ F₂ t (y t) - piecewiseSwitchingFn h F₁ F₂ t z
  have hg_int : IntervalIntegrable g volume t₀ (t₀ + T) :=
    (intervalIntegrable_piecewiseSwitchingFn hh_c hF₁_cont hF₂_cont
      (hy_cont.mono (Set.uIcc_of_le (le_add_of_nonneg_right hT.le)).subset) fun s hs ↦
        hB_sub (hBall_sub z hz (hy_ball s (Set.uIcc_of_le
          (le_add_of_nonneg_right hT.le) ▸ hs)))).sub
      (intervalIntegrable_piecewiseSwitchingFn hh_c hF₁_cont hF₂_cont
        (continuousOn_const (c := z)) fun _ _ ↦ hB_sub hz_B)
  let u : ℕ → ℝ := fun k ↦ t₀ + k * w_part
  have hu_mem : ∀ k ≤ N_part, u k ∈ Set.Icc t₀ (t₀ + T) := fun k hk ↦ by
    have h1 : (k : ℝ) * w_part ≤ T := by
      have hkn : (k : ℝ) * w_part ≤ (N_part : ℝ) * w_part :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hw_pos.le
      rwa [show (N_part : ℝ) * w_part = T by dsimp [w_part]; field_simp] at hkn
    exact ⟨by dsimp [u]; nlinarith [show (0 : ℝ) ≤ k by positivity], by dsimp [u]; linarith⟩
  have hu_sum : ∫ t in t₀..(t₀ + T), g t =
      ∑ k ∈ Finset.range N_part, ∫ t in u k..u (k + 1), g t := by
    have h0 : u 0 = t₀ := by simp [u]
    have hN : u N_part = t₀ + T := by dsimp [u, w_part]; rw [mul_div_cancel₀ _ hN_pos.ne']
    rw [← hN, ← h0]
    exact (intervalIntegral.sum_integral_adjacent_intervals fun k hk ↦
      hg_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc (hu_mem k (by omega)))
        (Set.Icc_subset_uIcc (hu_mem (k + 1) (by omega))))).symm
  have hpiece : ∀ k < N_part, ‖∫ t in u k..u (k + 1), g t‖ ≤
      w_part * (KF : ℝ) * ρ + (4 * MF * (Mhx + 1) / c) * ρ := by
    intro k hk; let uk := u k; let vk := u (k + 1)
    have huk_vk : uk ≤ vk := by dsimp only [uk, vk, u]; push_cast; nlinarith
    have hvk_sub : vk - uk = w_part := by dsimp only [uk, vk, u]; push_cast; ring
    have hIcc_sub : Set.Icc uk vk ⊆ Set.Icc t₀ (t₀ + T) :=
      Set.Icc_subset_Icc (hu_mem k (by omega)).1 (hu_mem (k + 1) (by omega)).2
    have hsame_bd : ∀ t ∈ Set.Icc uk vk, (Mhx + 1) * ρ < |h t z| → ‖g t‖ ≤ (KF : ℝ) * ρ := by
      intro t ht hbig
      have hlip_h := switching_lip_closedBall (t₁ := t) (t₂ := t) hMhx hB_sub (hBall_sub z hz)
        hh_diff h_dh_bd hz_ball (hy_ball t (hIcc_sub ht))
      simp only [sub_self, abs_zero, mul_zero, zero_add] at hlip_h
      exact same_sign_piecewiseSwitchingFn_sub_norm_le (hy_ball t (hIcc_sub ht)) hz_ball
        (hF_lip z hz t) (hy_bd t (hIcc_sub ht))
        (hlip_h.trans (mul_le_mul_of_nonneg_left (hy_bd t (hIcc_sub ht)) hMhx))
        (lt_of_le_of_lt (by nlinarith) hbig)
    by_cases hJ : ∃ t ∈ Set.Icc uk vk, |h t z| ≤ (Mhx + 1) * ρ
    · obtain ⟨t_star, ht_star_mem, ht_star_le⟩ := hJ
      let J : Set ℝ := {t ∈ Set.Icc uk vk | |h t z| ≤ (Mhx + 1) * ρ}
      have hJ_ne : J.Nonempty := ⟨t_star, ht_star_mem, ht_star_le⟩
      have hh_z_cont : ContinuousOn (fun t ↦ h t z) (Set.Icc uk vk) := hh_c.comp
        (continuousOn_id.prodMk continuousOn_const) fun t _ ↦ ⟨Set.mem_univ t, hB_sub hz_B⟩
      have hJ_lo : BddBelow J := ⟨uk, fun _ ht ↦ ht.1.1⟩
      have hJ_hi : BddAbove J := ⟨vk, fun _ ht ↦ ht.1.2⟩
      let p := sInf J; let q := sSup J
      have hJ_cl : IsClosed J :=
        (ContinuousOn.abs hh_z_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
      have hp_mem : p ∈ J := hJ_cl.csInf_mem hJ_ne hJ_lo
      have hq_mem : q ∈ J := hJ_cl.csSup_mem hJ_ne hJ_hi
      have hpq : p ≤ q := csInf_le hJ_lo hq_mem
      have hc_ik : ∀ t ∈ Set.Icc uk vk, c ≤ |dh (t, z) (1, 0)| := fun t ht ↦ by
        refine h_trans t z hz_B ?_
        have h1 := switching_lip_closedBall (t₁ := t_star) (t₂ := t) hMhx hB_sub (hBall_sub z hz)
          hh_diff h_dh_bd hz_ball hz_ball
        simp only [sub_self, norm_zero, mul_zero, add_zero] at h1
        have hdist_t : |t - t_star| ≤ w_part := by
          rw [abs_le]; constructor <;> linarith [ht.1, ht.2, ht_star_mem.1, ht_star_mem.2, hvk_sub]
        calc |h t z| ≤ |h t z - h t_star z| + |h t_star z| := by
              simpa [sub_add_cancel] using abs_add_le (h t z - h t_star z) (h t_star z)
          _ ≤ Mht * |t - t_star| + (Mhx + 1) * ρ := add_le_add h1 ht_star_le
          _ ≤ Mht * w_part + δ₀ / 2 := add_le_add (mul_le_mul_of_nonneg_left hdist_t hMht) hρ_tube
          _ ≤ 2 * δ₀ := by linarith [hw_Mht, hδ₀]
      let s_k : ℝ := if 0 < dh (uk, z) (1, 0) then 1 else -1
      have hdh_z_cont : ContinuousOn (fun t ↦ dh (t, z) (1, 0)) (Set.Icc uk vk) :=
        (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : E))).continuous.comp_continuousOn
          (hdh_cont.comp (continuousOn_id.prodMk continuousOn_const) fun t _ ↦
            ⟨Set.mem_univ t, hB_sub hz_B⟩)
      have hs_dh : ∀ t ∈ Set.Icc uk vk, c ≤ s_k * dh (t, z) (1, 0) := by
        have hdh_sgn := constant_sign_on_Icc huk_vk hdh_z_cont fun t ht h0 ↦ by
          have := hc_ik t ht; rw [h0, abs_zero] at this; linarith
        intro t ht; have hct := hc_ik t ht; have hst := hdh_sgn t ht
        dsimp [s_k]; split_ifs with hp
        · rw [decide_eq_true hp] at hst; change 0 < dh (t, z) (1, 0) at hst
          rwa [one_mul, ← abs_of_pos hst]
        · rw [decide_eq_false hp] at hst; change dh (t, z) (1, 0) < 0 at hst
          rw [neg_one_mul]; rwa [← abs_of_neg hst]
      have hmono_z : MonotoneOn (fun t ↦ s_k * h t z - c * t) (Set.Icc uk vk) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc uk vk)
          ((continuousOn_const.mul hh_z_cont).sub (continuousOn_const.mul continuousOn_id))
          (f' := fun t ↦ s_k * dh (t, z) (1, 0) - c) (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rw [interior_Icc] at ht
          have hd := (hh_diff (t, z) ⟨Set.mem_univ t, hB_sub hz_B⟩).comp_hasDerivAt t
            (HasDerivAt.prodMk (hasDerivAt_id t) (hasDerivAt_const t z))
          have hd_sub : HasDerivAt (fun s ↦ s_k * h s z - c * s)
              (s_k * dh (t, z) (1, 0) - c) t := by
            simpa only [Function.comp_def, Function.uncurry_apply_pair, id_eq, mul_one] using
              (hd.const_mul s_k).fun_sub ((hasDerivAt_id t).const_mul c)
          exact hd_sub.hasDerivWithinAt
        · rw [interior_Icc] at ht; linarith [hs_dh t (Set.Ioo_subset_Icc_self ht)]
      have hqp_bd : q - p ≤ 2 * (Mhx + 1) * ρ / c := by
        have hm := hmono_z hp_mem.1 hq_mem.1 hpq
        have hs_abs : |s_k| = 1 := by dsimp [s_k]; split_ifs <;> simp
        have ha1 : s_k * h q z ≤ |h q z| := by
          simpa [abs_mul, hs_abs] using le_abs_self (s_k * h q z)
        have ha2 : -(s_k * h p z) ≤ |h p z| := by
          simpa [abs_neg, abs_mul, hs_abs] using le_abs_self (-(s_k * h p z))
        rw [le_div_iff₀ hc]; linarith [hp_mem.2, hq_mem.2]
      have hg_ik := hg_int.mono_set (Set.uIcc_subset_uIcc
        (Set.Icc_subset_uIcc (hu_mem k (by omega)))
        (Set.Icc_subset_uIcc (hu_mem (k + 1) (by omega))))
      have hsplit : ∫ t in uk..vk, g t =
          (∫ t in uk..p, g t) + (∫ t in p..q, g t) + (∫ t in q..vk, g t) := by
        have h1 := hg_ik.mono_set (Set.uIcc_subset_uIcc
          (Set.Icc_subset_uIcc ⟨le_rfl, huk_vk⟩) (Set.Icc_subset_uIcc hp_mem.1))
        have h2 := hg_ik.mono_set (Set.uIcc_subset_uIcc
          (Set.Icc_subset_uIcc hp_mem.1) (Set.Icc_subset_uIcc hq_mem.1))
        have h3 := hg_ik.mono_set (Set.uIcc_subset_uIcc
          (Set.Icc_subset_uIcc hq_mem.1) (Set.Icc_subset_uIcc ⟨huk_vk, le_rfl⟩))
        rw [intervalIntegral.integral_add_adjacent_intervals h1 h2,
          intervalIntegral.integral_add_adjacent_intervals (h1.trans h2) h3]
      have hbd1 : ‖∫ t in uk..p, g t‖ ≤ (KF : ℝ) * ρ * (p - uk) := by
        have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc uk p → ‖g t‖ ≤ (KF : ℝ) * ρ := by
          filter_upwards [(Set.finite_singleton p).countable.ae_notMem volume] with t hne ht
          rw [Set.uIoc_of_le hp_mem.1.1] at ht
          have ht_ik : t ∈ Set.Icc uk vk := ⟨ht.1.le, ht.2.trans hp_mem.1.2⟩
          exact hsame_bd t ht_ik (by_contra fun hle ↦ absurd (lt_of_le_of_ne ht.2 hne)
            (not_lt.mpr (csInf_le hJ_lo ⟨ht_ik, not_lt.mp hle⟩)))
        simpa only [abs_of_nonneg (sub_nonneg.mpr hp_mem.1.1)] using
          intervalIntegral.norm_integral_le_of_norm_le_const_ae hae
      have hbd2 : ‖∫ t in p..q, g t‖ ≤ (4 * MF * (Mhx + 1) / c) * ρ := by
        have hnorm : ∀ t ∈ Set.uIoc p q, ‖g t‖ ≤ 2 * MF := fun t ht ↦ by
          have ht_ik : t ∈ Set.Icc uk vk := Set.Icc_subset_Icc hp_mem.1.1 hq_mem.1.2
            (Set.uIcc_subset_Icc ⟨le_rfl, hpq⟩ ⟨hpq, le_rfl⟩ (Set.uIoc_subset_uIcc ht))
          have hFy : ‖piecewiseSwitchingFn h F₁ F₂ t (y t)‖ ≤ MF := by
            rw [piecewiseSwitchingFn_apply]; split_ifs
            · exact (hF_bd t (y t) (hBall_sub z hz (hy_ball t (hIcc_sub ht_ik)))).1
            · exact (hF_bd t (y t) (hBall_sub z hz (hy_ball t (hIcc_sub ht_ik)))).2
            · simpa using hMF
          have hFz : ‖piecewiseSwitchingFn h F₁ F₂ t z‖ ≤ MF := by
            rw [piecewiseSwitchingFn_apply]; split_ifs
            · exact (hF_bd t z hz_B).1
            · exact (hF_bd t z hz_B).2
            · simpa using hMF
          exact (norm_sub_le _ _).trans (by linarith)
        calc ‖∫ t in p..q, g t‖ ≤ 2 * MF * |q - p| :=
              intervalIntegral.norm_integral_le_of_norm_le_const hnorm
          _ = 2 * MF * (q - p) := by rw [abs_of_nonneg (sub_nonneg.mpr hpq)]
          _ ≤ 2 * MF * (2 * (Mhx + 1) * ρ / c) := by gcongr
          _ = (4 * MF * (Mhx + 1) / c) * ρ := by ring
      have hbd3 : ‖∫ t in q..vk, g t‖ ≤ (KF : ℝ) * ρ * (vk - q) := by
        have hnorm : ∀ t ∈ Set.uIoc q vk, ‖g t‖ ≤ (KF : ℝ) * ρ := fun t ht ↦ by
          rw [Set.uIoc_of_le hq_mem.1.2] at ht
          have ht_ik : t ∈ Set.Icc uk vk := ⟨hq_mem.1.1.trans ht.1.le, ht.2⟩
          exact hsame_bd t ht_ik (by_contra fun hle ↦
            absurd (le_csSup hJ_hi ⟨ht_ik, not_lt.mp hle⟩) (not_le.mpr ht.1))
        simpa only [abs_of_nonneg (sub_nonneg.mpr hq_mem.1.2)] using
          intervalIntegral.norm_integral_le_of_norm_le_const hnorm
      have hsum_len : (p - uk) + (vk - q) ≤ w_part := by linarith
      rw [hsplit]
      calc ‖(∫ t in uk..p, g t) + (∫ t in p..q, g t) + (∫ t in q..vk, g t)‖
          ≤ ‖∫ t in uk..p, g t‖ + ‖∫ t in p..q, g t‖ + ‖∫ t in q..vk, g t‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
        _ ≤ (KF : ℝ) * ρ * ((p - uk) + (vk - q)) + (4 * MF * (Mhx + 1) / c) * ρ := by
            linarith [hbd1, hbd2, hbd3]
        _ ≤ (KF : ℝ) * ρ * w_part + (4 * MF * (Mhx + 1) / c) * ρ := by gcongr
        _ = w_part * (KF : ℝ) * ρ + (4 * MF * (Mhx + 1) / c) * ρ := by ring
    · push Not at hJ
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
        hsame_bd t (Set.uIcc_of_le huk_vk ▸ Set.uIoc_subset_uIcc ht)
          (hJ t (Set.uIcc_of_le huk_vk ▸ Set.uIoc_subset_uIcc ht))
      rw [abs_of_nonneg (sub_nonneg.mpr huk_vk), hvk_sub] at h1
      have h2 : 0 ≤ (4 * MF * (Mhx + 1) / c) * ρ := by positivity
      linarith
  rw [hu_sum]
  calc ‖∑ k ∈ Finset.range N_part, ∫ t in u k..u (k + 1), g t‖
      ≤ ∑ k ∈ Finset.range N_part, ‖∫ t in u k..u (k + 1), g t‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ Finset.range N_part, (w_part * (KF : ℝ) * ρ + (4 * MF * (Mhx + 1) / c) * ρ) :=
        Finset.sum_le_sum fun k hk ↦ hpiece k (Finset.mem_range.mp hk)
    _ = ((N_part : ℝ) * w_part * (KF : ℝ) + (N_part : ℝ) * (4 * MF * (Mhx + 1) / c)) * ρ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    _ = (T * (KF : ℝ) + (N_part : ℝ) * (4 * MF * (Mhx + 1) / c)) * ρ := by
        rw [show (N_part : ℝ) * w_part = T by dsimp [w_part]; exact mul_div_cancel₀ _ hN_pos.ne']

/-- **Continuity of the discontinuous averaged function**: under hypotheses `H1` and `H2`,
`discontinuousAvgFunc h F₁ F₂ T` is continuous (in fact locally Lipschitz) on $\overline{C}$. -/
theorem continuousOn_discontinuousAvgFunc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {D C : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    {F₁ F₂ : ℝ → E → E} {T : ℝ}
    (hD_open : IsOpen D) (hT : 0 < T) (hC_sub : closure C ⊆ D) (hC_bdd : Bornology.IsBounded C)
    (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (hH1 : ∀ z ∈ closure C, ∀ t : ℝ, h t z = 0 → dh (t, z) (1, 0) ≠ 0)
    (hF₁_per : ∀ t x, F₁ (t + T) x = F₁ t x) (hF₂_per : ∀ t x, F₂ (t + T) x = F₂ t x)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hF₁_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball t₀ r, LipschitzOnWith K (F₁ t) (Metric.ball x₀ r))
    (hF₂_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball t₀ r, LipschitzOnWith K (F₂ t) (Metric.ball x₀ r)) :
    ContinuousOn (discontinuousAvgFunc h F₁ F₂ T) (closure C) := by
  obtain ⟨B, r₀, _, δ₀, c, MF, _, Mht, Mhx, KF, _, hr₀, _, _, hδ₀, hc, hMF, _, hMht, hMhx,
    _, hB_sub, _, hBall_sub, hF_bd, _, h_dh_bd, h_trans, hF_lip, _⟩ :=
    exists_uniform_averaging_bounds hD_open hT one_pos hC_sub hC_bdd hh_per hh_diff hdh_cont hH1
      hF₁_per hF₂_per hF₁_cont hF₂_cont hF₁_lip hF₂_lip
      (R₁ := fun _ _ _ ↦ (0 : E)) (R₂ := fun _ _ _ ↦ (0 : E))
      (fun _ _ _ ↦ rfl) (fun _ _ _ ↦ rfl) continuousOn_const continuousOn_const
      (fun _ _ _ ↦ ⟨1, one_pos, 1, one_pos, 0,
        fun _ _ _ _ ↦ LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩)
      (fun _ _ _ ↦ ⟨1, one_pos, 1, one_pos, 0,
        fun _ _ _ _ ↦ LipschitzOnWith.of_dist_le_mul fun _ _ _ _ ↦ by simp⟩)
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  let N_part : ℕ := Nat.floor (T * (Mht + 1) / δ₀) + 1
  let L_avg : ℝ := (KF : ℝ) + (N_part : ℝ) * (4 * MF * (Mhx + 1) / (T * c))
  have hL_nn : 0 ≤ L_avg := by dsimp [L_avg]; positivity
  let ρ_max : ℝ := min r₀ (δ₀ / (2 * (Mhx + 1)))
  rw [Metric.continuousOn_iff]; intro z hz ε hε
  refine ⟨min ρ_max (ε / (L_avg + 1)), lt_min (lt_min hr₀ (by positivity)) (by positivity),
    fun y _ hdist ↦ ?_⟩
  rcases eq_or_lt_of_le (dist_nonneg (x := y) (y := z)) with h0 | hpos
  · have hyz : y = z := dist_eq_zero.mp h0.symm; simpa [hyz] using hε
  · have hρ_ball : dist y z ≤ r₀ :=
      (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_left _ _))).le
    have hρ_tube : (Mhx + 1) * dist y z ≤ δ₀ / 2 := by
      have h1 : dist y z ≤ δ₀ / (2 * (Mhx + 1)) :=
        (lt_of_lt_of_le hdist ((min_le_left _ _).trans (min_le_right _ _))).le
      rw [le_div_iff₀ (by positivity)] at h1; linarith
    have hbd := integral_piecewiseSwitchingFn_sub_norm_le hT hδ₀ hc hMF hMht hMhx hB_sub hBall_sub
      hh_diff hdh_cont h_dh_bd h_trans hF₁_cont hF₂_cont hF_bd hF_lip 0 hz hpos hρ_ball hρ_tube
      continuousOn_const fun _ _ ↦ by simpa [dist_eq_norm] using le_rfl
    have hy_int := intervalIntegrable_piecewiseSwitchingFn hh_c hF₁_cont hF₂_cont
      (continuousOn_const (s := Set.uIcc (0 : ℝ) T) (c := y))
      fun _ _ ↦ hB_sub (hBall_sub z hz (Metric.mem_closedBall.mpr hρ_ball))
    have hz_int := intervalIntegrable_piecewiseSwitchingFn hh_c hF₁_cont hF₂_cont
      (continuousOn_const (s := Set.uIcc (0 : ℝ) T) (c := z))
      fun _ _ ↦ hB_sub (hBall_sub z hz (Metric.mem_closedBall_self hr₀.le))
    have hsub : discontinuousAvgFunc h F₁ F₂ T y - discontinuousAvgFunc h F₁ F₂ T z =
        (1 / T) • ∫ t in (0 : ℝ)..T,
          (piecewiseSwitchingFn h F₁ F₂ t y - piecewiseSwitchingFn h F₁ F₂ t z) := by
      simp only [discontinuousAvgFunc_apply, ← smul_sub,
        ← intervalIntegral.integral_sub hy_int hz_int]
    rw [dist_eq_norm, hsub, norm_smul, Real.norm_of_nonneg (by positivity)]
    have hbd' : ‖∫ t in (0 : ℝ)..T,
        (piecewiseSwitchingFn h F₁ F₂ t y - piecewiseSwitchingFn h F₁ F₂ t z)‖ ≤
        (T * (KF : ℝ) + (N_part : ℝ) * (4 * MF * (Mhx + 1) / c)) * dist y z := by
      dsimp only [N_part]; simpa [zero_add] using hbd
    have hcalc : (1 / T) * ‖∫ t in (0 : ℝ)..T,
        (piecewiseSwitchingFn h F₁ F₂ t y - piecewiseSwitchingFn h F₁ F₂ t z)‖ ≤
        L_avg * dist y z :=
      (mul_le_mul_of_nonneg_left hbd' (by positivity)).trans_eq (by
        dsimp [L_avg]; field_simp [hT.ne'])
    exact hcalc.trans_lt <|
      calc L_avg * dist y z ≤ (L_avg + 1) * dist y z := by nlinarith
        _ < (L_avg + 1) * (ε / (L_avg + 1)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hdist (min_le_right _ _)) (by positivity)
        _ = ε := mul_div_cancel₀ _ (by positivity)

/-! ### 2. Main Theorem: General Finite-Dimensional Discontinuous Averaging -/

private lemma flowEnd_continuousOn_ball {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {D C B : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {r₀ ε_b εdom δ₀ c MF MR Mht Mhx T t₀ η₀ δ_base : ℝ} {KF KR : ℝ≥0} {a : E}
    (hD_open : IsOpen D) (hT : 0 < T) (hr₀ : 0 < r₀) (hε_b_lt : ε_b < εdom) (hδ₀ : 0 < δ₀)
    (hc : 0 < c) (hMF : 0 ≤ MF) (hMR : 0 ≤ MR) (hMht : 0 ≤ Mht) (hMhx : 0 ≤ Mhx)
    (hη₀_pos : 0 < η₀) (hB_sub : B ⊆ D) (hBall_sub : ∀ z ∈ closure C, Metric.closedBall z r₀ ⊆ B)
    (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    (h_trans : ∀ t : ℝ, ∀ x ∈ B, |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)|)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε_b) ε_b, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    (hF_lip : ∀ z ∈ closure C, ∀ t : ℝ, LipschitzOnWith KF (F₁ t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall z r₀))
    (hR_lip : ∀ ε ∈ Set.Ioo (-ε_b) ε_b, ∀ z ∈ closure C, ∀ t : ℝ,
      LipschitzOnWith KR (R₁ ε t) (Metric.closedBall z r₀) ∧
      LipschitzOnWith KR (R₂ ε t) (Metric.closedBall z r₀))
    (hδ_base_cl : Metric.closedBall a δ_base ⊆ closure C)
    (hδ_base_η₀ : ∀ z ∈ Metric.closedBall a δ_base, η₀ ≤ |h t₀ z|)
    {flowCurve : ℝ → E → ℝ → E} {ε : ℝ} (hε₁ : |ε| < ε_b)
    (hε_t1 : Mhx * (MF + ε_b * MR) * |ε| ≤ c / 8)
    (hε_ball : |ε| * (MF + ε_b * MR) * T ≤ r₀ / 2)
    (hε_η₀ : Mhx * (MF + ε_b * MR) * T * |ε| ≤ η₀ / 2)
    (hflow : ∀ z ∈ closure C, flowCurve ε z t₀ = z ∧
      ContinuousOn (flowCurve ε z) (Set.Icc t₀ (t₀ + T)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T), ‖flowCurve ε z t - z‖ ≤ |ε| * (MF + ε_b * MR) * (t - t₀)) ∧
      (∀ t₁ ∈ Set.Icc t₀ (t₀ + T), ∀ t₂ ∈ Set.Icc t₀ (t₀ + T),
        flowCurve ε z t₂ - flowCurve ε z t₁ =
          ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (flowCurve ε z s)) ∧
      (∀ τ₁ ∈ Set.Icc t₀ (t₀ + T), ∀ τ₂ ∈ Set.Icc t₀ (t₀ + T),
        h τ₁ (flowCurve ε z τ₁) = 0 → h τ₂ (flowCurve ε z τ₂) = 0 → τ₁ < τ₂ →
        (2 * δ₀) / (Mht + Mhx * ε_b * (MF + ε_b * MR) + 1) ≤ τ₂ - τ₁)) :
    ContinuousOn (fun z ↦ flowCurve ε z (t₀ + T)) (Metric.closedBall a δ_base) := by
  let CG : ℝ := MF + ε_b * MR; let min_gap : ℝ := (2 * δ₀) / (Mht + Mhx * ε_b * CG + 1)
  have hε_b_nn : 0 ≤ ε_b := (abs_nonneg ε).trans hε₁.le
  have hCG_nn : 0 ≤ CG := add_nonneg hMF (mul_nonneg hε_b_nn hMR)
  have hgap_pos : 0 < min_gap := by dsimp [min_gap]; positivity
  rw [Metric.continuousOn_iff]; intro z₁ hz₁ ε_tgt hε_tgt
  have hz₁_cl : z₁ ∈ closure C := hδ_base_cl hz₁
  obtain ⟨hx₁_0, hx₁_c, hx₁_bd, hx₁_i, hx₁_sep⟩ := hflow z₁ hz₁_cl
  have ht₀_ne_1 : h t₀ (flowCurve ε z₁ t₀) ≠ 0 := by
    rw [hx₁_0]; exact abs_pos.mp (lt_of_lt_of_le hη₀_pos (hδ_base_η₀ z₁ hz₁))
  have htT_ne_1 : h (t₀ + T) (flowCurve ε z₁ (t₀ + T)) ≠ 0 := by
    have hstep : ‖flowCurve ε z₁ (t₀ + T) - z₁‖ ≤ |ε| * CG * T := by
      simpa [CG, add_sub_cancel_left] using hx₁_bd (t₀ + T) ⟨by linarith, le_rfl⟩
    have hx_ball : flowCurve ε z₁ (t₀ + T) ∈ Metric.closedBall z₁ r₀ := by
      rw [Metric.mem_closedBall, dist_eq_norm]; exact hstep.trans (by linarith)
    have hdiff := switching_lip_closedBall (t₁ := t₀ + T) (t₂ := t₀ + T) hMhx hB_sub
      (hBall_sub z₁ hz₁_cl) hh_diff h_dh_bd (Metric.mem_closedBall_self hr₀.le) hx_ball
    simp only [sub_self, abs_zero, mul_zero, zero_add] at hdiff
    have h1 : |h (t₀ + T) (flowCurve ε z₁ (t₀ + T)) - h t₀ z₁| ≤ η₀ / 2 := by
      rw [← hh_per t₀ z₁]
      exact hdiff.trans ((mul_le_mul_of_nonneg_left hstep hMhx).trans
        (by simpa [CG, mul_assoc, mul_comm, mul_left_comm] using hε_η₀))
    have h3 : |h t₀ z₁| - |h (t₀ + T) (flowCurve ε z₁ (t₀ + T))| ≤
        |h (t₀ + T) (flowCurve ε z₁ (t₀ + T)) - h t₀ z₁| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (h t₀ z₁)
        (h (t₀ + T) (flowCurve ε z₁ (t₀ + T)))
    exact abs_pos.mp (by linarith [hδ_base_η₀ z₁ hz₁])
  obtain ⟨n_g, hn_g⟩ := exists_nat_gt (T / (min_gap / 2))
  have hT_ng : (t₀ + T) - t₀ < (n_g : ℝ) * (min_gap / 2) := by
    rw [add_sub_cancel_left]; exact (div_lt_iff₀ (half_pos hgap_pos)).mp hn_g
  obtain ⟨δ_loc, hδ_loc, L, hL, hgr⟩ := multi_crossing_gronwall hc hMF hMR hMhx hB_sub
    (hBall_sub z₁ hz₁_cl) hh_diff h_dh_bd hF_bd hR_bd hD_open hdh_cont h_trans hF₁_cont hF₂_cont
    hR₁_cont hR₂_cont (hF_lip z₁ hz₁_cl) (fun ε hε t ↦ hR_lip ε hε z₁ hz₁_cl t) hε_b_lt hδ₀
    hgap_pos hε₁ hε_t1 n_g (by linarith) hT_ng hx₁_c
    (fun t ht ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm]
      exact (hx₁_bd t ht).trans ((mul_le_mul_of_nonneg_left (by linarith [ht.2])
        (by positivity)).trans (hε_ball.trans (half_le_self hr₀.le))))
    hx₁_i hx₁_sep ht₀_ne_1 htT_ne_1
  refine ⟨min (r₀ / 2) (min δ_loc (ε_tgt / L)),
    lt_min (half_pos hr₀) (lt_min hδ_loc (div_pos hε_tgt hL)), fun z₂ hz₂ hdz ↦ ?_⟩
  obtain ⟨hx₂_0, hx₂_c, hx₂_bd, hx₂_i, _⟩ := hflow z₂ (hδ_base_cl hz₂)
  have hball_z₂ : ∀ t ∈ Set.Icc t₀ (t₀ + T), flowCurve ε z₂ t ∈ Metric.closedBall z₁ r₀ :=
    fun t ht ↦ by
      rw [Metric.mem_closedBall]
      calc dist (flowCurve ε z₂ t) z₁ ≤ dist (flowCurve ε z₂ t) z₂ + dist z₂ z₁ :=
            dist_triangle _ _ _
        _ ≤ r₀ / 2 + r₀ / 2 := add_le_add (by
              rw [dist_eq_norm]; exact (hx₂_bd t ht).trans ((mul_le_mul_of_nonneg_left
                (by linarith [ht.2]) (by positivity)).trans hε_ball))
            (lt_of_lt_of_le hdz (min_le_left _ _)).le
        _ = r₀ := add_halves r₀
  have hgr_end := hgr hx₂_c hball_z₂ hx₂_i (by
    rw [hx₁_0, hx₂_0]; exact lt_of_lt_of_le hdz ((min_le_right _ _).trans (min_le_left _ _)))
  rw [hx₁_0, hx₂_0] at hgr_end
  exact lt_of_le_of_lt hgr_end <| (mul_lt_mul_of_pos_left
    (lt_of_lt_of_le hdz ((min_le_right _ _).trans (min_le_right _ _))) hL).trans_eq
    (mul_div_cancel₀ _ hL.ne')

private lemma flowEnd_error_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {D C B : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E}
    {r₀ ε_b εdom δ₀ c MF MR Mht Mhx T t₀ : ℝ} {KF : ℝ≥0} {z : E}
    (hT : 0 < T) (hr₀ : 0 < r₀) (hε_b_lt : ε_b < εdom) (hδ₀ : 0 < δ₀) (hc : 0 < c)
    (hMF : 0 ≤ MF) (hMR : 0 ≤ MR) (hMht : 0 ≤ Mht) (hMhx : 0 ≤ Mhx)
    (hB_sub : B ⊆ D) (hBall_sub : ∀ w ∈ closure C, Metric.closedBall w r₀ ⊆ B)
    (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (h_dh_bd : ∀ t : ℝ, ∀ x ∈ B, |dh (t, x) (1, 0)| ≤ Mht ∧
      ∀ v : E, |dh (t, x) (0, v)| ≤ Mhx * ‖v‖)
    (h_trans : ∀ t : ℝ, ∀ x ∈ B, |h t x| ≤ 2 * δ₀ → c ≤ |dh (t, x) (1, 0)|)
    (hF₁_per : ∀ t x, F₁ (t + T) x = F₁ t x) (hF₂_per : ∀ t x, F₂ (t + T) x = F₂ t x)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hF_bd : ∀ t : ℝ, ∀ x ∈ B, ‖F₁ t x‖ ≤ MF ∧ ‖F₂ t x‖ ≤ MF)
    (hR_bd : ∀ ε ∈ Set.Ioo (-ε_b) ε_b, ∀ t : ℝ, ∀ x ∈ B, ‖R₁ ε t x‖ ≤ MR ∧ ‖R₂ ε t x‖ ≤ MR)
    (hF_lip : ∀ w ∈ closure C, ∀ t : ℝ, LipschitzOnWith KF (F₁ t) (Metric.closedBall w r₀) ∧
      LipschitzOnWith KF (F₂ t) (Metric.closedBall w r₀))
    (hz_cl : z ∈ closure C) {x : ℝ → E} {ε : ℝ} (hε_pos : 0 < |ε|) (hε_b' : |ε| < ε_b)
    (hρ_ball : |ε| * (MF + ε_b * MR + 1) * T ≤ r₀)
    (hρ_tube : (Mhx + 1) * (|ε| * (MF + ε_b * MR + 1) * T) ≤ δ₀ / 2)
    (hx_0 : x t₀ = z) (hx_c : ContinuousOn x (Set.Icc t₀ (t₀ + T)))
    (hx_bd : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖x t - z‖ ≤ |ε| * (MF + ε_b * MR) * (t - t₀))
    (hx_i : ∀ t₁ ∈ Set.Icc t₀ (t₀ + T), ∀ t₂ ∈ Set.Icc t₀ (t₀ + T),
      x t₂ - x t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x s)) :
    ‖(1 / (ε * T)) • (x (t₀ + T) - z) - discontinuousAvgFunc h F₁ F₂ T z‖ ≤
      ((T * (KF : ℝ) + ((Nat.floor (T * (Mht + 1) / δ₀) + 1 : ℕ) : ℝ) *
        (4 * MF * (Mhx + 1) / c)) * (MF + ε_b * MR + 1) + MR) * |ε| := by
  let CG : ℝ := MF + ε_b * MR; let ρ : ℝ := |ε| * (CG + 1) * T
  have hCG_nn : 0 ≤ CG := add_nonneg hMF (mul_nonneg ((abs_nonneg ε).trans hε_b'.le) hMR)
  have hρ_pos : 0 < ρ := by dsimp [ρ]; positivity
  have hx_bd_ρ : ∀ t ∈ Set.Icc t₀ (t₀ + T), ‖x t - z‖ ≤ ρ := fun t ht ↦
    (hx_bd t ht).trans (mul_le_mul (mul_le_mul_of_nonneg_left (by change CG ≤ CG + 1; linarith)
      (abs_nonneg _)) (by linarith [ht.2]) (sub_nonneg.mpr ht.1) (by positivity))
  have hfn_bd := integral_piecewiseSwitchingFn_sub_norm_le hT hδ₀ hc hMF hMht hMhx hB_sub hBall_sub
    hh_diff hdh_cont h_dh_bd h_trans hF₁_cont hF₂_cont hF_bd hF_lip t₀ hz_cl hρ_pos hρ_ball
    hρ_tube hx_c hx_bd_ρ
  have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
    fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
  have ht_le : t₀ ≤ t₀ + T := le_add_of_nonneg_right hT.le
  have hx_mem_D : ∀ t ∈ Set.Icc t₀ (t₀ + T), x t ∈ D := fun t ht ↦ hB_sub (hBall_sub z hz_cl
    (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact (hx_bd_ρ t ht).trans hρ_ball)))
  have hF_int := intervalIntegrable_piecewiseSwitchingFn hh_c hF₁_cont hF₂_cont
    (hx_c.mono (Set.uIcc_of_le ht_le).subset) fun t ht ↦ hx_mem_D t (Set.uIcc_of_le ht_le ▸ ht)
  have hR_int := intervalIntegrable_piecewiseSwitchingRem hh_c hR₁_cont hR₂_cont
    (lt_trans hε_b' hε_b_lt) (hx_c.mono (Set.uIcc_of_le ht_le).subset)
    fun t ht ↦ hx_mem_D t (Set.uIcc_of_le ht_le ▸ ht)
  have hend_eq : x (t₀ + T) - z =
      ε • (∫ t in t₀..(t₀ + T), piecewiseSwitchingFn h F₁ F₂ t (x t)) +
      ε ^ 2 • (∫ t in t₀..(t₀ + T), piecewiseSwitchingRem h R₁ R₂ ε t (x t)) := by
    rw [← hx_0, hx_i t₀ ⟨le_rfl, ht_le⟩ (t₀ + T) ⟨ht_le, le_rfl⟩]
    simp_rw [localEffectiveRHS_apply]
    rw [intervalIntegral.integral_add
      (f := fun s ↦ ε • piecewiseSwitchingFn h F₁ F₂ s (x s))
      (g := fun s ↦ ε ^ 2 • piecewiseSwitchingRem h R₁ R₂ ε s (x s))
      (hF_int.smul ε) (hR_int.smul (ε ^ 2)),
      intervalIntegral.integral_smul, intervalIntegral.integral_smul]
  have hF_per_z : Function.Periodic (fun t ↦ piecewiseSwitchingFn h F₁ F₂ t z) T := fun t ↦ by
    simp only [piecewiseSwitchingFn_apply, hh_per, hF₁_per, hF₂_per]
  have hF₀_shift : discontinuousAvgFunc h F₁ F₂ T z =
      (1 / T) • ∫ t in t₀..(t₀ + T), piecewiseSwitchingFn h F₁ F₂ t z := by
    have hs := hF_per_z.intervalIntegral_add_eq 0 t₀
    simp only [zero_add] at hs; simp only [discontinuousAvgFunc_apply, hs]
  have hz_int : IntervalIntegrable (fun t ↦ piecewiseSwitchingFn h F₁ F₂ t z) volume t₀ (t₀ + T) :=
    intervalIntegrable_piecewiseSwitchingFn hh_c hF₁_cont hF₂_cont continuousOn_const
      fun _ _ ↦ hB_sub (hBall_sub z hz_cl (Metric.mem_closedBall_self hr₀.le))
  have hε_ne : ε ≠ 0 := abs_pos.mp hε_pos
  have hsplit : (1 / (ε * T)) • (x (t₀ + T) - z) - discontinuousAvgFunc h F₁ F₂ T z =
      (1 / T) • (∫ t in t₀..(t₀ + T),
        (piecewiseSwitchingFn h F₁ F₂ t (x t) - piecewiseSwitchingFn h F₁ F₂ t z)) +
      (ε / T) • (∫ t in t₀..(t₀ + T), piecewiseSwitchingRem h R₁ R₂ ε t (x t)) := by
    rw [hend_eq, hF₀_shift, smul_add, smul_smul, smul_smul,
      intervalIntegral.integral_sub hF_int hz_int, smul_sub]
    rw [show (1 / (ε * T)) * ε = 1 / T by field_simp [hε_ne, hT.ne'],
      show (1 / (ε * T)) * ε ^ 2 = ε / T by field_simp [hε_ne, hT.ne']]; abel
  have hrem_bd : ‖∫ t in t₀..(t₀ + T), piecewiseSwitchingRem h R₁ R₂ ε t (x t)‖ ≤ T * MR := by
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₀) (b := t₀ + T)
      (f := fun t ↦ piecewiseSwitchingRem h R₁ R₂ ε t (x t)) (C := MR) fun t ht ↦ by
      have ht_cc : t ∈ Set.Icc t₀ (t₀ + T) := Set.uIcc_of_le ht_le ▸ Set.uIoc_subset_uIcc ht
      have ht_B : x t ∈ B := hBall_sub z hz_cl (Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (hx_bd_ρ t ht_cc).trans hρ_ball))
      rw [piecewiseSwitchingRem_apply]; split_ifs
      · exact (hR_bd ε (abs_lt.mp hε_b') t _ ht_B).1
      · exact (hR_bd ε (abs_lt.mp hε_b') t _ ht_B).2
      · simpa using hMR
    rwa [add_sub_cancel_left, abs_of_pos hT, mul_comm MR T] at hbd
  rw [hsplit]; refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, abs_div,
    abs_of_pos hT]
  have h1 : (1 / T) * ‖∫ t in t₀..(t₀ + T),
      (piecewiseSwitchingFn h F₁ F₂ t (x t) - piecewiseSwitchingFn h F₁ F₂ t z)‖ ≤
      (T * (KF : ℝ) + ((Nat.floor (T * (Mht + 1) / δ₀) + 1 : ℕ) : ℝ) *
        (4 * MF * (Mhx + 1) / c)) * (CG + 1) * |ε| :=
    (mul_le_mul_of_nonneg_left hfn_bd (by positivity : 0 ≤ 1 / T)).trans_eq (by
      dsimp only [ρ]; field_simp [hT.ne'])
  have h2 : (|ε| / T) * ‖∫ t in t₀..(t₀ + T), piecewiseSwitchingRem h R₁ R₂ ε t (x t)‖ ≤
      MR * |ε| :=
    (mul_le_mul_of_nonneg_left hrem_bd (by positivity : 0 ≤ |ε| / T)).trans_eq
      (by field_simp [hT.ne'])
  dsimp only [CG] at h1 ⊢; linarith

/-- **Theorem 3 (`\label{aver-theo-2}`, First-order averaging for discontinuous systems,
Llibre–Mereu–Novaes 2015, `main.tex:140-178`)**:
Let $D \subset E$ be open, $C \subset D$ bounded open with $\overline{C} \subset D$, and let
$h : \mathbb{R} \times D \to \mathbb{R}$ be $C^1$ and $T$-periodic in $t$ satisfying transversality
`H1` (`dh(t, z)(1, 0) ≠ 0` along $\overline{C} \cap \{h = 0\}$), while $F^1, F^2, R^1, R^2$
satisfy regularity, $T$-periodicity, and local Lipschitz continuity `H2`. If $a \in U \subset C$
is an isolated zero of $F_0$ in $\overline{U}$ with nonvanishing Brouwer degree
$\mathrm{deg}_B(F_0, U, 0) \neq 0$ (`H3`), then for sufficiently small $|\varepsilon| \neq 0$
there exists a $T$-periodic Carathéodory solution $x(\cdot, \varepsilon)$ in $D$ satisfying
$x(0, \varepsilon) \to a$ as $\varepsilon \to 0$. -/
theorem first_order_averaging_discontinuous_general
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {D C U : Set E} {h : ℝ → E → ℝ} {dh : ℝ × E → (ℝ × E) →L[ℝ] ℝ}
    {F₁ F₂ : ℝ → E → E} {R₁ R₂ : ℝ → ℝ → E → E} {T εdom : ℝ} {a : E}
    (hD_open : IsOpen D) (hT : 0 < T) (hεdom : 0 < εdom)
    (_hC_open : IsOpen C) (hC_bdd : Bornology.IsBounded C) (hC_sub : closure C ⊆ D)
    (hh_per : ∀ t x, h (t + T) x = h t x)
    (hh_diff : ∀ p ∈ Set.univ ×ˢ D, HasFDerivAt (Function.uncurry h) (dh p) p)
    (hdh_cont : ContinuousOn dh (Set.univ ×ˢ D))
    (hH1 : ∀ z ∈ closure C, ∀ t : ℝ, h t z = 0 → dh (t, z) (1, 0) ≠ 0)
    (hF₁_per : ∀ t x, F₁ (t + T) x = F₁ t x) (hF₂_per : ∀ t x, F₂ (t + T) x = F₂ t x)
    (hF₁_cont : ContinuousOn (Function.uncurry F₁) (Set.univ ×ˢ D))
    (hF₂_cont : ContinuousOn (Function.uncurry F₂) (Set.univ ×ˢ D))
    (hF₁_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball t₀ r, LipschitzOnWith K (F₁ t) (Metric.ball x₀ r))
    (hF₂_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ t ∈ Metric.ball t₀ r, LipschitzOnWith K (F₂ t) (Metric.ball x₀ r))
    (hR₁_per : ∀ ε t x, R₁ ε (t + T) x = R₁ ε t x) (hR₂_per : ∀ ε t x, R₂ ε (t + T) x = R₂ ε t x)
    (hR₁_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₁ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₂_cont : ContinuousOn (fun p : ℝ × ℝ × E ↦ R₂ p.1 p.2.1 p.2.2)
      (Set.Ioo (-εdom) εdom ×ˢ Set.univ ×ˢ D))
    (hR₁_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ ε_loc > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ ε ∈ Set.Ioo (-ε_loc) ε_loc, ∀ t ∈ Metric.ball t₀ r,
        LipschitzOnWith K (R₁ ε t) (Metric.ball x₀ r))
    (hR₂_lip : ∀ t₀ : ℝ, ∀ x₀ ∈ D, ∃ ε_loc > 0, ∃ r > 0, ∃ K : ℝ≥0,
      ∀ ε ∈ Set.Ioo (-ε_loc) ε_loc, ∀ t ∈ Metric.ball t₀ r,
        LipschitzOnWith K (R₂ ε t) (Metric.ball x₀ r))
    (ha_U : a ∈ U) (hU_sub : U ⊆ C) (_hF₀_a : discontinuousAvgFunc h F₁ F₂ T a = 0)
    (hH3_zeros : ∀ z ∈ closure U, z ≠ a → discontinuousAvgFunc h F₁ F₂ T z ≠ 0)
    (hH3_deg : TauCeti.brouwerDegree (discontinuousAvgFunc h F₁ F₂ T) U 0 ≠ 0) :
    ∃ ε₁ > 0, ∃ x : ℝ → ℝ → E,
      (∀ ε : ℝ, 0 < |ε| → |ε| < ε₁ → IsDiscontinuousAveragingSol h F₁ F₂ R₁ R₂ D T ε (x ε)) ∧
      Tendsto (fun ε ↦ x ε 0) (𝓝[≠] 0) (𝓝 a) := by
  classical
  obtain ⟨hU_open, _, _⟩ :=
    TauCeti.isOpen_and_continuousOn_and_exists_of_brouwerDegree_ne_zero hH3_deg
  have hU_bdd : Bornology.IsBounded U := hC_bdd.subset hU_sub
  have ha_cl : a ∈ closure C := subset_closure (hU_sub ha_U)
  have hF₀_cont : ContinuousOn (discontinuousAvgFunc h F₁ F₂ T) (closure C) :=
    continuousOn_discontinuousAvgFunc hD_open hT hC_sub hC_bdd hh_per hh_diff hdh_cont hH1
      hF₁_per hF₂_per hF₁_cont hF₂_cont hF₁_lip hF₂_lip
  obtain ⟨B, r₀, ε_b, δ₀, c, MF, MR, Mht, Mhx, KF, KR, hr₀, hε_b, hε_b_lt, hδ₀, hc, hMF, hMR,
    hMht, hMhx, _, hB_sub, _, hBall_sub, hF_bd, hR_bd, h_dh_bd, h_trans, hF_lip, hR_lip⟩ :=
    exists_uniform_averaging_bounds hD_open hT hεdom hC_sub hC_bdd hh_per hh_diff hdh_cont hH1
      hF₁_per hF₂_per hF₁_cont hF₂_cont hF₁_lip hF₂_lip hR₁_per hR₂_per hR₁_cont hR₂_cont
      hR₁_lip hR₂_lip
  obtain ⟨t₀, ht₀_mem, ht₀_ne⟩ := exists_anchor_time_h_ne_zero hT (hC_sub ha_cl) ha_cl hh_diff hH1
  let η₀ : ℝ := |h t₀ a| / 2; have hη₀_pos : 0 < η₀ := half_pos (abs_pos.mpr ht₀_ne)
  obtain ⟨r_U, hr_U, hBall_U⟩ := Metric.isOpen_iff.mp hU_open a ha_U
  let δ_base : ℝ := min (r₀ / 2) (min (η₀ / (Mhx + 1)) (r_U / 2))
  have hδ_base_pos : 0 < δ_base := lt_min (half_pos hr₀) (lt_min (by positivity) (half_pos hr_U))
  have hδ_base_U : Metric.closedBall a δ_base ⊆ U := fun z hz ↦ hBall_U <| by
    rw [Metric.mem_ball]; exact lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
      (lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hr_U))
  have hδ_base_cl : Metric.closedBall a δ_base ⊆ closure C :=
    fun z hz ↦ subset_closure (hU_sub (hδ_base_U hz))
  have hδ_base_η₀ : ∀ z ∈ Metric.closedBall a δ_base, η₀ ≤ |h t₀ z| := fun z hz ↦ by
    have hza : z ∈ Metric.closedBall a r₀ := Metric.closedBall_subset_closedBall
      ((min_le_left _ _).trans (half_lt_self hr₀).le) hz
    have hdiff := switching_lip_closedBall (t₁ := t₀) (t₂ := t₀) hMhx hB_sub (hBall_sub a ha_cl)
      hh_diff h_dh_bd (Metric.mem_closedBall_self hr₀.le) hza
    simp only [sub_self, abs_zero, mul_zero, zero_add, ← dist_eq_norm] at hdiff
    have h1 : Mhx * dist z a < η₀ :=
      calc Mhx * dist z a ≤ Mhx * (η₀ / (Mhx + 1)) := mul_le_mul_of_nonneg_left
            ((Metric.mem_closedBall.mp hz).trans ((min_le_right _ _).trans (min_le_left _ _))) hMhx
        _ < (Mhx + 1) * (η₀ / (Mhx + 1)) := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = η₀ := mul_div_cancel₀ _ (by positivity)
    have h3 : |h t₀ a| - |h t₀ z| ≤ |h t₀ z - h t₀ a| := by
      simpa [abs_sub_comm] using abs_sub_abs_le_abs_sub (h t₀ a) (h t₀ z)
    linarith [show |h t₀ a| = 2 * η₀ by dsimp [η₀]; ring]
  let CG : ℝ := MF + ε_b * MR; have hCG_nn : 0 ≤ CG := by dsimp [CG]; positivity
  let min_gap : ℝ := (2 * δ₀) / (Mht + Mhx * ε_b * CG + 1)
  let N_part : ℕ := Nat.floor (T * (Mht + 1) / δ₀) + 1
  let C_err : ℝ := (T * (KF : ℝ) + (N_part : ℝ) * (4 * MF * (Mhx + 1) / c)) * (CG + 1) + MR
  have hCerr_nn : 0 ≤ C_err := by dsimp [C_err]; positivity
  let ε_flow : ℝ := min ε_b (min (c / (8 * Mhx * CG + 1)) (min (r₀ / (2 * (CG + 1) * T + 1))
    (min (η₀ / (2 * Mhx * CG * T + 1)) (δ₀ / (2 * (Mhx + 1) * (CG + 1) * T + 1)))))
  have hε_flow_pos : 0 < ε_flow := lt_min hε_b (lt_min (by positivity) (lt_min (by positivity)
    (lt_min (by positivity) (by positivity))))
  have h_div_bd : ∀ {A B C ε : ℝ}, 0 ≤ A → 0 ≤ B → 0 < C → |ε| ≤ B / (C * A + 1) →
      A * |ε| ≤ B / C := fun {A B C ε} hA hB hC hle ↦
    (mul_le_mul_of_nonneg_left hle hA).trans <| by
      rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hC]
      nlinarith [mul_nonneg hB (mul_nonneg hA hC.le)]
  have hε_bds : ∀ {ε : ℝ}, |ε| < ε_flow → |ε| < ε_b ∧ Mhx * CG * |ε| ≤ c / 8 ∧
      |ε| * CG * T ≤ r₀ / 2 ∧ Mhx * CG * T * |ε| ≤ η₀ / 2 ∧
      |ε| * (CG + 1) * T ≤ r₀ ∧ (Mhx + 1) * (|ε| * (CG + 1) * T) ≤ δ₀ / 2 := fun {ε} hε ↦ by
    have h1 : |ε| < ε_b := lt_of_lt_of_le hε (min_le_left _ _)
    have h2 : Mhx * CG * |ε| ≤ c / 8 := h_div_bd (by positivity) hc.le (by norm_num)
      ((lt_of_lt_of_le hε ((min_le_right _ _).trans (min_le_left _ _))).le.trans_eq (by ring))
    have h3b_half : |ε| * (CG + 1) * T ≤ r₀ / 2 := by
      have hbd := h_div_bd (A := (CG + 1) * T) (B := r₀) (C := 2) (by positivity) hr₀.le two_pos
        ((lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans
          (min_le_left _ _)))).le.trans_eq (by ring))
      linarith
    have h4 : Mhx * CG * T * |ε| ≤ η₀ / 2 := h_div_bd (by positivity) hη₀_pos.le two_pos
      ((lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans
        ((min_le_right _ _).trans (min_le_left _ _))))).le.trans_eq (by ring))
    have h5 : (Mhx + 1) * (|ε| * (CG + 1) * T) ≤ δ₀ / 2 := by
      have hbd := h_div_bd (A := (Mhx + 1) * (CG + 1) * T) (B := δ₀) (C := 2) (by positivity)
        hδ₀.le two_pos ((lt_of_lt_of_le hε ((min_le_right _ _).trans ((min_le_right _ _).trans
          ((min_le_right _ _).trans (min_le_right _ _))))).le.trans_eq (by ring))
      linarith
    exact ⟨h1, h2, (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith)
      (abs_nonneg _)) hT.le).trans h3b_half, h4, h3b_half.trans (half_le_self hr₀.le), h5⟩
  have h_ex : ∀ ε : ℝ, 0 < |ε| → |ε| < ε_flow → ∀ z ∈ closure C, ∃ x : ℝ → E,
      x t₀ = z ∧ ContinuousOn x (Set.Icc t₀ (t₀ + T)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T), ‖x t - z‖ ≤ |ε| * CG * (t - t₀)) ∧
      (∀ t₁ ∈ Set.Icc t₀ (t₀ + T), ∀ t₂ ∈ Set.Icc t₀ (t₀ + T),
        x t₂ - x t₁ = ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (x s)) ∧
      (∀ τ₁ ∈ Set.Icc t₀ (t₀ + T), ∀ τ₂ ∈ Set.Icc t₀ (t₀ + T),
        h τ₁ (x τ₁) = 0 → h τ₂ (x τ₂) = 0 → τ₁ < τ₂ → min_gap ≤ τ₂ - τ₁) := by
    intro ε _ hε z hz; obtain ⟨hε₁, hε_t1, hε_ball, _, _, _⟩ := hε_bds hε
    obtain ⟨x, hx0, hxc, hxbd, hxint, _, hxsep⟩ := exists_discontinuous_forward_flow
      hB_sub hBall_sub hh_diff hdh_cont hF₁_cont hF₂_cont hR₁_cont hR₂_cont hF_bd hR_bd
      h_dh_bd h_trans hF_lip hR_lip hr₀ hε_b_lt hδ₀ hc hMF hMR hMht hMhx hT hz hε₁
      (by linarith) (by linarith)
    exact ⟨x, hx0, hxc, hxbd, fun t₁ ht₁ t₂ ht₂ ↦ by
      simpa [localEffectiveRHS_apply] using hxint t₁ ht₁ t₂ ht₂, hxsep⟩
  let flowCurve : ℝ → E → ℝ → E := fun ε z ↦
    if hcnd : 0 < |ε| ∧ |ε| < ε_flow ∧ z ∈ closure C then
      (h_ex ε hcnd.1 hcnd.2.1 z hcnd.2.2).choose else fun _ ↦ z
  have hflow_props : ∀ {ε : ℝ} {z : E}, 0 < |ε| → |ε| < ε_flow → z ∈ closure C →
      flowCurve ε z t₀ = z ∧ ContinuousOn (flowCurve ε z) (Set.Icc t₀ (t₀ + T)) ∧
      (∀ t ∈ Set.Icc t₀ (t₀ + T), ‖flowCurve ε z t - z‖ ≤ |ε| * CG * (t - t₀)) ∧
      (∀ t₁ ∈ Set.Icc t₀ (t₀ + T), ∀ t₂ ∈ Set.Icc t₀ (t₀ + T),
        flowCurve ε z t₂ - flowCurve ε z t₁ =
          ∫ s in t₁..t₂, localEffectiveRHS h F₁ F₂ R₁ R₂ ε s (flowCurve ε z s)) ∧
      (∀ τ₁ ∈ Set.Icc t₀ (t₀ + T), ∀ τ₂ ∈ Set.Icc t₀ (t₀ + T),
        h τ₁ (flowCurve ε z τ₁) = 0 → h τ₂ (flowCurve ε z τ₂) = 0 → τ₁ < τ₂ →
        min_gap ≤ τ₂ - τ₁) := fun {ε} {z} hpos hlt hz ↦ by
    dsimp only [flowCurve]; rw [dite_eq_left ⟨hpos, hlt, hz⟩]
    exact (h_ex ε hpos hlt z hz).choose_spec
  let flowEnd (ε : ℝ) (z : E) : E := flowCurve ε z (t₀ + T)
  have hflowEnd_cont : ∀ {ε : ℝ}, 0 < |ε| → |ε| < ε_flow →
      ContinuousOn (flowEnd ε) (Metric.closedBall a δ_base) := fun {ε} hε_pos hε_lt ↦ by
    obtain ⟨hε₁, hε_t1, hε_ball, hε_η₀, _, _⟩ := hε_bds hε_lt
    exact flowEnd_continuousOn_ball hD_open hT hr₀ hε_b_lt hδ₀ hc hMF hMR hMht hMhx hη₀_pos
      hB_sub hBall_sub hh_per hh_diff hdh_cont h_dh_bd h_trans hF₁_cont hF₂_cont hR₁_cont hR₂_cont
      hF_bd hR_bd hF_lip hR_lip hδ_base_cl hδ_base_η₀ hε₁ hε_t1 hε_ball hε_η₀
      fun z hz ↦ hflow_props hε_pos hε_lt hz
  have h_err_bd : ∀ {ε : ℝ} {z : E}, 0 < |ε| → |ε| < ε_flow → z ∈ Metric.closedBall a δ_base →
      ‖(1 / (ε * T)) • (flowEnd ε z - z) - discontinuousAvgFunc h F₁ F₂ T z‖ ≤ C_err * |ε| :=
    fun {ε} {z} hε_pos hε_lt hz ↦ by
      have hz_cl : z ∈ closure C := hδ_base_cl hz
      obtain ⟨hx_0, hx_c, hx_bd, hx_i, _⟩ := hflow_props hε_pos hε_lt hz_cl
      obtain ⟨hε_b', _, _, _, hρ_ball, hρ_tube⟩ := hε_bds hε_lt
      exact flowEnd_error_le hT hr₀ hε_b_lt hδ₀ hc hMF hMR hMht hMhx hB_sub hBall_sub hh_per
        hh_diff hdh_cont h_dh_bd h_trans hF₁_per hF₂_per hF₁_cont hF₂_cont hR₁_cont hR₂_cont
        hF_bd hR_bd hF_lip hz_cl hε_pos hε_b' hρ_ball hρ_tube hx_0 hx_c hx_bd hx_i
  let δ_k : ℕ → ℝ := fun k ↦ δ_base / ((k : ℝ) + 1)
  have hδ_k_pos : ∀ k : ℕ, 0 < δ_k k := fun k ↦ div_pos hδ_base_pos (by positivity)
  have hδ_k_le : ∀ k : ℕ, δ_k k ≤ δ_base := fun k ↦
    div_le_self hδ_base_pos.le (by linarith [show (0 : ℝ) ≤ k by positivity])
  have hfr_sub : ∀ k : ℕ, frontier (Metric.ball a (δ_k k)) ⊆ Metric.closedBall a δ_base := fun k ↦
    (frontier_subset_closure.trans closure_ball_subset_closedBall).trans
      (Metric.closedBall_subset_closedBall (hδ_k_le k))
  have hex_m : ∀ k : ℕ, ∃ m > 0, ∀ x ∈ frontier (Metric.ball a (δ_k k)),
      m ≤ ‖discontinuousAvgFunc h F₁ F₂ T x‖ := fun k ↦ by
    by_cases hne : (frontier (Metric.ball a (δ_k k))).Nonempty
    · obtain ⟨x_m, hx_m, hx_min⟩ := ((isCompact_closedBall a (δ_k k)).of_isClosed_subset
        isClosed_frontier (frontier_subset_closure.trans
          closure_ball_subset_closedBall)).exists_isMinOn hne
        (hF₀_cont.norm.mono fun x hx ↦ hδ_base_cl (hfr_sub k hx))
      have hx_ne : x_m ≠ a := fun he ↦ by
        have hs := frontier_ball_subset_sphere hx_m; rw [Metric.mem_sphere, he, dist_self] at hs
        linarith [hδ_k_pos k]
      exact ⟨‖discontinuousAvgFunc h F₁ F₂ T x_m‖,
        norm_pos_iff.mpr (hH3_zeros x_m (subset_closure (hδ_base_U (hfr_sub k hx_m))) hx_ne),
        fun y hy ↦ hx_min hy⟩
    · exact ⟨1, one_pos, fun x hx ↦ absurd ⟨x, hx⟩ hne⟩
  let m_k : ℕ → ℝ := fun k ↦ (hex_m k).choose
  have hm_k_pos : ∀ k, 0 < m_k k := fun k ↦ (hex_m k).choose_spec.1
  have hm_k_le : ∀ k, ∀ x ∈ frontier (Metric.ball a (δ_k k)),
      m_k k ≤ ‖discontinuousAvgFunc h F₁ F₂ T x‖ := fun k ↦ (hex_m k).choose_spec.2
  let raw_eps : ℕ → ℝ := fun k ↦ min (ε_flow / ((k : ℝ) + 1)) (m_k k / (2 * (C_err + 1)))
  let eps_seq : ℕ → ℝ := Nat.rec (raw_eps 0) fun k prev ↦ min (prev / 2) (raw_eps (k + 1))
  have heps_pos : ∀ k, 0 < eps_seq k := fun k ↦ by
    induction k with
    | zero => exact lt_min (by positivity) (div_pos (hm_k_pos 0) (by positivity))
    | succ k ih => exact lt_min (half_pos ih) (lt_min (div_pos hε_flow_pos (by positivity))
        (div_pos (hm_k_pos (k + 1)) (by positivity)))
  have heps_step : ∀ k, eps_seq (k + 1) ≤ eps_seq k / 2 := fun _ ↦ min_le_left _ _
  have heps_raw : ∀ k, eps_seq k ≤ raw_eps k := fun k ↦ by
    cases k with | zero => exact le_rfl | succ k => exact min_le_right _ _
  have heps_anti : Antitone eps_seq := antitone_nat_of_succ_le fun k ↦
    (heps_step k).trans (half_le_self (heps_pos k).le)
  have heps_pow : ∀ k : ℕ, eps_seq k ≤ eps_seq 0 / (2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
        calc eps_seq (k + 1) ≤ eps_seq k / 2 := heps_step k
          _ ≤ (eps_seq 0 / (2 : ℝ) ^ k) / 2 := div_le_div_of_nonneg_right ih two_pos.le
          _ = eps_seq 0 / (2 : ℝ) ^ (k + 1) := by rw [pow_succ, div_div]
  have hball_deg : ∀ k : ℕ,
      TauCeti.brouwerDegree (discontinuousAvgFunc h F₁ F₂ T) (Metric.ball a (δ_k k)) 0 ≠ 0 :=
    fun k ↦ by
      have hsub : Metric.ball a (δ_k k) ⊆ U := fun x hx ↦ hδ_base_U
        (Metric.closedBall_subset_closedBall (hδ_k_le k) (Metric.ball_subset_closedBall hx))
      rw [TauCeti.brouwerDegree_subset_of_zeros_subset Metric.isOpen_ball hU_open hsub hU_bdd
        (hF₀_cont.mono (closure_mono hU_sub)) fun x hx hfx ↦ by
          by_contra hx_n
          exact hH3_zeros x hx (fun he ↦ hx_n (he ▸ Metric.mem_ball_self (hδ_k_pos k))) hfx]
      exact hH3_deg
  have hsol_k : ∀ {k : ℕ} {ε : ℝ}, 0 < |ε| → |ε| < eps_seq k →
      ∃ z_ε ∈ Metric.ball a (δ_k k), flowEnd ε z_ε = z_ε := by
    intro k ε hε_pos hε_lt
    have hk_ge : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k by positivity]
    have hε_flow' : |ε| < ε_flow := lt_of_lt_of_le hε_lt
      ((heps_raw k).trans ((min_le_left _ _).trans (div_le_self hε_flow_pos.le hk_ge)))
    have hε_mk : |ε| < m_k k / (2 * (C_err + 1)) :=
      lt_of_lt_of_le hε_lt ((heps_raw k).trans (min_le_right _ _))
    let g_ε : E → E := fun z ↦ (1 / (ε * T)) • (flowEnd ε z - z)
    have hcl_sub : closure (Metric.ball a (δ_k k)) ⊆ Metric.closedBall a δ_base :=
      closure_ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (hδ_k_le k))
    have hg_cont : ContinuousOn g_ε (closure (Metric.ball a (δ_k k))) :=
      ContinuousOn.smul continuousOn_const
        (((hflowEnd_cont hε_pos hε_flow').mono hcl_sub).sub continuousOn_id)
    have h_rouche : ∀ x ∈ frontier (Metric.ball a (δ_k k)),
        ‖g_ε x - discontinuousAvgFunc h F₁ F₂ T x‖ < ‖discontinuousAvgFunc h F₁ F₂ T x - 0‖ := by
      intro x hx
      have hC_lt : C_err * |ε| < m_k k :=
        calc C_err * |ε| ≤ (C_err + 1) * |ε| := by nlinarith [abs_nonneg ε]
          _ < (C_err + 1) * (m_k k / (2 * (C_err + 1))) :=
              mul_lt_mul_of_pos_left hε_mk (by positivity)
          _ = m_k k / 2 := by field_simp
          _ < m_k k := half_lt_self (hm_k_pos k)
      rw [sub_zero]
      exact (h_err_bd hε_pos hε_flow' (hfr_sub k hx)).trans_lt (hC_lt.trans_le (hm_k_le k x hx))
    have hdeg_g : TauCeti.brouwerDegree g_ε (Metric.ball a (δ_k k)) 0 ≠ 0 := by
      rw [← TauCeti.brouwerDegree_eq_of_norm_sub_lt Metric.isOpen_ball Metric.isBounded_ball
        (hF₀_cont.mono (hcl_sub.trans hδ_base_cl)) hg_cont h_rouche]
      exact hball_deg k
    obtain ⟨z_ε, hz_mem, hz_eq⟩ := TauCeti.exists_mem_and_eq_of_brouwerDegree_ne_zero hdeg_g
    exact ⟨z_ε, hz_mem, sub_eq_zero.mp ((smul_eq_zero.mp hz_eq).resolve_left
      (one_div_ne_zero (mul_ne_zero (abs_pos.mp hε_pos) hT.ne')))⟩
  let k_of : ℝ → ℕ := fun ε ↦ sSup {k : ℕ | |ε| < eps_seq k}
  have hk_bdd : ∀ {ε : ℝ}, 0 < |ε| → BddAbove {k : ℕ | |ε| < eps_seq k} := fun {ε} hε_pos ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (eps_seq 0 / |ε|)
    have hN_le : eps_seq 0 / (2 : ℝ) ^ N ≤ |ε| := by
      have h2 : (N : ℝ) ≤ (2 : ℝ) ^ N := by
        exact_mod_cast (Nat.lt_pow_self (by norm_num : 1 < 2)).le
      have h1 := (div_lt_iff₀ hε_pos).mp (lt_of_lt_of_le hN h2)
      rw [div_le_iff₀ (by positivity)]; linarith
    exact ⟨N, fun k hk ↦ by
      by_contra hgt; push Not at hgt
      linarith [(heps_anti hgt.le).trans ((heps_pow N).trans hN_le),
        show |ε| < eps_seq k from hk]⟩
  have hper_sol : ∀ {ε : ℝ}, 0 < |ε| → |ε| < eps_seq 0 →
      ∃ x_per : ℝ → E, IsDiscontinuousAveragingSol h F₁ F₂ R₁ R₂ D T ε x_per ∧
        ‖x_per 0 - a‖ ≤ |ε| * CG * T + δ_k (k_of ε) := by
    intro ε hε_pos hε0
    have hε_k : |ε| < eps_seq (k_of ε) := Nat.sSup_mem ⟨0, hε0⟩ (hk_bdd hε_pos)
    have hk_ge : (1 : ℝ) ≤ (k_of ε : ℝ) + 1 := by linarith [show (0 : ℝ) ≤ k_of ε by positivity]
    have hε_flow' : |ε| < ε_flow := lt_of_lt_of_le hε_k
      ((heps_raw _).trans ((min_le_left _ _).trans (div_le_self hε_flow_pos.le hk_ge)))
    obtain ⟨hε_b', _, hε_ball, _, _, _⟩ := hε_bds hε_flow'
    obtain ⟨z_ε, hz_ball, hz_fix⟩ := hsol_k hε_pos hε_k
    have hz_cl : z_ε ∈ closure C := hδ_base_cl
      (Metric.closedBall_subset_closedBall (hδ_k_le _) (Metric.ball_subset_closedBall hz_ball))
    obtain ⟨hx0, hxc, hxbd, hxi, _⟩ := hflow_props hε_pos hε_flow' hz_cl
    have hx_mem_D : ∀ t ∈ Set.Icc t₀ (t₀ + T), flowCurve ε z_ε t ∈ D := fun t ht ↦
      hB_sub (hBall_sub z_ε hz_cl (by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (hxbd t ht).trans ((mul_le_mul_of_nonneg_left (by linarith [ht.2])
          (by positivity)).trans (hε_ball.trans (half_le_self hr₀.le)))))
    have hh_c : ContinuousOn (Function.uncurry h) (Set.univ ×ˢ D) :=
      fun p hp ↦ (hh_diff p hp).continuousAt.continuousWithinAt
    obtain ⟨x_per, hx_per_sol, hx_per_agree⟩ := periodicSol_of_flowEnd_eq hD_open hT
      (lt_trans hε_b' hε_b_lt) hh_per hh_c hF₁_per hF₂_per hF₁_cont hF₂_cont hR₁_per hR₂_per
      hR₁_cont hR₂_cont hxc hx_mem_D
      (fun t₁ ht₁ t₂ ht₂ ↦ by simpa [localEffectiveRHS_apply] using hxi t₁ ht₁ t₂ ht₂)
      (by dsimp only [flowEnd] at hz_fix; rw [hz_fix, hx0])
    have hT_mem : T ∈ Set.Icc t₀ (t₀ + T) := ⟨ht₀_mem.2.le, by linarith [ht₀_mem.1]⟩
    have hx_per_0 : x_per 0 = flowCurve ε z_ε T := by
      rw [← hx_per_agree T hT_mem, ← hx_per_sol.2.2.1 0, zero_add]
    refine ⟨x_per, hx_per_sol, ?_⟩
    rw [hx_per_0]
    calc ‖flowCurve ε z_ε T - a‖ ≤ ‖flowCurve ε z_ε T - z_ε‖ + ‖z_ε - a‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ |ε| * CG * (T - t₀) + δ_k (k_of ε) := add_le_add (hxbd T hT_mem)
          (by simpa [dist_eq_norm] using (Metric.mem_ball.mp hz_ball).le)
      _ ≤ |ε| * CG * T + δ_k (k_of ε) := by gcongr; linarith [ht₀_mem.1]
  let x_fam : ℝ → ℝ → E := fun ε ↦
    @dite (ℝ → E) (0 < |ε| ∧ |ε| < eps_seq 0) (Classical.propDecidable _)
      (fun hcond ↦ (hper_sol hcond.1 hcond.2).choose) (fun _ _ ↦ a)
  refine ⟨eps_seq 0, heps_pos 0, x_fam, fun ε hε_pos hε_lt ↦ ?_, ?_⟩
  · dsimp only [x_fam]; rw [dite_eq_left (And.intro hε_pos hε_lt)]
    exact (hper_sol hε_pos hε_lt).choose_spec.1
  · rw [Metric.tendsto_nhdsWithin_nhds]; intro r hr
    obtain ⟨K, hK⟩ := exists_nat_gt ((δ_base + CG * T * eps_seq 0) / r)
    have hK_bd : δ_k K + CG * T * eps_seq K < r := by
      have h1 : (K : ℝ) + 1 ≤ (2 : ℝ) ^ K := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_pow_self (by norm_num : 1 < 2))
      have h_pow : δ_base + CG * T * eps_seq 0 < r * ((K : ℝ) + 1) := by
        have := (div_lt_iff₀ hr).mp hK; linarith
      calc δ_k K + CG * T * eps_seq K
          ≤ δ_base / ((K : ℝ) + 1) + CG * T * (eps_seq 0 / (2 : ℝ) ^ K) := by
            gcongr; exact heps_pow K
        _ ≤ δ_base / ((K : ℝ) + 1) + CG * T * (eps_seq 0 / ((K : ℝ) + 1)) :=
            add_le_add le_rfl (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_left (heps_pos 0).le (by positivity) h1)
              (mul_nonneg hCG_nn hT.le))
        _ = (δ_base + CG * T * eps_seq 0) / ((K : ℝ) + 1) := by ring
        _ < r := (div_lt_iff₀ (by positivity : (0 : ℝ) < (K : ℝ) + 1)).mpr h_pow
    refine ⟨eps_seq K, heps_pos K, fun {ε} hε_ne hdist ↦ ?_⟩
    rw [Set.mem_compl_iff, Set.mem_singleton_iff] at hε_ne; rw [Real.dist_eq, sub_zero] at hdist
    have hε_pos : 0 < |ε| := abs_pos.mpr hε_ne
    have hε_0 : |ε| < eps_seq 0 := lt_of_lt_of_le hdist (heps_anti (Nat.zero_le K))
    have hK_le : K ≤ k_of ε := le_csSup (hk_bdd hε_pos) hdist
    rw [dist_eq_norm, show x_fam ε 0 = (hper_sol hε_pos hε_0).choose 0 by
      dsimp only [x_fam]; rw [dite_eq_left (And.intro hε_pos hε_0)]]
    have hδ_mono : δ_k (k_of ε) ≤ δ_k K := by
      dsimp only [δ_k]
      exact div_le_div_of_nonneg_left hδ_base_pos.le (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hK_le 1)
    calc ‖(hper_sol hε_pos hε_0).choose 0 - a‖ ≤ |ε| * CG * T + δ_k (k_of ε) :=
          (hper_sol hε_pos hε_0).choose_spec.2
      _ ≤ eps_seq K * CG * T + δ_k K := add_le_add (by gcongr) hδ_mono
      _ = δ_k K + CG * T * eps_seq K := by ring
      _ < r := hK_bd

end Papers.arxiv_2307_09599
