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

import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.Order.MonotoneConvergence

/-!
# Finite-Time Blow-Up for Nonlinear Delay Differential Equations

This module formalizes the finite-time blow-up results for the superlinear scalar delay
differential equation $y'(t) = |y(t)|^p - M |y(t - \tau)|^q$ in Section 2.2.4 of
`arXiv:2310.03058v2`, proved under standard Lean axioms.

## Main declarations

* `delay_power_blowup_with_coeff`: existence of a maximal solution and finite-time blow-up
  $y(t) \to +\infty$ and $\limsup_{t \nearrow T^*} |y(t)| = +\infty$ for
  $y'(t) = |y(t)|^p - M |y(t - \tau)|^q$ (`thm:l1k`).
* `delay_power_blowup_unit_coeff`: the unit-coefficient specialization $M = 1$
  ($y'(t) = |y(t)|^p - |y(t - \tau)|^q$, Proposition `eq:d13`).

## Source correspondence

* `sn-article.tex` (`arXiv:2310.03058v2`), Section 2.2.4
  ("Blow-up via delay equations", `L397-430` and `L1099-1146`): Proposition `eq:d13` and
  Theorem `thm:l1k`.
-/

public section

open Filter Set Metric
open scoped ENNReal Topology NNReal

namespace Papers.arxiv_2310_03058

/-! ### Parameter and Initial-Data Inequalities -/

private lemma rpow_p_mul_rpow_q_le {p q M u v : ℝ} (hp : 0 < p) (hM : 0 < M)
    (hu : 0 ≤ u) (h : M ^ (1 / p) * u ^ (q / p) ≤ v) :
    M * u ^ q ≤ v ^ p := by
  have h1 : (M ^ (1 / p) * u ^ (q / p)) ^ p ≤ v ^ p :=
    Real.rpow_le_rpow (by positivity) h (le_of_lt hp)
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (le_of_lt hM), ← Real.rpow_mul hu,
    one_div_mul_cancel (ne_of_gt hp), Real.rpow_one,
    div_mul_cancel₀ q (ne_of_gt hp)] at h1
  exact h1

private lemma rpow_p_mul_rpow_q_lt {p q M u v : ℝ} (hp : 0 < p) (hM : 0 < M)
    (hu : 0 ≤ u) (h : M ^ (1 / p) * u ^ (q / p) < v) :
    M * u ^ q < v ^ p := by
  have h1 : (M ^ (1 / p) * u ^ (q / p)) ^ p < v ^ p :=
    Real.rpow_lt_rpow (by positivity) h hp
  rw [Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (le_of_lt hM), ← Real.rpow_mul hu,
    one_div_mul_cancel (ne_of_gt hp), Real.rpow_one,
    div_mul_cancel₀ q (ne_of_gt hp)] at h1
  exact h1

private lemma initial_rpow_bounds {p q M tau : ℝ} {phi : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p)) :
    0 < p ∧ 1 < p ∧ q < p ∧ 0 < phi 0 ∧
      (∀ t ∈ Icc (-tau) 0, M * |phi t| ^ q ≤ (phi 0) ^ p) ∧
      M * |phi (-tau)| ^ q < (phi 0) ^ p ∧
      M ≤ (phi 0) ^ (p - q) := by
  have hqp : q < p := lt_of_le_of_lt (le_max_left q 1) hp
  have h1p : 1 < p := lt_of_le_of_lt (le_max_right q 1) hp
  have hp0 : 0 < p := lt_trans zero_lt_one h1p
  have hphi0_pos : 0 < phi 0 := lt_of_lt_of_le hM hphi_M
  have hall : ∀ t ∈ Icc (-tau) 0, M * |phi t| ^ q ≤ (phi 0) ^ p := fun t ht ↦
    rpow_p_mul_rpow_q_le hp0 hM (abs_nonneg _) (hphi_le t ht)
  have hneg : M * |phi (-tau)| ^ q < (phi 0) ^ p :=
    rpow_p_mul_rpow_q_lt hp0 hM (abs_nonneg _) hphi_neg_tau
  have h0mem : (0 : ℝ) ∈ Icc (-tau) 0 := ⟨by linarith, le_rfl⟩
  have h0le := hall 0 h0mem
  rw [abs_of_pos hphi0_pos] at h0le
  have hsplit : (phi 0) ^ p = (phi 0) ^ (p - q) * (phi 0) ^ q := by
    rw [← Real.rpow_add hphi0_pos, sub_add_cancel]
  rw [hsplit] at h0le
  have hqpos : 0 < (phi 0) ^ q := Real.rpow_pos_of_pos hphi0_pos q
  have hMle : M ≤ (phi 0) ^ (p - q) := le_of_mul_le_mul_right h0le hqpos
  exact ⟨hp0, h1p, hqp, hphi0_pos, hall, hneg, hMle⟩

/-! ### Positivity of Derivative, Monotonicity, and Lower Bounds -/

private lemma delaySol_rhs_continuousOn {p q M tau T : ℝ} {y : ℝ → ℝ}
    (htau : 0 < tau) (hp : 0 < p) (hq : 0 < q) (hy_cont : ContinuousOn y (Ico (-tau) T)) :
    ContinuousOn (fun t ↦ |y t| ^ p - M * |y (t - tau)| ^ q) (Ico 0 T) := by
  have hy0 : ContinuousOn y (Ico 0 T) := hy_cont.mono (Ico_subset_Ico_left (by linarith))
  have hshift_maps : MapsTo (fun t ↦ t - tau) (Ico 0 T) (Ico (-tau) T) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hy_delay : ContinuousOn (fun t ↦ y (t - tau)) (Ico 0 T) :=
    hy_cont.comp (continuous_id.sub continuous_const).continuousOn hshift_maps
  have h1 : ContinuousOn (fun t ↦ |y t| ^ p) (Ico 0 T) :=
    (hy0.norm).rpow_const (fun _ _ ↦ Or.inr (le_of_lt hp))
  have h2 : ContinuousOn (fun t ↦ M * |y (t - tau)| ^ q) (Ico 0 T) :=
    continuousOn_const.mul ((hy_delay.norm).rpow_const (fun _ _ ↦ Or.inr (le_of_lt hq)))
  exact h1.sub h2

private lemma delaySol_deriv_pos {p q M tau T : ℝ} {phi y : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p))
    (hsol : IsPowerDelaySol p q M tau phi y T) :
    ∀ t ∈ Ico 0 T, 0 < |y t| ^ p - M * |y (t - tau)| ^ q := by
  obtain ⟨hp0, _, hqp, hphi0_pos, hall, hneg, hMle⟩ :=
    initial_rpow_bounds htau hM hp hphi_le hphi_M hphi_neg_tau
  obtain ⟨_, hy_init, hy_cont, hy_deriv⟩ := (isPowerDelaySol_def p q M tau phi y T).mp hsol
  let z : ℝ → ℝ := fun t ↦ |y t| ^ p - M * |y (t - tau)| ^ q
  have hz_cont : ContinuousOn z (Ico 0 T) :=
    delaySol_rhs_continuousOn htau hp0 hq hy_cont
  have hz0 : 0 < z 0 := by
    dsimp [z]
    rw [hy_init 0 ⟨by linarith, le_rfl⟩, zero_sub, hy_init (-tau) ⟨le_rfl, by linarith⟩,
      abs_of_pos hphi0_pos]
    linarith
  by_contra! hnot
  obtain ⟨t₂, ht₂, hzt₂⟩ := hnot
  let S : Set ℝ := {t ∈ Icc 0 t₂ | z t ≤ 0}
  have hS_ne : S.Nonempty := ⟨t₂, ⟨ht₂.1, le_rfl⟩, hzt₂⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ ht ↦ ht.1.1⟩
  have hz_cont_Icc : ContinuousOn z (Icc 0 t₂) :=
    hz_cont.mono (Icc_subset_Ico_right ht₂.2)
  have hS_closed : IsClosed S :=
    hz_cont_Icc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic
  let t₁ := sInf S
  have ht₁_mem : t₁ ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := by
    rcases lt_or_eq_of_le ht₁_mem.1.1 with hlt | hzero
    · exact hlt
    · exfalso
      have hzt₁ := ht₁_mem.2
      rw [← hzero] at hzt₁
      linarith
  have hz_pos_lt : ∀ s ∈ Ico 0 t₁, 0 < z s := by
    intro s hs
    by_contra! hzs
    have hs_mem : s ∈ S := ⟨⟨hs.1, le_trans (le_of_lt hs.2) ht₁_mem.1.2⟩, hzs⟩
    exact not_lt_of_ge (csInf_le hS_bdd hs_mem) hs.2
  have ht₁_lt_T : t₁ < T := lt_of_le_of_lt ht₁_mem.1.2 ht₂.2
  have hy_mono : StrictMonoOn y (Icc 0 t₁) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 t₁) ?_ ?_
    · exact hy_cont.mono (Icc_subset_Ico (by linarith) ht₁_lt_T)
    · intro s hs
      rw [interior_Icc] at hs
      have hds : HasDerivAt y (z s) s :=
        (hy_deriv s ⟨le_of_lt hs.1, lt_trans hs.2 ht₁_lt_T⟩).hasDerivAt (Ici_mem_nhds hs.1)
      rw [hds.deriv]
      exact hz_pos_lt s ⟨le_of_lt hs.1, hs.2⟩
  have hy0_eq : y 0 = phi 0 := hy_init 0 ⟨by linarith, le_rfl⟩
  have hyt₁_gt : phi 0 < y t₁ := by
    rw [← hy0_eq]
    exact hy_mono ⟨le_rfl, le_of_lt ht₁_pos⟩ ⟨le_of_lt ht₁_pos, le_rfl⟩ ht₁_pos
  have hyt₁_pos : 0 < y t₁ := lt_trans hphi0_pos hyt₁_gt
  have hz_t₁_pos : 0 < z t₁ := by
    by_cases hcase : t₁ ≤ tau
    · dsimp [z]
      have hdel : y (t₁ - tau) = phi (t₁ - tau) :=
        hy_init (t₁ - tau) ⟨by linarith [ht₁_mem.1.1], by linarith⟩
      rw [hdel, abs_of_pos hyt₁_pos]
      have hp_gt : (phi 0) ^ p < (y t₁) ^ p :=
        Real.rpow_lt_rpow (le_of_lt hphi0_pos) hyt₁_gt hp0
      have hphi_bound := hall (t₁ - tau) ⟨by linarith [ht₁_mem.1.1], by linarith⟩
      linarith
    · push Not at hcase
      dsimp [z]
      have hdel_pos : 0 < t₁ - tau := sub_pos.mpr hcase
      have hdel_lt : t₁ - tau < t₁ := sub_lt_self t₁ htau
      have hy_del_gt : phi 0 < y (t₁ - tau) := by
        rw [← hy0_eq]
        exact hy_mono ⟨le_rfl, le_of_lt ht₁_pos⟩ ⟨le_of_lt hdel_pos, le_of_lt hdel_lt⟩ hdel_pos
      have hy_del_lt : y (t₁ - tau) < y t₁ :=
        hy_mono ⟨le_of_lt hdel_pos, le_of_lt hdel_lt⟩ ⟨le_of_lt ht₁_pos, le_rfl⟩ hdel_lt
      have hy_del_pos : 0 < y (t₁ - tau) := lt_trans hphi0_pos hy_del_gt
      rw [abs_of_pos hyt₁_pos, abs_of_pos hy_del_pos]
      have hpq_gt : (phi 0) ^ (p - q) < (y (t₁ - tau)) ^ (p - q) :=
        Real.rpow_lt_rpow (le_of_lt hphi0_pos) hy_del_gt (sub_pos.mpr hqp)
      have hM_lt : M < (y (t₁ - tau)) ^ (p - q) := lt_of_le_of_lt hMle hpq_gt
      have hq_pos : 0 < (y (t₁ - tau)) ^ q := Real.rpow_pos_of_pos hy_del_pos q
      have hmul_lt : M * (y (t₁ - tau)) ^ q < (y (t₁ - tau)) ^ p := by
        calc M * (y (t₁ - tau)) ^ q
            < (y (t₁ - tau)) ^ (p - q) * (y (t₁ - tau)) ^ q :=
              mul_lt_mul_of_pos_right hM_lt hq_pos
          _ = (y (t₁ - tau)) ^ p := by
              rw [← Real.rpow_add hy_del_pos, sub_add_cancel]
      have hp_lt : (y (t₁ - tau)) ^ p < (y t₁) ^ p :=
        Real.rpow_lt_rpow (le_of_lt hy_del_pos) hy_del_lt hp0
      linarith
  exact not_lt_of_ge ht₁_mem.2 hz_t₁_pos

private lemma delaySol_strictMonoOn {p q M tau T : ℝ} {phi y : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p))
    (hsol : IsPowerDelaySol p q M tau phi y T) :
    StrictMonoOn y (Ico 0 T) := by
  have hdpos := delaySol_deriv_pos htau hM hq hp hphi_le hphi_M hphi_neg_tau hsol
  obtain ⟨_, _, hy_cont, hy_deriv⟩ := (isPowerDelaySol_def p q M tau phi y T).mp hsol
  intro a ha b hb hab
  have hsub : Icc a b ⊆ Ico 0 T := fun s hs ↦ ⟨le_trans ha.1 hs.1, lt_of_le_of_lt hs.2 hb.2⟩
  have hmono : StrictMonoOn y (Icc a b) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a b) ?_ ?_
    · exact hy_cont.mono (fun s hs ↦ ⟨by linarith [(hsub hs).1], (hsub hs).2⟩)
    · intro s hs
      rw [interior_Icc] at hs
      have hs_mem : s ∈ Ico 0 T := hsub ⟨le_of_lt hs.1, le_of_lt hs.2⟩
      have hds : HasDerivAt y (|y s| ^ p - M * |y (s - tau)| ^ q) s :=
        (hy_deriv s hs_mem).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt ha.1 hs.1))
      rw [hds.deriv]
      exact hdpos s hs_mem
  exact hmono ⟨le_rfl, le_of_lt hab⟩ ⟨le_of_lt hab, le_rfl⟩ hab

private lemma delaySol_ge_phi_zero {p q M tau T : ℝ} {phi y : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p))
    (hsol : IsPowerDelaySol p q M tau phi y T) :
    ∀ t ∈ Ico 0 T, phi 0 ≤ y t := by
  have hmono := delaySol_strictMonoOn htau hM hq hp hphi_le hphi_M hphi_neg_tau hsol
  obtain ⟨hT, hy_init, _, _⟩ := (isPowerDelaySol_def p q M tau phi y T).mp hsol
  intro t ht
  rw [← hy_init 0 ⟨by linarith, le_rfl⟩]
  exact hmono.monotoneOn ⟨le_rfl, hT⟩ ht ht.1

/-! ### Uniqueness of Solutions on Overlapping Intervals -/

private lemma lipschitzOnWith_abs_rpow_Icc {p B : ℝ} (hp : 1 < p) (hB : 0 ≤ B) :
    LipschitzOnWith ⟨p * B ^ (p - 1), by positivity⟩ (fun u : ℝ ↦ |u| ^ p) (Icc 0 B) := by
  refine (convex_Icc 0 B).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (f' := fun x ↦ p * x ^ (p - 1)) (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · have hder : HasDerivWithinAt (fun u : ℝ ↦ u ^ p) (p * x ^ (p - 1)) (Icc 0 B) x :=
      (Real.hasDerivAt_rpow_const (Or.inr (le_of_lt hp))).hasDerivWithinAt
    refine hder.congr_of_eventuallyEq_of_mem ?_ hx
    filter_upwards [self_mem_nhdsWithin] with u hu
    rw [abs_of_nonneg hu.1]
  · have hnonneg : 0 ≤ p * x ^ (p - 1) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg hx.1 _)
    rw [Real.nnNorm_of_nonneg hnonneg]
    exact Subtype.mk_le_mk.mpr
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx.1 hx.2 (by linarith)) (by positivity))

private lemma delaySol_eq_on_overlap {p q M tau T₁ T₂ : ℝ} {phi y₁ y₂ : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p))
    (h1 : IsPowerDelaySol p q M tau phi y₁ T₁)
    (h2 : IsPowerDelaySol p q M tau phi y₂ T₂) :
    ∀ t ∈ Ico (-tau) (min T₁ T₂), y₁ t = y₂ t := by
  obtain ⟨_, h1p, _, hphi0_pos, _, _, _⟩ :=
    initial_rpow_bounds htau hM hp hphi_le hphi_M hphi_neg_tau
  have hge1 := delaySol_ge_phi_zero htau hM hq hp hphi_le hphi_M hphi_neg_tau h1
  have hge2 := delaySol_ge_phi_zero htau hM hq hp hphi_le hphi_M hphi_neg_tau h2
  have hmono1 := delaySol_strictMonoOn htau hM hq hp hphi_le hphi_M hphi_neg_tau h1
  have hmono2 := delaySol_strictMonoOn htau hM hq hp hphi_le hphi_M hphi_neg_tau h2
  obtain ⟨_, h1_init, h1_cont_all, h1_der_all⟩ :=
    (isPowerDelaySol_def p q M tau phi y₁ T₁).mp h1
  obtain ⟨_, h2_init, h2_cont_all, h2_der_all⟩ :=
    (isPowerDelaySol_def p q M tau phi y₂ T₂).mp h2
  have hstep : ∀ n : ℕ, ∀ t ∈ Icc (-tau) ((n : ℝ) * tau), t < min T₁ T₂ → y₁ t = y₂ t := by
    intro n
    induction n with
    | zero =>
      intro t ht _
      rw [Nat.cast_zero, zero_mul] at ht
      rw [h1_init t ht, h2_init t ht]
    | succ n ih =>
      intro t ht htT
      by_cases hle : t ≤ (n : ℝ) * tau
      · exact ih t ⟨ht.1, hle⟩ htT
      · push Not at hle
        set a : ℝ := (n : ℝ) * tau
        have ha_nonneg : 0 ≤ a := by positivity
        have ha_lt_T : a < min T₁ T₂ := lt_trans hle htT
        have ha_eq : y₁ a = y₂ a := ih a ⟨by linarith, le_rfl⟩ ha_lt_T
        let B : ℝ := max (y₁ t) (y₂ t)
        have hB_nonneg : 0 ≤ B := le_trans (le_of_lt hphi0_pos)
          (le_trans (hge1 t ⟨le_trans ha_nonneg (le_of_lt hle), (lt_min_iff.mp htT).1⟩)
            (le_max_left _ _))
        let K : ℝ≥0 := ⟨p * B ^ (p - 1), by positivity⟩
        let v : ℝ → ℝ → ℝ := fun s u ↦ |u| ^ p - M * |y₁ (s - tau)| ^ q
        have hv_lip : ∀ s ∈ Ico a t, LipschitzOnWith K (v s) (Icc 0 B) := by
          intro s _ x hx y hy
          simpa [v, sub_sub_sub_cancel_right, dist_eq_norm] using
            lipschitzOnWith_abs_rpow_Icc h1p hB_nonneg hx hy
        have h1_cont : ContinuousOn y₁ (Icc a t) :=
          h1_cont_all.mono (Icc_subset_Ico (by linarith) (lt_min_iff.mp htT).1)
        have h2_cont : ContinuousOn y₂ (Icc a t) :=
          h2_cont_all.mono (Icc_subset_Ico (by linarith) (lt_min_iff.mp htT).2)
        have h1_der : ∀ s ∈ Ico a t, HasDerivWithinAt y₁ (v s (y₁ s)) (Ici s) s := by
          intro s hs
          have hsT1 : s ∈ Ico 0 T₁ :=
            ⟨le_trans ha_nonneg hs.1, lt_trans hs.2 (lt_min_iff.mp htT).1⟩
          exact (h1_der_all s hsT1).mono (Ici_subset_Ici.mpr (le_trans ha_nonneg hs.1))
        have h2_der : ∀ s ∈ Ico a t, HasDerivWithinAt y₂ (v s (y₂ s)) (Ici s) s := by
          intro s hs
          have hsT2 : s ∈ Ico 0 T₂ :=
            ⟨le_trans ha_nonneg hs.1, lt_trans hs.2 (lt_min_iff.mp htT).2⟩
          have ht_le_succ : t ≤ a + tau := by
            have := ht.2
            push_cast at this
            linarith
          have hdel_mem : s - tau ∈ Icc (-tau) a := ⟨by linarith [hs.1], by linarith [hs.2]⟩
          have hdel_lt : s - tau < min T₁ T₂ := lt_trans (sub_lt_self s htau) (lt_trans hs.2 htT)
          have hdel_eq : y₁ (s - tau) = y₂ (s - tau) := ih (s - tau) hdel_mem hdel_lt
          have hd := (h2_der_all s hsT2).mono (Ici_subset_Ici.mpr (le_trans ha_nonneg hs.1))
          dsimp [v]
          rwa [hdel_eq]
        have h1_mem : ∀ s ∈ Ico a t, y₁ s ∈ Icc 0 B := by
          intro s hs
          have hsT1 : s ∈ Ico 0 T₁ :=
            ⟨le_trans ha_nonneg hs.1, lt_trans hs.2 (lt_min_iff.mp htT).1⟩
          have htT1 : t ∈ Ico 0 T₁ :=
            ⟨le_trans ha_nonneg (le_of_lt hle), (lt_min_iff.mp htT).1⟩
          exact ⟨le_trans (le_of_lt hphi0_pos) (hge1 s hsT1),
            le_trans (hmono1.monotoneOn hsT1 htT1 (le_of_lt hs.2)) (le_max_left _ _)⟩
        have h2_mem : ∀ s ∈ Ico a t, y₂ s ∈ Icc 0 B := by
          intro s hs
          have hsT2 : s ∈ Ico 0 T₂ :=
            ⟨le_trans ha_nonneg hs.1, lt_trans hs.2 (lt_min_iff.mp htT).2⟩
          have htT2 : t ∈ Ico 0 T₂ :=
            ⟨le_trans ha_nonneg (le_of_lt hle), (lt_min_iff.mp htT).2⟩
          exact ⟨le_trans (le_of_lt hphi0_pos) (hge2 s hsT2),
            le_trans (hmono2.monotoneOn hsT2 htT2 (le_of_lt hs.2)) (le_max_right _ _)⟩
        exact ODE_solution_unique_of_mem_Icc_right hv_lip h1_cont h1_der h1_mem
          h2_cont h2_der h2_mem ha_eq (right_mem_Icc.mpr (le_of_lt hle))
  intro t ht
  obtain ⟨n, hn⟩ := exists_nat_gt (t / tau)
  have htn : t ≤ (n : ℝ) * tau := le_of_lt ((div_lt_iff₀ htau).mp hn)
  exact hstep n t ⟨ht.1, htn⟩ ht.2

/-! ### Local Existence and One-Step Extension via Picard–Lindelöf -/

private lemma exists_picard_step {p q M tau T : ℝ} {ybar : ℝ → ℝ}
    (hT : 0 ≤ T) (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hybar_cont : ContinuousOn ybar (Icc (-tau) T)) (hybar_T : 0 < ybar T) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ tau ∧ ∃ α : ℝ → ℝ, α T = ybar T ∧
      ContinuousOn α (Icc T (T + δ)) ∧
      ∀ t ∈ Icc T (T + δ),
        HasDerivWithinAt α (|α t| ^ p - M * |ybar (t - tau)| ^ q) (Icc T (T + δ)) t := by
  have h1p : 1 < p := lt_of_le_of_lt (le_max_right q 1) hp
  have hp0 : 0 < p := lt_trans zero_lt_one h1p
  let g : ℝ → ℝ := fun s ↦ M * |ybar s| ^ q
  have hg_cont : ContinuousOn g (Icc (-tau) T) :=
    continuousOn_const.mul ((hybar_cont.norm).rpow_const (fun _ _ ↦ Or.inr (le_of_lt hq)))
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
  let C' : ℝ := max C 0
  have hC'_nonneg : 0 ≤ C' := le_max_right C 0
  have hC' : ∀ s ∈ Icc (-tau) T, g s ≤ C' := fun s hs ↦
    le_trans (le_abs_self _) (le_trans (hC s hs) (le_max_left C 0))
  let x₀ : ℝ := ybar T
  have hx₀_pos : 0 < x₀ := hybar_T
  let r₀ : ℝ≥0 := ⟨min 1 (x₀ / 2), by positivity⟩
  have hr₀_pos : 0 < (r₀ : ℝ) := lt_min zero_lt_one (half_pos hx₀_pos)
  have hr₀_le_one : (r₀ : ℝ) ≤ 1 := min_le_left _ _
  have hr₀_le_half : (r₀ : ℝ) ≤ x₀ / 2 := min_le_right _ _
  let B : ℝ := x₀ + 1
  have hB_nonneg : 0 ≤ B := by linarith
  let K : ℝ≥0 := ⟨p * B ^ (p - 1), by positivity⟩
  let L : ℝ≥0 := ⟨B ^ p + C', by positivity⟩
  let δ : ℝ := min tau ((r₀ : ℝ) / ((L : ℝ) + 1))
  have hδ_pos : 0 < δ := lt_min htau (by positivity)
  have hδ_le_tau : δ ≤ tau := min_le_left _ _
  let f : ℝ → ℝ → ℝ := fun t u ↦ |u| ^ p - g (t - tau)
  have hball_sub : closedBall x₀ r₀ ⊆ Icc 0 B := by
    intro u hu
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le] at hu
    exact ⟨by linarith [hu.1, hr₀_le_half], by linarith [hu.2, hr₀_le_one]⟩
  have hpl : IsPicardLindelof f
      (⟨T, left_mem_Icc.mpr (by linarith)⟩ : Icc T (T + δ)) x₀ r₀ 0 L K := by
    refine
      { lipschitzOnWith := by
          intro t _ x hx y hy
          simpa [f, sub_sub_sub_cancel_right, dist_eq_norm] using
            lipschitzOnWith_abs_rpow_Icc h1p hB_nonneg (hball_sub hx) (hball_sub hy)
        continuousOn := fun u _ ↦ by
          refine continuousOn_const.sub
            (hg_cont.comp (continuous_id.sub continuous_const).continuousOn ?_)
          intro t ht
          exact ⟨by linarith [ht.1, hT], by linarith [ht.2, hδ_le_tau]⟩
        norm_le := fun t ht u hu ↦ by
          have hu' := hball_sub hu
          have hdel : t - tau ∈ Icc (-tau) T :=
            ⟨by linarith [ht.1, hT], by linarith [ht.2, hδ_le_tau]⟩
          have hgu_nonneg : 0 ≤ g (t - tau) := by
            dsimp [g]
            have : 0 ≤ M := by linarith
            positivity
          have hup_nonneg : 0 ≤ u ^ p := Real.rpow_nonneg hu'.1 p
          rw [Real.norm_eq_abs, abs_sub_le_iff, abs_of_nonneg hu'.1]
          have hup : u ^ p ≤ B ^ p := Real.rpow_le_rpow hu'.1 hu'.2 (le_of_lt hp0)
          have hgu : g (t - tau) ≤ C' := hC' (t - tau) hdel
          have hLval : ((L : ℝ≥0) : ℝ) = B ^ p + C' := rfl
          rw [hLval]
          constructor <;> linarith
        mul_max_le := by
          have hmax : max ((T + δ) - T) (T - T) = δ := by
            simp [le_of_lt hδ_pos]
          rw [hmax]
          have hδ_bound : δ ≤ (r₀ : ℝ) / ((L : ℝ) + 1) := min_le_right _ _
          have hL1 : (0 : ℝ) < (L : ℝ) + 1 := by positivity
          have hmul : (L : ℝ) * δ ≤ (r₀ : ℝ) := by
            calc (L : ℝ) * δ ≤ (L : ℝ) * ((r₀ : ℝ) / ((L : ℝ) + 1)) :=
                  mul_le_mul_of_nonneg_left hδ_bound (NNReal.coe_nonneg L)
              _ = ((L : ℝ) / ((L : ℝ) + 1)) * (r₀ : ℝ) := by ring
              _ ≤ 1 * (r₀ : ℝ) := by
                  gcongr
                  rw [div_le_one hL1]
                  linarith
              _ = (r₀ : ℝ) := one_mul _
          simp only [NNReal.coe_zero, sub_zero]
          exact hmul }
  obtain ⟨α, hαT, hα_der⟩ := hpl.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  have hα_cont : ContinuousOn α (Icc T (T + δ)) := fun t ht ↦
    (hα_der t ht).continuousWithinAt
  exact ⟨δ, hδ_pos, hδ_le_tau, α, hαT, hα_cont, hα_der⟩

private lemma exists_delaySol_init {p q M tau : ℝ} {phi : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_cont : ContinuousOn phi (Icc (-tau) 0))
    (hphi_M : phi 0 ≥ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ y : ℝ → ℝ, IsPowerDelaySol p q M tau phi y δ := by
  obtain ⟨δ, hδ_pos, hδ_le_tau, α, hα0, hα_cont, hα_der⟩ :=
    exists_picard_step (T := 0) le_rfl htau hM hq hp hphi_cont (lt_of_lt_of_le hM hphi_M)
  have hα_cont' : ContinuousOn α (Icc 0 δ) := by simpa using hα_cont
  have hα_der' : ∀ t ∈ Icc 0 δ,
      HasDerivWithinAt α (|α t| ^ p - M * |phi (t - tau)| ^ q) (Icc 0 δ) t := by
    simpa using hα_der
  let y : ℝ → ℝ := fun t ↦ if t < 0 then phi t else α t
  refine ⟨δ, hδ_pos, y, (isPowerDelaySol_def p q M tau phi y δ).mpr ⟨hδ_pos, ?_, ?_, ?_⟩⟩
  · intro θ hθ
    rcases lt_or_eq_of_le hθ.2 with hlt | rfl
    · simp [y, hlt]
    · simp [y, hα0]
  · have hunion' : Ico (-tau) δ ⊆ Icc (-tau) 0 ∪ Icc 0 δ := fun t ht ↦ by
      rcases le_or_gt t 0 with hle | hgt
      · exact Or.inl ⟨ht.1, hle⟩
      · exact Or.inr ⟨le_of_lt hgt, le_of_lt ht.2⟩
    refine (ContinuousOn.union_of_isClosed ?_ ?_ isClosed_Icc isClosed_Icc).mono hunion'
    · refine hphi_cont.congr fun t ht ↦ ?_
      rcases lt_or_eq_of_le ht.2 with hlt | rfl
      · simp [y, hlt]
      · simp [y, hα0]
    · refine hα_cont'.congr fun t ht ↦ ?_
      simp [y, not_lt_of_ge ht.1]
  · intro t ht
    have hmem : t ∈ Icc 0 δ := ⟨ht.1, le_of_lt ht.2⟩
    have hd : HasDerivWithinAt α (|α t| ^ p - M * |phi (t - tau)| ^ q) (Ici 0 ∩ Iio δ) t :=
      (hα_der' t hmem).mono fun s hs ↦ ⟨hs.1, le_of_lt hs.2⟩
    have hcongr : EqOn y α (Ici 0 ∩ Iio δ) := fun s hs ↦ by simp [y, not_lt_of_ge hs.1]
    have hdel : y (t - tau) = phi (t - tau) := by
      have hlt : t - tau < 0 := by linarith [ht.2, hδ_le_tau]
      simp [y, hlt]
    have hyt : y t = α t := by simp [y, not_lt_of_ge ht.1]
    rw [hyt, hdel]
    have hd' : HasDerivWithinAt y (|α t| ^ p - M * |phi (t - tau)| ^ q) (Ici 0 ∩ Iio δ) t :=
      hd.congr hcongr hyt
    exact hd'.mono_of_mem_nhdsWithin (inter_mem_nhdsWithin (Ici 0) (Iio_mem_nhds ht.2))

private lemma exists_delaySol_extend {p q M tau T : ℝ} {phi y : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p))
    (hsol : IsPowerDelaySol p q M tau phi y T)
    (hbdd : BddAbove (y '' Ico 0 T)) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ yext : ℝ → ℝ, IsPowerDelaySol p q M tau phi yext (T + δ) := by
  obtain ⟨hp0, _, _, hphi0_pos, _, _, _⟩ :=
    initial_rpow_bounds htau hM hp hphi_le hphi_M hphi_neg_tau
  have hmono := delaySol_strictMonoOn htau hM hq hp hphi_le hphi_M hphi_neg_tau hsol
  have hge := delaySol_ge_phi_zero htau hM hq hp hphi_le hphi_M hphi_neg_tau hsol
  obtain ⟨hT, hy_init, hy_cont, hy_deriv⟩ := (isPowerDelaySol_def p q M tau phi y T).mp hsol
  have hne : (y '' Ico 0 T).Nonempty := ⟨y 0, 0, ⟨le_rfl, hT⟩, rfl⟩
  let yT : ℝ := sSup (y '' Ico 0 T)
  have hy_le_yT : ∀ t ∈ Ico 0 T, y t ≤ yT := fun t ht ↦ le_csSup hbdd ⟨t, ht, rfl⟩
  have hyT_pos : 0 < yT :=
    lt_of_lt_of_le hphi0_pos (le_trans (hge 0 ⟨le_rfl, hT⟩) (hy_le_yT 0 ⟨le_rfl, hT⟩))
  have hy_tendsto : Tendsto y (nhdsWithin T (Iio T)) (𝓝 yT) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self yT hε)
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with s hs
    have hs_mem : s ∈ Ico 0 T := ⟨le_trans ht₀.1 (le_of_lt hs.1), hs.2⟩
    have h1 : y t₀ ≤ y s := hmono.monotoneOn ht₀ hs_mem (le_of_lt hs.1)
    have h2 : y s ≤ yT := hy_le_yT s hs_mem
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  let ybar : ℝ → ℝ := fun t ↦ if t < T then y t else yT
  have hybar_T : ybar T = yT := by simp [ybar]
  have hybar_cont : ContinuousOn ybar (Icc (-tau) T) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt | ht_eq
    · have hev : ybar =ᶠ[nhdsWithin t (Icc (-tau) T)] y := by
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with s hs
        simp [ybar, show s < T from hs]
      have hcy : ContinuousWithinAt y (Icc (-tau) T) t :=
        (hy_cont t ⟨ht.1, hlt⟩).mono_of_mem_nhdsWithin
          (mem_nhdsWithin.mpr ⟨Iio T, isOpen_Iio, hlt, fun s hs ↦ ⟨hs.2.1, hs.1⟩⟩)
      exact hcy.congr_of_eventuallyEq hev (by simp [ybar, hlt])
    · rw [ht_eq, ContinuousWithinAt, hybar_T]
      have hsub : Icc (-tau) T ⊆ insert T (Iio T) := fun s hs ↦ by
        rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · exact Or.inr hlt
        · exact Or.inl rfl
      refine Tendsto.mono_left ?_ (nhdsWithin_mono T hsub)
      rw [nhdsWithin_insert]
      refine Tendsto.sup ?_ ?_
      · simpa [ybar] using tendsto_pure_nhds ybar T
      · refine hy_tendsto.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s hs
        simp [ybar, show s < T from hs]
  obtain ⟨δ, hδ_pos, hδ_le_tau, α, hαT, hα_cont, hα_der⟩ :=
    exists_picard_step (le_of_lt hT) htau hM hq hp hybar_cont (by rw [hybar_T]; exact hyT_pos)
  rw [hybar_T] at hαT
  let yext : ℝ → ℝ := fun t ↦ if t < T then ybar t else α t
  have hyext_eq_y : ∀ t ∈ Ico (-tau) T, yext t = y t := fun t ht ↦ by
    simp [yext, ybar, ht.2]
  have hyext_eq_ybar : ∀ t ∈ Icc (-tau) T, yext t = ybar t := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.2 with hlt | rfl
    · simp [yext, hlt]
    · simp [yext, ybar, hαT]
  have hyext_eq_α : ∀ t ∈ Icc T (T + δ), yext t = α t := fun t ht ↦ by
    rcases lt_or_eq_of_le ht.1 with hgt | rfl
    · simp [yext, not_lt_of_gt hgt]
    · simp [yext, hαT]
  refine ⟨δ, hδ_pos, yext, (isPowerDelaySol_def p q M tau phi yext (T + δ)).mpr
    ⟨by linarith, ?_, ?_, ?_⟩⟩
  · intro θ hθ
    rw [hyext_eq_y θ ⟨hθ.1, lt_of_le_of_lt hθ.2 hT⟩, hy_init θ hθ]
  · have hunion : Ico (-tau) (T + δ) ⊆ Icc (-tau) T ∪ Icc T (T + δ) := fun t ht ↦ by
      rcases le_or_gt t T with hle | hgt
      · exact Or.inl ⟨ht.1, hle⟩
      · exact Or.inr ⟨le_of_lt hgt, le_of_lt ht.2⟩
    exact (ContinuousOn.union_of_isClosed (hybar_cont.congr hyext_eq_ybar)
      (hα_cont.congr hyext_eq_α) isClosed_Icc isClosed_Icc).mono hunion
  · intro t ht
    rcases lt_trichotomy t T with hlt | ht_eq | hgt
    · have hev : yext =ᶠ[𝓝 t] y := by
        filter_upwards [Iio_mem_nhds hlt] with s hs
        simp [yext, ybar, show s < T from hs]
      have hdel : yext (t - tau) = y (t - tau) :=
        hyext_eq_y (t - tau) ⟨by linarith [ht.1], by linarith⟩
      rw [hyext_eq_y t ⟨by linarith [ht.1], hlt⟩, hdel]
      exact (hy_deriv t ⟨ht.1, hlt⟩).congr_of_eventuallyEq (hev.filter_mono nhdsWithin_le_nhds)
        (hyext_eq_y t ⟨by linarith [ht.1], hlt⟩)
    · rw [ht_eq]
      have hT_del_mem : T - tau ∈ Icc (-tau) T := ⟨by linarith, by linarith⟩
      have hright : HasDerivWithinAt yext (|yext T| ^ p - M * |yext (T - tau)| ^ q) (Ici T) T := by
        have hcongr : EqOn yext α (Ici T ∩ Iio (T + δ)) := fun s hs ↦
          hyext_eq_α s ⟨hs.1, le_of_lt hs.2⟩
        have hd' : HasDerivWithinAt α (|α T| ^ p - M * |ybar (T - tau)| ^ q)
            (Ici T ∩ Iio (T + δ)) T :=
          (hα_der T ⟨le_rfl, by linarith⟩).mono (fun s hs ↦ ⟨hs.1, le_of_lt hs.2⟩)
        have hdel : yext (T - tau) = ybar (T - tau) := hyext_eq_ybar (T - tau) hT_del_mem
        rw [hyext_eq_α T ⟨le_rfl, by linarith⟩, hdel]
        exact (hd'.congr hcongr (by simp [yext, hαT])).mono_of_mem_nhdsWithin
          (inter_mem_nhdsWithin (Ici T) (Iio_mem_nhds (by linarith)))
      have hleft : HasDerivWithinAt yext (|yext T| ^ p - M * |yext (T - tau)| ^ q) (Iic T) T := by
        let frhs : ℝ → ℝ := fun s ↦ |ybar s| ^ p - M * |ybar (s - tau)| ^ q
        have hfrhs_cont : ContinuousOn frhs (Icc 0 T) := by
          have hybar0 : ContinuousOn ybar (Icc 0 T) :=
            hybar_cont.mono (Icc_subset_Icc_left (by linarith))
          have hdel_cont : ContinuousOn (fun s ↦ ybar (s - tau)) (Icc 0 T) :=
            hybar_cont.comp (continuous_id.sub continuous_const).continuousOn
              (fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩)
          exact ((hybar0.norm).rpow_const (fun _ _ ↦ Or.inr (le_of_lt hp0))).sub
            (continuousOn_const.mul ((hdel_cont.norm).rpow_const
              (fun _ _ ↦ Or.inr (le_of_lt hq))))
        have hfrhs_T : frhs T = |yext T| ^ p - M * |yext (T - tau)| ^ q := by
          dsimp [frhs]
          rw [hyext_eq_ybar T ⟨by linarith, le_rfl⟩, hyext_eq_ybar (T - tau) hT_del_mem]
        rw [← hfrhs_T, hasDerivWithinAt_iff_tendsto_slope, Iic_sdiff_right, Metric.tendsto_nhds]
        intro ε hε
        have hcontT := (hfrhs_cont T ⟨le_of_lt hT, le_rfl⟩).tendsto
        rw [Metric.tendsto_nhds] at hcontT
        obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.mem_nhdsWithin_iff.mp (hcontT ε hε)
        let δ₂ : ℝ := min T δ₁
        have hδ₂_pos : 0 < δ₂ := lt_min hT hδ₁_pos
        filter_upwards [Ioo_mem_nhdsLT (sub_lt_self T hδ₂_pos)] with s hs
        have hs_pos : 0 < s := by linarith [hs.1, min_le_left T δ₁]
        have hs_lt_T : s < T := hs.2
        have hyext_cont_Icc : ContinuousOn yext (Icc s T) :=
          (hybar_cont.congr hyext_eq_ybar).mono (Icc_subset_Icc_left (by linarith))
        have hyext_der_Ioo : ∀ c ∈ Ioo s T, HasDerivAt yext (frhs c) c := by
          intro c hc
          have hc_mem : c ∈ Ico 0 T := ⟨by linarith [hc.1], hc.2⟩
          have hev : yext =ᶠ[𝓝 c] y := by
            filter_upwards [Iio_mem_nhds hc.2] with u hu
            simp [yext, ybar, show u < T from hu]
          have hd : HasDerivAt y (|y c| ^ p - M * |y (c - tau)| ^ q) c :=
            (hy_deriv c hc_mem).hasDerivAt (Ici_mem_nhds (by linarith [hc.1]))
          have hfc : frhs c = |y c| ^ p - M * |y (c - tau)| ^ q := by
            dsimp [frhs, ybar]
            rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hc.2 hnot),
              ite_eq_left_iff.mpr (fun hnot ↦ absurd (by linarith [hc.2] : c - tau < T) hnot)]
          rw [hfc]
          exact hd.congr_of_eventuallyEq hev
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope yext frhs hs_lt_T
          hyext_cont_Icc hyext_der_Ioo
        have hc_in : c ∈ Icc 0 T := ⟨by linarith [hc_mem.1], le_of_lt hc_mem.2⟩
        have hc_dist : dist c T < δ₁ := by
          rw [Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [hc_mem.1, hc_mem.2, hs.1, min_le_right T δ₁]
        have hfc_dist : dist (frhs c) (frhs T) < ε := hδ₁ ⟨Metric.mem_ball.mpr hc_dist, hc_in⟩
        rw [slope_def_field]
        have hslope : (yext s - yext T) / (s - T) = frhs c := by
          calc (yext s - yext T) / (s - T) = (yext T - yext s) / (T - s) := by
                rw [← neg_sub (yext T) (yext s), ← neg_sub T s, neg_div_neg_eq]
            _ = frhs c := hc_eq.symm
        rwa [hslope]
      have hunion_at := hleft.union hright
      rw [Iic_union_Ici] at hunion_at
      exact (hunion_at.hasDerivAt univ_mem).hasDerivWithinAt
    · have hev : yext =ᶠ[𝓝 t] α := by
        filter_upwards [Ioi_mem_nhds hgt] with s hs
        simp [yext, not_lt_of_gt hs]
      have hd : HasDerivAt α (|α t| ^ p - M * |ybar (t - tau)| ^ q) t :=
        (hα_der t ⟨le_of_lt hgt, le_of_lt ht.2⟩).hasDerivAt (Icc_mem_nhds hgt ht.2)
      have hdel : yext (t - tau) = ybar (t - tau) :=
        hyext_eq_ybar (t - tau) ⟨by linarith [hδ_le_tau], by linarith [ht.2]⟩
      rw [hyext_eq_α t ⟨le_of_lt hgt, le_of_lt ht.2⟩, hdel]
      exact (hd.congr_of_eventuallyEq hev).hasDerivWithinAt

/-! ### Osgood Upper Bound and Existence of Maximal Solution -/

private lemma delaySol_time_le_of_gt_tau {p q M tau T : ℝ} {phi y : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p))
    (hsol : IsPowerDelaySol p q M tau phi y T)
    (htauT : tau < T) :
    let c₀ := 1 - M * (y tau) ^ (-(p - q))
    0 < c₀ ∧ T ≤ tau + (y tau) ^ (1 - p) / ((p - 1) * c₀) := by
  obtain ⟨hp0, h1p, hqp, hphi0_pos, _, _, hMle⟩ :=
    initial_rpow_bounds htau hM hp hphi_le hphi_M hphi_neg_tau
  have hmono := delaySol_strictMonoOn htau hM hq hp hphi_le hphi_M hphi_neg_tau hsol
  obtain ⟨_, hy_init, hy_cont, hy_deriv⟩ := (isPowerDelaySol_def p q M tau phi y T).mp hsol
  have hytau_gt : phi 0 < y tau := by
    rw [← hy_init 0 ⟨by linarith, le_rfl⟩]
    exact hmono ⟨le_rfl, by linarith⟩ ⟨le_of_lt htau, htauT⟩ htau
  have hytau_pos : 0 < y tau := lt_trans hphi0_pos hytau_gt
  have hpq_pos : 0 < p - q := sub_pos.mpr hqp
  have hp1_pos : 0 < p - 1 := sub_pos.mpr h1p
  have hM_lt : M < (y tau) ^ (p - q) :=
    lt_of_le_of_lt hMle (Real.rpow_lt_rpow (le_of_lt hphi0_pos) hytau_gt hpq_pos)
  set c₀ : ℝ := 1 - M * (y tau) ^ (-(p - q))
  have hc₀_pos : 0 < c₀ := by
    dsimp [c₀]
    have hprod : M * (y tau) ^ (-(p - q)) < 1 := by
      calc M * (y tau) ^ (-(p - q))
          < (y tau) ^ (p - q) * (y tau) ^ (-(p - q)) :=
            mul_lt_mul_of_pos_right hM_lt (Real.rpow_pos_of_pos hytau_pos _)
        _ = 1 := by
            rw [← Real.rpow_add hytau_pos, add_neg_cancel, Real.rpow_zero]
    linarith
  refine ⟨hc₀_pos, ?_⟩
  have hdiff_ineq : ∀ s ∈ Ico tau T,
      c₀ * (y s) ^ p ≤ |y s| ^ p - M * |y (s - tau)| ^ q := by
    intro s hs
    have hs0 : s ∈ Ico 0 T := ⟨le_trans (le_of_lt htau) hs.1, hs.2⟩
    have hdel0 : s - tau ∈ Ico 0 T := ⟨sub_nonneg.mpr hs.1, by linarith [hs.2]⟩
    have hys_ge_tau : y tau ≤ y s := hmono.monotoneOn ⟨le_of_lt htau, htauT⟩ hs0 hs.1
    have hys_pos : 0 < y s := lt_of_lt_of_le hytau_pos hys_ge_tau
    have hdel_le_ys : y (s - tau) ≤ y s := hmono.monotoneOn hdel0 hs0 (by linarith)
    have hdel_pos : 0 < y (s - tau) := by
      have hy0 : y 0 = phi 0 := hy_init 0 ⟨by linarith, le_rfl⟩
      calc 0 < phi 0 := hphi0_pos
        _ = y 0 := hy0.symm
        _ ≤ y (s - tau) := hmono.monotoneOn ⟨le_rfl, by linarith⟩ hdel0 hdel0.1
    rw [abs_of_pos hys_pos, abs_of_pos hdel_pos]
    have hrpow_neg : (y s) ^ (-(p - q)) ≤ (y tau) ^ (-(p - q)) :=
      Real.rpow_le_rpow_of_nonpos hytau_pos hys_ge_tau (by linarith)
    have hrpow_q : (y (s - tau)) ^ q ≤ (y s) ^ q :=
      Real.rpow_le_rpow (le_of_lt hdel_pos) hdel_le_ys (le_of_lt hq)
    have hM0 : 0 ≤ M := le_of_lt hM
    have hsplit_q : (y s) ^ q = (y s) ^ (-(p - q)) * (y s) ^ p := by
      rw [← Real.rpow_add hys_pos]
      ring_nf
    have hbound : M * (y (s - tau)) ^ q ≤ (1 - c₀) * (y s) ^ p := by
      calc M * (y (s - tau)) ^ q
          ≤ M * (y s) ^ q := mul_le_mul_of_nonneg_left hrpow_q hM0
        _ = M * (y s) ^ (-(p - q)) * (y s) ^ p := by rw [hsplit_q]; ring
        _ ≤ M * (y tau) ^ (-(p - q)) * (y s) ^ p :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hrpow_neg hM0)
              (Real.rpow_nonneg (le_of_lt hys_pos) p)
        _ = (1 - c₀) * (y s) ^ p := by dsimp [c₀]; ring
    linarith
  have ht_lt : ∀ t ∈ Ico tau T, t < tau + (y tau) ^ (1 - p) / ((p - 1) * c₀) := by
    intro t ht
    let g : ℝ → ℝ := fun s ↦ (y s) ^ (1 - p) + (p - 1) * c₀ * s
    have hg_anti : AntitoneOn g (Icc tau t) := by
      have hg_cont : ContinuousOn g (Icc tau t) := by
        have hy_sub : ContinuousOn y (Icc tau t) :=
          hy_cont.mono (Icc_subset_Ico (by linarith) ht.2)
        refine (hy_sub.rpow_const fun s hs ↦ Or.inl ?_).add
          (continuousOn_const.mul continuousOn_id)
        exact ne_of_gt (lt_of_lt_of_le hytau_pos
          (hmono.monotoneOn ⟨le_of_lt htau, htauT⟩ ⟨le_trans (le_of_lt htau) hs.1,
            lt_of_le_of_lt hs.2 ht.2⟩ hs.1))
      have hg_diff : DifferentiableOn ℝ g (interior (Icc tau t)) := by
        intro s hs
        rw [interior_Icc] at hs
        have hs_mem : s ∈ Ico tau T := ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩
        have hys_pos : 0 < y s := lt_of_lt_of_le hytau_pos
          (hmono.monotoneOn ⟨le_of_lt htau, htauT⟩ ⟨le_trans (le_of_lt htau) hs_mem.1, hs_mem.2⟩
            hs_mem.1)
        have hdy : HasDerivAt y (|y s| ^ p - M * |y (s - tau)| ^ q) s :=
          (hy_deriv s ⟨le_trans (le_of_lt htau) hs_mem.1, hs_mem.2⟩).hasDerivAt
            (Ici_mem_nhds (lt_trans htau hs.1))
        have hr := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (ne_of_gt hys_pos))).comp s hdy
        have hl := (hasDerivAt_id s).const_mul ((p - 1) * c₀)
        exact (hr.add hl).differentiableAt.differentiableWithinAt
      refine antitoneOn_of_deriv_nonpos (convex_Icc tau t) hg_cont hg_diff ?_
      intro s hs
      rw [interior_Icc] at hs
      have hs_mem : s ∈ Ico tau T := ⟨le_of_lt hs.1, lt_trans hs.2 ht.2⟩
      have hys_pos : 0 < y s := lt_of_lt_of_le hytau_pos
        (hmono.monotoneOn ⟨le_of_lt htau, htauT⟩ ⟨le_trans (le_of_lt htau) hs_mem.1, hs_mem.2⟩
          hs_mem.1)
      have hdy : HasDerivAt y (|y s| ^ p - M * |y (s - tau)| ^ q) s :=
        (hy_deriv s ⟨le_trans (le_of_lt htau) hs_mem.1, hs_mem.2⟩).hasDerivAt
          (Ici_mem_nhds (lt_trans htau hs.1))
      have hdg : HasDerivAt g
          ((1 - p) * (y s) ^ ((1 - p) - 1) * (|y s| ^ p - M * |y (s - tau)| ^ q) +
            (p - 1) * c₀) s := by
        have hr := (Real.hasDerivAt_rpow_const (p := 1 - p) (Or.inl (ne_of_gt hys_pos))).comp s hdy
        have hl := (hasDerivAt_id s).const_mul ((p - 1) * c₀)
        have hadd := hr.add hl
        rw [mul_one] at hadd
        exact hadd
      rw [hdg.deriv]
      have hexp : (1 - p) - 1 = -p := by ring
      rw [hexp]
      have hneg_fac : (1 - p) * (y s) ^ (-p) ≤ 0 := by
        have : 0 < (y s) ^ (-p) := Real.rpow_pos_of_pos hys_pos _
        nlinarith
      have hstep1 : (1 - p) * (y s) ^ (-p) * (|y s| ^ p - M * |y (s - tau)| ^ q) ≤
          (1 - p) * (y s) ^ (-p) * (c₀ * (y s) ^ p) :=
        mul_le_mul_of_nonpos_left (hdiff_ineq s hs_mem) hneg_fac
      have hcancel : (1 - p) * (y s) ^ (-p) * (c₀ * (y s) ^ p) + (p - 1) * c₀ = 0 := by
        calc (1 - p) * (y s) ^ (-p) * (c₀ * (y s) ^ p) + (p - 1) * c₀
            = (1 - p) * c₀ * ((y s) ^ (-p) * (y s) ^ p) + (p - 1) * c₀ := by ring
          _ = (1 - p) * c₀ * 1 + (p - 1) * c₀ := by
              rw [← Real.rpow_add hys_pos, neg_add_cancel, Real.rpow_zero]
          _ = 0 := by ring
      linarith
    have hgtau := hg_anti ⟨le_rfl, ht.1⟩ ⟨ht.1, le_rfl⟩ ht.1
    dsimp [g] at hgtau
    have hyt_rpow_pos : 0 < (y t) ^ (1 - p) := Real.rpow_pos_of_pos
      (lt_of_lt_of_le hytau_pos (hmono.monotoneOn ⟨le_of_lt htau, htauT⟩
        ⟨le_trans (le_of_lt htau) ht.1, ht.2⟩ ht.1)) _
    have hden_pos : 0 < (p - 1) * c₀ := mul_pos hp1_pos hc₀_pos
    have hdiv_lt : t - tau < (y tau) ^ (1 - p) / ((p - 1) * c₀) :=
      (lt_div_iff₀ hden_pos).mpr (by linarith)
    linarith
  by_contra! hT_gt
  let B : ℝ := tau + (y tau) ^ (1 - p) / ((p - 1) * c₀)
  let tmid : ℝ := max tau ((B + T) / 2)
  have htmid_mem : tmid ∈ Ico tau T := ⟨le_max_left _ _, max_lt htauT (by linarith)⟩
  have htmid_ge : B ≤ tmid := le_trans (by linarith) (le_max_right _ _)
  exact not_lt_of_ge htmid_ge (ht_lt tmid htmid_mem)

private lemma exists_maximal_delaySol {p q M tau : ℝ} {phi : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_cont : ContinuousOn phi (Icc (-tau) 0))
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p)) :
    ∃ Tstar : ℝ, 0 < Tstar ∧ ∃ y : ℝ → ℝ, IsMaximalPowerDelaySol p q M tau phi y Tstar := by
  classical
  obtain ⟨δ₀, hδ₀_pos, y₀, hy₀⟩ := exists_delaySol_init htau hM hq hp hphi_cont hphi_M
  let E : Set ℝ := {T : ℝ | ∃ y : ℝ → ℝ, IsPowerDelaySol p q M tau phi y T}
  have hE_ne : E.Nonempty := ⟨δ₀, y₀, hy₀⟩
  have hE_bdd : BddAbove E := by
    by_cases hgt : ∃ T ∈ E, tau < T
    · obtain ⟨T₁, ⟨y₁, hy₁⟩, htauT₁⟩ := hgt
      obtain ⟨hc₀_pos, _⟩ :=
        delaySol_time_le_of_gt_tau htau hM hq hp hphi_le hphi_M hphi_neg_tau hy₁ htauT₁
      let c₀ : ℝ := 1 - M * (y₁ tau) ^ (-(p - q))
      let B : ℝ := tau + (y₁ tau) ^ (1 - p) / ((p - 1) * c₀)
      refine ⟨B, fun T hT ↦ ?_⟩
      rcases le_or_gt T tau with hle | htauT
      · have h1p : 1 < p := lt_of_le_of_lt (le_max_right q 1) hp
        have hytau_pos : 0 < y₁ tau := by
          obtain ⟨_, _, _, hphi0_pos, _, _, _⟩ :=
            initial_rpow_bounds htau hM hp hphi_le hphi_M hphi_neg_tau
          exact lt_of_lt_of_le hphi0_pos
            (delaySol_ge_phi_zero htau hM hq hp hphi_le hphi_M hphi_neg_tau hy₁ tau
              ⟨le_of_lt htau, htauT₁⟩)
        have hterm_pos : 0 < (y₁ tau) ^ (1 - p) / ((p - 1) * c₀) :=
          div_pos (Real.rpow_pos_of_pos hytau_pos _) (mul_pos (sub_pos.mpr h1p) hc₀_pos)
        linarith
      · obtain ⟨y, hy⟩ := hT
        have heq_tau : y tau = y₁ tau :=
          delaySol_eq_on_overlap htau hM hq hp hphi_le hphi_M hphi_neg_tau hy hy₁ tau
            ⟨by linarith, lt_min htauT htauT₁⟩
        have hbound := (delaySol_time_le_of_gt_tau htau hM hq hp hphi_le hphi_M hphi_neg_tau
          hy htauT).2
        dsimp [B, c₀]
        rwa [← heq_tau]
    · push Not at hgt
      exact ⟨tau, hgt⟩
  let Tstar : ℝ := sSup E
  have hTstar_pos : 0 < Tstar := lt_of_lt_of_le hδ₀_pos (le_csSup hE_bdd ⟨y₀, hy₀⟩)
  have hex_at : ∀ t < Tstar, ∃ T' y', IsPowerDelaySol p q M tau phi y' T' ∧ t < T' := by
    intro t ht
    obtain ⟨T', ⟨y', hy'⟩, htT'⟩ := exists_lt_of_lt_csSup hE_ne ht
    exact ⟨T', y', hy', htT'⟩
  let ystar : ℝ → ℝ := fun t ↦
    if h : ∃ T' y', IsPowerDelaySol p q M tau phi y' T' ∧ t < T' then
      Classical.choose (Classical.choose_spec h) t
    else phi t
  have hystar_eq : ∀ {T' : ℝ} {y' : ℝ → ℝ}, IsPowerDelaySol p q M tau phi y' T' →
      ∀ t ∈ Ico (-tau) T', ystar t = y' t := by
    intro T' y' hy' t ht
    have hex : ∃ T'' y'', IsPowerDelaySol p q M tau phi y'' T'' ∧ t < T'' :=
      ⟨T', y', hy', ht.2⟩
    dsimp [ystar]
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    set T'' := Classical.choose hex
    set y'' := Classical.choose (Classical.choose_spec hex)
    obtain ⟨hy'', htT''⟩ := Classical.choose_spec (Classical.choose_spec hex)
    exact delaySol_eq_on_overlap htau hM hq hp hphi_le hphi_M hphi_neg_tau hy'' hy' t
      ⟨ht.1, lt_min htT'' ht.2⟩
  refine ⟨Tstar, hTstar_pos, ystar, (isMaximalPowerDelaySol_def p q M tau phi ystar Tstar).mpr
    ⟨(isPowerDelaySol_def p q M tau phi ystar Tstar).mpr ⟨hTstar_pos, ?_, ?_, ?_⟩, ?_⟩⟩
  · intro θ hθ
    obtain ⟨T', y', hy', h0T'⟩ := hex_at 0 hTstar_pos
    rw [hystar_eq hy' θ ⟨hθ.1, lt_of_le_of_lt hθ.2 h0T'⟩,
      ((isPowerDelaySol_def p q M tau phi y' T').mp hy').2.1 θ hθ]
  · intro t ht
    obtain ⟨T', y', hy', htT'⟩ := hex_at t ht.2
    have hcont' : ContinuousWithinAt y' (Ico (-tau) Tstar) t := by
      have hc := ((isPowerDelaySol_def p q M tau phi y' T').mp hy').2.2.1 t ⟨ht.1, htT'⟩
      refine hc.mono_of_mem_nhdsWithin ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT'), self_mem_nhdsWithin] with s hs1 hs2
      exact ⟨hs2.1, hs1⟩
    have hev : ystar =ᶠ[nhdsWithin t (Ico (-tau) Tstar)] y' := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT'), self_mem_nhdsWithin] with s hs1 hs2
      exact hystar_eq hy' s ⟨hs2.1, hs1⟩
    exact hcont'.congr_of_eventuallyEq hev (hystar_eq hy' t ⟨ht.1, htT'⟩)
  · intro t ht
    obtain ⟨T', y', hy', htT'⟩ := hex_at t ht.2
    have hder' := ((isPowerDelaySol_def p q M tau phi y' T').mp hy').2.2.2 t ⟨ht.1, htT'⟩
    have hev : ystar =ᶠ[nhdsWithin t (Ici 0)] y' := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds htT'), self_mem_nhdsWithin] with s hs1 hs2
      have hs0 : 0 ≤ s := hs2
      exact hystar_eq hy' s ⟨by linarith, hs1⟩
    have hdel : ystar (t - tau) = y' (t - tau) :=
      hystar_eq hy' (t - tau) ⟨by linarith [ht.1], by linarith⟩
    rw [hystar_eq hy' t ⟨by linarith [ht.1], htT'⟩, hdel]
    exact hder'.congr_of_eventuallyEq hev (hystar_eq hy' t ⟨by linarith [ht.1], htT'⟩)
  · intro T' y' hy'
    exact le_csSup hE_bdd ⟨y', hy'⟩

/-! ### Finite-Time Blow-Up of Any Maximal Solution -/

private lemma blowup_of_isMaximalPowerDelaySol {p q M tau Tstar : ℝ} {phi y : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p))
    (hmax : IsMaximalPowerDelaySol p q M tau phi y Tstar) :
    Tendsto y (nhdsWithin Tstar (Iio Tstar)) atTop ∧ LimsupBlowsUpAt y Tstar := by
  obtain ⟨hsol, hsup⟩ := (isMaximalPowerDelaySol_def p q M tau phi y Tstar).mp hmax
  have hunbdd : ¬ BddAbove (y '' Ico 0 Tstar) := by
    intro hbdd
    obtain ⟨δ, hδ_pos, yext, hyext⟩ :=
      exists_delaySol_extend htau hM hq hp hphi_le hphi_M hphi_neg_tau hsol hbdd
    linarith [hsup (Tstar + δ) yext hyext]
  have hmono := delaySol_strictMonoOn htau hM hq hp hphi_le hphi_M hphi_neg_tau hsol
  have htend : Tendsto y (nhdsWithin Tstar (Iio Tstar)) atTop := by
    rw [Filter.tendsto_atTop]
    intro B
    have hnot_ub : ¬ (∀ x ∈ y '' Ico 0 Tstar, x ≤ B) := fun h ↦ hunbdd ⟨B, h⟩
    push Not at hnot_ub
    obtain ⟨_, ⟨t₀, ht₀, rfl⟩, ht₀_gt⟩ := hnot_ub
    filter_upwards [Ioo_mem_nhdsLT ht₀.2] with s hs
    have hs_mem : s ∈ Ico 0 Tstar := ⟨le_trans ht₀.1 (le_of_lt hs.1), hs.2⟩
    exact le_of_lt (lt_of_lt_of_le ht₀_gt (hmono.monotoneOn ht₀ hs_mem (le_of_lt hs.1)))
  exact ⟨htend, limsupBlowsUpAt_of_tendsto_atTop htend⟩

/-! ### Main Theorems (`thm:l1k` and Proposition `eq:d13`) -/

/-- Existence of a maximal solution and finite-time blow-up for the delay differential equation
$y'(t) = |y(t)|^p - M |y(t - \tau)|^q$ (`thm:l1k`, `sn-article.tex:414-430, 1099-1146`).

Under $\tau > 0$, $M > 0$, $q > 0$, $p > \max(q, 1)$, and continuous initial history
$\phi \in C([-\tau, 0])$ satisfying $\phi(0) \ge M^{1/p}|\phi(t)|^{q/p}$ on $[-\tau, 0]$,
$\phi(0) \ge M$, and $\phi(0) > M^{1/p}|\phi(-\tau)|^{q/p}$, there exists a maximal solution
$(T^*, y)$ with $0 < T^* < \infty$, and for every maximal solution $(T^*, y)$,
$y(t) \to +\infty$ and $\limsup_{t \nearrow T^*} |y(t)| = +\infty$. -/
theorem delay_power_blowup_with_coeff {p q M tau : ℝ} {phi : ℝ → ℝ}
    (htau : 0 < tau) (hM : 0 < M) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_cont : ContinuousOn phi (Icc (-tau) 0))
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ M ^ (1 / p) * |phi t| ^ (q / p))
    (hphi_M : phi 0 ≥ M)
    (hphi_neg_tau : phi 0 > M ^ (1 / p) * |phi (-tau)| ^ (q / p)) :
    (∃ Tstar y, 0 < Tstar ∧ IsMaximalPowerDelaySol p q M tau phi y Tstar) ∧
      ∀ Tstar y, IsMaximalPowerDelaySol p q M tau phi y Tstar →
        Tendsto y (nhdsWithin Tstar (Iio Tstar)) atTop ∧ LimsupBlowsUpAt y Tstar := by
  refine ⟨?_, ?_⟩
  · obtain ⟨Tstar, hTstar, y, hmax⟩ :=
      exists_maximal_delaySol htau hM hq hp hphi_cont hphi_le hphi_M hphi_neg_tau
    exact ⟨Tstar, y, hTstar, hmax⟩
  · intro Tstar y hmax
    exact blowup_of_isMaximalPowerDelaySol htau hM hq hp hphi_le hphi_M hphi_neg_tau hmax

/-- Finite-time blow-up for the unit-coefficient nonlinear delay differential equation
$y'(t) = |y(t)|^p - |y(t - \tau)|^q$ (Proposition `eq:d13`, `sn-article.tex:400-412`,
due to Ezzinbi and Jazar).

Specializes `delay_power_blowup_with_coeff` to $M = 1$. -/
theorem delay_power_blowup_unit_coeff {p q tau : ℝ} {phi : ℝ → ℝ}
    (htau : 0 < tau) (hq : 0 < q) (hp : max q 1 < p)
    (hphi_cont : ContinuousOn phi (Icc (-tau) 0))
    (hphi_le : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ |phi t| ^ (q / p))
    (hphi_one : phi 0 ≥ 1)
    (hphi_neg_tau : phi 0 > |phi (-tau)| ^ (q / p)) :
    (∃ Tstar y, 0 < Tstar ∧ IsMaximalPowerDelaySol p q 1 tau phi y Tstar) ∧
      ∀ Tstar y, IsMaximalPowerDelaySol p q 1 tau phi y Tstar →
        Tendsto y (nhdsWithin Tstar (Iio Tstar)) atTop ∧ LimsupBlowsUpAt y Tstar := by
  have hphi_le' : ∀ t ∈ Icc (-tau) 0, phi 0 ≥ (1 : ℝ) ^ (1 / p) * |phi t| ^ (q / p) := by
    intro t ht
    rw [Real.one_rpow, one_mul]
    exact hphi_le t ht
  have hphi_neg_tau' : phi 0 > (1 : ℝ) ^ (1 / p) * |phi (-tau)| ^ (q / p) := by
    rw [Real.one_rpow, one_mul]
    exact hphi_neg_tau
  exact delay_power_blowup_with_coeff
    htau zero_lt_one hq hp hphi_cont hphi_le' hphi_one hphi_neg_tau'

end Papers.arxiv_2310_03058
