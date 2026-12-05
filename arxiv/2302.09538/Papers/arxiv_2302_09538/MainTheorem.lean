module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Evgeniya Burtseva, Lech Maligranda, "A new
   result on boundedness of the Riesz potential in central Morrey-Orlicz spaces",
   arXiv:2302.09538, https://arxiv.org/abs/2302.09538. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09538.Conditions

import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Boundedness of the Riesz Potential in Central Morrey–Orlicz Spaces (Theorem 1)

This module formalizes the main strong and weak boundedness theorems (`theorem1_i`,
`theorem1_ii`) for the Riesz potential `I_α` between central Morrey–Orlicz spaces under integral
conditions `(1)` (`CondPhi14`) and `(2')` (`CondOrlicz15_2`), together with an unconditional
joint-hypothesis witness (`theorem1_nonvacuity_witness`), proved under standard Lean axioms.

## Main declarations

* **Main boundedness theorems**: `theorem1_i` (strong boundedness `M^{Φ, λ}(0) → M^{Ψ, μ}(0)`
  assuming `Φ* ∈ Δ₂`), `theorem1_ii` (weak boundedness `M^{Φ, λ}(0) → WM^{Ψ, μ}(0)` without
  `Δ₂` assumptions), and `theorem1_nonvacuity_witness`.

## Source correspondence

Corresponds to `main.tex`, Section 2 (`\label{th_bound}` and its
proof via decomposition `B_r = B_r^1 ∪ B_r^2` at lines 307–529).

## Formalization Notes

None in this module.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section Theorem1

private lemma rieszPotentialReal_bound_B1 {n : ℕ} {α lam mu C₁ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1) (hmu0 : 0 ≤ mu) (hmu1 : mu < 1)
    (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {K₀ K : ℝ≥0} (hK₀_pos : 0 < K₀) (hK_pos : 0 < K)
    (hf_meas : AEStronglyMeasurable f volume)
    (hf_norm : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤ (K : ℝ≥0∞))
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r)
    (hx_fin : TauCeti.maximalFunction volume f x < ∞)
    (hx_B1 : ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (K₀ * K)) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (lam - 1)) :
    ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (2 * constC7 n α C₁ K₀ * K)) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (mu - 1) := by
  have h2r : 0 < 2 * r := mul_pos zero_lt_two hr
  set Vr_real := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal
  set Vr2_real := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))).toReal
  have hVr_pos := ball_volume_toReal_pos (n := n) hr
  have hVr2_pos := ball_volume_toReal_pos (n := n) h2r
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁.1
  have hC₇_pos := constC7_pos (n := n) (α := α) hC₁_pos K₀
  have hPsi_nn := Ψ.inv_nonneg (Vr2_real ^ (mu - 1))
  have hPhi_r_nn := Φ.inv_nonneg (Vr_real ^ (lam - 1))
  have hM_le : (TauCeti.maximalFunction volume f x).toReal ≤
      (K₀ : ℝ) * (K : ℝ) * Φ.inv (Vr_real ^ (lam - 1)) := by
    have h1 : ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (K₀ * K)) ≤
        ENNReal.ofReal (Vr_real ^ (lam - 1)) := hx_B1.trans_eq (by
      rw [← ENNReal.ofReal_toReal measure_ball_lt_top.ne, ENNReal.ofReal_rpow_of_pos hVr_pos])
    rw [ofRealYoung_apply, NNReal.coe_div, NNReal.coe_mul, coe_nnNorm,
      Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hVr_pos.le _)] at h1
    exact (div_le_iff₀' (mul_pos (NNReal.coe_pos.2 hK₀_pos) (NNReal.coe_pos.2 hK_pos))).1
      ((Φ.le_inv_iff (Real.rpow_nonneg hVr_pos.le _)
        (div_nonneg ENNReal.toReal_nonneg (by positivity))).2 h1)
  have hcond_u :
      Vr_real ^ (α / n) * Φ.inv (Vr_real ^ (lam - 1)) ≤ 4 * C₁ * Ψ.inv (Vr_real ^ (mu - 1)) := by
    have h2lam : (1 / 4 : ℝ) ≤ 2 ^ (lam - 1) * Real.log 2 := by
      have h1 : (1 / 2 : ℝ) ≤ 2 ^ (lam - 1) := by
        rw [show (1 / 2 : ℝ) = (2 : ℝ) ^ ((0 : ℝ) - 1) by norm_num]
        exact Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      nlinarith [Real.log_two_gt_d9]
    have hlow := lower_Ioc_rpow_mul_le (n := n) hVr_pos (by linarith : Vr_real ≤ 2 * Vr_real)
      hα.le (mul_nonneg (Real.rpow_nonneg zero_le_two _) hPhi_r_nn)
      (g := fun t ↦ Φ.inv (t ^ (lam - 1))) fun t ht ↦ by
        have hinv1 : 2 ^ (lam - 1) * Φ.inv (Vr_real ^ (lam - 1)) ≤
            Φ.inv ((2 * Vr_real) ^ (lam - 1)) := by
          rw [show (2 : ℝ) ^ (lam - 1) = (2 ^ (1 - lam))⁻¹ by
            rw [← Real.rpow_neg zero_le_two, neg_sub],
            inv_mul_le_iff₀ (Real.rpow_pos_of_pos zero_lt_two _)]
          have hinv_m := orliczFun_inv_mul_le Φ
            (Real.one_le_rpow one_le_two (sub_nonneg.2 hlam1.le))
            (Real.rpow_nonneg (mul_pos zero_lt_two hVr_pos).le (lam - 1))
          have hmul_eq :
              (2 : ℝ) ^ (1 - lam) * (2 * Vr_real) ^ (lam - 1) = Vr_real ^ (lam - 1) := by
            rw [Real.mul_rpow zero_le_two hVr_pos.le, ← mul_assoc, ← Real.rpow_add zero_lt_two,
              show (1 - lam) + (lam - 1) = 0 by ring, Real.rpow_zero, one_mul]
          rw [hmul_eq] at hinv_m; exact hinv_m
        exact hinv1.trans (orliczFun_inv_mono Φ (Real.rpow_le_rpow_of_nonpos (hVr_pos.trans ht.1)
          ht.2 (sub_nonpos.2 hlam1.le)))
    have hlow1 : ENNReal.ofReal ((1 / 4 : ℝ) * (Vr_real ^ (α / n) * Φ.inv (Vr_real ^ (lam - 1)))) ≤
        ENNReal.ofReal (C₁ * Ψ.inv (Vr_real ^ (mu - 1))) := by
      refine le_trans ?_ ((hlow.trans (lintegral_mono_set Set.Ioc_subset_Ioi_self)).trans
        (hC₁.2 Vr_real hVr_pos))
      rw [mul_div_cancel_right₀ 2 hVr_pos.ne']
      exact ENNReal.ofReal_le_ofReal (by
        calc (1 / 4 : ℝ) * (Vr_real ^ (α / n) * Φ.inv (Vr_real ^ (lam - 1)))
            ≤ (2 ^ (lam - 1) * Real.log 2) * (Vr_real ^ (α / n) * Φ.inv (Vr_real ^ (lam - 1))) :=
              mul_le_mul_of_nonneg_right h2lam
                (mul_nonneg (Real.rpow_nonneg hVr_pos.le _) hPhi_r_nn)
          _ = _ := by ring)
    rw [ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₁_pos.le (Ψ.inv_nonneg _))] at hlow1; linarith
  have hPsi_2r : Ψ.inv (Vr_real ^ (mu - 1)) ≤ 2 ^ n * Ψ.inv (Vr2_real ^ (mu - 1)) := by
    have hVr2_eq : Vr2_real = 2 ^ n * Vr_real := by
      dsimp [Vr2_real, Vr_real]; rw [ball_volume_toReal_eq h2r, ball_volume_toReal_eq hr, mul_pow]
      ring
    rw [show Vr_real ^ (mu - 1) = (2 ^ n : ℝ) ^ (1 - mu) * Vr2_real ^ (mu - 1) by
      rw [hVr2_eq, Real.mul_rpow (pow_nonneg zero_le_two n) hVr_pos.le, ← mul_assoc,
        ← Real.rpow_add (pow_pos zero_lt_two n), show (1 - mu) + (mu - 1) = 0 by ring,
        Real.rpow_zero, one_mul]]
    exact (orliczFun_inv_mul_le Ψ (Real.one_le_rpow (one_le_pow₀ one_le_two) (sub_nonneg.2 hmu1.le))
      (Real.rpow_nonneg hVr2_pos.le _)).trans (mul_le_mul_of_nonneg_right
        ((Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)).trans_eq
          (Real.rpow_one _)) hPsi_nn)
  have hnear : ∫⁻ y in Metric.ball 0 (2 * r), ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
      ENNReal.ofReal ((constC7 n α C₁ K₀ : ℝ) * (K : ℝ) * Ψ.inv (Vr2_real ^ (mu - 1))) := by
    have hsub :
        Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) ⊆ Metric.closedBall x (3 * r) := by
      intro y hy; rw [mem_ball_zero_iff] at hy; have hx' : ‖x‖ < r := by simpa using hx
      rw [mem_closedBall, dist_eq_norm]
      exact ((norm_sub_le y x).trans (add_le_add hy.le hx'.le)).trans_eq (by ring)
    have hhed' : ∫⁻ y in Metric.ball 0 (2 * r), ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
        ENNReal.ofReal (hedbergConstReal n α * (3 * r) ^ α) *
          TauCeti.maximalFunction volume f x := by
      have hcomm : ∀ y, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ = ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) :=
        fun _ ↦ mul_comm _ _
      simp_rw [hcomm]
      exact (lintegral_mono_set hsub).trans (lemma2_ennreal hα hαn (by positivity) f x)
    have hr_vol : hedbergConstReal n α * (3 * r) ^ α = constC5 n α * Vr_real ^ (α / n) := by
      have hr_pow : r ^ α = unitBallVolume n ^ (-(α / n)) * Vr_real ^ (α / n) := by
        dsimp [Vr_real]; rw [ball_volume_toReal_eq hr, Real.mul_rpow (pow_nonneg hr.le n)
          (unitBallVolume_pos n).le, ← Real.rpow_natCast r n, ← Real.rpow_mul hr.le,
          mul_div_cancel₀ α (Nat.cast_ne_zero.2 (Nat.cast_pos.1 (hα.trans hαn)).ne')]
        calc r ^ α = r ^ α * (unitBallVolume n ^ (-(α / n)) * unitBallVolume n ^ (α / n)) := by
              rw [← Real.rpow_add (unitBallVolume_pos n), neg_add_cancel, Real.rpow_zero, mul_one]
          _ = _ := by ring
      rw [Real.mul_rpow (by norm_num) hr.le, hr_pow, constC5_def]; ring
    have hrhs_real :
        hedbergConstReal n α * (3 * r) ^ α * (TauCeti.maximalFunction volume f x).toReal ≤
          (constC7 n α C₁ K₀ : ℝ) * (K : ℝ) * Ψ.inv (Vr2_real ^ (mu - 1)) := by
      have hC₇_ge : C₁ * (4 * 2 ^ n * (K₀ : ℝ) * constC5 n α) ≤ (constC7 n α C₁ K₀ : ℝ) := by
        rw [coe_constC7 hC₁_pos]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hC₁_pos.le
      have hC5_nn : 0 ≤ constC5 n α := by
        rw [constC5_def]
        exact (mul_pos (mul_pos (hedbergConstReal_pos n hα)
          (Real.rpow_pos_of_pos (by norm_num) α))
          (Real.rpow_pos_of_pos (unitBallVolume_pos n) _)).le
      calc hedbergConstReal n α * (3 * r) ^ α * (TauCeti.maximalFunction volume f x).toReal
          ≤ constC5 n α * Vr_real ^ (α / n) *
              ((K₀ : ℝ) * (K : ℝ) * Φ.inv (Vr_real ^ (lam - 1))) := by
            rw [hr_vol]; exact mul_le_mul_of_nonneg_left hM_le
              (mul_nonneg hC5_nn (Real.rpow_nonneg hVr_pos.le _))
        _ = (K₀ : ℝ) * (K : ℝ) * constC5 n α *
              (Vr_real ^ (α / n) * Φ.inv (Vr_real ^ (lam - 1))) := by ring
        _ ≤ (K₀ : ℝ) * (K : ℝ) * constC5 n α * (4 * C₁ * Ψ.inv (Vr_real ^ (mu - 1))) :=
            mul_le_mul_of_nonneg_left hcond_u (by positivity)
        _ ≤ (K₀ : ℝ) * (K : ℝ) * constC5 n α *
              (4 * C₁ * (2 ^ n * Ψ.inv (Vr2_real ^ (mu - 1)))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hPsi_2r (by positivity))
              (by positivity)
        _ = (C₁ * (4 * 2 ^ n * (K₀ : ℝ) * constC5 n α)) * (K : ℝ) *
              Ψ.inv (Vr2_real ^ (mu - 1)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hC₇_ge K.coe_nonneg) hPsi_nn
    refine hhed'.trans ?_
    rw [← ENNReal.ofReal_toReal hx_fin.ne, ← ENNReal.ofReal_mul
      (mul_nonneg (hedbergConstReal_pos n hα).le (Real.rpow_nonneg (by positivity) α))]
    exact ENNReal.ofReal_le_ofReal hrhs_real
  have hfar : ∫⁻ y in (Metric.ball 0 (2 * r))ᶜ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
      ENNReal.ofReal ((constC7 n α C₁ K₀ : ℝ) * (K : ℝ) * Ψ.inv (Vr2_real ^ (mu - 1))) := by
    have hC₇_ge : C₁ * constC6 n α ≤ (constC7 n α C₁ K₀ : ℝ) := by
      rw [coe_constC7 hC₁_pos]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) hC₁_pos.le
    refine (far_rieszPotential_le hα hαn hlam1 hC₁ hf_meas hf_norm hr hx).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hC₇_ge K.coe_nonneg) hPsi_nn))
  have hI_le : ‖rieszPotentialReal α f x‖ ≤ 2 * (constC7 n α C₁ K₀ : ℝ) * (K : ℝ) *
      Ψ.inv (Vr2_real ^ (mu - 1)) := by
    have hpos_r : 0 ≤ (constC7 n α C₁ K₀ : ℝ) * (K : ℝ) * Ψ.inv (Vr2_real ^ (mu - 1)) :=
      mul_nonneg (mul_nonneg hC₇_pos.le K.coe_nonneg) hPsi_nn
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two hpos_r |>.trans_eq (by ring))).1 ?_
    rw [ofReal_norm]; refine (enorm_rieszPotentialReal_le α f x).trans ?_
    rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
      ← lintegral_add_compl _ measurableSet_ball]
    refine (add_le_add hnear hfar).trans_eq ?_
    rw [← ENNReal.ofReal_add hpos_r hpos_r]; congr 1; ring
  have hdiv_le : ((‖rieszPotentialReal α f x‖₊ / (2 * constC7 n α C₁ K₀ * K) : ℝ≥0) : ℝ) ≤
      Ψ.inv (Vr2_real ^ (mu - 1)) := by
    rw [NNReal.coe_div, coe_nnNorm, NNReal.coe_mul, NNReal.coe_mul, NNReal.coe_ofNat,
      div_le_iff₀ (by positivity)]; exact hI_le.trans_eq (by ring)
  have hPsi_le : ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (2 * constC7 n α C₁ K₀ * K)) ≤
      ENNReal.ofReal (Vr2_real ^ (mu - 1)) := by
    rw [ofRealYoung_apply]; refine ENNReal.ofReal_le_ofReal ?_
    have hm := Ψ.monotoneOn (mem_Ici.2 (NNReal.coe_nonneg _)) (mem_Ici.2 (Ψ.inv_nonneg _)) hdiv_le
    rwa [Ψ.apply_inv (Real.rpow_nonneg hVr2_pos.le _)] at hm
  refine hPsi_le.trans ?_
  rw [← ENNReal.ofReal_rpow_of_pos hVr2_pos, ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ← neg_sub 1 mu, ENNReal.rpow_neg, ENNReal.rpow_neg]
  exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
    (measure_mono (Metric.ball_subset_ball (by linarith))) (sub_nonneg.2 hmu1.le))

private lemma rieszPotentialReal_bound_B2 {n : ℕ} {α lam mu C₁ C₂ : ℝ}
    {Φ Ψ : MusielakOrliczSeq.OrliczFun} (hα : 0 < α) (hαn : α < (n : ℝ))
    (hlam0 : 0 ≤ lam) (hlam1 : lam < 1)
    (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ) (hC₂ : CondOrlicz15_2 n α lam mu C₂ Φ Ψ)
    {K₀ K : ℝ≥0} (hK₀_pos : 0 < K₀) (hK_pos : 0 < K)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_norm : centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤ (K : ℝ≥0∞))
    {r : ℝ} (hr : 0 < r) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.ball 0 r)
    (hx_fin : TauCeti.maximalFunction volume f x < ∞)
    (hx_B2 : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (lam - 1) <
      ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (K₀ * K))) :
    ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (constC9 n α C₁ C₂ K₀ * K)) ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (mu - lam) *
        ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (K₀ * K)) := by
  have hn : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have hv_pos := unitBallVolume_pos n
  have hC₁_pos : 0 < C₁ := zero_lt_one.trans_le hC₁.1
  have hC₂_pos : 0 < C₂ := zero_lt_one.trans_le hC₂.1
  have hC₉_pos := constC9_pos (n := n) hα hC₁_pos hC₂_pos K₀
  set Vr_real := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)).toReal
  have hVr_pos := ball_volume_toReal_pos (n := n) hr
  set m_real : ℝ := (TauCeti.maximalFunction volume f x).toReal / ((K₀ : ℝ) * (K : ℝ))
  have hm_nonneg : 0 ≤ m_real := div_nonneg ENNReal.toReal_nonneg (by positivity)
  have hx_B2' := hx_B2
  rw [ofRealYoung_apply, NNReal.coe_div, NNReal.coe_mul, coe_nnNorm,
    Real.norm_of_nonneg ENNReal.toReal_nonneg] at hx_B2'
  have hm_pos : 0 < m_real := by
    by_contra! hm0
    have hm_eq : m_real = 0 := le_antisymm hm0 hm_nonneg
    change _ < ENNReal.ofReal (Φ m_real) at hx_B2'
    rw [hm_eq, Φ.map_zero, ENNReal.ofReal_zero] at hx_B2'; exact (not_lt.2 zero_le) hx_B2'
  have hPhi_gt : Vr_real ^ (lam - 1) < Φ m_real := (ENNReal.ofReal_lt_ofReal_iff
    (Φ.pos_of_pos hm_pos)).1 (lt_of_eq_of_lt (by rw [← ENNReal.ofReal_toReal
    measure_ball_lt_top.ne, ENNReal.ofReal_rpow_of_pos hVr_pos]) hx_B2')
  have hPhi_pos : 0 < Φ m_real := (Real.rpow_pos_of_pos hVr_pos _).trans hPhi_gt
  set vδ : ℝ := Vr_real ^ lam / Φ m_real
  have hvδ_pos : 0 < vδ := div_pos (Real.rpow_pos_of_pos hVr_pos _) hPhi_pos
  have hvδ_lt : vδ < Vr_real := by
    dsimp [vδ]; rw [div_lt_iff₀ hPhi_pos]
    calc Vr_real ^ lam = Vr_real ^ (lam - 1) * Vr_real := by
          rw [← Real.rpow_add_one hVr_pos.ne']; congr 1; ring
      _ < Φ m_real * Vr_real := mul_lt_mul_of_pos_right hPhi_gt hVr_pos
      _ = Vr_real * Φ m_real := mul_comm _ _
  have hm_eq_inv : m_real = Φ.inv (Vr_real ^ lam / vδ) := by
    rw [show Vr_real ^ lam / vδ = Φ m_real by dsimp [vδ]; rw [div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hVr_pos _).ne'], Φ.inv_apply hm_nonneg]
  set δ : ℝ := (vδ / unitBallVolume n) ^ (1 / (n : ℝ))
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos hvδ_pos hv_pos) _
  have hδ_pow : δ ^ n * unitBallVolume n = vδ := by
    dsimp [δ]; rw [← Real.rpow_natCast, ← Real.rpow_mul (div_pos hvδ_pos hv_pos).le,
      one_div_mul_cancel (Nat.cast_ne_zero.2 hn.ne'), Real.rpow_one, div_mul_cancel₀ _ hv_pos.ne']
  have hPsi_nn := Ψ.inv_nonneg (Vr_real ^ mu / vδ)
  have hnear : ∫⁻ y in Metric.closedBall x δ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
      ENNReal.ofReal (unitBallVolume n ^ (-(α / n)) * (K₀ : ℝ) * C₂ * hedbergConstReal n α *
        (K : ℝ) * Ψ.inv (Vr_real ^ mu / vδ)) := by
    have hcomm : ∀ y, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ = ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) :=
      fun _ ↦ mul_comm _ _
    simp_rw [hcomm]; refine (lemma2_ennreal hα hαn hδ_pos f x).trans ?_
    rw [← ENNReal.ofReal_toReal hx_fin.ne, ← ENNReal.ofReal_mul
      (mul_nonneg (hedbergConstReal_pos n hα).le (Real.rpow_nonneg hδ_pos.le α))]
    refine ENNReal.ofReal_le_ofReal ?_
    have hδ_alpha : δ ^ α = vδ ^ (α / n) * unitBallVolume n ^ (-(α / n)) := by
      dsimp [δ]; rw [← Real.rpow_mul (div_pos hvδ_pos hv_pos).le,
        Real.div_rpow hvδ_pos.le hv_pos.le,
        one_div_mul_eq_div, div_eq_mul_inv, ← Real.rpow_neg hv_pos.le]
    have hcond_pt : vδ ^ (α / n) * Φ.inv (Vr_real ^ lam / vδ) ≤ C₂ * Ψ.inv (Vr_real ^ mu / vδ) :=
      (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC₂_pos.le hPsi_nn)).1
        (le_self_add.trans (hC₂.2 vδ Vr_real hvδ_pos hvδ_lt))
    have hM_eq : (TauCeti.maximalFunction volume f x).toReal =
        (K₀ : ℝ) * (K : ℝ) * Φ.inv (Vr_real ^ lam / vδ) := by
      rw [← hm_eq_inv]; dsimp [m_real]; field_simp [hK₀_pos.ne', hK_pos.ne']
    calc hedbergConstReal n α * δ ^ α * (TauCeti.maximalFunction volume f x).toReal
        = unitBallVolume n ^ (-(α / n)) * (K₀ : ℝ) * hedbergConstReal n α * (K : ℝ) *
            (vδ ^ (α / n) * Φ.inv (Vr_real ^ lam / vδ)) := by rw [hδ_alpha, hM_eq]; ring
      _ ≤ unitBallVolume n ^ (-(α / n)) * (K₀ : ℝ) * hedbergConstReal n α * (K : ℝ) *
            (C₂ * Ψ.inv (Vr_real ^ mu / vδ)) :=
          mul_le_mul_of_nonneg_left hcond_pt (mul_nonneg (mul_nonneg (mul_nonneg
            (Real.rpow_nonneg hv_pos.le _) K₀.coe_nonneg) (hedbergConstReal_pos n hα).le)
              K.coe_nonneg)
      _ = _ := by ring
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) := ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ by
    have := congrArg (fun v ↦ v ⟨0, hn⟩) h; simp at this⟩⟩
  let T : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun k ↦
    Metric.closedBall x (2 ^ (k + 1) * δ) \ Metric.closedBall x (2 ^ k * δ)
  have hcover : (Metric.closedBall x δ)ᶜ ⊆ ⋃ k : ℕ, T k := by
    intro y hy; obtain ⟨k, hk1, hk2⟩ := exists_dyadic_pow_Ioc hδ_pos
      (by simpa [Metric.mem_closedBall] using hy)
    exact mem_iUnion.2 ⟨k, mem_closedBall.2 hk2, by simpa [T, mem_closedBall] using hk1.not_ge⟩
  have hfar_term : ∀ k : ℕ, ∫⁻ y in T k, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
      ENNReal.ofReal (constC8 n α * (K : ℝ)) *
        ∫⁻ t in Set.Ioc (vδ * (2 ^ n : ℝ) ^ k) (vδ * (2 ^ n : ℝ) ^ (k + 1)),
          ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((max Vr_real t) ^ lam / t)) := fun k ↦ by
    set ρk : ℝ := 2 ^ k * δ; set Rk : ℝ := r + 2 * ρk
    have hρk : 0 < ρk := by positivity
    have hRk : 0 < Rk := by positivity
    have hRk_ball : Metric.ball x (2 * ρk) ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Rk := by
      intro y hy; rw [mem_ball_zero_iff]; rw [mem_ball, dist_eq_norm] at hy
      exact (norm_le_norm_sub_add y x).trans_lt
        (add_lt_add hy (by simpa using hx : ‖x‖ < r) |>.trans_eq (add_comm _ r))
    have hShell_le : ∫⁻ y in T k, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
        ENNReal.ofReal (ρk ^ (α - n)) * ∫⁻ y in Metric.ball x (2 * ρk), ‖f y‖ₑ := by
      have h1 : ∫⁻ y in T k, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
          ∫⁻ y in T k, ENNReal.ofReal (ρk ^ (α - n)) * ‖f y‖ₑ :=
        setLIntegral_mono' (measurableSet_closedBall.diff measurableSet_closedBall) fun y hy ↦ by
          have hy_gt : ρk < ‖x - y‖ := by
            simpa [T, ρk, mem_closedBall, dist_eq_norm, norm_sub_rev] using hy.2
          refine mul_le_mul_of_nonneg_right ?_ zero_le
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hρk.trans hy_gt)]
          exact ENNReal.ofReal_le_ofReal
            (Real.rpow_le_rpow_of_nonpos hρk hy_gt.le (sub_nonpos.2 hαn.le))
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top] at h1
      have h2ρk_eq : 2 * ρk = 2 ^ (k + 1) * δ := by dsimp [ρk]; rw [pow_succ]; ring
      have hT_sub : T k ⊆ Metric.closedBall x (2 * ρk) := by rw [h2ρk_eq]; exact sdiff_subset
      have h2_eq : ∫⁻ y in Metric.closedBall x (2 * ρk), ‖f y‖ₑ =
          ∫⁻ y in Metric.ball x (2 * ρk), ‖f y‖ₑ := by
        rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball x (2 * ρk))]
      have h2 : ∫⁻ y in T k, ‖f y‖ₑ ≤ ∫⁻ y in Metric.ball x (2 * ρk), ‖f y‖ₑ :=
        (lintegral_mono_set hT_sub).trans_eq h2_eq
      exact h1.trans (mul_le_mul_of_nonneg_left h2 zero_le)
    set a₁ : ℝ := vδ * (2 ^ n : ℝ) ^ k; set a₂ : ℝ := vδ * (2 ^ n : ℝ) ^ (k + 1)
    have ha₁_pos : 0 < a₁ := by positivity
    have ha₁_eq : ρk ^ n * unitBallVolume n = a₁ := by
      calc (2 ^ k * δ) ^ n * unitBallVolume n
          = (2 ^ n : ℝ) ^ k * (δ ^ n * unitBallVolume n) := by
            rw [mul_pow, ← pow_mul, mul_comm k n, pow_mul]; ring
        _ = vδ * (2 ^ n : ℝ) ^ k := by rw [hδ_pow]; ring
    have ha₂_eq : a₂ = 2 ^ n * a₁ := by dsimp [a₁, a₂]; rw [pow_succ]; ring
    have hdy := dyadic_shell_kernel_step hn hα hf_meas hf_norm hRk hρk ha₁_pos ha₁_eq ha₂_eq
      hRk_ball (C_lam := (4 : ℝ) ^ n) (one_le_pow₀ (by norm_num))
      (G := fun t ↦ (max Vr_real t) ^ lam)
      (fun t _ ↦ Real.rpow_nonneg (le_max_of_le_left hVr_pos.le) _) fun t ht ↦ by
        have ht0 : 0 < t := ha₁_pos.trans ht.1
        have hVR_le : (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) Rk)).toReal ≤
            (4 : ℝ) ^ n * max Vr_real t := by
          rw [ball_volume_toReal_eq hRk]
          rcases le_total r ρk with h | h
          · have hRk3 : Rk ≤ 4 * ρk := by dsimp [Rk]; linarith
            calc Rk ^ n * unitBallVolume n ≤ (4 * ρk) ^ n * unitBallVolume n := by gcongr
              _ = 4 ^ n * (ρk ^ n * unitBallVolume n) := by rw [mul_pow]; ring
              _ = 4 ^ n * a₁ := by rw [ha₁_eq]
              _ ≤ 4 ^ n * max Vr_real t := mul_le_mul_of_nonneg_left
                  (ht.1.le.trans (le_max_right _ _)) (by positivity)
          · have hRk3 : Rk ≤ 4 * r := by dsimp [Rk]; linarith
            calc Rk ^ n * unitBallVolume n ≤ (4 * r) ^ n * unitBallVolume n := by gcongr
              _ = 4 ^ n * (r ^ n * unitBallVolume n) := by rw [mul_pow]; ring
              _ = 4 ^ n * Vr_real := by dsimp [Vr_real]; rw [ball_volume_toReal_eq hr]
              _ ≤ 4 ^ n * max Vr_real t :=
                mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        have h1 := Real.rpow_le_rpow (ball_volume_toReal_pos hRk).le hVR_le hlam0
        rw [Real.mul_rpow (pow_nonneg (by norm_num) n) (le_max_of_le_left hVr_pos.le)] at h1
        have h4lam : ((4 : ℝ) ^ n) ^ lam ≤ (4 : ℝ) ^ n := (Real.rpow_le_rpow_of_exponent_le
          (one_le_pow₀ (by norm_num)) hlam1.le).trans_eq (Real.rpow_one _)
        calc _ ≤ ((4 : ℝ) ^ n) ^ lam * (max Vr_real t) ^ lam / a₂ :=
              div_le_div_of_nonneg_right h1 (ha₁_pos.trans ht.1 |>.trans_le ht.2).le
          _ ≤ (4 : ℝ) ^ n * (max Vr_real t) ^ lam / t := div_le_div₀ (by positivity)
              (mul_le_mul_of_nonneg_right h4lam (Real.rpow_nonneg (le_max_of_le_left hVr_pos.le) _))
              ht0 ht.2
          _ = _ := by ring
    refine (hShell_le.trans hdy).trans_eq ?_; congr 2; rw [constC8_def]; ring
  have hsplit_Ioi :
      ∫⁻ t in Set.Ioi vδ, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((max Vr_real t) ^ lam / t)) =
        (∫⁻ t in Set.Ioc vδ Vr_real,
            ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (Vr_real ^ lam / t))) +
        ∫⁻ t in Set.Ioi Vr_real, ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv (t ^ (lam - 1))) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi hvδ_lt.le,
      lintegral_union measurableSet_Ioi Set.Ioc_disjoint_Ioi_same]
    exact congrArg₂ (· + ·) (setLIntegral_congr_fun measurableSet_Ioc fun _ ht ↦ by
      rw [max_eq_left ht.2]) (setLIntegral_congr_fun measurableSet_Ioi fun _ (ht : Vr_real < _) ↦ by
      rw [max_eq_right ht.le, ← Real.rpow_sub_one (hVr_pos.trans ht).ne'])
  have hfar : ∫⁻ y in (Metric.closedBall x δ)ᶜ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
      ENNReal.ofReal (constC8 n α * (C₁ + C₂) * (K : ℝ) * Ψ.inv (Vr_real ^ mu / vδ)) := by
    have h1 : ∫⁻ y in (Metric.closedBall x δ)ᶜ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ ≤
        ENNReal.ofReal (constC8 n α * (K : ℝ)) *
          (ENNReal.ofReal (C₂ * Ψ.inv (Vr_real ^ mu / vδ)) +
            ENNReal.ofReal (C₁ * Ψ.inv (Vr_real ^ (mu - 1)))) :=
      calc ∫⁻ y in (Metric.closedBall x δ)ᶜ, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ
          ≤ ∑' k : ℕ, ∫⁻ y in T k, ‖x - y‖ₑ ^ (α - n) * ‖f y‖ₑ :=
            (lintegral_mono_set hcover).trans (lintegral_iUnion_le _ _)
        _ ≤ ∑' k : ℕ, ENNReal.ofReal (constC8 n α * (K : ℝ)) *
              ∫⁻ t in Set.Ioc (vδ * (2 ^ n : ℝ) ^ k) (vδ * (2 ^ n : ℝ) ^ (k + 1)),
                ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((max Vr_real t) ^ lam / t)) :=
            tsum_le_tsum hfar_term
        _ = ENNReal.ofReal (constC8 n α * (K : ℝ)) * ∫⁻ t in Set.Ioi vδ,
              ENNReal.ofReal (t ^ (α / n - 1) * Φ.inv ((max Vr_real t) ^ lam / t)) := by
            rw [ENNReal.tsum_mul_left, setLIntegral_Ioc_dyadic_split hvδ_pos hn]
        _ ≤ _ := by
            rw [hsplit_Ioi]; exact mul_le_mul_of_nonneg_left (add_le_add
              (le_add_self.trans (hC₂.2 vδ Vr_real hvδ_pos hvδ_lt)) (hC₁.2 Vr_real hVr_pos)) zero_le
    refine h1.trans ?_
    have hPsi_mono : Ψ.inv (Vr_real ^ (mu - 1)) ≤ Ψ.inv (Vr_real ^ mu / vδ) := by
      refine orliczFun_inv_mono Ψ ?_; rw [Real.rpow_sub hVr_pos, Real.rpow_one]
      exact div_le_div_of_nonneg_left (Real.rpow_nonneg hVr_pos.le _) hvδ_pos hvδ_lt.le
    have hmul_c :
        ENNReal.ofReal (constC8 n α * (K : ℝ)) *
            ENNReal.ofReal (C₂ * Ψ.inv (Vr_real ^ mu / vδ) + C₁ * Ψ.inv (Vr_real ^ (mu - 1))) =
          ENNReal.ofReal (constC8 n α * (K : ℝ) *
            (C₂ * Ψ.inv (Vr_real ^ mu / vδ) + C₁ * Ψ.inv (Vr_real ^ (mu - 1)))) :=
      (ENNReal.ofReal_mul (mul_nonneg (constC8_pos n α).le K.coe_nonneg)).symm
    rw [← ENNReal.ofReal_add (mul_nonneg hC₂_pos.le hPsi_nn)
      (mul_nonneg hC₁_pos.le (Ψ.inv_nonneg _)), hmul_c]
    refine ENNReal.ofReal_le_ofReal ?_
    calc constC8 n α * (K : ℝ) *
            (C₂ * Ψ.inv (Vr_real ^ mu / vδ) + C₁ * Ψ.inv (Vr_real ^ (mu - 1)))
        ≤ constC8 n α * (K : ℝ) *
            (C₂ * Ψ.inv (Vr_real ^ mu / vδ) + C₁ * Ψ.inv (Vr_real ^ mu / vδ)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPsi_mono
            hC₁_pos.le)) (mul_nonneg (constC8_pos n α).le K.coe_nonneg)
      _ = _ := by ring
  have hI_le : ‖rieszPotentialReal α f x‖ ≤
      (constC9 n α C₁ C₂ K₀ : ℝ) * (K : ℝ) * Ψ.inv (Vr_real ^ mu / vδ) := by
    have h1n : 0 ≤ unitBallVolume n ^ (-(α / n)) * (K₀ : ℝ) * C₂ * hedbergConstReal n α *
        (K : ℝ) * Ψ.inv (Vr_real ^ mu / vδ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg hv_pos.le _)
        K₀.coe_nonneg) hC₂_pos.le) (hedbergConstReal_pos n hα).le) K.coe_nonneg) hPsi_nn
    have h2n : 0 ≤ constC8 n α * (C₁ + C₂) * (K : ℝ) * Ψ.inv (Vr_real ^ mu / vδ) :=
      mul_nonneg (mul_nonneg (mul_nonneg (constC8_pos n α).le (add_pos hC₁_pos hC₂_pos).le)
        K.coe_nonneg) hPsi_nn
    refine (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hC₉_pos.le K.coe_nonneg)
      hPsi_nn)).1 ?_
    rw [ofReal_norm]; refine (enorm_rieszPotentialReal_le α f x).trans ?_
    rw [TauCeti.rieszPotential_def, finrank_euclideanSpace_fin,
      ← lintegral_add_compl _ measurableSet_closedBall]
    refine (add_le_add hnear hfar).trans ?_
    rw [← ENNReal.ofReal_add h1n h2n]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    change _ = ((constC9 n α C₁ C₂ K₀ : ℝ≥0) : ℝ) * (K : ℝ) * Ψ.inv (Vr_real ^ mu / vδ)
    rw [coe_constC9 (n := n) hα hC₁_pos hC₂_pos K₀]; ring
  have hdiv_le : ((‖rieszPotentialReal α f x‖₊ / (constC9 n α C₁ C₂ K₀ * K) : ℝ≥0) : ℝ) ≤
      Ψ.inv (Vr_real ^ mu / vδ) := by
    rw [NNReal.coe_div, coe_nnNorm, NNReal.coe_mul, div_le_iff₀ (by positivity)]
    exact hI_le.trans_eq (by ring)
  have hPsi_le : ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (constC9 n α C₁ C₂ K₀ * K)) ≤
      ENNReal.ofReal (Vr_real ^ mu / vδ) := by
    rw [ofRealYoung_apply]; refine ENNReal.ofReal_le_ofReal ?_
    have hm := Ψ.monotoneOn (mem_Ici.2 (NNReal.coe_nonneg _)) (mem_Ici.2 (Ψ.inv_nonneg _)) hdiv_le
    rwa [Ψ.apply_inv (by positivity)] at hm
  refine hPsi_le.trans_eq ?_
  have hVr_eq : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) = ENNReal.ofReal Vr_real :=
    (ENNReal.ofReal_toReal measure_ball_lt_top.ne).symm
  have hdiv_eq : Vr_real ^ mu / vδ = Vr_real ^ (mu - lam) * Φ m_real := by
    dsimp [vδ]; rw [div_div_eq_mul_div, Real.rpow_sub hVr_pos]; ring
  rw [hdiv_eq, ENNReal.ofReal_mul (Real.rpow_nonneg hVr_pos.le _),
    ← ENNReal.ofReal_rpow_of_pos hVr_pos, ← hVr_eq]
  simp [ofRealYoung_apply, m_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]

/-- **Theorem 1(i)**: strong-type boundedness of `I_α` from `M^{Φ, λ}(0)` to `M^{Ψ, μ}(0)`
under conditions `(1)` and `(2')` when `Φ* ∈ Δ₂`. -/
theorem theorem1_i {n : ℕ} {α lam mu C₁ C₂ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hparam : Theorem1ParamHyp lam mu)
    (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ) (hC₂ : CondOrlicz15_2 n α lam mu C₂ Φ Ψ)
    (hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ))) :
    ∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        MemCentralMorreyOrlicz (ofRealYoung Ψ) mu (rieszPotentialReal α f) ∧
          centralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
            (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  obtain ⟨hlam0, hlam1, hmu0, hmu1⟩ := theorem1ParamHyp_bounds hparam
  obtain ⟨C₀, hC₀_gt1, hM_bound⟩ := mm15_theorem6_i n Φ hΔ hlam0 hlam1.le
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans hC₀_gt1
  set C₇ := constC7 n α C₁ C₀; set C₉ := constC9 n α C₁ C₂ C₀
  set C₃ : ℝ≥0 := max 1 (2 * max (2 * C₇) C₉)
  have hC₃_ge1 : 1 ≤ C₃ := le_max_left 1 _
  have hC₃_pos : 0 < C₃ := zero_lt_one.trans_le hC₃_ge1
  have hC₃_B1 : 2 * (2 * C₇) ≤ C₃ :=
    (mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le).trans (le_max_right 1 _)
  have hC₃_B2 : 2 * C₉ ≤ C₃ :=
    (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le).trans (le_max_right 1 _)
  have hΦ₀ := isYoungFunction_ofRealYoung Φ; have hΨ₀ := isYoungFunction_ofRealYoung Ψ
  refine ⟨C₃, hC₃_ge1, fun f hf ↦ ?_⟩
  have hloc := locallyIntegrable_rieszPotentialReal hα hαn hlam1 hC₁ hf
  have hnorm_le :
      centralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
        (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
    rcases eq_or_ne (centralMorreyOrliczENorm (ofRealYoung Φ) lam f) 0 with h0 | hne0
    · rw [rieszPotentialReal_eq_zero_of_norm_eq_zero hf.aestronglyMeasurable h0,
        centralMorreyOrliczENorm_zero_of_map_zero hΨ₀.map_zero, h0, mul_zero]
    · set K : ℝ≥0 := (centralMorreyOrliczENorm (ofRealYoung Φ) lam f).toNNReal
      have hK_pos : 0 < K := ENNReal.toNNReal_pos hne0 hf.2.ne
      have hK_eq : (K : ℝ≥0∞) = centralMorreyOrliczENorm (ofRealYoung Φ) lam f :=
        ENNReal.coe_toNNReal hf.2.ne
      rw [← hK_eq, ← ENNReal.coe_mul, centralMorreyOrliczENorm_le_iff]; intro r hr
      rw [centralMorreyBallENorm_le_coe_iff hΨ₀ hloc.aestronglyMeasurable.restrict
        (mul_pos hC₃_pos hK_pos)]
      set Vr := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
      have hVr_pos : 0 < Vr := Metric.measure_ball_pos volume 0 hr
      have hVr_top : Vr < ∞ := measure_ball_lt_top
      let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
        {x ∈ Metric.ball 0 r | TauCeti.maximalFunction volume f x < ∞ ∧
          ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (C₀ * K)) ≤
            Vr ^ (lam - 1)}
      let B₂ := Metric.ball 0 r \ B₁
      have hM_meas := TauCeti.measurable_maximalFunction volume f
      have hB₁_meas : MeasurableSet B₁ := measurableSet_ball.inter ((measurableSet_lt hM_meas
        measurable_const).inter (measurableSet_le (hΦ₀.measurable.comp
        (hM_meas.ennreal_toReal.nnNorm.div_const (C₀ * K))) measurable_const))
      have hB₁_sub : B₁ ⊆ Metric.ball 0 r := fun _ h ↦ h.1
      have hM_fin := ae_maximalFunction_lt_top_of_memCentralMorreyOrlicz hΦ₀ hlam1.le hf
      have hint_B1 : Vr ^ (-mu) *
          ∫⁻ x in B₁, ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K)) ≤ 2⁻¹ := by
        have hC₇_pos := constC7_pos (n := n) (α := α) (zero_lt_one.trans_le hC₁.1) C₀
        have hpt : ∀ x ∈ B₁, ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K)) ≤
            (2⁻¹ : ℝ≥0∞) * Vr ^ (mu - 1) := fun x hx ↦
          (ofRealYoung_div_le_half (mul_pos zero_lt_two hC₇_pos) hK_pos
            (hC₃_B1.trans_eq' (by ring))).trans
            (mul_le_mul_of_nonneg_left (rieszPotentialReal_bound_B1 hα hαn hlam0 hlam1 hmu0 hmu1
              hC₁ hC₀_pos hK_pos hf.aestronglyMeasurable hK_eq.symm.le hr hx.1 hx.2.1 hx.2.2)
              zero_le)
        calc Vr ^ (-mu) * ∫⁻ x in B₁, ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K))
            ≤ Vr ^ (-mu) * ∫⁻ _ in B₁, (2⁻¹ : ℝ≥0∞) * Vr ^ (mu - 1) :=
              mul_le_mul_of_nonneg_left (setLIntegral_mono' hB₁_meas hpt) zero_le
          _ ≤ Vr ^ (-mu) * ((2⁻¹ : ℝ≥0∞) * Vr ^ (mu - 1) * Vr) := by
              rw [setLIntegral_const]; gcongr; exact measure_mono hB₁_sub
          _ = 2⁻¹ * ((Vr ^ (-mu) * Vr ^ (mu - 1)) * Vr) := by ring
          _ = 2⁻¹ := by rw [← ENNReal.rpow_add (-mu) (mu - 1) hVr_pos.ne' hVr_top.ne,
              show -mu + (mu - 1) = -1 by ring, ENNReal.rpow_neg_one,
              ENNReal.inv_mul_cancel hVr_pos.ne' hVr_top.ne, mul_one]
      have hint_B2 : Vr ^ (-mu) *
          ∫⁻ x in B₂, ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K)) ≤ 2⁻¹ := by
        have hM_mod := (centralMorreyBallENorm_le_coe_iff hΦ₀
          hM_meas.ennreal_toReal.aestronglyMeasurable.restrict (mul_pos hC₀_pos hK_pos)).1
            ((centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Φ) lam hr
              (fun x ↦ (TauCeti.maximalFunction volume f x).toReal)).trans
                ((hM_bound f hf).2.trans_eq (by rw [← hK_eq, ← ENNReal.coe_mul])))
        have hM_int : ∫⁻ x in Metric.ball 0 r,
            ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (C₀ * K)) ≤
              Vr ^ lam := by
          rw [ENNReal.rpow_neg] at hM_mod
          exact ((ENNReal.inv_mul_le_iff (ENNReal.rpow_pos hVr_pos hVr_top.ne).ne'
            (ENNReal.rpow_ne_top_of_ne_zero hVr_pos.ne' hVr_top.ne)).1 hM_mod).trans_eq (mul_one _)
        have hC₉_pos := constC9_pos (n := n) hα (zero_lt_one.trans_le hC₁.1)
          (zero_lt_one.trans_le hC₂.1) C₀
        have hpt : ∀ᵐ x ∂(volume.restrict B₂),
            ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K)) ≤
              ((2⁻¹ : ℝ≥0∞) * Vr ^ (mu - lam)) *
                ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (C₀ * K)) := by
          filter_upwards [ae_restrict_mem (measurableSet_ball.diff hB₁_meas),
            ae_restrict_of_ae hM_fin] with x hxB₂ hx_fin
          have hx_not_B1 : Vr ^ (lam - 1) <
              ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (C₀ * K)) := by
            by_contra! hle; exact hxB₂.2 ⟨hxB₂.1, hx_fin, hle⟩
          exact ((ofRealYoung_div_le_half hC₉_pos hK_pos hC₃_B2).trans
            (mul_le_mul_of_nonneg_left (rieszPotentialReal_bound_B2 hα hαn hlam0 hlam1 hC₁ hC₂
              hC₀_pos hK_pos hf.aestronglyMeasurable hK_eq.symm.le hr hxB₂.1 hx_fin hx_not_B1)
              zero_le)).trans_eq (by ring)
        have hmul_ne_top : (2⁻¹ : ℝ≥0∞) * Vr ^ (mu - lam) ≠ ∞ := ENNReal.mul_ne_top
          (ENNReal.inv_ne_top.2 two_ne_zero)
          (ENNReal.rpow_ne_top_of_ne_zero hVr_pos.ne' hVr_top.ne)
        calc Vr ^ (-mu) * ∫⁻ x in B₂, ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K))
            ≤ Vr ^ (-mu) * ∫⁻ x in B₂, ((2⁻¹ : ℝ≥0∞) * Vr ^ (mu - lam)) *
                ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (C₀ * K)) :=
              mul_le_mul_of_nonneg_left (lintegral_mono_ae hpt) zero_le
          _ ≤ Vr ^ (-mu) * (((2⁻¹ : ℝ≥0∞) * Vr ^ (mu - lam)) * Vr ^ lam) := by
              rw [lintegral_const_mul' _ _ hmul_ne_top]
              gcongr; exact (lintegral_mono_set sdiff_subset).trans hM_int
          _ = 2⁻¹ * (Vr ^ (-mu) * (Vr ^ (mu - lam) * Vr ^ lam)) := by ring
          _ = 2⁻¹ := by rw [← ENNReal.rpow_add (mu - lam) lam hVr_pos.ne' hVr_top.ne,
              sub_add_cancel, ← ENNReal.rpow_add (-mu) mu hVr_pos.ne' hVr_top.ne, neg_add_cancel,
              ENNReal.rpow_zero, mul_one]
      calc Vr ^ (-mu) * ∫⁻ x in Metric.ball 0 r,
              ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K))
          = (Vr ^ (-mu) * ∫⁻ x in B₁, ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K))) +
              (Vr ^ (-mu) *
                ∫⁻ x in B₂, ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (C₃ * K))) := by
            rw [← lintegral_inter_add_sdiff _ _ hB₁_meas, inter_eq_right.2 hB₁_sub, mul_add]
        _ ≤ 2⁻¹ + 2⁻¹ := add_le_add hint_B1 hint_B2
        _ = 1 := ENNReal.inv_two_add_inv_two
  exact ⟨⟨hloc, hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩, hnorm_le⟩

/-- **Theorem 1(ii)**: weak-type boundedness of `I_α` from `M^{Φ, λ}(0)` to `WM^{Ψ, μ}(0)`
under conditions `(1)` and `(2')`, without any `Δ₂`-condition on `Φ*`. -/
theorem theorem1_ii {n : ℕ} {α lam mu C₁ C₂ : ℝ} {Φ Ψ : MusielakOrliczSeq.OrliczFun}
    (hα : 0 < α) (hαn : α < (n : ℝ)) (hparam : Theorem1ParamHyp lam mu)
    (hC₁ : CondPhi14 n α lam mu C₁ Φ Ψ) (hC₂ : CondOrlicz15_2 n α lam mu C₂ Φ Ψ) :
    ∃ c₃ : ℝ≥0, 1 ≤ c₃ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        MemWeakCentralMorreyOrlicz (ofRealYoung Ψ) mu (rieszPotentialReal α f) ∧
          weakCentralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
            (c₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  obtain ⟨hlam0, hlam1, hmu0, hmu1⟩ := theorem1ParamHyp_bounds hparam
  set c₀ := weakMaximalConst n
  have hc₀_pos : 0 < c₀ := zero_lt_one.trans (one_lt_weakMaximalConst n)
  set c₇ := constC7 n α C₁ c₀; set c₉ := constC9 n α C₁ C₂ c₀
  set c₃ : ℝ≥0 := max 1 (2 * max (4 * c₇) (2 * c₉))
  have hc₃_ge1 : 1 ≤ c₃ := le_max_left 1 _; have hc₃_pos : 0 < c₃ := zero_lt_one.trans_le hc₃_ge1
  have hc₃_B1 : 4 * c₇ ≤ c₃ :=
    ((le_max_left _ _).trans (le_mul_of_one_le_left zero_le one_le_two)).trans (le_max_right 1 _)
  have hc₃_B2 : 2 * c₉ ≤ c₃ :=
    ((le_max_right _ _).trans (le_mul_of_one_le_left zero_le one_le_two)).trans (le_max_right 1 _)
  have hΦ₀ := isYoungFunction_ofRealYoung Φ; have hΨ₀ := isYoungFunction_ofRealYoung Ψ
  refine ⟨c₃, hc₃_ge1, fun f hf ↦ ?_⟩
  have hloc := locallyIntegrable_rieszPotentialReal hα hαn hlam1 hC₁ hf
  have hnorm_le : weakCentralMorreyOrliczENorm (ofRealYoung Ψ) mu (rieszPotentialReal α f) ≤
      (c₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
    rcases eq_or_ne (centralMorreyOrliczENorm (ofRealYoung Φ) lam f) 0 with h0 | hne0
    · rw [rieszPotentialReal_eq_zero_of_norm_eq_zero hf.aestronglyMeasurable h0,
        weakCentralMorreyOrliczENorm_zero, h0, mul_zero]
    · set K : ℝ≥0 := (centralMorreyOrliczENorm (ofRealYoung Φ) lam f).toNNReal
      have hK_pos : 0 < K := ENNReal.toNNReal_pos hne0 hf.2.ne
      have hK_eq : (K : ℝ≥0∞) = centralMorreyOrliczENorm (ofRealYoung Φ) lam f :=
        ENNReal.coe_toNNReal hf.2.ne
      rw [← hK_eq, ← ENNReal.coe_mul, weakCentralMorreyOrliczENorm_le_iff]; intro r hr
      rw [weakCentralMorreyBallENorm_le_coe_iff hΨ₀ _ (mul_pos hc₃_pos hK_pos)]; intro u hu
      set Vr := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
      have hVr_pos : 0 < Vr := Metric.measure_ball_pos volume 0 hr
      have hVr_top : Vr < ∞ := measure_ball_lt_top
      let B₁ : Set (EuclideanSpace ℝ (Fin n)) :=
        {x ∈ Metric.ball 0 r | TauCeti.maximalFunction volume f x < ∞ ∧
          ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (c₀ * K)) ≤
            Vr ^ (lam - 1)}
      let B₂ := Metric.ball 0 r \ B₁
      let I₅ := B₁.indicator (fun x ↦ ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (4 * c₇ * K)))
      let I₆ := B₂.indicator (fun x ↦ ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (2 * c₉ * K)))
      set w : ℝ≥0∞ := ofRealYoung Ψ (u / (c₃ * K))
      have hw_pos : 0 < w := by
        dsimp [w]; rw [ofRealYoung_apply, ENNReal.ofReal_pos]
        exact Ψ.pos_of_pos (NNReal.coe_pos.2 (div_pos hu (mul_pos hc₃_pos hK_pos)))
      have hw_lt : w < ∞ := ofRealYoung_lt_top _ _
      have hM_fin := ae_maximalFunction_lt_top_of_memCentralMorreyOrlicz hΦ₀ hlam1.le hf
      have hnull_M : volume {x | ¬ TauCeti.maximalFunction volume f x < ∞} = 0 := ae_iff.1 hM_fin
      have hsub_dist : {x ∈ Metric.ball 0 r | u < ‖rieszPotentialReal α f x‖₊} ⊆
          (Metric.ball 0 r ∩ {x | w < I₅ x}) ∪ (Metric.ball 0 r ∩ {x | w < I₆ x}) ∪
            {x | ¬ TauCeti.maximalFunction volume f x < ∞} := by
        intro x ⟨hxB, hxu⟩; by_cases hx_fin : TauCeti.maximalFunction volume f x < ∞
        · have hw_lt_Ψ : w < ofRealYoung Ψ (‖rieszPotentialReal α f x‖₊ / (c₃ * K)) := by
            simp only [w, ofRealYoung_apply]
            have hdiv : ((u / (c₃ * K) : ℝ≥0) : ℝ) <
                ((‖rieszPotentialReal α f x‖₊ / (c₃ * K) : ℝ≥0) : ℝ) := by
              rw [NNReal.coe_lt_coe]; exact div_lt_div_of_pos_right hxu (mul_pos hc₃_pos hK_pos)
            exact (ENNReal.ofReal_lt_ofReal_iff (Ψ.pos_of_pos (NNReal.coe_pos.2
              (lt_of_le_of_lt zero_le (NNReal.coe_lt_coe.1 hdiv))))).2
              (Ψ.strictMonoOn (mem_Ici.2 (NNReal.coe_nonneg _)) (mem_Ici.2 (NNReal.coe_nonneg _))
                hdiv)
          by_cases hxB1 : x ∈ B₁
          · left; left; refine ⟨hxB, ?_⟩; change w < B₁.indicator _ x; rw [indicator_of_mem hxB1]
            exact hw_lt_Ψ.trans_le (hΨ₀.monotone (div_le_div_of_nonneg_left zero_le
              (mul_pos (mul_pos (by norm_num) (constC7_pos (zero_lt_one.trans_le hC₁.1) c₀)) hK_pos)
              (mul_le_mul_of_nonneg_right hc₃_B1 zero_le)))
          · left; right; refine ⟨hxB, ?_⟩
            change w < B₂.indicator _ x; rw [indicator_of_mem (⟨hxB, hxB1⟩ : x ∈ B₂)]
            exact hw_lt_Ψ.trans_le (hΨ₀.monotone (div_le_div_of_nonneg_left zero_le
              (mul_pos (mul_pos zero_lt_two (constC9_pos hα (zero_lt_one.trans_le hC₁.1)
                (zero_lt_one.trans_le hC₂.1) c₀)) hK_pos)
              (mul_le_mul_of_nonneg_right hc₃_B2 zero_le)))
        · right; exact hx_fin
      have hdist_le :
          distFun (rieszPotentialReal α f) (volume.restrict (Metric.ball 0 r)) u ≤
            volume (Metric.ball 0 r ∩ {x | w < I₅ x}) +
              volume (Metric.ball 0 r ∩ {x | w < I₆ x}) := by
        rw [distFun_apply, Measure.restrict_apply' measurableSet_ball, inter_comm]
        exact ((measure_mono hsub_dist).trans (measure_union_le _ _)).trans
          (by rw [hnull_M, add_zero]; exact measure_union_le _ _)
      have hI₅_bound : ∀ x, I₅ x ≤ (2⁻¹ : ℝ≥0∞) * Vr ^ (mu - 1) := fun x ↦ by
        by_cases hxB1 : x ∈ B₁
        · change B₁.indicator _ x ≤ _; rw [indicator_of_mem hxB1]
          have hc₇_pos := constC7_pos (n := n) (α := α) (zero_lt_one.trans_le hC₁.1) c₀
          exact (ofRealYoung_div_le_half (mul_pos zero_lt_two hc₇_pos) hK_pos
            (by ring_nf; exact le_rfl)).trans (mul_le_mul_of_nonneg_left
            (rieszPotentialReal_bound_B1 hα hαn hlam0 hlam1 hmu0 hmu1 hC₁ hc₀_pos hK_pos
              hf.aestronglyMeasurable hK_eq.symm.le hr hxB1.1 hxB1.2.1 hxB1.2.2) zero_le)
        · simp [I₅, hxB1]
      have hterm5 : w * (Vr ^ (-mu) * volume (Metric.ball 0 r ∩ {x | w < I₅ x})) ≤ 2⁻¹ := by
        rcases le_or_gt ((2⁻¹ : ℝ≥0∞) * Vr ^ (mu - 1)) w with hw_big | hw_small
        · have hemp : Metric.ball 0 r ∩ {x | w < I₅ x} = ∅ := by
            ext x; simp only [mem_inter_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_and,
              not_lt]; intro _; exact (hI₅_bound x).trans hw_big
          simp [hemp]
        · calc w * (Vr ^ (-mu) * volume (Metric.ball 0 r ∩ {x | w < I₅ x}))
              ≤ w * (Vr ^ (-mu) * Vr) := by gcongr; exact measure_mono inter_subset_left
            _ ≤ ((2⁻¹ : ℝ≥0∞) * Vr ^ (mu - 1)) * (Vr ^ (-mu) * Vr) :=
                mul_le_mul_of_nonneg_right hw_small.le zero_le
            _ = 2⁻¹ * ((Vr ^ (mu - 1) * Vr ^ (-mu)) * Vr) := by ring
            _ = 2⁻¹ := by rw [← ENNReal.rpow_add (mu - 1) (-mu) hVr_pos.ne' hVr_top.ne,
                show (mu - 1) + -mu = -1 by ring, ENNReal.rpow_neg_one,
                ENNReal.inv_mul_cancel hVr_pos.ne' hVr_top.ne, mul_one]
      have hterm6 : w * (Vr ^ (-mu) * volume (Metric.ball 0 r ∩ {x | w < I₆ x})) ≤ 2⁻¹ := by
        have hw_real := ENNReal.toReal_pos hw_pos.ne' hw_lt.ne
        have hVr_real := ENNReal.toReal_pos hVr_pos.ne' hVr_top.ne
        set y : ℝ := 2 * w.toReal * (Vr.toReal ^ (lam - mu))
        have hy_pos : 0 < y :=
          mul_pos (mul_pos zero_lt_two hw_real) (Real.rpow_pos_of_pos hVr_real _)
        set v_nn : ℝ≥0 := ⟨Φ.inv y, Φ.inv_nonneg y⟩
        set u' : ℝ≥0 := c₀ * K * v_nn
        have hu'_pos : 0 < u' :=
          mul_pos (mul_pos hc₀_pos hK_pos) (NNReal.coe_pos.1 (Φ.inv_pos_of_pos hy_pos))
        have hsub6 : Metric.ball 0 r ∩ {x | w < I₆ x} ⊆
            (Metric.ball 0 r ∩ {x | (u' : ℝ≥0∞) < TauCeti.maximalFunction volume f x}) ∪
              {x | ¬ TauCeti.maximalFunction volume f x < ∞} := by
          intro x ⟨hxB, hxw⟩; by_cases hx_fin : TauCeti.maximalFunction volume f x < ∞
          · left; refine ⟨hxB, ?_⟩; by_cases hxB2 : x ∈ B₂
            · have hx_not_B1 : Vr ^ (lam - 1) <
                  ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (c₀ * K)) := by
                by_contra! hle; exact hxB2.2 ⟨hxB, hx_fin, hle⟩
              have hc₉_pos := constC9_pos (n := n) hα (zero_lt_one.trans_le hC₁.1)
                (zero_lt_one.trans_le hC₂.1) c₀
              have hI₆_le : I₆ x ≤ (2⁻¹ : ℝ≥0∞) * (Vr ^ (mu - lam) *
                  ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (c₀ * K))) := by
                change B₂.indicator _ x ≤ _; rw [indicator_of_mem hxB2]
                exact (ofRealYoung_div_le_half hc₉_pos hK_pos le_rfl).trans
                  (mul_le_mul_of_nonneg_left (rieszPotentialReal_bound_B2 hα hαn hlam0 hlam1
                    hC₁ hC₂ hc₀_pos hK_pos hf.aestronglyMeasurable hK_eq.symm.le hr hxB hx_fin
                    hx_not_B1) zero_le)
              have hlt' : w < (2⁻¹ : ℝ≥0∞) * (Vr ^ (mu - lam) *
                  ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (c₀ * K))) :=
                (show w < I₆ x from hxw).trans_le hI₆_le
              set q_nn : ℝ≥0 := ‖(TauCeti.maximalFunction volume f x).toReal‖₊ / (c₀ * K)
              have hq_pos : 0 < (q_nn : ℝ) := by
                by_contra! h0; have hz : (q_nn : ℝ) = 0 := le_antisymm h0 q_nn.coe_nonneg
                change w < (2⁻¹ : ℝ≥0∞) * (Vr ^ (mu - lam) * ofRealYoung Φ q_nn) at hlt'
                rw [ofRealYoung_apply, hz, Φ.map_zero, ENNReal.ofReal_zero, mul_zero,
                  mul_zero] at hlt'
                exact (not_lt.2 zero_le) hlt'
              have hlt'_r : w.toReal < 2⁻¹ * (Vr.toReal ^ (mu - lam) * Φ (q_nn : ℝ)) := by
                change w < (2⁻¹ : ℝ≥0∞) * (Vr ^ (mu - lam) * ofRealYoung Φ q_nn) at hlt'
                have hhalf : (2⁻¹ : ℝ≥0∞) = ENNReal.ofReal (2⁻¹ : ℝ) := by
                  rw [ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
                rw [show w = ENNReal.ofReal w.toReal from (ENNReal.ofReal_toReal hw_lt.ne).symm,
                  show Vr = ENNReal.ofReal Vr.toReal from (ENNReal.ofReal_toReal hVr_top.ne).symm,
                  hhalf, ENNReal.ofReal_rpow_of_pos hVr_real, ofRealYoung_apply,
                  ← ENNReal.ofReal_mul (Real.rpow_nonneg hVr_real.le _),
                  ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_lt_ofReal_iff
                  (mul_pos (by norm_num) (mul_pos (Real.rpow_pos_of_pos hVr_real _)
                    (Φ.pos_of_pos hq_pos)))] at hlt'
                exact hlt'
              have hy_lt : y < Φ (q_nn : ℝ) := by
                have hmul := mul_lt_mul_of_pos_left hlt'_r
                  (mul_pos zero_lt_two (Real.rpow_pos_of_pos hVr_real (lam - mu)))
                have hpow : Vr.toReal ^ (lam - mu) * Vr.toReal ^ (mu - lam) = 1 := by
                  rw [← Real.rpow_add hVr_real, show (lam - mu) + (mu - lam) = 0 by ring,
                    Real.rpow_zero]
                refine lt_of_eq_of_lt (by dsimp [y]; ring) (hmul.trans_eq ?_)
                calc 2 * Vr.toReal ^ (lam - mu) * (2⁻¹ * (Vr.toReal ^ (mu - lam) * Φ q_nn))
                    = (2 * 2⁻¹) * (Vr.toReal ^ (lam - mu) * Vr.toReal ^ (mu - lam)) *
                        Φ q_nn := by
                      ring
                  _ = Φ q_nn := by norm_num [hpow]
              have hv_lt : (v_nn : ℝ) < (q_nn : ℝ) := by
                by_contra! hle
                have hm := Φ.monotoneOn (mem_Ici.2 q_nn.coe_nonneg)
                  (mem_Ici.2 (Φ.inv_nonneg y)) hle
                rw [Φ.apply_inv hy_pos.le] at hm; exact hy_lt.not_ge hm
              dsimp only [q_nn] at hv_lt
              rw [NNReal.coe_div, NNReal.coe_mul, coe_nnNorm,
                Real.norm_of_nonneg ENNReal.toReal_nonneg, lt_div_iff₀ (by positivity),
                mul_comm _ ((c₀ : ℝ) * (K : ℝ))] at hv_lt
              change (u' : ℝ≥0∞) < TauCeti.maximalFunction volume f x
              rw [← ENNReal.ofReal_coe_nnreal,
                ENNReal.ofReal_lt_iff_lt_toReal u'.coe_nonneg hx_fin.ne]
              exact hv_lt
            · exfalso; have h0 : I₆ x = 0 := by simp [I₆, hxB2]
              change w < I₆ x at hxw; rw [h0] at hxw; exact (not_lt.2 zero_le) (hw_pos.trans hxw)
          · right; exact hx_fin
        have hcle : (weakMaximalConst n : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f ≤
            ((c₀ * K : ℝ≥0) : ℝ≥0∞) := by dsimp only [c₀]; rw [← hK_eq, ENNReal.coe_mul]
        have hweak_M := maximalFunction_weak_modular_bound_of_memCentralMorreyOrlicz hΦ₀ hlam0
          hlam1.le hf (mul_pos hc₀_pos hK_pos) hcle hr hu'_pos
        have hΦ_val : ofRealYoung Φ (u' / (c₀ * K)) = (2 : ℝ≥0∞) * w * Vr ^ (lam - mu) := by
          rw [show u' / (c₀ * K) = v_nn by dsimp [u']; rw [mul_div_cancel_left₀ _
            (mul_pos hc₀_pos hK_pos).ne'], ofRealYoung_apply,
            show (v_nn : ℝ) = Φ.inv y from rfl, Φ.apply_inv hy_pos.le]
          dsimp [y]; rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_toReal hw_lt.ne,
            ← ENNReal.ofReal_rpow_of_pos hVr_real, ENNReal.ofReal_toReal hVr_top.ne]
        rw [hΦ_val] at hweak_M
        have hmeas_le : volume (Metric.ball 0 r ∩ {x | w < I₆ x}) ≤
            volume (Metric.ball 0 r ∩ {x | (u' : ℝ≥0∞) < TauCeti.maximalFunction volume f x}) :=
          (measure_mono hsub6).trans ((measure_union_le _ _).trans_eq (by rw [hnull_M, add_zero]))
        calc w * (Vr ^ (-mu) * volume (Metric.ball 0 r ∩ {x | w < I₆ x}))
            ≤ w * (Vr ^ (-mu) * volume (Metric.ball 0 r ∩
                {x | (u' : ℝ≥0∞) < TauCeti.maximalFunction volume f x})) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmeas_le zero_le) zero_le
          _ = 2⁻¹ * (((2 : ℝ≥0∞) * w * Vr ^ (lam - mu)) * (Vr ^ (-lam) *
                volume (Metric.ball 0 r ∩
                  {x | (u' : ℝ≥0∞) < TauCeti.maximalFunction volume f x}))) := by
              have hpow : Vr ^ (lam - mu) * Vr ^ (-lam) = Vr ^ (-mu) := by
                rw [← ENNReal.rpow_add (lam - mu) (-lam) hVr_pos.ne' hVr_top.ne]; congr 1; ring
              have h2 : (2⁻¹ : ℝ≥0∞) * 2 = 1 :=
                ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top
              calc w * (Vr ^ (-mu) * _) =
                    (2⁻¹ * 2) * w * (Vr ^ (lam - mu) * Vr ^ (-lam)) * _ := by
                    rw [h2, one_mul, hpow, mul_assoc]
                _ = _ := by ring
          _ ≤ 2⁻¹ * 1 := mul_le_mul_of_nonneg_left hweak_M zero_le
          _ = 2⁻¹ := mul_one _
      calc ofRealYoung Ψ (u / (c₃ * K)) *
              (Vr ^ (-mu) * distFun (rieszPotentialReal α f) (volume.restrict (Metric.ball 0 r)) u)
          ≤ w * (Vr ^ (-mu) * (volume (Metric.ball 0 r ∩ {x | w < I₅ x}) +
              volume (Metric.ball 0 r ∩ {x | w < I₆ x}))) := by gcongr
        _ = w * (Vr ^ (-mu) * volume (Metric.ball 0 r ∩ {x | w < I₅ x})) +
              w * (Vr ^ (-mu) * volume (Metric.ball 0 r ∩ {x | w < I₆ x})) := by ring
        _ ≤ 2⁻¹ + 2⁻¹ := add_le_add hterm5 hterm6
        _ = 1 := ENNReal.inv_two_add_inv_two
  exact ⟨⟨hloc, hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.2)⟩, hnorm_le⟩

/-- Unconditional non-degenerate joint-hypothesis witness instantiating `theorem1_i` and
`theorem1_ii` at `n = 2`, `α = 1`, `λ = 1 / 8`, `μ = 3 / 4`, `C₁ = 12`, `C₂ = 7`,
`Φ(u) = u ^ (3 / 2)`, `Ψ(u) = u ^ 3`, and `f = 1_{B(0, 1)}`. -/
theorem theorem1_nonvacuity_witness :
    let Φ := MusielakOrliczSeq.OrliczFun.power (3 / 2) (by norm_num)
    let Ψ := MusielakOrliczSeq.OrliczFun.power 3 (by norm_num)
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball 0 1).indicator (fun _ ↦ 1)
    ((0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℕ)) ∧
      Theorem1ParamHyp (1 / 8) (3 / 4) ∧
      CondPhi14 2 1 (1 / 8) (3 / 4) 12 Φ Ψ ∧
      CondOrlicz15_2 2 1 (1 / 8) (3 / 4) 7 Φ Ψ ∧
      SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ)) ∧
      MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 8) f ∧
      centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 8) f ≠ 0 ∧
      (∃ C₃ : ℝ≥0, 1 ≤ C₃ ∧ ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 8) g →
          MemCentralMorreyOrlicz (ofRealYoung Ψ) (3 / 4) (rieszPotentialReal 1 g) ∧
            centralMorreyOrliczENorm (ofRealYoung Ψ) (3 / 4) (rieszPotentialReal 1 g) ≤
              (C₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 8) g) ∧
      (∃ c₃ : ℝ≥0, 1 ≤ c₃ ∧ ∀ g : EuclideanSpace ℝ (Fin 2) → ℝ,
        MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 8) g →
          MemWeakCentralMorreyOrlicz (ofRealYoung Ψ) (3 / 4) (rieszPotentialReal 1 g) ∧
            weakCentralMorreyOrliczENorm (ofRealYoung Ψ) (3 / 4) (rieszPotentialReal 1 g) ≤
              (c₃ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 8) g) := by
  dsimp only
  set Φ := MusielakOrliczSeq.OrliczFun.power (3 / 2) (by norm_num)
  set Ψ := MusielakOrliczSeq.OrliczFun.power 3 (by norm_num)
  set f : EuclideanSpace ℝ (Fin 2) → ℝ := (Metric.ball 0 1).indicator (fun _ ↦ 1)
  have hΦ₀ := isYoungFunction_ofRealYoung Φ
  have hαn : (0 : ℝ) < 1 ∧ (1 : ℝ) < (2 : ℕ) := ⟨by norm_num, by norm_num⟩
  have hparam : Theorem1ParamHyp (1 / 8) (3 / 4) := by
    rw [theorem1ParamHyp_iff]; left; norm_num
  have hC₁ : CondPhi14 2 1 (1 / 8) (3 / 4) 12 Φ Ψ := by
    rw [condPhi14_iff]
    refine ⟨by norm_num, fun u hu ↦ ?_⟩
    have hcongr :
        ∫⁻ t in Set.Ioi u,
            ENNReal.ofReal (t ^ ((1 : ℝ) / (2 : ℕ) - 1) * Φ.inv (t ^ ((1 : ℝ) / 8 - 1))) =
          ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ ((-1 / 12 : ℝ) - 1)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have ht0 : 0 < t := hu.trans ht
      dsimp [Φ]
      rw [MusielakOrliczSeq.OrliczFun.inv_power _ _ (Real.rpow_nonneg ht0.le _),
        ← Real.rpow_mul ht0.le, ← Real.rpow_add ht0]
      congr 2; norm_num
    rw [hcongr, TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) hu]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    dsimp [Ψ]
    rw [MusielakOrliczSeq.OrliczFun.inv_power _ _ (Real.rpow_nonneg hu.le _),
      ← Real.rpow_mul hu.le]
    have hexp : (-1 / 12 : ℝ) - 1 + 1 = ((3 : ℝ) / 4 - 1) * (1 / 3) := by norm_num
    rw [hexp]; ring
  have hC₂ : CondOrlicz15_2 2 1 (1 / 8) (3 / 4) 7 Φ Ψ := by
    rw [condOrlicz15_2_iff]
    refine ⟨by norm_num, fun u r hu hur ↦ ?_⟩
    have hr0 : 0 < r := hu.trans hur
    have hinv_Φ : ∀ t : ℝ, 0 < t →
        Φ.inv (r ^ ((1 : ℝ) / 8) / t) = r ^ (1 / 12 : ℝ) * t ^ (-2 / 3 : ℝ) := fun t ht ↦ by
      dsimp [Φ]
      rw [MusielakOrliczSeq.OrliczFun.inv_power _ _
        (div_nonneg (Real.rpow_nonneg hr0.le _) ht.le),
        Real.div_rpow (Real.rpow_nonneg hr0.le _) ht.le, div_eq_mul_inv,
        ← Real.rpow_mul hr0.le, ← Real.rpow_neg ht.le]
      congr 1 <;> congr 1 <;> norm_num
    have hpt : ENNReal.ofReal (u ^ ((1 : ℝ) / (2 : ℕ)) * Φ.inv (r ^ ((1 : ℝ) / 8) / u)) =
        ENNReal.ofReal (r ^ (1 / 12 : ℝ) * u ^ (-1 / 6 : ℝ)) := by
      rw [hinv_Φ u hu]
      congr 1
      rw [mul_left_comm, ← Real.rpow_add hu]
      congr 1; congr 1; norm_num
    have hint :
        ∫⁻ t in Set.Ioc u r,
            ENNReal.ofReal (t ^ ((1 : ℝ) / (2 : ℕ) - 1) * Φ.inv (r ^ ((1 : ℝ) / 8) / t)) ≤
          ENNReal.ofReal (6 * (r ^ (1 / 12 : ℝ) * u ^ (-1 / 6 : ℝ))) := by
      have h1 :
          ∫⁻ t in Set.Ioc u r,
              ENNReal.ofReal (t ^ ((1 : ℝ) / (2 : ℕ) - 1) * Φ.inv (r ^ ((1 : ℝ) / 8) / t)) ≤
            ENNReal.ofReal (r ^ (1 / 12 : ℝ)) *
              ∫⁻ t in Set.Ioi u, ENNReal.ofReal (t ^ ((-1 / 6 : ℝ) - 1)) := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        refine (lintegral_mono_set Set.Ioc_subset_Ioi_self).trans'
          (setLIntegral_mono' measurableSet_Ioc fun t ht ↦ ?_)
        have ht0 : 0 < t := hu.trans ht.1
        rw [hinv_Φ t ht0, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)]
        refine le_of_eq (congrArg ENNReal.ofReal ?_)
        rw [mul_left_comm, ← Real.rpow_add ht0]
        congr 1; congr 1; norm_num
      rw [TauCeti.lintegral_ofReal_rpow_Ioi_of_lt (by norm_num) hu,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hr0.le _)] at h1
      refine h1.trans_eq (congrArg ENNReal.ofReal ?_)
      have hexp : (-1 / 6 : ℝ) - 1 + 1 = -1 / 6 := by norm_num
      rw [hexp]; ring
    have hsum :
        ENNReal.ofReal (u ^ ((1 : ℝ) / (2 : ℕ)) * Φ.inv (r ^ ((1 : ℝ) / 8) / u)) +
          ∫⁻ t in Set.Ioc u r,
            ENNReal.ofReal (t ^ ((1 : ℝ) / (2 : ℕ) - 1) * Φ.inv (r ^ ((1 : ℝ) / 8) / t)) ≤
          ENNReal.ofReal (7 * (r ^ (1 / 12 : ℝ) * u ^ (-1 / 6 : ℝ))) := by
      refine (add_le_add hpt.le hint).trans ?_
      rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
      refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
      ring
    refine hsum.trans (ENNReal.ofReal_le_ofReal ?_)
    dsimp [Ψ]
    rw [MusielakOrliczSeq.OrliczFun.inv_power _ _
      (div_nonneg (Real.rpow_nonneg hr0.le _) hu.le),
      Real.div_rpow (Real.rpow_nonneg hr0.le _) hu.le, ← Real.rpow_mul hr0.le]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hru : (1 : ℝ) ≤ (r / u) ^ (1 / 6 : ℝ) :=
      Real.one_le_rpow ((one_le_div hu).2 hur.le) (by norm_num)
    have hmul := mul_le_mul_of_nonneg_left hru
      (mul_nonneg (Real.rpow_nonneg hr0.le (1 / 12 : ℝ)) (Real.rpow_nonneg hu.le (-1 / 6 : ℝ)))
    rw [mul_one, Real.div_rpow hr0.le hu.le] at hmul
    refine hmul.trans_eq ?_
    calc r ^ (1 / 12 : ℝ) * u ^ (-1 / 6 : ℝ) * (r ^ (1 / 6 : ℝ) / u ^ (1 / 6 : ℝ))
        = (r ^ (1 / 12 : ℝ) * r ^ (1 / 6 : ℝ)) / (u ^ (1 / 6 : ℝ) * u ^ (1 / 6 : ℝ)) := by
          rw [show (-1 / 6 : ℝ) = -(1 / 6 : ℝ) by norm_num, Real.rpow_neg hu.le]; ring
      _ = r ^ (3 / 4 * (1 / 3 : ℝ)) / u ^ (1 / 3 : ℝ) := by
          rw [← Real.rpow_add hr0, ← Real.rpow_add hu]
          congr 2 <;> norm_num
  have hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ)) := by
    rw [satisfiesPaperDelta2_youngComplement_iff hΦ₀, satisfiesDelta2_iff]
    refine ⟨8, fun s ↦ ?_⟩
    rw [youngComplement_apply, youngComplement_apply, ENNReal.mul_iSup]
    refine iSup_le fun t ↦ ?_
    set u : ℝ≥0 := t / 4
    have hu_eq : 4 * u = t := mul_div_cancel₀ _ (by norm_num)
    have h4pow : (4 : ℝ) ^ (3 / 2 : ℝ) = 8 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul zero_le_two,
        show (2 : ℝ) * (3 / 2) = (3 : ℝ) by norm_num]
      norm_num
    have hΦ_t : ofRealYoung Φ t = ((8 : ℝ≥0) : ℝ≥0∞) * ofRealYoung Φ u := by
      dsimp [Φ]
      simp only [ofRealYoung_apply, MusielakOrliczSeq.OrliczFun.power_apply]
      rw [← hu_eq, NNReal.coe_mul, Real.mul_rpow (NNReal.coe_nonneg _) u.coe_nonneg,
        NNReal.coe_ofNat, h4pow, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    have hmul_eq : (t : ℝ≥0∞) * ((2 * s : ℝ≥0) : ℝ≥0∞) =
        ((8 : ℝ≥0) : ℝ≥0∞) * ((u : ℝ≥0∞) * (s : ℝ≥0∞)) := by
      rw [← hu_eq, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.coe_ofNat, ENNReal.coe_ofNat,
        ENNReal.coe_ofNat]
      ring
    rw [hmul_eq, hΦ_t, ← ENNReal.mul_sub (fun _ _ ↦ ENNReal.coe_ne_top)]
    exact le_iSup
      (fun v : ℝ≥0 ↦ ((8 : ℝ≥0) : ℝ≥0∞) * ((v : ℝ≥0∞) * (s : ℝ≥0∞) - ofRealYoung Φ v)) u
  set V₁ : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1)
  have hV₁_pos : 0 < V₁ := Metric.measure_ball_pos volume 0 zero_lt_one
  have hV₁_top : V₁ ≠ ∞ := measure_ball_lt_top.ne
  set w₁ : ℝ≥0∞ := V₁ ^ ((1 / 8 : ℝ) - 1)
  have hw₁_pos : 0 < w₁ := ENNReal.rpow_pos hV₁_pos hV₁_top
  have hw₁_top : w₁ ≠ ∞ := ENNReal.rpow_ne_top_of_ne_zero hV₁_pos.ne' hV₁_top
  have hy₁_pos : 0 < youngInv (ofRealYoung Φ) w₁ := youngInv_pos_of_pos hΦ₀ hw₁_pos
  have hy₁_top : youngInv (ofRealYoung Φ) w₁ < ∞ := youngInv_lt_top_of_ne_top hΦ₀ hw₁_top
  have hw₁_div : w₁ = V₁ ^ (1 / 8 : ℝ) / V₁ := by
    dsimp [w₁]
    rw [sub_eq_add_neg, ENNReal.rpow_add _ _ hV₁_pos.ne' hV₁_top, ENNReal.rpow_neg_one,
      ← div_eq_mul_inv]
  have hball_f : ∀ r : ℝ, 0 < r →
      centralMorreyBallENorm (ofRealYoung Φ) (1 / 8) r f =
        (youngInv (ofRealYoung Φ)
          (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r) ^ (1 / 8 : ℝ) /
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (min r 1))))⁻¹ := fun r hr ↦ by
    have hinter :
        Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ∩ Metric.ball 0 1 =
          Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) (min r 1) := by
      ext x; simp [lt_min_iff]
    have hpos :
        0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r ∩ Metric.ball 0 1) := by
      rw [hinter]; exact Metric.measure_ball_pos volume 0 (lt_min hr zero_lt_one)
    dsimp [f]
    rw [centralMorreyBallENorm_indicator_one hΦ₀ (1 / 8) hr measurableSet_ball.nullMeasurableSet
      hpos, hinter]
  have hf_norm_le :
      centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 8) f ≤ (youngInv (ofRealYoung Φ) w₁)⁻¹ := by
    rw [centralMorreyOrliczENorm_le_iff]
    intro r hr
    rw [hball_f r hr]
    refine ENNReal.inv_le_inv.2 (monotone_youngInv (ofRealYoung Φ) ?_)
    set Vr : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) r)
    have hVr_pos : 0 < Vr := Metric.measure_ball_pos volume 0 hr
    have hVr_top : Vr ≠ ∞ := measure_ball_lt_top.ne
    rcases le_or_gt r 1 with hr1 | hr1
    · rw [min_eq_left hr1]
      change V₁ ^ ((1 / 8 : ℝ) - 1) ≤ Vr ^ (1 / 8 : ℝ) / Vr
      rw [div_eq_mul_inv (Vr ^ (1 / 8 : ℝ)) Vr,
        show Vr⁻¹ = Vr ^ (-1 : ℝ) from (ENNReal.rpow_neg_one Vr).symm,
        ← ENNReal.rpow_add _ _ hVr_pos.ne' hVr_top,
        show (1 / 8 : ℝ) + -1 = -((7 : ℝ) / 8) by norm_num,
        show (1 / 8 : ℝ) - 1 = -((7 : ℝ) / 8) by norm_num,
        ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2
        (ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball hr1)) (by norm_num))
    · rw [min_eq_right hr1.le, hw₁_div]
      exact ENNReal.div_le_div_right
        (ENNReal.rpow_le_rpow (measure_mono (Metric.ball_subset_ball hr1.le)) (by norm_num)) _
  have hf_mem : MemCentralMorreyOrlicz (ofRealYoung Φ) (1 / 8) f :=
    ⟨(locallyIntegrable_const (1 : ℝ)).indicator measurableSet_ball,
      hf_norm_le.trans_lt (ENNReal.inv_lt_top.2 hy₁_pos)⟩
  have hf_ne : centralMorreyOrliczENorm (ofRealYoung Φ) (1 / 8) f ≠ 0 := by
    have h1 : centralMorreyBallENorm (ofRealYoung Φ) (1 / 8) 1 f =
        (youngInv (ofRealYoung Φ) w₁)⁻¹ := by
      rw [hball_f 1 zero_lt_one, min_self, ← hw₁_div]
    have hpos_ball : (0 : ℝ≥0∞) < centralMorreyBallENorm (ofRealYoung Φ) (1 / 8) 1 f := by
      rw [h1]; exact ENNReal.inv_pos.2 hy₁_top.ne
    exact (hpos_ball.trans_le
      (centralMorreyBallENorm_le_centralMorreyOrliczENorm (ofRealYoung Φ)
        (1 / 8) zero_lt_one f)).ne'
  exact ⟨hαn, hparam, hC₁, hC₂, hΔ, hf_mem, hf_ne,
    theorem1_i hαn.1 hαn.2 hparam hC₁ hC₂ hΔ,
    theorem1_ii hαn.1 hαn.2 hparam hC₁ hC₂⟩

end Theorem1

end Papers.arxiv_2302_09538
