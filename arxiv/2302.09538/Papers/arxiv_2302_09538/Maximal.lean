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

public import Papers.arxiv_2302_09538.WeakAndLemmaOne
public import TauCeti.MeasureTheory.Integral.MaximalFunction

import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Measure.Prod
import TauCeti.Analysis.SpecialFunctions.Pow.Integral
import TauCeti.MeasureTheory.Integral.LayerCake
import TauCeti.MeasureTheory.Integral.Marcinkiewicz.Basic
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Maximal Operator Boundedness in Central Morrey–Orlicz Spaces and Hedberg's Lemma

This module formalizes the boundedness of the centred Hardy–Littlewood maximal operator in
strong and weak central Morrey–Orlicz spaces `M^{Φ, λ}(0)` and `WM^{Φ, λ}(0)`, together with
Hedberg's local pointwise estimate for the Riesz kernel on closed balls (formalized in Lean with
standard Lean axioms).

## Main declarations

* **Far-part & finiteness**: `maximalFunction_fin_zero`, `maximalFunction_indicator_compl_ball_le`,
  `ae_maximalFunction_lt_top_of_memCentralMorreyOrlicz`, `enorm_toReal_maximalFunction_ae`.
* **Weak maximal inequality (`[MM15]` Theorem 6(ii))**: `weakMaximalConst`,
  `maximalFunction_weak_modular_bound_of_memCentralMorreyOrlicz`,
  `weakCentralMorreyOrliczENorm_maximalFunction_le`, `mm15_theorem6_ii`.
* **Strong maximal inequality (`[MM15]` Theorem 6(i))**:
  `locallyIntegrable_of_centralMorreyOrliczENorm_lt_top`,
  `lintegral_ofRealYoung_maximalFunction_le`, `mm15_theorem6_i`.
* **Hedberg's local estimate**: `unitBallVolume`, `hedbergConstReal`, `lemma2_ennreal`, `lemma2`.

## Source correspondence

Corresponds to `main.tex`, Section 2:
* Strong and weak boundedness of the Hardy–Littlewood maximal operator on `M^{Φ, λ}(0)` (cited
  from Maligranda and Matsuoka `[MM15]`, Theorem 6(i)–(ii)).
* `\label{lemma2}`: Hedberg's pointwise estimate on closed balls `closedBall x r` with explicit
  constant `C_H = (2 ^ n / (2 ^ α - 1)) * v_n` (`unitBallVolume`, `hedbergConstReal`,
  `lemma2_ennreal`, `lemma2`).

## Formalization Notes

None.
-/

@[expose] public noncomputable section

namespace Papers.arxiv_2302_09538

open Filter MeasureTheory Metric PaperLib Set Topology
open scoped ENNReal NNReal

section SharedHelpers

private lemma isYoungFunction_ofRealYoung_orliczFun (Φ : MusielakOrliczSeq.OrliczFun) :
    IsYoungFunction (ofRealYoung Φ) := by rw [ofRealYoung_def]; exact Φ.isYoungFunction

private lemma centralMorreyOrliczENorm_inv_smul_le_one {n : ℕ} {Φ₀ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ₀) {lam : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ} {K : ℝ≥0}
    (hK_pos : 0 < K) (hK_le : centralMorreyOrliczENorm Φ₀ lam f ≤ (K : ℝ≥0∞)) :
    centralMorreyOrliczENorm Φ₀ lam ((K : ℝ)⁻¹ • f) ≤ 1 := by
  rw [centralMorreyOrliczENorm_const_smul hΦ, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (inv_nonneg.2 K.coe_nonneg)]
  calc ENNReal.ofReal (K : ℝ)⁻¹ * centralMorreyOrliczENorm Φ₀ lam f
      ≤ ENNReal.ofReal (K : ℝ)⁻¹ * (K : ℝ≥0∞) := mul_le_mul_of_nonneg_left hK_le zero_le
    _ = 1 := by
        rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (inv_nonneg.2 K.coe_nonneg),
          inv_mul_cancel₀ (NNReal.coe_ne_zero.2 hK_pos.ne'), ENNReal.ofReal_one]

private lemma setLIntegral_ball_two_mul_le {n : ℕ} {Φ₀ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ₀)
    {lam r : ℝ} (hr : 0 < r) {g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_meas : AEStronglyMeasurable g volume) (hg_norm : centralMorreyOrliczENorm Φ₀ lam g ≤ 1) :
    ∫⁻ y in Metric.ball 0 (2 * r), Φ₀ ‖g y‖₊ ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam := by
  have h2r : 0 < 2 * r := mul_pos two_pos hr
  have hV2r_pos := Metric.measure_ball_pos (volume : Measure (EuclideanSpace ℝ (Fin n))) 0 h2r
  have hV2r_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ≠ ∞ :=
    measure_ball_lt_top.ne
  have hball := (centralMorreyBallENorm_le_one_iff hΦ hg_meas.restrict).1
    ((centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ₀ lam h2r g).trans hg_norm)
  rw [ENNReal.rpow_neg] at hball
  exact ((ENNReal.inv_mul_le_iff (ENNReal.rpow_pos hV2r_pos hV2r_top).ne'
    (ENNReal.rpow_ne_top_of_ne_zero hV2r_pos.ne' hV2r_top)).1 hball).trans_eq (mul_one _)

private lemma ball_rpow_neg_mul_two_mul_rpow_le {n : ℕ} {lam r : ℝ} (hlam0 : 0 ≤ lam)
    (hlam1 : lam ≤ 1) (hr : 0 < r) :
    volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
        volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam ≤ (2 ^ n : ℝ≥0∞) := by
  set Vr : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
  have hVr_pos : 0 < Vr := Metric.measure_ball_pos volume 0 hr
  have hV2r_eq :
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) = (2 ^ n : ℝ≥0∞) * Vr := by
    dsimp [Vr]; rw [volume.addHaar_ball_mul_of_pos 0 two_pos, finrank_euclideanSpace_fin,
      ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]
  rw [hV2r_eq, ENNReal.mul_rpow_of_nonneg _ _ hlam0, ← mul_assoc, mul_comm (Vr ^ (-lam)),
    mul_assoc, ← ENNReal.rpow_add (-lam) lam hVr_pos.ne' measure_ball_lt_top.ne, neg_add_cancel,
    ENNReal.rpow_zero, mul_one]
  exact (ENNReal.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) hlam1).trans_eq
    (ENNReal.rpow_one _)

end SharedHelpers

section FarPartAndFiniteness

/-- In dimension `0`, the centred Hardy–Littlewood maximal function collapses to the extended
norm. -/
theorem maximalFunction_fin_zero {F : Type*} [ENorm F] (f : EuclideanSpace ℝ (Fin 0) → F)
    (x : EuclideanSpace ℝ (Fin 0)) :
    TauCeti.maximalFunction volume f x = ‖f x‖ₑ := by
  have hcongr : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin 0))),
      ‖f y‖ₑ = ‖(fun _ : EuclideanSpace ℝ (Fin 0) ↦ f x) y‖ₑ :=
    .of_forall fun y ↦ by rw [Subsingleton.elim y x]
  rw [TauCeti.maximalFunction_congr_ae hcongr, TauCeti.maximalFunction_const]

/-- Far-part pointwise bound on `B_r`: if `‖f‖_{M^{Φ₀, λ}(0)} ≤ 1`, then on `B_r` the maximal
function of `(B_{2r})ᶜ.indicator f` is bounded by `2 ^ (n + 1) * Φ₀⁻¹(|B_r| ^ (λ - 1))`. -/
theorem maximalFunction_indicator_compl_ball_le {n : ℕ} {Φ₀ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ₀) {lam r : ℝ} (hlam1 : lam ≤ 1) (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf_meas : AEStronglyMeasurable f volume)
    (hf_norm : centralMorreyOrliczENorm Φ₀ lam f ≤ 1) {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ Metric.ball 0 r) :
    TauCeti.maximalFunction volume ((Metric.ball 0 (2 * r))ᶜ.indicator f) x ≤
      (2 ^ (n + 1) : ℝ≥0∞) *
        youngInv Φ₀ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (lam - 1)) := by
  refine TauCeti.maximalFunction_le fun s hs ↦ ?_
  rcases le_or_gt s r with hsr | hrs
  · have hzero : ∀ y ∈ Metric.ball x s,
        ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ.indicator f y‖ₑ = 0 := fun y hy ↦ by
      have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) := by
        rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y x 0]
      simp [hy_ball]
    rw [setLAverage_eq, setLIntegral_congr_fun measurableSet_ball hzero, lintegral_zero,
      ENNReal.zero_div]; exact zero_le
  · have hsub : Metric.ball x s ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s) :=
      fun y hy ↦ by rw [mem_ball] at hx hy ⊢; linarith [dist_triangle y x 0]
    have h2s : 0 < 2 * s := by positivity
    set V2s : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s))
    set Vr : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
    have hV2s_pos : 0 < V2s := Metric.measure_ball_pos volume 0 h2s
    have hV2s_top : V2s < ∞ := measure_ball_lt_top
    have hV2s_eq : V2s = (2 ^ n : ℝ≥0∞) * volume (Metric.ball x s) := by
      dsimp [V2s]
      rw [volume.addHaar_ball_mul_of_pos 0 two_pos, finrank_euclideanSpace_fin,
        ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, volume.addHaar_ball_center x s]
    have hint_le : ∫⁻ y in Metric.ball x s,
          ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ.indicator f y‖ₑ ≤
        ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s),
          ‖f y‖ₑ * ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s)).indicator
            (fun _ ↦ (1 : ℝ)) y‖ₑ := by
      have hint_rhs : ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s),
            ‖f y‖ₑ * ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s)).indicator
              (fun _ ↦ (1 : ℝ)) y‖ₑ =
          ∫⁻ y in Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s), ‖f y‖ₑ :=
        setLIntegral_congr_fun measurableSet_ball fun y hy ↦ by
          rw [show ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s)).indicator
            (fun _ ↦ (1 : ℝ)) y‖ₑ = 1 by simp [hy], mul_one]
      rw [hint_rhs]
      exact (lintegral_mono_set (f := fun y ↦ ‖f y‖ₑ) hsub).trans' <|
        setLIntegral_mono' measurableSet_ball fun y _ ↦ by
          by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r) <;> simp [hy]
    have h1 := lemma1_i hΦ lam h2s hf_meas.restrict
      ((aestronglyMeasurable_const (b := (1 : ℝ))).indicator
        (measurableSet_ball (x := (0 : EuclideanSpace ℝ (Fin n))) (ε := 2 * s))).restrict
    have h2 := lemma1_ii_self (n := n) hΦ lam h2s
    have hnorm_2s := (centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ₀ lam h2s f).trans hf_norm
    have hV_pow : V2s ^ lam * V2s ^ (1 - lam) = V2s := by
      rw [← ENNReal.rpow_add lam (1 - lam) hV2s_pos.ne' hV2s_top.ne, add_sub_cancel,
        ENNReal.rpow_one]
    have hinv_le : youngInv Φ₀ (V2s ^ (lam - 1)) ≤ youngInv Φ₀ (Vr ^ (lam - 1)) := by
      refine monotone_youngInv Φ₀ ?_; rw [← neg_sub 1 lam, ENNReal.rpow_neg, ENNReal.rpow_neg]
      exact ENNReal.inv_le_inv.2 (ENNReal.rpow_le_rpow
        (measure_mono (Metric.ball_subset_ball (by linarith))) (sub_nonneg.2 hlam1))
    have hmain : ∫⁻ y in Metric.ball x s,
          ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ.indicator f y‖ₑ ≤
        (2 ^ (n + 1) : ℝ≥0∞) * volume (Metric.ball x s) * youngInv Φ₀ (Vr ^ (lam - 1)) := calc
      ∫⁻ y in Metric.ball x s,
            ‖(Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r))ᶜ.indicator f y‖ₑ
          ≤ 2 * V2s ^ lam * centralMorreyBallENorm Φ₀ lam (2 * s) f *
              centralMorreyBallENorm (youngComplement Φ₀) lam (2 * s)
                ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s)).indicator
                  (fun _ ↦ (1 : ℝ))) := hint_le.trans h1
      _ ≤ 2 * (V2s ^ lam * V2s ^ (1 - lam)) * youngInv Φ₀ (V2s ^ (lam - 1)) := by
          calc 2 * V2s ^ lam * centralMorreyBallENorm Φ₀ lam (2 * s) f *
                centralMorreyBallENorm (youngComplement Φ₀) lam (2 * s)
                  ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * s)).indicator
                    (fun _ ↦ (1 : ℝ)))
              ≤ 2 * V2s ^ lam * 1 * (V2s ^ (1 - lam) * youngInv Φ₀ (V2s ^ (lam - 1))) :=
                mul_le_mul (mul_le_mul_of_nonneg_left hnorm_2s zero_le) h2 zero_le zero_le
            _ = 2 * (V2s ^ lam * V2s ^ (1 - lam)) * youngInv Φ₀ (V2s ^ (lam - 1)) := by ring
      _ = 2 * V2s * youngInv Φ₀ (V2s ^ (lam - 1)) := by rw [hV_pow]
      _ ≤ (2 ^ (n + 1) : ℝ≥0∞) * volume (Metric.ball x s) * youngInv Φ₀ (Vr ^ (lam - 1)) := by
          nth_rw 1 [hV2s_eq]
          calc 2 * ((2 ^ n : ℝ≥0∞) * volume (Metric.ball x s)) * youngInv Φ₀ (V2s ^ (lam - 1))
              ≤ 2 * ((2 ^ n : ℝ≥0∞) * volume (Metric.ball x s)) *
                  youngInv Φ₀ (Vr ^ (lam - 1)) := by gcongr
            _ = _ := by rw [pow_succ']; ring
    rw [setLAverage_eq, ENNReal.div_le_iff_le_mul
      (Or.inl (Metric.measure_ball_pos volume x hs).ne') (Or.inl measure_ball_lt_top.ne)]
    exact hmain.trans_eq (by ring)

/-- Every function in `M^{Φ₀, λ}(0)` (`λ ≤ 1`) has an almost-everywhere finite centred
Hardy–Littlewood maximal function. -/
theorem ae_maximalFunction_lt_top_of_memCentralMorreyOrlicz {n : ℕ} {Φ₀ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ₀) {lam : ℝ} (hlam1 : lam ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCentralMorreyOrlicz Φ₀ lam f) :
    ∀ᵐ x ∂volume, TauCeti.maximalFunction volume f x < ∞ := by
  rcases eq_or_ne (centralMorreyOrliczENorm Φ₀ lam f) 0 with h0 | hne0
  · have hae0 : f =ᵐ[volume] 0 := ((centralMorreyOrliczENorm_eq_zero_iff hΦ
      hf.aestronglyMeasurable).1 h0).mono fun _ hx ↦ norm_eq_zero.1 hx
    exact .of_forall fun x ↦ by
      rw [TauCeti.maximalFunction_congr_ae (hae0.mono fun _ hy ↦ by rw [hy]),
        TauCeti.maximalFunction_zero]; exact ENNReal.zero_lt_top
  · set K : ℝ≥0 := (centralMorreyOrliczENorm Φ₀ lam f).toNNReal
    have hK_pos : 0 < K := ENNReal.toNNReal_pos hne0 hf.centralMorreyOrliczENorm_lt_top.ne
    have hK_coe : (K : ℝ≥0∞) = centralMorreyOrliczENorm Φ₀ lam f :=
      ENNReal.coe_toNNReal hf.centralMorreyOrliczENorm_lt_top.ne
    set g : EuclideanSpace ℝ (Fin n) → ℝ := (K : ℝ)⁻¹ • f
    have hg_meas : AEStronglyMeasurable g volume := hf.aestronglyMeasurable.const_smul _
    have hg_norm := centralMorreyOrliczENorm_inv_smul_le_one hΦ hK_pos hK_coe.symm.le
    have hball : ∀ k : ℕ,
        ∀ᵐ x ∂(volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1))),
          TauCeti.maximalFunction volume g x < ∞ := fun k ↦ by
      set r : ℝ := (k : ℝ) + 1; have hr : 0 < r := by positivity
      set g₁ : EuclideanSpace ℝ (Fin n) → ℝ := (Metric.ball 0 (2 * r)).indicator g
      set g₂ : EuclideanSpace ℝ (Fin n) → ℝ := (Metric.ball 0 (2 * r))ᶜ.indicator g
      have hg₁_meas : AEStronglyMeasurable g₁ volume := hg_meas.indicator measurableSet_ball
      have hg₁_int : Integrable g₁ volume := (integrable_indicator_iff measurableSet_ball).2
        (((hf.locallyIntegrable.smul _).integrableOn_isCompact
          (isCompact_closedBall 0 (2 * r))).mono_set ball_subset_closedBall)
      have hfar_lt : (2 ^ (n + 1) : ℝ≥0∞) *
          youngInv Φ₀ (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (lam - 1)) < ∞ :=
        ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
          (youngInv_lt_top_of_ne_top hΦ (ENNReal.rpow_ne_top_of_ne_zero
            (Metric.measure_ball_pos volume 0 hr).ne' measure_ball_lt_top.ne))
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae
        (TauCeti.ae_maximalFunction_lt_top volume g₁ hg₁_int.hasFiniteIntegral.ne)] with x hx hx₁
      have hadd := TauCeti.maximalFunction_add_le hg₁_meas.eNorm x (g := g₂)
      rw [Set.indicator_self_add_compl] at hadd
      exact hadd.trans_lt (ENNReal.add_lt_top.2 ⟨hx₁,
        (maximalFunction_indicator_compl_ball_le hΦ hlam1 hr hg_meas hg_norm hx).trans_lt
          hfar_lt⟩)
    have hae_g : ∀ᵐ x ∂volume, TauCeti.maximalFunction volume g x < ∞ := by
      rw [ae_iff]
      refine nonpos_iff_eq_zero.1 ((measure_mono (fun x hx ↦ ?_)).trans
        ((measure_iUnion_le (fun k : ℕ ↦ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) ((k : ℝ) + 1)
          ∩ {x | ¬ TauCeti.maximalFunction volume g x < ∞})).trans (tsum_eq_zero_iff.2 fun k ↦ by
            rw [inter_comm, ← Measure.restrict_apply₀' measurableSet_ball.nullMeasurableSet]
            exact ae_iff.1 (hball k)).le))
      obtain ⟨k, hk⟩ := exists_nat_gt ‖x‖
      exact mem_iUnion.2 ⟨k, mem_ball_zero_iff.2 (hk.trans (by linarith)), hx⟩
    refine hae_g.mono fun x hx ↦ ?_
    rw [show f = (K : ℝ) • g by dsimp [g]; rw [smul_inv_smul₀ (NNReal.coe_ne_zero.2 hK_pos.ne')],
      TauCeti.maximalFunction_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg K.coe_nonneg,
      ENNReal.ofReal_coe_nnreal]
    exact ENNReal.mul_lt_top ENNReal.coe_lt_top hx

/-- For `f ∈ M^{Φ₀, λ}(0)` (`λ ≤ 1`), `‖(M f x).toReal‖ₑ = M f x` almost everywhere. -/
theorem enorm_toReal_maximalFunction_ae {n : ℕ} {Φ₀ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ₀)
    {lam : ℝ} (hlam1 : lam ≤ 1) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemCentralMorreyOrlicz Φ₀ lam f) :
    (fun x ↦ ‖(TauCeti.maximalFunction volume f x).toReal‖ₑ) =ᵐ[volume]
      TauCeti.maximalFunction volume f :=
  (ae_maximalFunction_lt_top_of_memCentralMorreyOrlicz hΦ hlam1 hf).mono fun _ hx ↦ by
    dsimp only; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hx.ne]

end FarPartAndFiniteness

section WeakMaximalInequality

/-- Explicit dimensional constant `c₀ = (2 ^ (n + 1) + 2) * 8 ^ n` for the weak maximal
inequality on `M^{Φ₀, λ}(0)`. -/
def weakMaximalConst (n : ℕ) : ℝ≥0 :=
  (2 ^ (n + 1) + 2) * 8 ^ n

/-- Definitional unfolding of `weakMaximalConst`. -/
theorem weakMaximalConst_def (n : ℕ) :
    weakMaximalConst n = (2 ^ (n + 1) + 2) * 8 ^ n :=
  rfl

/-- `1 < weakMaximalConst n` for every dimension `n`. -/
theorem one_lt_weakMaximalConst (n : ℕ) : 1 < weakMaximalConst n := by
  rw [weakMaximalConst_def]
  have h1 : (1 : ℝ≥0) ≤ 2 ^ (n + 1) := one_le_pow₀ one_le_two
  have h2 : (1 : ℝ≥0) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
  calc (1 : ℝ≥0) < (1 + 2) * 1 := by norm_num
    _ ≤ (2 ^ (n + 1) + 2) * 8 ^ n := by gcongr

private lemma maximalFunction_weak_modular_unit_bound {n : ℕ} {Φ₀ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ₀) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg_meas : AEStronglyMeasurable g volume)
    (hg_norm : centralMorreyOrliczENorm Φ₀ lam g ≤ 1) {r : ℝ} (hr : 0 < r) {u : ℝ≥0}
    (hu : 0 < u) :
    Φ₀ (u / weakMaximalConst n) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
          volume (Metric.ball 0 r ∩ {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume g x})) ≤
      1 := by
  set u₀ : ℝ≥0 := u / weakMaximalConst n
  have hwc_pos : 0 < weakMaximalConst n := zero_lt_one.trans (one_lt_weakMaximalConst n)
  have hu₀_pos : 0 < u₀ := div_pos hu hwc_pos
  set Vr : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
  have hVr_pos : 0 < Vr := Metric.measure_ball_pos volume 0 hr
  have hVr_top : Vr < ∞ := measure_ball_lt_top
  rcases le_or_gt (Φ₀ u₀) (Vr ^ (lam - 1)) with hsmall | hlarge
  · have hmeas_le : volume (Metric.ball 0 r ∩
        {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume g x}) ≤ Vr :=
      measure_mono inter_subset_left
    have hpow_mul : Vr ^ (lam - 1) * (Vr ^ (-lam) * Vr) = 1 := by
      have h1 : Vr ^ (-lam) * Vr = Vr ^ (1 - lam) := by
        nth_rw 2 [← ENNReal.rpow_one Vr]
        rw [← ENNReal.rpow_add (-lam) 1 hVr_pos.ne' hVr_top.ne]; congr 1; ring
      rw [h1, ← ENNReal.rpow_add (lam - 1) (1 - lam) hVr_pos.ne' hVr_top.ne]; simp
    exact (mul_le_mul' hsmall (mul_le_mul_of_nonneg_left hmeas_le zero_le)).trans_eq hpow_mul
  · have hy_le_u₀ : youngInv Φ₀ (Vr ^ (lam - 1)) ≤ (u₀ : ℝ≥0∞) := youngInv_le_of_lt hlarge
    set g₁ : EuclideanSpace ℝ (Fin n) → ℝ := (Metric.ball 0 (2 * r)).indicator g
    set g₂ : EuclideanSpace ℝ (Fin n) → ℝ := (Metric.ball 0 (2 * r))ᶜ.indicator g
    have hg₁_meas : AEStronglyMeasurable g₁ volume := hg_meas.indicator measurableSet_ball
    set t₀ : ℝ≥0 := 8 ^ n * u₀
    have ht₀_pos : 0 < t₀ := mul_pos (pow_pos (by norm_num) n) hu₀_pos
    set S : Set (EuclideanSpace ℝ (Fin n)) := {y | t₀ < ‖g₁ y‖₊}
    have hS_meas : NullMeasurableSet S volume :=
      nullMeasurableSet_lt aemeasurable_const hg₁_meas.nnNorm.aemeasurable
    set g₁_hi : EuclideanSpace ℝ (Fin n) → ℝ := S.indicator g₁
    set g₁_lo : EuclideanSpace ℝ (Fin n) → ℝ := Sᶜ.indicator g₁
    have hg₁_hi_meas : AEStronglyMeasurable g₁_hi volume := hg₁_meas.indicator₀ hS_meas
    have hMg₁_lo : ∀ x, TauCeti.maximalFunction volume g₁_lo x ≤ (t₀ : ℝ≥0∞) := fun x ↦
      (TauCeti.maximalFunction_le_eLpNormEssSup volume g₁_lo x).trans <|
        eLpNormEssSup_le_of_ae_eNorm_bound <| .of_forall fun y ↦ by
          by_cases hy : y ∈ S
          · simp [g₁_lo, hy]
          · rw [show g₁_lo y = g₁ y from indicator_of_mem hy g₁, eNorm_eq_nnNorm,
              ENNReal.coe_le_coe]
            exact not_lt.1 (by simpa [S] using hy)
    have hsub_hi :
        Metric.ball 0 r ∩ {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume g x} ⊆
          {x | (t₀ : ℝ≥0∞) < TauCeti.maximalFunction volume g₁_hi x} := by
      intro x ⟨hxr, hux⟩
      have hadd₁ := TauCeti.maximalFunction_add_le hg₁_meas.eNorm x (g := g₂)
      have hadd₂ := TauCeti.maximalFunction_add_le hg₁_hi_meas.eNorm x (g := g₁_lo)
      rw [Set.indicator_self_add_compl] at hadd₁ hadd₂
      have hMg₂ : TauCeti.maximalFunction volume g₂ x ≤ (2 ^ (n + 1) : ℝ≥0∞) * (t₀ : ℝ≥0∞) := by
        have h1 := (maximalFunction_indicator_compl_ball_le hΦ hlam1 hr hg_meas hg_norm
          hxr).trans (mul_le_mul_of_nonneg_left hy_le_u₀ zero_le)
        have h8 : (1 : ℝ≥0∞) ≤ 8 ^ n := one_le_pow₀ (by norm_num)
        refine h1.trans ?_
        rw [ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]
        calc (2 ^ (n + 1) : ℝ≥0∞) * (u₀ : ℝ≥0∞)
            = (2 ^ (n + 1) : ℝ≥0∞) * (1 * (u₀ : ℝ≥0∞)) := by rw [one_mul]
          _ ≤ (2 ^ (n + 1) : ℝ≥0∞) * (8 ^ n * (u₀ : ℝ≥0∞)) := by gcongr
      have hu_eq : (u : ℝ≥0∞) = ((2 ^ (n + 1) : ℝ≥0∞) + 2) * (t₀ : ℝ≥0∞) := by
        have hu' : u = (2 ^ (n + 1) + 2) * t₀ := by
          dsimp [t₀, u₀]; rw [← mul_assoc, ← weakMaximalConst_def, mul_div_cancel₀ _ hwc_pos.ne']
        rw [hu']; push_cast; rfl
      by_contra hnot
      simp only [mem_ofPred_eq, not_lt] at hnot
      have hle : TauCeti.maximalFunction volume g x ≤ (u : ℝ≥0∞) := by
        calc
          TauCeti.maximalFunction volume g x
            ≤ TauCeti.maximalFunction volume g₁ x + TauCeti.maximalFunction volume g₂ x := hadd₁
          _ ≤ (TauCeti.maximalFunction volume g₁_hi x + TauCeti.maximalFunction volume g₁_lo x) +
                TauCeti.maximalFunction volume g₂ x := add_le_add hadd₂ le_rfl
          _ ≤ ((t₀ : ℝ≥0∞) + (t₀ : ℝ≥0∞)) + (2 ^ (n + 1) : ℝ≥0∞) * (t₀ : ℝ≥0∞) :=
              add_le_add (add_le_add hnot (hMg₁_lo x)) hMg₂
          _ = (u : ℝ≥0∞) := by rw [hu_eq]; ring
      exact hux.not_ge hle
    have hS_sub : S ⊆ Metric.ball 0 (2 * r) := fun y (hy : t₀ < ‖g₁ y‖₊) ↦ by
      by_contra hy_not; simp [g₁, hy_not] at hy
    have hmod_2r := setLIntegral_ball_two_mul_le hΦ hr hg_meas hg_norm
    rcases eq_or_ne (Φ₀ u₀) ∞ with htop | hfin
    · have hS_zero : volume S = 0 := by
        have hconst : (∞ : ℝ≥0∞) * volume S ≤
            volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam := calc
          (∞ : ℝ≥0∞) * volume S = ∫⁻ _ in S, (∞ : ℝ≥0∞) := (setLIntegral_const _ _).symm
          _ = ∫⁻ y in S, Φ₀ ‖g y‖₊ := setLIntegral_congr_fun₀ hS_meas fun y hy ↦ by
              have hy' : t₀ < ‖g₁ y‖₊ := hy
              rw [show g₁ y = g y from indicator_of_mem (hS_sub hy) g] at hy'
              exact (top_le_iff.1 (htop ▸ hΦ.monotone ((le_mul_of_one_le_left zero_le
                (one_le_pow₀ (by norm_num))).trans hy'.le))).symm
          _ ≤ ∫⁻ y in Metric.ball 0 (2 * r), Φ₀ ‖g y‖₊ := lintegral_mono_set hS_sub
          _ ≤ _ := hmod_2r
        by_contra hS0; rw [ENNReal.top_mul hS0] at hconst
        exact (ENNReal.rpow_ne_top_of_ne_zero (Metric.measure_ball_pos volume 0
          (mul_pos two_pos hr)).ne' measure_ball_lt_top.ne) (top_le_iff.1 hconst)
      have hint0 : ∫⁻ y, ‖g₁_hi y‖ₑ = 0 := by
        rw [show (fun y ↦ ‖g₁_hi y‖ₑ) = S.indicator (fun y ↦ ‖g₁ y‖ₑ) by
            ext y; by_cases hy : y ∈ S <;> simp [g₁_hi, hy],
          lintegral_indicator₀ hS_meas, Measure.restrict_eq_zero.2 hS_zero, lintegral_zero_measure]
      have hweak := TauCeti.mul_measure_lt_maximalFunction_le volume g₁_hi (t₀ : ℝ≥0∞)
      rw [hint0, mul_zero] at hweak
      have hm0 := (mul_eq_zero.1 (nonpos_iff_eq_zero.1 hweak)).resolve_left
        (ENNReal.coe_ne_zero.2 ht₀_pos.ne')
      rw [nonpos_iff_eq_zero.1 ((measure_mono hsub_hi).trans_eq hm0), mul_zero, mul_zero]
      exact zero_le_one
    · have hweak := TauCeti.mul_measure_lt_maximalFunction_le volume g₁_hi (t₀ : ℝ≥0∞)
      rw [finrank_euclideanSpace_fin] at hweak
      have hS_int : ∫⁻ y, ‖g₁_hi y‖ₑ = ∫⁻ y in S, ‖g y‖ₑ := by
        rw [show (fun y ↦ ‖g₁_hi y‖ₑ) = S.indicator (fun y ↦ ‖g y‖ₑ) by
            ext y; by_cases hy : y ∈ S
            · simp [g₁_hi, g₁, hy, hS_sub hy]
            · simp [g₁_hi, hy], lintegral_indicator₀ hS_meas]
      have hΦ_mul : Φ₀ u₀ * ∫⁻ y in S, ‖g y‖ₑ ≤
          (u₀ : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam := calc
        Φ₀ u₀ * ∫⁻ y in S, ‖g y‖ₑ = ∫⁻ y in S, Φ₀ u₀ * ‖g y‖ₑ :=
          (lintegral_const_mul' _ _ hfin).symm
        _ ≤ ∫⁻ y in S, (u₀ : ℝ≥0∞) * Φ₀ ‖g y‖₊ := by
            refine lintegral_mono_ae ?_
            filter_upwards [ae_restrict_mem₀ hS_meas] with y hy
            have hy' : t₀ < ‖g₁ y‖₊ := hy
            rw [show g₁ y = g y from indicator_of_mem (hS_sub hy) g] at hy'
            have hle_y : u₀ ≤ ‖g y‖₊ :=
              (le_mul_of_one_le_left zero_le (one_le_pow₀ (by norm_num))).trans hy'.le
            have hy_pos : 0 < ‖g y‖₊ := hu₀_pos.trans_le hle_y
            have hsc := hΦ.map_mul_le (div_le_one_of_le₀ hle_y zero_le) ‖g y‖₊
            rw [div_mul_cancel₀ u₀ hy_pos.ne'] at hsc
            calc Φ₀ u₀ * ‖g y‖ₑ
                ≤ (((u₀ / ‖g y‖₊ : ℝ≥0) : ℝ≥0∞) * Φ₀ ‖g y‖₊) * (‖g y‖₊ : ℝ≥0∞) := by
                  rw [eNorm_eq_nnNorm]; gcongr
              _ = (u₀ : ℝ≥0∞) * Φ₀ ‖g y‖₊ := by
                  rw [mul_right_comm, ← ENNReal.coe_mul, div_mul_cancel₀ u₀ hy_pos.ne']
        _ = (u₀ : ℝ≥0∞) * ∫⁻ y in S, Φ₀ ‖g y‖₊ := lintegral_const_mul' _ _ ENNReal.coe_ne_top
        _ ≤ (u₀ : ℝ≥0∞) * volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam :=
            mul_le_mul_of_nonneg_left ((lintegral_mono_set hS_sub).trans hmod_2r) zero_le
      have hV2r_lam_le := ball_rpow_neg_mul_two_mul_rpow_le (n := n) hlam0 hlam1 hr
      have hchain : ((u₀ : ℝ≥0∞) * (8 ^ n : ℝ≥0∞)) * (Φ₀ u₀ * (Vr ^ (-lam) *
            volume (Metric.ball 0 r ∩ {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume g x}))) ≤
          ((u₀ : ℝ≥0∞) * 8 ^ n) * 1 := calc
        ((u₀ : ℝ≥0∞) * (8 ^ n : ℝ≥0∞)) * (Φ₀ u₀ * (Vr ^ (-lam) *
            volume (Metric.ball 0 r ∩ {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume g x})))
            = (Φ₀ u₀ * Vr ^ (-lam)) * ((t₀ : ℝ≥0∞) * volume (Metric.ball 0 r ∩
                {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume g x})) := by
                simp only [t₀, ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_ofNat]; ring
          _ ≤ (Φ₀ u₀ * Vr ^ (-lam)) * ((t₀ : ℝ≥0∞) *
                volume {x | (t₀ : ℝ≥0∞) < TauCeti.maximalFunction volume g₁_hi x}) := by gcongr
          _ ≤ (Φ₀ u₀ * Vr ^ (-lam)) * (4 ^ n * ∫⁻ y in S, ‖g y‖ₑ) := by rw [← hS_int]; gcongr
          _ = (4 ^ n : ℝ≥0∞) * Vr ^ (-lam) * (Φ₀ u₀ * ∫⁻ y in S, ‖g y‖ₑ) := by ring
          _ ≤ (4 ^ n : ℝ≥0∞) * Vr ^ (-lam) * ((u₀ : ℝ≥0∞) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam) :=
              mul_le_mul_of_nonneg_left hΦ_mul zero_le
          _ = (u₀ : ℝ≥0∞) * ((4 ^ n : ℝ≥0∞) * (Vr ^ (-lam) *
                volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam)) := by ring
          _ ≤ (u₀ : ℝ≥0∞) * ((4 ^ n : ℝ≥0∞) * (2 ^ n : ℝ≥0∞)) := by gcongr
          _ = ((u₀ : ℝ≥0∞) * (8 ^ n : ℝ≥0∞)) * 1 := by
              rw [mul_one, ← mul_pow, show (4 : ℝ≥0∞) * 2 = 8 by norm_num]
      exact (ENNReal.mul_le_mul_iff_right (mul_ne_zero (ENNReal.coe_ne_zero.2 hu₀_pos.ne')
        (pow_ne_zero n (by norm_num)))
        (ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.pow_lt_top (by norm_num)).ne)).1 hchain

/-- Direct `ℝ≥0∞`-level-set weak modular bound for `TauCeti.maximalFunction` on `M^{Φ₀, λ}(0)`:
whenever `weakMaximalConst n * ‖f‖_{M^{Φ₀, λ}(0)} ≤ c` (`c > 0`), for all `r > 0` and `u > 0`,
`Φ₀ (u / c) * |B_r| ^ (-λ) * |B_r ∩ {x | u < M f x}| ≤ 1`. -/
theorem maximalFunction_weak_modular_bound_of_memCentralMorreyOrlicz {n : ℕ} {Φ₀ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ₀) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : MemCentralMorreyOrlicz Φ₀ lam f) {c : ℝ≥0}
    (hc : 0 < c)
    (hcle : (weakMaximalConst n : ℝ≥0∞) * centralMorreyOrliczENorm Φ₀ lam f ≤ (c : ℝ≥0∞))
    {r : ℝ} (hr : 0 < r) {u : ℝ≥0} (hu : 0 < u) :
    Φ₀ (u / c) *
        (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r) ^ (-lam) *
          volume (Metric.ball 0 r ∩ {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume f x})) ≤
      1 := by
  have hwc_pos : 0 < weakMaximalConst n := zero_lt_one.trans (one_lt_weakMaximalConst n)
  set K : ℝ≥0 := c / weakMaximalConst n
  have hK_pos : 0 < K := div_pos hc hwc_pos
  set g : EuclideanSpace ℝ (Fin n) → ℝ := (K : ℝ)⁻¹ • f
  have hK_le : centralMorreyOrliczENorm Φ₀ lam f ≤ (K : ℝ≥0∞) := by
    rw [show (K : ℝ≥0∞) = (c : ℝ≥0∞) / (weakMaximalConst n : ℝ≥0∞) by
      dsimp [K]; rw [ENNReal.coe_div hwc_pos.ne']]
    exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.coe_ne_zero.2 hwc_pos.ne'))
      (Or.inl ENNReal.coe_ne_top)).2 (by rwa [mul_comm])
  have hg_norm := centralMorreyOrliczENorm_inv_smul_le_one hΦ hK_pos hK_le
  have hf_eq : f = (K : ℝ) • g := by
    dsimp [g]; rw [smul_inv_smul₀ (NNReal.coe_ne_zero.2 hK_pos.ne')]
  have hset : {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume f x} =
      {x | ((u / K : ℝ≥0) : ℝ≥0∞) < TauCeti.maximalFunction volume g x} := by
    ext x; simp only [mem_ofPred_eq]; nth_rw 1 [hf_eq]
    rw [TauCeti.maximalFunction_const_smul, Real.eNorm_eq_ofReal_abs,
      abs_of_nonneg K.coe_nonneg, ENNReal.ofReal_coe_nnreal, ENNReal.coe_div hK_pos.ne',
      ENNReal.div_lt_iff (Or.inl (ENNReal.coe_ne_zero.2 hK_pos.ne')) (Or.inl ENNReal.coe_ne_top),
      mul_comm]
  have hdiv : (u / K) / weakMaximalConst n = u / c := by dsimp [K]; field_simp [hwc_pos.ne']
  rw [hset, ← hdiv]
  exact maximalFunction_weak_modular_unit_bound hΦ hlam0 hlam1
    (hf.aestronglyMeasurable.const_smul _) hg_norm hr (div_pos hu hK_pos)

/-- Weak boundedness of the centred Hardy–Littlewood maximal operator from `M^{Φ₀, λ}(0)` to
`WM^{Φ₀, λ}(0)` for any Young function `Φ₀` and `0 ≤ λ ≤ 1`. -/
theorem weakCentralMorreyOrliczENorm_maximalFunction_le (n : ℕ) {Φ₀ : ℝ≥0 → ℝ≥0∞}
    (hΦ : IsYoungFunction Φ₀) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∃ c₀ : ℝ≥0, 1 < c₀ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz Φ₀ lam f →
        weakCentralMorreyOrliczENorm Φ₀ lam
            (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) ≤
          (c₀ : ℝ≥0∞) * centralMorreyOrliczENorm Φ₀ lam f := by
  refine ⟨weakMaximalConst n, one_lt_weakMaximalConst n, fun f hf ↦ ?_⟩
  rcases eq_or_ne (centralMorreyOrliczENorm Φ₀ lam f) 0 with h0 | hne0
  · have hae0 : f =ᵐ[volume] 0 := ((centralMorreyOrliczENorm_eq_zero_iff hΦ
      hf.aestronglyMeasurable).1 h0).mono fun _ hx ↦ norm_eq_zero.1 hx
    have hMf0 : (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) = 0 := by
      ext x; rw [TauCeti.maximalFunction_congr_ae (hae0.mono fun _ hy ↦ by rw [hy]),
        TauCeti.maximalFunction_zero, ENNReal.toReal_zero, Pi.zero_apply]
    rw [hMf0, weakCentralMorreyOrliczENorm_zero, h0, mul_zero]
  · set K : ℝ≥0 := (centralMorreyOrliczENorm Φ₀ lam f).toNNReal
    have hK_pos : 0 < K := ENNReal.toNNReal_pos hne0 hf.centralMorreyOrliczENorm_lt_top.ne
    have hK_coe : (K : ℝ≥0∞) = centralMorreyOrliczENorm Φ₀ lam f :=
      ENNReal.coe_toNNReal hf.centralMorreyOrliczENorm_lt_top.ne
    set c : ℝ≥0 := weakMaximalConst n * K
    have hc_pos : 0 < c := mul_pos (zero_lt_one.trans (one_lt_weakMaximalConst n)) hK_pos
    have hcle : (weakMaximalConst n : ℝ≥0∞) * centralMorreyOrliczENorm Φ₀ lam f ≤ (c : ℝ≥0∞) := by
      rw [← hK_coe, ← ENNReal.coe_mul]
    rw [← hK_coe, ← ENNReal.coe_mul, weakCentralMorreyOrliczENorm_le_iff]
    intro r hr; rw [weakCentralMorreyBallENorm_le_coe_iff hΦ _ hc_pos]; intro u hu
    have hdist_le : distFun (fun x ↦ (TauCeti.maximalFunction volume f x).toReal)
        (volume.restrict (Metric.ball 0 r)) u ≤
        volume (Metric.ball 0 r ∩ {x | (u : ℝ≥0∞) < TauCeti.maximalFunction volume f x}) := by
      rw [distFun_apply, Measure.restrict_apply' measurableSet_ball, inter_comm]
      refine measure_mono fun x ⟨hxB, hxu⟩ ↦ ⟨hxB, ?_⟩
      change u < ‖(TauCeti.maximalFunction volume f x).toReal‖₊ at hxu
      change (u : ℝ≥0∞) < TauCeti.maximalFunction volume f x
      by_cases hxtop : TauCeti.maximalFunction volume f x = ∞
      · simp [hxtop]
      · have hlt : (u : ℝ) < (TauCeti.maximalFunction volume f x).toReal := by
          simpa only [coe_nnNorm, Real.norm_of_nonneg ENNReal.toReal_nonneg] using
            NNReal.coe_lt_coe.2 hxu
        rwa [← ENNReal.ofReal_coe_nnreal,
          ENNReal.ofReal_lt_iff_lt_toReal (NNReal.coe_nonneg u) hxtop]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hdist_le zero_le) zero_le).trans
      (maximalFunction_weak_modular_bound_of_memCentralMorreyOrlicz hΦ hlam0 hlam1 hf hc_pos hcle hr
        hu)

/-- Weak boundedness of the centred Hardy–Littlewood maximal operator from `M^{Φ, λ}(0)` to
`WM^{Φ, λ}(0)` for an Orlicz function `Φ : MusielakOrliczSeq.OrliczFun` and `0 ≤ λ ≤ 1`. -/
theorem mm15_theorem6_ii (n : ℕ) (Φ : MusielakOrliczSeq.OrliczFun) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∃ c₀ : ℝ≥0, 1 < c₀ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        weakCentralMorreyOrliczENorm (ofRealYoung Φ) lam
            (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) ≤
          (c₀ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f :=
  weakCentralMorreyOrliczENorm_maximalFunction_le n (isYoungFunction_ofRealYoung_orliczFun Φ) hlam0
    hlam1

end WeakMaximalInequality

section StrongMaximalInequality

private lemma exists_pos_and_coe_le_young_aux {Φ₀ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ₀) :
    ∃ x₂ r : ℝ≥0, 0 < x₂ ∧ 0 < r ∧ (r : ℝ≥0∞) ≤ Φ₀ x₂ := by
  obtain ⟨x₂, hx₂⟩ := hΦ.exists_pos
  have hx₂_pos : 0 < x₂ := by
    by_contra! hle; exact lt_irrefl 0 ((nonpos_iff_eq_zero.1 hle ▸ hΦ.map_zero) ▸ hx₂)
  rcases eq_or_ne (Φ₀ x₂) ∞ with htop | hfin
  · exact ⟨x₂, 1, hx₂_pos, zero_lt_one, htop ▸ le_top⟩
  · lift Φ₀ x₂ to ℝ≥0 using hfin with r hr
    exact ⟨x₂, r, hx₂_pos, ENNReal.coe_pos.1 hx₂, hr.le⟩

/-- Any a.e. strongly measurable function with finite `centralMorreyOrliczENorm Φ₀ lam g` is
locally integrable on `ℝ^n`. -/
theorem locallyIntegrable_of_centralMorreyOrliczENorm_lt_top {n : ℕ} {E : Type*}
    [NormedAddCommGroup E] {Φ₀ : ℝ≥0 → ℝ≥0∞} (hΦ : IsYoungFunction Φ₀) {lam : ℝ}
    {g : EuclideanSpace ℝ (Fin n) → E} (hg : AEStronglyMeasurable g volume)
    (hfin : centralMorreyOrliczENorm Φ₀ lam g < ∞) :
    LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R₀, hKR₀⟩ := hK.isBounded.subset_ball 0
  set R : ℝ := max 1 R₀
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 R₀)
  have hKR : K ⊆ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R :=
    hKR₀.trans (Metric.ball_subset_ball (le_max_right 1 R₀))
  obtain ⟨x₂, r₀, hx₂_pos, hr₀_pos, hr₀_le⟩ := exists_pos_and_coe_le_young_aux hΦ
  have hball_lt : centralMorreyBallENorm Φ₀ lam R g < ∞ :=
    (centralMorreyBallENorm_le_centralMorreyOrliczENorm Φ₀ lam hR_pos g).trans_lt hfin
  lift centralMorreyBallENorm Φ₀ lam R g to ℝ≥0 using hball_lt.ne with c hc
  set c' : ℝ≥0 := max 1 c
  have hc'0 : 0 < c' := zero_lt_one.trans_le (le_max_left 1 c)
  have hmod := (centralMorreyBallENorm_le_coe_iff hΦ hg.restrict hc'0).1
    (hc.symm.le.trans (ENNReal.coe_le_coe.2 (le_max_right 1 c)))
  have hVR_pos : 0 < volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) :=
    Metric.measure_ball_pos volume 0 hR_pos
  have hVR_top : volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) < ∞ := measure_ball_lt_top
  have hint_ball : ∫⁻ x in Metric.ball 0 R, Φ₀ (‖g x‖₊ / c') ≤
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) ^ lam := by
    rw [ENNReal.rpow_neg] at hmod
    exact ((ENNReal.inv_mul_le_iff (ENNReal.rpow_pos hVR_pos hVR_top.ne).ne'
      (ENNReal.rpow_ne_top_of_ne_zero hVR_pos.ne' hVR_top.ne)).1 hmod).trans_eq (mul_one _)
  have hpt : ∀ x, ‖g x‖ₑ ≤ (c' : ℝ≥0∞) * (((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * Φ₀ (‖g x‖₊ / c') +
      (x₂ : ℝ≥0∞)) := fun x ↦ by
    have hdiv : ((‖g x‖₊ / c' : ℝ≥0) : ℝ≥0∞) ≤
        ((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) * Φ₀ (‖g x‖₊ / c') + (x₂ : ℝ≥0∞) := by
      rcases le_total (‖g x‖₊ / c') x₂ with hle | hge
      · exact (ENNReal.coe_le_coe.2 hle).trans le_add_self
      · have hy0 : 0 < ‖g x‖₊ / c' := hx₂_pos.trans_le hge
        have hsc : Φ₀ x₂ ≤ ((x₂ / (‖g x‖₊ / c') : ℝ≥0) : ℝ≥0∞) * Φ₀ (‖g x‖₊ / c') := by
          simpa [div_mul_cancel₀ x₂ hy0.ne'] using
            hΦ.map_mul_le (div_le_one_of_le₀ hge hy0.le) (‖g x‖₊ / c')
        have h2 : ((‖g x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) * (r₀ : ℝ≥0∞) ≤
            ((‖g x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) *
              (((x₂ / (‖g x‖₊ / c') : ℝ≥0) : ℝ≥0∞) * Φ₀ (‖g x‖₊ / c')) :=
          mul_le_mul_of_nonneg_left (hr₀_le.trans hsc) zero_le
        rw [← ENNReal.coe_mul, ← mul_assoc, ← ENNReal.coe_mul,
          show (‖g x‖₊ / c' / x₂ : ℝ≥0) * (x₂ / (‖g x‖₊ / c')) = 1 by
            rw [div_mul_div_cancel₀ hx₂_pos.ne', div_self hy0.ne'],
          ENNReal.coe_one, one_mul] at h2
        have h3 : ((‖g x‖₊ / c' : ℝ≥0) : ℝ≥0∞) ≤ ((x₂ / r₀ : ℝ≥0) : ℝ≥0∞) *
            (((‖g x‖₊ / c' / x₂ : ℝ≥0) : ℝ≥0∞) * (r₀ : ℝ≥0∞)) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, ← ENNReal.coe_mul,
            show x₂ / r₀ * (‖g x‖₊ / c' / x₂) * r₀ = ‖g x‖₊ / c' by
              field_simp [hx₂_pos.ne', hr₀_pos.ne']]
        exact (h3.trans (mul_le_mul_of_nonneg_left h2 zero_le)).trans le_self_add
    calc ‖g x‖ₑ = (c' : ℝ≥0∞) * ((‖g x‖₊ / c' : ℝ≥0) : ℝ≥0∞) := by
          rw [eNorm_eq_nnNorm, ← ENNReal.coe_mul, mul_div_cancel₀ _ hc'0.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hdiv zero_le
  refine IntegrableOn.mono_set ⟨hg.restrict, ?_⟩ hKR
  have hm1 : AEMeasurable (fun x ↦ Φ₀ (‖g x‖₊ / c')) (volume.restrict (Metric.ball 0 R)) :=
    hΦ.measurable.comp_aemeasurable (hg.restrict.nnNorm.aemeasurable.div_const c')
  refine (lintegral_mono hpt).trans_lt ?_
  rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_add_right _ measurable_const,
    lintegral_const_mul' _ _ ENNReal.coe_ne_top, lintegral_const, Measure.restrict_apply_univ]
  exact ENNReal.mul_lt_top ENNReal.coe_lt_top (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top
    ENNReal.coe_lt_top (hint_ball.trans_lt (lt_top_iff_ne_top.2
      (ENNReal.rpow_ne_top_of_ne_zero hVR_pos.ne' hVR_top.ne))),
    ENNReal.mul_lt_top ENNReal.coe_lt_top hVR_top⟩)

private lemma two_lt_delta2_of_youngComplement (Φ : MusielakOrliczSeq.OrliczFun)
    (hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ))) {D₂ : ℝ≥0}
    (hD₂ : ∀ u : ℝ≥0, 0 < u →
      youngComplement (ofRealYoung Φ) (2 * u) ≤ (D₂ : ℝ≥0∞) * youngComplement (ofRealYoung Φ) u) :
    2 < D₂ := by
  by_contra! hle
  have h1_lt : youngComplement (ofRealYoung Φ) 1 < ∞ := hΔ.lt_top_of_pos zero_lt_one
  set M : ℝ≥0 := (youngComplement (ofRealYoung Φ) 1).toNNReal
  have hM_coe : (M : ℝ≥0∞) = youngComplement (ofRealYoung Φ) 1 := ENNReal.coe_toNNReal h1_lt.ne
  have hpow : ∀ k : ℕ, youngComplement (ofRealYoung Φ) (2 ^ k) ≤ (2 ^ k : ℝ≥0∞) * (M : ℝ≥0∞) := by
    intro k; induction k with
    | zero => simp [hM_coe]
    | succ k ih =>
        calc youngComplement (ofRealYoung Φ) (2 ^ (k + 1))
            = youngComplement (ofRealYoung Φ) (2 * 2 ^ k) := by rw [pow_succ']
          _ ≤ (D₂ : ℝ≥0∞) * youngComplement (ofRealYoung Φ) (2 ^ k) :=
              hD₂ (2 ^ k) (pow_pos zero_lt_two k)
          _ ≤ (2 : ℝ≥0∞) * ((2 ^ k : ℝ≥0∞) * (M : ℝ≥0∞)) := by
              gcongr; exact ENNReal.coe_le_coe.2 hle
          _ = (2 ^ (k + 1) : ℝ≥0∞) * (M : ℝ≥0∞) := by rw [pow_succ']; ring
  have hbound : ∀ k : ℕ, (2 ^ k : ℝ≥0∞) ≤ ofRealYoung Φ (M + 1) := fun k ↦ by
    have hyoung := mul_le_add_youngComplement (ofRealYoung Φ) (M + 1) (2 ^ k)
    have hmul_eq : ((M + 1 : ℝ≥0) : ℝ≥0∞) * (2 ^ k : ℝ≥0∞) =
        (2 ^ k : ℝ≥0∞) + (M : ℝ≥0∞) * (2 ^ k : ℝ≥0∞) := by push_cast; ring
    have hrhs : ofRealYoung Φ (M + 1) + youngComplement (ofRealYoung Φ) (2 ^ k) ≤
        ofRealYoung Φ (M + 1) + (M : ℝ≥0∞) * (2 ^ k : ℝ≥0∞) := by
      rw [mul_comm (M : ℝ≥0∞)]; exact add_le_add_right (hpow k) _
    exact (ENNReal.add_le_add_iff_right (ENNReal.mul_ne_top ENNReal.coe_ne_top
      (ENNReal.pow_lt_top ENNReal.ofNat_lt_top).ne)).1 (hmul_eq ▸ hyoung.trans hrhs)
  obtain ⟨k, hk⟩ := exists_nat_gt (Φ ((M + 1 : ℝ≥0) : ℝ))
  have hk2 : (k : ℝ≥0∞) < (2 ^ k : ℝ≥0∞) := by exact_mod_cast Nat.lt_two_pow_self (n := k)
  have hbad : (k : ℝ≥0∞) < ofRealYoung Φ (M + 1) := hk2.trans_le (hbound k)
  rw [ofRealYoung_apply, ← ENNReal.ofReal_natCast,
    ENNReal.ofReal_lt_ofReal_iff (Φ.pos_of_pos (by positivity))] at hbad
  exact (hk.trans hbad).false

private lemma add_rightDeriv_mul_sub_le (Φ : MusielakOrliczSeq.OrliczFun) {x y : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) : Φ x + Φ.rightDeriv x * (y - x) ≤ Φ y := by
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · have h :=
      Φ.convexOn.le_slope_of_hasDerivWithinAt_Ioi hx hy hxy (Φ.hasDerivWithinAt_rightDeriv hx)
    rw [slope_def_field, le_div_iff₀ (sub_pos.2 hxy)] at h; linarith
  · simp
  · have hxpos : 0 < x := hy.trans_lt hyx
    have hxint : x ∈ interior (Ici (0 : ℝ)) := by rwa [interior_Ici]
    have h := (Φ.convexOn.slope_le_leftDeriv_of_mem_interior hy hxint hyx).trans
      (Φ.convexOn.leftDeriv_le_rightDeriv_of_mem_interior hxint)
    rw [← Φ.rightDeriv_def, slope_def_field, div_le_iff₀ (sub_pos.2 hyx)] at h; linarith

private lemma rightDeriv_pos_of_pos (Φ : MusielakOrliczSeq.OrliczFun) {v : ℝ} (hv : 0 < v) :
    0 < Φ.rightDeriv v := by
  have h := add_rightDeriv_mul_sub_le Φ hv.le le_rfl
  rw [Φ.map_zero, zero_sub] at h
  exact (mul_pos_iff_of_pos_left hv).1 ((Φ.pos_of_pos hv).trans_le (by linarith))

private lemma youngComplement_ofRealYoung_rightDeriv (Φ : MusielakOrliczSeq.OrliczFun)
    {v : ℝ} (hv : 0 ≤ v) (hp : 0 ≤ Φ.rightDeriv v) :
    youngComplement (ofRealYoung Φ) ⟨Φ.rightDeriv v, hp⟩ =
      ENNReal.ofReal (v * Φ.rightDeriv v - Φ v) := by
  set p : ℝ := Φ.rightDeriv v; set p₀ : ℝ≥0 := ⟨p, hp⟩; set v₀ : ℝ≥0 := ⟨v, hv⟩
  have hp₀_coe : (p₀ : ℝ) = Φ.rightDeriv v := rfl
  rw [youngComplement_apply]
  refine le_antisymm (iSup_le fun y ↦ ?_) ?_
  · rw [ofRealYoung_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul y.coe_nonneg, ← ENNReal.ofReal_sub _ (Φ.nonneg y.coe_nonneg)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := add_rightDeriv_mul_sub_le Φ hv y.coe_nonneg
    rw [hp₀_coe]; linarith
  · refine le_trans ?_ (le_iSup (fun y : ℝ≥0 ↦ (y : ℝ≥0∞) * (p₀ : ℝ≥0∞) - ofRealYoung Φ y) v₀)
    rw [ofRealYoung_apply, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal]
    change ENNReal.ofReal (v * p - Φ v) ≤
      ENNReal.ofReal (v₀ : ℝ) * ENNReal.ofReal (p₀ : ℝ) - ENNReal.ofReal (Φ (v₀ : ℝ))
    rw [← ENNReal.ofReal_mul v₀.coe_nonneg, ← ENNReal.ofReal_sub _ (Φ.nonneg v₀.coe_nonneg)]
    rfl

private lemma delta2_mul_orliczFun_le (Φ : MusielakOrliczSeq.OrliczFun) {D₂ : ℝ≥0}
    (hD₂ : ∀ w : ℝ≥0, 0 < w →
      youngComplement (ofRealYoung Φ) (2 * w) ≤ (D₂ : ℝ≥0∞) * youngComplement (ofRealYoung Φ) w)
    {v : ℝ} (hv : 0 ≤ v) :
    (D₂ : ℝ) * Φ v ≤ Φ (((D₂ : ℝ) / 2) * v) := by
  rcases eq_or_lt_of_le hv with rfl | hv_pos
  · simp
  · set p : ℝ := Φ.rightDeriv v
    have hp_pos : 0 < p := rightDeriv_pos_of_pos Φ hv_pos
    set p₀ : ℝ≥0 := ⟨p, hp_pos.le⟩
    have hp₀_coe : (p₀ : ℝ) = p := rfl
    have h0 : 0 ≤ v * p - Φ v := by
      have h := add_rightDeriv_mul_sub_le Φ hv_pos.le le_rfl
      simp only [Φ.map_zero, zero_sub] at h; linarith
    have hcomp_2p₀ : youngComplement (ofRealYoung Φ) (2 * p₀) ≤
        ENNReal.ofReal ((D₂ : ℝ) * (v * p - Φ v)) := (hD₂ p₀ hp_pos).trans_eq <| by
      rw [youngComplement_ofRealYoung_rightDeriv Φ hv_pos.le hp_pos.le,
        ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul D₂.coe_nonneg]
    set u : ℝ≥0 := ⟨((D₂ : ℝ) / 2) * v, mul_nonneg (div_nonneg D₂.coe_nonneg zero_le_two) hv⟩
    have hu_coe : (u : ℝ) = (D₂ : ℝ) / 2 * v := rfl
    have hyoung := mul_le_add_youngComplement (ofRealYoung Φ) u (2 * p₀)
    have hprod_eq :
        (u : ℝ≥0∞) * ((2 * p₀ : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal ((D₂ : ℝ) * (v * p)) := by
      rw [← ENNReal.coe_mul, ← ENNReal.ofReal_coe_nnreal, NNReal.coe_mul, NNReal.coe_mul,
        NNReal.coe_ofNat, hu_coe, hp₀_coe]; ring_nf
    have hrhs_le : ofRealYoung Φ u + youngComplement (ofRealYoung Φ) (2 * p₀) ≤
        ENNReal.ofReal (Φ (((D₂ : ℝ) / 2) * v) + (D₂ : ℝ) * (v * p - Φ v)) := by
      rw [ofRealYoung_apply, hu_coe, ENNReal.ofReal_add
        (Φ.nonneg (mul_nonneg (div_nonneg D₂.coe_nonneg zero_le_two) hv))
        (mul_nonneg D₂.coe_nonneg h0)]
      exact add_le_add_right hcomp_2p₀ _
    have hle_real := (ENNReal.ofReal_le_ofReal_iff (add_nonneg (Φ.nonneg u.coe_nonneg)
      (mul_nonneg D₂.coe_nonneg h0))).1 (hprod_eq ▸ hyoung.trans hrhs_le)
    rw [hu_coe] at hle_real; linarith

private lemma delta2_pow_mul_orliczFun_le (Φ : MusielakOrliczSeq.OrliczFun) {D₂ : ℝ≥0}
    (hD₂ : ∀ w : ℝ≥0, 0 < w →
      youngComplement (ofRealYoung Φ) (2 * w) ≤ (D₂ : ℝ≥0∞) * youngComplement (ofRealYoung Φ) w)
    (k : ℕ) {v : ℝ} (hv : 0 ≤ v) :
    (D₂ : ℝ) ^ k * Φ v ≤ Φ (((D₂ : ℝ) / 2) ^ k * v) := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
      rw [pow_succ', mul_assoc, pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left (ih hv) D₂.coe_nonneg).trans
        (delta2_mul_orliczFun_le Φ hD₂
          (mul_nonneg (pow_nonneg (div_nonneg D₂.coe_nonneg zero_le_two) k) hv))

private lemma orliczFun_div_le_of_delta2_youngComplement (Φ : MusielakOrliczSeq.OrliczFun)
    {D₂ : ℝ≥0} (hD₂_gt2 : 2 < D₂)
    (hD₂ : ∀ w : ℝ≥0, 0 < w →
      youngComplement (ofRealYoung Φ) (2 * w) ≤ (D₂ : ℝ≥0∞) * youngComplement (ofRealYoung Φ) w)
    {u t : ℝ} (hu : 0 ≤ u) (ht : 1 ≤ t) :
    Φ (u / t) ≤ (D₂ : ℝ) * t ^ (-(Real.log D₂ / Real.log ((D₂ : ℝ) / 2))) * Φ u := by
  have hD₂_real : (2 : ℝ) < D₂ := NNReal.coe_lt_coe.2 hD₂_gt2
  have hlog_half : 0 < Real.log ((D₂ : ℝ) / 2) := Real.log_pos (by linarith)
  have hlog_D₂ : Real.log ((D₂ : ℝ) / 2) < Real.log D₂ :=
    Real.log_lt_log (by linarith) (by linarith)
  set α : ℝ := Real.log D₂ / Real.log ((D₂ : ℝ) / 2)
  have hα_pos : 0 < α := div_pos (hlog_half.trans hlog_D₂) hlog_half
  set k : ℕ := Nat.floor (Real.log t / Real.log ((D₂ : ℝ) / 2))
  have hpow_le_t : ((D₂ : ℝ) / 2) ^ k ≤ t := by
    rw [← Real.exp_log (zero_lt_one.trans_le ht), ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (D₂ : ℝ) / 2), mul_comm]
    exact Real.exp_le_exp.2 ((le_div_iff₀ hlog_half).1
      (Nat.floor_le (div_nonneg (Real.log_nonneg ht) hlog_half.le)))
  have ht_lt_pow : t < ((D₂ : ℝ) / 2) ^ (k + 1) := by
    rw [← Real.exp_log (zero_lt_one.trans_le ht), ← Real.rpow_natCast,
      Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (D₂ : ℝ) / 2), Nat.cast_add, Nat.cast_one,
      mul_comm]
    exact Real.exp_lt_exp.2 ((div_lt_iff₀ hlog_half).1
      (Nat.lt_floor_add_one (Real.log t / Real.log ((D₂ : ℝ) / 2))))
  have hpow_half_pos : 0 < ((D₂ : ℝ) / 2) ^ k := pow_pos (by linarith) k
  set v : ℝ := u / ((D₂ : ℝ) / 2) ^ k
  have hv_nonneg : 0 ≤ v := div_nonneg hu hpow_half_pos.le
  have hΦ_le := Φ.monotoneOn (div_nonneg hu (zero_lt_one.trans_le ht).le) hv_nonneg
    (div_le_div_of_nonneg_left hu hpow_half_pos hpow_le_t)
  have hD₂k_pos : 0 < (D₂ : ℝ) ^ k := pow_pos (by linarith) k
  have hstep : (D₂ : ℝ) ^ k * Φ v ≤ Φ u := by
    have h := delta2_pow_mul_orliczFun_le Φ hD₂ k hv_nonneg
    rwa [show ((D₂ : ℝ) / 2) ^ k * v = u from mul_div_cancel₀ u hpow_half_pos.ne'] at h
  have hΦ_bound : Φ (u / t) ≤ ((D₂ : ℝ) ^ k)⁻¹ * Φ u := hΦ_le.trans <| calc
    Φ v = ((D₂ : ℝ) ^ k)⁻¹ * ((D₂ : ℝ) ^ k * Φ v) := by rw [inv_mul_cancel_left₀ hD₂k_pos.ne']
    _ ≤ ((D₂ : ℝ) ^ k)⁻¹ * Φ u := mul_le_mul_of_nonneg_left hstep (inv_nonneg.2 hD₂k_pos.le)
  have hbase_rpow : (((D₂ : ℝ) / 2) ^ α) = D₂ := by
    rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < (D₂ : ℝ) / 2)]
    dsimp [α]; rw [mul_div_cancel₀ _ hlog_half.ne', Real.exp_log (by linarith)]
  have ht_rpow_le : t ^ α ≤ (D₂ : ℝ) * (D₂ : ℝ) ^ k := calc
    t ^ α ≤ (((D₂ : ℝ) / 2) ^ (k + 1)) ^ α :=
      Real.rpow_le_rpow (zero_le_one.trans ht) ht_lt_pow.le hα_pos.le
    _ = ((((D₂ : ℝ) / 2) ^ (k + 1 : ℝ)) ^ α) := by norm_cast
    _ = ((((D₂ : ℝ) / 2) ^ α) ^ (k + 1 : ℝ)) := by
      rw [← Real.rpow_mul (by linarith), ← Real.rpow_mul (by linarith), mul_comm]
    _ = (D₂ : ℝ) * (D₂ : ℝ) ^ k := by rw [hbase_rpow, ← pow_succ']; norm_cast
  have hinv_le : ((D₂ : ℝ) ^ k)⁻¹ ≤ (D₂ : ℝ) * t ^ (-α) := by
    rw [Real.rpow_neg (zero_le_one.trans ht), ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀ hD₂k_pos, div_mul_eq_mul_div,
      one_le_div (Real.rpow_pos_of_pos (zero_lt_one.trans_le ht) α)]
    exact ht_rpow_le
  exact hΦ_bound.trans (mul_le_mul_of_nonneg_right hinv_le (Φ.nonneg hu))

/-- Global Orlicz modular bound for `TauCeti.maximalFunction` on `ℝ^n` when the complementary Young
function `(ofRealYoung Φ)*` satisfies the global `Δ₂`-condition. -/
theorem lintegral_ofRealYoung_maximalFunction_le (n : ℕ) (Φ : MusielakOrliczSeq.OrliczFun)
    (hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ))) :
    ∃ C₁ : ℝ≥0, 2 ≤ C₁ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      AEStronglyMeasurable f volume →
        ∫⁻ x, ofRealYoung Φ (‖(TauCeti.maximalFunction volume f x).toReal‖₊ / C₁) ≤
          ∫⁻ y, ofRealYoung Φ ‖f y‖₊ := by
  obtain ⟨D₂, _, hD₂⟩ := hΔ.exists_two_mul_le
  have hD₂_gt2 : 2 < D₂ := two_lt_delta2_of_youngComplement Φ hΔ hD₂
  have hD₂_real : (2 : ℝ) < D₂ := NNReal.coe_lt_coe.2 hD₂_gt2
  have hlog_half : 0 < Real.log ((D₂ : ℝ) / 2) := Real.log_pos (by linarith)
  have hlog_D₂ : Real.log ((D₂ : ℝ) / 2) < Real.log D₂ :=
    Real.log_lt_log (by linarith) (by linarith)
  set α : ℝ := Real.log D₂ / Real.log ((D₂ : ℝ) / 2)
  have hα_gt1 : 1 < α := (one_lt_div hlog_half).2 hlog_D₂
  have hα_pos : 0 < α := zero_lt_one.trans hα_gt1
  have hneg_inv : -1 < -(1 / α) := by rw [neg_lt_neg_iff]; exact (div_lt_one hα_pos).2 hα_gt1
  set K_const : ℝ := (2 * 4 ^ n : ℝ) * ((D₂ : ℝ) ^ (1 / α) / (1 - 1 / α))
  have hK_nonneg : 0 ≤ K_const := by
    have hone_sub : 0 < 1 - 1 / α := by linarith [(div_lt_one hα_pos).2 hα_gt1]
    positivity
  set C₁ : ℝ≥0 := max 2 (⟨K_const, hK_nonneg⟩ : ℝ≥0)
  have hC₁_ge2 : 2 ≤ C₁ := le_max_left 2 _
  have hC₁_pos : (0 : ℝ) < C₁ := by exact_mod_cast zero_lt_two.trans_le hC₁_ge2
  have hC₁_real : K_const ≤ (C₁ : ℝ) := by
    exact_mod_cast le_max_right 2 (⟨K_const, hK_nonneg⟩ : ℝ≥0)
  refine ⟨C₁, hC₁_ge2, fun f hf_meas ↦ ?_⟩
  set g : EuclideanSpace ℝ (Fin n) → ℝ := hf_meas.mk f
  have hfg : f =ᵐ[volume] g := hf_meas.ae_eq_mk
  have hg_meas : Measurable g := hf_meas.stronglyMeasurable_mk.measurable
  have hMg : ∀ x, TauCeti.maximalFunction volume f x = TauCeti.maximalFunction volume g x :=
    fun x ↦ TauCeti.maximalFunction_congr_ae (hfg.mono fun _ h ↦ by rw [h])
  have hrhs_eq : ∫⁻ y, ofRealYoung Φ ‖f y‖₊ = ∫⁻ y, ofRealYoung Φ ‖g y‖₊ :=
    lintegral_congr_ae (hfg.mono fun _ h ↦ by dsimp only; rw [h])
  simp_rw [hMg]; rw [hrhs_eq]
  set U : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun x ↦ ofRealYoung Φ (‖(TauCeti.maximalFunction volume g x).toReal‖₊ / C₁)
  have hU_meas : Measurable U := (isYoungFunction_ofRealYoung_orliczFun Φ).measurable.comp
    (((TauCeti.measurable_maximalFunction volume g).ennreal_toReal.nnNorm).div_const C₁)
  have hpow1 : (fun x ↦ U x ^ (1 : ℝ)) = U := funext fun x ↦ ENNReal.rpow_one (U x)
  rw [← hpow1, TauCeti.lintegral_rpow_eq_lintegral_meas_ofReal_lt_mul volume hU_meas.aemeasurable
    one_pos]
  simp_rw [sub_self, Real.rpow_zero, ENNReal.ofReal_one, mul_one, one_mul]
  have hΦ_inv_mono : Monotone Φ.inv := fun a b hab ↦ by
    rcases le_or_gt b 0 with hb | hb
    · rw [Φ.inv_of_nonpos (hab.trans hb), Φ.inv_of_nonpos hb]
    · rcases le_or_gt a 0 with ha | ha
      · rw [Φ.inv_of_nonpos ha]; exact Φ.inv_nonneg b
      · exact Φ.monotoneOn_inv ha.le hb.le hab
  have hΦ_inv_meas : Measurable Φ.inv := hΦ_inv_mono.measurable
  set F : ℝ → EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun s y ↦
    ENNReal.ofReal ((2 * 4 ^ n : ℝ) / C₁) * (ENNReal.ofReal (Φ.inv s))⁻¹ *
      {y | ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv s) < ‖g y‖ₑ}.indicator (fun y ↦ ‖g y‖ₑ) y
  have hF_meas : Measurable (Function.uncurry F) := by
    have hset : MeasurableSet {p : ℝ × EuclideanSpace ℝ (Fin n) |
        ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv p.1) < ‖g p.2‖ₑ} :=
      measurableSet_lt (ENNReal.measurable_ofReal.comp
        (measurable_const.mul (hΦ_inv_meas.comp measurable_fst)))
        (hg_meas.comp measurable_snd).eNorm
    have h_ind : ∀ p : ℝ × EuclideanSpace ℝ (Fin n),
        {y | ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv p.1) < ‖g y‖ₑ}.indicator
          (fun y ↦ ‖g y‖ₑ) p.2 =
        {p : ℝ × EuclideanSpace ℝ (Fin n) |
          ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv p.1) < ‖g p.2‖ₑ}.indicator
          (fun p ↦ ‖g p.2‖ₑ) p := fun p ↦ by
      by_cases hp : ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv p.1) < ‖g p.2‖ₑ <;> simp [hp]
    change Measurable (fun p : ℝ × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((2 * 4 ^ n : ℝ) / C₁) * (ENNReal.ofReal (Φ.inv p.1))⁻¹ *
        {y | ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv p.1) < ‖g y‖ₑ}.indicator
          (fun y ↦ ‖g y‖ₑ) p.2)
    simp_rw [h_ind]
    exact (measurable_const.mul ((ENNReal.measurable_ofReal.comp
      (hΦ_inv_meas.comp measurable_fst)).inv)).mul
        ((hg_meas.comp measurable_snd).eNorm.indicator hset)
  have hslice_s : ∀ s ∈ Ioi (0 : ℝ), volume {x | ENNReal.ofReal s < U x} ≤ ∫⁻ y, F s y := by
    intro s (hs : 0 < s)
    have hinv_pos : 0 < Φ.inv s := Φ.inv_pos_of_pos hs
    have ht_pos : 0 < (C₁ : ℝ) * Φ.inv s := mul_pos hC₁_pos hinv_pos
    have hsub_x : {x | ENNReal.ofReal s < U x} ⊆
        {x | ENNReal.ofReal ((C₁ : ℝ) * Φ.inv s) < TauCeti.maximalFunction volume g x} := by
      intro x hx
      have h1 : ENNReal.ofReal s <
          ENNReal.ofReal (Φ ((‖(TauCeti.maximalFunction volume g x).toReal‖₊ : ℝ) / C₁)) := by
        simpa only [U, ofRealYoung_apply, mem_ofPred_eq, NNReal.coe_div] using hx
      have hx' : s < Φ ((‖(TauCeti.maximalFunction volume g x).toReal‖₊ : ℝ) / C₁) :=
        (ENNReal.ofReal_lt_ofReal_iff (ENNReal.ofReal_pos.1
          ((ENNReal.ofReal_pos.2 hs).trans h1))).1 h1
      have hdiv_gt : Φ.inv s < (‖(TauCeti.maximalFunction volume g x).toReal‖₊ : ℝ) / C₁ := by
        by_contra! hle
        exact hx'.not_ge ((Φ.le_inv_iff hs.le
          (div_nonneg (‖(TauCeti.maximalFunction volume g x).toReal‖₊).coe_nonneg
            hC₁_pos.le)).1 hle)
      have hnorm_gt : (C₁ : ℝ) * Φ.inv s < ‖(TauCeti.maximalFunction volume g x).toReal‖₊ := by
        rwa [lt_div_iff₀ hC₁_pos, mul_comm] at hdiv_gt
      have hM_ne_top : TauCeti.maximalFunction volume g x ≠ ∞ := fun htop ↦ by
        simp only [htop, ENNReal.toReal_top, nnNorm_zero, NNReal.coe_zero] at hnorm_gt
        exact ht_pos.not_ge hnorm_gt.le
      have hnorm_eq : (‖(TauCeti.maximalFunction volume g x).toReal‖₊ : ℝ) =
          (TauCeti.maximalFunction volume g x).toReal := by
        rw [coe_nnNorm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      change ENNReal.ofReal ((C₁ : ℝ) * Φ.inv s) < TauCeti.maximalFunction volume g x
      rwa [ENNReal.ofReal_lt_iff_lt_toReal ht_pos.le hM_ne_top, ← hnorm_eq]
    have htrunc := TauCeti.mul_meas_ofReal_lt_le_setLIntegral (α := EuclideanSpace ℝ (Fin n))
      (β := EuclideanSpace ℝ (Fin n)) (G := ℝ≥0∞) (μ := volume) (ν := volume)
      (T := fun h ↦ TauCeti.maximalFunction volume h) (A := (4 : ℝ≥0∞) ^ n)
      (v := fun y ↦ ‖g y‖ₑ) (b := 1) (c := 2⁻¹) (d := 2⁻¹) (t := (C₁ : ℝ) * Φ.inv s)
      hg_meas.eNorm.aemeasurable ht_pos zero_le_one (by norm_num) (by norm_num) (by norm_num)
      (fun u v hu _ ↦ .of_forall fun x ↦ TauCeti.maximalFunction_add_le
        (by simpa only [eNorm_eq_self] using hu) x)
      (fun u _ r ↦ by
        simpa only [eNorm_eq_self, finrank_euclideanSpace_fin] using
          TauCeti.mul_measure_lt_maximalFunction_le volume u r)
      (fun u _ ↦ .of_forall fun x ↦ by
        simpa only [ENNReal.ofReal_one, one_mul] using
          TauCeti.maximalFunction_le_eLpNormEssSup volume u x)
    simp only [TauCeti.maximalFunction_enorm, eNorm_eq_self, inv_inv, ENNReal.ofReal_ofNat]
      at htrunc
    rw [show (2⁻¹ : ℝ) * ((C₁ : ℝ) * Φ.inv s) = ((C₁ : ℝ) / 2) * Φ.inv s by ring] at htrunc
    have hmeas_set : MeasurableSet {y | ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv s) < ‖g y‖ₑ} :=
      measurableSet_lt measurable_const hg_meas.eNorm
    set t_s := ENNReal.ofReal ((C₁ : ℝ) * Φ.inv s)
    have hts_ne0 : t_s ≠ 0 := (ENNReal.ofReal_pos.2 ht_pos).ne'
    have hdiv_le : volume {x | ENNReal.ofReal s < U x} ≤ t_s⁻¹ * (2 * 4 ^ n *
        ∫⁻ y in {y | ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv s) < ‖g y‖ₑ}, ‖g y‖ₑ) :=
      (measure_mono hsub_x).trans <| calc
        volume {x | t_s < TauCeti.maximalFunction volume g x}
            = t_s⁻¹ * (t_s * volume {x | t_s < TauCeti.maximalFunction volume g x}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel hts_ne0 ENNReal.ofReal_ne_top, one_mul]
          _ ≤ t_s⁻¹ * (2 * 4 ^ n * ∫⁻ y in
                {y | ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv s) < ‖g y‖ₑ}, ‖g y‖ₑ) :=
              mul_le_mul_of_nonneg_left htrunc zero_le
    refine hdiv_le.trans_eq ?_
    rw [← lintegral_indicator hmeas_set, ← mul_assoc,
      ← lintegral_const_mul' _ _ (ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 hts_ne0)
        (ENNReal.mul_ne_top (by norm_num) (ENNReal.pow_lt_top (by norm_num)).ne))]
    refine lintegral_congr fun y ↦ ?_
    dsimp [F, t_s]
    have h24 : (2 : ℝ≥0∞) * 4 ^ n = ENNReal.ofReal (2 * 4 ^ n : ℝ) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_pow (by norm_num)]; norm_num
    rw [h24, ENNReal.ofReal_mul hC₁_pos.le,
      ENNReal.mul_inv (Or.inl (ENNReal.ofReal_pos.2 hC₁_pos).ne') (Or.inl ENNReal.ofReal_ne_top),
      ENNReal.ofReal_div_of_pos hC₁_pos, div_eq_mul_inv (ENNReal.ofReal (2 * 4 ^ n : ℝ))]
    ring
  calc ∫⁻ s in Ioi (0 : ℝ), volume {x | ENNReal.ofReal s < U x}
      ≤ ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y, F s y :=
        lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hslice_s)
    _ = ∫⁻ y, ∫⁻ s in Ioi (0 : ℝ), F s y := lintegral_lintegral_swap hF_meas.aemeasurable
    _ ≤ ∫⁻ y, ofRealYoung Φ ‖g y‖₊ := by
        refine lintegral_mono fun y ↦ ?_
        set uy : ℝ := ‖g y‖
        have huy_nonneg : 0 ≤ uy := norm_nonneg _
        rcases eq_or_lt_of_le huy_nonneg with huy0 | huy_pos
        · have hgy0 : ‖g y‖ₑ = 0 := by rw [← ofReal_norm]; simp [uy, ← huy0]
          have hFy0 : ∀ s ∈ Ioi (0 : ℝ), F s y = 0 := fun s _ ↦ by simp [F, hgy0]
          rw [setLIntegral_congr_fun measurableSet_Ioi hFy0, lintegral_zero]; exact zero_le
        · have hΦu_pos : 0 < Φ uy := Φ.pos_of_pos huy_pos
          have hsub_s : ∀ s ∈ Ioi (0 : ℝ), F s y ≤ ENNReal.ofReal ((2 * 4 ^ n : ℝ) / C₁) *
              (Ioo (0 : ℝ) (Φ uy)).indicator (fun s ↦ ENNReal.ofReal ((D₂ : ℝ) * Φ uy) ^ (1 / α) *
                ENNReal.ofReal (s ^ (-(1 / α)))) s := fun s (hs : 0 < s) ↦ by
            dsimp [F]
            by_cases hgy : ENNReal.ofReal (((C₁ : ℝ) / 2) * Φ.inv s) < ‖g y‖ₑ
            · have hC12_ge1 : (1 : ℝ) ≤ (C₁ : ℝ) / 2 := by
                have h2 : (2 : ℝ) ≤ C₁ := by exact_mod_cast hC₁_ge2
                linarith
              have hC12_pos : 0 < (C₁ : ℝ) / 2 := by linarith
              have hgy_real : ((C₁ : ℝ) / 2) * Φ.inv s < uy := by
                rwa [← ofReal_norm, ENNReal.ofReal_lt_ofReal_iff huy_pos] at hgy
              have hinv_lt : Φ.inv s < uy / ((C₁ : ℝ) / 2) := (lt_div_iff₀' hC12_pos).2 hgy_real
              have hs_lt_half : s < Φ (uy / ((C₁ : ℝ) / 2)) := by
                by_contra! hle
                exact hinv_lt.not_ge
                  ((Φ.le_inv_iff hs.le (div_nonneg huy_nonneg hC12_pos.le)).2 hle)
              have hs_lt : s < Φ uy := hs_lt_half.trans_le <| Φ.monotoneOn
                (div_nonneg huy_nonneg hC12_pos.le) huy_nonneg (div_le_self huy_nonneg hC12_ge1)
              rw [indicator_of_mem hgy, indicator_of_mem (⟨hs, hs_lt⟩ : s ∈ Ioo 0 (Φ uy)),
                mul_assoc]
              refine mul_le_mul_of_nonneg_left ?_ zero_le
              have hw_pos : 0 < Φ.inv s := Φ.inv_pos_of_pos hs
              have hw_lt_u : Φ.inv s < uy := by
                by_contra! hle; exact hs_lt.not_ge ((Φ.le_inv_iff hs.le huy_nonneg).1 hle)
              have hdiv_bound := orliczFun_div_le_of_delta2_youngComplement Φ hD₂_gt2 hD₂
                huy_nonneg ((one_le_div hw_pos).2 hw_lt_u.le)
              rw [div_div_eq_mul_div, mul_div_cancel_left₀ _ huy_pos.ne',
                Φ.apply_inv hs.le] at hdiv_bound
              change s ≤ (D₂ : ℝ) * (uy / Φ.inv s) ^ (-α) * Φ uy at hdiv_bound
              have ht_rpow : (uy / Φ.inv s) ^ α ≤ (D₂ : ℝ) * Φ uy / s := by
                have hpos_rpow : 0 < (uy / Φ.inv s) ^ α :=
                  Real.rpow_pos_of_pos (div_pos huy_pos hw_pos) α
                rw [Real.rpow_neg (div_nonneg huy_nonneg hw_pos.le)] at hdiv_bound
                rw [le_div_iff₀ hs]
                calc (uy / Φ.inv s) ^ α * s
                    ≤ (uy / Φ.inv s) ^ α * ((D₂ : ℝ) * ((uy / Φ.inv s) ^ α)⁻¹ * Φ uy) :=
                      mul_le_mul_of_nonneg_left hdiv_bound hpos_rpow.le
                  _ = (D₂ : ℝ) * Φ uy := by field_simp [hpos_rpow.ne']
              have huy_inv : uy / Φ.inv s ≤ ((D₂ : ℝ) * Φ uy) ^ (1 / α) * s ^ (-(1 / α)) := by
                have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (div_nonneg huy_nonneg hw_pos.le) α)
                  ht_rpow (one_div_pos.2 hα_pos).le
                rw [← Real.rpow_mul (div_nonneg huy_nonneg hw_pos.le),
                  mul_one_div_cancel hα_pos.ne', Real.rpow_one,
                  Real.div_rpow (mul_nonneg D₂.coe_nonneg hΦu_pos.le) hs.le] at h1
                nth_rw 2 [div_eq_mul_inv] at h1
                rwa [← Real.rpow_neg hs.le] at h1
              calc (ENNReal.ofReal (Φ.inv s))⁻¹ * ‖g y‖ₑ
                  = ENNReal.ofReal (uy / Φ.inv s) := by
                    rw [← ofReal_norm, div_eq_mul_inv, ENNReal.ofReal_mul huy_nonneg,
                      ← ENNReal.ofReal_inv_of_pos hw_pos, mul_comm]
                _ ≤ ENNReal.ofReal (((D₂ : ℝ) * Φ uy) ^ (1 / α) * s ^ (-(1 / α))) :=
                    ENNReal.ofReal_le_ofReal huy_inv
                _ = ENNReal.ofReal ((D₂ : ℝ) * Φ uy) ^ (1 / α) *
                      ENNReal.ofReal (s ^ (-(1 / α))) := by
                    rw [ENNReal.ofReal_mul (Real.rpow_nonneg
                        (mul_nonneg D₂.coe_nonneg hΦu_pos.le) _),
                      ENNReal.ofReal_rpow_of_nonneg (mul_nonneg D₂.coe_nonneg hΦu_pos.le)
                        (one_div_pos.2 hα_pos).le]
            · rw [indicator_of_notMem hgy, mul_zero]; exact zero_le
          calc ∫⁻ s in Ioi (0 : ℝ), F s y
              ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal ((2 * 4 ^ n : ℝ) / C₁) *
                  (Ioo (0 : ℝ) (Φ uy)).indicator (fun s ↦
                    ENNReal.ofReal ((D₂ : ℝ) * Φ uy) ^ (1 / α) *
                      ENNReal.ofReal (s ^ (-(1 / α)))) s :=
                lintegral_mono_ae (ae_restrict_of_forall_mem measurableSet_Ioi hsub_s)
            _ = ENNReal.ofReal ((2 * 4 ^ n : ℝ) / C₁) * ENNReal.ofReal ((D₂ : ℝ) * Φ uy) ^ (1 / α) *
                  ∫⁻ s in Ioo (0 : ℝ) (Φ uy), ENNReal.ofReal (s ^ (-(1 / α))) := by
                rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
                  lintegral_indicator measurableSet_Ioo,
                  Measure.restrict_restrict measurableSet_Ioo,
                  inter_eq_self_of_subset_left Ioo_subset_Ioi_self,
                  lintegral_const_mul' _ _ (ENNReal.rpow_ne_top_of_nonneg
                    (one_div_pos.2 hα_pos).le ENNReal.ofReal_ne_top), mul_assoc]
            _ = ENNReal.ofReal ((2 * 4 ^ n : ℝ) / C₁) * ENNReal.ofReal ((D₂ : ℝ) * Φ uy) ^ (1 / α) *
                  ENNReal.ofReal ((Φ uy) ^ (-(1 / α) + 1) / (-(1 / α) + 1)) := by
                rw [TauCeti.lintegral_ofReal_rpow_Ioo hneg_inv hΦu_pos.le]
            _ = ENNReal.ofReal (K_const / C₁ * Φ uy) := by
                have hreal_eq : ((2 * 4 ^ n : ℝ) / C₁) * ((D₂ : ℝ) * Φ uy) ^ (1 / α) *
                    ((Φ uy) ^ (-(1 / α) + 1) / (-(1 / α) + 1)) = K_const / C₁ * Φ uy := by
                  rw [Real.mul_rpow D₂.coe_nonneg hΦu_pos.le]
                  calc ((2 * 4 ^ n : ℝ) / C₁) * ((D₂ : ℝ) ^ (1 / α) * (Φ uy) ^ (1 / α)) *
                          ((Φ uy) ^ (-(1 / α) + 1) / (-(1 / α) + 1))
                      = ((2 * 4 ^ n : ℝ) * ((D₂ : ℝ) ^ (1 / α) / (1 - 1 / α)) / C₁) *
                          ((Φ uy) ^ (1 / α) * (Φ uy) ^ (-(1 / α) + 1)) := by
                          rw [show -(1 / α) + 1 = 1 - 1 / α by ring]; ring
                    _ = K_const / C₁ * Φ uy := by
                        rw [← Real.rpow_add hΦu_pos,
                          show (1 / α) + (-(1 / α) + 1) = (1 : ℝ) by ring, Real.rpow_one]
                rw [ENNReal.ofReal_rpow_of_nonneg (mul_nonneg D₂.coe_nonneg hΦu_pos.le)
                    (one_div_pos.2 hα_pos).le,
                  ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
                  hreal_eq]
            _ ≤ ofRealYoung Φ ‖g y‖₊ := by
                rw [ofRealYoung_apply, coe_nnNorm]
                exact ENNReal.ofReal_le_ofReal
                  ((mul_le_mul_of_nonneg_right ((div_le_one hC₁_pos).2 hC₁_real)
                    hΦu_pos.le).trans_eq (one_mul _))

/-- Strong boundedness of the centred Hardy–Littlewood maximal operator on `M^{Φ, λ}(0)` when
`Φ* ∈ Δ₂` and `0 ≤ λ ≤ 1`. -/
theorem mm15_theorem6_i (n : ℕ) (Φ : MusielakOrliczSeq.OrliczFun)
    (hΔ : SatisfiesPaperDelta2 (youngComplement (ofRealYoung Φ))) {lam : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) :
    ∃ C₀ : ℝ≥0, 1 < C₀ ∧ ∀ f : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz (ofRealYoung Φ) lam f →
        MemCentralMorreyOrlicz (ofRealYoung Φ) lam
            (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) ∧
          centralMorreyOrliczENorm (ofRealYoung Φ) lam
              (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) ≤
            (C₀ : ℝ≥0∞) * centralMorreyOrliczENorm (ofRealYoung Φ) lam f := by
  obtain ⟨C₁, hC₁_ge2, hC₁⟩ := lintegral_ofRealYoung_maximalFunction_le n Φ hΔ
  set Φ₀ : ℝ≥0 → ℝ≥0∞ := ofRealYoung Φ
  have hΦ₀ : IsYoungFunction Φ₀ := isYoungFunction_ofRealYoung_orliczFun Φ
  set C₀ : ℝ≥0 := 2 ^ (n + 2) * C₁
  have hC₀_gt1 : 1 < C₀ := by
    have hpow : (4 : ℝ≥0) ≤ 2 ^ (n + 2) := calc (4 : ℝ≥0) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (n + 2) := pow_le_pow_right₀ one_le_two (by omega)
    exact lt_of_lt_of_le (by norm_num : (1 : ℝ≥0) < 4 * 2) (mul_le_mul' hpow hC₁_ge2)
  have hC₀_pos : 0 < C₀ := zero_lt_one.trans hC₀_gt1
  have hnorm_unit : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      MemCentralMorreyOrlicz Φ₀ lam g → centralMorreyOrliczENorm Φ₀ lam g ≤ 1 →
        centralMorreyOrliczENorm Φ₀ lam
          (fun x ↦ (TauCeti.maximalFunction volume g x).toReal) ≤ (C₀ : ℝ≥0∞) := by
    intro g hg hg_norm
    have hMg_meas : AEStronglyMeasurable
        (fun x ↦ (TauCeti.maximalFunction volume g x).toReal) volume :=
      (TauCeti.measurable_maximalFunction volume g).ennreal_toReal.aestronglyMeasurable
    have hMg_fin := ae_maximalFunction_lt_top_of_memCentralMorreyOrlicz hΦ₀ hlam1 hg
    rw [centralMorreyOrliczENorm_le_iff]; intro r hr
    rw [centralMorreyBallENorm_le_coe_iff hΦ₀ hMg_meas.restrict hC₀_pos]
    set g₁ : EuclideanSpace ℝ (Fin n) → ℝ := (Metric.ball 0 (2 * r)).indicator g
    set g₂ : EuclideanSpace ℝ (Fin n) → ℝ := (Metric.ball 0 (2 * r))ᶜ.indicator g
    have hg₁_meas : AEStronglyMeasurable g₁ volume :=
      hg.aestronglyMeasurable.indicator measurableSet_ball
    have hg₁_int : Integrable g₁ volume := (integrable_indicator_iff measurableSet_ball).2
      ((hg.locallyIntegrable.integrableOn_isCompact (isCompact_closedBall 0 (2 * r))).mono_set
        ball_subset_closedBall)
    have hMg₁_fin := TauCeti.ae_maximalFunction_lt_top volume g₁ hg₁_int.hasFiniteIntegral.ne
    set Vr : ℝ≥0∞ := volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) r)
    have hVr_pos : 0 < Vr := Metric.measure_ball_pos volume 0 hr
    have hVr_top : Vr < ∞ := measure_ball_lt_top
    have hmod_2r := setLIntegral_ball_two_mul_le hΦ₀ hr hg.aestronglyMeasurable hg_norm
    have hnear : Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
        Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁)) ≤ 1 := by
      have hsc_pt : ∀ x, Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁)) ≤
          (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
            Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / C₁) := fun x ↦ by
        rw [show ‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁) =
            (2 ^ n)⁻¹ * (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / C₁) by
              rw [div_mul_eq_div_div_swap, div_eq_inv_mul]]
        exact hΦ₀.map_mul_le (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)) _
      have hint_g₁ : ∫⁻ y, Φ₀ ‖g₁ y‖₊ = ∫⁻ y in Metric.ball 0 (2 * r), Φ₀ ‖g y‖₊ := by
        rw [← lintegral_indicator measurableSet_ball]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)
        · simp [g₁, hy]
        · simp [g₁, hy, hΦ₀.map_zero]
      have hV2r_lam_le := ball_rpow_neg_mul_two_mul_rpow_le (n := n) hlam0 hlam1 hr
      calc Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
              Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁))
          ≤ Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r, (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
              Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / C₁) :=
            mul_le_mul_of_nonneg_left (lintegral_mono hsc_pt) zero_le
        _ ≤ Vr ^ (-lam) * ((((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
              ∫⁻ x, Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / C₁)) := by
            rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (setLIntegral_le_lintegral _ _) zero_le) zero_le
        _ ≤ (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) *
              (Vr ^ (-lam) * ∫⁻ y in Metric.ball 0 (2 * r), Φ₀ ‖g y‖₊) := by
            rw [← hint_g₁, mul_left_comm]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hC₁ g₁ hg₁_meas) zero_le) zero_le
        _ ≤ (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * (Vr ^ (-lam) *
              volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) (2 * r)) ^ lam) := by gcongr
        _ ≤ (((2 ^ n : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) * (2 ^ n : ℝ≥0∞) := by gcongr
        _ = 1 := by
            rw [ENNReal.coe_inv (pow_ne_zero n two_ne_zero), ENNReal.coe_pow, ENNReal.coe_ofNat,
              ENNReal.inv_mul_cancel (pow_ne_zero n two_ne_zero)
                (ENNReal.pow_lt_top ENNReal.ofNat_lt_top).ne]
    have hfar : Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
        Φ₀ (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1)) ≤ 1 := by
      have hy_fin : youngInv Φ₀ (Vr ^ (lam - 1)) < ∞ := youngInv_lt_top_of_ne_top hΦ₀
        (ENNReal.rpow_ne_top_of_ne_zero hVr_pos.ne' hVr_top.ne)
      set y₀ : ℝ≥0 := (youngInv Φ₀ (Vr ^ (lam - 1))).toNNReal
      have hy₀_coe : (y₀ : ℝ≥0∞) = youngInv Φ₀ (Vr ^ (lam - 1)) := ENNReal.coe_toNNReal hy_fin.ne
      have hpt_far : ∀ x ∈ Metric.ball 0 r,
          Φ₀ (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1)) ≤ Vr ^ (lam - 1) := by
        intro x hx
        have hMg₂ := maximalFunction_indicator_compl_ball_le hΦ₀ hlam1 hr
          hg.aestronglyMeasurable hg_norm hx
        rw [← hy₀_coe] at hMg₂
        have hcoe_le : (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ : ℝ≥0∞) ≤
            (2 ^ (n + 1) * y₀ : ℝ≥0) := by
          nth_rw 1 [← ENNReal.ofReal_coe_nnreal]
          rw [coe_nnNorm, Real.norm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal
            (hMg₂.trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
              ENNReal.coe_lt_top)).ne]
          exact_mod_cast hMg₂
        exact (hΦ₀.monotone ((div_le_iff₀' (pow_pos (by norm_num) (n + 1))).2
          (ENNReal.coe_le_coe.1 hcoe_le))).trans (apply_youngInv_le hΦ₀ (Vr ^ (lam - 1)))
      calc Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
              Φ₀ (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1))
          ≤ Vr ^ (-lam) * (Vr ^ (lam - 1) * Vr) := by
            rw [← setLIntegral_const]
            exact mul_le_mul_of_nonneg_left (setLIntegral_mono' measurableSet_ball hpt_far) zero_le
        _ = 1 := by
            rw [← mul_assoc, ← ENNReal.rpow_add (-lam) (lam - 1) hVr_pos.ne' hVr_top.ne,
              show -lam + (lam - 1) = -1 by ring, ENNReal.rpow_neg_one,
              ENNReal.inv_mul_cancel hVr_pos.ne' hVr_top.ne]
    have hpt_comb : ∀ᵐ x ∂(volume.restrict (Metric.ball 0 r)),
        Φ₀ (‖(TauCeti.maximalFunction volume g x).toReal‖₊ / C₀) ≤
          (2⁻¹ : ℝ≥0∞) * Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁)) +
          (2⁻¹ : ℝ≥0∞) * Φ₀ (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1)) := by
      filter_upwards [ae_restrict_mem measurableSet_ball, ae_restrict_of_ae hMg_fin,
        ae_restrict_of_ae hMg₁_fin] with x hxr hxg hxg₁
      have hadd := TauCeti.maximalFunction_add_le hg₁_meas.eNorm x (g := g₂)
      rw [Set.indicator_self_add_compl] at hadd
      have hxg₂ : TauCeti.maximalFunction volume g₂ x < ∞ :=
        (maximalFunction_indicator_compl_ball_le hΦ₀ hlam1 hr hg.aestronglyMeasurable
          hg_norm hxr).trans_lt (ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofNat_lt_top)
            (youngInv_lt_top_of_ne_top hΦ₀
              (ENNReal.rpow_ne_top_of_ne_zero hVr_pos.ne' hVr_top.ne)))
      have hle_nn : ‖(TauCeti.maximalFunction volume g x).toReal‖₊ ≤
          ‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ +
            ‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ := by
        rw [← NNReal.coe_le_coe]
        have hle_toReal := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hxg₁.ne, hxg₂.ne⟩) hadd
        rw [ENNReal.toReal_add hxg₁.ne hxg₂.ne] at hle_toReal
        simpa [coe_nnNorm, Real.norm_of_nonneg ENNReal.toReal_nonneg] using hle_toReal
      set D := 2 ^ (n + 1) * C₁
      have hC₀_eq : C₀ = 2 * D := by dsimp [C₀, D]; rw [pow_succ (2 : ℝ≥0) (n + 1)]; ring
      have hD₁ : 2 ^ n * C₁ ≤ D :=
        mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two (by omega)) zero_le
      have hD₂ : 2 ^ (n + 1) ≤ D := le_mul_of_one_le_right zero_le (one_le_two.trans hC₁_ge2)
      have harg : ‖(TauCeti.maximalFunction volume g x).toReal‖₊ / C₀ ≤
          2⁻¹ * (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁)) +
            2⁻¹ * (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1)) := by
        calc ‖(TauCeti.maximalFunction volume g x).toReal‖₊ / C₀
            = 2⁻¹ * (‖(TauCeti.maximalFunction volume g x).toReal‖₊ / D) := by
              rw [hC₀_eq, div_mul_eq_div_div_swap, div_eq_inv_mul]
          _ ≤ 2⁻¹ * (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / D) +
                2⁻¹ * (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / D) := by
              rw [← mul_add, ← add_div]; gcongr
          _ ≤ 2⁻¹ * (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁)) +
                2⁻¹ * (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1)) :=
              add_le_add (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le
                  (mul_pos (pow_pos (by norm_num) n) (zero_lt_two.trans_le hC₁_ge2)) hD₁) zero_le)
                (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left zero_le
                  (pow_pos (by norm_num) (n + 1)) hD₂) zero_le)
      simpa only [ENNReal.coe_inv two_ne_zero, ENNReal.coe_ofNat] using
        (hΦ₀.monotone harg).trans (hΦ₀.convex_le
          (a := ‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁))
          (b := ‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1))
          (t₁ := 2⁻¹) (t₂ := 2⁻¹) (by norm_num))
    have hm_near : AEMeasurable
        (fun x ↦ (2⁻¹ : ℝ≥0∞) * Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ /
          (2 ^ n * C₁))) (volume.restrict (Metric.ball 0 r)) :=
      (hΦ₀.measurable.comp_aemeasurable ((TauCeti.measurable_maximalFunction volume
        g₁).ennreal_toReal.nnNorm.aemeasurable.div_const _)).const_mul _
    calc Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
            Φ₀ (‖(TauCeti.maximalFunction volume g x).toReal‖₊ / C₀)
        ≤ Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
            ((2⁻¹ : ℝ≥0∞) * Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁)) +
            (2⁻¹ : ℝ≥0∞) * Φ₀ (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1))) :=
          mul_le_mul_of_nonneg_left (lintegral_mono_ae hpt_comb) zero_le
      _ = 2⁻¹ * (Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
              Φ₀ (‖(TauCeti.maximalFunction volume g₁ x).toReal‖₊ / (2 ^ n * C₁))) +
            2⁻¹ * (Vr ^ (-lam) * ∫⁻ x in Metric.ball 0 r,
              Φ₀ (‖(TauCeti.maximalFunction volume g₂ x).toReal‖₊ / 2 ^ (n + 1))) := by
          rw [lintegral_add_left' hm_near,
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 two_ne_zero),
            lintegral_const_mul' _ _ (ENNReal.inv_ne_top.2 two_ne_zero)]; ring
      _ ≤ 2⁻¹ * 1 + 2⁻¹ * 1 := add_le_add (mul_le_mul_of_nonneg_left hnear zero_le)
          (mul_le_mul_of_nonneg_left hfar zero_le)
      _ = 1 := by simp only [mul_one, ← one_div]; exact ENNReal.add_halves 1
  refine ⟨C₀, hC₀_gt1, fun f hf ↦ ?_⟩
  have hMf_meas : AEStronglyMeasurable
      (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) volume :=
    (TauCeti.measurable_maximalFunction volume f).ennreal_toReal.aestronglyMeasurable
  have hnorm_le : centralMorreyOrliczENorm Φ₀ lam
      (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) ≤
      (C₀ : ℝ≥0∞) * centralMorreyOrliczENorm Φ₀ lam f := by
    rcases eq_or_ne (centralMorreyOrliczENorm Φ₀ lam f) 0 with h0 | hne0
    · have hae0 : f =ᵐ[volume] 0 := ((centralMorreyOrliczENorm_eq_zero_iff hΦ₀
        hf.aestronglyMeasurable).1 h0).mono fun _ hx ↦ norm_eq_zero.1 hx
      have hMf0 : (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) = 0 := by
        ext x; rw [TauCeti.maximalFunction_congr_ae (hae0.mono fun _ hy ↦ by rw [hy]),
          TauCeti.maximalFunction_zero, ENNReal.toReal_zero, Pi.zero_apply]
      rw [hMf0, centralMorreyOrliczENorm_zero_of_map_zero hΦ₀.map_zero, h0, mul_zero]
    · set K : ℝ≥0 := (centralMorreyOrliczENorm Φ₀ lam f).toNNReal
      have hK_pos : 0 < K := ENNReal.toNNReal_pos hne0 hf.centralMorreyOrliczENorm_lt_top.ne
      have hK_coe : (K : ℝ≥0∞) = centralMorreyOrliczENorm Φ₀ lam f :=
        ENNReal.coe_toNNReal hf.centralMorreyOrliczENorm_lt_top.ne
      set g : EuclideanSpace ℝ (Fin n) → ℝ := (K : ℝ)⁻¹ • f
      have hscale_f : (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) =
          (K : ℝ) • (fun x ↦ (TauCeti.maximalFunction volume g x).toReal) := by
        ext x
        have hf_eq : f = (K : ℝ) • g := by
          dsimp [g]; rw [smul_inv_smul₀ (NNReal.coe_ne_zero.2 hK_pos.ne')]
        nth_rw 1 [hf_eq]
        rw [Pi.smul_apply, smul_eq_mul, TauCeti.maximalFunction_const_smul,
          Real.eNorm_eq_ofReal_abs, abs_of_nonneg K.coe_nonneg, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal K.coe_nonneg]
      rw [hscale_f, centralMorreyOrliczENorm_const_smul hΦ₀, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg K.coe_nonneg, ENNReal.ofReal_coe_nnreal, hK_coe]
      exact (mul_le_mul_of_nonneg_left (hnorm_unit g (hf.const_smul hΦ₀ _)
        (centralMorreyOrliczENorm_inv_smul_le_one hΦ₀ hK_pos hK_coe.symm.le)) zero_le).trans_eq
        (mul_comm _ _)
  have hnorm_lt : centralMorreyOrliczENorm Φ₀ lam
      (fun x ↦ (TauCeti.maximalFunction volume f x).toReal) < ∞ :=
    hnorm_le.trans_lt (ENNReal.mul_lt_top ENNReal.coe_lt_top hf.centralMorreyOrliczENorm_lt_top)
  exact ⟨⟨locallyIntegrable_of_centralMorreyOrliczENorm_lt_top hΦ₀ hMf_meas hnorm_lt, hnorm_lt⟩,
    hnorm_le⟩

end StrongMaximalInequality

section HedbergLemma

/-- The Euclidean Lebesgue volume `v_n = |B(0, 1)|` of the unit ball in `ℝ^n`. -/
def unitBallVolume (n : ℕ) : ℝ := (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

/-- Definitional unfolding of `unitBallVolume`. -/
theorem unitBallVolume_def (n : ℕ) :
    unitBallVolume n = (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal := rfl

/-- Strict positivity of `unitBallVolume n` for every dimension `n`. -/
theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n :=
  ENNReal.toReal_pos (Metric.measure_ball_pos volume 0 zero_lt_one).ne' measure_ball_lt_top.ne

/-- Explicit constant `C_H = (2 ^ n / (2 ^ α - 1)) * v_n` in Hedberg's local pointwise estimate. -/
def hedbergConstReal (n : ℕ) (α : ℝ) : ℝ := (2 : ℝ) ^ n / (2 ^ α - 1) * unitBallVolume n

/-- Definitional unfolding of `hedbergConstReal`. -/
theorem hedbergConstReal_def (n : ℕ) (α : ℝ) :
    hedbergConstReal n α = (2 : ℝ) ^ n / (2 ^ α - 1) * unitBallVolume n := rfl

/-- Strict positivity of `hedbergConstReal n α` when `0 < α`. -/
theorem hedbergConstReal_pos (n : ℕ) {α : ℝ} (hα : 0 < α) : 0 < hedbergConstReal n α :=
  mul_pos (div_pos (pow_pos zero_lt_two n) (sub_pos.2 (Real.one_lt_rpow one_lt_two hα)))
    (unitBallVolume_pos n)

/-- Hedberg's local estimate in `ℝ≥0∞`: for `0 < α < n` and `r > 0`,
`∫⁻ y in closedBall x r, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) ≤ ENNReal.ofReal (C_H * r ^ α) * M f x`. -/
theorem lemma2_ennreal {n : ℕ} {α r : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ)) (hr : 0 < r)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) ≤
      ENNReal.ofReal (hedbergConstReal n α * r ^ α) * TauCeti.maximalFunction volume f x := by
  have hn_pos : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff (R := ℝ).1 (by simpa [finrank_euclideanSpace_fin] using hn_pos)
  have hnull_x : (Metric.closedBall x r \ {x} : Set (EuclideanSpace ℝ (Fin n))) =ᵐ[volume]
      Metric.closedBall x r := by
    rw [ae_eq_set]
    refine ⟨measure_mono_null (fun _ h ↦ h.2 h.1.1) measure_empty,
      measure_mono_null (fun y hy ↦ ?_) (measure_singleton x)⟩
    simp only [Set.mem_sdiff, mem_closedBall, mem_singleton_iff, not_and, not_not] at hy
    exact hy.2 hy.1
  let A : ℕ → Set (EuclideanSpace ℝ (Fin n)) := fun m ↦
    Metric.closedBall x (r * (2 : ℝ) ^ (-(m : ℤ))) \
      Metric.closedBall x (r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)))
  have hcover : Metric.closedBall x r \ {x} ⊆ ⋃ m : ℕ, A m := by
    intro y ⟨hy_ball, hy_ne⟩
    have hdist_pos : 0 < dist y x := dist_pos.2 hy_ne
    obtain ⟨k, hk_le, hk_lt⟩ := exists_mem_Ico_zpow (div_pos hr hdist_pos) one_lt_two
    have hk_nonneg : 0 ≤ k := by
      have hpow1 : (1 : ℝ) < (2 : ℝ) ^ (k + 1) :=
        ((one_le_div hdist_pos).2 (mem_closedBall.1 hy_ball)).trans_lt hk_lt
      by_contra! hk_neg
      exact hpow1.not_ge (zpow_le_one_of_nonpos₀ one_le_two (by omega : k + 1 ≤ 0))
    lift k to ℕ using hk_nonneg with m
    refine mem_iUnion.2 ⟨m, ?_, ?_⟩
    · rw [mem_closedBall, zpow_neg, ← div_eq_mul_inv, le_div_iff₀ (zpow_pos zero_lt_two m)]
      exact (mul_le_mul_of_nonneg_left hk_le dist_nonneg).trans_eq (mul_div_cancel₀ _ hdist_pos.ne')
    · rw [mem_closedBall, not_le, zpow_neg, ← div_eq_mul_inv,
        div_lt_iff₀ (zpow_pos zero_lt_two (m + 1 : ℕ))]
      calc r = (r / dist y x) * dist y x := (div_mul_cancel₀ _ hdist_pos.ne').symm
        _ < (2 : ℝ) ^ ((m : ℤ) + 1) * dist y x :=
            mul_lt_mul_of_pos_right (by simpa using hk_lt) hdist_pos
        _ = dist y x * (2 : ℝ) ^ ((m + 1 : ℕ) : ℤ) := by push_cast; ring
  have hterm : ∀ m : ℕ, ∫⁻ y in A m, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) ≤
      ENNReal.ofReal ((2 : ℝ) ^ (n - α) * unitBallVolume n * r ^ α) *
        TauCeti.maximalFunction volume f x * (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ m := fun m ↦ by
    set ρ : ℝ := r * (2 : ℝ) ^ (-(m : ℤ))
    have hρ_pos : 0 < ρ := mul_pos hr (zpow_pos zero_lt_two _)
    have hρ'_pos : 0 < r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) := mul_pos hr (zpow_pos zero_lt_two _)
    have hker_le : ∀ y ∈ A m, ‖x - y‖ₑ ^ (α - n) ≤
        ENNReal.ofReal ((r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ^ (α - n)) := fun y hy ↦ by
      have hy_gt : r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) < ‖x - y‖ := by
        simpa [mem_closedBall, dist_eq_norm, norm_sub_rev] using hy.2
      rw [← ofReal_norm, ENNReal.ofReal_rpow_of_pos (hρ'_pos.trans hy_gt)]
      exact ENNReal.ofReal_le_ofReal
        (Real.rpow_le_rpow_of_nonpos hρ'_pos hy_gt.le (sub_nonpos.2 hαn.le))
    have hint_Am : ∫⁻ y in A m, ‖f y‖ₑ ≤
        volume (Metric.ball x ρ) * TauCeti.maximalFunction volume f x :=
      (lintegral_mono_set sdiff_subset).trans <| by
        rw [Measure.restrict_congr_set (volume.addHaar_closedBall_ae_eq_ball x ρ)]
        exact TauCeti.setLIntegral_ball_le_measure_mul_maximalFunction hρ_pos measure_ball_lt_top.ne
    have hball_vol : volume (Metric.ball x ρ) = ENNReal.ofReal (ρ ^ n * unitBallVolume n) := by
      rw [volume.addHaar_ball_of_pos x hρ_pos, finrank_euclideanSpace_fin,
        ← ENNReal.ofReal_toReal measure_ball_lt_top.ne,
        ← ENNReal.ofReal_mul (pow_nonneg hρ_pos.le n), unitBallVolume_def]
    have hconst_eq : (r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ^ (α - n) * (ρ ^ n * unitBallVolume n) =
        (2 : ℝ) ^ (n - α) * unitBallVolume n * r ^ α * ((2 : ℝ) ^ (-α)) ^ m := by
      have h2m1 : (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ)) = (2 : ℝ) ^ (-(m : ℝ) - 1) := by
        rw [← Real.rpow_intCast (2 : ℝ)]; congr 1; push_cast; ring
      have h2m : (2 : ℝ) ^ (-(m : ℤ)) = (2 : ℝ) ^ (-(m : ℝ)) := by
        rw [← Real.rpow_intCast (2 : ℝ)]; simp
      have hρ_pow : ρ ^ n = r ^ (n : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * n) := by
        dsimp [ρ]; rw [mul_pow, h2m, ← Real.rpow_natCast r n,
          ← Real.rpow_natCast ((2 : ℝ) ^ (-(m : ℝ))) n, ← Real.rpow_mul zero_le_two]
      have hleft_pow : (r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ^ (α - n) =
          r ^ (α - n) * (2 : ℝ) ^ ((-(m : ℝ) - 1) * (α - n)) := by
        rw [Real.mul_rpow hr.le (zpow_nonneg zero_le_two _), h2m1, ← Real.rpow_mul zero_le_two]
      rw [hleft_pow, hρ_pow]
      have hrp : r ^ (α - n) * r ^ (n : ℝ) = r ^ α := by
        rw [← Real.rpow_add hr]; congr 1; ring
      have h2p : (2 : ℝ) ^ ((-(m : ℝ) - 1) * (α - n)) * (2 : ℝ) ^ (-(m : ℝ) * n) =
          (2 : ℝ) ^ (n - α) * ((2 : ℝ) ^ (-α)) ^ m := by
        rw [← Real.rpow_add zero_lt_two, ← Real.rpow_natCast ((2 : ℝ) ^ (-α)) m,
          ← Real.rpow_mul zero_le_two, ← Real.rpow_add zero_lt_two]; congr 1; ring
      calc (r ^ (α - n) * (2 : ℝ) ^ ((-(m : ℝ) - 1) * (α - n))) *
              (r ^ (n : ℝ) * (2 : ℝ) ^ (-(m : ℝ) * n) * unitBallVolume n)
          = (r ^ (α - n) * r ^ (n : ℝ)) *
              ((2 : ℝ) ^ ((-(m : ℝ) - 1) * (α - n)) * (2 : ℝ) ^ (-(m : ℝ) * n)) *
              unitBallVolume n := by ring
        _ = (2 : ℝ) ^ (n - α) * unitBallVolume n * r ^ α * ((2 : ℝ) ^ (-α)) ^ m := by
            rw [hrp, h2p]; ring
    have hAm_meas : MeasurableSet (A m) := measurableSet_closedBall.diff measurableSet_closedBall
    calc ∫⁻ y in A m, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n)
        ≤ ∫⁻ y in A m, ENNReal.ofReal ((r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ^ (α - n)) * ‖f y‖ₑ :=
          setLIntegral_mono' hAm_meas fun y hy ↦
            (mul_le_mul_of_nonneg_left (hker_le y hy) zero_le).trans_eq (mul_comm _ _)
      _ = ENNReal.ofReal ((r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ^ (α - n)) * ∫⁻ y in A m, ‖f y‖ₑ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal ((r * (2 : ℝ) ^ (-((m + 1 : ℕ) : ℤ))) ^ (α - n) *
            (ρ ^ n * unitBallVolume n)) * TauCeti.maximalFunction volume f x := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hρ'_pos.le _), ← hball_vol, mul_assoc]
          exact mul_le_mul_of_nonneg_left hint_Am zero_le
      _ = ENNReal.ofReal ((2 : ℝ) ^ (n - α) * unitBallVolume n * r ^ α) *
            TauCeti.maximalFunction volume f x * (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ m := by
          rw [hconst_eq, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (Real.rpow_nonneg zero_le_two _)
            (unitBallVolume_pos n).le) (Real.rpow_nonneg hr.le α)),
            ENNReal.ofReal_pow (Real.rpow_nonneg zero_le_two _)]; ring
  have hgeom : ENNReal.ofReal ((2 : ℝ) ^ (n - α) * unitBallVolume n * r ^ α) *
        (1 - ENNReal.ofReal ((2 : ℝ) ^ (-α)))⁻¹ =
      ENNReal.ofReal (hedbergConstReal n α * r ^ α) := by
    have hsub_pos : 0 < 1 - (2 : ℝ) ^ (-α) :=
      sub_pos.2 (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.2 hα))
    have hconst_real : ((2 : ℝ) ^ (n - α) * unitBallVolume n * r ^ α) * (1 - (2 : ℝ) ^ (-α))⁻¹ =
        hedbergConstReal n α * r ^ α := by
      have h2α_pos : (0 : ℝ) < (2 : ℝ) ^ α := Real.rpow_pos_of_pos zero_lt_two α
      have h2α_ne1 : (2 : ℝ) ^ α - 1 ≠ 0 := (sub_pos.2 (Real.one_lt_rpow one_lt_two hα)).ne'
      have hratio : (2 : ℝ) ^ ((n : ℝ) - α) * (1 - (2 : ℝ) ^ (-α))⁻¹ =
          (2 : ℝ) ^ n / ((2 : ℝ) ^ α - 1) := by
        rw [Real.rpow_sub zero_lt_two, Real.rpow_natCast, Real.rpow_neg zero_le_two]
        field_simp [h2α_pos.ne', h2α_ne1]
      dsimp [hedbergConstReal]
      rw [mul_right_comm ((2 : ℝ) ^ (n - α) * unitBallVolume n), mul_assoc ((2 : ℝ) ^ (n - α)),
        mul_comm (unitBallVolume n), ← mul_assoc, hratio]
    rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (Real.rpow_nonneg zero_le_two _),
      ← ENNReal.ofReal_inv_of_pos hsub_pos,
      ← ENNReal.ofReal_mul (by have := (unitBallVolume_pos n).le; positivity), hconst_real]
  calc ∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n)
      = ∫⁻ y in Metric.closedBall x r \ {x}, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) := by
        rw [Measure.restrict_congr_set hnull_x]
    _ ≤ ∫⁻ y in ⋃ m : ℕ, A m, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) := lintegral_mono_set hcover
    _ ≤ ∑' m : ℕ, ∫⁻ y in A m, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) := lintegral_iUnion_le _ _
    _ ≤ ∑' m : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (n - α) * unitBallVolume n * r ^ α) *
          TauCeti.maximalFunction volume f x * (ENNReal.ofReal ((2 : ℝ) ^ (-α))) ^ m :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (hedbergConstReal n α * r ^ α) * TauCeti.maximalFunction volume f x := by
        rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric, mul_right_comm, hgeom]

/-- Hedberg's local Bochner integral estimate: for `0 < α < n`, `r > 0`, `f` a.e. strongly
measurable, and `TauCeti.maximalFunction volume f x < ∞`, the function
`y ↦ |f y| * ‖x - y‖ ^ (α - n)` is integrable on `closedBall x r` with integral at most
`hedbergConstReal n α * r ^ α * (TauCeti.maximalFunction volume f x).toReal`. -/
theorem lemma2 {n : ℕ} {α r : ℝ} (hα : 0 < α) (hαn : α < (n : ℝ)) (hr : 0 < r)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : AEStronglyMeasurable f volume)
    {x : EuclideanSpace ℝ (Fin n)} (hx : TauCeti.maximalFunction volume f x < ∞) :
    IntegrableOn (fun y ↦ |f y| * ‖x - y‖ ^ (α - n)) (Metric.closedBall x r) volume ∧
      ∫ y in Metric.closedBall x r, |f y| * ‖x - y‖ ^ (α - n) ≤
        hedbergConstReal n α * r ^ α * (TauCeti.maximalFunction volume f x).toReal := by
  have hn_pos : 0 < n := Nat.cast_pos.1 (hα.trans hαn)
  have : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.finrank_pos_iff (R := ℝ).1 (by simpa [finrank_euclideanSpace_fin] using hn_pos)
  have hae_enorm : (fun y ↦ ‖|f y| * ‖x - y‖ ^ (α - n)‖ₑ) =ᵐ[
      volume.restrict (Metric.closedBall x r)] fun y ↦ ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) := by
    have hae_ne : ∀ᵐ y ∂(volume : Measure (EuclideanSpace ℝ (Fin n))), y ≠ x := by
      rw [ae_iff]; simp [measure_singleton x]
    filter_upwards [ae_restrict_of_ae hae_ne] with y hy
    have hxy : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.symm)
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _)
        (Real.rpow_nonneg (norm_nonneg _) _)), ENNReal.ofReal_mul (abs_nonneg _),
      ← Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_rpow_of_pos hxy, ofReal_norm]
  have hg_meas : AEStronglyMeasurable (fun y ↦ |f y| * ‖x - y‖ ^ (α - n))
      (volume.restrict (Metric.closedBall x r)) := by
    have hf_abs : AEStronglyMeasurable (fun y ↦ |f y|) volume := by
      simpa only [Real.norm_eq_abs] using hf.norm
    exact (hf_abs.mul (by fun_prop : Measurable
      fun y : EuclideanSpace ℝ (Fin n) ↦ ‖x - y‖ ^ (α - n)).aestronglyMeasurable).restrict
  have hbound := lemma2_ennreal hα hαn hr f x
  have hfin_rhs : ENNReal.ofReal (hedbergConstReal n α * r ^ α) *
      TauCeti.maximalFunction volume f x < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hx
  refine ⟨⟨hg_meas, ?_⟩, ?_⟩
  · change ∫⁻ y in Metric.closedBall x r, ‖|f y| * ‖x - y‖ ^ (α - n)‖ₑ < ∞
    rw [lintegral_congr_ae hae_enorm]; exact hbound.trans_lt hfin_rhs
  · rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)) hg_meas]
    have hae_ofReal : (fun y ↦ ENNReal.ofReal (|f y| * ‖x - y‖ ^ (α - n))) =ᵐ[
        volume.restrict (Metric.closedBall x r)] fun y ↦ ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n) :=
      hae_enorm.mono fun y hy ↦ by dsimp only at hy ⊢; rw [← hy, Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _))]
    rw [lintegral_congr_ae hae_ofReal]
    calc (∫⁻ y in Metric.closedBall x r, ‖f y‖ₑ * ‖x - y‖ₑ ^ (α - n)).toReal
        ≤ (ENNReal.ofReal (hedbergConstReal n α * r ^ α) *
            TauCeti.maximalFunction volume f x).toReal := ENNReal.toReal_mono hfin_rhs.ne hbound
      _ = hedbergConstReal n α * r ^ α * (TauCeti.maximalFunction volume f x).toReal := by
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal
            (mul_nonneg (hedbergConstReal_pos n hα).le (Real.rpow_nonneg hr.le α))]

end HedbergLemma

end Papers.arxiv_2302_09538
