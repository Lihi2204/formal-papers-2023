module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import Papers.arxiv_2309_13617.Cauchy3Forward
public import Papers.arxiv_2309_13617.Cauchy3LinearUniq
public import Papers.arxiv_2309_13617.Cauchy3RangeInvariance
public import Papers.arxiv_2309_13617.Cauchy3RangeTopEst

import Papers.arxiv_2309_13617.Cauchy3Operators
import Papers.arxiv_2309_13617.Cauchy3RangeTaylor

/-!
# Problem 3a (Range Invariance Quadratic Bounds): `eqn:rid` and `eqn:rid_cr`

Establishes the local quadratic and two-point difference estimates for `rangeInvarMap3`
(`rangeInvarMap3_diff_est`, `rangeInvarMap3_quad_est` corresponding to `eqn:rid`) and derives
`exists_isJointRangeInvariantOn_ftilOp` (`eqn:rid_cr`, `IsJointRangeInvariantOn` with
contraction factor `1 / 2` on `Metric.ball ξ† ρ`) for Kaltenbacher and Rundell
(`arXiv:2309.13617v1`, Section 3).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

private lemma rangeInvarTopRes_fst_norm_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hℓ₀_all : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    {M₁ : ℝ≥0}
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hR₀_in : ∀ ℓ : IntervalH1 L, ‖ℓ - stripState3Ell ξ₀‖ ≤ R₀ → ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (ξ₁ ξ₂ : StripState3 L l_lo l_hi s) (hξ₁ : ‖ξ₁ - ξ₀‖ ≤ R₀) (hξ₂ : ‖ξ₂ - ξ₀‖ ≤ R₀) :
    ‖(rangeInvarTopRes hL hs ξ₀ ξ₁ - rangeInvarTopRes hL hs ξ₀ ξ₂).fst‖ ≤
      9 * (√L * (M₁ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 +
        (M₁ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 *
          ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ +
        c2ExtSobolevConst hs * ‖stripState3U1 ξ₀‖ * TauCeti.sobolevIntervalConst L ^ 2 *
          ‖stripState3Gam1 ξ₀‖ +
        √L * c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L +
        c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
          (‖stripState3Gam1 ξ₀‖ + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ + 4 * R₀ +
            4 * ‖stripState3U1 ξ₀‖) +
        4 * c2ExtSobolevConst hs) * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by
  have hc₁ := norm_stripState3_components_le (ξ₁ - ξ₀)
  have hc₂ := norm_stripState3_components_le (ξ₂ - ξ₀)
  have hcΔ := norm_stripState3_components_le (ξ₁ - ξ₂)
  simp only [map_sub] at hc₁ hc₂ hcΔ
  have hres := resTopSingle_sub_norm_le hL hl hs (stripState3U1 ξ₀) (stripState3Ell ξ₀)
    (stripState3Gam1 ξ₀) hLip₁ hℓ₀_all hR₀ (stripState3U1 ξ₁) (stripState3U1 ξ₂)
    (stripState3Ell ξ₁) (stripState3Ell ξ₂) (stripState3Gam1 ξ₁) (stripState3Gam1 ξ₂)
    (hR₀_in _ (hc₁.2.2.1.trans hξ₁)) (hR₀_in _ (hc₂.2.2.1.trans hξ₂))
    ⟨hc₁.1.trans hξ₁, hc₁.2.2.1.trans hξ₁, hc₁.2.2.2.1.trans hξ₁⟩
    ⟨hc₂.1.trans hξ₂, hc₂.2.2.1.trans hξ₂, hc₂.2.2.2.1.trans hξ₂⟩
  have hsum1 :
      (‖stripState3U1 ξ₁ - stripState3U1 ξ₀‖ + ‖stripState3Ell ξ₁ - stripState3Ell ξ₀‖ +
          ‖stripState3Gam1 ξ₁ - stripState3Gam1 ξ₀‖ +
        (‖stripState3U1 ξ₂ - stripState3U1 ξ₀‖ + ‖stripState3Ell ξ₂ - stripState3Ell ξ₀‖ +
          ‖stripState3Gam1 ξ₂ - stripState3Gam1 ξ₀‖)) ≤
      3 * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) := by
    calc _ ≤ (‖ξ₁ - ξ₀‖ + ‖ξ₁ - ξ₀‖ + ‖ξ₁ - ξ₀‖) + (‖ξ₂ - ξ₀‖ + ‖ξ₂ - ξ₀‖ + ‖ξ₂ - ξ₀‖) :=
        add_le_add (add_le_add (add_le_add hc₁.1 hc₁.2.2.1) hc₁.2.2.2.1)
          (add_le_add (add_le_add hc₂.1 hc₂.2.2.1) hc₂.2.2.2.1)
      _ = 3 * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) := by ring
  have hsumΔ :
      ‖stripState3U1 ξ₁ - stripState3U1 ξ₂‖ + ‖stripState3Ell ξ₁ - stripState3Ell ξ₂‖ +
          ‖stripState3Gam1 ξ₁ - stripState3Gam1 ξ₂‖ ≤ 3 * ‖ξ₁ - ξ₂‖ :=
    (add_le_add (add_le_add hcΔ.1 hcΔ.2.2.1) hcΔ.2.2.2.1).trans_eq (by ring)
  have hmul := mul_le_mul hsum1 hsumΔ (by positivity) (by positivity)
  have hD₁ : 0 ≤ √L * (M₁ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 +
      (M₁ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 *
        ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ +
      c2ExtSobolevConst hs * ‖stripState3U1 ξ₀‖ * TauCeti.sobolevIntervalConst L ^ 2 *
        ‖stripState3Gam1 ξ₀‖ +
      √L * c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L +
      c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
        (‖stripState3Gam1 ξ₀‖ + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ + 4 * R₀ +
          4 * ‖stripState3U1 ξ₀‖) +
      4 * c2ExtSobolevConst hs := by
    have hS_nn := (TauCeti.sobolevIntervalConst_pos hL).le
    have hC_nn := (c2ExtSobolevConst_pos hs).le
    positivity
  rw [WithLp.sub_fst, rangeInvarTopRes_fst, rangeInvarTopRes_fst]
  refine hres.trans ?_
  rw [mul_assoc (_ + 4 * c2ExtSobolevConst hs)]
  exact (mul_le_mul_of_nonneg_left hmul hD₁).trans_eq (by ring)

private lemma rangeInvarTopRes_snd_norm_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hℓ₀_all : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    {M₂ : ℝ≥0}
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hR₀_in : ∀ ℓ : IntervalH1 L, ‖ℓ - stripState3Ell ξ₀‖ ≤ R₀ → ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (ξ₁ ξ₂ : StripState3 L l_lo l_hi s) (hξ₁ : ‖ξ₁ - ξ₀‖ ≤ R₀) (hξ₂ : ‖ξ₂ - ξ₀‖ ≤ R₀) :
    ‖(rangeInvarTopRes hL hs ξ₀ ξ₁ - rangeInvarTopRes hL hs ξ₀ ξ₂).snd‖ ≤
      9 * (√L * (M₂ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 +
        (M₂ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 *
          ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ +
        c2ExtSobolevConst hs * ‖stripState3U2 ξ₀‖ * TauCeti.sobolevIntervalConst L ^ 2 *
          ‖stripState3Gam2 ξ₀‖ +
        √L * c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L +
        c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
          (‖stripState3Gam2 ξ₀‖ + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ + 4 * R₀ +
            4 * ‖stripState3U2 ξ₀‖) +
        4 * c2ExtSobolevConst hs) * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by
  have hc₁ := norm_stripState3_components_le (ξ₁ - ξ₀)
  have hc₂ := norm_stripState3_components_le (ξ₂ - ξ₀)
  have hcΔ := norm_stripState3_components_le (ξ₁ - ξ₂)
  simp only [map_sub] at hc₁ hc₂ hcΔ
  have hres := resTopSingle_sub_norm_le hL hl hs (stripState3U2 ξ₀) (stripState3Ell ξ₀)
    (stripState3Gam2 ξ₀) hLip₂ hℓ₀_all hR₀ (stripState3U2 ξ₁) (stripState3U2 ξ₂)
    (stripState3Ell ξ₁) (stripState3Ell ξ₂) (stripState3Gam2 ξ₁) (stripState3Gam2 ξ₂)
    (hR₀_in _ (hc₁.2.2.1.trans hξ₁)) (hR₀_in _ (hc₂.2.2.1.trans hξ₂))
    ⟨hc₁.2.1.trans hξ₁, hc₁.2.2.1.trans hξ₁, hc₁.2.2.2.2.trans hξ₁⟩
    ⟨hc₂.2.1.trans hξ₂, hc₂.2.2.1.trans hξ₂, hc₂.2.2.2.2.trans hξ₂⟩
  have hsum2 :
      (‖stripState3U2 ξ₁ - stripState3U2 ξ₀‖ + ‖stripState3Ell ξ₁ - stripState3Ell ξ₀‖ +
          ‖stripState3Gam2 ξ₁ - stripState3Gam2 ξ₀‖ +
        (‖stripState3U2 ξ₂ - stripState3U2 ξ₀‖ + ‖stripState3Ell ξ₂ - stripState3Ell ξ₀‖ +
          ‖stripState3Gam2 ξ₂ - stripState3Gam2 ξ₀‖)) ≤
      3 * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) := by
    calc _ ≤ (‖ξ₁ - ξ₀‖ + ‖ξ₁ - ξ₀‖ + ‖ξ₁ - ξ₀‖) + (‖ξ₂ - ξ₀‖ + ‖ξ₂ - ξ₀‖ + ‖ξ₂ - ξ₀‖) :=
        add_le_add (add_le_add (add_le_add hc₁.2.1 hc₁.2.2.1) hc₁.2.2.2.2)
          (add_le_add (add_le_add hc₂.2.1 hc₂.2.2.1) hc₂.2.2.2.2)
      _ = 3 * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) := by ring
  have hsumΔ :
      ‖stripState3U2 ξ₁ - stripState3U2 ξ₂‖ + ‖stripState3Ell ξ₁ - stripState3Ell ξ₂‖ +
          ‖stripState3Gam2 ξ₁ - stripState3Gam2 ξ₂‖ ≤ 3 * ‖ξ₁ - ξ₂‖ :=
    (add_le_add (add_le_add hcΔ.2.1 hcΔ.2.2.1) hcΔ.2.2.2.2).trans_eq (by ring)
  have hmul := mul_le_mul hsum2 hsumΔ (by positivity) (by positivity)
  have hD₂ : 0 ≤ √L * (M₂ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 +
      (M₂ : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 *
        ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ +
      c2ExtSobolevConst hs * ‖stripState3U2 ξ₀‖ * TauCeti.sobolevIntervalConst L ^ 2 *
        ‖stripState3Gam2 ξ₀‖ +
      √L * c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L +
      c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
        (‖stripState3Gam2 ξ₀‖ + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ + 4 * R₀ +
          4 * ‖stripState3U2 ξ₀‖) +
      4 * c2ExtSobolevConst hs := by
    have hS_nn := (TauCeti.sobolevIntervalConst_pos hL).le
    have hC_nn := (c2ExtSobolevConst_pos hs).le
    positivity
  rw [WithLp.sub_snd, rangeInvarTopRes_snd, rangeInvarTopRes_snd]
  refine hres.trans ?_
  rw [mul_assoc (_ + 4 * c2ExtSobolevConst hs)]
  exact (mul_le_mul_of_nonneg_left hmul hD₂).trans_eq (by ring)

private lemma rangeInvarMap3_sub_corr_norm {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ₁ ξ₂ : StripState3 L l_lo l_hi s) :
    ‖rangeInvarMap3 hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3 hL hs ξ₀ hW_ne ξ₂ - (ξ₁ - ξ₂)‖ ≤
      √2 * ‖rangeInvarCorr hL hs ξ₀ hW_ne ξ₁ - rangeInvarCorr hL hs ξ₀ hW_ne ξ₂‖ := by
  let corr₁ := rangeInvarCorr hL hs ξ₀ hW_ne ξ₁
  let corr₂ := rangeInvarCorr hL hs ξ₀ hW_ne ξ₂
  have hdiff_r : rangeInvarMap3 hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3 hL hs ξ₀ hW_ne ξ₂ - (ξ₁ - ξ₂) =
      mkStripState3 0 0 (corr₁ - corr₂).fst (corr₁ - corr₂).snd (corr₁ - corr₂).snd := by
    dsimp only [corr₁, corr₂]
    rw [rangeInvarMap3_def, rangeInvarMap3_def, add_sub_add_comm, sub_sub_sub_cancel_right,
      add_sub_cancel_left, ← mkStripState3_sub, sub_zero, WithLp.sub_fst, WithLp.sub_snd]
  rw [hdiff_r]
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [norm_mkStripState3_sq, mul_pow, Real.sq_sqrt (by norm_num),
    WithLp.prod_norm_sq_eq_of_L2 (corr₁ - corr₂)]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
  have ha : 0 ≤ ‖(corr₁ - corr₂).fst‖ ^ 2 := sq_nonneg _
  rw [mul_add, add_assoc]
  exact add_le_add (le_mul_of_one_le_left ha one_le_two)
    (two_mul (‖(corr₁ - corr₂).snd‖ ^ 2)).symm.le

private lemma rangeInvarMap3_diff_combine {E : Type*} [NormedAddCommGroup E] {L : ℝ}
    (Wop : WithLp 2 (IntervalL2 L × IntervalL2 L) →L[ℝ] WithLp 2 (IntervalH1 L × IntervalL2 L))
    (D₁ D₂ a b : ℝ) (lhs : E) (top₁ top₂ : WithLp 2 (IntervalL2 L × IntervalL2 L))
    (hmain : ‖lhs‖ ≤ √2 * ‖Wop (top₁ - top₂)‖)
    (h1 : ‖(top₁ - top₂).fst‖ ≤ 9 * D₁ * a * b)
    (h2 : ‖(top₁ - top₂).snd‖ ≤ 9 * D₂ * a * b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ‖lhs‖ ≤ (√2 * ‖Wop‖ * (9 * (D₁ + D₂)) + 1) * a * b := by
  have htop_le : ‖top₁ - top₂‖ ≤ ‖(top₁ - top₂).fst‖ + ‖(top₁ - top₂).snd‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [WithLp.prod_norm_sq_eq_of_L2 (top₁ - top₂), add_sq, add_right_comm]
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two (norm_nonneg _))
      (norm_nonneg _))
  have h_alg : 9 * D₁ * a * b + 9 * D₂ * a * b = 9 * (D₁ + D₂) * a * b := by ring
  have hres_sum : ‖top₁ - top₂‖ ≤ 9 * (D₁ + D₂) * a * b :=
    htop_le.trans ((add_le_add h1 h2).trans_eq h_alg)
  have hpos : 0 ≤ a * b := mul_nonneg ha hb
  calc ‖lhs‖ ≤ √2 * ‖Wop (top₁ - top₂)‖ := hmain
    _ ≤ √2 * (‖Wop‖ * ‖top₁ - top₂‖) :=
        mul_le_mul_of_nonneg_left (Wop.le_opNorm _) (Real.sqrt_nonneg _)
    _ ≤ √2 * (‖Wop‖ * (9 * (D₁ + D₂) * a * b)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hres_sum (norm_nonneg _))
          (Real.sqrt_nonneg _)
    _ = (√2 * ‖Wop‖ * (9 * (D₁ + D₂))) * (a * b) := by ring
    _ ≤ (√2 * ‖Wop‖ * (9 * (D₁ + D₂)) + 1) * (a * b) :=
        mul_le_mul_of_nonneg_right (le_add_of_le_of_nonneg le_rfl zero_le_one) hpos
    _ = (√2 * ‖Wop‖ * (9 * (D₁ + D₂)) + 1) * a * b := by ring

/-- Local two-point quadratic estimate for `rangeInvarMap3` around `ξ₀`
(`fracCauchy.tex:1119–1123`). -/
theorem rangeInvarMap3_diff_est {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (hℓ₀_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Ioo l_lo l_hi)
    {M₁ M₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi))) :
    ∃ R₀ > 0, ∃ C > 0, ∀ ξ₁ ∈ closedBall ξ₀ R₀, ∀ ξ₂ ∈ closedBall ξ₀ R₀,
      ‖rangeInvarMap3 hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3 hL hs ξ₀ hW_ne ξ₂ - (ξ₁ - ξ₂)‖ ≤
        C * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by
  obtain ⟨R₀, hR₀_pos, hR₀_in⟩ :=
    exists_radius_intervalH1_mem_Icc hL (stripState3Ell ξ₀) hℓ₀_in
  let Wop := wronskianSystemCLM hL hs (stripState3U1 ξ₀) (stripState3U2 ξ₀)
    (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne
  let Sℓ := TauCeti.sobolevIntervalConst L
  let C₂ := c2ExtSobolevConst hs
  have hS_nn : 0 ≤ Sℓ := (TauCeti.sobolevIntervalConst_pos hL).le
  have hC₂_nn : 0 ≤ C₂ := (c2ExtSobolevConst_pos hs).le
  let D : ℝ≥0 → StripSobolev L l_lo l_hi s → IntervalL2 L → ℝ := fun M u gam ↦
    √L * (M : ℝ) * Sℓ ^ 2 + (M : ℝ) * Sℓ ^ 2 * ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ +
      C₂ * ‖u‖ * Sℓ ^ 2 * ‖gam‖ + √L * C₂ * Sℓ +
      C₂ * Sℓ * (‖gam‖ + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ + 4 * R₀ + 4 * ‖u‖) +
      4 * C₂
  let D₁ := D M₁ (stripState3U1 ξ₀) (stripState3Gam1 ξ₀)
  let D₂ := D M₂ (stripState3U2 ξ₀) (stripState3Gam2 ξ₀)
  have hD₁ : 0 ≤ D₁ := by dsimp only [D₁, D]; positivity
  have hD₂ : 0 ≤ D₂ := by dsimp only [D₂, D]; positivity
  have hC_tot : 0 < √2 * ‖Wop‖ * (9 * (D₁ + D₂)) + 1 :=
    add_pos_of_nonneg_of_pos
      (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
        (mul_nonneg (by norm_num) (add_nonneg hD₁ hD₂))) zero_lt_one
  refine ⟨R₀, hR₀_pos, √2 * ‖Wop‖ * (9 * (D₁ + D₂)) + 1, hC_tot, fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hξ₁ hξ₂
  have hcorr_norm := rangeInvarMap3_sub_corr_norm hL hs ξ₀ hW_ne ξ₁ ξ₂
  have hcorr_eq : rangeInvarCorr hL hs ξ₀ hW_ne ξ₁ - rangeInvarCorr hL hs ξ₀ hW_ne ξ₂ =
      Wop (rangeInvarTopRes hL hs ξ₀ ξ₁ - rangeInvarTopRes hL hs ξ₀ ξ₂) := by
    dsimp only [Wop]; rw [rangeInvarCorr_def, rangeInvarCorr_def, map_sub]
  rw [hcorr_eq] at hcorr_norm
  have hℓ₀_all : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Icc l_lo l_hi :=
    fun x hx ↦ Ioo_subset_Icc_self (hℓ₀_in x hx)
  have hcomp₁ := rangeInvarTopRes_fst_norm_le hL hl hs ξ₀ hℓ₀_all hLip₁ hR₀_pos.le hR₀_in
    ξ₁ ξ₂ hξ₁ hξ₂
  have hcomp₂ := rangeInvarTopRes_snd_norm_le hL hl hs ξ₀ hℓ₀_all hLip₂ hR₀_pos.le hR₀_in
    ξ₁ ξ₂ hξ₁ hξ₂
  exact rangeInvarMap3_diff_combine Wop D₁ D₂ (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) ‖ξ₁ - ξ₂‖
    (rangeInvarMap3 hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3 hL hs ξ₀ hW_ne ξ₂ - (ξ₁ - ξ₂))
    (rangeInvarTopRes hL hs ξ₀ ξ₁) (rangeInvarTopRes hL hs ξ₀ ξ₂)
    hcorr_norm hcomp₁ hcomp₂ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)

/-- Quadratic range-invariance estimate (`eqn:rid`, `fracCauchy.tex:1119–1123`):
`‖r(ξ) - (ξ - ξ₀)‖ ≤ C ‖ξ - ξ₀‖²` for all `ξ ∈ closedBall ξ₀ R₀`. -/
theorem rangeInvarMap3_quad_est {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (hℓ₀_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Ioo l_lo l_hi)
    {M₁ M₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi))) :
    ∃ R₀ > 0, ∃ C > 0, ∀ ξ ∈ closedBall ξ₀ R₀,
      ‖rangeInvarMap3 hL hs ξ₀ hW_ne ξ - (ξ - ξ₀)‖ ≤ C * ‖ξ - ξ₀‖ ^ 2 := by
  obtain ⟨R₀, hR₀_pos, C, hC_pos, hdiff⟩ :=
    rangeInvarMap3_diff_est hL hl hs ξ₀ hW_ne hℓ₀_in hLip₁ hLip₂
  refine ⟨R₀, hR₀_pos, C, hC_pos, fun ξ hξ ↦ ?_⟩
  have h0 : ξ₀ ∈ closedBall ξ₀ R₀ := mem_closedBall_self hR₀_pos.le
  have h := hdiff ξ hξ ξ₀ h0
  rw [rangeInvarMap3_self, sub_zero, sub_self, norm_zero, add_zero] at h
  simpa only [sq, mul_assoc] using h

/-- Joint `(F̃, P₀)` range invariance on `ball ξ† ρ` with contraction constant `1 / 2`
(`eqn:rid_cr`, `fracCauchy.tex:1125–1131`) whenever `0 < ρ ≤ ρ₀` and `‖ξ₀ - ξ†‖ < ρ / 2`. -/
theorem exists_isJointRangeInvariantOn_ftilOp {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (hℓ₀_in : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Ioo l_lo l_hi)
    {M₁ M₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi))) :
    ∃ ρ₀ > 0, ∀ (α₀ β₀ α_L β_L : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L)
      (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi)
      (ξ_star : StripState3 L l_lo l_hi s) {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ → ‖ξ₀ - ξ_star‖ < ρ / 2 →
      Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
        (ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂)
        (ftilLinCLM hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ₀) (stripState3U2 ξ₀)
          (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
        (penaltyOp3 hL l_lo l_hi s) (rangeInvarMap3 hL hs ξ₀ hW_ne)
        (Metric.ball ξ_star ρ) ξ_star (1 / 2) := by
  obtain ⟨R₀, hR₀_pos, C, hC_pos, hdiff⟩ :=
    rangeInvarMap3_diff_est hL hl hs ξ₀ hW_ne hℓ₀_in hLip₁ hLip₂
  refine ⟨min (2 * R₀ / 3) (1 / (4 * C)), lt_min (by positivity) (by positivity),
    fun α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ_star ρ hρ_pos hρ_le hξ₀_lt ↦ ?_⟩
  have hρ_R₀ : ρ ≤ 2 * R₀ / 3 := hρ_le.trans (min_le_left _ _)
  have hρ_C : ρ ≤ 1 / (4 * C) := hρ_le.trans (min_le_right _ _)
  have hξs_dist : ‖ξ_star - ξ₀‖ < ρ / 2 := by simpa only [norm_sub_rev] using hξ₀_lt
  have hξs_cb : ξ_star ∈ closedBall ξ₀ R₀ := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [hξs_dist, hρ_R₀]
  refine Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn.of_basepoint
    (x₀ := ξ₀) (Metric.mem_ball_self hρ_pos)
    (fun ξ _ ↦ ftilOp_sub_eq_ftilLinCLM_rangeInvarMap3 hL hl hs α₀ β₀ α_L β_L
      f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ₀ hW_ne ξ)
    (fun ξ _ ↦ penaltyOp3_rangeInvarMap3 hL hs ξ₀ hW_ne ξ) fun ξ hξ ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  have hξ_dist : ‖ξ - ξ₀‖ ≤ 3 * ρ / 2 := by
    calc ‖ξ - ξ₀‖ = ‖(ξ - ξ_star) + (ξ_star - ξ₀)‖ := by congr 1; abel
      _ ≤ ‖ξ - ξ_star‖ + ‖ξ_star - ξ₀‖ := norm_add_le _ _
      _ ≤ ρ + ρ / 2 := add_le_add hξ.le hξs_dist.le
      _ = 3 * ρ / 2 := by ring
  have hξ_cb : ξ ∈ closedBall ξ₀ R₀ := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [hξ_dist, hρ_R₀]
  have hsum_le : C * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ 1 / 2 := by
    have h1 : ‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖ ≤ 2 * ρ := by linarith [hξ_dist, hξs_dist]
    calc C * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ C * (2 * ρ) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ ≤ C * (2 * (1 / (4 * C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_C zero_le_two) hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']; norm_num
  exact (hdiff ξ hξ_cb ξ_star hξs_cb).trans
    (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))

private lemma stripWronskianA_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₁ u₂ : StripSobolev L l_lo l_hi s) (ℓ : IntervalH1 L) (x : ℝ) :
    stripWronskianA hL u₁ u₂ ℓ x =
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₁)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) e1Plane *
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₂
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) -
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₂)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) e1Plane *
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₁
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ (projIcc 0 L hL.le x))) := by
  rw [stripWronskianA_def, wronskianCoeffA_def, toProdFun_apply, toProdFun_apply,
    partialX_toProd_c2Ext_eq_fderiv hs, partialX_toProd_c2Ext_eq_fderiv hs]

private lemma abs_intervalRep_sub_le {L : ℝ} (hL : 0 < L) (ℓ₀ ℓ_r : IntervalH1 L) (x : ℝ) :
    |TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x) -
        TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x)| ≤
      TauCeti.sobolevIntervalConst L * ‖ℓ₀ - ℓ_r‖ := by
  have hb := TauCeti.W1p.abs_intervalRepresentativeL_le_sobolevIntervalConst hL (ℓ₀ - ℓ_r)
    (projIcc 0 L hL.le x)
  simpa only [sub_zero, map_sub, ContinuousMap.coe_sub, Pi.sub_apply] using hb

private lemma abs_c2Ext_graph_sub_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u_r : StripSobolev L l_lo l_hi s) (ℓ₀ ℓ_r : IntervalH1 L) (x : ℝ) :
    |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) -
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x)))| ≤
      c2ExtSobolevConst hs * ‖u₀ - u_r‖ +
        c2ExtSobolevConst hs * ‖u_r‖ * TauCeti.sobolevIntervalConst L * ‖ℓ₀ - ℓ_r‖ := by
  let y₀ := TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
  let y_r := TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x)
  let U₀ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
  let U_r := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r
  have hsplit : U₀ (pt2 x y₀) - U_r (pt2 x y_r) =
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₀ - u_r) (pt2 x y₀) +
        (U_r (pt2 x y₀) - U_r (pt2 x y_r)) := by
    rw [FractionalSobolev.c2Ext_sub, Pi.sub_apply]; ring
  have h1 : |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₀ - u_r) (pt2 x y₀)| ≤
      c2ExtSobolevConst hs * ‖u₀ - u_r‖ :=
    (c2Ext_bounds hs (stripRect L l_lo l_hi) (u₀ - u_r) (pt2 x y₀) e1Plane e1Plane).1
  have h2 : |U_r (pt2 x y₀) - U_r (pt2 x y_r)| ≤
      c2ExtSobolevConst hs * ‖u_r‖ * TauCeti.sobolevIntervalConst L * ‖ℓ₀ - ℓ_r‖ :=
    (abs_c2Ext_sub_right_le hs u_r x y₀ y_r).trans
      ((mul_le_mul_of_nonneg_left (abs_intervalRep_sub_le hL ℓ₀ ℓ_r x)
        (mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg u_r))).trans_eq (by ring))
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma abs_c2Ext_fderiv_e1_graph_sub_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u_r : StripSobolev L l_lo l_hi s) (ℓ₀ ℓ_r : IntervalH1 L) (x : ℝ) :
    |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane -
        fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x))) e1Plane| ≤
      c2ExtSobolevConst hs * ‖u₀ - u_r‖ +
        c2ExtSobolevConst hs * ‖u_r‖ * TauCeti.sobolevIntervalConst L * ‖ℓ₀ - ℓ_r‖ := by
  let y₀ := TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)
  let y_r := TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x)
  let U₀ := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
  let U_r := FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r
  have hadd : fderiv ℝ U₀ (pt2 x y₀) e1Plane =
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₀ - u_r)) (pt2 x y₀) e1Plane +
        fderiv ℝ U_r (pt2 x y₀) e1Plane := by
    have he := c2Ext_fderiv_add hs (stripRect L l_lo l_hi) (u₀ - u_r) u_r (pt2 x y₀) e1Plane
    rwa [sub_add_cancel] at he
  have hsplit : fderiv ℝ U₀ (pt2 x y₀) e1Plane - fderiv ℝ U_r (pt2 x y_r) e1Plane =
      fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₀ - u_r)) (pt2 x y₀) e1Plane +
        (fderiv ℝ U_r (pt2 x y₀) e1Plane - fderiv ℝ U_r (pt2 x y_r) e1Plane) := by
    rw [hadd]; ring
  have h1 : |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (u₀ - u_r))
      (pt2 x y₀) e1Plane| ≤ c2ExtSobolevConst hs * ‖u₀ - u_r‖ := by
    have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) (u₀ - u_r)
      (pt2 x y₀) e1Plane e1Plane).2.1
    simpa only [norm_e1Plane, mul_one] using hb
  have h2 : |fderiv ℝ U_r (pt2 x y₀) e1Plane - fderiv ℝ U_r (pt2 x y_r) e1Plane| ≤
      c2ExtSobolevConst hs * ‖u_r‖ * TauCeti.sobolevIntervalConst L * ‖ℓ₀ - ℓ_r‖ :=
    (abs_c2Ext_fderiv_sub_right_le hs u_r e1Plane norm_e1Plane x y₀ y_r).trans
      ((mul_le_mul_of_nonneg_left (abs_intervalRep_sub_le hL ℓ₀ ℓ_r x)
        (mul_nonneg (c2ExtSobolevConst_pos hs).le (norm_nonneg u_r))).trans_eq (by ring))
  rw [hsplit]
  exact (abs_add_le _ _).trans (add_le_add h1 h2)

private lemma abs_mul_sub_mul_le {a₁ b₁ a₂ b₂ B M d : ℝ} (hB : 0 ≤ B) (hM : 0 ≤ M) (hd : 0 ≤ d)
    (ha : |a₁ - a₂| ≤ M * d) (hb : |b₁ - b₂| ≤ M * d) (hb₁ : |b₁| ≤ B) (ha₂ : |a₂| ≤ B) :
    |a₁ * b₁ - a₂ * b₂| ≤ 2 * B * M * d := by
  have heq : a₁ * b₁ - a₂ * b₂ = (a₁ - a₂) * b₁ + a₂ * (b₁ - b₂) := by ring
  rw [heq]
  have h1 : |(a₁ - a₂) * b₁| ≤ (M * d) * B := by
    rw [abs_mul]; exact mul_le_mul ha hb₁ (abs_nonneg _) (mul_nonneg hM hd)
  have h2 : |a₂ * (b₁ - b₂)| ≤ B * (M * d) := by
    rw [abs_mul]; exact mul_le_mul ha₂ hb (abs_nonneg _) hB
  exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma c2Ext_graph_pert_of_bounds {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {u₀ u_r : StripSobolev L l_lo l_hi s} {ℓ₀ ℓ_r : IntervalH1 L}
    {U_bd M_pt d : ℝ} (hu_sum : ‖u_r‖ + 1 ≤ U_bd) (hdu : ‖u₀ - u_r‖ ≤ d)
    (hdℓ : ‖ℓ₀ - ℓ_r‖ ≤ d) (hd1 : d ≤ 1)
    (hM : c2ExtSobolevConst hs * (1 + ‖u_r‖ * TauCeti.sobolevIntervalConst L) ≤ M_pt) (x : ℝ) :
    |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)))| ≤
        c2ExtSobolevConst hs * U_bd ∧
      |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x)))| ≤
        c2ExtSobolevConst hs * U_bd ∧
      |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane| ≤
        c2ExtSobolevConst hs * U_bd ∧
      |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x))) e1Plane| ≤
        c2ExtSobolevConst hs * U_bd ∧
      |FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) -
          FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x)))| ≤
        M_pt * d ∧
      |fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u₀)
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x))) e1Plane -
          fderiv ℝ (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r)
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x))) e1Plane| ≤
        M_pt * d := by
  have hC₂ : 0 ≤ c2ExtSobolevConst hs := (c2ExtSobolevConst_pos hs).le
  have hSℓ : 0 ≤ TauCeti.sobolevIntervalConst L := (TauCeti.sobolevIntervalConst_pos hL).le
  have hd_nn : 0 ≤ d := (norm_nonneg _).trans hdu
  have hu₀_bd : ‖u₀‖ ≤ U_bd := by
    calc ‖u₀‖ = ‖u_r + (u₀ - u_r)‖ := by congr 1; abel
      _ ≤ ‖u_r‖ + ‖u₀ - u_r‖ := norm_add_le _ _
      _ ≤ ‖u_r‖ + 1 := add_le_add le_rfl (hdu.trans hd1)
      _ ≤ U_bd := hu_sum
  have hur_bd : ‖u_r‖ ≤ U_bd := by linarith
  have hcomb_diff : c2ExtSobolevConst hs * ‖u₀ - u_r‖ +
      c2ExtSobolevConst hs * ‖u_r‖ * TauCeti.sobolevIntervalConst L * ‖ℓ₀ - ℓ_r‖ ≤
      M_pt * d := by
    have h1 := mul_le_mul_of_nonneg_left hdu hC₂
    have h2 := mul_le_mul_of_nonneg_left hdℓ
      (mul_nonneg (mul_nonneg hC₂ (norm_nonneg u_r)) hSℓ)
    have h3 : (c2ExtSobolevConst hs *
        (1 + ‖u_r‖ * TauCeti.sobolevIntervalConst L)) * d ≤ M_pt * d :=
      mul_le_mul_of_nonneg_right hM hd_nn
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀ _ e1Plane e1Plane).1.trans
      (mul_le_mul_of_nonneg_left hu₀_bd hC₂)
  · exact (c2Ext_bounds hs (stripRect L l_lo l_hi) u_r _ e1Plane e1Plane).1.trans
      (mul_le_mul_of_nonneg_left hur_bd hC₂)
  · have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u₀
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ₀ (projIcc 0 L hL.le x)))
        e1Plane e1Plane).2.1
    rw [norm_e1Plane, mul_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hu₀_bd hC₂)
  · have hb := (c2Ext_bounds hs (stripRect L l_lo l_hi) u_r
        (pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x)))
        e1Plane e1Plane).2.1
    rw [norm_e1Plane, mul_one] at hb
    exact hb.trans (mul_le_mul_of_nonneg_left hur_bd hC₂)
  · exact (abs_c2Ext_graph_sub_le hL hs u₀ u_r ℓ₀ ℓ_r x).trans hcomb_diff
  · exact (abs_c2Ext_fderiv_e1_graph_sub_le hL hs u₀ u_r ℓ₀ ℓ_r x).trans hcomb_diff

private lemma stripWronskianA_and_sumSq_sub_le {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {ξ_ref ξ₀ : StripState3 L l_lo l_hi s} {B_U M_pt : ℝ}
    (h1 : ‖ξ₀ - ξ_ref‖ ≤ 1)
    (hBU : c2ExtSobolevConst hs * (‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖ + 1) ≤ B_U)
    (hM : c2ExtSobolevConst hs * (1 + (‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖) *
      TauCeti.sobolevIntervalConst L) ≤ M_pt) (x : ℝ) :
    |stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x -
        stripWronskianA hL (stripState3U1 ξ_ref) (stripState3U2 ξ_ref)
          (stripState3Ell ξ_ref) x| ≤ 4 * B_U * M_pt * ‖ξ₀ - ξ_ref‖ ∧
      |(FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀)
              (projIcc 0 L hL.le x))) ^ 2 +
          FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀)
              (projIcc 0 L hL.le x))) ^ 2) -
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ_ref)
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_ref)
              (projIcc 0 L hL.le x))) ^ 2 +
          FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ_ref)
            (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_ref)
              (projIcc 0 L hL.le x))) ^ 2)| ≤ 4 * B_U * M_pt * ‖ξ₀ - ξ_ref‖ := by
  have hC₂_pos : 0 < c2ExtSobolevConst hs := c2ExtSobolevConst_pos hs
  have hSℓ : 0 ≤ TauCeti.sobolevIntervalConst L := (TauCeti.sobolevIntervalConst_pos hL).le
  have hc := norm_stripState3_components_le (ξ₀ - ξ_ref)
  simp only [map_sub] at hc
  have hBU_nn : 0 ≤ B_U := le_trans (by positivity) hBU
  have hM_nn : 0 ≤ M_pt := le_trans (by positivity) hM
  have hM1 : c2ExtSobolevConst hs * (1 + ‖stripState3U1 ξ_ref‖ *
      TauCeti.sobolevIntervalConst L) ≤ M_pt := by
    have : ‖stripState3U1 ξ_ref‖ ≤ ‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right this hSℓ)) hC₂_pos.le) hM
  have hM2 : c2ExtSobolevConst hs * (1 + ‖stripState3U2 ξ_ref‖ *
      TauCeti.sobolevIntervalConst L) ≤ M_pt := by
    have : ‖stripState3U2 ξ_ref‖ ≤ ‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖ :=
      le_add_of_nonneg_left (norm_nonneg _)
    exact le_trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right this hSℓ)) hC₂_pos.le) hM
  have hb1 := c2Ext_graph_pert_of_bounds hL hs (u₀ := stripState3U1 ξ₀) (u_r := stripState3U1 ξ_ref)
    (ℓ₀ := stripState3Ell ξ₀) (ℓ_r := stripState3Ell ξ_ref)
    (U_bd := ‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖ + 1) (M_pt := M_pt) (d := ‖ξ₀ - ξ_ref‖)
    (by linarith [norm_nonneg (stripState3U2 ξ_ref)]) hc.1 hc.2.2.1 h1 hM1 x
  have hb2 := c2Ext_graph_pert_of_bounds hL hs (u₀ := stripState3U2 ξ₀) (u_r := stripState3U2 ξ_ref)
    (ℓ₀ := stripState3Ell ξ₀) (ℓ_r := stripState3Ell ξ_ref)
    (U_bd := ‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖ + 1) (M_pt := M_pt) (d := ‖ξ₀ - ξ_ref‖)
    (by linarith [norm_nonneg (stripState3U1 ξ_ref)]) hc.2.1 hc.2.2.1 h1 hM2 x
  have hU₀₁ := hb1.1.trans hBU
  have hUr₁ := hb1.2.1.trans hBU
  have hUx₀₁ := hb1.2.2.1.trans hBU
  have hUxr₁ := hb1.2.2.2.1.trans hBU
  have hdU₁ := hb1.2.2.2.2.1
  have hdUx₁ := hb1.2.2.2.2.2
  have hU₀₂ := hb2.1.trans hBU
  have hUr₂ := hb2.2.1.trans hBU
  have hUx₀₂ := hb2.2.2.1.trans hBU
  have hUxr₂ := hb2.2.2.2.1.trans hBU
  have hdU₂ := hb2.2.2.2.2.1
  have hdUx₂ := hb2.2.2.2.2.2
  refine ⟨?_, ?_⟩
  · rw [stripWronskianA_eq hL hs, stripWronskianA_eq hL hs]
    rw [show ∀ a b c d : ℝ, (a - b) - (c - d) = (a - c) - (b - d) by intros; ring]
    have ht1 := abs_mul_sub_mul_le hBU_nn hM_nn (norm_nonneg (ξ₀ - ξ_ref))
      hdUx₁ hdU₂ hU₀₂ hUxr₁
    have ht2 := abs_mul_sub_mul_le hBU_nn hM_nn (norm_nonneg (ξ₀ - ξ_ref))
      hdUx₂ hdU₁ hU₀₁ hUxr₂
    exact (abs_sub _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))
  · rw [show ∀ a b c d : ℝ, (a ^ 2 + b ^ 2) - (c ^ 2 + d ^ 2) =
        (a * a - c * c) + (b * b - d * d) by intros; ring]
    have ht1 := abs_mul_sub_mul_le hBU_nn hM_nn (norm_nonneg (ξ₀ - ξ_ref))
      hdU₁ hdU₁ hU₀₁ hUr₁
    have ht2 := abs_mul_sub_mul_le hBU_nn hM_nn (norm_nonneg (ξ₀ - ξ_ref))
      hdU₂ hdU₂ hU₀₂ hUr₂
    exact (abs_add_le _ _).trans ((add_le_add ht1 ht2).trans_eq (by ring))

private lemma exists_ref_lower_bounds {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ_ref : StripState3 L l_lo l_hi s)
    (hW_ref : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ_ref) (stripState3U2 ξ_ref)
        (stripState3Ell ξ_ref) x ≠ 0) :
    (∃ c_W > 0, ∀ x ∈ Icc 0 L,
      c_W ≤ |stripWronskianA hL (stripState3U1 ξ_ref) (stripState3U2 ξ_ref)
        (stripState3Ell ξ_ref) x|) ∧
    (∃ c_D > 0, ∀ x ∈ Icc 0 L,
      c_D ≤ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ_ref)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_ref)
            (projIcc 0 L hL.le x))) ^ 2 +
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ_ref)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_ref)
            (projIcc 0 L hL.le x))) ^ 2) := by
  let u_r1 := stripState3U1 ξ_ref
  let u_r2 := stripState3U2 ξ_ref
  let ℓ_r := stripState3Ell ξ_ref
  have hWc_ref := continuous_stripWronskianA hL hs u_r1 u_r2 ℓ_r
  obtain ⟨t_min, ht_min, hW_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hWc_ref.abs.continuousOn
  let p_r : ℝ → Plane2 := fun x ↦
    pt2 x (TauCeti.W1p.intervalRepresentativeL hL ℓ_r (projIcc 0 L hL.le x))
  let D_ref : ℝ → ℝ := fun x ↦
    FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r1 (p_r x) ^ 2 +
      FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r2 (p_r x) ^ 2
  have hDc_ref : Continuous D_ref :=
    (((FractionalSobolev.continuous_c2Ext _ u_r1).comp (continuous_graph_pt2 hL ℓ_r)).pow 2).add
      (((FractionalSobolev.continuous_c2Ext _ u_r2).comp (continuous_graph_pt2 hL ℓ_r)).pow 2)
  obtain ⟨x_min, hx_min, hD_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, left_mem_Icc.mpr hL.le⟩ hDc_ref.continuousOn
  refine ⟨⟨|stripWronskianA hL u_r1 u_r2 ℓ_r t_min|, abs_pos.mpr (hW_ref t_min ht_min),
    fun _ hx ↦ hW_min hx⟩, ⟨D_ref x_min, ?_, fun _ hx ↦ hD_min hx⟩⟩
  by_contra! hle
  have h01 : FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r1 (p_r x_min) = 0 := by
    nlinarith [sq_nonneg (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r1 (p_r x_min)),
      sq_nonneg (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r2 (p_r x_min))]
  have h02 : FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r2 (p_r x_min) = 0 := by
    nlinarith [sq_nonneg (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r1 (p_r x_min)),
      sq_nonneg (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) u_r2 (p_r x_min))]
  have hW0 := hW_ref x_min hx_min
  rw [stripWronskianA_eq hL hs] at hW0
  dsimp only [u_r1, u_r2, ℓ_r, p_r] at h01 h02
  rw [h01, h02, mul_zero, mul_zero, sub_zero] at hW0
  exact hW0 rfl

private def rangeInvarTopUnifConst (L s R₀ B_norm : ℝ) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (M : ℝ≥0) : ℝ :=
  let Sℓ := TauCeti.sobolevIntervalConst L
  let C₂ := c2ExtSobolevConst hs
  √L * (M : ℝ) * Sℓ ^ 2 + (M : ℝ) * Sℓ ^ 2 * B_norm +
    C₂ * B_norm * Sℓ ^ 2 * B_norm + √L * C₂ * Sℓ +
    C₂ * Sℓ * (B_norm + B_norm + 4 * R₀ + 4 * B_norm) + 4 * C₂

private lemma rangeInvarTopUnifConst_nonneg {L s R₀ B_norm : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (hR₀ : 0 ≤ R₀) (hB : 0 ≤ B_norm) (M : ℝ≥0) :
    0 ≤ rangeInvarTopUnifConst L s R₀ B_norm hs M := by
  have hS := (TauCeti.sobolevIntervalConst_pos hL).le
  have hC := (c2ExtSobolevConst_pos hs).le
  dsimp only [rangeInvarTopUnifConst]
  positivity

private lemma rangeInvarMap3_diff_est_of_unif_bounds {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    {c_W c_D R₀ B_norm : ℝ} (hcW : 0 < c_W) (hcD : 0 < c_D) (hR₀ : 0 < R₀) (hB : 0 ≤ B_norm)
    (M₁ M₂ : ℝ≥0) (ξ₀ : StripState3 L l_lo l_hi s) (hξ₀_norm : ‖ξ₀‖ ≤ B_norm)
    (hW_low : ∀ x ∈ Icc 0 L,
      c_W ≤ |stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x|)
    (hD_low : ∀ x ∈ Icc 0 L,
      c_D ≤ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀)
            (projIcc 0 L hL.le x))) ^ 2 +
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀)
            (projIcc 0 L hL.le x))) ^ 2)
    (hℓ₀_all : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (hR₀_in : ∀ ℓ : IntervalH1 L, ‖ℓ - stripState3Ell ξ₀‖ ≤ R₀ → ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ ∈ Icc l_lo l_hi)
    (hLip₁ : LipschitzOnWith M₁
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi)))
    (hLip₂ : LipschitzOnWith M₂
      (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
        (FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)) q e2Plane) p)
      (closure (stripRect L l_lo l_hi))) :
    ∃ hW_ne : ∀ x ∈ Icc 0 L,
        stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0,
      ∀ ξ₁ ∈ closedBall ξ₀ R₀, ∀ ξ₂ ∈ closedBall ξ₀ R₀,
        ‖rangeInvarMap3 hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3 hL hs ξ₀ hW_ne ξ₂ - (ξ₁ - ξ₂)‖ ≤
          (√2 * wronskianSystemUnifConst L c_W c_D (c2ExtSobolevConst hs * (2 * B_norm) + 1)
              ((c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm)) *
            (9 * (rangeInvarTopUnifConst L s R₀ B_norm hs M₁ +
              rangeInvarTopUnifConst L s R₀ B_norm hs M₂)) + 1) *
            (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by
  have hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀)
        (stripState3Ell ξ₀) x ≠ 0 := fun x hx h0 ↦ by
    have h := hW_low x hx
    rw [h0, abs_zero] at h
    linarith
  have hC₂_pos : 0 < c2ExtSobolevConst hs := c2ExtSobolevConst_pos hs
  have hSℓ_pos : 0 < TauCeti.sobolevIntervalConst L := TauCeti.sobolevIntervalConst_pos hL
  have hc0 := norm_stripState3_components_le ξ₀
  have hu₁_bd : ‖stripState3U1 ξ₀‖ ≤ B_norm := hc0.1.trans hξ₀_norm
  have hu₂_bd : ‖stripState3U2 ξ₀‖ ≤ B_norm := hc0.2.1.trans hξ₀_norm
  have hℓ₀_bd : ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ ≤ B_norm :=
    (norm_gradient_le_intervalH1 _).trans (hc0.2.2.1.trans hξ₀_norm)
  have hg₁_bd : ‖stripState3Gam1 ξ₀‖ ≤ B_norm := hc0.2.2.2.1.trans hξ₀_norm
  have hg₂_bd : ‖stripState3Gam2 ξ₀‖ ≤ B_norm := hc0.2.2.2.2.trans hξ₀_norm
  have hMU_pos : 0 < c2ExtSobolevConst hs * (2 * B_norm) + 1 := by positivity
  have hMA_nn : 0 ≤ (c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm) := by positivity
  have hU_bd : c2ExtSobolevConst hs * (‖stripState3U1 ξ₀‖ + ‖stripState3U2 ξ₀‖) ≤
      c2ExtSobolevConst hs * (2 * B_norm) + 1 :=
    (mul_le_mul_of_nonneg_left (by linarith) hC₂_pos.le).trans (le_add_of_nonneg_right zero_le_one)
  have hA_bd : c2ExtSobolevConst hs * (‖stripState3U1 ξ₀‖ + ‖stripState3U2 ξ₀‖) *
      (√L + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ +
        ‖stripState3Gam1 ξ₀‖ + ‖stripState3Gam2 ξ₀‖) ≤
      (c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm) :=
    mul_le_mul hU_bd (by linarith) (by positivity) hMU_pos.le
  let Wop := wronskianSystemCLM hL hs (stripState3U1 ξ₀) (stripState3U2 ξ₀)
    (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne
  have hWop_norm : ‖Wop‖ ≤ wronskianSystemUnifConst L c_W c_D
      (c2ExtSobolevConst hs * (2 * B_norm) + 1)
      ((c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm)) :=
    wronskianSystemCLM_opNorm_le_of_bounds hL hs hcW hcD hMU_pos hMA_nn
      _ _ _ _ _ hW_ne hW_low hD_low hU_bd hA_bd
  have hD_mono : ∀ (M : ℝ≥0) (u : StripSobolev L l_lo l_hi s) (gam : IntervalL2 L),
      ‖u‖ ≤ B_norm → ‖gam‖ ≤ B_norm →
      √L * (M : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 +
        (M : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 *
          ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ +
        c2ExtSobolevConst hs * ‖u‖ * TauCeti.sobolevIntervalConst L ^ 2 * ‖gam‖ +
        √L * c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L +
        c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
          (‖gam‖ + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ + 4 * R₀ + 4 * ‖u‖) +
        4 * c2ExtSobolevConst hs ≤
        rangeInvarTopUnifConst L s R₀ B_norm hs M := fun M u gam hu hg ↦ by
    have hM_nn : 0 ≤ (M : ℝ) := M.coe_nonneg
    have h1 : (M : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 *
        ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ ≤
        (M : ℝ) * TauCeti.sobolevIntervalConst L ^ 2 * B_norm :=
      mul_le_mul_of_nonneg_left hℓ₀_bd (by positivity)
    have h2 : c2ExtSobolevConst hs * ‖u‖ * TauCeti.sobolevIntervalConst L ^ 2 * ‖gam‖ ≤
        c2ExtSobolevConst hs * B_norm * TauCeti.sobolevIntervalConst L ^ 2 * B_norm :=
      mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu hC₂_pos.le)
        (sq_nonneg _)) hg (norm_nonneg _) (by positivity)
    have h3 : c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
          (‖gam‖ + ‖TauCeti.W1p.gradient (stripState3Ell ξ₀)‖ + 4 * R₀ + 4 * ‖u‖) ≤
        c2ExtSobolevConst hs * TauCeti.sobolevIntervalConst L *
          (B_norm + B_norm + 4 * R₀ + 4 * B_norm) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [rangeInvarTopUnifConst]; linarith
  refine ⟨hW_ne, fun ξ₁ hξ₁ ξ₂ hξ₂ ↦ ?_⟩
  rw [mem_closedBall, dist_eq_norm] at hξ₁ hξ₂
  have hcorr_norm := rangeInvarMap3_sub_corr_norm hL hs ξ₀ hW_ne ξ₁ ξ₂
  have hcorr_eq : rangeInvarCorr hL hs ξ₀ hW_ne ξ₁ - rangeInvarCorr hL hs ξ₀ hW_ne ξ₂ =
      Wop (rangeInvarTopRes hL hs ξ₀ ξ₁ - rangeInvarTopRes hL hs ξ₀ ξ₂) := by
    dsimp only [Wop]; rw [rangeInvarCorr_def, rangeInvarCorr_def, map_sub]
  rw [hcorr_eq] at hcorr_norm
  have hcomp₁_raw := rangeInvarTopRes_fst_norm_le hL hl hs ξ₀ hℓ₀_all hLip₁ hR₀.le hR₀_in
    ξ₁ ξ₂ hξ₁ hξ₂
  have hcomp₂_raw := rangeInvarTopRes_snd_norm_le hL hl hs ξ₀ hℓ₀_all hLip₂ hR₀.le hR₀_in
    ξ₁ ξ₂ hξ₁ hξ₂
  have hab : 0 ≤ (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by positivity
  have hcomp₁ : ‖(rangeInvarTopRes hL hs ξ₀ ξ₁ - rangeInvarTopRes hL hs ξ₀ ξ₂).fst‖ ≤
      9 * rangeInvarTopUnifConst L s R₀ B_norm hs M₁ * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by
    refine hcomp₁_raw.trans ?_
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hD_mono M₁ _ _ hu₁_bd hg₁_bd) (by norm_num : (0 : ℝ) ≤ 9)) hab
    simpa only [mul_assoc] using hle
  have hcomp₂ : ‖(rangeInvarTopRes hL hs ξ₀ ξ₁ - rangeInvarTopRes hL hs ξ₀ ξ₂).snd‖ ≤
      9 * rangeInvarTopUnifConst L s R₀ B_norm hs M₂ * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by
    refine hcomp₂_raw.trans ?_
    have hle := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (hD_mono M₂ _ _ hu₂_bd hg₂_bd) (by norm_num : (0 : ℝ) ≤ 9)) hab
    simpa only [mul_assoc] using hle
  have hcomb := rangeInvarMap3_diff_combine Wop
    (rangeInvarTopUnifConst L s R₀ B_norm hs M₁) (rangeInvarTopUnifConst L s R₀ B_norm hs M₂)
    (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) ‖ξ₁ - ξ₂‖
    (rangeInvarMap3 hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3 hL hs ξ₀ hW_ne ξ₂ - (ξ₁ - ξ₂))
    (rangeInvarTopRes hL hs ξ₀ ξ₁) (rangeInvarTopRes hL hs ξ₀ ξ₂)
    hcorr_norm hcomp₁ hcomp₂ (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
  have hD₁_nn := rangeInvarTopUnifConst_nonneg hL hs hR₀.le hB M₁
  have hD₂_nn := rangeInvarTopUnifConst_nonneg hL hs hR₀.le hB M₂
  have hC_le : √2 * ‖Wop‖ * (9 * (rangeInvarTopUnifConst L s R₀ B_norm hs M₁ +
        rangeInvarTopUnifConst L s R₀ B_norm hs M₂)) + 1 ≤
      √2 * wronskianSystemUnifConst L c_W c_D (c2ExtSobolevConst hs * (2 * B_norm) + 1)
          ((c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm)) *
        (9 * (rangeInvarTopUnifConst L s R₀ B_norm hs M₁ +
          rangeInvarTopUnifConst L s R₀ B_norm hs M₂)) + 1 := by
    have hmul := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hWop_norm (Real.sqrt_nonneg 2))
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (add_nonneg hD₁_nn hD₂_nn))
    linarith
  exact hcomb.trans (by
    have := mul_le_mul_of_nonneg_right hC_le hab
    simpa only [mul_assoc] using this)

private lemma abs_ge_half_of_sub_le {a b c K d : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (ha : c ≤ |a|) (hab : |b - a| ≤ K * d) (hd_le : d ≤ c / (2 * (K + 1))) :
    c / 2 ≤ |b| := by
  have hK1 : 0 < K + 1 := by linarith
  have hK_le : K * d ≤ c / 2 := by
    calc K * d ≤ (K + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd
      _ ≤ (K + 1) * (c / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hd_le hK1.le
      _ = c / 2 := by field_simp [hK1.ne']
  have htri := abs_add_le (a - b) b
  rw [sub_add_cancel, abs_sub_comm] at htri
  linarith [hab.trans hK_le]

private lemma ge_half_of_sub_le {a b c K d : ℝ} (hc : 0 < c) (hK : 0 ≤ K) (hd : 0 ≤ d)
    (ha : c ≤ a) (hab : |b - a| ≤ K * d) (hd_le : d ≤ c / (2 * (K + 1))) :
    c / 2 ≤ b := by
  have hK1 : 0 < K + 1 := by linarith
  have hK_le : K * d ≤ c / 2 := by
    calc K * d ≤ (K + 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd
      _ ≤ (K + 1) * (c / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hd_le hK1.le
      _ = c / 2 := by field_simp [hK1.ne']
  rw [abs_sub_le_iff] at hab
  linarith

/-- Uniform local two-point quadratic estimate for `rangeInvarMap3` over `ξ₀` in a ball
around a regular reference state `ξ_ref`. -/
theorem rangeInvarMap3_diff_est_around {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_ref : StripState3 L l_lo l_hi s)
    (hW_ref : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ_ref) (stripState3U2 ξ_ref)
        (stripState3Ell ξ_ref) x ≠ 0)
    (hℓ_ref : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_ref) ⟨x, hx⟩ ∈ Ioo l_lo l_hi)
    (M₁ M₂ : ℝ≥0) :
    ∃ r_ref > 0, ∃ R₀ > 0, ∃ C > 0,
      ∀ (ξ₀ : StripState3 L l_lo l_hi s), ‖ξ₀ - ξ_ref‖ ≤ r_ref →
        LipschitzOnWith M₁
          (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
            (FractionalSobolev.c2Ext (stripRect L l_lo l_hi)
              (stripState3U1 ξ₀)) q e2Plane) p)
          (closure (stripRect L l_lo l_hi)) →
        LipschitzOnWith M₂
          (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
            (FractionalSobolev.c2Ext (stripRect L l_lo l_hi)
              (stripState3U2 ξ₀)) q e2Plane) p)
          (closure (stripRect L l_lo l_hi)) →
        ∃ hW_ne : ∀ x ∈ Icc 0 L,
            stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀)
              (stripState3Ell ξ₀) x ≠ 0,
          ∀ ξ₁ ∈ closedBall ξ₀ R₀, ∀ ξ₂ ∈ closedBall ξ₀ R₀,
            ‖rangeInvarMap3 hL hs ξ₀ hW_ne ξ₁ - rangeInvarMap3 hL hs ξ₀ hW_ne ξ₂ -
                (ξ₁ - ξ₂)‖ ≤
              C * (‖ξ₁ - ξ₀‖ + ‖ξ₂ - ξ₀‖) * ‖ξ₁ - ξ₂‖ := by
  obtain ⟨R_star, hR_star_pos, hR_star_in⟩ :=
    exists_radius_intervalH1_mem_Icc hL (stripState3Ell ξ_ref) hℓ_ref
  obtain ⟨⟨c_W_ref, hcW_ref, hW_min⟩, ⟨c_D_ref, hcD_ref, hD_min⟩⟩ :=
    exists_ref_lower_bounds hL hs ξ_ref hW_ref
  let R₀ : ℝ := R_star / 2
  have hR₀_pos : 0 < R₀ := half_pos hR_star_pos
  let B_U : ℝ := c2ExtSobolevConst hs * (‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖ + 1)
  let M_pt : ℝ := c2ExtSobolevConst hs *
    (1 + (‖stripState3U1 ξ_ref‖ + ‖stripState3U2 ξ_ref‖) * TauCeti.sobolevIntervalConst L)
  have hC₂_pos : 0 < c2ExtSobolevConst hs := c2ExtSobolevConst_pos hs
  have hSℓ_pos : 0 < TauCeti.sobolevIntervalConst L := TauCeti.sobolevIntervalConst_pos hL
  have hBU_nn : 0 ≤ B_U :=
    mul_nonneg hC₂_pos.le
      (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one)
  have hMpt_nn : 0 ≤ M_pt :=
    mul_nonneg hC₂_pos.le (add_nonneg zero_le_one
      (mul_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)) hSℓ_pos.le))
  let K_ref : ℝ := 4 * B_U * M_pt
  have hK_nn : 0 ≤ K_ref := mul_nonneg (mul_nonneg (by norm_num) hBU_nn) hMpt_nn
  let r_ref : ℝ :=
    min (min 1 R₀) (min (c_W_ref / (2 * (K_ref + 1))) (c_D_ref / (2 * (K_ref + 1))))
  have hr_ref_pos : 0 < r_ref :=
    lt_min (lt_min one_pos hR₀_pos)
      (lt_min (div_pos hcW_ref (by linarith)) (div_pos hcD_ref (by linarith)))
  let B_norm : ℝ := ‖ξ_ref‖ + r_ref
  have hB_nn : 0 ≤ B_norm := add_nonneg (norm_nonneg ξ_ref) hr_ref_pos.le
  have hMU_pos : 0 < c2ExtSobolevConst hs * (2 * B_norm) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg hC₂_pos.le (mul_nonneg zero_le_two hB_nn)) zero_lt_one
  have hMA_nn : 0 ≤ (c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm) :=
    mul_nonneg hMU_pos.le (add_nonneg (Real.sqrt_nonneg L) (mul_nonneg (by norm_num) hB_nn))
  have hWmax_pos : 0 < wronskianSystemUnifConst L (c_W_ref / 2) (c_D_ref / 2)
      (c2ExtSobolevConst hs * (2 * B_norm) + 1)
      ((c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm)) :=
    wronskianSystemUnifConst_pos hL (half_pos hcW_ref) (half_pos hcD_ref) hMU_pos hMA_nn
  have hD₁_nn := rangeInvarTopUnifConst_nonneg hL hs hR₀_pos.le hB_nn M₁
  have hD₂_nn := rangeInvarTopUnifConst_nonneg hL hs hR₀_pos.le hB_nn M₂
  have hC_pos : 0 < √2 * wronskianSystemUnifConst L (c_W_ref / 2) (c_D_ref / 2)
        (c2ExtSobolevConst hs * (2 * B_norm) + 1)
        ((c2ExtSobolevConst hs * (2 * B_norm) + 1) * (√L + 3 * B_norm)) *
      (9 * (rangeInvarTopUnifConst L s R₀ B_norm hs M₁ +
        rangeInvarTopUnifConst L s R₀ B_norm hs M₂)) + 1 :=
    add_pos_of_nonneg_of_pos (mul_nonneg (mul_nonneg (Real.sqrt_nonneg 2) hWmax_pos.le)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 9) (add_nonneg hD₁_nn hD₂_nn))) zero_lt_one
  refine ⟨r_ref, hr_ref_pos, R₀, hR₀_pos, _, hC_pos, fun ξ₀ hξ₀ hLip₁ hLip₂ ↦ ?_⟩
  have hξ₀_1 : ‖ξ₀ - ξ_ref‖ ≤ 1 := hξ₀.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hξ₀_R : ‖ξ₀ - ξ_ref‖ ≤ R₀ := hξ₀.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hξ₀_W : ‖ξ₀ - ξ_ref‖ ≤ c_W_ref / (2 * (K_ref + 1)) :=
    hξ₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hξ₀_D : ‖ξ₀ - ξ_ref‖ ≤ c_D_ref / (2 * (K_ref + 1)) :=
    hξ₀.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hW_low : ∀ x ∈ Icc 0 L,
      c_W_ref / 2 ≤ |stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀)
        (stripState3Ell ξ₀) x| := fun x hx ↦
    abs_ge_half_of_sub_le hcW_ref hK_nn (norm_nonneg _) (hW_min x hx)
      (stripWronskianA_and_sumSq_sub_le hL hs hξ₀_1 le_rfl le_rfl x).1 hξ₀_W
  have hD_low : ∀ x ∈ Icc 0 L,
      c_D_ref / 2 ≤ FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U1 ξ₀)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀)
            (projIcc 0 L hL.le x))) ^ 2 +
        FractionalSobolev.c2Ext (stripRect L l_lo l_hi) (stripState3U2 ξ₀)
          (pt2 x (TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀)
            (projIcc 0 L hL.le x))) ^ 2 := fun x hx ↦
    ge_half_of_sub_le hcD_ref hK_nn (norm_nonneg _) (hD_min x hx)
      (stripWronskianA_and_sumSq_sub_le hL hs hξ₀_1 le_rfl le_rfl x).2 hξ₀_D
  have hξ₀_norm : ‖ξ₀‖ ≤ B_norm := by
    calc ‖ξ₀‖ = ‖ξ_ref + (ξ₀ - ξ_ref)‖ := by congr 1; abel
      _ ≤ ‖ξ_ref‖ + ‖ξ₀ - ξ_ref‖ := norm_add_le _ _
      _ ≤ B_norm := add_le_add le_rfl hξ₀
  have hℓ₀_diff : ‖stripState3Ell ξ₀ - stripState3Ell ξ_ref‖ ≤ R_star / 2 := by
    have hc := norm_stripState3_components_le (ξ₀ - ξ_ref)
    simp only [map_sub] at hc
    exact hc.2.2.1.trans hξ₀_R
  have hℓ₀_all : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ₀) ⟨x, hx⟩ ∈ Icc l_lo l_hi :=
    hR_star_in _ (by linarith [hℓ₀_diff, hR_star_pos])
  have hR₀_in : ∀ ℓ : IntervalH1 L, ‖ℓ - stripState3Ell ξ₀‖ ≤ R₀ → ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL ℓ ⟨x, hx⟩ ∈ Icc l_lo l_hi := fun ℓ hℓ ↦
    hR_star_in ℓ (by
      calc ‖ℓ - stripState3Ell ξ_ref‖
          = ‖(ℓ - stripState3Ell ξ₀) + (stripState3Ell ξ₀ - stripState3Ell ξ_ref)‖ := by
            congr 1; abel
        _ ≤ ‖ℓ - stripState3Ell ξ₀‖ + ‖stripState3Ell ξ₀ - stripState3Ell ξ_ref‖ :=
            norm_add_le _ _
        _ ≤ R_star := by dsimp only [R₀] at hℓ; linarith)
  exact rangeInvarMap3_diff_est_of_unif_bounds hL hl hs (half_pos hcW_ref) (half_pos hcD_ref)
    hR₀_pos hB_nn M₁ M₂ ξ₀ hξ₀_norm hW_low hD_low hℓ₀_all hR₀_in hLip₁ hLip₂

/-- Uniform joint `(F̃, P₀)` range invariance on `ball ξ_star ρ` with contraction constant `1 / 2`
for every `ξ_star` and `ξ₀` sufficiently close to a regular reference state `ξ_ref`. -/
theorem exists_isJointRangeInvariantOn_ftilOp_around {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ_ref : StripState3 L l_lo l_hi s)
    (hW_ref : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ_ref) (stripState3U2 ξ_ref)
        (stripState3Ell ξ_ref) x ≠ 0)
    (hℓ_ref : ∀ x (hx : x ∈ Icc 0 L),
      TauCeti.W1p.intervalRepresentativeL hL (stripState3Ell ξ_ref) ⟨x, hx⟩ ∈ Ioo l_lo l_hi)
    (M₁ M₂ : ℝ≥0) :
    ∃ ρ₀ > 0, ∀ (α₀ β₀ α_L β_L : ℝ) (f₁ g₁ f₂ g₂ : IntervalL2 L)
      (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi) (ξ_star ξ₀ : StripState3 L l_lo l_hi s)
      {ρ : ℝ}, 0 < ρ → ρ ≤ ρ₀ → ‖ξ_star - ξ_ref‖ < ρ / 4 → ‖ξ₀ - ξ_star‖ < ρ / 2 →
      LipschitzOnWith M₁
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi)
            (stripState3U1 ξ₀)) q e2Plane) p)
        (closure (stripRect L l_lo l_hi)) →
      LipschitzOnWith M₂
        (fun p : Plane2 ↦ fderiv ℝ (fun q ↦ fderiv ℝ
          (FractionalSobolev.c2Ext (stripRect L l_lo l_hi)
            (stripState3U2 ξ₀)) q e2Plane) p)
        (closure (stripRect L l_lo l_hi)) →
      ∃ hW_ne : ∀ x ∈ Icc 0 L,
          stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0,
        Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn
          (ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂)
          (ftilLinCLM hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ₀) (stripState3U2 ξ₀)
            (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀))
          (penaltyOp3 hL l_lo l_hi s) (rangeInvarMap3 hL hs ξ₀ hW_ne)
          (Metric.ball ξ_star ρ) ξ_star (1 / 2) := by
  obtain ⟨r_ref, hr_ref_pos, R₀, hR₀_pos, C, hC_pos, h_around⟩ :=
    rangeInvarMap3_diff_est_around hL hl hs ξ_ref hW_ref hℓ_ref M₁ M₂
  refine ⟨min r_ref (min (2 * R₀ / 3) (1 / (4 * C))),
    lt_min hr_ref_pos (lt_min (by positivity) (by positivity)),
    fun α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ_star ξ₀ ρ hρ_pos hρ_le hξ_star hξ₀
      hLip₁ hLip₂ ↦ ?_⟩
  have hρ_r : ρ ≤ r_ref := hρ_le.trans (min_le_left _ _)
  have hρ_R₀ : ρ ≤ 2 * R₀ / 3 := hρ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hρ_C : ρ ≤ 1 / (4 * C) := hρ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hξ₀_ref : ‖ξ₀ - ξ_ref‖ ≤ r_ref := by
    have htri : ‖ξ₀ - ξ_ref‖ ≤ ‖ξ₀ - ξ_star‖ + ‖ξ_star - ξ_ref‖ := by
      calc ‖ξ₀ - ξ_ref‖ = ‖(ξ₀ - ξ_star) + (ξ_star - ξ_ref)‖ := by congr 1; abel
        _ ≤ ‖ξ₀ - ξ_star‖ + ‖ξ_star - ξ_ref‖ := norm_add_le _ _
    linarith
  obtain ⟨hW_ne, hdiff⟩ := h_around ξ₀ hξ₀_ref hLip₁ hLip₂
  refine ⟨hW_ne, ?_⟩
  have hξs_dist : ‖ξ_star - ξ₀‖ < ρ / 2 := by simpa only [norm_sub_rev] using hξ₀
  have hξs_cb : ξ_star ∈ closedBall ξ₀ R₀ := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [hξs_dist, hρ_R₀]
  refine Optimization.RangeInvarianceNewton.IsJointRangeInvariantOn.of_basepoint
    (x₀ := ξ₀) (Metric.mem_ball_self hρ_pos)
    (fun ξ _ ↦ ftilOp_sub_eq_ftilLinCLM_rangeInvarMap3 hL hl hs α₀ β₀ α_L β_L
      f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ₀ hW_ne ξ)
    (fun ξ _ ↦ penaltyOp3_rangeInvarMap3 hL hs ξ₀ hW_ne ξ) fun ξ hξ ↦ ?_
  rw [Metric.mem_ball, dist_eq_norm] at hξ
  have hξ_dist : ‖ξ - ξ₀‖ ≤ 3 * ρ / 2 := by
    calc ‖ξ - ξ₀‖ = ‖(ξ - ξ_star) + (ξ_star - ξ₀)‖ := by congr 1; abel
      _ ≤ ‖ξ - ξ_star‖ + ‖ξ_star - ξ₀‖ := norm_add_le _ _
      _ ≤ ρ + ρ / 2 := add_le_add hξ.le hξs_dist.le
      _ = 3 * ρ / 2 := by ring
  have hξ_cb : ξ ∈ closedBall ξ₀ R₀ := by
    rw [mem_closedBall, dist_eq_norm]
    linarith [hξ_dist, hρ_R₀]
  have hsum_le : C * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ 1 / 2 := by
    have h1 : ‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖ ≤ 2 * ρ := by linarith [hξ_dist, hξs_dist]
    calc C * (‖ξ - ξ₀‖ + ‖ξ_star - ξ₀‖) ≤ C * (2 * ρ) := mul_le_mul_of_nonneg_left h1 hC_pos.le
      _ ≤ C * (2 * (1 / (4 * C))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hρ_C zero_le_two) hC_pos.le
      _ = 1 / 2 := by field_simp [hC_pos.ne']; norm_num
  exact (hdiff ξ hξ_cb ξ_star hξs_cb).trans
    (mul_le_mul_of_nonneg_right hsum_le (norm_nonneg _))

end Papers.arxiv_2309_13617
