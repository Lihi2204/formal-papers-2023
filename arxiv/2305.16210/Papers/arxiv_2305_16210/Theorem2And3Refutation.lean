module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Theorem1Refutation
public import Papers.arxiv_2305_16210.Theorem2
public import Papers.arxiv_2305_16210.Theorem3

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Refutation of Theorem 2 Sharpness and Corroboration of Theorem 3 Non-Sharpness

Formal disproofs under standard Lean axioms of the `"All estimates are sharp."` claim in
Theorem 2 (`L595`) across all ten Ma–Minda starlike subclasses at `(b, c) = (0, 1)` (where
`‖b‖ = 0 ≤ 1`, `‖c‖ = 1 ≤ 1`, `‖4 * b - 2 * c‖ = 2 ≤ 2`, and `InClassK2 0 1` is non-empty and
collapses to `z / (1 - z ^ 2)`), together with corroborating non-sharpness theorems for all ten
items of Theorem 3 at `(b, c) = (1 / 3, 1)` (where `‖b‖ = 1 / 3 ≤ 1`, `‖c‖ = 1 ≤ 1`,
`‖2 * c - 3 * b‖ = 1 ≤ 1`, and `InClassK3 (1 / 3) 1` collapses to `z / (1 - z)`).

## Main declarations

- Theorem 2 refutations at `(b, c) = (0, 1)` (`thm2Radius*_lt_starlikeRadius_zero_one` and
  `not_forall_thm2_*_sharp` for all ten subclasses `parabolicKernel`, `starlikeOrderKernel α` for
  `0 ≤ α < 1`, `lemniscateKernel`, `exponentialKernel`, `cardioidKernel`, `sineKernel`,
  `luneKernel`, `rationalStarKernel`, `nephroidKernel`, and `sigmoidKernel`).
- Theorem 3 non-sharpness at `(b, c) = (1 / 3, 1)`
  (`thm3Radius*_lt_starlikeRadius_one_third_one` for all ten subclasses).

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- Theorem 2 (`\label{theorem 2}`, `L515-596`, specifically `"All estimates are sharp."` at `L595`).
- Theorem 3 (`\label{theorem 3}`, `L878-953`) and Conclusion (`L1195`).
See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

private lemma root_lt_of_pos_neg {P : ℝ → ℝ} (hcont : Continuous P) (h0 : 0 < P 0)
    (h1 : P 1 < 0) {r : ℝ} (hr0 : 0 ≤ r) (hPr : P r < 0) :
    smallestRootInUnitInterval P < r := by
  have hle := smallestRootInUnitInterval_le_of_nonpos hcont.continuousOn h0 hr0 hPr.le
  have hz := smallestRootInUnitInterval_eq_zero_of_pos_neg hcont.continuousOn h0 h1
  exact lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hz; linarith

private lemma root_lt_of_neg_pos {P : ℝ → ℝ} (hcont : Continuous P) (h0 : P 0 < 0)
    (h1 : 0 < P 1) {r : ℝ} (hr0 : 0 ≤ r) (hPr : 0 < P r) :
    smallestRootInUnitInterval P < r := by
  have hle := smallestRootInUnitInterval_le_of_nonneg hcont.continuousOn h0 hr0 hPr.le
  have hz := smallestRootInUnitInterval_eq_zero hcont.continuousOn h0 h1
  exact lt_of_le_of_ne hle fun heq ↦ by rw [heq] at hz; linarith

/-! ### Theorem 2 refutations at `(b, c) = (0, 1)` (`m = 2, n = 2`) -/

section Theorem2Refutations

private lemma norm_cayley_sub_one_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    ‖(1 + z ^ 2) / (1 - z ^ 2) - 1‖ < 2 * r ^ 2 / (1 - r ^ 2) := by
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr1.le hz
  have h1z2 : 1 - z ^ 2 ≠ 0 := one_sub_sq_ne_zero hz1
  have hdiff : (1 + z ^ 2) / (1 - z ^ 2) - 1 = 2 * z ^ 2 / (1 - z ^ 2) := by
    field_simp [h1z2]; ring
  have hsq : ‖z‖ ^ 2 < r ^ 2 := sq_lt_sq' (by linarith [norm_nonneg z]) hzr
  have hlow : 1 - r ^ 2 < ‖1 - z ^ 2‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) (z ^ 2)
    rw [norm_one, norm_pow] at hsub
    linarith
  have h1r2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have hnum : ‖2 * z ^ 2‖ < 2 * r ^ 2 := by
    rw [norm_mul, norm_pow, Complex.norm_ofNat]
    linarith
  rw [hdiff, norm_div]
  calc ‖2 * z ^ 2‖ / ‖1 - z ^ 2‖
      < 2 * r ^ 2 / ‖1 - z ^ 2‖ := div_lt_div_of_pos_right hnum (h1r2_pos.trans hlow)
    _ < 2 * r ^ 2 / (1 - r ^ 2) := div_lt_div_of_pos_left (by positivity) h1r2_pos hlow

private lemma le_starlikeRadius_k2_zero_one_of_mapsTo {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hmap : ∀ z ∈ Metric.ball (0 : ℂ) r, (1 + z ^ 2) / (1 - z ^ 2) ∈ φ '' Metric.ball 0 1) :
    r ≤ starlikeRadius φ {f | InClassK2 0 1 f} := by
  refine le_starlikeRadius_of_forall hr0 hr1 fun f hf ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo hφ_diff hφ_inj hφ0).mpr
    ⟨hr0, hr1, hf.isNormalizedAnalytic,
     fun z hz ↦ hf.dslope_ne_zero (ball_subset_ball hr1 hz), fun z hz ↦ ?_⟩
  rw [inClassK2_zero_one_logDerivNormalized_eq hf (ball_subset_ball hr1 hz)]
  exact hmap z hz

private lemma thm2_zero_one_quarter_lt {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    (hdisc : ∀ w : ℂ, ‖w - ((1 : ℝ) : ℂ)‖ < 2 / 15 → w ∈ φ '' Metric.ball 0 1) :
    (1 / 4 : ℝ) ≤ starlikeRadius φ {f | InClassK2 0 1 f} :=
  le_starlikeRadius_k2_zero_one_of_mapsTo hφ_diff hφ_inj hφ0 (by norm_num) (by norm_num)
    fun z hz ↦ hdisc _ <| by
      have hb := norm_cayley_sub_one_lt (r := 1 / 4) (by norm_num) (by norm_num) hz
      rw [show 2 * (1 / 4 : ℝ) ^ 2 / (1 - (1 / 4) ^ 2) = 2 / 15 by norm_num] at hb
      simpa [ofReal_one] using hb

/-- **Theorem 2(i) refutation (`b = 0, c = 1`):** `thm2RadiusParabolic 2 2` is strictly smaller
than the `S*_P` radius of `InClassK2 0 1`. -/
theorem thm2RadiusParabolic_lt_starlikeRadius_zero_one :
    thm2RadiusParabolic ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius parabolicKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusParabolic_def]
  have hlt : smallestRootInUnitInterval (thm2PolyParabolic 2 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [funext (thm2PolyParabolic_apply 2 2)]; fun_prop)
      (by rw [thm2PolyParabolic_apply]; norm_num) (by rw [thm2PolyParabolic_apply]; norm_num)
      (by norm_num) (by rw [thm2PolyParabolic_apply]; norm_num)
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_parabolicKernel
    injOn_parabolicKernel parabolicKernel_zero fun w hw ↦ ?_)
  exact mem_image_parabolicKernel_of_norm_sub_lt (by norm_num) (by norm_num) (by norm_num) hw

/-- **Theorem 2(ii) refutation (`b = 0, c = 1`, all `α ∈ [0, 1)`):**
`thm2RadiusStarlikeOrder α 2 2` is strictly smaller than the `S*(α)` radius of `InClassK2 0 1`. -/
theorem thm2RadiusStarlikeOrder_lt_starlikeRadius_zero_one {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    thm2RadiusStarlikeOrder α ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius (starlikeOrderKernel α) {f | InClassK2 0 1 f} := by
  have hm' : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn' : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm', hn']
  let r₀ : ℝ := thm2RadiusStarlikeOrder α 2 2
  have hm := thm2RadiusStarlikeOrder_mem_Ioo hα0 hα1 (by norm_num : (0 : ℝ) ≤ 2)
    (by norm_num : (0 : ℝ) ≤ 2)
  have hr₀_pos : 0 < r₀ := hm.1
  have hpoly : thm2PolyStarlikeOrder α 2 2 r₀ = 0 :=
    thm2RadiusStarlikeOrder_eq_zero hα0 hα1 (by norm_num) (by norm_num)
  have h1r04 : 0 < 1 - r₀ ^ 4 := by
    have : r₀ ^ 4 < 1 := pow_lt_one₀ hm.1.le hm.2 (by norm_num)
    linarith
  have h1pr0 : 0 < 1 + r₀ := by linarith
  have hid :
      (1 + r₀) ^ 4 * (1 - r₀ ^ 4) * ((1 + r₀ ^ 4) / (1 - r₀ ^ 4) - α - thm2R 2 2 r₀) =
        thm2PolyStarlikeOrder α 2 2 r₀ := by
    rw [thm2R_apply, thm2PolyStarlikeOrder_apply,
      show (1 + 2 * r₀ + r₀ ^ 2) * (1 + 2 * r₀ + r₀ ^ 2) = (1 + r₀) ^ 4 by ring]
    field_simp [h1pr0.ne', h1r04.ne']
    ring
  have hgap_eq : (1 + r₀ ^ 4) / (1 - r₀ ^ 4) - α = thm2R 2 2 r₀ := by
    have h0 := (mul_eq_zero.mp (by rw [hid, hpoly])).resolve_left
      (mul_ne_zero (pow_ne_zero 4 h1pr0.ne') h1r04.ne')
    linarith
  have hthm2R_gt : 2 * r₀ ^ 2 / (1 - r₀ ^ 4) < thm2R 2 2 r₀ := by
    have hden : 0 < (1 + r₀) ^ 4 * (1 - r₀ ^ 4) := mul_pos (pow_pos h1pr0 4) h1r04
    have hsub : thm2R 2 2 r₀ - 2 * r₀ ^ 2 / (1 - r₀ ^ 4) =
        (4 * r₀ + 16 * r₀ ^ 2 + 28 * r₀ ^ 3 + 32 * r₀ ^ 4 + 28 * r₀ ^ 5 + 16 * r₀ ^ 6 +
          4 * r₀ ^ 7) / ((1 + r₀) ^ 4 * (1 - r₀ ^ 4)) := by
      rw [thm2R_apply,
        show (1 + 2 * r₀ + r₀ ^ 2) * (1 + 2 * r₀ + r₀ ^ 2) = (1 + r₀) ^ 4 by ring]
      field_simp [h1pr0.ne', h1r04.ne']
      ring
    have hnum_pos : 0 < 4 * r₀ + 16 * r₀ ^ 2 + 28 * r₀ ^ 3 + 32 * r₀ ^ 4 + 28 * r₀ ^ 5 +
        16 * r₀ ^ 6 + 4 * r₀ ^ 7 := by positivity
    linarith [div_pos hnum_pos hden]
  have h1mr02 : 0 < 1 - r₀ ^ 2 := by nlinarith
  have h1pr02 : 0 < 1 + r₀ ^ 2 := by positivity
  have hα_lt : α < (1 - r₀ ^ 2) / (1 + r₀ ^ 2) := by
    have hid2 :
        (1 + r₀ ^ 4) / (1 - r₀ ^ 4) - 2 * r₀ ^ 2 / (1 - r₀ ^ 4) = (1 - r₀ ^ 2) / (1 + r₀ ^ 2) := by
      rw [show 1 - r₀ ^ 4 = (1 - r₀ ^ 2) * (1 + r₀ ^ 2) by ring]
      field_simp [h1mr02.ne', h1pr02.ne']
      ring
    linarith
  have h1pα : 0 < 1 + α := by linarith
  have hr0_sq_lt : r₀ ^ 2 < (1 - α) / (1 + α) := by
    rw [lt_div_iff₀ h1pα]
    have h1 := (lt_div_iff₀ h1pr02).mp hα_lt
    linarith
  let bnd : ℝ := Real.sqrt ((1 - α) / (1 + α))
  have hbnd_sq : bnd ^ 2 = (1 - α) / (1 + α) := Real.sq_sqrt (div_nonneg (by linarith) h1pα.le)
  have hbnd_pos : 0 < bnd := Real.sqrt_pos.mpr (div_pos (by linarith) h1pα)
  have hbnd_le : bnd ≤ 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one h1pα).mpr (by linarith))
  have hr0_lt_bnd : r₀ < bnd :=
    lt_of_pow_lt_pow_left₀ 2 hbnd_pos.le (hbnd_sq ▸ hr0_sq_lt)
  let r₁ : ℝ := (r₀ + bnd) / 2
  have hr1_gt : r₀ < r₁ := by dsimp [r₁]; linarith
  have hr1_lt : r₁ < bnd := by dsimp [r₁]; linarith
  have hr1_pos : 0 < r₁ := hr₀_pos.trans hr1_gt
  have hr1_le : r₁ ≤ 1 := hr1_lt.le.trans hbnd_le
  refine hr1_gt.trans_le (le_starlikeRadius_k2_zero_one_of_mapsTo
    (differentiableOn_starlikeOrderKernel α) (injOn_starlikeOrderKernel hα1)
    (starlikeOrderKernel_zero α) hr1_pos hr1_le fun z hz ↦ ?_)
  rw [image_starlikeOrderKernel_ball hα1, Set.mem_ofPred_eq]
  have hzr : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
  have hz1 : z ∈ Metric.ball (0 : ℂ) 1 := ball_subset_ball hr1_le hz
  have hz_sq_lt : ‖z‖ ^ 2 < (1 - α) / (1 + α) := by
    rw [← hbnd_sq]
    exact sq_lt_sq' (by linarith [norm_nonneg z]) (hzr.trans hr1_lt)
  have hα_pt : α < (1 - ‖z‖ ^ 2) / (1 + ‖z‖ ^ 2) := by
    rw [lt_div_iff₀ (by positivity)]
    have h1 := (lt_div_iff₀ h1pα).mp hz_sq_lt
    linarith
  exact hα_pt.trans_le (cayley_re_ge_one_sub_sq_div hz1)

/-- **Theorem 2(iii) refutation (`b = 0, c = 1`):** `thm2RadiusLemniscate 2 2` is strictly
smaller than the `S*_L` radius of `InClassK2 0 1`. -/
theorem thm2RadiusLemniscate_lt_starlikeRadius_zero_one :
    thm2RadiusLemniscate ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius lemniscateKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusLemniscate_def]
  have hs1 := Real.one_lt_sqrt_two
  have hs2 := Real.sqrt_two_lt_three_halves
  have hlt : smallestRootInUnitInterval (thm2PolyLemniscate 2 2) < 1 / 4 :=
    root_lt_of_neg_pos (by rw [funext (thm2PolyLemniscate_apply 2 2)]; fun_prop)
      (by rw [thm2PolyLemniscate_apply]; ring_nf; linarith)
      (by rw [thm2PolyLemniscate_apply]; ring_nf; norm_num) (by norm_num)
      (by rw [thm2PolyLemniscate_apply]; linarith)
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_lemniscateKernel
    injOn_lemniscateKernel lemniscateKernel_zero fun w hw ↦ ?_)
  exact mem_image_lemniscateKernel_of_norm_sub_lt le_rfl
    (by linarith [seventeen_div_fifteen_lt_sqrt_two]) hw

/-- **Theorem 2(iv) refutation (`b = 0, c = 1`):** `thm2RadiusExponential 2 2` is strictly
smaller than the `S*_e` radius of `InClassK2 0 1`. -/
theorem thm2RadiusExponential_lt_starlikeRadius_zero_one :
    thm2RadiusExponential ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius exponentialKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusExponential_def]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hlt : smallestRootInUnitInterval (thm2PolyExponential 2 2) < 1 / 4 :=
    root_lt_of_neg_pos (by rw [funext (thm2PolyExponential_apply 2 2)]; fun_prop)
      (by rw [thm2PolyExponential_apply]; ring_nf; linarith)
      (by rw [thm2PolyExponential_apply]; ring_nf; linarith) (by norm_num)
      (by rw [thm2PolyExponential_apply]; linarith [Real.exp_one_gt_d9])
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_exponentialKernel
    injOn_exponentialKernel exponentialKernel_zero fun w hw ↦ ?_)
  exact mem_image_exponentialKernel_of_norm_sub_lt
    (lt_trans Real.exp_neg_one_lt_half (by norm_num))
    (by linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9])
    (by linarith [Real.exp_neg_one_lt_half]) hw

/-- **Theorem 2(v) refutation (`b = 0, c = 1`):** `thm2RadiusCardioid 2 2` is strictly smaller
than the `S*_c` radius of `InClassK2 0 1`. -/
theorem thm2RadiusCardioid_lt_starlikeRadius_zero_one :
    thm2RadiusCardioid ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius cardioidKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusCardioid_def]
  have hlt : smallestRootInUnitInterval (thm2PolyCardioid 2 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [funext (thm2PolyCardioid_apply 2 2)]; fun_prop)
      (by rw [thm2PolyCardioid_apply]; norm_num) (by rw [thm2PolyCardioid_apply]; norm_num)
      (by norm_num) (by rw [thm2PolyCardioid_apply]; norm_num)
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_cardioidKernel
    injOn_cardioidKernel cardioidKernel_zero fun w hw ↦ ?_)
  exact mem_image_cardioidKernel_of_norm_sub_lt (by norm_num) (by norm_num) hw

/-- **Theorem 2(vi) refutation (`b = 0, c = 1`):** `thm2RadiusSine 2 2` is strictly smaller than
the `S*_{sin}` radius of `InClassK2 0 1`. -/
theorem thm2RadiusSine_lt_starlikeRadius_zero_one :
    thm2RadiusSine ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius sineKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusSine_def]
  have hlt : smallestRootInUnitInterval (thm2PolySine 2 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [funext (thm2PolySine_apply 2 2)]; fun_prop)
      (by rw [thm2PolySine_apply]; ring_nf; linarith [five_sixths_lt_sin_one])
      (by rw [thm2PolySine_apply]; ring_nf; linarith [Real.sin_le_one 1]) (by norm_num)
      (by rw [thm2PolySine_apply]; linarith [Real.sin_le_one 1])
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_sineKernel injOn_sineKernel
    sineKernel_zero fun w hw ↦ ?_)
  exact mem_image_sineKernel_of_norm_sub_lt (by simp; linarith [five_sixths_lt_sin_one]) hw

/-- **Theorem 2(vii) refutation (`b = 0, c = 1`):** `thm2RadiusLune 2 2` (even with the repaired
lune polynomial) is strictly smaller than the `S*_{\leftmoon}` radius of `InClassK2 0 1`. -/
theorem thm2RadiusLune_lt_starlikeRadius_zero_one :
    thm2RadiusLune ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius luneKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusLune_def]
  have hs1 := Real.one_lt_sqrt_two
  have hs2 := Real.sqrt_two_lt_three_halves
  have hlt : smallestRootInUnitInterval (thm2PolyLune 2 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [funext (thm2PolyLune_apply 2 2)]; fun_prop)
      (by rw [thm2PolyLune_apply]; ring_nf; linarith)
      (by rw [thm2PolyLune_apply]; ring_nf; norm_num) (by norm_num)
      (by rw [thm2PolyLune_apply]; linarith)
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_luneKernel injOn_luneKernel
    luneKernel_zero fun w hw ↦ ?_)
  exact mem_image_luneKernel_of_norm_sub_lt le_rfl hs1.le (by linarith) hw

/-- **Theorem 2(viii) refutation (`b = 0, c = 1`):** `thm2RadiusRational 2 2` is strictly smaller
than the `S*_R` radius of `InClassK2 0 1`. -/
theorem thm2RadiusRational_lt_starlikeRadius_zero_one :
    thm2RadiusRational ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius rationalStarKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusRational_def]
  have hs1 := Real.one_lt_sqrt_two
  have hs2 := Real.sqrt_two_lt_three_halves
  have hs_ub : Real.sqrt 2 < 43 / 30 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 43 / 30)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : smallestRootInUnitInterval (thm2PolyRational 2 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [funext (thm2PolyRational_apply 2 2)]; fun_prop)
      (by rw [thm2PolyRational_apply]; ring_nf; linarith)
      (by rw [thm2PolyRational_apply]; ring_nf; norm_num) (by norm_num)
      (by rw [thm2PolyRational_apply]; linarith)
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_rationalStarKernel
    injOn_rationalStarKernel rationalStarKernel_zero fun w hw ↦ ?_)
  exact mem_image_rationalStarKernel_of_norm_sub_lt (by linarith) (by linarith) hw

/-- **Theorem 2(ix) refutation (`b = 0, c = 1`):** `thm2RadiusNephroid 2 2` is strictly smaller
than the `S*_{N_e}` radius of `InClassK2 0 1`. -/
theorem thm2RadiusNephroid_lt_starlikeRadius_zero_one :
    thm2RadiusNephroid ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius nephroidKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusNephroid_def]
  have hlt : smallestRootInUnitInterval (thm2PolyNephroid 2 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [funext (thm2PolyNephroid_apply 2 2)]; fun_prop)
      (by rw [thm2PolyNephroid_apply]; norm_num) (by rw [thm2PolyNephroid_apply]; norm_num)
      (by norm_num) (by rw [thm2PolyNephroid_apply]; norm_num)
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_nephroidKernel
    injOn_nephroidKernel nephroidKernel_zero fun w hw ↦ ?_)
  exact mem_image_nephroidKernel_of_norm_sub_lt le_rfl (by norm_num) hw

/-- **Theorem 2(x) refutation (`b = 0, c = 1`):** `thm2RadiusSigmoid 2 2` is strictly smaller
than the `S*_{SG}` radius of `InClassK2 0 1`. -/
theorem thm2RadiusSigmoid_lt_starlikeRadius_zero_one :
    thm2RadiusSigmoid ‖4 * (0 : ℂ) - 2 * 1‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius sigmoidKernel {f | InClassK2 0 1 f} := by
  have hm : ‖4 * (0 : ℂ) - 2 * 1‖ = 2 := by norm_num
  have hn : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hm, hn, thm2RadiusSigmoid_def]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hlt : smallestRootInUnitInterval (thm2PolySigmoid 2 2) < 1 / 4 :=
    root_lt_of_neg_pos (by rw [funext (thm2PolySigmoid_apply 2 2)]; fun_prop)
      (by rw [thm2PolySigmoid_apply]; ring_nf; linarith)
      (by rw [thm2PolySigmoid_apply]; ring_nf; linarith) (by norm_num)
      (by rw [thm2PolySigmoid_apply]; linarith [Real.exp_one_gt_d9])
  refine hlt.trans_le (thm2_zero_one_quarter_lt differentiableOn_sigmoidKernel
    injOn_sigmoidKernel sigmoidKernel_zero fun w hw ↦ ?_)
  exact mem_image_sigmoidKernel_of_norm_sub_lt le_rfl
    (by linarith [seventeen_div_fifteen_lt_two_mul_exp_div])
    (by linarith [seventeen_div_fifteen_lt_two_mul_exp_div]) hw

/-- Negation of universal sharpness for Theorem 2(i) (`parabolicKernel`). -/
theorem not_forall_thm2_parabolic_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius parabolicKernel {f | InClassK2 b c f} =
        thm2RadiusParabolic ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusParabolic_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(ii) (`starlikeOrderKernel α`, `0 ≤ α < 1`). -/
theorem not_forall_thm2_starlikeOrder_sharp {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius (starlikeOrderKernel α) {f | InClassK2 b c f} =
        thm2RadiusStarlikeOrder α ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ (thm2RadiusStarlikeOrder_lt_starlikeRadius_zero_one hα0 hα1).ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(iii) (`lemniscateKernel`). -/
theorem not_forall_thm2_lemniscate_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius lemniscateKernel {f | InClassK2 b c f} =
        thm2RadiusLemniscate ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusLemniscate_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(iv) (`exponentialKernel`). -/
theorem not_forall_thm2_exponential_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius exponentialKernel {f | InClassK2 b c f} =
        thm2RadiusExponential ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusExponential_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(v) (`cardioidKernel`). -/
theorem not_forall_thm2_cardioid_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius cardioidKernel {f | InClassK2 b c f} =
        thm2RadiusCardioid ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusCardioid_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(vi) (`sineKernel`). -/
theorem not_forall_thm2_sine_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius sineKernel {f | InClassK2 b c f} =
        thm2RadiusSine ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusSine_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(vii) (`luneKernel`). -/
theorem not_forall_thm2_lune_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius luneKernel {f | InClassK2 b c f} =
        thm2RadiusLune ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusLune_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(viii) (`rationalStarKernel`). -/
theorem not_forall_thm2_rational_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius rationalStarKernel {f | InClassK2 b c f} =
        thm2RadiusRational ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusRational_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(ix) (`nephroidKernel`). -/
theorem not_forall_thm2_nephroid_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius nephroidKernel {f | InClassK2 b c f} =
        thm2RadiusNephroid ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusNephroid_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

/-- Negation of universal sharpness for Theorem 2(x) (`sigmoidKernel`). -/
theorem not_forall_thm2_sigmoid_sharp :
    ¬ ∀ b c : ℂ, ‖b‖ ≤ 1 → ‖c‖ ≤ 1 → ‖4 * b - 2 * c‖ ≤ 2 →
      starlikeRadius sigmoidKernel {f | InClassK2 b c f} =
        thm2RadiusSigmoid ‖4 * b - 2 * c‖ ‖2 * c‖ :=
  fun h ↦ thm2RadiusSigmoid_lt_starlikeRadius_zero_one.ne'
    (h 0 1 (by norm_num) (by norm_num) (by norm_num))

end Theorem2Refutations

/-! ### Theorem 3 non-sharpness corroboration at `(b, c) = (1 / 3, 1)` (`u = 1, v = 2`) -/

section Theorem3NonSharpness

private lemma norm_one_div_one_sub_sub_one_lt {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) r) :
    ‖1 / (1 - z) - 1‖ < r / (1 - r) := by
  have hzr : ‖z‖ < r := mem_ball_zero_iff.mp hz
  have hz1 : ‖z‖ < 1 := hzr.trans hr1
  have h1mz : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz1).ne_zero
  have hdiff : 1 / (1 - z) - 1 = z / (1 - z) := by field_simp [h1mz]; ring
  have hlow : 1 - r < ‖1 - z‖ := by
    have hsub := norm_sub_norm_le (1 : ℂ) z
    rw [norm_one] at hsub
    linarith
  have h1r_pos : 0 < 1 - r := by linarith
  rw [hdiff, norm_div]
  calc ‖z‖ / ‖1 - z‖
      < r / ‖1 - z‖ := div_lt_div_of_pos_right hzr (h1r_pos.trans hlow)
    _ < r / (1 - r) := div_lt_div_of_pos_left hr0 h1r_pos hlow

private lemma le_starlikeRadius_k3_one_third_one_of_mapsTo {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hmap : ∀ z ∈ Metric.ball (0 : ℂ) r, 1 / (1 - z) ∈ φ '' Metric.ball 0 1) :
    r ≤ starlikeRadius φ {f | InClassK3 (1 / 3) 1 f} := by
  refine le_starlikeRadius_of_forall hr0 hr1 fun f hf ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo hφ_diff hφ_inj hφ0).mpr
    ⟨hr0, hr1, hf.isNormalizedAnalytic,
     fun z hz ↦ hf.dslope_ne_zero (ball_subset_ball hr1 hz), fun z hz ↦ ?_⟩
  rw [inClassK3_one_third_one_logDerivNormalized_eq hf (ball_subset_ball hr1 hz)]
  exact hmap z hz

private lemma thm3_one_third_one_disc_le {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1) {r R : ℝ}
    (hr0 : 0 < r) (hr1 : r < 1) (hR : r / (1 - r) ≤ R)
    (hdisc : ∀ w : ℂ, ‖w - ((1 : ℝ) : ℂ)‖ < R → w ∈ φ '' Metric.ball 0 1) :
    r ≤ starlikeRadius φ {f | InClassK3 (1 / 3) 1 f} :=
  le_starlikeRadius_k3_one_third_one_of_mapsTo hφ_diff hφ_inj hφ0 hr0 hr1.le fun z hz ↦
    hdisc _ <| by
      rw [ofReal_one]
      exact (norm_one_div_one_sub_sub_one_lt hr0 hr1 hz).trans_le hR

/-- **Theorem 3(i) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusParabolic 1 2` is strictly
smaller than the `S*_P` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusParabolic_lt_starlikeRadius_one_third_one :
    thm3RadiusParabolic ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius parabolicKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusParabolic_def]
  have hlt : smallestRootInUnitInterval (thm3PolyParabolic 1 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [thm3PolyParabolic_def]; fun_prop)
      (by rw [thm3PolyParabolic_def]; norm_num) (by rw [thm3PolyParabolic_def]; norm_num)
      (by norm_num) (by rw [thm3PolyParabolic_def]; norm_num)
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_parabolicKernel
    injOn_parabolicKernel parabolicKernel_zero (r := 1 / 4) (R := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) fun w hw ↦ ?_)
  exact mem_image_parabolicKernel_of_norm_sub_lt (by norm_num) (by norm_num) (by norm_num) hw

/-- **Theorem 3(ii) non-sharpness (`b = 1 / 3, c = 1`, all `α ∈ [0, 1)`):**
`thm3RadiusStarlikeOrder α 1 2` is strictly smaller than the `S*(α)` radius of
`InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusStarlikeOrder_lt_starlikeRadius_one_third_one {α : ℝ} (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    thm3RadiusStarlikeOrder α ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius (starlikeOrderKernel α) {f | InClassK3 (1 / 3) 1 f} := by
  have hu' : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv' : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu', hv']
  let r₀ : ℝ := thm3RadiusStarlikeOrder α 1 2
  have hm := thm3RadiusStarlikeOrder_mem_Ioo hα0 hα1 (by norm_num : (0 : ℝ) ≤ 1)
    (by norm_num : (0 : ℝ) ≤ 2)
  have hr₀_pos : 0 < r₀ := hm.1
  have hpoly : thm3PolyStarlikeOrder α 1 2 r₀ = 0 :=
    thm3RadiusStarlikeOrder_eq_zero hα0 hα1 (by norm_num) (by norm_num)
  have h1pr0 : 0 < 1 + r₀ := by linarith
  have h1r04 : 0 < 1 - r₀ ^ 4 := by
    have : r₀ ^ 4 < 1 := pow_lt_one₀ hm.1.le hm.2 (by norm_num)
    linarith
  have hden2 : 0 < 1 + r₀ ^ 2 + 2 * r₀ := by positivity
  have hden_pos : 0 < (1 + r₀) * (1 + r₀ ^ 2 + 2 * r₀) * (1 - r₀ ^ 4) :=
    mul_pos (mul_pos h1pr0 hden2) h1r04
  have hid :
      (1 + r₀ ^ 4) / (1 - r₀ ^ 4) - 1 / (1 + r₀) =
        (r₀ - r₀ ^ 2 + r₀ ^ 3 + r₀ ^ 4) / (1 - r₀ ^ 4) := by
    rw [div_sub_div _ _ h1r04.ne' h1pr0.ne',
      show 1 - r₀ ^ 4 = (1 + r₀) * (1 - r₀ + r₀ ^ 2 - r₀ ^ 3) by ring]
    field_simp [h1pr0.ne', h1r04.ne']
    ring
  have hgap :
      (1 + r₀) * (1 + r₀ ^ 2 + 2 * r₀) * (1 - r₀ ^ 4) * (1 / (1 + r₀) - α) =
        thm3PolyStarlikeOrder α 1 2 r₀ + (2 * r₀ + 10 * r₀ ^ 2 + 20 * r₀ ^ 3 + 20 * r₀ ^ 4 +
          10 * r₀ ^ 5 + 2 * r₀ ^ 6) := by
    rw [thm3PolyStarlikeOrder_def]
    field_simp [h1pr0.ne']
    ring
  have hdiff_pos : 0 < 1 / (1 + r₀) - α := by
    have hpos_rhs : 0 < 2 * r₀ + 10 * r₀ ^ 2 + 20 * r₀ ^ 3 + 20 * r₀ ^ 4 +
        10 * r₀ ^ 5 + 2 * r₀ ^ 6 := by positivity
    nlinarith
  have hα_prod : α * (1 + r₀) < 1 := by
    have h1 : α < 1 / (1 + r₀) := sub_pos.mp hdiff_pos
    exact (lt_div_iff₀ h1pr0).mp h1
  let δ : ℝ := (1 - α * (1 + r₀)) / 2
  have hδ_pos : 0 < δ := by dsimp [δ]; linarith
  let r₁ : ℝ := min ((r₀ + 1) / 2) (r₀ + δ)
  have hr1_gt : r₀ < r₁ := lt_min (by linarith [hm.2]) (by linarith)
  have hr1_lt : r₁ < 1 := (min_le_left _ _).trans_lt (by linarith [hm.2])
  have hr1_pos : 0 < r₁ := hr₀_pos.trans hr1_gt
  have hα_r1 : α * (1 + r₁) < 1 := by
    have hr1_le : r₁ ≤ r₀ + δ := min_le_right _ _
    have h1 : α * (1 + r₁) ≤ α * (1 + r₀) + α * δ := by
      nlinarith
    have h2 : α * δ < δ := by nlinarith
    have h3 : α * (1 + r₀) + δ = (1 + α * (1 + r₀)) / 2 := by dsimp [δ]; ring
    linarith
  refine hr1_gt.trans_le (le_starlikeRadius_k3_one_third_one_of_mapsTo
    (differentiableOn_starlikeOrderKernel α) (injOn_starlikeOrderKernel hα1)
    (starlikeOrderKernel_zero α) hr1_pos hr1_lt.le fun z hz ↦ ?_)
  rw [image_starlikeOrderKernel_ball hα1, Set.mem_ofPred_eq]
  have hzr : ‖z‖ < r₁ := mem_ball_zero_iff.mp hz
  have hz1 : ‖z‖ < 1 := hzr.trans hr1_lt
  have h1mz : 1 - z ≠ 0 := (isUnit_one_sub_of_norm_lt_one hz1).ne_zero
  have hre : 1 / (1 + ‖z‖) ≤ (1 / (1 - z)).re := by
    have hzn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by rw [Complex.sq_norm, normSq_apply]; ring
    have hnorm_sq : ‖1 - z‖ ^ 2 = 1 - 2 * z.re + ‖z‖ ^ 2 := by
      rw [Complex.sq_norm, normSq_apply, hzn]
      simp only [sub_re, one_re, sub_im, one_im, zero_sub]
      ring
    have hre_id : (1 / (1 - z)).re = (1 - z.re) / ‖1 - z‖ ^ 2 := by
      rw [one_div, inv_re, Complex.sq_norm]
      simp only [sub_re, one_re]
    have hpos_sq : 0 < ‖1 - z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h1mz)
    have h1 : 0 ≤ 1 - ‖z‖ := by linarith
    have h2 : 0 ≤ ‖z‖ + z.re := by linarith [(abs_le.mp (Complex.abs_re_le_norm z)).1]
    have hid' : (1 - z.re) * (1 + ‖z‖) - 1 * (1 - 2 * z.re + ‖z‖ ^ 2) =
        (1 - ‖z‖) * (‖z‖ + z.re) := by ring
    rw [hre_id, div_le_div_iff₀ (by positivity) hpos_sq, hnorm_sq]
    nlinarith [mul_nonneg h1 h2]
  have hα_lt : α < 1 / (1 + ‖z‖) := by
    rw [lt_div_iff₀ (by positivity)]
    have : α * (1 + ‖z‖) ≤ α * (1 + r₁) := by nlinarith
    linarith
  exact hα_lt.trans_le hre

/-- **Theorem 3(iii) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusLemniscate 1 2` is strictly
smaller than the `S*_L` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusLemniscate_lt_starlikeRadius_one_third_one :
    thm3RadiusLemniscate ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius lemniscateKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusLemniscate_def]
  have hs1 := Real.one_lt_sqrt_two
  have hs2 := Real.sqrt_two_lt_three_halves
  have hs43 : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hlt : smallestRootInUnitInterval (thm3PolyLemniscate 1 2) < 1 / 4 :=
    root_lt_of_neg_pos (by rw [thm3PolyLemniscate_def]; fun_prop)
      (by rw [thm3PolyLemniscate_def]; ring_nf; linarith)
      (by rw [thm3PolyLemniscate_def]; ring_nf; norm_num) (by norm_num)
      (by rw [thm3PolyLemniscate_def]; linarith)
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_lemniscateKernel
    injOn_lemniscateKernel lemniscateKernel_zero (r := 1 / 4) (R := 1 / 3) (by norm_num)
    (by norm_num) (by norm_num) fun w hw ↦ ?_)
  exact mem_image_lemniscateKernel_of_norm_sub_lt le_rfl (by linarith) hw

/-- **Theorem 3(iv) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusExponential 1 2` is strictly
smaller than the `S*_e` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusExponential_lt_starlikeRadius_one_third_one :
    thm3RadiusExponential ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius exponentialKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusExponential_def]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hlt : smallestRootInUnitInterval (thm3PolyExponential 1 2) < 1 / 4 :=
    root_lt_of_neg_pos (by rw [thm3PolyExponential_def]; fun_prop)
      (by rw [thm3PolyExponential_def]; ring_nf; linarith)
      (by rw [thm3PolyExponential_def]; ring_nf; linarith) (by norm_num)
      (by rw [thm3PolyExponential_def]; dsimp only; ring_nf; linarith [Real.exp_one_lt_d9])
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_exponentialKernel
    injOn_exponentialKernel exponentialKernel_zero (r := 1 / 4) (R := 1 / 3) (by norm_num)
    (by norm_num) (by norm_num) fun w hw ↦ ?_)
  exact mem_image_exponentialKernel_of_norm_sub_lt
    (lt_trans Real.exp_neg_one_lt_half (by norm_num))
    (by linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9])
    (by linarith [Real.exp_neg_one_lt_half]) hw

/-- **Theorem 3(v) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusCardioid 1 2` is strictly
smaller than the `S*_c` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusCardioid_lt_starlikeRadius_one_third_one :
    thm3RadiusCardioid ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius cardioidKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusCardioid_def]
  have hlt : smallestRootInUnitInterval (thm3PolyCardioid 1 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [thm3PolyCardioid_def]; fun_prop)
      (by rw [thm3PolyCardioid_def]; norm_num) (by rw [thm3PolyCardioid_def]; norm_num)
      (by norm_num) (by rw [thm3PolyCardioid_def]; norm_num)
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_cardioidKernel
    injOn_cardioidKernel cardioidKernel_zero (r := 1 / 4) (R := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) fun w hw ↦ ?_)
  exact mem_image_cardioidKernel_of_norm_sub_lt (by norm_num) (by norm_num) hw

/-- **Theorem 3(vi) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusSine 1 2` is strictly smaller
than the `S*_{sin}` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusSine_lt_starlikeRadius_one_third_one :
    thm3RadiusSine ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius sineKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusSine_def]
  have hlt : smallestRootInUnitInterval (thm3PolySine 1 2) < 1 / 3 :=
    root_lt_of_pos_neg (by rw [thm3PolySine_def]; fun_prop)
      (by rw [thm3PolySine_def]; ring_nf; linarith [five_sixths_lt_sin_one])
      (by rw [thm3PolySine_def]; ring_nf; linarith [Real.sin_le_one 1]) (by norm_num)
      (by rw [thm3PolySine_def]; linarith [Real.sin_le_one 1])
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_sineKernel injOn_sineKernel
    sineKernel_zero (r := 1 / 3) (R := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    fun w hw ↦ ?_)
  exact mem_image_sineKernel_of_norm_sub_lt (by simp; linarith [five_sixths_lt_sin_one]) hw

/-- **Theorem 3(vii) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusLune 1 2` is strictly
smaller than the `S*_{\leftmoon}` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusLune_lt_starlikeRadius_one_third_one :
    thm3RadiusLune ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius luneKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusLune_def]
  have hs14 : (7 / 5 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 7 / 5)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs2 := Real.sqrt_two_lt_three_halves
  have hlt : smallestRootInUnitInterval (thm3PolyLune 1 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [thm3PolyLune_def]; fun_prop)
      (by rw [thm3PolyLune_def]; ring_nf; linarith)
      (by rw [thm3PolyLune_def]; ring_nf; linarith) (by norm_num)
      (by rw [thm3PolyLune_def]; linarith)
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_luneKernel injOn_luneKernel
    luneKernel_zero (r := 1 / 4) (R := 1 / 3) (by norm_num) (by norm_num) (by norm_num)
    fun w hw ↦ ?_)
  exact mem_image_luneKernel_of_norm_sub_lt le_rfl (by linarith) (by linarith) hw

/-- **Theorem 3(viii) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusRational 1 2` is strictly
smaller than the `S*_R` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusRational_lt_starlikeRadius_one_third_one :
    thm3RadiusRational ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius rationalStarKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusRational_def]
  have hs_lo : (1414 / 1000 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1414 / 1000)]
    exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
  have hs_hi : Real.sqrt 2 < 1415 / 1000 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1415 / 1000)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hlt : smallestRootInUnitInterval (thm3PolyRational 1 2) < 1 / 10 :=
    root_lt_of_pos_neg (by rw [thm3PolyRational_def]; fun_prop)
      (by rw [thm3PolyRational_def]; ring_nf; linarith)
      (by rw [thm3PolyRational_def]; ring_nf; norm_num) (by norm_num)
      (by rw [thm3PolyRational_def]; linarith)
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_rationalStarKernel
    injOn_rationalStarKernel rationalStarKernel_zero (r := 1 / 10) (R := 1 / 9) (by norm_num)
    (by norm_num) (by norm_num) fun w hw ↦ ?_)
  exact mem_image_rationalStarKernel_of_norm_sub_lt (by linarith) (by linarith) hw

/-- **Theorem 3(ix) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusNephroid 1 2` is strictly
smaller than the `S*_{N_e}` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusNephroid_lt_starlikeRadius_one_third_one :
    thm3RadiusNephroid ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius nephroidKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusNephroid_def]
  have hlt : smallestRootInUnitInterval (thm3PolyNephroid 1 2) < 1 / 4 :=
    root_lt_of_pos_neg (by rw [thm3PolyNephroid_def]; fun_prop)
      (by rw [thm3PolyNephroid_def]; norm_num) (by rw [thm3PolyNephroid_def]; norm_num)
      (by norm_num) (by rw [thm3PolyNephroid_def]; norm_num)
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_nephroidKernel
    injOn_nephroidKernel nephroidKernel_zero (r := 1 / 4) (R := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) fun w hw ↦ ?_)
  exact mem_image_nephroidKernel_of_norm_sub_lt le_rfl (by norm_num) hw

/-- **Theorem 3(x) non-sharpness (`b = 1 / 3, c = 1`):** `thm3RadiusSigmoid 1 2` is strictly
smaller than the `S*_{SG}` radius of `InClassK3 (1 / 3) 1`. -/
theorem thm3RadiusSigmoid_lt_starlikeRadius_one_third_one :
    thm3RadiusSigmoid ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ ‖2 * (1 : ℂ)‖ <
      starlikeRadius sigmoidKernel {f | InClassK3 (1 / 3) 1 f} := by
  have hu : ‖2 * (1 : ℂ) - 3 * (1 / 3)‖ = 1 := by norm_num
  have hv : ‖2 * (1 : ℂ)‖ = 2 := by norm_num
  rw [hu, hv, thm3RadiusSigmoid_def]
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have hlt : smallestRootInUnitInterval (thm3PolySigmoid 1 2) < 1 / 4 :=
    root_lt_of_neg_pos (by rw [thm3PolySigmoid_def]; fun_prop)
      (by rw [thm3PolySigmoid_def]; ring_nf; linarith)
      (by rw [thm3PolySigmoid_def]; ring_nf; linarith) (by norm_num)
      (by rw [thm3PolySigmoid_def]; linarith [Real.exp_one_gt_d9])
  refine hlt.trans_le (thm3_one_third_one_disc_le differentiableOn_sigmoidKernel
    injOn_sigmoidKernel sigmoidKernel_zero (r := 1 / 4) (R := 1 / 3) (by norm_num) (by norm_num)
    (by norm_num) fun w hw ↦ ?_)
  have hdiv : (1 / 3 : ℝ) ≤ 2 * Real.exp 1 / (1 + Real.exp 1) - 1 := by
    rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
    linarith [Real.exp_one_gt_d9]
  exact mem_image_sigmoidKernel_of_norm_sub_lt le_rfl (by linarith) (by linarith) hw

end Theorem3NonSharpness

end Papers.arxiv_2305_16210
