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

public import PaperLib.Analysis.Complex.StarlikeRadius.AlgebraicKernels
public import PaperLib.Analysis.Complex.StarlikeRadius.TranscendentalKernels

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Shared Root, Kernel Boundary, and Radius-Transfer Lemmas

Reusable infrastructure for the ten Ma–Minda starlike subclasses in `arxiv:2305.16210`:
sign-flipped `Complex.smallestRootInUnitInterval` root helpers, numerical bounds on
`Real.exp 1`, `Real.sin 1`, and `Real.sqrt 2`, boundary non-membership criteria for the
real-axis images of all ten kernels, and generic disc-to-starlike-radius transfer lemmas
using the `17 / 15` center upper bound valid on discs of radius `≤ 1 / 2`.

## Main declarations

- Sign-flipped `smallestRootInUnitInterval` helpers:
  `Papers.arxiv_2305_16210.smallestRootInUnitInterval_neg_eq`,
  `Papers.arxiv_2305_16210.smallestRootInUnitInterval_pos_of_lt`,
  `Papers.arxiv_2305_16210.smallestRootInUnitInterval_le_of_nonpos`,
  `Papers.arxiv_2305_16210.smallestRootInUnitInterval_mem_of_pos_neg`,
  `Papers.arxiv_2305_16210.smallestRootInUnitInterval_eq_zero_of_pos_neg`.
- Real-axis boundary non-membership lemmas (`ofReal_not_mem_image_*`):
  obstructions for `parabolicKernel`, `starlikeOrderKernel`, `lemniscateKernel`,
  `exponentialKernel`, `cardioidKernel`, `sineKernel`, `luneKernel`, `rationalStarKernel`,
  `nephroidKernel`, and `sigmoidKernel`.
- Generic lower-bound and tightness bridges (`le_starlikeRadius_of_disc_bound_*`,
  `starlikeRadius_le_of_logDerivNormalized_not_mem`): transferring Euclidean disc bounds for
  `Complex.logDerivNormalized` to lower bounds on `Complex.starlikeRadius`, and boundary
  values to upper bounds.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- Section 1 (`L78-93`) and Section 3 (`L284-510`, `L623-870`, `L987-1188`): disc-containment
  criteria for the ten Ma–Minda starlike subclasses $\mathcal{S}^*_P$, $\mathcal{S}^*(\alpha)$,
  $\mathcal{S}^*_L$, $\mathcal{S}^*_e$, $\mathcal{S}^*_c$, $\mathcal{S}^*_{\sin}$,
  $\mathcal{S}^*_{\leftmoon}$, $\mathcal{S}^*_R$, $\mathcal{S}^*_{N_e}$, and
  $\mathcal{S}^*_{SG}$.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Smallest-root helpers for polynomials positive at zero -/

section RootHelpers

/-- Negating a polynomial preserves `Complex.smallestRootInUnitInterval`. -/
theorem smallestRootInUnitInterval_neg_eq (P : ℝ → ℝ) :
    smallestRootInUnitInterval (fun r ↦ -P r) = smallestRootInUnitInterval P := by
  simp only [smallestRootInUnitInterval_def, neg_eq_zero]

/-- If `P` is continuous on `[0, 1]` and `0 < P 0`, then `P r > 0` on
`[0, smallestRootInUnitInterval P)`. -/
theorem smallestRootInUnitInterval_pos_of_lt {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : 0 < P 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hr : r < smallestRootInUnitInterval P) : 0 < P r := by
  have hneg_cont : ContinuousOn (fun s ↦ -P s) (Set.Icc 0 1) := hcont.neg
  have hneg : -P 0 < 0 := by linarith
  have hlt : r < smallestRootInUnitInterval (fun s ↦ -P s) := by
    rwa [smallestRootInUnitInterval_neg_eq]
  have hp := smallestRootInUnitInterval_lt_zero_of_lt hneg_cont hneg hr0 hlt
  linarith

/-- If `P` is continuous on `[0, 1]`, `0 < P 0`, and `P r ≤ 0` at some `r ≥ 0`, then
`smallestRootInUnitInterval P ≤ r`. -/
theorem smallestRootInUnitInterval_le_of_nonpos {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : 0 < P 0) {r : ℝ} (hr0 : 0 ≤ r)
    (hPr : P r ≤ 0) : smallestRootInUnitInterval P ≤ r := by
  have hneg_cont : ContinuousOn (fun s ↦ -P s) (Set.Icc 0 1) := hcont.neg
  rw [← smallestRootInUnitInterval_neg_eq]
  exact smallestRootInUnitInterval_le_of_nonneg hneg_cont (by linarith) hr0 (by linarith)

/-- If `P` is continuous on `[0, 1]`, `0 < P 0`, and `P 1 < 0`, then
`smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1`. -/
theorem smallestRootInUnitInterval_mem_of_pos_neg {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : 0 < P 0) (h1 : P 1 < 0) :
    smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1 := by
  have hneg_cont : ContinuousOn (fun s ↦ -P s) (Set.Icc 0 1) := hcont.neg
  rw [← smallestRootInUnitInterval_neg_eq]
  exact smallestRootInUnitInterval_mem hneg_cont (by linarith) (by linarith)

/-- If `P` is continuous on `[0, 1]`, `0 < P 0`, and `P 1 < 0`, then
`P (smallestRootInUnitInterval P) = 0`. -/
theorem smallestRootInUnitInterval_eq_zero_of_pos_neg {P : ℝ → ℝ}
    (hcont : ContinuousOn P (Set.Icc 0 1)) (h0 : 0 < P 0) (h1 : P 1 < 0) :
    P (smallestRootInUnitInterval P) = 0 := by
  have hneg_cont : ContinuousOn (fun s ↦ -P s) (Set.Icc 0 1) := hcont.neg
  have heq := smallestRootInUnitInterval_eq_zero hneg_cont (by linarith) (by linarith)
  rw [smallestRootInUnitInterval_neg_eq] at heq
  linarith

end RootHelpers

/-! ### Transcendental and center bounds -/

section ConstantBounds

/-- Lower bound `5 / 6 < Real.sin 1`. -/
theorem five_sixths_lt_sin_one : (5 / 6 : ℝ) < Real.sin 1 := by
  have h := Real.sin_gt_sub_cube (x := 1) zero_lt_one
  linarith

/-- Upper bound `Real.sin 1 < 1`. -/
private lemma sin_one_lt_one : Real.sin 1 < 1 :=
  Real.sin_lt zero_lt_one

/-- Center bound `17 / 15 < Real.sqrt 2`. -/
theorem seventeen_div_fifteen_lt_sqrt_two : (17 / 15 : ℝ) < Real.sqrt 2 := by
  rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 17 / 15)]
  exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)

/-- Center bound `17 / 15 < 2 * Real.exp 1 / (1 + Real.exp 1)`. -/
theorem seventeen_div_fifteen_lt_two_mul_exp_div :
    (17 / 15 : ℝ) < 2 * Real.exp 1 / (1 + Real.exp 1) := by
  have he : 0 < 1 + Real.exp 1 := by positivity
  rw [lt_div_iff₀ he]
  linarith [Real.exp_one_gt_d9]

/-- Center bound `17 / 15 < (Real.exp 1 + Real.exp (-1)) / 2`. -/
private lemma seventeen_div_fifteen_lt_cosh_one :
    (17 / 15 : ℝ) < (Real.exp 1 + Real.exp (-1)) / 2 := by
  linarith [Real.exp_one_gt_d9, Real.exp_neg_one_gt_d9]

/-- For `0 ≤ s < 1 / 2`, the center `a = (1 + s ^ 4) / (1 - s ^ 4)` lies in `[1, 17 / 15)`. -/
theorem center_bounds_of_lt_half {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1 / 2) :
    1 ≤ (1 + s ^ 4) / (1 - s ^ 4) ∧ (1 + s ^ 4) / (1 - s ^ 4) < 17 / 15 := by
  have hs4_nn : 0 ≤ s ^ 4 := pow_nonneg hs0 4
  have hs4_lt : s ^ 4 < (1 / 2 : ℝ) ^ 4 := pow_lt_pow_left₀ hs hs0 (by norm_num)
  have h1s4_pos : 0 < 1 - s ^ 4 := by linarith
  refine ⟨(one_le_div h1s4_pos).mpr (by linarith), ?_⟩
  rw [div_lt_iff₀ h1s4_pos]
  norm_num at hs4_lt
  linarith

end ConstantBounds

/-! ### Boundary non-membership criteria on the real axis -/

section BoundaryCriteria

/-- Real points `x ≤ 1 / 2` do not belong to `parabolicKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_parabolicKernel {x : ℝ} (hx : x ≤ 1 / 2) :
    (x : ℂ) ∉ parabolicKernel '' Metric.ball 0 1 := by
  rw [image_parabolicKernel_ball, Set.mem_ofPred_eq]
  intro h
  have hre : 1 - x ≤ ‖(x : ℂ) - 1‖ := by
    have : ((1 - x : ℝ) : ℂ) = 1 - (x : ℂ) := by push_cast; rfl
    rw [norm_sub_rev, ← this, Complex.norm_real]
    exact le_abs_self _
  have hxr : (x : ℂ).re = x := ofReal_re x
  rw [hxr] at h
  linarith

/-- Real points `x ≤ α` do not belong to `starlikeOrderKernel α '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_starlikeOrderKernel {α x : ℝ} (hα : α < 1) (hx : x ≤ α) :
    (x : ℂ) ∉ starlikeOrderKernel α '' Metric.ball 0 1 := by
  rw [image_starlikeOrderKernel_ball hα, Set.mem_ofPred_eq]
  rw [ofReal_re]
  linarith

/-- Real points `x ≥ Real.sqrt 2` do not belong to `lemniscateKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_lemniscateKernel_of_ge {x : ℝ} (hx : Real.sqrt 2 ≤ x) :
    (x : ℂ) ∉ lemniscateKernel '' Metric.ball 0 1 := by
  rw [image_lemniscateKernel_ball, Set.mem_ofPred_eq]
  rintro ⟨hnorm, -⟩
  have hrew : ((x : ℂ) ^ 2 - 1) = ((x ^ 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [hrew, Complex.norm_real, Real.norm_eq_abs] at hnorm
  have hx2 : 2 ≤ x ^ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.one_lt_sqrt_two]
  have habs := (abs_lt.mp hnorm).2
  linarith

/-- Real points `x ≤ Real.exp (-1)` do not belong to `exponentialKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_exponentialKernel {x : ℝ} (hx : x ≤ Real.exp (-1)) :
    (x : ℂ) ∉ exponentialKernel '' Metric.ball 0 1 := by
  rw [image_exponentialKernel_ball, Set.mem_ofPred_eq]
  rintro ⟨hx0, hlog⟩
  rcases lt_trichotomy x 0 with hneg | rfl | hpos
  · have harg : ((x : ℂ)).arg = Real.pi := Complex.arg_ofReal_of_neg hneg
    have hnorm_im : Real.pi ≤ ‖Complex.log (x : ℂ)‖ := by
      have := Complex.abs_im_le_norm (Complex.log (x : ℂ))
      rw [Complex.log_im, harg, abs_of_pos Real.pi_pos] at this
      exact this
    linarith [Real.pi_gt_three]
  · exact hx0 (by simp)
  · have hlog_re : (Complex.log (x : ℂ)).re = Real.log x := by
      rw [Complex.log_re, Complex.norm_real, Real.norm_of_nonneg hpos.le]
    have hle_neg_one : Real.log x ≤ -1 := by
      calc Real.log x ≤ Real.log (Real.exp (-1)) := Real.log_le_log hpos hx
        _ = -1 := Real.log_exp (-1)
    have h1 : 1 ≤ -Real.log x := by linarith
    have hnorm_re : 1 ≤ ‖Complex.log (x : ℂ)‖ := by
      have := Complex.abs_re_le_norm (Complex.log (x : ℂ))
      rw [hlog_re, abs_of_nonpos (by linarith)] at this
      linarith
    linarith

/-- Real points `x ≤ 1 / 3` do not belong to `cardioidKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_cardioidKernel {x : ℝ} (hx : x ≤ 1 / 3) :
    (x : ℂ) ∉ cardioidKernel '' Metric.ball 0 1 := by
  rintro ⟨z, hz, heq⟩
  have h1z_re : 0 < (1 + z).re := by
    have := (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))).1
    rw [add_re, one_re]
    linarith
  have hsq : (1 + z) ^ 2 = ((3 / 2 * (x - 1 / 3) : ℝ) : ℂ) := by
    rw [cardioidKernel_apply] at heq
    have h1 : 1 + (4 / 3 : ℂ) * z + (2 / 3 : ℂ) * z ^ 2 = (1 + 2 * (1 + z) ^ 2) / 3 := by ring
    rw [h1] at heq
    push_cast
    linear_combination (3 / 2 : ℂ) * heq
  have him : ((1 + z) ^ 2).im = 0 := by rw [hsq]; simp
  rw [sq, mul_im] at him
  have him' : 2 * (1 + z).re * (1 + z).im = 0 := by linarith
  have hzim : (1 + z).im = 0 := by
    rcases mul_eq_zero.mp him' with h | h
    · exfalso; linarith
    · exact h
  have hre : ((1 + z) ^ 2).re = (1 + z).re ^ 2 := by
    rw [sq, mul_re, hzim]; ring
  have hre2 : ((1 + z) ^ 2).re = 3 / 2 * (x - 1 / 3) := by rw [hsq]; simp
  have hpos : 0 < (1 + z).re ^ 2 := sq_pos_of_pos h1z_re
  linarith

/-- Real points `x ≥ 1 + Real.sin 1` do not belong to `sineKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_sineKernel_of_ge {x : ℝ} (hx : 1 + Real.sin 1 ≤ x) :
    (x : ℂ) ∉ sineKernel '' Metric.ball 0 1 := by
  rintro ⟨z, hz, heq⟩
  rw [sineKernel_apply] at heq
  have hsin : Complex.sin z = ((x - 1 : ℝ) : ℂ) := by
    push_cast
    linear_combination heq
  have him : (Complex.sin z).im = 0 := by rw [hsin]; simp
  have hsin_im : (Complex.sin z).im = Real.cos z.re * Real.sinh z.im := by
    rw [Complex.sin_eq]
    simp [Complex.sin_ofReal_re, Complex.cos_ofReal_re, Complex.sinh_ofReal_re,
      Complex.cosh_ofReal_re]
  have hzre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
  have hcos_pos : 0 < Real.cos z.re := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩ <;> linarith [(abs_lt.mp hzre).1, (abs_lt.mp hzre).2,
      Real.pi_gt_three]
  have hsinh0 : Real.sinh z.im = 0 := by
    rw [hsin_im] at him
    exact (mul_eq_zero.mp him).resolve_left hcos_pos.ne'
  have hzim0 : z.im = 0 := by
    rw [Real.sinh_eq] at hsinh0
    have hexp : Real.exp z.im = Real.exp (-z.im) := by linarith
    have heq_im := Real.exp_injective hexp
    linarith
  have hsin_re : (Complex.sin z).re = Real.sin z.re := by
    rw [Complex.sin_eq, hzim0, ofReal_zero, Complex.sinh_zero, Complex.cosh_zero]
    simp [Complex.sin_ofReal_re]
  have hsin_val : Real.sin z.re = x - 1 := by
    have := congrArg re hsin
    simpa [hsin_re] using this
  have hmono : Real.sin z.re < Real.sin 1 := by
    refine Real.strictMonoOn_sin ⟨?_, ?_⟩ ⟨?_, ?_⟩ (abs_lt.mp hzre).2 <;>
      linarith [(abs_lt.mp hzre).1, (abs_lt.mp hzre).2, Real.pi_gt_three]
  linarith

/-- Real points `x ≤ Real.sqrt 2 - 1` do not belong to `luneKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_luneKernel {x : ℝ} (hx : x ≤ Real.sqrt 2 - 1) :
    (x : ℂ) ∉ luneKernel '' Metric.ball 0 1 := by
  rw [image_luneKernel_ball, Set.mem_ofPred_eq]
  rintro ⟨hnorm, hre⟩
  rw [ofReal_re] at hre
  have hnorm_l : ‖(x : ℂ) ^ 2 - 1‖ = 1 - x ^ 2 := by
    have hx1 : x < 1 := by linarith [Real.sqrt_two_lt_three_halves]
    have hrew : (x : ℂ) ^ 2 - 1 = ((x ^ 2 - 1 : ℝ) : ℂ) := by push_cast; rfl
    rw [hrew, Complex.norm_real, Real.norm_of_nonpos (by nlinarith)]
    ring
  have hnorm_r : ‖(x : ℂ)‖ = x := by rw [Complex.norm_real, Real.norm_of_nonneg hre.le]
  rw [hnorm_l, hnorm_r] at hnorm
  have hsq : (x + 1) ^ 2 ≤ 2 := by
    have h1 : x + 1 ≤ Real.sqrt 2 := by linarith
    have h0 : 0 ≤ x + 1 := by linarith
    calc (x + 1) ^ 2 ≤ Real.sqrt 2 ^ 2 := pow_le_pow_left₀ h0 h1 2
      _ = 2 := Real.sq_sqrt (by norm_num)
  nlinarith

/-- Real points `x ≤ 2 * Real.sqrt 2 - 2` do not belong to
`rationalStarKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_rationalStarKernel {x : ℝ} (hx : x ≤ 2 * Real.sqrt 2 - 2) :
    (x : ℂ) ∉ rationalStarKernel '' Metric.ball 0 1 := by
  rintro ⟨z, hz, heq⟩
  let k : ℝ := Real.sqrt 2 + 1
  have hk_gt : 2 < k := by dsimp only [k]; linarith [Real.one_lt_sqrt_two]
  have hkz : (k : ℂ) - z ≠ 0 := by
    intro h0
    have hz1 := mem_ball_zero_iff.mp hz
    have heq_z : (k : ℂ) = z := sub_eq_zero.mp h0
    have hnorm : k < 1 := by
      rwa [← heq_z, Complex.norm_real, Real.norm_of_nonneg (by positivity)] at hz1
    linarith
  have hk0 : (k : ℂ) ≠ 0 := ofReal_ne_zero.mpr (by positivity)
  have heq' : (1 : ℂ) + z * ((k : ℂ) + z) / ((k : ℂ) * ((k : ℂ) - z)) = (x : ℂ) := by
    simpa [k, rationalStarKernel_apply] using heq
  have hpoly : z ^ 2 + ((k * x : ℝ) : ℂ) * z + ((k ^ 2 * (1 - x) : ℝ) : ℂ) = 0 := by
    rw [eq_sub_iff_add_eq.symm] at heq'
    field_simp [hk0, hkz] at heq'
    push_cast
    linear_combination heq'
  have h1x_lt : k ^ 2 * (1 - x) ≥ 1 := by
    have hk_sub : k ^ 2 * (3 - 2 * Real.sqrt 2) = 1 := by
      dsimp only [k]
      nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hle : 3 - 2 * Real.sqrt 2 ≤ 1 - x := by linarith
    calc (1 : ℝ) = k ^ 2 * (3 - 2 * Real.sqrt 2) := hk_sub.symm
      _ ≤ k ^ 2 * (1 - x) := by nlinarith [sq_nonneg k]
  by_cases hzim : z.im = 0
  · have hre := congrArg re hpoly
    simp only [add_re, sq, mul_re, hzim, mul_zero, sub_zero, ofReal_re, ofReal_im,
      zero_re] at hre
    have hk_id : (2 * Real.sqrt 2 - 2) * k = 2 := by
      dsimp only [k]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hk_id2 : k ^ 2 * (1 - (2 * Real.sqrt 2 - 2)) = 1 := by
      dsimp only [k]; nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hfact : (z.re + 1) ^ 2 + (k ^ 2 - k * z.re) * ((2 * Real.sqrt 2 - 2) - x) = 0 := by
      dsimp only [k] at hre hk_id hk_id2 ⊢
      linear_combination hre - z.re * hk_id - hk_id2
    have hzre_lt : z.re < 1 :=
      (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))).2
    have hkz_pos : 0 < k ^ 2 - k * z.re := by nlinarith
    have hzre_gt : -1 < z.re :=
      (abs_lt.mp ((Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz))).1
    have hpos1 : 0 < (z.re + 1) ^ 2 := sq_pos_of_pos (by linarith)
    nlinarith
  · have him := congrArg im hpoly
    simp only [add_im, sq, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, zero_im] at him
    have hkx : k * x = -2 * z.re := by
      have hfac : (2 * z.re + k * x) * z.im = 0 := by linarith
      have := (mul_eq_zero.mp hfac).resolve_right hzim
      linarith
    have hre := congrArg re hpoly
    simp only [add_re, sq, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, zero_re] at hre
    have hnorm_sq : z.re ^ 2 + z.im ^ 2 = k ^ 2 * (1 - x) := by
      linear_combination -hre + z.re * hkx
    have hnorm_lt : z.re ^ 2 + z.im ^ 2 < 1 := by
      have hsq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z, mem_ball_zero_iff.mp hz]
      rwa [Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq] at hsq
    linarith

/-- Real points `x ≥ 5 / 3` do not belong to `nephroidKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_nephroidKernel_of_ge {x : ℝ} (hx : 5 / 3 ≤ x) :
    (x : ℂ) ∉ nephroidKernel '' Metric.ball 0 1 := by
  rintro ⟨z, hz, heq⟩
  rw [nephroidKernel_apply] at heq
  have hpoly : z ^ 3 - 3 * z + 3 * ((x - 1 : ℝ) : ℂ) = 0 := by
    push_cast
    linear_combination -3 * heq
  by_cases hzim : z.im = 0
  · have hre := congrArg re hpoly
    have hz3 : (z ^ 3).re = z.re ^ 3 := by
      rw [show z ^ 3 = z * z * z by ring, mul_re, mul_re, mul_im, hzim]; ring
    simp only [add_re, sub_re, hz3, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero,
      show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num, zero_re] at hre
    have hzre : |z.re| < 1 := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
    have h1 : z.re < 1 := (abs_lt.mp hzre).2
    have h2 : -1 < z.re := (abs_lt.mp hzre).1
    have hfac : (z.re - 1) ^ 2 * (z.re + 2) + 3 * (x - 5 / 3) = 0 := by linarith
    have hpos : 0 < (z.re - 1) ^ 2 * (z.re + 2) :=
      mul_pos (sq_pos_of_ne_zero (by linarith)) (by linarith)
    linarith
  · have him := congrArg im hpoly
    have hz3 : (z ^ 3).im = (3 * z.re ^ 2 - z.im ^ 2) * z.im := by
      rw [show z ^ 3 = z * z * z by ring, mul_im, mul_re, mul_im]; ring
    simp only [add_im, sub_im, hz3, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero,
      show (3 : ℂ).re = 3 by norm_num, show (3 : ℂ).im = 0 by norm_num, zero_im] at him
    have hfac : (3 * z.re ^ 2 - z.im ^ 2 - 3) * z.im = 0 := by linarith
    have hrel := (mul_eq_zero.mp hfac).resolve_right hzim
    have hzre_sq : z.re ^ 2 < 1 := by
      have := (Complex.abs_re_le_norm z).trans_lt (mem_ball_zero_iff.mp hz)
      nlinarith [sq_abs z.re, abs_nonneg z.re]
    nlinarith [sq_nonneg z.im]

/-- Real points `x ≥ 2 * Real.exp 1 / (1 + Real.exp 1)` do not belong to
`sigmoidKernel '' Metric.ball 0 1`. -/
theorem ofReal_not_mem_image_sigmoidKernel_of_ge {x : ℝ}
    (hx : 2 * Real.exp 1 / (1 + Real.exp 1) ≤ x) :
    (x : ℂ) ∉ sigmoidKernel '' Metric.ball 0 1 := by
  rw [image_sigmoidKernel_ball, Set.mem_ofPred_eq]
  rintro ⟨_, hx2, hlog⟩
  have he_pos : 0 < 1 + Real.exp 1 := by positivity
  have hx_pos : 0 < x := lt_of_lt_of_le (by positivity) hx
  by_cases hx2_eq : x = 2
  · exact hx2 (by simp [hx2_eq])
  rcases lt_or_gt_of_ne hx2_eq with hlt2 | hgt2
  · have h2x_pos : 0 < 2 - x := sub_pos.mpr hlt2
    have hquot_ge : Real.exp 1 ≤ x / (2 - x) := by
      rw [le_div_iff₀ h2x_pos]
      have hmul := (div_le_iff₀ he_pos).mp hx
      linarith
    have hlog_ge : 1 ≤ Real.log (x / (2 - x)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (x / (2 - x)) := Real.log_le_log (Real.exp_pos 1) hquot_ge
    have hrew : (x : ℂ) / (2 - (x : ℂ)) = ((x / (2 - x) : ℝ) : ℂ) := by push_cast; rfl
    have hre_log : (Complex.log ((x : ℂ) / (2 - (x : ℂ)))).re = Real.log (x / (2 - x)) := by
      rw [hrew, Complex.log_re, Complex.norm_real,
        Real.norm_of_nonneg (div_nonneg hx_pos.le h2x_pos.le)]
    have hnorm_re := Complex.abs_re_le_norm (Complex.log ((x : ℂ) / (2 - (x : ℂ))))
    rw [hre_log, abs_of_nonneg (by linarith)] at hnorm_re
    linarith
  · have hquot_neg : x / (2 - x) < 0 := div_neg_of_pos_of_neg hx_pos (sub_neg.mpr hgt2)
    have hrew : (x : ℂ) / (2 - (x : ℂ)) = ((x / (2 - x) : ℝ) : ℂ) := by push_cast; rfl
    have harg : ((x : ℂ) / (2 - (x : ℂ))).arg = Real.pi := by
      rw [hrew]
      exact Complex.arg_ofReal_of_neg hquot_neg
    have hnorm_im := Complex.abs_im_le_norm (Complex.log ((x : ℂ) / (2 - (x : ℂ))))
    rw [Complex.log_im, harg, abs_of_pos Real.pi_pos] at hnorm_im
    linarith [Real.pi_gt_three]

end BoundaryCriteria

/-! ### Generic disc-to-starlike-radius lower-bound and tightness bridges -/

section RadiusBridges

/-- Generic lower bound for `parabolicKernel` (`\mathcal{S}^*_P`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_parabolic {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀, R s < (1 + s ^ 4) / (1 - s ^ 4) - 1 / 2) :
    r₀ ≤ starlikeRadius parabolicKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_parabolicKernel
    injOn_parabolicKernel parabolicKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  have hz_half : ‖z‖ < 1 / 2 := hzr.trans_le hrhalf
  obtain ⟨ha1, ha2⟩ := center_bounds_of_lt_half hz0 hz_half
  exact mem_image_parabolicKernel_of_norm_sub_lt (by linarith) (by linarith)
    le_rfl ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `starlikeOrderKernel α` (`\mathcal{S}^*(\alpha)`) from a radial disc
bound. -/
theorem le_starlikeRadius_of_disc_bound_starlikeOrder {α : ℝ} (hα : α < 1)
    {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ} (hr0 : 0 < r₀) (hr1 : r₀ ≤ 1)
    (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀, R s < (1 + s ^ 4) / (1 - s ^ 4) - α) :
    r₀ ≤ starlikeRadius (starlikeOrderKernel α) M := by
  refine le_starlikeRadius_of_forall hr0 hr1 fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo (differentiableOn_starlikeOrderKernel α)
    (injOn_starlikeOrderKernel hα) (starlikeOrderKernel_zero α)).mpr
    ⟨hr0, hr1, hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  exact mem_image_starlikeOrderKernel_of_norm_sub_lt hα le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨norm_nonneg z, hzr⟩))

/-- Generic lower bound for `lemniscateKernel` (`\mathcal{S}^*_L`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_lemniscate {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀, R s < Real.sqrt 2 - (1 + s ^ 4) / (1 - s ^ 4)) :
    r₀ ≤ starlikeRadius lemniscateKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_lemniscateKernel
    injOn_lemniscateKernel lemniscateKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨ha1, _⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  exact mem_image_lemniscateKernel_of_norm_sub_lt ha1 le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `exponentialKernel` (`\mathcal{S}^*_e`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_exponential {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀, R s < (1 + s ^ 4) / (1 - s ^ 4) - Real.exp (-1)) :
    r₀ ≤ starlikeRadius exponentialKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_exponentialKernel
    injOn_exponentialKernel exponentialKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨ha1, ha2⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  exact mem_image_exponentialKernel_of_norm_sub_lt
    (lt_of_lt_of_le Real.exp_neg_one_lt_half (by linarith))
    (le_of_lt (ha2.trans seventeen_div_fifteen_lt_cosh_one)) le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `cardioidKernel` (`\mathcal{S}^*_c`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_cardioid {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀, R s < (1 + s ^ 4) / (1 - s ^ 4) - 1 / 3) :
    r₀ ≤ starlikeRadius cardioidKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_cardioidKernel
    injOn_cardioidKernel cardioidKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨_, ha2⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  exact mem_image_cardioidKernel_of_norm_sub_lt (by linarith) le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `sineKernel` (`\mathcal{S}^*_{\sin}`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_sine {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀,
      R s < Real.sin 1 - ((1 + s ^ 4) / (1 - s ^ 4) - 1)) :
    r₀ ≤ starlikeRadius sineKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_sineKernel
    injOn_sineKernel sineKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨ha1, _⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  have habs : |(1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) - 1| = (1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) - 1 :=
    abs_of_nonneg (sub_nonneg.mpr ha1)
  exact mem_image_sineKernel_of_norm_sub_lt (by rw [habs])
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `luneKernel` (`\mathcal{S}^*_{\leftmoon}`) from a radial disc bound.
-/
theorem le_starlikeRadius_of_disc_bound_lune {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀,
      R s < 1 - Real.sqrt 2 + (1 + s ^ 4) / (1 - s ^ 4)) :
    r₀ ≤ starlikeRadius luneKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_luneKernel
    injOn_luneKernel luneKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨ha1, ha2⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  exact mem_image_luneKernel_of_norm_sub_lt ha1
    (le_of_lt (ha2.trans seventeen_div_fifteen_lt_sqrt_two)) le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `rationalStarKernel` (`\mathcal{S}^*_R`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_rationalStar {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀,
      R s < (1 + s ^ 4) / (1 - s ^ 4) + 2 - 2 * Real.sqrt 2) :
    r₀ ≤ starlikeRadius rationalStarKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_rationalStarKernel
    injOn_rationalStarKernel rationalStarKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨_, ha2⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  exact mem_image_rationalStarKernel_of_norm_sub_lt
    (le_of_lt (ha2.trans seventeen_div_fifteen_lt_sqrt_two)) le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `nephroidKernel` (`\mathcal{S}^*_{N_e}`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_nephroid {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀, R s < 5 / 3 - (1 + s ^ 4) / (1 - s ^ 4)) :
    r₀ ≤ starlikeRadius nephroidKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_nephroidKernel
    injOn_nephroidKernel nephroidKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨ha1, _⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  exact mem_image_nephroidKernel_of_norm_sub_lt ha1 le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic lower bound for `sigmoidKernel` (`\mathcal{S}^*_{SG}`) from a radial disc bound. -/
theorem le_starlikeRadius_of_disc_bound_sigmoid {M : Set (ℂ → ℂ)} {r₀ : ℝ} {R : ℝ → ℝ}
    (hr0 : 0 < r₀) (hrhalf : r₀ ≤ 1 / 2) (hnorm : ∀ f ∈ M, IsNormalizedAnalytic f)
    (hdne : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0)
    (hdisc : ∀ f ∈ M, ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤ R ‖z‖)
    (hbound : ∀ s ∈ Set.Ico (0 : ℝ) r₀,
      R s < 2 * Real.exp 1 / (1 + Real.exp 1) - (1 + s ^ 4) / (1 - s ^ 4)) :
    r₀ ≤ starlikeRadius sigmoidKernel M := by
  refine le_starlikeRadius_of_forall hr0 (hrhalf.trans (by norm_num)) fun f hfM ↦ ?_
  refine (isMaMindaStarlikeOnBall_iff_mapsTo differentiableOn_sigmoidKernel
    injOn_sigmoidKernel sigmoidKernel_zero).mpr
    ⟨hr0, hrhalf.trans (by norm_num), hnorm f hfM, hdne f hfM, fun z hz ↦ ?_⟩
  have hz0 : 0 ≤ ‖z‖ := norm_nonneg z
  have hzr : ‖z‖ < r₀ := mem_ball_zero_iff.mp hz
  obtain ⟨ha1, ha2⟩ := center_bounds_of_lt_half hz0 (hzr.trans_le hrhalf)
  exact mem_image_sigmoidKernel_of_norm_sub_lt ha1
    (ha2.trans seventeen_div_fifteen_lt_two_mul_exp_div) le_rfl
    ((hdisc f hfM z hz).trans_lt (hbound ‖z‖ ⟨hz0, hzr⟩))

/-- Generic upper bound (sharpness witness): if `f ∈ M` satisfies
`logDerivNormalized f z₀ ∉ φ '' Metric.ball 0 1` at a point `z₀` of modulus `r₀ ∈ (0, 1]`,
then `Complex.starlikeRadius φ M ≤ r₀`. -/
theorem starlikeRadius_le_of_logDerivNormalized_not_mem {φ : ℂ → ℂ}
    (hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 1))
    (hφ_inj : Set.InjOn φ (Metric.ball 0 1)) (hφ0 : φ 0 = 1)
    {M : Set (ℂ → ℂ)} {f : ℂ → ℂ} (hfM : f ∈ M) {r₀ : ℝ} (hr0 : 0 ≤ r₀) {z₀ : ℂ}
    (hz₀ : ‖z₀‖ = r₀) (hnot : logDerivNormalized f z₀ ∉ φ '' Metric.ball 0 1) :
    starlikeRadius φ M ≤ r₀ := by
  by_cases hr1 : 1 ≤ r₀
  · exact (starlikeRadius_le_one φ M).trans hr1
  have hr_lt1 : r₀ < 1 := lt_of_not_ge hr1
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let s : ℝ := min (r₀ + ε) 1
  have hs_pos : 0 < s := lt_min (by linarith) one_pos
  have hrs : r₀ < s := lt_min (by linarith) hr_lt1
  have hs_le : starlikeRadius φ M ≤ s := by
    refine starlikeRadius_le_of_exists_not hs_pos ⟨f, hfM, fun hstar ↦ ?_⟩
    have hmaps := (isMaMindaStarlikeOnBall_iff_mapsTo hφ_diff hφ_inj hφ0).mp hstar
    exact hnot (hmaps.2.2.2.2 z₀ (mem_ball_zero_iff.mpr (hz₀.symm ▸ hrs)))
  exact hs_le.trans (min_le_left _ _)

end RadiusBridges

end Papers.arxiv_2305_16210
