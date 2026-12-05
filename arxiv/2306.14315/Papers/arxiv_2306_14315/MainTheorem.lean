module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Yu. Glazyrina, Yu. S. Goryacheva, Sz.
   Gy. Révész, "The growth order of the optimal constants in Tur\'{a}n-Er\H{o}d type
   inequalities in $L^q(K,\mu)$", arXiv:2306.14315, https://arxiv.org/abs/2306.14315. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14315.Defs

import Papers.arxiv_2306_14315.Geometry
import Papers.arxiv_2306_14315.LargeWidth
import Papers.arxiv_2306_14315.SmallWidth
import Mathlib.Tactic

/-!
# Main Theorem (`Theorem 1`) for `arXiv:2306.14315`

Assembles the main upper estimate for the Turán–Erőd inverse Markov constant $M_{n,q}(K, \mu)$ on
arbitrary compact sets $K \subset \mathbb{C}$ of positive width $w(K) > 0$ equipped with a finite
Borel measure $\mu$ satisfying the central slice lower bound $\mu(K_\delta) \ge \theta \mu(K)$.

## Main declarations

- `Papers.«arxiv-2306.14315».theorem1`: main Turán–Erőd upper estimate for all $0 < q \le \infty$
  and $n \ge 2(1 + 1/q)\frac{d(K)^2}{w(K)^2}\ln\frac{d(K)}{w(K)}$.

## Source correspondence

Source paper: `arXiv:2306.14315`, `main.tex`:
- Section 1 (`\label{theorem1}`, lines 257–280): `theorem1`.
- Section 2 (`\label{ar}`, lines 316–350) and Section 3 (`\label{sec:outline}`, lines 616–628):
  affine normalization to $d = 2$ with diameter endpoints $\pm 1$, followed by case split at
  $w' = (1 - \delta) / (5 + \sqrt{e^2 - 1})$.

## Formalization notes

The statement of `Theorem 1` is formalized directly; the large-width branch `largeWidth_normalized`
avoids the redundant `w ≤ 1` bound mentioned at line 953 of Section 5 and covers all normalized
widths `(1 - δ) / m < w ≤ 2`.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2306_14315

/-- **Main Turán–Erőd upper estimate.** Let $K \subset \mathbb{C}$ be compact
with width $w(K) > 0$, diameter $d(K)$, and diameter endpoints $A, B \in K$ satisfying
$\mathrm{dist}(A, B) = d(K)$. Let $\mu$ be a Borel measure on $\mathbb{C}$ with $\mu(K) < \infty$,
and suppose $\theta, \delta \in (0, 1)$ satisfy $\theta \mu(K) \le \mu(K_\delta)$. Then for all
$0 < q \le \infty$ and all $n \ge 2(1 + 1/q) \frac{d(K)^2}{w(K)^2} \ln \frac{d(K)}{w(K)}$,
$$M_{n,q}(K, \mu) \le \frac{121}{1 - \delta}\left(1 + \frac{2}{\theta}\right)^{1/q}
\frac{w(K)}{d(K)^2} n.$$ -/
theorem theorem1 {K : Set ℂ} {μ : Measure ℂ} {A B : ℂ} {δ θ : ℝ} {n : ℕ} {q : ℝ≥0∞}
    (hK : IsCompact K) (hw : 0 < width K)
    (hA : A ∈ K) (hB : B ∈ K) (hAB : dist A B = diam K)
    (hμ_top : μ K ≠ ⊤) (hδ : δ ∈ Set.Ioo 0 1) (hθ : θ ∈ Set.Ioo 0 1)
    (hslice : ENNReal.ofReal θ * μ K ≤ μ (kSlice K A B δ))
    (hq : 0 < q) (hn : theorem1Threshold q (diam K) (width K) ≤ n) :
    turanErodConst n q K μ ≤ theorem1Const q δ θ * (width K / diam K ^ 2) * n := by
  have hd_pos : 0 < diam K := lt_of_lt_of_le hw (width_le_diam hK.isBounded)
  have hθ_pos : 0 < θ := hθ.1
  have hrhs_nn : 0 ≤ theorem1Const q δ θ * (width K / diam K ^ 2) * n := by
    have hC_nn : 0 ≤ theorem1Const q δ θ := by
      rw [theorem1Const_def]
      exact mul_nonneg (div_nonneg (by norm_num) (sub_pos.mpr hδ.2).le)
        (Real.rpow_nonneg (by positivity) _)
    exact mul_nonneg (mul_nonneg hC_nn (div_nonneg hw.le (sq_nonneg _))) (Nat.cast_nonneg n)
  by_cases hμ0 : μ K = 0
  · rwa [turanErodConst_eq_zero_of_measure_zero n hq.ne' hμ0]
  · have hμ_pos : 0 < μ K := pos_iff_ne_zero.mpr hμ0
    have hAB_ne : A ≠ B := fun h ↦ hd_pos.ne' (by rw [← hAB, h, dist_self])
    obtain ⟨κ, z₀, hκ, hκ_norm, hφA, hφB, hneg1, hpos1⟩ :=
      exists_affineMap_normalize hA hB hAB_ne
    rw [hAB] at hκ_norm
    set φ : ℂ → ℂ := affineMap κ z₀
    set K' : Set ℂ := φ '' K
    set μ' : Measure ℂ := μ.map φ
    have hcont : Continuous φ := by
      rw [show φ = affineMap κ z₀ from rfl, affineMap_def]
      exact continuous_const.mul (continuous_id.sub continuous_const)
    have hK' : IsCompact K' := hK.image hcont
    have hdiam' : diam K' = 2 := by
      rw [show K' = affineMap κ z₀ '' K from rfl, diam_image_affineMap hκ z₀ K, hκ_norm,
        div_mul_cancel₀ _ hd_pos.ne']
    have hw'_eq : width K' = 2 / diam K * width K := by
      rw [show K' = affineMap κ z₀ '' K from rfl, width_image_affineMap hκ z₀ hK.isBounded,
        hκ_norm]
    have hw'_pos : 0 < width K' := by
      rw [hw'_eq]; exact mul_pos (div_pos zero_lt_two hd_pos) hw
    have hμ'K' : μ' K' = μ K := by
      rw [show μ' = μ.map φ from rfl, Measure.map_apply hcont.measurable hK'.isClosed.measurableSet,
        (affineMap_injective hκ z₀).preimage_image K]
    have hμ'pos : 0 < μ' K' := hμ'K'.symm ▸ hμ_pos
    have hμ'top : μ' K' ≠ ⊤ := hμ'K'.symm ▸ hμ_top
    have hkSlice_eq : φ '' kSlice K A B δ = kSlice K' (-1) 1 δ := by
      have h := image_affineMap_kSlice hκ z₀ K A B δ
      change φ '' kSlice K A B δ = kSlice K' (φ A) (φ B) δ at h
      rwa [hφA, hφB] at h
    have hkSlice_closed : IsClosed (kSlice K' (-1) 1 δ) := by
      rw [kSlice_neg_one_one]
      exact hK'.isClosed.inter (isClosed_Icc.preimage Complex.continuous_re)
    have hμ'slice : μ' (kSlice K' (-1) 1 δ) = μ (kSlice K A B δ) := by
      rw [← hkSlice_eq, show μ' = μ.map φ from rfl,
        Measure.map_apply hcont.measurable (hkSlice_eq ▸ hkSlice_closed.measurableSet),
        (affineMap_injective hκ z₀).preimage_image]
    have hslice' : ENNReal.ofReal θ * μ' K' ≤ μ' (kSlice K' (-1) 1 δ) := by
      rwa [hμ'K', hμ'slice]
    have hthresh' : theorem1Threshold q 2 (width K') = theorem1Threshold q (diam K) (width K) := by
      rw [theorem1Threshold_def, theorem1Threshold_def, hw'_eq]
      have hr1 : (2 : ℝ) / (2 / diam K * width K) = diam K / width K := by
        field_simp [hd_pos.ne', hw.ne']
      have hr2 : (2 : ℝ) ^ 2 / (2 / diam K * width K) ^ 2 = diam K ^ 2 / width K ^ 2 := by
        field_simp [hd_pos.ne', hw.ne']
      rw [hr1, hr2]
    have hn' : theorem1Threshold q 2 (width K') ≤ n := hthresh' ▸ hn
    have haff : turanErodConst n q K μ = ‖κ‖ * turanErodConst n q K' μ' :=
      turanErodConst_affineMap hκ z₀ n hq.ne' K μ
    have hrhs_scale : ‖κ‖ * (theorem1Const q δ θ * (width K' / 4) * n) =
        theorem1Const q δ θ * (width K / diam K ^ 2) * n := by
      rw [hκ_norm, hw'_eq]; field_simp [hd_pos.ne']; ring
    rw [haff, ← hrhs_scale]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg κ)
    by_cases hw_big : (1 - δ) / mConst < width K'
    · rw [mConst_def] at hw_big
      exact largeWidth_normalized hK' hμ'top hdiam' hneg1 hpos1 hδ.2 hθ.1 hslice' hw_big n hq
    · have hw_small : width K' ≤ (1 - δ) / mConst := le_of_not_gt hw_big
      have hm7 := mConst_gt_seven
      have hmw : mConst * width K' ≤ 1 - δ := by
        linarith [(le_div_iff₀ (by linarith)).mp hw_small]
      have hwδ : width K' + δ < 1 := by nlinarith
      have hrect' : ∀ z ∈ K', z.re ∈ Set.Icc (-1 : ℝ) 1 ∧ |z.im| ≤ width K' := fun z hz ↦
        ⟨(mem_closedBall_of_diam_two hK'.isBounded hdiam'.le hneg1 hpos1 hz).2.2,
          lemma1_im_le_width hK'.isBounded hdiam' hneg1 hpos1 hz⟩
      have hslice_real : θ * (μ' K').toReal ≤ (μ' (kSlice K' (-1) 1 δ)).toReal := by
        have hfin_s : μ' (kSlice K' (-1) 1 δ) ≠ ⊤ :=
          ne_top_of_le_ne_top hμ'top (measure_mono (kSlice_subset K' (-1) 1 δ))
        have h := ENNReal.toReal_mono hfin_s hslice'
        simpa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hθ_pos.le] using h
      obtain ⟨A₀, hA₀⟩ := lemma2_exists_strip hw'_pos hμ'top hδ.1 hwδ hslice_real
      exact smallWidth_normalized hK' hneg1 hpos1 hrect' hμ'pos hμ'top hδ hθ hw'_pos hw_small
        hA₀ hq.ne' hn'

end Papers.arxiv_2306_14315
