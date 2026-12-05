module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Janos Pintz, "A remark on density theorems
   for Riemann's zeta-function", arXiv:2310.04544, https://arxiv.org/abs/2310.04544. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_04544.PerronBound

import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaBounds
import PaperLib.NumberTheory.ExplicitPrimeAbundancy.ZetaLogDeriv
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.Analysis.Contour.Curve.Rectangle
import TauCeti.Analysis.Contour.Residue.Cycle
import TauCeti.Analysis.Contour.Residue.SimplePole
import TauCeti.Analysis.Contour.Winding.Number.Rectangle

/-!
# Short-Range Smoothed Perron Contour Bound (`\eqref{eq:3.3}`–`\eqref{eq:3.4}`, `\eqref{eq:3.15}`)

Establishes `perron_contour_bound_short` for short Dirichlet sums `∑_{M < n ≤ 2M} n^{-s}` with
`M ≤ 2 * T` and `1 ≤ |s.im| ≤ 2 * T`, deforming the smoothed Perron integral from
`Re w = 1 - σ₀ + 1 / 48` to `Re w = α - σ₀` on the tall rectangle `[-R_v, R_v]` with
`R_v = 2 * (2 * T) ^ 24` and splitting the left vertical integral at `|y| = 2 * T`.
-/

open scoped Real Topology Interval
open Complex Filter MeasureTheory Set

namespace Papers.arxiv_2310_04544

/-- Right vertical tail split and bound at `c = 1 - σ₀ + 1 / 48` outside `[-R_v, R_v]`. -/
private lemma short_perron_right_tail {M : ℕ} (hM : 1 ≤ M) {σ₀ T : ℝ}
    (hσ0 : 0 ≤ σ₀) (hσ1 : σ₀ ≤ 1) (hMT : (M : ℝ) ≤ 2 * T) (hT2 : 2 ≤ T)
    {s : ℂ} (hs_re : s.re = σ₀) (hs_im1 : 1 ≤ |s.im|) (hs_im2T : |s.im| ≤ 2 * T)
    {K_ent : ℂ → ℂ} (hK_diff : Differentiable ℂ K_ent)
    (hK_eq : ∀ w : ℂ, w ≠ 0 → logPerronKernel M (2 * M) w = K_ent w) :
    let c : ℝ := 1 - σ₀ + 1 / 48
    let R_v : ℝ := 2 * (2 * T) ^ 24
    let f : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * logPerronKernel M (2 * M) w
    (∫ y : ℝ, f ((c : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) +
      ∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I) ∧
    ‖∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
      5292 * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by
  intro c R_v f
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  let T' : ℝ := 2 * T
  have hT'_pos : 0 < T' := by dsimp only [T']; linarith
  have ht_pos : 0 < |s.im| := by linarith
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hc2 : c ≤ 2 := by dsimp only [c]; linarith
  have hRv_ge_2T' : 2 * T' ≤ R_v := by
    have : T' ≤ T' ^ 24 := by
      conv_lhs => rw [← pow_one T']
      exact pow_le_pow_right₀ (by dsimp only [T']; linarith) (by omega)
    dsimp only [R_v, T']; linarith
  have hRv_pos : 0 < R_v := by linarith
  let f_ent : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * K_ent w
  have hf_eq_ent : ∀ w : ℂ, w ≠ 0 → f w = f_ent w := fun w hw ↦ by
    dsimp only [f, f_ent]; rw [hK_eq w hw]
  have htail_dom : ∀ y : ℝ, R_v ≤ |y| →
      ‖f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        49 * (108 * (M : ℝ) ^ (c + 1)) * (|y| ^ (-2 : ℝ)) := by
    intro y hy
    have hy_pos : 0 < |y| := by linarith
    have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
    have hre_sw : (s + ((c : ℂ) + (y : ℂ) * I)).re = 1 + 1 / 48 := by
      simp [hs_re, c]; ring
    have hζ_c := RiemannZeta.norm_riemannZeta_le_one_add_inv
      (s := s + ((c : ℂ) + (y : ℂ) * I)) (by rw [hre_sw]; norm_num)
    rw [hre_sw, add_sub_cancel_left] at hζ_c
    have hζ_c' : ‖riemannZeta (s + ((c : ℂ) + (y : ℂ) * I))‖ ≤ 49 := by
      norm_num at hζ_c; linarith
    have hker_c := norm_logPerronKernel_tail_le hM le_rfl (by omega) le_rfl
      (w := (c : ℂ) + (y : ℂ) * I)
      (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; exact hc0.le)
      (by simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
            sub_self, add_zero]; exact hc2)
      (by simp [hy_ne])
    simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero, add_im, mul_im, zero_add] at hker_c
    have hrpow_y : 1 / y ^ 2 = |y| ^ (-2 : ℝ) := by
      rw [one_div, ← sq_abs y, ← Real.rpow_natCast |y| 2, ← Real.rpow_neg (abs_nonneg y)]
      norm_num
    dsimp only [f]
    rw [norm_mul]
    calc ‖riemannZeta (s + ((c : ℂ) + (y : ℂ) * I))‖ *
          ‖logPerronKernel M (2 * M) ((c : ℂ) + (y : ℂ) * I)‖
        ≤ 49 * (108 * (M : ℝ) ^ (c + 1) / y ^ 2) :=
          mul_le_mul hζ_c' hker_c (norm_nonneg _) (by positivity)
      _ = 49 * (108 * (M : ℝ) ^ (c + 1)) * (|y| ^ (-2 : ℝ)) := by rw [← hrpow_y]; ring
  have hf_vert_cont : Continuous (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) := by
    have heq : (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ f_ent ((c : ℂ) + (y : ℂ) * I) := by
      ext y; exact hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
    rw [heq]
    refine Continuous.mul ?_ (hK_diff.continuous.comp (by fun_prop))
    refine differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop) fun y h1 ↦ ?_
    have := congrArg Complex.re h1; simp [hs_re, c] at this; linarith
  have hint_pos_tail : IntegrableOn (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Ioi R_v) volume :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hRv_pos
  have hpre_neg : Neg.neg ⁻¹' Set.Ioi R_v = Set.Iio (-R_v) := by ext y; simp [lt_neg]
  have hint_neg_tail : IntegrableOn (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) (Set.Iio (-R_v)) volume := by
    have hcomp_neg : IntegrableOn (fun y : ℝ ↦ (-y) ^ (-2 : ℝ)) (Set.Iio (-R_v)) volume := by
      rw [← hpre_neg]
      exact ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
        measurableEmbedding_neg).mpr hint_pos_tail
    exact hcomp_neg.congr_fun
      (fun y hy ↦ by dsimp only; rw [abs_of_neg (by linarith [Set.mem_Iio.mp hy])])
      measurableSet_Iio
  have hcompl_eq : (Set.Icc (-R_v) R_v)ᶜ = Set.Iio (-R_v) ∪ Set.Ioi R_v := by
    ext y; simp only [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le, Set.mem_union,
      Set.mem_Iio, Set.mem_Ioi]
  have hf_compl_int : IntegrableOn (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I))
      (Set.Icc (-R_v) R_v)ᶜ volume := by
    rw [hcompl_eq]
    refine IntegrableOn.union ?_ ?_
    · refine (hint_neg_tail.const_mul (49 * (108 * (M : ℝ) ^ (c + 1)))).mono'
        hf_vert_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Iio] with y hy
      have hy_neg : y < 0 := lt_trans (Set.mem_Iio.mp hy) (by linarith)
      exact htail_dom y (by rw [abs_of_neg hy_neg]; linarith [Set.mem_Iio.mp hy])
    · refine (hint_pos_tail.const_mul (49 * (108 * (M : ℝ) ^ (c + 1)))).mono'
        hf_vert_cont.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
      have hy_pos : 0 < y := lt_trans hRv_pos (Set.mem_Ioi.mp hy)
      simpa [abs_of_pos hy_pos] using
        htail_dom y (by rw [abs_of_pos hy_pos]; exact (Set.mem_Ioi.mp hy).le)
  have hf_all_int : Integrable (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I)) volume := by
    rw [← integrableOn_univ, ← Set.union_compl_self (Set.Icc (-R_v) R_v)]
    exact (hf_vert_cont.continuousOn.integrableOn_Icc).union hf_compl_int
  refine ⟨?_, ?_⟩
  · rw [← MeasureTheory.integral_add_compl measurableSet_Icc hf_all_int,
      intervalIntegral.integral_of_le (by linarith), setIntegral_congr_set Ioc_ae_eq_Icc]
  · have hdisj : Disjoint (Set.Iio (-R_v)) (Set.Ioi R_v) := by
      rw [Set.disjoint_left]; intro y hy1 hy2; linarith [Set.mem_Iio.mp hy1, Set.mem_Ioi.mp hy2]
    have hf_union_int : IntegrableOn (fun y : ℝ ↦ f ((c : ℂ) + (y : ℂ) * I))
        (Set.Iio (-R_v) ∪ Set.Ioi R_v) volume := by rw [← hcompl_eq]; exact hf_compl_int
    rw [hcompl_eq, MeasureTheory.setIntegral_union hdisj measurableSet_Ioi
      (hf_union_int.mono_set Set.subset_union_left)
      (hf_union_int.mono_set Set.subset_union_right)]
    have hpos_val : ‖∫ y : ℝ in Set.Ioi R_v, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        49 * (108 * (M : ℝ) ^ (c + 1)) * (1 / R_v) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on
        (hf_union_int.mono_set Set.subset_union_right).norm
        (hint_pos_tail.const_mul (49 * (108 * (M : ℝ) ^ (c + 1))))
        measurableSet_Ioi fun y hy ↦ ?_).trans_eq ?_
      · have hy_pos : 0 < y := lt_trans hRv_pos hy
        simpa [abs_of_pos hy_pos] using htail_dom y (by rw [abs_of_pos hy_pos]; exact hy.le)
      · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hRv_pos]
        congr 1
        have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]; ring
    have hneg_val : ‖∫ y : ℝ in Set.Iio (-R_v), f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        49 * (108 * (M : ℝ) ^ (c + 1)) * (1 / R_v) := by
      refine (norm_integral_le_integral_norm _).trans ?_
      refine (setIntegral_mono_on
        (hf_union_int.mono_set Set.subset_union_left).norm
        (hint_neg_tail.const_mul (49 * (108 * (M : ℝ) ^ (c + 1))))
        measurableSet_Iio fun y hy ↦ ?_).trans_eq ?_
      · have hy_neg : y < 0 := lt_trans (Set.mem_Iio.mp hy) (by linarith)
        exact htail_dom y (by rw [abs_of_neg hy_neg]; linarith [Set.mem_Iio.mp hy])
      · rw [integral_const_mul]
        congr 1
        have hcongr : EqOn (fun y : ℝ ↦ |y| ^ (-2 : ℝ)) (fun y : ℝ ↦ (-y) ^ (-2 : ℝ))
            (Set.Iio (-R_v)) := fun y hy ↦ by
          dsimp only; rw [abs_of_neg (by linarith [Set.mem_Iio.mp hy])]
        rw [setIntegral_congr_fun measurableSet_Iio hcongr, ← hpre_neg,
          (Measure.measurePreserving_neg volume).setIntegral_preimage_emb
            measurableEmbedding_neg (fun y : ℝ ↦ y ^ (-2 : ℝ)) (Set.Ioi R_v),
          integral_Ioi_rpow_of_lt (by norm_num) hRv_pos]
        have hexp : (-2 : ℝ) + 1 = -1 := by norm_num
        rw [hexp, Real.rpow_neg_one]; ring
    have hM_ratio : (M : ℝ) ^ (c + 1) * (1 / R_v) ≤ (1 / 2) * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by
      have hM_split : (M : ℝ) ^ (c + 1) = (M : ℝ) ^ (1 - σ₀) * (M : ℝ) ^ (1 + 1 / 48 : ℝ) := by
        dsimp only [c]; rw [← Real.rpow_add hM_pos]; congr 1; ring
      have hM_pow23 : (M : ℝ) ^ (1 + 1 / 48 : ℝ) ≤ T' ^ 23 := by
        calc (M : ℝ) ^ (1 + 1 / 48 : ℝ) ≤ T' ^ (1 + 1 / 48 : ℝ) :=
              Real.rpow_le_rpow hM_pos.le hMT (by norm_num)
          _ ≤ T' ^ (23 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by dsimp only [T']; linarith) (by norm_num)
          _ = T' ^ 23 := Real.rpow_natCast T' 23
      have hT'_inv : T' ^ 23 * (1 / R_v) ≤ (1 / 2) * (1 / |s.im|) := by
        dsimp only [R_v, T']
        have h24 : (2 * T) ^ 24 = (2 * T) ^ 23 * (2 * T) := by ring
        rw [h24]
        have hT23_ne : (2 * T) ^ 23 ≠ 0 := pow_ne_zero 23 hT'_pos.ne'
        calc (2 * T) ^ 23 * (1 / (2 * ((2 * T) ^ 23 * (2 * T)))) = (1 / 2) * (1 / (2 * T)) := by
              field_simp [hT23_ne, hT'_pos.ne']
          _ ≤ (1 / 2) * (1 / |s.im|) := by gcongr
      rw [hM_split]
      calc (M : ℝ) ^ (1 - σ₀) * (M : ℝ) ^ (1 + 1 / 48 : ℝ) * (1 / R_v)
          ≤ (M : ℝ) ^ (1 - σ₀) * T' ^ 23 * (1 / R_v) := by gcongr
        _ = (M : ℝ) ^ (1 - σ₀) * (T' ^ 23 * (1 / R_v)) := by ring
        _ ≤ (M : ℝ) ^ (1 - σ₀) * ((1 / 2) * (1 / |s.im|)) := by gcongr
        _ = (1 / 2) * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by ring
    calc ‖(∫ y : ℝ in Set.Iio (-R_v), f ((c : ℂ) + (y : ℂ) * I)) +
            ∫ y : ℝ in Set.Ioi R_v, f ((c : ℂ) + (y : ℂ) * I)‖
        ≤ ‖∫ y : ℝ in Set.Iio (-R_v), f ((c : ℂ) + (y : ℂ) * I)‖ +
            ‖∫ y : ℝ in Set.Ioi R_v, f ((c : ℂ) + (y : ℂ) * I)‖ := norm_add_le _ _
      _ ≤ 2 * (49 * (108 * (M : ℝ) ^ (c + 1)) * (1 / R_v)) := by linarith
      _ = 10584 * ((M : ℝ) ^ (c + 1) * (1 / R_v)) := by ring
      _ ≤ 10584 * ((1 / 2) * ((M : ℝ) ^ (1 - σ₀) / |s.im|)) := by gcongr
      _ = 5292 * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by ring

/-- Horizontal segment bound on `[α - σ₀, 1 - σ₀ + 1 / 48]` at `y = ±R_v`. -/
private lemma short_perron_horiz {C_conv : ℝ} (hC_conv : 0 < C_conv)
    (hconv : ∀ z : ℂ, 0 ≤ z.re → z.re ≤ 2 → 1 ≤ |z.im| →
      ‖riemannZeta z‖ ≤ C_conv * |z.im| ^ (max 0 ((1 - z.re) / 2) + 1 / 4 : ℝ))
    {M : ℕ} (hM : 1 ≤ M) {α σ₀ T : ℝ}
    (hα0 : 0 ≤ α) (hασ : α < σ₀) (hσ1 : σ₀ ≤ 1) (hMT : (M : ℝ) ≤ 2 * T) (hT2 : 2 ≤ T)
    {s : ℂ} (hs_re : s.re = σ₀) (hs_im1 : 1 ≤ |s.im|) (hs_im2T : |s.im| ≤ 2 * T)
    {y0 : ℝ} (hy0 : |y0| = 2 * (2 * T) ^ 24) :
    ‖∫ x : ℝ in (α - σ₀)..(1 - σ₀ + 1 / 48),
      riemannZeta (s + ((x : ℂ) + (y0 : ℂ) * I)) *
        logPerronKernel M (2 * M) ((x : ℂ) + (y0 : ℂ) * I)‖ ≤
      192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := Nat.one_le_cast.mpr hM
  let T' : ℝ := 2 * T
  have hT'_pos : 0 < T' := by dsimp only [T']; linarith
  have ht_pos : 0 < |s.im| := by linarith
  let c : ℝ := 1 - σ₀ + 1 / 48
  let u_left : ℝ := α - σ₀
  let R_v : ℝ := 2 * T' ^ 24
  have hRv_ge_2T' : 2 * T' ≤ R_v := by
    have : T' ≤ T' ^ 24 := by
      conv_lhs => rw [← pow_one T']
      exact pow_le_pow_right₀ (by dsimp only [T']; linarith) (by omega)
    dsimp only [R_v]; linarith
  have hRv_pos : 0 < R_v := by linarith
  have hy0' : |y0| = R_v := hy0
  have hc_ge_u : u_left ≤ c := by dsimp only [u_left, c]; linarith
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := u_left) (b := c)
    (C := 96 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |s.im|)) ?_).trans ?_
  · intro x hx
    rw [uIoc_of_le hc_ge_u] at hx
    let w : ℂ := (x : ℂ) + (y0 : ℂ) * I
    have hw_ne : w ≠ 0 := fun h0 ↦ by
      have : y0 = 0 := by simpa [w] using congrArg Complex.im h0
      rw [this, abs_zero] at hy0'; linarith
    have hw_norm : R_v ≤ ‖w‖ := by
      calc R_v = |y0| := hy0'.symm
        _ = |w.im| := by simp [w]
        _ ≤ ‖w‖ := Complex.abs_im_le_norm w
    have hsw_re : (s + w).re = σ₀ + x := by simp [hs_re, w]
    have hsw_im : (s + w).im = s.im + y0 := by simp [w]
    have hsw_re0 : 0 ≤ (s + w).re := by rw [hsw_re]; dsimp only [u_left] at hx; linarith [hx.1]
    have hsw_re2 : (s + w).re ≤ 2 := by rw [hsw_re]; dsimp only [c] at hx; linarith [hx.2]
    have hsw_im_lo : R_v / 2 ≤ |(s + w).im| := by
      rw [hsw_im]
      have h1 : R_v ≤ |s.im| + |s.im + y0| := by
        calc R_v = |y0| := hy0'.symm
          _ = |(s.im + y0) - s.im| := by ring_nf
          _ ≤ |s.im + y0| + |s.im| := abs_sub _ _
          _ = |s.im| + |s.im + y0| := add_comm _ _
      linarith
    have hsw_im_hi : |(s + w).im| ≤ 2 * R_v := by
      rw [hsw_im]
      calc |s.im + y0| ≤ |s.im| + |y0| := abs_add_le _ _
        _ ≤ R_v / 2 + R_v := by linarith
        _ ≤ 2 * R_v := by linarith
    have hζ_w := hconv (s + w) hsw_re0 hsw_re2 (by linarith)
    have hker_w := norm_logPerronKernel_le hM le_rfl (by omega) le_rfl hw_ne
      (by simp [w]; dsimp only [c] at hx; linarith [hx.2])
    simp only [w, add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one,
      sub_self, add_zero] at hker_w
    let p_exp : ℝ := max 0 ((1 - (s + w).re) / 2) + 1 / 4
    have hp_nn : 0 ≤ p_exp := by dsimp only [p_exp]; positivity
    have hp_le : p_exp ≤ 3 / 4 := by
      dsimp only [p_exp]
      have : max 0 ((1 - (s + w).re) / 2) ≤ 1 / 2 := max_le (by norm_num) (by linarith)
      linarith
    have hMx_le : (M : ℝ) ^ x ≤ (M : ℝ) ^ (1 - σ₀) * T' ^ (1 : ℝ) := by
      have hx_le_c : x ≤ c := hx.2
      calc (M : ℝ) ^ x ≤ (M : ℝ) ^ c := Real.rpow_le_rpow_of_exponent_le hM1 hx_le_c
        _ = (M : ℝ) ^ (1 - σ₀) * (M : ℝ) ^ (1 / 48 : ℝ) := by
            dsimp only [c]; rw [← Real.rpow_add hM_pos]
        _ ≤ (M : ℝ) ^ (1 - σ₀) * T' ^ (1 : ℝ) := by
            gcongr
            calc (M : ℝ) ^ (1 / 48 : ℝ) ≤ T' ^ (1 / 48 : ℝ) :=
                  Real.rpow_le_rpow hM_pos.le hMT (by norm_num)
              _ ≤ T' ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le (by dsimp only [T']; linarith) (by norm_num)
    have hRv_pow : |(s + w).im| ^ p_exp / R_v ≤
        (2 : ℝ) ^ (3 / 4 : ℝ) * (T' ^ (-6 : ℝ)) := by
      have h1 : |(s + w).im| ^ p_exp ≤ (2 * R_v) ^ (3 / 4 : ℝ) := by
        calc |(s + w).im| ^ p_exp ≤ (2 * R_v) ^ p_exp :=
              Real.rpow_le_rpow (abs_nonneg _) hsw_im_hi hp_nn
          _ ≤ (2 * R_v) ^ (3 / 4 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by linarith) hp_le
      have h2 : (2 * R_v) ^ (3 / 4 : ℝ) / R_v =
          (2 : ℝ) ^ (3 / 4 : ℝ) * R_v ^ (-(1 / 4 : ℝ)) := by
        rw [Real.mul_rpow zero_le_two hRv_pos.le]
        have hRv1 : R_v = R_v ^ (1 : ℝ) := (Real.rpow_one R_v).symm
        conv_lhs => rhs; rw [hRv1]
        rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg hRv_pos.le, ← Real.rpow_add hRv_pos]
        congr 2; norm_num
      have h3 : R_v ^ (-(1 / 4 : ℝ)) ≤ T' ^ (-6 : ℝ) := by
        have hT24_le : T' ^ (24 : ℝ) ≤ R_v := by
          calc T' ^ (24 : ℝ) = T' ^ (24 : ℕ) := Real.rpow_natCast T' 24
            _ ≤ 2 * T' ^ 24 := by linarith [pow_pos hT'_pos 24]
            _ = R_v := rfl
        calc R_v ^ (-(1 / 4 : ℝ)) ≤ (T' ^ (24 : ℝ)) ^ (-(1 / 4 : ℝ)) :=
              Real.rpow_le_rpow_of_nonpos (by positivity) hT24_le (by norm_num)
          _ = T' ^ (-6 : ℝ) := by rw [← Real.rpow_mul hT'_pos.le]; norm_num
      calc |(s + w).im| ^ p_exp / R_v ≤ (2 * R_v) ^ (3 / 4 : ℝ) / R_v := by gcongr
        _ = (2 : ℝ) ^ (3 / 4 : ℝ) * R_v ^ (-(1 / 4 : ℝ)) := h2
        _ ≤ (2 : ℝ) ^ (3 / 4 : ℝ) * T' ^ (-6 : ℝ) := by gcongr
    rw [norm_mul]
    calc ‖riemannZeta (s + w)‖ * ‖logPerronKernel M (2 * M) w‖
        ≤ (C_conv * |(s + w).im| ^ p_exp) * (48 * (M : ℝ) ^ x / ‖w‖) :=
          mul_le_mul hζ_w hker_w (norm_nonneg _) (by positivity)
      _ ≤ (C_conv * |(s + w).im| ^ p_exp) * (48 * (M : ℝ) ^ x / R_v) := by gcongr
      _ = 48 * C_conv * ((M : ℝ) ^ x * (|(s + w).im| ^ p_exp / R_v)) := by ring
      _ ≤ 48 * C_conv *
            (((M : ℝ) ^ (1 - σ₀) * T' ^ (1 : ℝ)) *
              ((2 : ℝ) ^ (3 / 4 : ℝ) * T' ^ (-6 : ℝ))) := by gcongr
      _ = 48 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv *
            ((M : ℝ) ^ (1 - σ₀) * (T' ^ (1 : ℝ) * T' ^ (-6 : ℝ))) := by ring
      _ ≤ 96 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by
            have hT_neg : T' ^ (1 : ℝ) * T' ^ (-6 : ℝ) ≤ 1 / |s.im| := by
              rw [← Real.rpow_add hT'_pos]
              calc T' ^ ((1 : ℝ) + -6) ≤ T' ^ (-1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by dsimp only [T']; linarith) (by norm_num)
                _ = 1 / T' := by rw [Real.rpow_neg_one, one_div]
                _ ≤ 1 / |s.im| := by gcongr
            have hle1 : 48 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv *
                  ((M : ℝ) ^ (1 - σ₀) * (T' ^ (1 : ℝ) * T' ^ (-6 : ℝ))) ≤
                48 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by
              calc 48 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv *
                    ((M : ℝ) ^ (1 - σ₀) * (T' ^ (1 : ℝ) * T' ^ (-6 : ℝ)))
                  ≤ 48 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv *
                      ((M : ℝ) ^ (1 - σ₀) * (1 / |s.im|)) := by gcongr
                _ = 48 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by ring
            have hnonneg :
                0 ≤ 48 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by
              positivity
            linarith
  · have hlen : |c - u_left| ≤ 2 := by
      rw [abs_of_nonneg (by linarith)]
      dsimp only [c, u_left]; linarith
    calc _ * |c - u_left| ≤ _ * 2 := by gcongr
      _ = 192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |s.im|) := by ring

/-- Quadratic vertical decay `‖logPerronKernel M₁ M₂ w‖ ≤ 108 * N ^ (w.re + 1) / w.im ^ 2`
for `1 ≤ N ≤ M₁ ≤ M₂ ≤ 2 * N`, `w.re ≤ 0`, and `w.im ≠ 0`. -/
private lemma norm_logPerronKernel_tail_le_neg {N M₁ M₂ : ℕ} (hN : 1 ≤ N)
    (hNM₁ : N ≤ M₁) (hM₁M₂ : M₁ ≤ M₂) (hM₂ : M₂ ≤ 2 * N)
    {w : ℂ} (hw0 : w.re ≤ 0) (him : w.im ≠ 0) :
    ‖logPerronKernel M₁ M₂ w‖ ≤ 108 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have him_sq : 0 < w.im ^ 2 := sq_pos_of_ne_zero him
  have hw_sq_ge : w.im ^ 2 ≤ ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith [sq_nonneg w.re]
  have hterm : ∀ M : ℕ, N ≤ M → M ≤ 2 * N →
      ‖((((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w) /
        (w ^ 2 * (Real.log (((M : ℝ) + 1) / (M : ℝ)) : ℂ))‖ ≤
      54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by
    intro M hNM hMN
    have hM1 : 1 ≤ M := by omega
    have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
    have hM1_pos : (0 : ℝ) < (M : ℝ) + 1 := by linarith
    have hl_pos := log_succ_div_pos hM1
    have hinv_le := inv_log_succ_div_le hM1
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hl_pos.le]
    have hM1_le : (M : ℝ) + 1 ≤ 3 * (N : ℝ) := by
      have : (M : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hMN
      have : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
      linarith
    have hM_pow_le : (M : ℝ) ^ w.re ≤ (N : ℝ) ^ w.re :=
      Real.rpow_le_rpow_of_nonpos hN_pos (Nat.cast_le.mpr hNM) hw0
    have hM1_pow_le : ((M : ℝ) + 1) ^ w.re ≤ (N : ℝ) ^ w.re :=
      (Real.rpow_le_rpow_of_nonpos hM_pos (by linarith) hw0).trans hM_pow_le
    have hnum : ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ ≤ 18 * (N : ℝ) ^ w.re := by
      refine (norm_sub_le _ _).trans ?_
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hM1_pos,
        Complex.norm_cpow_eq_rpow_re_of_pos hM_pos]
      have : 0 ≤ (N : ℝ) ^ w.re := Real.rpow_nonneg hN_pos.le _
      linarith
    have hsplit : (N : ℝ) ^ w.re * (N : ℝ) = (N : ℝ) ^ (w.re + 1) := by
      rw [Real.rpow_add hN_pos, Real.rpow_one]
    have hinv_le' : 1 / Real.log (((M : ℝ) + 1) / (M : ℝ)) ≤ (M : ℝ) + 1 := by
      rwa [one_div]
    calc ‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ /
          (‖w‖ ^ 2 * Real.log (((M : ℝ) + 1) / (M : ℝ)))
        = (‖(((M : ℝ) + 1 : ℝ) : ℂ) ^ w - (M : ℂ) ^ w‖ / ‖w‖ ^ 2) *
            (1 / Real.log (((M : ℝ) + 1) / (M : ℝ))) := by ring
      _ ≤ (18 * (N : ℝ) ^ w.re / w.im ^ 2) * ((M : ℝ) + 1) := by gcongr
      _ ≤ (18 * (N : ℝ) ^ w.re / w.im ^ 2) * (3 * (N : ℝ)) := by gcongr
      _ = 54 * ((N : ℝ) ^ w.re * (N : ℝ)) / w.im ^ 2 := by ring
      _ = 54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by rw [hsplit]
  rw [logPerronKernel_def]
  refine (norm_sub_le _ _).trans ?_
  have h1 := hterm M₂ (hNM₁.trans hM₁M₂) hM₂
  have h2 := hterm M₁ hNM₁ (hM₁M₂.trans hM₂)
  calc _ ≤ 54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 + 54 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 :=
        add_le_add h1 h2
    _ = 108 * (N : ℝ) ^ (w.re + 1) / w.im ^ 2 := by ring

/-- Left vertical segment bound on `Re w = α - σ₀`, `y ∈ [-R_v, R_v]`,
splitting at `|y| = 4 * T`. -/
private lemma short_perron_left_vert {M₁_bd : ℝ} (hM₁_bd_pos : 0 < M₁_bd)
    (hzeta_near1 : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → |z.im| ≤ 1 →
      ‖riemannZeta z‖ ≤ M₁_bd * (1 - z.re)⁻¹)
    {M : ℕ} (hM : 1 ≤ M) {α σ₀ T μ_α ε₂ C_μ : ℝ}
    (hα0 : 0 ≤ α) (hασ : α < σ₀) (hσ1 : σ₀ ≤ 1) (hMT : (M : ℝ) ≤ 2 * T) (hT2 : 2 ≤ T)
    (hμα0 : 0 ≤ μ_α) (hμα_half : μ_α ≤ 1 / 2) (hε₂0 : 0 < ε₂) (hε₂_qtr : ε₂ ≤ 1 / 4)
    (hC_μ : 1 ≤ C_μ)
    (hζ_bd : ∀ τ : ℝ, 1 ≤ |τ| → ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * |τ| ^ (μ_α + ε₂))
    {s : ℂ} (hs_re : s.re = σ₀) (hs_im2T : |s.im| ≤ 2 * T)
    {K_ent : ℂ → ℂ} (hK_diff : Differentiable ℂ K_ent)
    (hK_eq : ∀ w : ℂ, w ≠ 0 → logPerronKernel M (2 * M) w = K_ent w) :
    let u_left : ℝ := α - σ₀
    let R_v : ℝ := 2 * (2 * T) ^ 24
    let f : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * logPerronKernel M (2 * M) w
    ‖∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
      (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log (2 * T)) + 6912) *
        (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
        ((M : ℝ) ^ (α - σ₀) * (2 * T) ^ (μ_α + ε₂)) := by
  intro u_left R_v f
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have h1a_pos : 0 < 1 - α := by linarith
  have h1_le_1a : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1a_pos).mpr (by linarith)
  have hσα_pos : 0 < σ₀ - α := by linarith
  have h1_le_σα : 1 ≤ (σ₀ - α)⁻¹ := (one_le_inv₀ hσα_pos).mpr (by linarith)
  let T' : ℝ := 2 * T
  have hT'_pos : 0 < T' := by dsimp only [T']; linarith
  have hlogT'_ge1 : 1 ≤ Real.log T' := by
    have h2e : Real.exp 1 ≤ T' := by dsimp only [T']; linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T' := Real.log_le_log (Real.exp_pos 1) h2e
  have hu_neg : u_left < 0 := by dsimp only [u_left]; linarith
  have hu_le2 : u_left ≤ 2 := by linarith
  have hRv_ge_2T' : 2 * T' ≤ R_v := by
    have : T' ≤ T' ^ 24 := by
      conv_lhs => rw [← pow_one T']
      exact pow_le_pow_right₀ (by dsimp only [T']; linarith) (by omega)
    dsimp only [R_v, T']; linarith
  have hRv_pos : 0 < R_v := by linarith
  let f_ent : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * K_ent w
  have hf_eq_ent : ∀ w : ℂ, w ≠ 0 → f w = f_ent w := fun w hw ↦ by
    dsimp only [f, f_ent]; rw [hK_eq w hw]
  have hf_u_cont : Continuous (fun y : ℝ ↦ f ((u_left : ℂ) + (y : ℂ) * I)) := by
    have heq : (fun y : ℝ ↦ f ((u_left : ℂ) + (y : ℂ) * I)) =
        fun y : ℝ ↦ f_ent ((u_left : ℂ) + (y : ℂ) * I) := by
      ext y; exact hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
    rw [heq]
    refine Continuous.mul ?_ (hK_diff.continuous.comp (by fun_prop))
    refine differentiableOn_riemannZeta.continuousOn.comp_continuous (by fun_prop) fun y h1 ↦ ?_
    have := congrArg Complex.re h1; simp [hs_re, u_left] at this; linarith
  have hsplit1 : (∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) =
      (∫ y : ℝ in (-R_v)..(-(2 * T')), f ((u_left : ℂ) + (y : ℂ) * I)) +
      ((∫ y : ℝ in (-(2 * T'))..(2 * T'), f ((u_left : ℂ) + (y : ℂ) * I)) +
       ∫ y : ℝ in (2 * T')..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
          (hf_u_cont.intervalIntegrable (-R_v) (-(2 * T')))
          (hf_u_cont.intervalIntegrable (-(2 * T')) R_v),
        ← intervalIntegral.integral_add_adjacent_intervals
          (hf_u_cont.intervalIntegrable (-(2 * T')) (2 * T'))
          (hf_u_cont.intervalIntegrable (2 * T') R_v)]
  -- Outer parts `[-R_v, -2T']` and `[2T', R_v]`
  have hdom_out : ∀ y : ℝ, 2 * T' ≤ |y| →
      ‖f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
        864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1) * (|y| ^ (μ_α + ε₂ - 2)) := by
    intro y hy
    have hy_pos : 0 < |y| := by linarith
    have hy_ne : y ≠ 0 := abs_pos.mp hy_pos
    let w : ℂ := (u_left : ℂ) + (y : ℂ) * I
    have hw_re : w.re = u_left := by simp [w]
    have hw_im : w.im = y := by simp [w]
    have hsw_re : (s + w).re = α := by simp [hs_re, hw_re, u_left]
    have hsw_im : (s + w).im = s.im + y := by simp [hw_im]
    have hty_lo : 1 ≤ |s.im + y| := by
      have h1 : |y| ≤ |s.im| + |s.im + y| := by
        calc |y| = |(s.im + y) - s.im| := by ring_nf
          _ ≤ |s.im + y| + |s.im| := abs_sub _ _
          _ = |s.im| + |s.im + y| := add_comm _ _
      have hs_le : |s.im| ≤ T' := hs_im2T
      dsimp only [T'] at hy hs_le; linarith [hT2]
    have hty_hi : |s.im + y| ≤ 2 * |y| := by
      have hs_le : |s.im| ≤ T' := hs_im2T
      calc |s.im + y| ≤ |s.im| + |y| := abs_add_le _ _
        _ ≤ |y| + |y| := add_le_add (by linarith) le_rfl
        _ = 2 * |y| := by ring
    have hζ_out := hζ_bd (s.im + y) hty_lo
    have hsw_eq : s + w = (α : ℂ) + ((s.im + y : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp [hsw_re, hsw_im]
    have h2_pow : (2 : ℝ) ^ (μ_α + ε₂) ≤ 2 := by
      calc (2 : ℝ) ^ (μ_α + ε₂) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
        _ = 2 := Real.rpow_one 2
    have hζ_le : ‖riemannZeta (s + w)‖ ≤ 2 * C_μ * |y| ^ (μ_α + ε₂) := by
      rw [hsw_eq]
      calc ‖riemannZeta ((α : ℂ) + ((s.im + y : ℝ) : ℂ) * I)‖
          ≤ C_μ * |s.im + y| ^ (μ_α + ε₂) := hζ_out
        _ ≤ C_μ * (2 * |y|) ^ (μ_α + ε₂) := by gcongr
        _ = C_μ * ((2 : ℝ) ^ (μ_α + ε₂) * |y| ^ (μ_α + ε₂)) := by
            rw [Real.mul_rpow zero_le_two hy_pos.le]
        _ ≤ C_μ * (2 * |y| ^ (μ_α + ε₂)) := by gcongr
        _ = 2 * C_μ * |y| ^ (μ_α + ε₂) := by ring
    have hker := norm_logPerronKernel_tail_le_neg hM le_rfl (by omega) le_rfl (w := w)
      (by rw [hw_re]; exact hu_neg.le) (by rw [hw_im]; exact hy_ne)
    rw [hw_re, hw_im] at hker
    have hrpow_comb : |y| ^ (μ_α + ε₂) * (1 / y ^ 2) = |y| ^ (μ_α + ε₂ - 2) := by
      rw [one_div, ← sq_abs y, ← Real.rpow_natCast |y| 2,
        ← Real.rpow_neg hy_pos.le, ← Real.rpow_add hy_pos]
      congr 1
    dsimp only [f]
    rw [norm_mul]
    calc ‖riemannZeta (s + w)‖ * ‖logPerronKernel M (2 * M) w‖
        ≤ (2 * C_μ * |y| ^ (μ_α + ε₂)) * (108 * (M : ℝ) ^ (u_left + 1) / y ^ 2) :=
          mul_le_mul hζ_le hker (norm_nonneg _) (by positivity)
      _ = 216 * C_μ * (M : ℝ) ^ (α - σ₀ + 1) * (|y| ^ (μ_α + ε₂) * (1 / y ^ 2)) := by
          dsimp only [u_left]; ring
      _ ≤ 864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1) * (|y| ^ (μ_α + ε₂ - 2)) := by
          rw [hrpow_comb]
          have hnn : 0 ≤ C_μ * (M : ℝ) ^ (α - σ₀ + 1) * |y| ^ (μ_α + ε₂ - 2) := by positivity
          linarith [show 216 * C_μ * (M : ℝ) ^ (α - σ₀ + 1) * |y| ^ (μ_α + ε₂ - 2) =
            216 * (C_μ * (M : ℝ) ^ (α - σ₀ + 1) * |y| ^ (μ_α + ε₂ - 2)) by ring,
            show 864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1) * |y| ^ (μ_α + ε₂ - 2) =
            864 * (C_μ * (M : ℝ) ^ (α - σ₀ + 1) * |y| ^ (μ_α + ε₂ - 2)) by ring]
  have hint_p_le : (∫ y : ℝ in (2 * T')..R_v, y ^ (μ_α + ε₂ - 2)) ≤ 4 * T' ^ (μ_α + ε₂ - 1) := by
    rw [integral_rpow (Or.inr ⟨by linarith [hμα_half, hε₂_qtr],
      fun h0 ↦ by rw [Set.uIcc_of_le hRv_ge_2T'] at h0; linarith [h0.1]⟩)]
    have h1_sub_pos : 0 < 1 - (μ_α + ε₂) := by linarith
    have hden_eq : μ_α + ε₂ - 2 + 1 = -(1 - (μ_α + ε₂)) := by ring
    rw [hden_eq, div_neg]
    have hnum_le : (2 * T') ^ (-(1 - (μ_α + ε₂))) - R_v ^ (-(1 - (μ_α + ε₂))) ≤
        (2 * T') ^ (-(1 - (μ_α + ε₂))) := by
      have : 0 ≤ R_v ^ (-(1 - (μ_α + ε₂))) := Real.rpow_nonneg hRv_pos.le _
      linarith
    have h2T_le_T : (2 * T') ^ (-(1 - (μ_α + ε₂))) ≤ T' ^ (-(1 - (μ_α + ε₂))) :=
      Real.rpow_le_rpow_of_nonpos hT'_pos (by linarith) (by linarith)
    have hdiv_le : ((2 * T') ^ (-(1 - (μ_α + ε₂))) - R_v ^ (-(1 - (μ_α + ε₂)))) / (1 - (μ_α + ε₂)) ≤
        T' ^ (-(1 - (μ_α + ε₂))) / (1 / 4) := by
      calc _ ≤ (2 * T') ^ (-(1 - (μ_α + ε₂))) / (1 - (μ_α + ε₂)) := by gcongr
        _ ≤ T' ^ (-(1 - (μ_α + ε₂))) / (1 - (μ_α + ε₂)) := by gcongr
        _ ≤ T' ^ (-(1 - (μ_α + ε₂))) / (1 / 4) :=
            div_le_div_of_nonneg_left (Real.rpow_nonneg hT'_pos.le _) (by norm_num) (by linarith)
    have heq_t : T' ^ (-(1 - (μ_α + ε₂))) / (1 / 4) = 4 * T' ^ (μ_α + ε₂ - 1) := by
      have : -(1 - (μ_α + ε₂)) = μ_α + ε₂ - 1 := by ring
      rw [this]; ring
    rw [← neg_div, neg_sub]
    linarith
  have hM_comb : (M : ℝ) ^ (α - σ₀ + 1) * T' ^ (μ_α + ε₂ - 1) ≤
      (M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂) := by
    have h1 : (M : ℝ) ^ (α - σ₀ + 1) = (M : ℝ) ^ (α - σ₀) * (M : ℝ) := by
      rw [Real.rpow_add hM_pos, Real.rpow_one]
    have h2 : T' * T' ^ (μ_α + ε₂ - 1) = T' ^ (μ_α + ε₂) := by
      conv_lhs => lhs; rw [← Real.rpow_one T']
      rw [← Real.rpow_add hT'_pos]; congr 1; ring
    rw [h1]
    calc (M : ℝ) ^ (α - σ₀) * (M : ℝ) * T' ^ (μ_α + ε₂ - 1)
        ≤ (M : ℝ) ^ (α - σ₀) * T' * T' ^ (μ_α + ε₂ - 1) := by gcongr
      _ = (M : ℝ) ^ (α - σ₀) * (T' * T' ^ (μ_α + ε₂ - 1)) := by ring
      _ = (M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂) := by rw [h2]
  have hout_pos : ‖∫ y : ℝ in (2 * T')..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
      3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by
    have hcont_p : ContinuousOn (fun y : ℝ ↦ y ^ (μ_α + ε₂ - 2)) (Set.uIcc (2 * T') R_v) := by
      rw [Set.uIcc_of_le hRv_ge_2T']
      exact fun y hy ↦
        (Real.continuousAt_rpow_const y _ (Or.inl (by linarith [hy.1]))).continuousWithinAt
    calc ‖∫ y : ℝ in (2 * T')..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y : ℝ in (2 * T')..R_v, ‖f ((u_left : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hRv_ge_2T'
      _ ≤ ∫ y : ℝ in (2 * T')..R_v,
            (864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1)) * y ^ (μ_α + ε₂ - 2) := by
          refine intervalIntegral.integral_mono_on hRv_ge_2T'
            (hf_u_cont.norm.intervalIntegrable (2 * T') R_v)
            (hcont_p.const_mul _).intervalIntegrable fun y hy ↦ ?_
          have hy_pos : 0 < y := by linarith [hy.1]
          simpa [abs_of_pos hy_pos, mul_assoc] using
            hdom_out y (by rw [abs_of_pos hy_pos]; exact hy.1)
      _ = (864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1)) * ∫ y : ℝ in (2 * T')..R_v, y ^ (μ_α + ε₂ - 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1)) * (4 * T' ^ (μ_α + ε₂ - 1)) := by gcongr
      _ = 3456 * C_μ * ((M : ℝ) ^ (α - σ₀ + 1) * T' ^ (μ_α + ε₂ - 1)) := by ring
      _ ≤ 3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by gcongr
  have hout_neg : ‖∫ y : ℝ in (-R_v)..(-(2 * T')), f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
      3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by
    have hcont_n :
        ContinuousOn (fun y : ℝ ↦ (-y) ^ (μ_α + ε₂ - 2)) (Set.uIcc (-R_v) (-(2 * T'))) := by
      rw [Set.uIcc_of_le (by linarith)]
      exact fun y hy ↦
        ((Real.continuousAt_rpow_const (-y) _ (Or.inl (by linarith [hy.2]))).comp
          continuous_neg.continuousAt).continuousWithinAt
    have hint_n : (∫ y : ℝ in (-R_v)..(-(2 * T')), (-y) ^ (μ_α + ε₂ - 2)) =
        ∫ y : ℝ in (2 * T')..R_v, y ^ (μ_α + ε₂ - 2) := by
      simpa using intervalIntegral.integral_comp_neg (fun y : ℝ ↦ y ^ (μ_α + ε₂ - 2))
        (a := -R_v) (b := -(2 * T'))
    calc ‖∫ y : ℝ in (-R_v)..(-(2 * T')), f ((u_left : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y : ℝ in (-R_v)..(-(2 * T')), ‖f ((u_left : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ y : ℝ in (-R_v)..(-(2 * T')),
            (864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1)) * (-y) ^ (μ_α + ε₂ - 2) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hf_u_cont.norm.intervalIntegrable (-R_v) (-(2 * T')))
            (hcont_n.const_mul _).intervalIntegrable fun y hy ↦ ?_
          have hy_neg : y < 0 := lt_of_le_of_lt hy.2 (by linarith)
          have habs : |y| = -y := abs_of_neg hy_neg
          simpa [habs, mul_assoc] using hdom_out y (by rw [habs]; linarith [hy.2])
      _ = (864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1)) *
            ∫ y : ℝ in (-R_v)..(-(2 * T')), (-y) ^ (μ_α + ε₂ - 2) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (864 * C_μ * (M : ℝ) ^ (α - σ₀ + 1)) * (4 * T' ^ (μ_α + ε₂ - 1)) := by
          rw [hint_n]; gcongr
      _ = 3456 * C_μ * ((M : ℝ) ^ (α - σ₀ + 1) * T' ^ (μ_α + ε₂ - 1)) := by ring
      _ ≤ 3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by gcongr
  have htri : ‖∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
      ‖∫ y : ℝ in (-R_v)..(-(2 * T')), f ((u_left : ℂ) + (y : ℂ) * I)‖ +
      (‖∫ y : ℝ in (-(2 * T'))..(2 * T'), f ((u_left : ℂ) + (y : ℂ) * I)‖ +
       ‖∫ y : ℝ in (2 * T')..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖) := by
    rw [hsplit1]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
  have hinner_bd' : ‖∫ y : ℝ in (-(2 * T'))..(2 * T'), f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
      (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') *
        (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
        ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by
    let Z_in : ℝ := (1 - α)⁻¹ * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) * T' ^ (μ_α + ε₂)
    have hZ_in_pos : 0 < Z_in := by positivity
    have hcont_d : Continuous (fun y : ℝ ↦ (1 : ℝ) / (σ₀ - α + |y|)) :=
      Continuous.div continuous_const
        (continuous_const.add continuous_abs) fun y ↦ by linarith [abs_nonneg y]
    have hdom_in2 : ∀ y ∈ Set.Icc (-(2 * T')) (2 * T'),
        ‖f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
          (384 * Z_in * (M : ℝ) ^ (α - σ₀)) * ((1 : ℝ) / (σ₀ - α + |y|)) := by
      intro y hy
      let w : ℂ := (u_left : ℂ) + (y : ℂ) * I
      have hw_ne : w ≠ 0 := fun h0 ↦ by
        have := congrArg Complex.re h0; simp [w] at this; linarith
      have hw_re : w.re = u_left := by simp [w]
      have hw_im : w.im = y := by simp [w]
      have hw_norm_lo : (σ₀ - α + |y|) / 2 ≤ ‖w‖ := by
        have h1 : σ₀ - α ≤ ‖w‖ := by
          calc σ₀ - α = |w.re| := by rw [hw_re, abs_of_neg hu_neg]; dsimp only [u_left]; ring
            _ ≤ ‖w‖ := Complex.abs_re_le_norm w
        have h2 : |y| ≤ ‖w‖ := by
          calc |y| = |w.im| := by rw [hw_im]
            _ ≤ ‖w‖ := Complex.abs_im_le_norm w
        linarith
      have hker := norm_logPerronKernel_le hM le_rfl (by omega) le_rfl hw_ne
        (by rw [hw_re]; linarith)
      rw [hw_re] at hker
      have hsw_re : (s + w).re = α := by simp [hs_re, hw_re, u_left]
      have hsw_im : (s + w).im = s.im + y := by simp [hw_im]
      have hζ_in : ‖riemannZeta (s + w)‖ ≤ 4 * Z_in := by
        by_cases h1 : 1 ≤ |s.im + y|
        · have hζ1 := hζ_bd (s.im + y) h1
          have hsw_eq : s + w = (α : ℂ) + ((s.im + y : ℝ) : ℂ) * I := by
            apply Complex.ext <;> simp [hsw_re, hsw_im]
          rw [hsw_eq]
          have hty_le : |s.im + y| ≤ 4 * T' := by
            calc |s.im + y| ≤ |s.im| + |y| := abs_add_le _ _
              _ ≤ T' + 2 * T' := add_le_add hs_im2T (abs_le.mpr hy)
              _ ≤ 4 * T' := by linarith
          have hpow_le :
              |s.im + y| ^ (μ_α + ε₂) ≤ 4 * ((2 : ℝ) ^ (μ_α + ε₂) * T' ^ (μ_α + ε₂)) := by
            have h4le : (4 : ℝ) ^ (μ_α + ε₂) ≤ 4 :=
              (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
                (Real.rpow_one 4)
            have h2ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (μ_α + ε₂) :=
              Real.one_le_rpow one_le_two (by positivity)
            calc |s.im + y| ^ (μ_α + ε₂) ≤ (4 * T') ^ (μ_α + ε₂) :=
                  Real.rpow_le_rpow (abs_nonneg _) hty_le (by positivity)
              _ = (4 : ℝ) ^ (μ_α + ε₂) * T' ^ (μ_α + ε₂) :=
                  Real.mul_rpow (by norm_num) hT'_pos.le
              _ ≤ (4 * (2 : ℝ) ^ (μ_α + ε₂)) * T' ^ (μ_α + ε₂) := by gcongr; linarith
              _ = 4 * ((2 : ℝ) ^ (μ_α + ε₂) * T' ^ (μ_α + ε₂)) := by ring
          have hbase_le : C_μ * (2 : ℝ) ^ (μ_α + ε₂) ≤
              (1 - α)⁻¹ * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) := by
            have hM_nn : 0 ≤ M₁_bd := hM₁_bd_pos.le
            calc C_μ * (2 : ℝ) ^ (μ_α + ε₂)
                = 1 * (0 + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) := by ring
              _ ≤ (1 - α)⁻¹ * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) := by gcongr
          calc ‖riemannZeta ((α : ℂ) + ((s.im + y : ℝ) : ℂ) * I)‖
              ≤ C_μ * |s.im + y| ^ (μ_α + ε₂) := hζ1
            _ ≤ C_μ * (4 * ((2 : ℝ) ^ (μ_α + ε₂) * T' ^ (μ_α + ε₂))) := by gcongr
            _ = 4 * ((C_μ * (2 : ℝ) ^ (μ_α + ε₂)) * T' ^ (μ_α + ε₂)) := by ring
            _ ≤ 4 * Z_in := by
                dsimp only [Z_in]
                gcongr
        · push Not at h1
          have hζ0 := hzeta_near1 (s + w) (by rw [hsw_re]; exact hα0)
            (by rw [hsw_re]; linarith) (by rw [hsw_im]; exact h1.le)
          rw [hsw_re] at hζ0
          have h1_le_T' : (1 : ℝ) ≤ T' ^ (μ_α + ε₂) :=
            Real.one_le_rpow (by dsimp only [T']; linarith) (by positivity)
          have hle_Z : M₁_bd * (1 - α)⁻¹ ≤ Z_in := by
            have hC2_nn : 0 ≤ C_μ * (2 : ℝ) ^ (μ_α + ε₂) := by positivity
            dsimp only [Z_in]
            calc M₁_bd * (1 - α)⁻¹ = (1 - α)⁻¹ * (M₁_bd + 0) * 1 := by ring
              _ ≤ (1 - α)⁻¹ * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) * T' ^ (μ_α + ε₂) := by gcongr
          linarith
      dsimp only [f]
      rw [norm_mul]
      calc ‖riemannZeta (s + w)‖ * ‖logPerronKernel M (2 * M) w‖
          ≤ (4 * Z_in) * (48 * (M : ℝ) ^ u_left / ‖w‖) :=
            mul_le_mul hζ_in hker (norm_nonneg _) (by positivity)
        _ ≤ (4 * Z_in) * (48 * (M : ℝ) ^ u_left / ((σ₀ - α + |y|) / 2)) := by gcongr
        _ = (384 * Z_in * (M : ℝ) ^ (α - σ₀)) * ((1 : ℝ) / (σ₀ - α + |y|)) := by
            dsimp only [u_left]; field_simp; ring
    have hint_denom2 : (∫ y : ℝ in (-(2 * T'))..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|)) ≤
        4 * ((σ₀ - α)⁻¹ + 1 + Real.log T') := by
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.intervalIntegrable (-(2 * T')) 0) (hcont_d.intervalIntegrable 0 (2 * T'))]
      have hpos_int : (∫ y : ℝ in (0 : ℝ)..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|)) ≤
          2 * ((σ₀ - α)⁻¹ + 1 + Real.log T') := by
        have hsplit01 : (∫ y : ℝ in (0 : ℝ)..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|)) =
            (∫ y : ℝ in (0 : ℝ)..1, (1 : ℝ) / (σ₀ - α + |y|)) +
            ∫ y : ℝ in (1 : ℝ)..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|) :=
          (intervalIntegral.integral_add_adjacent_intervals
            (hcont_d.intervalIntegrable 0 1) (hcont_d.intervalIntegrable 1 (2 * T'))).symm
        have h01 : (∫ y : ℝ in (0 : ℝ)..1, (1 : ℝ) / (σ₀ - α + |y|)) ≤ (σ₀ - α)⁻¹ := by
          refine (intervalIntegral.integral_mono_on zero_le_one
            (hcont_d.intervalIntegrable 0 1)
            (intervalIntegrable_const (c := (σ₀ - α)⁻¹)) fun y _ ↦ ?_).trans_eq ?_
          · rw [one_div]; exact inv_anti₀ hσα_pos (by linarith [abs_nonneg y])
          · simp
        have h1T : (∫ y : ℝ in (1 : ℝ)..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|)) ≤
            1 + Real.log T' := by
          have hcont_inv : ContinuousOn (fun y : ℝ ↦ y⁻¹) (Set.uIcc 1 (2 * T')) := by
            rw [Set.uIcc_of_le (by dsimp only [T']; linarith)]
            exact fun y hy ↦ (continuousAt_inv₀ (by linarith [hy.1])).continuousWithinAt
          have hle_log2T : (∫ y : ℝ in (1 : ℝ)..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|)) ≤
              Real.log (2 * T') := by
            refine (intervalIntegral.integral_mono_on (by dsimp only [T']; linarith)
              (hcont_d.intervalIntegrable 1 (2 * T'))
              (hcont_inv.intervalIntegrable) fun y hy ↦ ?_).trans_eq ?_
            · rw [one_div, abs_of_pos (by linarith [hy.1])]
              exact inv_anti₀ (by linarith [hy.1]) (by linarith)
            · rw [integral_inv (fun h0 ↦ by
                rw [Set.uIcc_of_le (by dsimp only [T']; linarith)] at h0; linarith [h0.1]), div_one]
          have hlog2 : Real.log 2 ≤ 1 := by
            calc Real.log 2 ≤ 2 - 1 := Real.log_le_sub_one_of_pos zero_lt_two
              _ = 1 := by norm_num
          rw [Real.log_mul two_ne_zero hT'_pos.ne'] at hle_log2T
          linarith
        have hpos_sa : 0 ≤ (σ₀ - α)⁻¹ := by positivity
        linarith
      have hneg_int : (∫ y : ℝ in (-(2 * T'))..0, (1 : ℝ) / (σ₀ - α + |y|)) =
          ∫ y : ℝ in (0 : ℝ)..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|) := by
        simpa using intervalIntegral.integral_comp_neg
          (fun y : ℝ ↦ (1 : ℝ) / (σ₀ - α + |y|)) (a := -(2 * T')) (b := (0 : ℝ))
      linarith
    calc ‖∫ y : ℝ in (-(2 * T'))..(2 * T'), f ((u_left : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ y : ℝ in (-(2 * T'))..(2 * T'), ‖f ((u_left : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ y : ℝ in (-(2 * T'))..(2 * T'),
            (384 * Z_in * (M : ℝ) ^ (α - σ₀)) * ((1 : ℝ) / (σ₀ - α + |y|)) :=
          intervalIntegral.integral_mono_on (by linarith)
            (hf_u_cont.norm.intervalIntegrable (-(2 * T')) (2 * T'))
            ((continuous_const.mul hcont_d).intervalIntegrable (-(2 * T')) (2 * T')) hdom_in2
      _ = (384 * Z_in * (M : ℝ) ^ (α - σ₀)) *
            ∫ y : ℝ in (-(2 * T'))..(2 * T'), (1 : ℝ) / (σ₀ - α + |y|) :=
          intervalIntegral.integral_const_mul _ _
      _ ≤ (384 * Z_in * (M : ℝ) ^ (α - σ₀)) * (4 * ((σ₀ - α)⁻¹ + 1 + Real.log T')) := by
          gcongr
      _ = (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') *
            (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
            ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by
          dsimp only [Z_in]; ring
  exact htri.trans (by
    have hpos : 0 ≤ (M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂) := by positivity
    have h2pow_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (μ_α + ε₂) :=
      Real.one_le_rpow one_le_two (by positivity)
    have h1 : 3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) +
        3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) ≤
        (1 - α)⁻¹ * (6912 * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
          ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by
      have hM_nn : 0 ≤ M₁_bd := hM₁_bd_pos.le
      calc 3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) +
            3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))
          = 1 * (6912 * (0 + C_μ * 1) *
              ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by ring
        _ ≤ (1 - α)⁻¹ * (6912 * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
              ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by gcongr
    have hpos_m : 0 ≤ (1 - α)⁻¹ * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
        ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by positivity
    calc ‖∫ y : ℝ in (-R_v)..(-(2 * T')), f ((u_left : ℂ) + (y : ℂ) * I)‖ +
          (‖∫ y : ℝ in (-(2 * T'))..(2 * T'), f ((u_left : ℂ) + (y : ℂ) * I)‖ +
           ‖∫ y : ℝ in (2 * T')..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖)
        ≤ 3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) +
            ((1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') *
              (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
              ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) +
             3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by
          gcongr
      _ = (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') *
            (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
            ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) +
          (3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) +
           3456 * C_μ * ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by ring
      _ ≤ (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') *
            (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
            ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) +
          (1 - α)⁻¹ * (6912 * (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
            ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))) := by gcongr
      _ = (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log (2 * T)) + 6912) *
            (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
            ((M : ℝ) ^ (α - σ₀) * (2 * T) ^ (μ_α + ε₂)) := by
          dsimp only [T']; ring)

/-- Short-range (`M ≤ 2 * T`) smoothed Perron contour shift with tall vertical cutoff
`R_v = 2 * (2 * T) ^ 24`: isolates the pole residue `O(M^{1 - σ₀} / |t|)` and bounds the
left vertical integral on `Re w = α - σ₀` by splitting at `|y| = 2 * T` (`\eqref{eq:3.4}`). -/
public theorem perron_contour_bound_short :
    ∃ C_short : ℝ, 0 < C_short ∧ ∀ {M : ℕ}, 1 ≤ M → ∀ {α σ₀ T μ_α ε₂ C_μ : ℝ},
      0 ≤ α → α < σ₀ → σ₀ ≤ 1 → (M : ℝ) ≤ 2 * T → 2 ≤ T →
      0 ≤ μ_α → μ_α ≤ 1 / 2 → 0 < ε₂ → ε₂ ≤ 1 / 4 → 1 ≤ C_μ →
      (∀ τ : ℝ, 1 ≤ |τ| → ‖riemannZeta ((α : ℂ) + (τ : ℂ) * I)‖ ≤ C_μ * |τ| ^ (μ_α + ε₂)) →
      ∀ {s : ℂ}, s.re = σ₀ → 1 ≤ |s.im| → |s.im| ≤ 2 * T →
        ‖∑ n ∈ Finset.Ioc M (2 * M), (n : ℂ) ^ (-s)‖ ≤
          C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ *
            ((M : ℝ) ^ (1 - σ₀) / |s.im| +
              (M : ℝ) ^ (α - σ₀) * C_μ * (2 * T) ^ (μ_α + ε₂) * (1 + Real.log (2 * T))) := by
  obtain ⟨C_conv, hC_conv, hconv⟩ := exists_norm_riemannZeta_convexity_strip
  have hcomp : IsCompact (Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2) :=
    isCompact_Icc.reProdIm isCompact_Icc
  obtain ⟨M₀, hM₀⟩ := hcomp.exists_bound_of_continuousOn
    differentiable_riemannZeta₁.continuous.continuousOn
  let M₁_bd : ℝ := max 1 M₀
  have hM₁_bd_pos : 0 < M₁_bd := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hzeta_near1 : ∀ z : ℂ, 0 ≤ z.re → z.re < 1 → |z.im| ≤ 1 →
      ‖riemannZeta z‖ ≤ M₁_bd * (1 - z.re)⁻¹ := by
    intro z hz0 hz1 hzim
    have hz_ne1 : z ≠ 1 := fun h1 ↦ by rw [h1, one_re] at hz1; linarith
    have hz_mem : z ∈ Set.Icc (0 : ℝ) 1 ×ℂ Set.Icc (-2 : ℝ) 2 := by
      refine ⟨⟨hz0, hz1.le⟩, ?_⟩
      change z.im ∈ Set.Icc (-2 : ℝ) 2
      have := abs_le.mp hzim
      constructor <;> linarith
    have hz1_eq : riemannZeta z = riemannZeta₁ z / (z - 1) := by
      rw [riemannZeta_eq_inv_sub_mul hz_ne1]; ring
    have hz1_norm : 1 - z.re ≤ ‖z - 1‖ := by
      calc 1 - z.re = |(z - 1).re| := by
            simp only [sub_re, one_re, abs_of_neg (by linarith : z.re - 1 < 0)]; ring
        _ ≤ ‖z - 1‖ := Complex.abs_re_le_norm (z - 1)
    rw [hz1_eq, norm_div]
    calc ‖riemannZeta₁ z‖ / ‖z - 1‖ ≤ M₀ / (1 - z.re) :=
          div_le_div₀ ((norm_nonneg _).trans (hM₀ z hz_mem)) (hM₀ z hz_mem) (by linarith) hz1_norm
      _ ≤ M₁_bd / (1 - z.re) :=
          div_le_div_of_nonneg_right (le_max_right _ _) (by linarith)
      _ = M₁_bd * (1 - z.re)⁻¹ := div_eq_mul_inv _ _
  let C_short : ℝ :=
    40000 + 2000 * C_conv + 20000 * M₁_bd + 1000 * (2 : ℝ) ^ (3 / 4 : ℝ)
  refine ⟨C_short, by positivity, ?_⟩
  intro M hM α σ₀ T μ_α ε₂ C_μ hα0 hασ hσ1 hMT hT2 hμα0 hμα_half hε₂0 hε₂_qtr hC_μ hζ_bd
    s hs_re hs_im1 hs_im2T
  have h1a_pos : 0 < 1 - α := by linarith
  have h1_le_1a : 1 ≤ (1 - α)⁻¹ := (one_le_inv₀ h1a_pos).mpr (by linarith)
  have hσα_pos : 0 < σ₀ - α := by linarith
  have h1_le_σα : 1 ≤ (σ₀ - α)⁻¹ := (one_le_inv₀ hσα_pos).mpr (by linarith)
  let T' : ℝ := 2 * T
  have hT'_pos : 0 < T' := by dsimp only [T']; linarith
  have hlogT'_ge1 : 1 ≤ Real.log T' := by
    have h2e : Real.exp 1 ≤ T' := by dsimp only [T']; linarith [Real.exp_one_lt_d9]
    calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
      _ ≤ Real.log T' := Real.log_le_log (Real.exp_pos 1) h2e
  let t : ℝ := s.im
  have ht_lo : 1 ≤ |t| := hs_im1
  have ht_hi : |t| ≤ T' := hs_im2T
  have ht_pos : 0 < |t| := by linarith
  let c : ℝ := 1 - σ₀ + 1 / 48
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hc2 : c ≤ 2 := by dsimp only [c]; linarith
  have hcs : 1 < s.re + c := by rw [hs_re]; dsimp only [c]; linarith
  let u_left : ℝ := α - σ₀
  have hu_neg : u_left < 0 := by dsimp only [u_left]; linarith
  let R_v : ℝ := 2 * T' ^ 24
  have hRv_ge_2T' : 2 * T' ≤ R_v := by
    have : T' ≤ T' ^ 24 := by
      conv_lhs => rw [← pow_one T']
      exact pow_le_pow_right₀ (by dsimp only [T']; linarith) (by omega)
    dsimp only [R_v]; linarith
  have hRv_pos : 0 < R_v := by linarith
  let f : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * logPerronKernel M (2 * M) w
  obtain ⟨K_ent, hK_diff, hK_eq⟩ := exists_entire_logPerronKernel hM (by omega : 1 ≤ 2 * M)
  let f_ent : ℂ → ℂ := fun w ↦ riemannZeta (s + w) * K_ent w
  have hf_eq_ent : ∀ w : ℂ, w ≠ 0 → f w = f_ent w := fun w hw ↦ by
    dsimp only [f, f_ent]; rw [hK_eq w hw]
  have hperron := sum_Ioc_cpow_neg_eq_log_perron hM (by omega : M ≤ 2 * M) s hc0 hcs
  obtain ⟨hsplit_all, htail_norm⟩ :=
    short_perron_right_tail hM (by linarith : 0 ≤ σ₀) hσ1 hMT hT2 hs_re hs_im1 hs_im2T hK_diff hK_eq
  have hhoriz_bd : ∀ y0 : ℝ, |y0| = R_v →
      ‖∫ x : ℝ in u_left..c, f ((x : ℂ) + (y0 : ℂ) * I)‖ ≤
        192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |t|) :=
    fun y0 hy0 ↦ short_perron_horiz hC_conv hconv hM hα0 hασ hσ1 hMT hT2 hs_re hs_im1 hs_im2T hy0
  have hleft_bd :
      ‖∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ ≤
        (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
          (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
          ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) :=
    short_perron_left_vert hM₁_bd_pos hzeta_near1 hM hα0 hασ hσ1 hMT hT2 hμα0 hμα_half
      hε₂0 hε₂_qtr hC_μ hζ_bd hs_re hs_im2T hK_diff hK_eq
  -- Apply Cauchy residue theorem on `Rectangle z₀ w₀` with pole at `p₀ = 1 - s`
  let z₀ : ℂ := (u_left : ℂ) + ((-R_v : ℝ) : ℂ) * I
  let w₀ : ℂ := (c : ℂ) + (R_v : ℂ) * I
  let p₀ : ℂ := 1 - s
  have hz₀_re : z₀.re = u_left := by simp [z₀]
  have hz₀_im : z₀.im = -R_v := by simp [z₀]
  have hw₀_re : w₀.re = c := by simp [w₀]
  have hw₀_im : w₀.im = R_v := by simp [w₀]
  have hp₀_re : p₀.re = 1 - σ₀ := by simp [p₀, hs_re]
  have hp₀_im : p₀.im = -t := by simp [p₀, t]
  have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ by
    have : t = 0 := by have := congrArg Complex.im h0; rw [hp₀_im, zero_im] at this; linarith
    rw [this, abs_zero] at ht_lo; linarith
  have hp₀_off : ∀ w ∈ frontier (Rectangle z₀ w₀), w ≠ p₀ := by
    intro w hw h0
    have := h0 ▸ hw
    rw [frontier_rectangle, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at this
    rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
    · rcases h2 with h2 | h2
      · rw [hp₀_im] at h2; have := abs_le.mp ht_hi; linarith
      · simp only [mem_singleton_iff, hp₀_im] at h2; have := abs_le.mp ht_hi; linarith
    · rcases h1 with h1 | h1
      · rw [hp₀_re] at h1; dsimp only [u_left] at h1; linarith
      · simp only [mem_singleton_iff, hp₀_re] at h1; dsimp only [c] at h1; linarith
  have hf_diff : DifferentiableOn ℂ f_ent (univ \ ({p₀} : Finset ℂ)) := by
    intro w hw
    have hwp : w ≠ p₀ := by simpa using hw.2
    have hsw1 : s + w ≠ 1 := fun h1 ↦ hwp (sub_eq_of_eq_add' h1.symm).symm
    exact (((differentiableAt_riemannZeta hsw1).comp w
      (differentiableAt_id.const_add s)).mul (hK_diff w)).differentiableWithinAt
  have hf_mero : ∀ q ∈ ({p₀} : Finset ℂ), q ∈ (univ : Set ℂ) → MeromorphicAt f_ent q := by
    intro q hq _
    rw [Finset.mem_singleton] at hq
    subst hq
    have heq : f_ent =ᶠ[𝓝[≠] p₀] fun w ↦
        (w - p₀)⁻¹ * (riemannZeta₁ (s + w) * K_ent w) := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp0 : w ≠ p₀ := by simpa using hw
      have hsw1 : s + w ≠ 1 := fun h1 ↦ hwp0 (sub_eq_of_eq_add' h1.symm).symm
      have hwp : w - p₀ = (s + w) - 1 := by dsimp only [p₀]; ring
      dsimp only [f_ent]
      rw [riemannZeta_eq_inv_sub_mul hsw1, hwp]; ring
    have hmer_inv : MeromorphicAt (fun w : ℂ ↦ (w - p₀)⁻¹) p₀ :=
      (analyticAt_id.sub analyticAt_const).meromorphicAt.inv
    have hmer_hol : MeromorphicAt
        (fun w : ℂ ↦ riemannZeta₁ (s + w) * K_ent w) p₀ :=
      (((differentiable_riemannZeta₁.comp (differentiable_id.const_add s)).mul
        hK_diff).analyticAt p₀).meromorphicAt
    exact (hmer_inv.mul hmer_hol).congr heq.symm
  have hres := TauCeti.Contour.classicalResidueTheorem_nullHomologous
    (f := f_ent) (S := {p₀}) (U := univ) isOpen_univ hf_diff hf_mero
    (isPiecewiseC1On_rectBoundary z₀ w₀) (fun _ _ ↦ mem_univ _)
    ((rectBoundary_zero z₀ w₀).trans (rectBoundary_four z₀ w₀).symm)
    (fun τ _ hmem ↦ hp₀_off _ (rectBoundary_mem_frontier τ) (by simpa using hmem))
    (TauCeti.Contour.isNullHomologous_rectBoundary (subset_univ _))
  have hw_p₀ : TauCeti.Contour.windingNumber (rectBoundary z₀ w₀) 0 4 p₀ = 1 := by
    refine TauCeti.Contour.windingNumber_rectBoundary_eq_one ?_
    simp only [mem_reProdIm, hz₀_re, hz₀_im, hw₀_re, hw₀_im, hp₀_re, hp₀_im, mem_Ioo]
    have habs := abs_le.mp ht_hi
    refine ⟨⟨?_, ?_⟩, ⟨by linarith, by linarith⟩⟩
    · dsimp only [u_left]; linarith
    · dsimp only [c]; linarith
  have hres_p₀ : TauCeti.Contour.residue f_ent p₀ = logPerronKernel M (2 * M) p₀ := by
    refine TauCeti.Contour.residue_eq_of_tendsto_sub_mul
      (hf_mero p₀ (Finset.mem_singleton_self p₀) (mem_univ p₀)) ?_
    have hev : (fun w : ℂ ↦ (w - p₀) * f_ent w) =ᶠ[𝓝[≠] p₀]
        fun w ↦ riemannZeta₁ (s + w) * K_ent w := by
      filter_upwards [self_mem_nhdsWithin] with w hw
      have hwp0 : w ≠ p₀ := by simpa using hw
      have hsw1 : s + w ≠ 1 := fun h1 ↦ hwp0 (sub_eq_of_eq_add' h1.symm).symm
      have hwp : w - p₀ = (s + w) - 1 := by dsimp only [p₀]; ring
      dsimp only [f_ent]
      rw [riemannZeta_eq_inv_sub_mul hsw1, hwp]
      field_simp [sub_ne_zero.mpr hsw1]
    have htend : Tendsto (fun w : ℂ ↦ riemannZeta₁ (s + w) * K_ent w)
        (𝓝[≠] p₀) (𝓝 (riemannZeta₁ (s + p₀) * K_ent p₀)) :=
      (((differentiable_riemannZeta₁.comp (differentiable_id.const_add s)).mul
        hK_diff).continuous.continuousAt.tendsto).mono_left nhdsWithin_le_nhds
    have hsp : s + p₀ = 1 := by dsimp only [p₀]; ring
    rw [hsp, riemannZeta₁_one, one_mul, ← hK_eq p₀ hp₀_ne] at htend
    exact htend.congr' hev.symm
  rw [Finset.sum_singleton, hw_p₀, hres_p₀, one_mul] at hres
  have hcont_f : ContinuousOn f_ent (frontier (Rectangle z₀ w₀)) := fun w hw ↦
    (((differentiableAt_riemannZeta (fun h1 ↦
      hp₀_off w hw (sub_eq_of_eq_add' h1.symm).symm)).comp w
      (differentiableAt_id.const_add s)).mul (hK_diff w)).continuousAt.continuousWithinAt
  have hbdry := Complex.integral_rectBoundary hcont_f
  rw [hres, hz₀_re, hz₀_im, hw₀_re, hw₀_im] at hbdry
  simp only [smul_eq_mul] at hbdry
  have hbdry_f :
      (((∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) -
        ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)) +
        I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) -
      I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * logPerronKernel M (2 * M) p₀ := by
    have h1 : (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) =
        ∫ x : ℝ in u_left..c, f_ent ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I) :=
      intervalIntegral.integral_congr fun x _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
    have h2 : (∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)) =
        ∫ x : ℝ in u_left..c, f_ent ((x : ℂ) + (R_v : ℂ) * I) :=
      intervalIntegral.integral_congr fun x _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.im h0; simp at this; linarith
    have h3 : (∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-R_v)..R_v, f_ent ((c : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_congr fun y _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
    have h4 : (∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-R_v)..R_v, f_ent ((u_left : ℂ) + (y : ℂ) * I) :=
      intervalIntegral.integral_congr fun y _ ↦ hf_eq_ent _ fun h0 ↦ by
        have := congrArg Complex.re h0; simp at this; linarith
    rw [h1, h2, h3, h4, ← hbdry]
  have hp₀_norm : |t| ≤ ‖p₀‖ := by
    calc |t| = |-t| := (abs_neg t).symm
      _ = |p₀.im| := by rw [hp₀_im]
      _ ≤ ‖p₀‖ := Complex.abs_im_le_norm p₀
  have hpole_bd : ‖2 * (Real.pi : ℂ) * I * logPerronKernel M (2 * M) p₀‖ ≤
      2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one]
    have hk := norm_logPerronKernel_le hM le_rfl (by omega) le_rfl hp₀_ne (by rw [hp₀_re]; linarith)
    rw [hp₀_re] at hk
    refine mul_le_mul_of_nonneg_left (hk.trans ?_) (by positivity)
    exact div_le_div_of_nonneg_left (by positivity) ht_pos hp₀_norm
  have hbot := hhoriz_bd (-R_v) (by rw [abs_neg, abs_of_pos hRv_pos])
  have htop := hhoriz_bd R_v (abs_of_pos hRv_pos)
  have hrect_vert : I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I) =
      2 * (Real.pi : ℂ) * I * logPerronKernel M (2 * M) p₀ +
      (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) -
      (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) +
      ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I) := by
    calc I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)
        = ((((∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) -
              ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)) +
              (I * ∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I))) -
            (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I))) +
          (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) -
          (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)) +
          ∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I) := by ring
      _ = _ := by rw [hbdry_f]
  have hrect_norm :
      ‖∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) +
        (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
          (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
          ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) +
        2 * (192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |t|)) := by
    have hmul_I := congrArg norm hrect_vert
    rw [norm_mul, Complex.norm_I, one_mul] at hmul_I
    rw [hmul_I]
    have hleft_I : ‖I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ =
        ‖∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ := by
      rw [norm_mul, Complex.norm_I, one_mul]
    calc _ ≤ ‖2 * (Real.pi : ℂ) * I * logPerronKernel M (2 * M) p₀‖ +
            ‖I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)‖ +
            ‖∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)‖ := by
          linarith [norm_add_le
            (2 * (Real.pi : ℂ) * I * logPerronKernel M (2 * M) p₀ +
             (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)) -
             (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)))
            (∫ x : ℝ in u_left..c, f ((x : ℂ) + (R_v : ℂ) * I)),
            norm_sub_le
            (2 * (Real.pi : ℂ) * I * logPerronKernel M (2 * M) p₀ +
             (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I)))
            (∫ x : ℝ in u_left..c, f ((x : ℂ) + ((-R_v : ℝ) : ℂ) * I)),
            norm_add_le
            (2 * (Real.pi : ℂ) * I * logPerronKernel M (2 * M) p₀)
            (I * ∫ y : ℝ in (-R_v)..R_v, f ((u_left : ℂ) + (y : ℂ) * I))]
      _ ≤ _ := by linarith [hpole_bd, hleft_bd, hbot, htop, hleft_I]
  rw [hperron, hsplit_all, norm_mul, norm_inv, Complex.norm_mul, Complex.norm_ofNat,
    Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
  have hpi_inv : (2 * Real.pi)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.pi_gt_three])
  have hpi_lt4 : Real.pi < 4 := Real.pi_lt_four
  have h2pow_le2 : (2 : ℝ) ^ (μ_α + ε₂) ≤ 2 := by
    calc (2 : ℝ) ^ (μ_α + ε₂) ≤ (2 : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
      _ = 2 := Real.rpow_one 2
  have hleft_simp : (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
      (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) ≤
      2 * (1536 + 6912) * (M₁_bd + 2) * (σ₀ - α)⁻¹ * C_μ * (1 + Real.log T') := by
    have hlog_ge1 : (1 : ℝ) ≤ 1 + Real.log T' := by linarith only [hlogT'_ge1]
    have h1_le_log : (σ₀ - α)⁻¹ + (1 + Real.log T') ≤
        2 * ((σ₀ - α)⁻¹ * (1 + Real.log T')) := by
      have ha : (σ₀ - α)⁻¹ ≤ (σ₀ - α)⁻¹ * (1 + Real.log T') :=
        le_mul_of_one_le_right (by positivity) hlog_ge1
      have hb : 1 + Real.log T' ≤ (σ₀ - α)⁻¹ * (1 + Real.log T') :=
        le_mul_of_one_le_left (by positivity) h1_le_σα
      linarith only [ha, hb]
    have hM1_le : M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂) ≤ (M₁_bd + 2) * C_μ := by
      have hM_le : M₁_bd ≤ M₁_bd * C_μ := le_mul_of_one_le_right hM₁_bd_pos.le hC_μ
      have h2_le : C_μ * (2 : ℝ) ^ (μ_α + ε₂) ≤ 2 * C_μ := by
        calc C_μ * (2 : ℝ) ^ (μ_α + ε₂) ≤ C_μ * 2 := by gcongr
          _ = 2 * C_μ := by ring
      linarith only [hM_le, h2_le]
    have hnonneg1 : 0 ≤ 1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912 := by positivity
    have hnonneg2 : 0 ≤ M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂) := by positivity
    calc (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
          (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂))
        ≤ (1536 * (2 * ((σ₀ - α)⁻¹ * (1 + Real.log T'))) +
            6912 * (2 * ((σ₀ - α)⁻¹ * (1 + Real.log T')))) * ((M₁_bd + 2) * C_μ) := by
          refine mul_le_mul ?_ hM1_le hnonneg2 (by positivity)
          linarith only [h1_le_log, h1_le_σα, hlog_ge1]
      _ = 2 * (1536 + 6912) * (M₁_bd + 2) * (σ₀ - α)⁻¹ * C_μ * (1 + Real.log T') := by ring
  have htot_norm :
      ‖(∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) +
       ∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I)‖ ≤
        C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ *
          ((M : ℝ) ^ (1 - σ₀) / |t| +
            (M : ℝ) ^ (α - σ₀) * C_μ * T' ^ (μ_α + ε₂) * (1 + Real.log T')) := by
    have hterm1 : 2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) +
        2 * (192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |t|)) +
        5292 * ((M : ℝ) ^ (1 - σ₀) / |t|) ≤
        C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ * ((M : ℝ) ^ (1 - σ₀) / |t|) := by
      have hpos : 0 ≤ (M : ℝ) ^ (1 - σ₀) / |t| := by positivity
      have h234_pos : 0 < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
      have h234_le2 : (2 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 :=
        (Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)).trans_eq (Real.rpow_one 2)
      have hC_nn : 0 ≤ C_conv := hC_conv.le
      have hM_nn : 0 ≤ M₁_bd := hM₁_bd_pos.le
      have hcs1 : 384 + 384 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv + 5292 ≤ C_short := by
        calc 384 + 384 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv + 5292
            ≤ 384 + 384 * 2 * C_conv + 5292 := by gcongr
          _ ≤ 40000 + 2000 * C_conv + 20000 * M₁_bd + 1000 * (2 : ℝ) ^ (3 / 4 : ℝ) := by
              linarith only [hC_nn, hM_nn, h234_pos]
          _ = C_short := rfl
      have hcs_nn : 0 ≤ C_short := by dsimp only [C_short]; positivity
      have hcoeff : 384 + 384 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv + 5292 ≤
          C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ := by
        calc 384 + 384 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv + 5292
            ≤ C_short := hcs1
          _ = C_short * 1 * 1 := by ring
          _ ≤ C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ := by gcongr
      have hpi_bd : 2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) ≤
          384 * ((M : ℝ) ^ (1 - σ₀) / |t|) := by
        calc 2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|)
            ≤ 2 * 4 * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) := by gcongr
          _ = 384 * ((M : ℝ) ^ (1 - σ₀) / |t|) := by ring
      calc 2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) +
            2 * (192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |t|)) +
            5292 * ((M : ℝ) ^ (1 - σ₀) / |t|)
          ≤ 384 * ((M : ℝ) ^ (1 - σ₀) / |t|) +
              2 * (192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |t|)) +
              5292 * ((M : ℝ) ^ (1 - σ₀) / |t|) := by gcongr
        _ = (384 + 384 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv + 5292) *
              ((M : ℝ) ^ (1 - σ₀) / |t|) := by ring
        _ ≤ C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ * ((M : ℝ) ^ (1 - σ₀) / |t|) := by gcongr
    have hterm2 : (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
        (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
        ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) ≤
        C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ *
          ((M : ℝ) ^ (α - σ₀) * C_μ * T' ^ (μ_α + ε₂) * (1 + Real.log T')) := by
      have hpos : 0 ≤ (M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂) := by positivity
      have h234_pos : 0 < (2 : ℝ) ^ (3 / 4 : ℝ) := by positivity
      have hC_nn : 0 ≤ C_conv := hC_conv.le
      have hM_nn : 0 ≤ M₁_bd := hM₁_bd_pos.le
      have hcoeff : 2 * (1536 + 6912) * (M₁_bd + 2) ≤ C_short := by
        dsimp only [C_short]; linarith only [hC_nn, hM_nn, h234_pos]
      calc (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
            (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
            ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂))
          = (1 - α)⁻¹ * ((1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
              (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂))) *
              ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by ring
        _ ≤ ((1 - α)⁻¹ * (2 * (1536 + 6912) * (M₁_bd + 2) * (σ₀ - α)⁻¹ * C_μ * (1 + Real.log T'))) *
              ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by gcongr
        _ ≤ ((1 - α)⁻¹ * (C_short * (σ₀ - α)⁻¹ * C_μ * (1 + Real.log T'))) *
              ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by gcongr
        _ = C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ *
              ((M : ℝ) ^ (α - σ₀) * C_μ * T' ^ (μ_α + ε₂) * (1 + Real.log T')) := by ring
    refine (norm_add_le _ _).trans ?_
    calc _ ≤ (2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) +
              (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
                (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
                ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) +
              2 * (192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |t|))) +
            5292 * ((M : ℝ) ^ (1 - σ₀) / |t|) := add_le_add hrect_norm htail_norm
      _ = (2 * Real.pi * (48 * (M : ℝ) ^ (1 - σ₀) / |t|) +
            2 * (192 * (2 : ℝ) ^ (3 / 4 : ℝ) * C_conv * ((M : ℝ) ^ (1 - σ₀) / |t|)) +
            5292 * ((M : ℝ) ^ (1 - σ₀) / |t|)) +
          (1 - α)⁻¹ * (1536 * ((σ₀ - α)⁻¹ + 1 + Real.log T') + 6912) *
            (M₁_bd + C_μ * (2 : ℝ) ^ (μ_α + ε₂)) *
            ((M : ℝ) ^ (α - σ₀) * T' ^ (μ_α + ε₂)) := by ring
      _ ≤ _ := by linarith only [hterm1, hterm2]
  calc (2 * Real.pi)⁻¹ *
        ‖(∫ y : ℝ in (-R_v)..R_v, f ((c : ℂ) + (y : ℂ) * I)) +
         ∫ y : ℝ in (Set.Icc (-R_v) R_v)ᶜ, f ((c : ℂ) + (y : ℂ) * I)‖
      ≤ 1 * (C_short * (1 - α)⁻¹ * (σ₀ - α)⁻¹ *
          ((M : ℝ) ^ (1 - σ₀) / |t| +
            (M : ℝ) ^ (α - σ₀) * C_μ * T' ^ (μ_α + ε₂) * (1 + Real.log T'))) :=
        mul_le_mul hpi_inv htot_norm (norm_nonneg _) zero_le_one
    _ = _ := by dsimp only [T', t]; ring

end Papers.arxiv_2310_04544
