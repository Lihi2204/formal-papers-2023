module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Biljana Vojvodić, Nebojša Djurić, and
Vladimir Vladičić, "On recovering Dirac operators with two delays", arXiv:2308.08439 (v1),
https://arxiv.org/abs/2308.08439. Original paper copyright (c) 2023 the author(s), licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2308_08439.SpectrumEnumeration

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ComplexDeriv

/-!
# First-Order Eigenvalue Remainder Asymptotics and $\ell^2(\mathbb{Z})$ Summability

This module formalizes the first-order Fourier remainder asymptotic formula and $\ell^2(\mathbb{Z})$
summability of the eigenvalue remainders $\varkappa_{n,j}^m = \lambda_{n,j}^m - (n - j / 2)$ in
Theorem 2.1 (lines 288–301 of `DiracTwoDelays.tex`) of `arXiv:2308.08439v1`
(under standard Lean axioms), together with a standing-assumption counterexample to the swapped
trigonometric display in Theorem 2.1.

## Main declarations

* `eigenvalue_remainder_asymptotic`: first-order Fourier asymptotic formula for
  $\varkappa_{n,j}^m = \lambda_{n,j}^m - (n - j / 2)$ as $|n| \to \infty$.
* `summable_sq_eigenvalue_remainder`: $\sum_{n \in \mathbb{Z}} \|\varkappa_{n,j}^m\|^2 < \infty$.
* `theorem2_1_swapped_trig_counterexample`: concrete standing-assumption Dirac potential
  ($P = 0$, $Q = \mathbf{1}_{(\pi/2, \pi)} \mathrm{diag}(1, -1)$, $a_1 = 3\pi/8$, $a_2 = \pi/2$)
  disproving the swapped $\sin$/$\cos$ display in Theorem 2.1.

## Source correspondence

* Section 2 (Theorem 2.1, lines 288–301 of `DiracTwoDelays.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2308_08439

private def cosQuot (w : ℂ) : ℂ :=
  if w = 0 then 0 else (Complex.cos w - 1) / w

private def sinQuot (w : ℂ) : ℂ :=
  if w = 0 then 1 else Complex.sin w / w

private lemma cos_sub_one_eq_mul_cosQuot (w : ℂ) : Complex.cos w - 1 = w * cosQuot w := by
  by_cases hw : w = 0
  · simp [cosQuot, hw]
  · simp [cosQuot, hw, mul_div_cancel₀]

private lemma sin_eq_mul_sinQuot (w : ℂ) : Complex.sin w = w * sinQuot w := by
  by_cases hw : w = 0
  · simp [sinQuot, hw]
  · simp [sinQuot, hw, mul_div_cancel₀]

private lemma norm_mem_segment_zero_le {w z : ℂ} (hz : z ∈ segment ℝ (0 : ℂ) w) : ‖z‖ ≤ ‖w‖ := by
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz
  simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg hb]
  calc b * ‖w‖ ≤ 1 * ‖w‖ := by gcongr; linarith
    _ = ‖w‖ := one_mul _

private lemma norm_sin_le_mul_exp (w : ℂ) : ‖Complex.sin w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have h1 := (convex_segment (0 : ℂ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.sin) (f' := Complex.cos) (C := Real.exp ‖w‖)
    (fun z _ ↦ (Complex.hasDerivAt_sin z).hasDerivWithinAt)
    (fun z hz ↦ (norm_cos_le_exp_abs_im z).trans (Real.exp_le_exp.mpr
      ((Complex.abs_im_le_norm z).trans (norm_mem_segment_zero_le hz))))
    (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
  simpa [mul_comm] using h1

private lemma norm_cos_sub_one_le_mul_exp (w : ℂ) :
    ‖Complex.cos w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  have h1 := (convex_segment (0 : ℂ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := Complex.cos) (f' := fun z ↦ -Complex.sin z) (C := Real.exp ‖w‖)
    (fun z _ ↦ (Complex.hasDerivAt_cos z).hasDerivWithinAt)
    (fun z hz ↦ by
      rw [norm_neg]
      exact (norm_sin_le_exp_abs_im z).trans (Real.exp_le_exp.mpr
        ((Complex.abs_im_le_norm z).trans (norm_mem_segment_zero_le hz))))
    (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
  simpa [mul_comm] using h1

private lemma norm_cosQuot_le (w : ℂ) : ‖cosQuot w‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  by_cases hw : w = 0
  · simp [cosQuot, hw]
  · simp only [cosQuot, hw, ↓reduceIte, norm_div]
    rw [div_le_iff₀ (norm_pos_iff.mpr hw)]
    have h1 := (convex_segment (0 : ℂ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Complex.cos) (f' := fun z ↦ -Complex.sin z) (C := ‖w‖ * Real.exp ‖w‖)
      (fun z _ ↦ (Complex.hasDerivAt_cos z).hasDerivWithinAt)
      (fun z hz ↦ by
        rw [norm_neg]
        refine (norm_sin_le_mul_exp z).trans ?_
        have hzw := norm_mem_segment_zero_le hz
        gcongr)
      (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
    simpa using h1

private lemma norm_sinQuot_sub_one_le (w : ℂ) :
    ‖sinQuot w - 1‖ ≤ ‖w‖ * Real.exp ‖w‖ := by
  by_cases hw : w = 0
  · simp [sinQuot, hw]
  · have heq : sinQuot w - 1 = (Complex.sin w - w) / w := by
      simp only [sinQuot, hw, ↓reduceIte]; field_simp [hw]
    rw [heq, norm_div, div_le_iff₀ (norm_pos_iff.mpr hw)]
    have h1 := (convex_segment (0 : ℂ) w).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun z ↦ Complex.sin z - z) (f' := fun z ↦ Complex.cos z - 1)
      (C := ‖w‖ * Real.exp ‖w‖)
      (fun z _ ↦ ((Complex.hasDerivAt_sin z).sub (hasDerivAt_id z)).hasDerivWithinAt)
      (fun z hz ↦ by
        refine (norm_cos_sub_one_le_mul_exp z).trans ?_
        have hzw := norm_mem_segment_zero_le hz
        gcongr)
      (left_mem_segment ℝ 0 w) (right_mem_segment ℝ 0 w)
    simpa using h1

private lemma tendsto_lattice_real_cocompact (j : Fin 2) :
    Filter.Tendsto (fun n : ℤ ↦ (n : ℝ) - (j : ℝ) / 2)
      (Filter.cocompact ℤ) (Filter.cocompact ℝ) := by
  rw [Filter.tendsto_def]
  intro s hs
  rw [Filter.mem_cocompact] at hs ⊢
  obtain ⟨K, hK, hsK⟩ := hs
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  refine ⟨(Finset.Icc (-⌈R⌉₊ - 2 : ℤ) (⌈R⌉₊ + 2 : ℤ) : Set ℤ),
    (Finset.Icc (-⌈R⌉₊ - 2 : ℤ) (⌈R⌉₊ + 2 : ℤ)).finite_toSet.isCompact,
    fun n hn ↦ hsK fun hmem ↦ hn ?_⟩
  rw [Finset.mem_coe, Finset.mem_Icc]
  have hdist : dist ((n : ℝ) - (j : ℝ) / 2) 0 ≤ R := Metric.mem_closedBall.mp (hR hmem)
  rw [Real.dist_eq, sub_zero, abs_le] at hdist
  have hR_le : R ≤ (⌈R⌉₊ : ℝ) := Nat.le_ceil R
  have hj_nonneg : (0 : ℝ) ≤ (j : ℝ) / 2 := by positivity
  have hj_le : (j : ℝ) / 2 ≤ 1 / 2 := by
    have : (j : ℝ) ≤ 1 := by fin_cases j <;> norm_num
    linarith
  have h1 : -⌈R⌉₊ - 2 ≤ n := by
    by_contra hlt
    have : (n : ℝ) + (⌈R⌉₊ : ℝ) + 3 ≤ 0 := by
      exact_mod_cast (show n + (⌈R⌉₊ : ℤ) + 3 ≤ 0 by omega)
    linarith [hdist.1]
  have h2 : n ≤ ⌈R⌉₊ + 2 := by
    by_contra hgt
    have : (⌈R⌉₊ : ℝ) + 3 ≤ (n : ℝ) := by
      exact_mod_cast (show ((⌈R⌉₊ + 3 : ℕ) : ℤ) ≤ n by omega)
    linarith [hdist.2]
  exact ⟨h1, h2⟩

private lemma tendsto_intervalIntegral_mul_lattice_trig {b : ℝ}
    (hbpi : b ≤ Real.pi / 2) {H : ℝ → ℂ}
    (hH : MeasureTheory.IntegrableOn H (Set.Icc b (Real.pi - b))) (j : Fin 2) :
    Filter.Tendsto
      (fun n : ℤ ↦ ∫ x in b..(Real.pi - b),
        H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x)))
      (Filter.cocompact ℤ) (nhds 0) ∧
    Filter.Tendsto
      (fun n : ℤ ↦ ∫ x in b..(Real.pi - b),
        H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x)))
      (Filter.cocompact ℤ) (nhds 0) := by
  have hb_le : b ≤ Real.pi - b := by linarith
  let t (n : ℤ) : ℝ := (n : ℝ) - (j : ℝ) / 2
  have ht := tendsto_lattice_real_cocompact j
  have hcos_t := (tendsto_intervalIntegral_mul_cos_cocompact hb_le hH).comp ht
  have hsin_t := (tendsto_intervalIntegral_mul_sin_cocompact hb_le hH).comp ht
  have hint_c (n : ℤ) : IntervalIntegrable
      (fun x : ℝ ↦ H x * Complex.cos (2 * (t n : ℂ) * (x : ℂ)))
      MeasureTheory.volume b (Real.pi - b) := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.cos (2 * (t n : ℂ) * (x : ℂ))) := by fun_prop
    exact ((hH.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
      (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
  have hint_s (n : ℤ) : IntervalIntegrable
      (fun x : ℝ ↦ H x * Complex.sin (2 * (t n : ℂ) * (x : ℂ)))
      MeasureTheory.volume b (Real.pi - b) := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.sin (2 * (t n : ℂ) * (x : ℂ))) := by fun_prop
    exact ((hH.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
      (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
  have hbound (n : ℤ) :
      ‖∫ x in b..(Real.pi - b),
          H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x))‖ ≤
        ‖∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)‖ +
        ‖∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)‖ ∧
      ‖∫ x in b..(Real.pi - b),
          H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x))‖ ≤
        ‖∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)‖ +
        ‖∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)‖ := by
    have hcos_le : ‖Complex.cos ((t n * Real.pi : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
    have hsin_le : ‖Complex.sin ((t n * Real.pi : ℝ) : ℂ)‖ ≤ 1 := by
      rw [← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
    have hc_eq : (∫ x in b..(Real.pi - b),
          H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x))) =
        Complex.cos ((t n * Real.pi : ℝ) : ℂ) *
          (∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)) +
        Complex.sin ((t n * Real.pi : ℝ) : ℂ) *
          (∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_add ((hint_c n).const_mul _) ((hint_s n).const_mul _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have harg : latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
          ((t n * Real.pi : ℝ) : ℂ) - 2 * (t n : ℂ) * (x : ℂ) := by
        simp only [latticePoint_def, t]; push_cast; ring
      rw [harg, Complex.cos_sub]; ring
    have hs_eq : (∫ x in b..(Real.pi - b),
          H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x))) =
        Complex.sin ((t n * Real.pi : ℝ) : ℂ) *
          (∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)) -
        Complex.cos ((t n * Real.pi : ℝ) : ℂ) *
          (∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)) := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
        ← intervalIntegral.integral_sub ((hint_c n).const_mul _) ((hint_s n).const_mul _)]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have harg : latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
          ((t n * Real.pi : ℝ) : ℂ) - 2 * (t n : ℂ) * (x : ℂ) := by
        simp only [latticePoint_def, t]; push_cast; ring
      rw [harg, Complex.sin_sub]; ring
    refine ⟨?_, ?_⟩
    · rw [hc_eq]
      calc ‖Complex.cos ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)) +
            Complex.sin ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x))‖
          ≤ ‖Complex.cos ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x))‖ +
            ‖Complex.sin ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x))‖ := norm_add_le _ _
        _ = ‖Complex.cos ((t n * Real.pi : ℝ) : ℂ)‖ *
              ‖∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)‖ +
            ‖Complex.sin ((t n * Real.pi : ℝ) : ℂ)‖ *
              ‖∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)‖ := by simp
        _ ≤ 1 * ‖∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)‖ +
            1 * ‖∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)‖ := by gcongr
        _ = _ := by ring
    · rw [hs_eq]
      calc ‖Complex.sin ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)) -
            Complex.cos ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x))‖
          ≤ ‖Complex.sin ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x))‖ +
            ‖Complex.cos ((t n * Real.pi : ℝ) : ℂ) *
              (∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x))‖ := norm_sub_le _ _
        _ = ‖Complex.sin ((t n * Real.pi : ℝ) : ℂ)‖ *
              ‖∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)‖ +
            ‖Complex.cos ((t n * Real.pi : ℝ) : ℂ)‖ *
              ‖∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)‖ := by simp
        _ ≤ 1 * ‖∫ x in b..(Real.pi - b), H x * Complex.cos (2 * t n * x)‖ +
            1 * ‖∫ x in b..(Real.pi - b), H x * Complex.sin (2 * t n * x)‖ := by gcongr
        _ = _ := by ring
  have hsum_tend := hcos_t.norm.add hsin_t.norm
  rw [norm_zero, add_zero] at hsum_tend
  exact ⟨tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbound n).1) hsum_tend),
    tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (hbound n).2) hsum_tend)⟩

private lemma integral_cos_sin_shift_isLittleO {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2) {H : ℝ → ℂ}
    (hH : MeasureTheory.IntegrableOn H (Set.Icc b (Real.pi - b)))
    (j : Fin 2) {vk : ℤ → ℂ} (hvk : Filter.Tendsto vk (Filter.cocompact ℤ) (nhds 0)) :
    Asymptotics.IsLittleO (Filter.cocompact ℤ)
      (fun n : ℤ ↦
        (∫ x in b..(Real.pi - b),
          H x * Complex.cos ((latticePoint n j + vk n) * (Real.pi - 2 * x))) -
        ∫ x in b..(Real.pi - b),
          H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x))) vk ∧
    Asymptotics.IsLittleO (Filter.cocompact ℤ)
      (fun n : ℤ ↦
        (∫ x in b..(Real.pi - b),
          H x * Complex.sin ((latticePoint n j + vk n) * (Real.pi - 2 * x))) -
        ∫ x in b..(Real.pi - b),
          H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x))) vk := by
  have hb_le : b ≤ Real.pi - b := by linarith
  have hH_lin : MeasureTheory.IntegrableOn (fun x : ℝ ↦ H x * ((Real.pi : ℂ) - 2 * (x : ℂ)))
      (Set.Icc b (Real.pi - b)) := by
    have hcont : Continuous (fun x : ℝ ↦ (Real.pi : ℂ) - 2 * (x : ℂ)) := by fun_prop
    exact hH.mul_continuousOn hcont.continuousOn isCompact_Icc
  obtain ⟨hlin_cos, hlin_sin⟩ := tendsto_intervalIntegral_mul_lattice_trig hbpi hH_lin j
  let C : ℝ := (∫ x in b..(Real.pi - b), ‖H x‖) * (2 * Real.pi ^ 2 * Real.exp Real.pi)
  have hC0 : 0 ≤ C := mul_nonneg
    (intervalIntegral.integral_nonneg hb_le fun _ _ ↦ norm_nonneg _) (by positivity)
  have h_cos_shift (z : ℂ) : IntervalIntegrable
      (fun x : ℝ ↦ H x * Complex.cos (z * ((Real.pi : ℂ) - 2 * (x : ℂ))))
      MeasureTheory.volume b (Real.pi - b) := by
    have hcont : Continuous (fun x : ℝ ↦
        Complex.cos (z * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by fun_prop
    exact ((hH.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
      (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
  have h_sin_shift (z : ℂ) : IntervalIntegrable
      (fun x : ℝ ↦ H x * Complex.sin (z * ((Real.pi : ℂ) - 2 * (x : ℂ))))
      MeasureTheory.volume b (Real.pi - b) := by
    have hcont : Continuous (fun x : ℝ ↦
        Complex.sin (z * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by fun_prop
    exact ((hH.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
      (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
  have h_small : ∀ᶠ n : ℤ in Filter.cocompact ℤ, ‖vk n‖ ≤ 1 := by
    have h0 := Metric.tendsto_nhds.mp hvk 1 zero_lt_one
    filter_upwards [h0] with n hn
    rw [dist_zero_right] at hn
    exact hn.le
  have hstep (n : ℤ) (hn1 : ‖vk n‖ ≤ 1) :
      ‖(∫ x in b..(Real.pi - b),
          H x * Complex.cos ((latticePoint n j + vk n) * (Real.pi - 2 * x))) -
        ∫ x in b..(Real.pi - b),
          H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x))‖ ≤
        ‖vk n‖ * (C * ‖vk n‖ +
          ‖∫ x in b..(Real.pi - b),
            H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
              Complex.sin (latticePoint n j * (Real.pi - 2 * x))‖) ∧
      ‖(∫ x in b..(Real.pi - b),
          H x * Complex.sin ((latticePoint n j + vk n) * (Real.pi - 2 * x))) -
        ∫ x in b..(Real.pi - b),
          H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x))‖ ≤
        ‖vk n‖ * (C * ‖vk n‖ +
          ‖∫ x in b..(Real.pi - b),
            H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
              Complex.cos (latticePoint n j * (Real.pi - 2 * x))‖) := by
    have h_cos_lin : IntervalIntegrable
        (fun x : ℝ ↦ H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
          Complex.cos (latticePoint n j * (Real.pi - 2 * x)))
        MeasureTheory.volume b (Real.pi - b) := by
      have hcont : Continuous (fun x : ℝ ↦
          Complex.cos (latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by fun_prop
      exact ((hH_lin.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
        (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
    have h_sin_lin : IntervalIntegrable
        (fun x : ℝ ↦ H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
          Complex.sin (latticePoint n j * (Real.pi - 2 * x)))
        MeasureTheory.volume b (Real.pi - b) := by
      have hcont : Continuous (fun x : ℝ ↦
          Complex.sin (latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)))) := by fun_prop
      exact ((hH_lin.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
        (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
    have h_quad_bound (x : ℝ) (hx : x ∈ Set.Icc b (Real.pi - b)) :
        ‖((Real.pi : ℂ) - 2 * (x : ℂ)) *
          (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
              cosQuot (vk n * (Real.pi - 2 * x)) -
            Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
              (sinQuot (vk n * (Real.pi - 2 * x)) - 1))‖ ≤
          2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖ ∧
        ‖((Real.pi : ℂ) - 2 * (x : ℂ)) *
          (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
              cosQuot (vk n * (Real.pi - 2 * x)) +
            Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
              (sinQuot (vk n * (Real.pi - 2 * x)) - 1))‖ ≤
          2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖ := by
      have hw_norm : ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ ≤ Real.pi := by
        rw [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs]
        exact abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩
      have hv_norm : ‖vk n‖ * ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ ≤ Real.pi := by
        calc ‖vk n‖ * ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ ≤ 1 * Real.pi := by gcongr
          _ = Real.pi := one_mul _
      have hcq : ‖cosQuot (vk n * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ ≤
          Real.pi * Real.exp Real.pi * ‖vk n‖ := by
        refine (norm_cosQuot_le _).trans ?_
        rw [norm_mul]
        calc ‖vk n‖ * ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ *
              Real.exp (‖vk n‖ * ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖)
            ≤ ‖vk n‖ * Real.pi * Real.exp Real.pi := by gcongr
          _ = Real.pi * Real.exp Real.pi * ‖vk n‖ := by ring
      have hsq : ‖sinQuot (vk n * ((Real.pi : ℂ) - 2 * (x : ℂ))) - 1‖ ≤
          Real.pi * Real.exp Real.pi * ‖vk n‖ := by
        refine (norm_sinQuot_sub_one_le _).trans ?_
        rw [norm_mul]
        calc ‖vk n‖ * ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ *
              Real.exp (‖vk n‖ * ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖)
            ≤ ‖vk n‖ * Real.pi * Real.exp Real.pi := by gcongr
          _ = Real.pi * Real.exp Real.pi * ‖vk n‖ := by ring
      have hc_lp : ‖Complex.cos (latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ ≤ 1 := by
        have harg : latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            ((((n : ℝ) - (j : ℝ) / 2) * (Real.pi - 2 * x) : ℝ) : ℂ) := by
          simp only [latticePoint_def]; push_cast; ring
        rw [harg, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_cos_le_one _
      have hs_lp : ‖Complex.sin (latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)))‖ ≤ 1 := by
        have harg : latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            ((((n : ℝ) - (j : ℝ) / 2) * (Real.pi - 2 * x) : ℝ) : ℂ) := by
          simp only [latticePoint_def]; push_cast; ring
        rw [harg, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
        exact Real.abs_sin_le_one _
      refine ⟨?_, ?_⟩
      · rw [norm_mul]
        have hsub_le : ‖Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
              cosQuot (vk n * (Real.pi - 2 * x)) -
            Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
              (sinQuot (vk n * (Real.pi - 2 * x)) - 1)‖ ≤
            2 * Real.pi * Real.exp Real.pi * ‖vk n‖ := by
          calc _ ≤ ‖Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                    cosQuot (vk n * (Real.pi - 2 * x))‖ +
                  ‖Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                    (sinQuot (vk n * (Real.pi - 2 * x)) - 1)‖ := norm_sub_le _ _
            _ = ‖Complex.cos (latticePoint n j * (Real.pi - 2 * x))‖ *
                  ‖cosQuot (vk n * (Real.pi - 2 * x))‖ +
                ‖Complex.sin (latticePoint n j * (Real.pi - 2 * x))‖ *
                  ‖sinQuot (vk n * (Real.pi - 2 * x)) - 1‖ := by simp
            _ ≤ 1 * (Real.pi * Real.exp Real.pi * ‖vk n‖) +
                1 * (Real.pi * Real.exp Real.pi * ‖vk n‖) := by gcongr
            _ = 2 * Real.pi * Real.exp Real.pi * ‖vk n‖ := by ring
        calc ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ * _
            ≤ Real.pi * (2 * Real.pi * Real.exp Real.pi * ‖vk n‖) := by gcongr
          _ = 2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖ := by ring
      · rw [norm_mul]
        have hadd_le : ‖Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
              cosQuot (vk n * (Real.pi - 2 * x)) +
            Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
              (sinQuot (vk n * (Real.pi - 2 * x)) - 1)‖ ≤
            2 * Real.pi * Real.exp Real.pi * ‖vk n‖ := by
          calc _ ≤ ‖Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                    cosQuot (vk n * (Real.pi - 2 * x))‖ +
                  ‖Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                    (sinQuot (vk n * (Real.pi - 2 * x)) - 1)‖ := norm_add_le _ _
            _ = ‖Complex.sin (latticePoint n j * (Real.pi - 2 * x))‖ *
                  ‖cosQuot (vk n * (Real.pi - 2 * x))‖ +
                ‖Complex.cos (latticePoint n j * (Real.pi - 2 * x))‖ *
                  ‖sinQuot (vk n * (Real.pi - 2 * x)) - 1‖ := by simp
            _ ≤ 1 * (Real.pi * Real.exp Real.pi * ‖vk n‖) +
                1 * (Real.pi * Real.exp Real.pi * ‖vk n‖) := by gcongr
            _ = 2 * Real.pi * Real.exp Real.pi * ‖vk n‖ := by ring
        calc ‖(Real.pi : ℂ) - 2 * (x : ℂ)‖ * _
            ≤ Real.pi * (2 * Real.pi * Real.exp Real.pi * ‖vk n‖) := by gcongr
          _ = 2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖ := by ring
    refine ⟨?_, ?_⟩
    · by_cases hvk0 : vk n = 0
      · simp [hvk0]
      have h_diff1 := (h_cos_shift (latticePoint n j + vk n)).sub (h_cos_shift (latticePoint n j))
      have h_pt1 (x : ℝ) :
          H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
            (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                cosQuot (vk n * (Real.pi - 2 * x)) -
              Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                (sinQuot (vk n * (Real.pi - 2 * x)) - 1))) =
          (vk n)⁻¹ *
            ((H x * Complex.cos ((latticePoint n j + vk n) * (Real.pi - 2 * x)) -
              H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x))) +
              vk n * (H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
                Complex.sin (latticePoint n j * (Real.pi - 2 * x)))) := by
        have harg : (latticePoint n j + vk n) * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)) +
              vk n * ((Real.pi : ℂ) - 2 * (x : ℂ)) := by ring
        rw [harg, Complex.cos_add]
        have h1 := cos_sub_one_eq_mul_cosQuot (vk n * ((Real.pi : ℂ) - 2 * (x : ℂ)))
        have h2 := sin_eq_mul_sinQuot (vk n * ((Real.pi : ℂ) - 2 * (x : ℂ)))
        have hid : (H x * (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
              Complex.cos (vk n * (Real.pi - 2 * x)) -
            Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
              Complex.sin (vk n * (Real.pi - 2 * x))) -
            H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x))) +
            vk n * (H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
              Complex.sin (latticePoint n j * (Real.pi - 2 * x))) =
            vk n * (H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
              (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                  cosQuot (vk n * (Real.pi - 2 * x)) -
                Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                  (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))) := by
          rw [eq_add_of_sub_eq h1, h2]; ring
        rw [hid, inv_mul_cancel_left₀ hvk0]
      have h_quad1_int : IntervalIntegrable
          (fun x : ℝ ↦ H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
            (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                cosQuot (vk n * (Real.pi - 2 * x)) -
              Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                (sinQuot (vk n * (Real.pi - 2 * x)) - 1))))
          MeasureTheory.volume b (Real.pi - b) :=
        ((h_diff1.add (h_sin_lin.const_mul (vk n))).const_mul (vk n)⁻¹).congr fun x _ ↦
          (h_pt1 x).symm
      have hsplit : (∫ x in b..(Real.pi - b),
            H x * Complex.cos ((latticePoint n j + vk n) * (Real.pi - 2 * x))) -
          (∫ x in b..(Real.pi - b),
            H x * Complex.cos (latticePoint n j * (Real.pi - 2 * x))) =
          vk n * ((∫ x in b..(Real.pi - b),
            H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
              (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                  cosQuot (vk n * (Real.pi - 2 * x)) -
                Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                  (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))) -
            ∫ x in b..(Real.pi - b),
              H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
                Complex.sin (latticePoint n j * (Real.pi - 2 * x))) := by
        rw [← intervalIntegral.integral_sub (h_cos_shift _) (h_cos_shift _),
          ← intervalIntegral.integral_sub h_quad1_int h_sin_lin,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [h_pt1 x]
        generalize Complex.cos ((latticePoint n j + vk n) * (Real.pi - 2 * x)) = c1,
          Complex.cos (latticePoint n j * (Real.pi - 2 * x)) = c0,
          H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
            Complex.sin (latticePoint n j * (Real.pi - 2 * x)) = s
        field_simp
        ring
      rw [hsplit, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h_rhs_int : MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ ‖H x‖ * (2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖))
          (Set.Icc b (Real.pi - b)) := hH.norm.mul_const _
      have hq_int : ‖∫ x in b..(Real.pi - b),
            H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
              (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                  cosQuot (vk n * (Real.pi - 2 * x)) -
                Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                  (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))‖ ≤ C * ‖vk n‖ := by
        calc _ ≤ ∫ x in b..(Real.pi - b),
              ‖H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
                (Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                    cosQuot (vk n * (Real.pi - 2 * x)) -
                  Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                    (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))‖ :=
              intervalIntegral.norm_integral_le_integral_norm hb_le
          _ ≤ ∫ x in b..(Real.pi - b),
              ‖H x‖ * (2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖) := by
              refine intervalIntegral.integral_mono_on hb_le h_quad1_int.norm
                (h_rhs_int.mono_set (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
                fun x hx ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (h_quad_bound x hx).1 (norm_nonneg _)
          _ = C * ‖vk n‖ := by
              rw [intervalIntegral.integral_mul_const]; dsimp only [C]; ring
      calc ‖_ - _‖ ≤ ‖_‖ + ‖_‖ := norm_sub_le _ _
        _ ≤ C * ‖vk n‖ + _ := add_le_add_left hq_int _
    · by_cases hvk0 : vk n = 0
      · simp [hvk0]
      have h_diff2 := (h_sin_shift (latticePoint n j + vk n)).sub (h_sin_shift (latticePoint n j))
      have h_pt2 (x : ℝ) :
          H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
            (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                cosQuot (vk n * (Real.pi - 2 * x)) +
              Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                (sinQuot (vk n * (Real.pi - 2 * x)) - 1))) =
          (vk n)⁻¹ *
            ((H x * Complex.sin ((latticePoint n j + vk n) * (Real.pi - 2 * x)) -
              H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x))) -
              vk n * (H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
                Complex.cos (latticePoint n j * (Real.pi - 2 * x)))) := by
        have harg : (latticePoint n j + vk n) * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            latticePoint n j * ((Real.pi : ℂ) - 2 * (x : ℂ)) +
              vk n * ((Real.pi : ℂ) - 2 * (x : ℂ)) := by ring
        rw [harg, Complex.sin_add]
        have h1 := cos_sub_one_eq_mul_cosQuot (vk n * ((Real.pi : ℂ) - 2 * (x : ℂ)))
        have h2 := sin_eq_mul_sinQuot (vk n * ((Real.pi : ℂ) - 2 * (x : ℂ)))
        have hid : (H x * (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
              Complex.cos (vk n * (Real.pi - 2 * x)) +
            Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
              Complex.sin (vk n * (Real.pi - 2 * x))) -
            H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x))) -
            vk n * (H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
              Complex.cos (latticePoint n j * (Real.pi - 2 * x))) =
            vk n * (H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
              (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                  cosQuot (vk n * (Real.pi - 2 * x)) +
                Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                  (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))) := by
          rw [eq_add_of_sub_eq h1, h2]; ring
        rw [hid, inv_mul_cancel_left₀ hvk0]
      have h_quad2_int : IntervalIntegrable
          (fun x : ℝ ↦ H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
            (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                cosQuot (vk n * (Real.pi - 2 * x)) +
              Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                (sinQuot (vk n * (Real.pi - 2 * x)) - 1))))
          MeasureTheory.volume b (Real.pi - b) :=
        ((h_diff2.sub (h_cos_lin.const_mul (vk n))).const_mul (vk n)⁻¹).congr fun x _ ↦
          (h_pt2 x).symm
      have hsplit : (∫ x in b..(Real.pi - b),
            H x * Complex.sin ((latticePoint n j + vk n) * (Real.pi - 2 * x))) -
          (∫ x in b..(Real.pi - b),
            H x * Complex.sin (latticePoint n j * (Real.pi - 2 * x))) =
          vk n * ((∫ x in b..(Real.pi - b),
            H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
              (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                  cosQuot (vk n * (Real.pi - 2 * x)) +
                Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                  (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))) +
            ∫ x in b..(Real.pi - b),
              H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
                Complex.cos (latticePoint n j * (Real.pi - 2 * x))) := by
        rw [← intervalIntegral.integral_sub (h_sin_shift _) (h_sin_shift _),
          ← intervalIntegral.integral_add h_quad2_int h_cos_lin,
          ← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [h_pt2 x, mul_add, mul_inv_cancel_left₀ hvk0]
        exact (sub_add_cancel _ _).symm
      rw [hsplit, norm_mul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have h_rhs_int : MeasureTheory.IntegrableOn
          (fun x : ℝ ↦ ‖H x‖ * (2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖))
          (Set.Icc b (Real.pi - b)) := hH.norm.mul_const _
      have hq_int : ‖∫ x in b..(Real.pi - b),
            H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
              (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                  cosQuot (vk n * (Real.pi - 2 * x)) +
                Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                  (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))‖ ≤ C * ‖vk n‖ := by
        calc _ ≤ ∫ x in b..(Real.pi - b),
              ‖H x * (((Real.pi : ℂ) - 2 * (x : ℂ)) *
                (Complex.sin (latticePoint n j * (Real.pi - 2 * x)) *
                    cosQuot (vk n * (Real.pi - 2 * x)) +
                  Complex.cos (latticePoint n j * (Real.pi - 2 * x)) *
                    (sinQuot (vk n * (Real.pi - 2 * x)) - 1)))‖ :=
              intervalIntegral.norm_integral_le_integral_norm hb_le
          _ ≤ ∫ x in b..(Real.pi - b),
              ‖H x‖ * (2 * Real.pi ^ 2 * Real.exp Real.pi * ‖vk n‖) := by
              refine intervalIntegral.integral_mono_on hb_le h_quad2_int.norm
                (h_rhs_int.mono_set (by rw [Set.uIcc_of_le hb_le])).intervalIntegrable
                fun x hx ↦ ?_
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (h_quad_bound x hx).2 (norm_nonneg _)
          _ = C * ‖vk n‖ := by
              rw [intervalIntegral.integral_mul_const]; dsimp only [C]; ring
      calc ‖_ + _‖ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
        _ ≤ C * ‖vk n‖ + _ := add_le_add_left hq_int _
  refine ⟨Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_, Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_⟩
  · have h_ev_c : ∀ᶠ n : ℤ in Filter.cocompact ℤ,
        C * ‖vk n‖ +
          ‖∫ x in b..(Real.pi - b),
            H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
              Complex.sin (latticePoint n j * (Real.pi - 2 * x))‖ < c := by
      have ht := ((tendsto_const_nhds (x := C)).mul hvk.norm).add hlin_sin.norm
      rw [norm_zero, mul_zero, add_zero] at ht
      exact Metric.tendsto_nhds.mp ht c hc |>.mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
        exact hn
    filter_upwards [h_small, h_ev_c] with n hn1 hnc
    exact ((hstep n hn1).1).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hnc.le (norm_nonneg _))
  · have h_ev_c : ∀ᶠ n : ℤ in Filter.cocompact ℤ,
        C * ‖vk n‖ +
          ‖∫ x in b..(Real.pi - b),
            H x * ((Real.pi : ℂ) - 2 * (x : ℂ)) *
              Complex.cos (latticePoint n j * (Real.pi - 2 * x))‖ < c := by
      have ht := ((tendsto_const_nhds (x := C)).mul hvk.norm).add hlin_cos.norm
      rw [norm_zero, mul_zero, add_zero] at ht
      exact Metric.tendsto_nhds.mp ht c hc |>.mono fun n hn ↦ by
        rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
        exact hn
    filter_upwards [h_small, h_ev_c] with n hn1 hnc
    exact ((hstep n hn1).2).trans (by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hnc.le (norm_nonneg _))

/-- **Theorem 2.1 (lines 288–301, first-order eigenvalue asymptotics)**:
for $\pi / 3 \le a_1 \le a_2 < \pi$, $j \in \mathrm{Fin}\, 2$, and any sequence
$(\lambda_{n,j}^m)_{n \in \mathbb{Z}}$ of zeros of $\Delta_j^m$ with
$\varkappa_{n,j}^m := \lambda_{n,j}^m - (n - j / 2) \to 0$ as $|n| \to \infty$, we have
$\varkappa_{n,j}^m = -\frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} K^m(x)\cos((2n - j)x)\,dx
- \frac{1}{\pi}\int_{a_1/2}^{\pi - a_1/2} G^m(x)\sin((2n - j)x)\,dx + o(\varkappa_{n,j}^m)$
as $|n| \to \infty$. -/
theorem eigenvalue_remainder_asymptotic
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m j : Fin 2)
    {lam : ℤ → ℂ}
    (h_zero : ∀ᶠ n : ℤ in Filter.cocompact ℤ, charFun P Q a₁ a₂ m j (lam n) = 0)
    (h_lim : Filter.Tendsto (fun n : ℤ ↦ lam n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ))
      (Filter.cocompact ℤ) (nhds 0)) :
    let varkappa (n : ℤ) : ℂ := lam n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ)
    Asymptotics.IsLittleO (Filter.cocompact ℤ)
      (fun n : ℤ ↦
        varkappa n -
          (-(1 / (Real.pi : ℂ)) *
              (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - (j : ℂ)) * x)) -
            (1 / (Real.pi : ℂ)) *
              (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - (j : ℂ)) * x))))
      varkappa := by
  intro varkappa
  have hpi := Real.pi_pos
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hb_le : a₁ / 2 ≤ Real.pi - a₁ / 2 := by linarith
  have hsub : Set.Icc (a₁ / 2) (Real.pi - a₁ / 2) ⊆ Set.Icc 0 Real.pi :=
    Set.Icc_subset_Icc (by linarith) (by linarith)
  have hK := (integrableOn_kernelK (by linarith) (by linarith) hP hQ m).mono_set hsub
  have hG := (integrableOn_kernelG (by linarith) (by linarith) hP hQ m).mono_set hsub
  have hvk_lim : Filter.Tendsto varkappa (Filter.cocompact ℤ) (nhds 0) := h_lim
  obtain ⟨hK_cos_o, hK_sin_o⟩ :=
    integral_cos_sin_shift_isLittleO (by linarith) (by linarith) hK j hvk_lim
  obtain ⟨hG_cos_o, hG_sin_o⟩ :=
    integral_cos_sin_shift_isLittleO (by linarith) (by linarith) hG j hvk_lim
  have h_sin_o : Asymptotics.IsLittleO (Filter.cocompact ℤ)
      (fun n : ℤ ↦ varkappa n - Complex.sin (varkappa n * Real.pi) / Real.pi) varkappa := by
    rw [Asymptotics.isLittleO_iff]; intro c hc
    have h_small : ∀ᶠ n : ℤ in Filter.cocompact ℤ, ‖varkappa n‖ ≤ 1 :=
      (Metric.tendsto_nhds.mp hvk_lim 1 zero_lt_one).mono fun n hn ↦ by
        rw [dist_zero_right] at hn; exact hn.le
    have h_ev_c : ∀ᶠ n : ℤ in Filter.cocompact ℤ,
        ‖varkappa n‖ * (Real.pi * Real.exp Real.pi) < c := by
      have ht := hvk_lim.norm.mul_const (Real.pi * Real.exp Real.pi)
      rw [norm_zero, zero_mul] at ht
      exact (Metric.tendsto_nhds.mp ht c hc).mono fun n hn ↦ by
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hn
    filter_upwards [h_small, h_ev_c] with n hn1 hnc
    have heq : varkappa n - Complex.sin (varkappa n * Real.pi) / Real.pi =
        varkappa n * (1 - sinQuot (varkappa n * Real.pi)) := by
      rw [sin_eq_mul_sinQuot (varkappa n * Real.pi)]
      field_simp [hpi_c]
    rw [heq, norm_mul]
    have hq_le : ‖1 - sinQuot (varkappa n * Real.pi)‖ ≤
        ‖varkappa n‖ * (Real.pi * Real.exp Real.pi) := by
      rw [norm_sub_rev]
      refine (norm_sinQuot_sub_one_le _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le]
      have harg_le : ‖varkappa n‖ * Real.pi ≤ Real.pi := by nlinarith
      calc ‖varkappa n‖ * Real.pi * Real.exp (‖varkappa n‖ * Real.pi)
          ≤ ‖varkappa n‖ * Real.pi * Real.exp Real.pi := by gcongr
        _ = ‖varkappa n‖ * (Real.pi * Real.exp Real.pi) := by ring
    have hmul := mul_le_mul_of_nonneg_left (hq_le.trans (le_of_lt hnc)) (norm_nonneg (varkappa n))
    exact hmul.trans_eq (mul_comm _ _)
  have hcos_int (n : ℤ) : Complex.cos ((n : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ n := by
    have h : (n : ℂ) * (Real.pi : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_cos, Real.cos_int_mul_pi]; push_cast; ring
  have hsin_int (n : ℤ) : Complex.sin ((n : ℂ) * (Real.pi : ℂ)) = 0 := by
    have h : (n : ℂ) * (Real.pi : ℂ) = (((n : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  have hneg_pow (n : ℤ) : (-1 : ℂ) ^ (-n) * (-1 : ℂ) ^ n = 1 := by
    rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), neg_add_cancel, zpow_zero]
  have h_scale_o {f : ℤ → ℂ} (hf : Asymptotics.IsLittleO (Filter.cocompact ℤ) f varkappa) :
      Asymptotics.IsLittleO (Filter.cocompact ℤ)
        (fun n : ℤ ↦ ((-1 : ℂ) ^ (-n) / (Real.pi : ℂ)) * f n) varkappa := by
    rw [Asymptotics.isLittleO_iff] at hf ⊢
    intro c hc
    filter_upwards [hf (mul_pos hc hpi)] with n hn
    rw [norm_mul, norm_div, Complex.norm_zpow, norm_neg, norm_one, one_zpow,
      Complex.norm_real, Real.norm_of_nonneg hpi.le, one_div_mul_eq_div,
      div_le_iff₀ hpi]
    linarith
  fin_cases j
  · have hev_eq : (fun n : ℤ ↦
        varkappa n -
          (-(1 / (Real.pi : ℂ)) *
              (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x)) -
            (1 / (Real.pi : ℂ)) *
              (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x)))) =ᶠ[
        Filter.cocompact ℤ]
        fun n : ℤ ↦
          (varkappa n - Complex.sin (varkappa n * Real.pi) / Real.pi) -
            ((-1 : ℂ) ^ (-n) / (Real.pi : ℂ)) *
              (((∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelK P Q a₁ a₂ m x *
                    Complex.cos ((latticePoint n 0 + varkappa n) * (Real.pi - 2 * x))) -
                ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelK P Q a₁ a₂ m x *
                    Complex.cos (latticePoint n 0 * (Real.pi - 2 * x))) -
               ((∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelG P Q a₁ a₂ m x *
                    Complex.sin ((latticePoint n 0 + varkappa n) * (Real.pi - 2 * x))) -
                ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelG P Q a₁ a₂ m x *
                    Complex.sin (latticePoint n 0 * (Real.pi - 2 * x)))) := by
      filter_upwards [h_zero] with n hzn
      have hz0 : charFun P Q a₁ a₂ m 0 (lam n) = 0 := hzn
      rw [charFun_zero_eq_charIntegral1 ha₁ ha₁₂ ha₂pi hP hQ, charIntegral1_def] at hz0
      have hlam_eq : lam n = latticePoint n 0 + varkappa n := by
        simp [latticePoint_def, varkappa]
      have hsin_lead : Complex.sin (lam n * Real.pi) =
          (-1 : ℂ) ^ n * Complex.sin (varkappa n * Real.pi) := by
        have harg : lam n * (Real.pi : ℂ) =
            (n : ℂ) * (Real.pi : ℂ) + varkappa n * (Real.pi : ℂ) := by
          rw [hlam_eq]; simp [latticePoint_def]; ring
        rw [harg, Complex.sin_add, hsin_int, hcos_int]; ring
      have hIK0 : (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * Complex.cos (latticePoint n 0 * (Real.pi - 2 * x))) =
          (-1 : ℂ) ^ n *
            ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x) := by
        rw [← intervalIntegral.integral_const_mul]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have harg : latticePoint n 0 * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            (n : ℂ) * (Real.pi : ℂ) - 2 * (n : ℂ) * (x : ℂ) := by
          simp [latticePoint_def]; ring
        rw [harg, Complex.cos_sub, hcos_int, hsin_int]
        simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]
        ring
      have hIG0 : (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * Complex.sin (latticePoint n 0 * (Real.pi - 2 * x))) =
          -((-1 : ℂ) ^ n *
            ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x)) := by
        rw [← intervalIntegral.integral_const_mul]
        have hneg_int : -(∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              (-1 : ℂ) ^ n *
                (kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x))) =
            ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              -((-1 : ℂ) ^ n *
                (kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x))) :=
          (intervalIntegral.integral_neg).symm
        rw [hneg_int]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have harg : latticePoint n 0 * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            (n : ℂ) * (Real.pi : ℂ) - 2 * (n : ℂ) * (x : ℂ) := by
          simp [latticePoint_def]; ring
        rw [harg, Complex.sin_sub, hcos_int, hsin_int]
        simp only [Fin.val_zero, CharP.cast_eq_zero, sub_zero]
        ring
      rw [hlam_eq] at hz0
      have hcomb := congr_arg (fun z : ℂ ↦ ((-1 : ℂ) ^ (-n) / (Real.pi : ℂ)) * z) hz0
      rw [hlam_eq] at hsin_lead
      rw [mul_zero] at hcomb
      have h1 : (Real.pi : ℂ)⁻¹ * (-1 : ℂ) ^ (-n) * (-1 : ℂ) ^ n = (Real.pi : ℂ)⁻¹ := by
        rw [mul_assoc, hneg_pow, mul_one]
      linear_combination hcomb -
        ((-1 : ℂ) ^ (-n) / (Real.pi : ℂ)) * (hsin_lead + hIK0 - hIG0) -
        (Complex.sin (varkappa n * Real.pi) +
          (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x)) +
          ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x)) * h1
    change Asymptotics.IsLittleO (Filter.cocompact ℤ) (fun n : ℤ ↦
      varkappa n -
        (-(1 / (Real.pi : ℂ)) *
            (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x)) -
          (1 / (Real.pi : ℂ)) *
            (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelG P Q a₁ a₂ m x *
                Complex.sin ((2 * (n : ℂ) - ((0 : Fin 2) : ℂ)) * x)))) varkappa
    refine (h_sin_o.sub (h_scale_o (hK_cos_o.sub hG_sin_o))).congr'
      hev_eq.symm Filter.EventuallyEq.rfl
  · have hev_eq : (fun n : ℤ ↦
        varkappa n -
          (-(1 / (Real.pi : ℂ)) *
              (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) -
            (1 / (Real.pi : ℂ)) *
              (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)))) =ᶠ[
        Filter.cocompact ℤ]
        fun n : ℤ ↦
          (varkappa n - Complex.sin (varkappa n * Real.pi) / Real.pi) +
            ((-1 : ℂ) ^ (-n) / (Real.pi : ℂ)) *
              (((∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelK P Q a₁ a₂ m x *
                    Complex.sin ((latticePoint n 1 + varkappa n) * (Real.pi - 2 * x))) -
                ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelK P Q a₁ a₂ m x *
                    Complex.sin (latticePoint n 1 * (Real.pi - 2 * x))) +
               ((∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelG P Q a₁ a₂ m x *
                    Complex.cos ((latticePoint n 1 + varkappa n) * (Real.pi - 2 * x))) -
                ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelG P Q a₁ a₂ m x *
                    Complex.cos (latticePoint n 1 * (Real.pi - 2 * x)))) := by
      filter_upwards [h_zero] with n hzn
      have hz1 : charFun P Q a₁ a₂ m 1 (lam n) = 0 := hzn
      rw [charFun_one_eq_charIntegral2 ha₁ ha₁₂ ha₂pi hP hQ, charIntegral2_def] at hz1
      have hlam_eq : lam n = latticePoint n 1 + varkappa n := by
        simp [latticePoint_def, varkappa]
      have hcos_lead : -Complex.cos (lam n * Real.pi) =
          -((-1 : ℂ) ^ n * Complex.sin (varkappa n * Real.pi)) := by
        have harg : lam n * (Real.pi : ℂ) =
            ((n : ℂ) * (Real.pi : ℂ) + varkappa n * (Real.pi : ℂ)) - (Real.pi : ℂ) / 2 := by
          rw [hlam_eq]; simp [latticePoint_def]; ring
        rw [harg, Complex.cos_sub_pi_div_two, Complex.sin_add, hsin_int, hcos_int]; ring
      have hJK0 : (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * Complex.sin (latticePoint n 1 * (Real.pi - 2 * x))) =
          -((-1 : ℂ) ^ n *
            ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) := by
        rw [← intervalIntegral.integral_const_mul]
        have hneg_int : -(∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              (-1 : ℂ) ^ n *
                (kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x))) =
            ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              -((-1 : ℂ) ^ n *
                (kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x))) :=
          (intervalIntegral.integral_neg).symm
        rw [hneg_int]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have harg : latticePoint n 1 * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            ((n : ℂ) * (Real.pi : ℂ) - (2 * (n : ℂ) - 1) * (x : ℂ)) - (Real.pi : ℂ) / 2 := by
          simp [latticePoint_def]; ring
        rw [harg, Complex.sin_sub_pi_div_two, Complex.cos_sub, hcos_int, hsin_int]
        simp only [Fin.val_one', Nat.one_mod, Nat.cast_one]
        ring
      have hJG0 : (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * Complex.cos (latticePoint n 1 * (Real.pi - 2 * x))) =
          -((-1 : ℂ) ^ n *
            ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) := by
        rw [← intervalIntegral.integral_const_mul]
        have hneg_int : -(∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              (-1 : ℂ) ^ n *
                (kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x))) =
            ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              -((-1 : ℂ) ^ n *
                (kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x))) :=
          (intervalIntegral.integral_neg).symm
        rw [hneg_int]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have harg : latticePoint n 1 * ((Real.pi : ℂ) - 2 * (x : ℂ)) =
            ((n : ℂ) * (Real.pi : ℂ) - (2 * (n : ℂ) - 1) * (x : ℂ)) - (Real.pi : ℂ) / 2 := by
          simp [latticePoint_def]; ring
        rw [harg, Complex.cos_sub_pi_div_two, Complex.sin_sub, hcos_int, hsin_int]
        simp only [Fin.val_one', Nat.one_mod, Nat.cast_one]
        ring
      rw [hlam_eq] at hz1
      have hcomb := congr_arg (fun z : ℂ ↦ ((-1 : ℂ) ^ (-n) / (Real.pi : ℂ)) * z) hz1
      rw [hlam_eq] at hcos_lead
      rw [mul_zero] at hcomb
      have h1 : (Real.pi : ℂ)⁻¹ * (-1 : ℂ) ^ (-n) * (-1 : ℂ) ^ n = (Real.pi : ℂ)⁻¹ := by
        rw [mul_assoc, hneg_pow, mul_one]
      linear_combination -hcomb +
        ((-1 : ℂ) ^ (-n) / (Real.pi : ℂ)) * (hcos_lead + hJK0 + hJG0) -
        (Complex.sin (varkappa n * Real.pi) +
          (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) +
          ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) * h1
    change Asymptotics.IsLittleO (Filter.cocompact ℤ) (fun n : ℤ ↦
      varkappa n -
        (-(1 / (Real.pi : ℂ)) *
            (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) -
          (1 / (Real.pi : ℂ)) *
            (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelG P Q a₁ a₂ m x *
                Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)))) varkappa
    refine (h_sin_o.add (h_scale_o (hK_sin_o.add hG_cos_o))).congr'
      hev_eq.symm Filter.EventuallyEq.rfl

private lemma summable_sq_intervalIntegral_two_int {f : ℝ → ℂ}
    (hf : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi))) :
    Summable (fun n : ℤ ↦ ‖∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)‖ ^ 2) ∧
    Summable (fun n : ℤ ↦ ‖∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)‖ ^ 2) := by
  have hpi := Real.pi_pos
  have hint : MeasureTheory.IntegrableOn f (Set.Icc 0 Real.pi) := hf.integrable one_le_two
  let c (n : ℤ) : ℂ := fourierCoeffOn Real.pi_pos f n
  have hc_sum : Summable (fun n : ℤ ↦ ‖c n‖ ^ 2) := summable_sq_fourierCoeffOn_Icc hf
  have hc_neg : Summable (fun n : ℤ ↦ ‖c (-n)‖ ^ 2) :=
    (Equiv.neg ℤ).summable_iff.mpr hc_sum
  have hint_c (n : ℤ) : IntervalIntegrable
      (fun x : ℝ ↦ f x * Complex.cos (2 * (n : ℂ) * (x : ℂ))) MeasureTheory.volume 0 Real.pi := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.cos (2 * (n : ℂ) * (x : ℂ))) := by fun_prop
    exact ((hint.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
      (by rw [Set.uIcc_of_le hpi.le])).intervalIntegrable
  have hint_s (n : ℤ) : IntervalIntegrable
      (fun x : ℝ ↦ f x * Complex.sin (2 * (n : ℂ) * (x : ℂ))) MeasureTheory.volume 0 Real.pi := by
    have hcont : Continuous (fun x : ℝ ↦ Complex.sin (2 * (n : ℂ) * (x : ℂ))) := by fun_prop
    exact ((hint.mul_continuousOn hcont.continuousOn isCompact_Icc).mono_set
      (by rw [Set.uIcc_of_le hpi.le])).intervalIntegrable
  have hc_rel (n : ℤ) :
      c n = (1 / (Real.pi : ℂ)) *
        ((∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)) -
          Complex.I * ∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)) := by
    dsimp only [c]
    rw [fourierCoeffOn_eq_integral, sub_zero]
    simp only [smul_eq_mul, Complex.real_smul, Complex.ofReal_div, Complex.ofReal_one]
    congr 1
    rw [← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_sub (hint_c n) ((hint_s n).const_mul Complex.I)]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [fourier_coe_apply]
    have hexp : 2 * (Real.pi : ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x : ℂ) / (Real.pi : ℂ) =
        -(2 * (n : ℂ) * (x : ℂ)) * Complex.I := by
      push_cast; field_simp [Real.pi_ne_zero]
    rw [hexp, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]; ring
  have hc_neg_rel (n : ℤ) :
      c (-n) = (1 / (Real.pi : ℂ)) *
        ((∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)) +
          Complex.I * ∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)) := by
    have h1 := hc_rel (-n)
    have hcos_eq : (∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * ((-n : ℤ) : ℂ) * x)) =
        ∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x) := by
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have : 2 * ((-n : ℤ) : ℂ) * (x : ℂ) = -(2 * (n : ℂ) * (x : ℂ)) := by push_cast; ring
      rw [this, Complex.cos_neg]
    have hsin_eq : (∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * ((-n : ℤ) : ℂ) * x)) =
        -∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x) := by
      rw [← intervalIntegral.integral_neg]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      have : 2 * ((-n : ℤ) : ℂ) * (x : ℂ) = -(2 * (n : ℂ) * (x : ℂ)) := by push_cast; ring
      rw [this, Complex.sin_neg]; ring
    rw [hcos_eq, hsin_eq] at h1
    linear_combination h1
  have hpi_c : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h_le (n : ℤ) :
      ‖∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)‖ ^ 2 ≤
        (Real.pi ^ 2 / 2) * (‖c n‖ ^ 2 + ‖c (-n)‖ ^ 2) ∧
      ‖∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)‖ ^ 2 ≤
        (Real.pi ^ 2 / 2) * (‖c n‖ ^ 2 + ‖c (-n)‖ ^ 2) := by
    have h1' : (Real.pi : ℂ) * c n =
        (∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)) -
          Complex.I * ∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x) := by
      rw [hc_rel n, ← mul_assoc, mul_one_div_cancel hpi_c, one_mul]
    have h2' : (Real.pi : ℂ) * c (-n) =
        (∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)) +
          Complex.I * ∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x) := by
      rw [hc_neg_rel n, ← mul_assoc, mul_one_div_cancel hpi_c, one_mul]
    have hcos_id : (∫ x in (0 : ℝ)..Real.pi, f x * Complex.cos (2 * n * x)) =
        ((Real.pi : ℂ) / 2) * (c n + c (-n)) := by
      rw [div_mul_eq_mul_div, eq_div_iff (two_ne_zero' ℂ)]
      linear_combination -(h1' + h2')
    have hsin_id : (∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)) =
        ((Real.pi : ℂ) * Complex.I / 2) * (c n - c (-n)) := by
      rw [div_mul_eq_mul_div, eq_div_iff (two_ne_zero' ℂ)]
      linear_combination -((h1' - h2') * Complex.I) +
        (2 * ∫ x in (0 : ℝ)..Real.pi, f x * Complex.sin (2 * n * x)) * Complex.I_sq
    have hsq_add : ‖c n + c (-n)‖ ^ 2 ≤ 2 * (‖c n‖ ^ 2 + ‖c (-n)‖ ^ 2) := by
      have htri := norm_add_le (c n) (c (-n))
      nlinarith [sq_nonneg (‖c n‖ - ‖c (-n)‖), norm_nonneg (c n + c (-n))]
    have hsq_sub : ‖c n - c (-n)‖ ^ 2 ≤ 2 * (‖c n‖ ^ 2 + ‖c (-n)‖ ^ 2) := by
      have htri := norm_sub_le (c n) (c (-n))
      nlinarith [sq_nonneg (‖c n‖ - ‖c (-n)‖), norm_nonneg (c n - c (-n))]
    have hpi_norm : ‖(Real.pi : ℂ) / 2‖ = Real.pi / 2 := by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpi.le, Complex.norm_ofNat]
    have hpiI_norm : ‖(Real.pi : ℂ) * Complex.I / 2‖ = Real.pi / 2 := by
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpi.le,
        Complex.norm_I, mul_one, Complex.norm_ofNat]
    refine ⟨?_, ?_⟩
    · rw [hcos_id, norm_mul, hpi_norm]
      nlinarith [sq_nonneg (Real.pi / 2)]
    · rw [hsin_id, norm_mul, hpiI_norm]
      nlinarith [sq_nonneg (Real.pi / 2)]
  have hdom : Summable (fun n : ℤ ↦ (Real.pi ^ 2 / 2) * (‖c n‖ ^ 2 + ‖c (-n)‖ ^ 2)) :=
    (hc_sum.add hc_neg).mul_left _
  exact ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (h_le n).1) hdom,
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun n ↦ (h_le n).2) hdom⟩

private lemma summable_sq_intervalIntegral_shifted {f : ℝ → ℂ} {b : ℝ}
    (hb0 : 0 ≤ b) (hbpi : b ≤ Real.pi / 2)
    (hf0 : ∀ x, x ∉ Set.Ioo b (Real.pi - b) → f x = 0)
    (hf_mem : MeasureTheory.MemLp f 2 (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)))
    (j : Fin 2) :
    Summable (fun n : ℤ ↦
      ‖∫ x in b..(Real.pi - b), f x * Complex.cos ((2 * (n : ℂ) - (j : ℂ)) * x)‖ ^ 2) ∧
    Summable (fun n : ℤ ↦
      ‖∫ x in b..(Real.pi - b), f x * Complex.sin ((2 * (n : ℂ) - (j : ℂ)) * x)‖ ^ 2) := by
  have hpi := Real.pi_pos
  have hb_le : b ≤ Real.pi - b := by linarith
  have hext (g : ℝ → ℂ) :
      (∫ x in b..(Real.pi - b), f x * g x) = ∫ x in (0 : ℝ)..Real.pi, f x * g x := by
    have hsub : Set.Ioc b (Real.pi - b) ⊆ Set.Ioc 0 Real.pi :=
      Set.Ioc_subset_Ioc hb0 (by linarith)
    rw [intervalIntegral.integral_of_le hb_le, intervalIntegral.integral_of_le hpi.le]
    have hind : (∫ x in Set.Ioc 0 Real.pi,
        (Set.Ioc b (Real.pi - b)).indicator (fun y ↦ f y * g y) x) =
        ∫ x in Set.Ioc b (Real.pi - b), f x * g x := by
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.mpr hsub]
    rw [← hind]
    refine MeasureTheory.setIntegral_congr_ae measurableSet_Ioc ?_
    have hnull : ({b, Real.pi - b} : Set ℝ)ᶜ ∈ MeasureTheory.ae MeasureTheory.volume :=
      MeasureTheory.mem_ae_iff.mpr (by rw [compl_compl]; exact Set.toFinite _ |>.measure_zero _)
    filter_upwards [hnull] with x _ _
    by_cases hmem : x ∈ Set.Ioc b (Real.pi - b)
    · rw [Set.indicator_of_mem hmem]
    · rw [Set.indicator_of_notMem hmem]; simp [hf0 x fun h ↦ hmem (Set.Ioo_subset_Ioc_self h)]
  fin_cases j
  · obtain ⟨hc, hs⟩ := summable_sq_intervalIntegral_two_int hf_mem
    refine ⟨?_, ?_⟩
    · convert hc using 2 with n; simp only [CharP.cast_eq_zero, sub_zero]; congr 2; exact hext _
    · convert hs using 2 with n; simp only [CharP.cast_eq_zero, sub_zero]; congr 2; exact hext _
  · have hfc_mem : MeasureTheory.MemLp (fun x : ℝ ↦ f x * Complex.cos (x : ℂ)) 2
        (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) :=
      hf_mem.mono (hf_mem.aestronglyMeasurable.mul (by fun_prop))
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, ← Complex.ofReal_cos, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_cos_le_one x))
    have hfs_mem : MeasureTheory.MemLp (fun x : ℝ ↦ f x * Complex.sin (x : ℂ)) 2
        (MeasureTheory.volume.restrict (Set.Icc 0 Real.pi)) :=
      hf_mem.mono (hf_mem.aestronglyMeasurable.mul (by fun_prop))
        (Filter.Eventually.of_forall fun x ↦ by
          rw [norm_mul, ← Complex.ofReal_sin, Complex.norm_real, Real.norm_eq_abs]
          exact mul_le_of_le_one_right (norm_nonneg _) (Real.abs_sin_le_one x))
    obtain ⟨hcc, hcs⟩ := summable_sq_intervalIntegral_two_int hfc_mem
    obtain ⟨hsc, hss⟩ := summable_sq_intervalIntegral_two_int hfs_mem
    have hint_trig {g h : ℝ → ℂ} (hg : MeasureTheory.IntegrableOn g (Set.Icc 0 Real.pi))
        (hh : Continuous h) :
        IntervalIntegrable (fun x ↦ g x * h x) MeasureTheory.volume 0 Real.pi :=
      ((hg.mul_continuousOn hh.continuousOn isCompact_Icc).mono_set
        (by rw [Set.uIcc_of_le hpi.le])).intervalIntegrable
    have hint_fc := hfc_mem.integrable one_le_two
    have hint_fs := hfs_mem.integrable one_le_two
    have h_cos_bound (n : ℤ) :
        ‖∫ x in b..(Real.pi - b),
            f x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)‖ ^ 2 ≤
          2 * (‖∫ x in (0 : ℝ)..Real.pi, (f x * Complex.cos x) * Complex.cos (2 * n * x)‖ ^ 2 +
            ‖∫ x in (0 : ℝ)..Real.pi, (f x * Complex.sin x) * Complex.sin (2 * n * x)‖ ^ 2) := by
      rw [hext]
      have hid : (∫ x in (0 : ℝ)..Real.pi,
            f x * Complex.cos ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) =
          (∫ x in (0 : ℝ)..Real.pi, (f x * Complex.cos x) * Complex.cos (2 * n * x)) +
          ∫ x in (0 : ℝ)..Real.pi, (f x * Complex.sin x) * Complex.sin (2 * n * x) := by
        rw [← intervalIntegral.integral_add (hint_trig hint_fc (by fun_prop))
          (hint_trig hint_fs (by fun_prop))]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have harg : (2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * (x : ℂ) =
            2 * (n : ℂ) * (x : ℂ) - (x : ℂ) := by
          simp only [Fin.val_one', Nat.one_mod, Nat.cast_one]; ring
        rw [harg, Complex.cos_sub]; ring
      rw [hid]
      set I1 := ∫ x in (0 : ℝ)..Real.pi, (f x * Complex.cos x) * Complex.cos (2 * n * x)
      set I2 := ∫ x in (0 : ℝ)..Real.pi, (f x * Complex.sin x) * Complex.sin (2 * n * x)
      have htri := norm_add_le I1 I2
      nlinarith [sq_nonneg (‖I1‖ - ‖I2‖), norm_nonneg (I1 + I2)]
    have h_sin_bound (n : ℤ) :
        ‖∫ x in b..(Real.pi - b),
            f x * Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)‖ ^ 2 ≤
          2 * (‖∫ x in (0 : ℝ)..Real.pi, (f x * Complex.cos x) * Complex.sin (2 * n * x)‖ ^ 2 +
            ‖∫ x in (0 : ℝ)..Real.pi, (f x * Complex.sin x) * Complex.cos (2 * n * x)‖ ^ 2) := by
      rw [hext]
      have hid : (∫ x in (0 : ℝ)..Real.pi,
            f x * Complex.sin ((2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * x)) =
          (∫ x in (0 : ℝ)..Real.pi, (f x * Complex.cos x) * Complex.sin (2 * n * x)) -
          ∫ x in (0 : ℝ)..Real.pi, (f x * Complex.sin x) * Complex.cos (2 * n * x) := by
        rw [← intervalIntegral.integral_sub (hint_trig hint_fc (by fun_prop))
          (hint_trig hint_fs (by fun_prop))]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        have harg : (2 * (n : ℂ) - ((1 : Fin 2) : ℂ)) * (x : ℂ) =
            2 * (n : ℂ) * (x : ℂ) - (x : ℂ) := by
          simp only [Fin.val_one', Nat.one_mod, Nat.cast_one]; ring
        rw [harg, Complex.sin_sub]; ring
      rw [hid]
      set I1 := ∫ x in (0 : ℝ)..Real.pi, (f x * Complex.cos x) * Complex.sin (2 * n * x)
      set I2 := ∫ x in (0 : ℝ)..Real.pi, (f x * Complex.sin x) * Complex.cos (2 * n * x)
      have htri := norm_sub_le I1 I2
      nlinarith [sq_nonneg (‖I1‖ - ‖I2‖), norm_nonneg (I1 - I2)]
    exact ⟨Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h_cos_bound ((hcc.add hss).mul_left 2),
      Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) h_sin_bound ((hcs.add hsc).mul_left 2)⟩

/-- **Theorem 2.1 (lines 288–301, $\ell^2(\mathbb{Z})$ remainder summability)**:
for $\pi / 3 \le a_1 \le a_2 < \pi$, $j \in \mathrm{Fin}\, 2$, and any sequence
$(\lambda_{n,j}^m)_{n \in \mathbb{Z}}$ of zeros of $\Delta_j^m$ with
$\varkappa_{n,j}^m := \lambda_{n,j}^m - (n - j / 2) \to 0$ as $|n| \to \infty$, we have
$\sum_{n \in \mathbb{Z}} \|\varkappa_{n,j}^m\|^2 < \infty$. -/
theorem summable_sq_eigenvalue_remainder
    {P Q : ℝ → Matrix (Fin 2) (Fin 2) ℂ} {a₁ a₂ : ℝ}
    (ha₁ : Real.pi / 3 ≤ a₁) (ha₁₂ : a₁ ≤ a₂) (ha₂pi : a₂ < Real.pi)
    (hP : IsDiracPotential a₁ P) (hQ : IsDiracPotential a₂ Q) (m j : Fin 2)
    {lam : ℤ → ℂ}
    (h_zero : ∀ᶠ n : ℤ in Filter.cocompact ℤ, charFun P Q a₁ a₂ m j (lam n) = 0)
    (h_lim : Filter.Tendsto (fun n : ℤ ↦ lam n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ))
      (Filter.cocompact ℤ) (nhds 0)) :
    Summable (fun n : ℤ ↦ ‖lam n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ)‖ ^ 2) := by
  have hpi := Real.pi_pos
  let varkappa (n : ℤ) : ℂ := lam n - (((n : ℝ) - (j : ℝ) / 2 : ℝ) : ℂ)
  let mainTerm (n : ℤ) : ℂ :=
    -(1 / (Real.pi : ℂ)) *
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - (j : ℂ)) * x)) -
      (1 / (Real.pi : ℂ)) *
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - (j : ℂ)) * x))
  have ho := eigenvalue_remainder_asymptotic ha₁ ha₁₂ ha₂pi hP hQ m j h_zero h_lim
  have hK_mem := memLp_kernelK (by linarith) (by linarith) hP hQ m
  have hG_mem := memLp_kernelG (by linarith) (by linarith) hP hQ m
  obtain ⟨hK_sum, _⟩ := summable_sq_intervalIntegral_shifted (by linarith) (by linarith)
    (fun x hx ↦ kernelK_eq_zero_of_notMem_Ioo (by linarith) ha₁₂ m hx) hK_mem j
  obtain ⟨_, hG_sum⟩ := summable_sq_intervalIntegral_shifted (by linarith) (by linarith)
    (fun x hx ↦ kernelG_eq_zero_of_notMem_Ioo (by linarith) ha₁₂ m hx) hG_mem j
  have hmain_sum : Summable (fun n : ℤ ↦ ‖mainTerm n‖ ^ 2) := by
    have hle (n : ℤ) : ‖mainTerm n‖ ^ 2 ≤
        (2 / Real.pi ^ 2) *
          (‖∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - (j : ℂ)) * x)‖ ^ 2 +
           ‖∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - (j : ℂ)) * x)‖ ^ 2) := by
      dsimp only [mainTerm]
      set IK := ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
        kernelK P Q a₁ a₂ m x * Complex.cos ((2 * (n : ℂ) - (j : ℂ)) * x)
      set IG := ∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
        kernelG P Q a₁ a₂ m x * Complex.sin ((2 * (n : ℂ) - (j : ℂ)) * x)
      have htri := norm_sub_le (-(1 / (Real.pi : ℂ)) * IK) ((1 / (Real.pi : ℂ)) * IG)
      rw [norm_mul, norm_neg, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hpi.le, norm_mul, norm_div, norm_one, Complex.norm_real,
        Real.norm_of_nonneg hpi.le] at htri
      have hsq : (1 / Real.pi * ‖IK‖ + 1 / Real.pi * ‖IG‖) ^ 2 ≤
          2 / Real.pi ^ 2 * (‖IK‖ ^ 2 + ‖IG‖ ^ 2) := by
        calc (1 / Real.pi * ‖IK‖ + 1 / Real.pi * ‖IG‖) ^ 2
            = (1 / Real.pi ^ 2) * (‖IK‖ + ‖IG‖) ^ 2 := by ring
          _ ≤ (1 / Real.pi ^ 2) * (2 * (‖IK‖ ^ 2 + ‖IG‖ ^ 2)) := by
              gcongr; nlinarith [sq_nonneg (‖IK‖ - ‖IG‖)]
          _ = 2 / Real.pi ^ 2 * (‖IK‖ ^ 2 + ‖IG‖ ^ 2) := by ring
      nlinarith [norm_nonneg (-(1 / (Real.pi : ℂ)) * IK - (1 / (Real.pi : ℂ)) * IG)]
    exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle ((hK_sum.add hG_sum).mul_left _)
  have hev_le : ∀ᶠ n : ℤ in Filter.cocompact ℤ,
      ‖varkappa n‖ ^ 2 ≤ 4 * ‖mainTerm n‖ ^ 2 := by
    filter_upwards [Asymptotics.isLittleO_iff.mp ho (c := 1 / 2) (by norm_num)] with n hn
    have htri : ‖varkappa n‖ ≤ ‖mainTerm n‖ + ‖varkappa n - mainTerm n‖ := by
      simpa [add_sub_cancel] using norm_add_le (mainTerm n) (varkappa n - mainTerm n)
    have hvk_le : ‖varkappa n‖ ≤ 2 * ‖mainTerm n‖ := by linarith
    nlinarith [norm_nonneg (varkappa n), norm_nonneg (mainTerm n)]
  rw [Filter.eventually_iff, Filter.mem_cocompact] at hev_le
  obtain ⟨K, hK_comp, hK_sub⟩ := hev_le
  obtain ⟨B, hB⟩ := hK_comp.isBounded.subset_closedBall 0
  obtain ⟨N, hN⟩ := exists_nat_ge (B + 1)
  let W : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  have houtside : ∀ n : ℤ, n ∉ W → ‖varkappa n‖ ^ 2 ≤ 4 * ‖mainTerm n‖ ^ 2 := by
    intro n hnW
    refine hK_sub fun hnK ↦ hnW ?_
    have hdist : dist n 0 ≤ B := Metric.mem_closedBall.mp (hB hnK)
    rw [Int.dist_eq, Int.cast_zero, sub_zero, abs_le] at hdist
    rw [Finset.mem_Icc]
    have h1 : -(N : ℤ) ≤ n := by
      exact_mod_cast (show -(N : ℝ) ≤ (n : ℝ) by linarith [hdist.1])
    have h2 : n ≤ (N : ℤ) := by
      exact_mod_cast (show (n : ℝ) ≤ (N : ℝ) by linarith [hdist.2])
    exact ⟨h1, h2⟩
  let g : ℤ → ℝ := fun n ↦ if n ∈ W then ‖varkappa n‖ ^ 2 else 4 * ‖mainTerm n‖ ^ 2
  have hg_sum : Summable g := by
    let diff : ℤ → ℝ := fun n ↦ if n ∈ W then ‖varkappa n‖ ^ 2 - 4 * ‖mainTerm n‖ ^ 2 else 0
    have hdiff : Summable diff :=
      summable_of_ne_finset_zero (s := W) fun n hn ↦ by simp [diff, hn]
    exact (hdiff.add (hmain_sum.mul_left 4)).congr fun n ↦ by
      by_cases hn : n ∈ W <;> simp [diff, g, hn]
  exact Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _)
    (fun n ↦ by
      change ‖varkappa n‖ ^ 2 ≤ g n
      by_cases hn : n ∈ W
      · simp [g, hn]
      · simp only [g, hn, ↓reduceIte]
        exact houtside n hn) hg_sum

private lemma potEntry1_half_pi_diag :
    potEntry1 ((Set.Ioo (Real.pi / 2) Real.pi).indicator (diracPotentialMatrix 1 0)) =
      (Set.Ioo (Real.pi / 2) Real.pi).indicator 1 := by
  ext x; rw [potEntry1_apply]
  by_cases hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi
  · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx]; simp [diracPotentialMatrix_zero_zero]
  · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx]; rfl

private lemma potEntry2_half_pi_diag :
    potEntry2 ((Set.Ioo (Real.pi / 2) Real.pi).indicator (diracPotentialMatrix 1 0)) = 0 := by
  ext x; rw [potEntry2_apply]
  by_cases hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi
  · rw [Set.indicator_of_mem hx]; simp [diracPotentialMatrix_zero_one]
  · rw [Set.indicator_of_notMem hx]; rfl

private lemma isDiracPotential_half_pi_diag :
    IsDiracPotential (Real.pi / 2)
      ((Set.Ioo (Real.pi / 2) Real.pi).indicator (diracPotentialMatrix 1 0)) := by
  rw [isDiracPotential_iff]
  have hp1 := potEntry1_half_pi_diag
  have hp2 := potEntry2_half_pi_diag
  refine ⟨fun x _ ↦ ?_, ?_, ?_, fun x hx ↦ ?_⟩
  · by_cases hx' : x ∈ Set.Ioo (Real.pi / 2) Real.pi
    · rw [Set.indicator_of_mem hx', hp1, hp2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx']
    · rw [Set.indicator_of_notMem hx', hp1, hp2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [hx']
  · rw [hp1]
    have : Fact (MeasureTheory.volume (Set.Icc (0 : ℝ) Real.pi) < ⊤) :=
      ⟨isCompact_Icc.measure_lt_top⟩
    exact (MeasureTheory.memLp_const (1 : ℂ)).indicator measurableSet_Ioo.nullMeasurableSet
  · rw [hp2]; exact MeasureTheory.MemLp.zero
  · refine Set.indicator_of_notMem (fun h ↦ ?_) (diracPotentialMatrix 1 0)
    have h1 := h.1; have h2 := hx.2; linarith

private lemma kernelK_and_kernelG_3pi8_half_pi_diag :
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ := 0
    let Q := (Set.Ioo (Real.pi / 2) Real.pi).indicator (diracPotentialMatrix 1 0)
    kernelG P Q (3 * Real.pi / 8) (Real.pi / 2) 0 = 0 ∧
    ∀ x : ℝ, kernelK P Q (3 * Real.pi / 8) (Real.pi / 2) 0 x =
      (Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)).indicator (fun _ ↦ (1 : ℂ)) x := by
  intro P Q
  have hq1 := potEntry1_half_pi_diag
  have hq2 := potEntry2_half_pi_diag
  have hemp : Set.Ioo (Real.pi / 2) (Real.pi - Real.pi / 2) = ∅ := Set.Ioo_eq_empty (by linarith)
  have hG_zero : kernelG P Q (3 * Real.pi / 8) (Real.pi / 2) 0 = 0 := by
    ext x
    have hG2 : kernelG2 Q (Real.pi / 2) x = 0 := by
      rw [kernelG2_def]
      by_cases hx : x ∈ Set.Ioo ((Real.pi / 2) / 2) (Real.pi - (Real.pi / 2) / 2)
      · rw [Set.indicator_of_mem hx, hq2, hemp, Set.indicator_empty]; simp
      · rw [Set.indicator_of_notMem hx]
    simp [kernelG_def, kernelG1_def, kernelG12_def, kernelG21_def, P, potEntry1_zero,
      potEntry2_zero, alpha12PQ_zero_left, alpha12QP_zero_right, hG2]
  refine ⟨hG_zero, fun x ↦ ?_⟩
  have hK1 : kernelK1 P (3 * Real.pi / 8) 0 x = 0 := by rw [kernelK1_def]; simp [P]
  have hK12 : kernelK12 P Q (3 * Real.pi / 8) (Real.pi / 2) 0 x = 0 := by
    rw [kernelK12_def]; simp [P]
  have hK21 : kernelK21 P Q (3 * Real.pi / 8) (Real.pi / 2) 0 x = 0 := by
    rw [kernelK21_def]; simp [P]
  rw [kernelK_def, hK1, hK12, hK21, zero_add, add_zero, add_zero]
  by_cases hx : x ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)
  · have hx_band : x ∈ Set.Ioo ((Real.pi / 2) / 2) (Real.pi - (Real.pi / 2) / 2) :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have hx_shift : x + (Real.pi / 2) / 2 ∈ Set.Ioo (Real.pi / 2) Real.pi :=
      ⟨by linarith [hx.1], by linarith [hx.2]⟩
    rw [kernelK2_of_mem Q (Real.pi / 2) hx_band, hemp, Set.indicator_empty, hq1,
      Set.indicator_of_mem hx_shift, Set.indicator_of_mem hx]
    simp
  · have hx_band : x ∉ Set.Ioo ((Real.pi / 2) / 2) (Real.pi - (Real.pi / 2) / 2) :=
      fun hmem ↦ hx ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
    rw [kernelK2_of_notMem Q (Real.pi / 2) hx_band, Set.indicator_of_notMem hx]

/-- Concrete standing-assumption counterexample for the swapped trigonometric display in
Theorem 2.1 (lines 296–299 of `DiracTwoDelays.tex`): for $a_1 = 3\pi / 8$, $a_2 = \pi / 2$
(which satisfies Section 1's standing inequalities $\pi / 3 \le a_1 < 2\pi / 5$,
$\pi / 3 \le a_2 < \pi$, and $a_1 < a_2$, as well as $(a_1, a_2) \in R_1$), $m = 0$, $j = 0$,
$P = 0$, and $Q = \mathbf{1}_{(\pi/2, \pi)} \mathrm{diag}(1, -1)$, we have
$G^0 \equiv 0$ and $K^0 = \mathbf{1}_{(\pi/4, 3\pi/4)}$, so the printed $\sin$/$\cos$ leading term
vanishes identically for every $n \in \mathbb{Z}$, whereas the true asymptotic remainder
$\varkappa_{n,0}^0 = (-1)^k / (\pi (2k + 1)) + o(1 / (2k + 1))$ is nonzero for all sufficiently
large odd integers $n = 2k + 1$, refuting the printed $o(\varkappa_{n,0}^0)$ display. -/
theorem theorem2_1_swapped_trig_counterexample :
    let a₁ := 3 * Real.pi / 8
    let a₂ := Real.pi / 2
    let P : ℝ → Matrix (Fin 2) (Fin 2) ℂ := 0
    let Q := (Set.Ioo (Real.pi / 2) Real.pi).indicator (diracPotentialMatrix 1 0)
    (Real.pi / 3 ≤ a₁ ∧ a₁ < 2 * Real.pi / 5) ∧
      (Real.pi / 3 ≤ a₂ ∧ a₂ < Real.pi) ∧ a₁ < a₂ ∧ (a₁, a₂) ∈ delayRegionR1 ∧
      IsDiracPotential a₁ P ∧ IsDiracPotential a₂ Q ∧
      (∀ n : ℤ,
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK P Q a₁ a₂ 0 x * Complex.sin (2 * n * x)) +
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelG P Q a₁ a₂ 0 x * Complex.cos (2 * n * x)) = 0) ∧
      ∃ lam : ℤ → ℂ,
        (∀ᶠ n : ℤ in Filter.cocompact ℤ,
          lam n ∈ Metric.ball ((n : ℂ)) (1 / 4) ∧
          charFun P Q a₁ a₂ 0 0 (lam n) = 0) ∧
        (∀ᶠ k : ℤ in Filter.cocompact ℤ,
          lam (2 * k + 1) - ((2 * k + 1 : ℤ) : ℂ) ≠ 0) ∧
        ¬ Asymptotics.IsLittleO (Filter.cocompact ℤ)
          (fun n : ℤ ↦ (lam n - (n : ℂ)) -
            ((1 / (Real.pi : ℂ)) *
                (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelK P Q a₁ a₂ 0 x * Complex.sin (2 * n * x)) +
              (1 / (Real.pi : ℂ)) *
                (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
                  kernelG P Q a₁ a₂ 0 x * Complex.cos (2 * n * x))))
          (fun n : ℤ ↦ lam n - (n : ℂ)) := by
  intro a₁ a₂ P Q
  have hpi := Real.pi_pos
  have ha₁_ge : Real.pi / 3 ≤ a₁ := by dsimp only [a₁]; linarith
  have ha₁_lt : a₁ < 2 * Real.pi / 5 := by dsimp only [a₁]; linarith
  have ha₂_ge : Real.pi / 3 ≤ a₂ := by dsimp only [a₂]; linarith
  have ha₂pi : a₂ < Real.pi := by dsimp only [a₂]; linarith
  have ha₁₂ : a₁ < a₂ := by dsimp only [a₁, a₂]; linarith
  have hR1 : (a₁, a₂) ∈ delayRegionR1 := by
    rw [mem_delayRegionR1_iff, mem_delayRegionR_iff]
    refine ⟨⟨ha₁_ge.lt_of_ne' (by dsimp only [a₁]; linarith), ha₁_lt,
      ha₂_ge.lt_of_ne' (by dsimp only [a₂]; linarith), ha₂pi, ha₁₂⟩,
      by dsimp only [a₂]; linarith, by dsimp only [a₁, a₂]; linarith⟩
  have hP : IsDiracPotential a₁ P := IsDiracPotential.zero a₁
  have hQ : IsDiracPotential a₂ Q := isDiracPotential_half_pi_diag
  obtain ⟨hG0, hK1⟩ := kernelK_and_kernelG_3pi8_half_pi_diag
  have h_outer_le : a₁ / 2 ≤ Real.pi - a₁ / 2 := by dsimp only [a₁]; linarith
  have hle : Real.pi / 4 ≤ 3 * Real.pi / 4 := by linarith
  have h_sub : Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) ⊆
      Set.Ioc (a₁ / 2) (Real.pi - a₁ / 2) := fun x hx ↦
    ⟨by dsimp only [a₁]; linarith [hx.1], by dsimp only [a₁]; linarith [hx.2]⟩
  have h_int_kernelK (f : ℝ → ℂ) :
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2), kernelK P Q a₁ a₂ 0 x * f x) =
        ∫ x in (Real.pi / 4)..(3 * Real.pi / 4), f x := by
    rw [intervalIntegral.integral_of_le h_outer_le, intervalIntegral.integral_of_le hle]
    have hfun : (fun x : ℝ ↦ kernelK P Q a₁ a₂ 0 x * f x) =
        (Set.Ioo (Real.pi / 4) (3 * Real.pi / 4)).indicator f := by
      ext x; rw [hK1 x]
      by_cases hx : x ∈ Set.Ioo (Real.pi / 4) (3 * Real.pi / 4) <;> simp [hx]
    rw [hfun, MeasureTheory.setIntegral_indicator measurableSet_Ioo,
      Set.inter_eq_self_of_subset_right h_sub]
    exact MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc
  have hsin_int (z : ℤ) : Complex.sin ((z : ℂ) * (Real.pi : ℂ)) = 0 := by
    have h : (z : ℂ) * (Real.pi : ℂ) = (((z : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_sin, Real.sin_int_mul_pi, Complex.ofReal_zero]
  have hcos_int (z : ℤ) : Complex.cos ((z : ℂ) * (Real.pi : ℂ)) = (-1 : ℂ) ^ z := by
    have h : (z : ℂ) * (Real.pi : ℂ) = (((z : ℝ) * Real.pi : ℝ) : ℂ) := by push_cast; ring
    rw [h, ← Complex.ofReal_cos, Real.cos_int_mul_pi]; push_cast; ring
  have hswap_zero : ∀ n : ℤ,
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
        kernelK P Q a₁ a₂ 0 x * Complex.sin (2 * n * x)) +
      (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
        kernelG P Q a₁ a₂ 0 x * Complex.cos (2 * n * x)) = 0 := by
    intro n
    rw [hG0]
    simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, add_zero]
    rw [h_int_kernelK (fun x : ℝ ↦ Complex.sin (2 * (n : ℂ) * (x : ℂ)))]
    by_cases hn0 : n = 0
    · simp [hn0]
    · have h2n : (2 * (n : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr hn0)
      have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 4) (3 * Real.pi / 4),
          HasDerivAt (fun t : ℝ ↦ -Complex.cos (2 * (n : ℂ) * (t : ℂ)) / (2 * (n : ℂ)))
            (Complex.sin (2 * (n : ℂ) * (x : ℂ))) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * (n : ℂ) * (t : ℂ)) (2 * (n : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * (n : ℂ))
        have h2 := ((Complex.hasDerivAt_cos _).comp x h1).neg.div_const (2 * (n : ℂ))
        simpa [neg_div, h2n] using h2
      have hint_sin : IntervalIntegrable (fun x : ℝ ↦ Complex.sin (2 * (n : ℂ) * (x : ℂ)))
          MeasureTheory.volume (Real.pi / 4) (3 * Real.pi / 4) :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.sin (2 * (n : ℂ) * (x : ℂ))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_sin]
      have h34 : 2 * (n : ℂ) * ((3 * Real.pi / 4 : ℝ) : ℂ) =
          (n : ℂ) * (Real.pi : ℂ) + (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
      have h14 : 2 * (n : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) =
          (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) := by push_cast; ring
      rw [h34, h14, Complex.cos_add, hsin_int, hcos_int]
      rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hev : (-1 : ℂ) ^ (k + k) = 1 := by rw [← two_mul, zpow_mul]; norm_num
        rw [hev]; ring
      · have harg : ((2 * k + 1 : ℤ) : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
            ((k : ℂ) * (Real.pi : ℂ)) + (Real.pi : ℂ) / 2 := by push_cast; ring
        rw [harg, Complex.cos_add_pi_div_two, hsin_int]; ring
  obtain ⟨_, lam, hlam_ev, hlam_lim⟩ :=
    exists_unique_eigenvalue_near_lattice ha₁_ge ha₁₂.le ha₂pi hP hQ 0 0
  have hlam_ev' : ∀ᶠ n : ℤ in Filter.cocompact ℤ,
      lam n ∈ Metric.ball ((n : ℂ)) (1 / 4) ∧ charFun P Q a₁ a₂ 0 0 (lam n) = 0 := by
    simpa using hlam_ev
  have ho := eigenvalue_remainder_asymptotic ha₁_ge ha₁₂.le ha₂pi hP hQ 0 0
    (hlam_ev.mono fun _ h ↦ h.2) hlam_lim
  have ho_half := Asymptotics.isLittleO_iff.mp ho (c := 1 / 2) (by norm_num)
  have hodd_coc : Filter.Tendsto (fun k : ℤ ↦ 2 * k + 1)
      (Filter.cocompact ℤ) (Filter.cocompact ℤ) := by
    rw [Filter.tendsto_def]
    intro s hs
    obtain ⟨K, hK, hsK⟩ := Filter.mem_cocompact.mp hs
    refine Filter.mem_cocompact.mpr ⟨(fun k : ℤ ↦ 2 * k + 1) ⁻¹' K,
      ((isCompact_iff_finite.mp hK).preimage fun a _ b _ (h : 2 * a + 1 = 2 * b + 1) ↦
        by omega).isCompact,
      fun k hk ↦ hsK hk⟩
  have hodd_nz : ∀ᶠ k : ℤ in Filter.cocompact ℤ,
      lam (2 * k + 1) - ((2 * k + 1 : ℤ) : ℂ) ≠ 0 := by
    filter_upwards [hodd_coc.eventually ho_half] with k hk hvk0
    have hcos_odd :
        (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
          kernelK P Q a₁ a₂ 0 x *
            Complex.cos (2 * ((2 * k + 1 : ℤ) : ℂ) * (x : ℂ))) =
        -((-1 : ℂ) ^ k / ((2 * k + 1 : ℤ) : ℂ)) := by
      rw [h_int_kernelK (fun x : ℝ ↦ Complex.cos (2 * ((2 * k + 1 : ℤ) : ℂ) * (x : ℂ)))]
      have h2n : (2 * ((2 * k + 1 : ℤ) : ℂ)) ≠ 0 :=
        mul_ne_zero (by norm_num) (Int.cast_ne_zero.mpr (by omega))
      have hderiv : ∀ x ∈ Set.uIcc (Real.pi / 4) (3 * Real.pi / 4),
          HasDerivAt (fun t : ℝ ↦ Complex.sin (2 * ((2 * k + 1 : ℤ) : ℂ) * (t : ℂ)) /
              (2 * ((2 * k + 1 : ℤ) : ℂ)))
            (Complex.cos (2 * ((2 * k + 1 : ℤ) : ℂ) * (x : ℂ))) x := fun x _ ↦ by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * ((2 * k + 1 : ℤ) : ℂ) * (t : ℂ))
            (2 * ((2 * k + 1 : ℤ) : ℂ)) x := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (2 * ((2 * k + 1 : ℤ) : ℂ))
        have h2 := ((Complex.hasDerivAt_sin _).comp x h1).div_const (2 * ((2 * k + 1 : ℤ) : ℂ))
        rwa [mul_div_cancel_right₀ _ h2n] at h2
      have hint_cos : IntervalIntegrable
          (fun x : ℝ ↦ Complex.cos (2 * ((2 * k + 1 : ℤ) : ℂ) * (x : ℂ)))
          MeasureTheory.volume (Real.pi / 4) (3 * Real.pi / 4) :=
        (by fun_prop : Continuous fun x : ℝ ↦
          Complex.cos (2 * ((2 * k + 1 : ℤ) : ℂ) * (x : ℂ))).intervalIntegrable _ _
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_cos]
      have h34 : 2 * ((2 * k + 1 : ℤ) : ℂ) * ((3 * Real.pi / 4 : ℝ) : ℂ) =
          ((3 * k + 1 : ℤ) : ℂ) * (Real.pi : ℂ) + (Real.pi : ℂ) / 2 := by push_cast; ring
      have h14 : 2 * ((2 * k + 1 : ℤ) : ℂ) * ((Real.pi / 4 : ℝ) : ℂ) =
          (k : ℂ) * (Real.pi : ℂ) + (Real.pi : ℂ) / 2 := by push_cast; ring
      rw [h34, h14, Complex.sin_add_pi_div_two, Complex.sin_add_pi_div_two, hcos_int, hcos_int]
      have h3k : (-1 : ℂ) ^ (3 * k + 1) = -((-1 : ℂ) ^ k) := by
        have hpow : (3 * k + 1 : ℤ) = 2 * k + (k + 1) := by ring
        rw [hpow, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul,
          zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; norm_num
      rw [h3k]
      have hk_ne : ((2 * k + 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.mpr (by omega)
      field_simp [hk_ne]; ring
    simp only [Fin.val_zero, CharP.cast_eq_zero, zero_div, sub_zero] at hk
    dsimp only [a₁, a₂] at hk hcos_odd
    have hvk0' : lam (2 * k + 1) - (((2 * k + 1 : ℤ) : ℝ) : ℂ) = 0 := by simpa using hvk0
    rw [hvk0', zero_sub, hG0, hcos_odd] at hk
    simp only [Pi.zero_apply, zero_mul, intervalIntegral.integral_zero, mul_zero, sub_zero,
      norm_neg, norm_mul, norm_div, norm_one, Complex.norm_zpow, one_zpow,
      Complex.norm_real, Real.norm_of_nonneg hpi.le, norm_zero] at hk
    have hpos_rhs : 0 < (1 / Real.pi) * (1 / ‖((2 * k + 1 : ℤ) : ℂ)‖) :=
      mul_pos (one_div_pos.mpr hpi) (one_div_pos.mpr (norm_pos_iff.mpr
        (Int.cast_ne_zero.mpr (by omega))))
    linarith
  have hnot_littleO : ¬ Asymptotics.IsLittleO (Filter.cocompact ℤ)
      (fun n : ℤ ↦ (lam n - (n : ℂ)) -
        ((1 / (Real.pi : ℂ)) *
            (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelK P Q a₁ a₂ 0 x * Complex.sin (2 * n * x)) +
          (1 / (Real.pi : ℂ)) *
            (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
              kernelG P Q a₁ a₂ 0 x * Complex.cos (2 * n * x))))
      (fun n : ℤ ↦ lam n - (n : ℂ)) := by
    intro h_o
    have h_half := Asymptotics.isLittleO_iff.mp h_o (c := 1 / 2) (by norm_num)
    have h_ev : ∀ᶠ k : ℤ in Filter.cocompact ℤ,
        ‖lam (2 * k + 1) - ((2 * k + 1 : ℤ) : ℂ)‖ ≤
          (1 / 2 : ℝ) * ‖lam (2 * k + 1) - ((2 * k + 1 : ℤ) : ℂ)‖ ∧
          lam (2 * k + 1) - ((2 * k + 1 : ℤ) : ℂ) ≠ 0 := by
      filter_upwards [hodd_coc.eventually h_half, hodd_nz] with k hk hnz
      have hpr := hswap_zero (2 * k + 1)
      have hpr' : (1 / (Real.pi : ℂ)) *
          (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelK P Q a₁ a₂ 0 x * Complex.sin (2 * ((2 * k + 1 : ℤ) : ℂ) * (x : ℂ))) +
          (1 / (Real.pi : ℂ)) *
          (∫ x in (a₁ / 2)..(Real.pi - a₁ / 2),
            kernelG P Q a₁ a₂ 0 x * Complex.cos (2 * ((2 * k + 1 : ℤ) : ℂ) * (x : ℂ))) = 0 := by
        simpa [← mul_add] using congrArg ((1 / (Real.pi : ℂ)) * ·) hpr
      rw [hpr', sub_zero] at hk
      exact ⟨hk, hnz⟩
    obtain ⟨k, hle_k, hnz_k⟩ := h_ev.exists
    have hpos : 0 < ‖lam (2 * k + 1) - ((2 * k + 1 : ℤ) : ℂ)‖ := norm_pos_iff.mpr hnz_k
    linarith
  exact ⟨⟨ha₁_ge, ha₁_lt⟩, ⟨ha₂_ge, ha₂pi⟩, ha₁₂, hR1, hP, hQ, hswap_zero,
    lam, hlam_ev', hodd_nz, hnot_littleO⟩

end Papers.arxiv_2308_08439
