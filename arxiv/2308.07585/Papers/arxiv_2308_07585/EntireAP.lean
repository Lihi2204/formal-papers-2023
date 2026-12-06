/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergii Favorov, "Generalized Fourier
   quasicrystals and almost periodic sets", arXiv:2308.07585v1,
   https://arxiv.org/abs/2308.07585. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_07585.SmallFreq

import Papers.arxiv_2308_07585.MeasureAP
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Almost Periodicity of `F(z) = e^{g(z)} f(z)`

Formalization of Theorem 2 (`main.tex:451-523`) from Section 3 of S. Yu. Favorov,
*"Generalized Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`):

1. **Substrip uniform bounds (`canonicalEntireAP_substrip_bound`)**:
   `F(z) = e^{g(z)} f(z)` is uniformly bounded on every closed horizontal substrip `[α, β]` of
   `ℂ₊` and `ℂ₋`, and Phragmén–Lindelöf extends this bound across `ℝ` to every closed horizontal
   strip in `ℂ`.
2. **Horizontal Bohr almost periodicity and Theorem 2 (`theorem2_canonicalEntireAP`)**:
   Bohr's primitive theorem along `y = 1` and Hadamard three-lines line-to-strip almost periodicity
   establish `IsEntireAlmostPeriodic (canonicalEntireAP a Γ b)` with zero set `A` and exact
   analytic vanishing multiplicities `multisetCount a {x}`.

## Main declarations

* `Papers.arxiv_2308_07585.theorem2_canonicalEntireAP`.

## Source correspondence

* `main.tex` (`arXiv:2308.07585v1`, Equations (19)–(20), `main.tex:453,457`):
  Theorem 2 (`main.tex:451-460`).
-/

open Filter MeasureTheory Metric Set
open scoped Topology

namespace Papers.arxiv_2308_07585

private lemma two_pi_I_mul_real_mul_real (γ x : ℝ) :
    2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ) =
      ((2 * Real.pi * γ * x : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

private lemma neg_two_pi_I_mul_real_mul_real (γ x : ℝ) :
    -2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ) =
      ((-2 * Real.pi * γ * x : ℝ) : ℂ) * Complex.I := by
  push_cast; ring

private lemma norm_cexp_two_pi_I_sub_one_le (γ x : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) - 1‖ ≤ 2 := by
  have hexp : ‖Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ))‖ = 1 := by
    rw [two_pi_I_mul_real_mul_real, Complex.norm_exp_ofReal_mul_I]
  calc ‖Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) - 1‖
      ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
    _ = 2 := by rw [hexp, norm_one]; norm_num

private lemma norm_cexp_sub_one_le {w : ℂ} {M : ℝ} (hw : ‖w‖ ≤ M) :
    ‖Complex.exp w - 1‖ ≤ Real.exp M * ‖w‖ := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun u _ ↦ Complex.differentiable_exp.differentiableAt)
    (fun u hu ↦ by
      rw [Complex.deriv_exp, Complex.norm_exp]
      have hu_norm : ‖u‖ ≤ M := by
        rw [segment_eq_image ℝ] at hu
        obtain ⟨t, ht, rfl⟩ := hu
        simp only [smul_zero, zero_add, norm_smul, Real.norm_of_nonneg ht.1]
        nlinarith [norm_nonneg w, ht.2]
      exact Real.exp_le_exp.2 ((Complex.re_le_norm u).trans hu_norm))
    (convex_segment (0 : ℂ) w)
    (left_mem_segment ℝ (0 : ℂ) w) (right_mem_segment ℝ (0 : ℂ) w)
  simpa only [Complex.exp_zero, sub_zero] using hmv

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    (f := fun t : ℝ ↦ Complex.exp ((t : ℂ) * Complex.I))
    (fun t _ ↦ ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp.differentiableAt)
    (fun t _ ↦ by
      have hd : HasDerivAt (fun x : ℝ ↦ Complex.exp ((x : ℂ) * Complex.I))
          (Complex.I * Complex.exp ((t : ℂ) * Complex.I)) t := by
        simpa [mul_comm] using
          ((Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I).cexp
      rw [hd.deriv, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp_ofReal_mul_I])
    (convex_segment (0 : ℝ) θ)
    (left_mem_segment ℝ (0 : ℝ) θ) (right_mem_segment ℝ (0 : ℝ) θ)
  simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, sub_zero, Real.norm_eq_abs,
    one_mul] using hmv

private lemma hasDerivAt_smallFreqTerm (b₀ : ℂ) {γ : ℝ} (hγ : γ ≠ 0) (z : ℂ) :
    HasDerivAt
      (fun w : ℂ ↦ b₀ * ((Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * w) - 1) / (γ : ℂ)))
      (b₀ * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z))) z := by
  have hγc : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (γ : ℂ) * w)
      (2 * Real.pi * Complex.I * (γ : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (γ : ℂ))
  have h2 := ((h1.cexp.sub_const (1 : ℂ)).div_const (γ : ℂ)).const_mul b₀
  convert h2 using 1
  field_simp [hγc]

private lemma norm_smallFreqDerivTerm_le (b₀ : ℂ) {γ R : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) R) :
    ‖b₀ * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z))‖ ≤
      (2 * Real.pi * Real.exp (2 * Real.pi * R)) * ‖b₀‖ := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have hre : (2 * Real.pi * Complex.I * (γ : ℂ) * z).re ≤ 2 * Real.pi * R := by
    calc (2 * Real.pi * Complex.I * (γ : ℂ) * z).re
        ≤ ‖2 * Real.pi * Complex.I * (γ : ℂ) * z‖ := Complex.re_le_norm _
      _ = 2 * Real.pi * γ * ‖z‖ := by
          rw [norm_mul, norm_mul, norm_mul, norm_mul, h2norm, Complex.norm_real,
            Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one,
            Complex.norm_real, Real.norm_of_nonneg hγ0.le]
      _ ≤ 2 * Real.pi * 1 * R := by gcongr
      _ = 2 * Real.pi * R := by ring
  rw [norm_mul, norm_mul, norm_mul, norm_mul, h2norm, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp]
  calc ‖b₀‖ * (2 * Real.pi * Real.exp (2 * Real.pi * Complex.I * (γ : ℂ) * z).re)
      ≤ ‖b₀‖ * (2 * Real.pi * Real.exp (2 * Real.pi * R)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 hre) (by positivity)) (norm_nonneg _)
    _ = (2 * Real.pi * Real.exp (2 * Real.pi * R)) * ‖b₀‖ := by ring

private lemma canonicalEntireAP_substrip_bound_upper {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : ℝ) (y : ℝ), y ∈ Icc α β →
      ‖canonicalEntireAP a Γ b ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
  obtain ⟨B, _, hB⟩ := smallFreqExponent_add_horizLogIntegral_upper_bound hmono hzero hft hα hαβ
  have hf_cont : Continuous (fun y : ℝ ↦ ‖canonicalProduct a ((y : ℂ) * Complex.I)‖) :=
    ((differentiable_canonicalProduct ha hmono hzero).continuous.comp (by fun_prop)).norm
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  refine ⟨max Mf 0 * Real.exp B, by positivity, fun x y hy ↦ ?_⟩
  have hypos : 0 < y := lt_of_lt_of_le hα hy.1
  rw [canonicalEntireAP_def,
    canonicalProduct_eq_mul_cexp_horizLogIntegral ha hmono hzero hypos.ne' x]
  have hrew : Complex.exp (smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I)) *
      (canonicalProduct a ((y : ℂ) * Complex.I) * Complex.exp (horizLogIntegral a y x)) =
      canonicalProduct a ((y : ℂ) * Complex.I) *
        Complex.exp (-Real.pi * Complex.I * b 0 * (x : ℂ)) *
        Complex.exp (smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) +
          horizLogIntegral a y x + Real.pi * Complex.I * b 0 * (x : ℂ)) := by
    rw [mul_left_comm (Complex.exp (smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I))),
      mul_assoc (canonicalProduct a ((y : ℂ) * Complex.I)),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  rw [hrew, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre0 : (-Real.pi * Complex.I * b 0 * (x : ℂ)).re = 0 := by
    rw [b_zero_ofReal hft]; simp [Complex.mul_re]
  rw [hre0, Real.exp_zero, mul_one]
  have hmf_y : ‖canonicalProduct a ((y : ℂ) * Complex.I)‖ ≤ max Mf 0 := by
    have h1 := hMf y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left Mf 0)
  have hre_le : (smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) +
      horizLogIntegral a y x + Real.pi * Complex.I * b 0 * (x : ℂ)).re ≤ B :=
    (Complex.re_le_norm _).trans (hB x y hy)
  exact mul_le_mul hmf_y (Real.exp_le_exp.2 hre_le) (Real.exp_pos _).le (le_max_right Mf 0)

private lemma canonicalEntireAP_substrip_bound_lower {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {α β : ℝ} (hβ : β < 0) (hαβ : α ≤ β) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : ℝ) (y : ℝ), y ∈ Icc α β →
      ‖canonicalEntireAP a Γ b ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
  have hsum0 := summable_norm_b_Ioo_zero_one hft
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have hsum0_nonneg : 0 ≤ ∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, ‖b η.1‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  have ⟨_, _, _, hsupp, _, _⟩ := hft
  have hconj := hft.conj_neg
  have hb_supp : ∀ x : ℝ, x ∉ Γ → b x = 0 := fun x hx ↦ by by_contra hne; exact hx (hsupp hne)
  have hb_neg_supp : ∀ x : ℝ, x ∉ Γ → b (-x) = 0 := fun x hx ↦ by
    rw [hconj x, hb_supp x hx, map_zero]
  obtain ⟨B_tail, hB_tail, htail_le⟩ :=
    tsum_norm_b_mul_exp_Ici_le_of_ge hft (by linarith : 0 < -β)
  let M₀ : ℝ := -α
  have hM₀ : 0 < M₀ := by dsimp only [M₀]; linarith
  let C₁ : ℝ := 2 * Real.pi * M₀ * Real.exp (2 * Real.pi * M₀)
  have hC₁ : 0 ≤ C₁ := by positivity
  let B : ℝ := 3 * C₁ * (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, ‖b η.1‖) + 2 * B_tail
  have hB0 : 0 ≤ B := add_nonneg (mul_nonneg (by positivity) hsum0_nonneg) (by positivity)
  have hf_cont : Continuous (fun y : ℝ ↦ ‖canonicalProduct a ((y : ℂ) * Complex.I)‖) :=
    ((differentiable_canonicalProduct ha hmono hzero).continuous.comp (by fun_prop)).norm
  obtain ⟨Mf, hMf⟩ := (isCompact_Icc (a := α) (b := β)).exists_bound_of_continuousOn
    hf_cont.continuousOn
  refine ⟨max Mf 0 * Real.exp B, by positivity, fun x y hy ↦ ?_⟩
  have hyneg : y < 0 := lt_of_le_of_lt hy.2 hβ
  have hy_abs : -y ≤ M₀ := by dsimp only [M₀]; linarith [hy.1]
  rw [canonicalEntireAP_def,
    canonicalProduct_eq_mul_cexp_horizLogIntegral ha hmono hzero hyneg.ne x]
  let W : ℂ := smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) +
    horizLogIntegral a y x - Real.pi * Complex.I * b 0 * (x : ℂ)
  have hrew : Complex.exp (smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I)) *
      (canonicalProduct a ((y : ℂ) * Complex.I) * Complex.exp (horizLogIntegral a y x)) =
      canonicalProduct a ((y : ℂ) * Complex.I) *
        Complex.exp (Real.pi * Complex.I * b 0 * (x : ℂ)) * Complex.exp W := by
    dsimp only [W]
    rw [mul_left_comm (Complex.exp (smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I))),
      mul_assoc (canonicalProduct a ((y : ℂ) * Complex.I)),
      ← Complex.exp_add, ← Complex.exp_add]
    congr 2; ring
  rw [hrew, norm_mul, norm_mul, Complex.norm_exp, Complex.norm_exp]
  have hre0 : (Real.pi * Complex.I * b 0 * (x : ℂ)).re = 0 := by
    rw [b_zero_ofReal hft]; simp [Complex.mul_re]
  rw [hre0, Real.exp_zero, mul_one]
  have hmf_y : ‖canonicalProduct a ((y : ℂ) * Complex.I)‖ ≤ max Mf 0 := by
    have h1 := hMf y hy
    rw [Real.norm_of_nonneg (norm_nonneg _)] at h1
    exact h1.trans (le_max_left Mf 0)
  let term : ℝ → ℂ := fun γ ↦
    b γ * Complex.exp ((-2 * Real.pi * γ * y : ℝ) : ℂ) *
      ((Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) - 1) / (γ : ℂ))
  let gTerm : ℝ → ℂ := fun γ ↦
    b γ * ((Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
      ((x : ℂ) + (y : ℂ) * Complex.I)) - 1) / (γ : ℂ))
  let gZero : ℝ → ℂ := fun η ↦
    b η * ((Complex.exp (2 * Real.pi * Complex.I * (η : ℂ) * (x : ℂ)) - 1) / (η : ℂ))
  let tZero : ℝ → ℂ := fun η ↦
    starRingEnd ℂ (b η) *
      ((1 - Complex.exp (-2 * Real.pi * Complex.I * (η : ℂ) * (x : ℂ))) / (η : ℂ))
  have hterm_Ioo_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0},
      ‖term γ.1‖ ≤ (2 * Real.pi * |x| * Real.exp (2 * Real.pi * M₀)) * ‖b γ.1‖ := by
    intro γ
    have hγneg : γ.1 < 0 := γ.2.2.2
    have hγpos : 0 < -γ.1 := neg_pos.2 hγneg
    have hsub := norm_cexp_ofReal_mul_I_sub_one_le (2 * Real.pi * γ.1 * x)
    simp only [abs_mul, habs2, abs_of_pos Real.pi_pos] at hsub
    have hexp_le : ‖Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ)‖ ≤
        Real.exp (2 * Real.pi * M₀) := by
      rw [Complex.norm_exp, Complex.ofReal_re, Real.exp_le_exp]
      have hprod_pos : 0 ≤ (-γ.1) * (-y) := mul_nonneg (neg_pos.2 hγneg).le (neg_pos.2 hyneg).le
      have hnonpos : -2 * Real.pi * γ.1 * y ≤ 0 := by
        rw [show -2 * Real.pi * γ.1 * y = -(2 * Real.pi * ((-γ.1) * (-y))) by ring]
        exact neg_nonpos.2 (mul_nonneg (by positivity) hprod_pos)
      have hnonneg : 0 ≤ 2 * Real.pi * M₀ := by positivity
      exact hnonpos.trans hnonneg
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      two_pi_I_mul_real_mul_real]
    calc ‖b γ.1‖ * ‖Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ)‖ *
          (‖Complex.exp (((2 * Real.pi * γ.1 * x : ℝ) : ℂ) * Complex.I) - 1‖ / |γ.1|)
        ≤ ‖b γ.1‖ * Real.exp (2 * Real.pi * M₀) * ((2 * Real.pi * |γ.1| * |x|) / |γ.1|) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
            (div_le_div_of_nonneg_right hsub (abs_nonneg _))
            (div_nonneg (norm_nonneg _) (abs_nonneg _)) (by positivity)
      _ = (2 * Real.pi * |x| * Real.exp (2 * Real.pi * M₀)) * ‖b γ.1‖ := by
          field_simp [hγneg.ne]
  have hterm_Iic_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)},
      ‖term γ.1‖ ≤ 2 * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
    intro γ
    have hγ1 : 1 ≤ -γ.1 := by
      have h := γ.2.2; simp only [mem_Iic] at h; linarith
    have hγpos : 0 < -γ.1 := zero_lt_one.trans_le hγ1
    have hnum := norm_cexp_two_pi_I_sub_one_le γ.1 x
    dsimp only [term]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re,
      norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith : γ.1 < 0)]
    calc ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) *
          (‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1‖ / (-γ.1))
        ≤ ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) * (2 / 1) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two hnum zero_lt_one hγ1) (by positivity)
      _ = 2 * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by ring
  let e1 : {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)} ≃ {η : ℝ // η ∈ Γ ∩ Ici ((1 : ℕ) : ℝ)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  have hsum_Iic_maj : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)} ↦
      ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
    have hup : Summable (fun η : {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)} ↦
        ‖b η.1‖ * Real.exp (-2 * Real.pi * η.1 * (-y))) :=
      e1.summable_iff.2 (summable_b_mul_exp_Ici hft (neg_pos.2 hyneg) 1 le_rfl)
    refine summable_of_sum_le (c := ∑' η : {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)},
        ‖b η.1‖ * Real.exp (-2 * Real.pi * η.1 * (-y))) (fun _ ↦ by positivity) fun s ↦ ?_
    classical
    let s' := s.filter fun γ ↦ b γ.1 ≠ 0
    have hs_eq : (∑ γ ∈ s, ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) =
        ∑ γ ∈ s', ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) := by
      rw [← Finset.sum_filter_add_sum_filter_not s (fun γ ↦ b γ.1 ≠ 0)]
      have h0 : (∑ γ ∈ s.filter (fun γ ↦ ¬ b γ.1 ≠ 0),
          ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) = 0 :=
        Finset.sum_eq_zero fun γ hγ ↦ by
          simp [Classical.not_not.1 (Finset.mem_filter.1 hγ).2]
      rw [h0, add_zero]
    let g : {γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)} // γ ∈ s'} →
        {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)} := fun γ ↦
      ⟨-γ.1.1, ⟨hsupp (by
          rw [Function.mem_support, hconj, map_ne_zero]; exact (Finset.mem_filter.1 γ.2).2),
        by have h := γ.1.2.2; simp only [mem_Iic, mem_Ici] at h ⊢; linarith⟩⟩
    rw [hs_eq, ← Finset.sum_attach]
    calc ∑ γ ∈ s'.attach, ‖b γ.1.1‖ * Real.exp (-2 * Real.pi * γ.1.1 * y)
        = ∑ η ∈ s'.attach.image g, ‖b η.1‖ * Real.exp (-2 * Real.pi * η.1 * (-y)) := by
          rw [Finset.sum_image fun γ₁ _ γ₂ _ h ↦
            Subtype.ext (Subtype.ext (neg_inj.1 (congrArg Subtype.val h)))]
          refine Finset.sum_congr rfl fun γ _ ↦ ?_
          dsimp only [g]; rw [hconj γ.1.1, Complex.norm_conj]; congr 2; ring
      _ ≤ ∑' η : {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)},
            ‖b η.1‖ * Real.exp (-2 * Real.pi * η.1 * (-y)) :=
          hup.sum_le_tsum _ fun _ _ ↦ by positivity
  have hsum_term_Ioo : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0} ↦ term γ.1) :=
    Summable.of_norm_bounded ((summable_norm_b_inter_subset_Icc hft Ioo_subset_Icc_self).mul_left
      (2 * Real.pi * |x| * Real.exp (2 * Real.pi * M₀))) hterm_Ioo_le
  have hsum_term_Iic : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)} ↦ term γ.1) :=
    Summable.of_norm_bounded (hsum_Iic_maj.mul_left 2) hterm_Iic_le
  have hg_diff_le : ∀ η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, ‖gTerm η.1 - gZero η.1‖ ≤ C₁ * ‖b η.1‖ := by
    intro η
    have hηpos : 0 < η.1 := η.2.2.1
    have hηne : (η.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hηpos.ne'
    have hexp : 2 * Real.pi * Complex.I * (η.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ) + ((-2 * Real.pi * η.1 * y : ℝ) : ℂ) := by
      push_cast; linear_combination (2 * Real.pi * (η.1 : ℂ) * (y : ℂ)) * Complex.I_sq
    have hid : gTerm η.1 - gZero η.1 =
        b η.1 * Complex.exp (2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ)) *
          ((Complex.exp ((-2 * Real.pi * η.1 * y : ℝ) : ℂ) - 1) / (η.1 : ℂ)) := by
      dsimp only [gTerm, gZero]; rw [hexp, Complex.exp_add]; field_simp [hηne]; ring
    have hw_norm : ‖((-2 * Real.pi * η.1 * y : ℝ) : ℂ)‖ ≤ 2 * Real.pi * M₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [abs_mul, abs_neg, habs2, abs_of_pos Real.pi_pos, abs_of_pos hηpos,
        abs_of_neg hyneg]
      have hy_nonneg : 0 ≤ -y := by linarith
      calc 2 * Real.pi * η.1 * (-y) ≤ 2 * Real.pi * 1 * M₀ := by gcongr; exact η.2.2.2.le
        _ = 2 * Real.pi * M₀ := by ring
    have hsub1 := norm_cexp_sub_one_le hw_norm
    rw [Complex.norm_real, Real.norm_eq_abs] at hsub1
    simp only [abs_mul, abs_neg, habs2, abs_of_pos Real.pi_pos, abs_of_pos hηpos,
      abs_of_neg hyneg] at hsub1
    have hexp_ix : ‖Complex.exp (2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ))‖ = 1 := by
      rw [two_pi_I_mul_real_mul_real, Complex.norm_exp_ofReal_mul_I]
    rw [hid, norm_mul, norm_mul, hexp_ix, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hηpos.le]
    calc ‖b η.1‖ * (‖Complex.exp ((-2 * Real.pi * η.1 * y : ℝ) : ℂ) - 1‖ / η.1)
        ≤ ‖b η.1‖ * ((Real.exp (2 * Real.pi * M₀) * (2 * Real.pi * η.1 * (-y))) / η.1) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub1 hηpos.le) (norm_nonneg _)
      _ = ‖b η.1‖ * (2 * Real.pi * (-y) * Real.exp (2 * Real.pi * M₀)) := by field_simp [hηpos.ne']
      _ ≤ ‖b η.1‖ * (2 * Real.pi * M₀ * Real.exp (2 * Real.pi * M₀)) := by gcongr
      _ = C₁ * ‖b η.1‖ := by dsimp only [C₁]; ring
  have ht_diff_le : ∀ η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1},
      ‖term (-η.1) - tZero η.1‖ ≤ (2 * C₁) * ‖b η.1‖ := by
    intro η
    have hηpos : 0 < η.1 := η.2.2.1
    have hηne : (η.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hηpos.ne'
    have hid : term (-η.1) - tZero η.1 =
        starRingEnd ℂ (b η.1) *
          ((Complex.exp ((2 * Real.pi * η.1 * y : ℝ) : ℂ) - 1) / (η.1 : ℂ)) *
          (1 - Complex.exp (-2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ))) := by
      dsimp only [term, tZero]; rw [hconj η.1]; push_cast; field_simp [hηne]; ring
    have hw_norm : ‖((2 * Real.pi * η.1 * y : ℝ) : ℂ)‖ ≤ 2 * Real.pi * M₀ := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [abs_mul, habs2, abs_of_pos Real.pi_pos, abs_of_pos hηpos, abs_of_neg hyneg]
      have hy_nonneg : 0 ≤ -y := by linarith
      calc 2 * Real.pi * η.1 * (-y)
          ≤ 2 * Real.pi * 1 * (-y) := by gcongr; exact η.2.2.2.le
        _ ≤ 2 * Real.pi * 1 * M₀ := by gcongr
        _ = 2 * Real.pi * M₀ := by ring
    have hsub1 := norm_cexp_sub_one_le hw_norm
    rw [Complex.norm_real, Real.norm_eq_abs] at hsub1
    simp only [abs_mul, habs2, abs_of_pos Real.pi_pos, abs_of_pos hηpos, abs_of_neg hyneg] at hsub1
    have hnum2 : ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ))‖ ≤ 2 := by
      calc ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ))‖
          ≤ ‖(1 : ℂ)‖ + ‖Complex.exp (-2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ))‖ :=
            norm_sub_le _ _
        _ = 2 := by
            rw [neg_two_pi_I_mul_real_mul_real, Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
    rw [hid, norm_mul, norm_mul, Complex.norm_conj, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hηpos.le]
    have hnonneg_lhs : 0 ≤ ‖b η.1‖ *
        ((Real.exp (2 * Real.pi * M₀) * (2 * Real.pi * η.1 * (-y))) / η.1) := by
      have hy_nonneg : 0 ≤ -y := by linarith
      positivity
    calc ‖b η.1‖ * (‖Complex.exp ((2 * Real.pi * η.1 * y : ℝ) : ℂ) - 1‖ / η.1) *
          ‖1 - Complex.exp (-2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ))‖
        ≤ ‖b η.1‖ * ((Real.exp (2 * Real.pi * M₀) * (2 * Real.pi * η.1 * (-y))) / η.1) * 2 :=
          mul_le_mul (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub1 hηpos.le)
            (norm_nonneg _)) hnum2 (norm_nonneg _) hnonneg_lhs
      _ = ‖b η.1‖ * (4 * Real.pi * (-y) * Real.exp (2 * Real.pi * M₀)) := by
          field_simp [hηpos.ne']; ring
      _ ≤ ‖b η.1‖ * (4 * Real.pi * M₀ * Real.exp (2 * Real.pi * M₀)) := by gcongr
      _ = (2 * C₁) * ‖b η.1‖ := by dsimp only [C₁]; ring
  have hgZero_le : ∀ η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1},
      ‖gZero η.1‖ ≤ (2 * Real.pi * |x|) * ‖b η.1‖ := by
    intro η
    have hηpos : 0 < η.1 := η.2.2.1
    have hsub := norm_cexp_ofReal_mul_I_sub_one_le (2 * Real.pi * η.1 * x)
    simp only [abs_mul, habs2, abs_of_pos Real.pi_pos, abs_of_pos hηpos] at hsub
    dsimp only [gZero]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hηpos.le,
      two_pi_I_mul_real_mul_real]
    calc ‖b η.1‖ * (‖Complex.exp (((2 * Real.pi * η.1 * x : ℝ) : ℂ) * Complex.I) - 1‖ / η.1)
        ≤ ‖b η.1‖ * ((2 * Real.pi * η.1 * |x|) / η.1) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub hηpos.le) (norm_nonneg _)
      _ = (2 * Real.pi * |x|) * ‖b η.1‖ := by field_simp [hηpos.ne']
  have htZero_le : ∀ η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1},
      ‖tZero η.1‖ ≤ (2 * Real.pi * |x|) * ‖b η.1‖ := by
    intro η
    have hηpos : 0 < η.1 := η.2.2.1
    have hsub := norm_cexp_ofReal_mul_I_sub_one_le (-2 * Real.pi * η.1 * x)
    simp only [abs_mul, abs_neg, habs2, abs_of_pos Real.pi_pos, abs_of_pos hηpos] at hsub
    dsimp only [tZero]
    rw [norm_mul, Complex.norm_conj, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hηpos.le, norm_sub_rev, neg_two_pi_I_mul_real_mul_real]
    calc ‖b η.1‖ * (‖Complex.exp (((-2 * Real.pi * η.1 * x : ℝ) : ℂ) * Complex.I) - 1‖ / η.1)
        ≤ ‖b η.1‖ * ((2 * Real.pi * η.1 * |x|) / η.1) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub hηpos.le) (norm_nonneg _)
      _ = (2 * Real.pi * |x|) * ‖b η.1‖ := by field_simp [hηpos.ne']
  have hsum_gZero : Summable (fun η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1} ↦ gZero η.1) :=
    Summable.of_norm_bounded (hsum0.mul_left (2 * Real.pi * |x|)) hgZero_le
  have hsum_tZero : Summable (fun η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1} ↦ tZero η.1) :=
    Summable.of_norm_bounded (hsum0.mul_left (2 * Real.pi * |x|)) htZero_le
  have hsum_gTerm : Summable (fun η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1} ↦ gTerm η.1) := by
    refine Summable.of_norm_bounded (hsum0.mul_left (C₁ + 2 * Real.pi * |x|)) fun η ↦ ?_
    have h1 := hg_diff_le η; have h2 := hgZero_le η
    have htri := norm_sub_norm_le (gTerm η.1) (gZero η.1); nlinarith
  have hsum_tNeg : Summable (fun η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1} ↦ term (-η.1)) := by
    refine Summable.of_norm_bounded (hsum0.mul_left (2 * C₁ + 2 * Real.pi * |x|)) fun η ↦ ?_
    have h1 := ht_diff_le η; have h2 := htZero_le η
    have htri := norm_sub_norm_le (term (-η.1)) (tZero η.1); nlinarith
  have hsplit_lower : (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0}, term γ.1) =
      (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0}, term γ.1) +
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, term γ.1 := by
    let eIio : {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0} ⊕ {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)} ≃
        {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} :=
      { toFun := Sum.elim (fun γ ↦ ⟨γ.1, ⟨γ.2.1, γ.2.2.2⟩⟩)
          (fun γ ↦ ⟨γ.1, ⟨γ.2.1, lt_of_le_of_lt γ.2.2 (by norm_num)⟩⟩)
        invFun := fun γ ↦ if h : -1 < γ.1 then Sum.inl ⟨γ.1, ⟨γ.2.1, ⟨h, γ.2.2⟩⟩⟩
          else Sum.inr ⟨γ.1, ⟨γ.2.1, not_lt.1 h⟩⟩
        left_inv := fun s ↦ by cases s with
          | inl γ => simp [γ.2.2.1]
          | inr γ => simp [not_lt.2 γ.2.2]
        right_inv := fun γ ↦ by dsimp only; split_ifs <;> rfl }
    have heq1 : (∑' s, term (eIio s).1) = ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0}, term γ.1 :=
      eIio.tsum_eq (fun γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} ↦ term γ.1)
    have heq2 : (∑' s, term (eIio s).1) =
        (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo (-1) 0}, term γ.1) +
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, term γ.1 :=
      Summable.tsum_sum hsum_term_Ioo hsum_term_Iic
    exact heq1.symm.trans heq2
  have hW_eq : W =
      ((∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gTerm η.1 - gZero η.1)) +
        (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (term (-η.1) - tZero η.1)) +
        (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, term γ.1)) +
      ∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gZero η.1 + tZero η.1) := by
    dsimp only [W]
    rw [horizLogIntegral_lower_formula hmono hzero hft hyneg x, smallFreqExponent_def,
      hsplit_lower,
      tsum_neg_Ioo_eq (fun u hu ↦ by simp [term, hb_supp u hu])
        (fun u hu ↦ by simp [term, hb_neg_supp u hu]),
      hsum_gTerm.tsum_sub hsum_gZero, hsum_tNeg.tsum_sub hsum_tZero,
      hsum_gZero.tsum_add hsum_tZero]
    dsimp only [gTerm, term, gZero, tZero]
    ring
  have hpure_re0 : (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gZero η.1 + tZero η.1)).re = 0 := by
    have hpt : ∀ η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gZero η.1 + tZero η.1).re = 0 := by
      intro η
      let z₀ : ℂ := (Complex.exp (2 * Real.pi * Complex.I * (η.1 : ℂ) * (x : ℂ)) - 1) / (η.1 : ℂ)
      have htz : tZero η.1 = starRingEnd ℂ (b η.1) * (-starRingEnd ℂ z₀) := by
        dsimp only [tZero, z₀]
        simp only [map_div₀, map_sub, map_one, Complex.conj_ofReal, ← Complex.exp_conj,
          map_mul, Complex.conj_ofNat, Complex.conj_I]
        ring_nf
      change (b η.1 * z₀ + tZero η.1).re = 0
      rw [htz, show b η.1 * z₀ + starRingEnd ℂ (b η.1) * (-starRingEnd ℂ z₀) =
        b η.1 * z₀ - starRingEnd ℂ (b η.1 * z₀) by rw [map_mul]; ring]
      simp
    have hhas := (Complex.reCLM.hasSum (hsum_gZero.add hsum_tZero).hasSum).tsum_eq
    change (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gZero η.1 + tZero η.1).re) =
      (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gZero η.1 + tZero η.1)).re at hhas
    rw [← hhas]
    simp_rw [hpt, tsum_zero]
  have h1_le : ‖∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gTerm η.1 - gZero η.1)‖ ≤
      C₁ * (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, ‖b η.1‖) :=
    (norm_tsum_le_tsum_norm (hsum_gTerm.sub hsum_gZero).norm).trans
      (((hsum_gTerm.sub hsum_gZero).norm.tsum_mono (hsum0.mul_left C₁) hg_diff_le).trans_eq
        tsum_mul_left)
  have h2_le : ‖∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (term (-η.1) - tZero η.1)‖ ≤
      (2 * C₁) * (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, ‖b η.1‖) :=
    (norm_tsum_le_tsum_norm (hsum_tNeg.sub hsum_tZero).norm).trans
      (((hsum_tNeg.sub hsum_tZero).norm.tsum_mono (hsum0.mul_left (2 * C₁)) ht_diff_le).trans_eq
        tsum_mul_left)
  have h3_le : ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, term γ.1‖ ≤ 2 * B_tail := by
    calc ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, term γ.1‖
        ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, ‖term γ.1‖ :=
          norm_tsum_le_tsum_norm hsum_term_Iic.norm
      _ ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)},
            2 * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) :=
          hsum_term_Iic.norm.tsum_mono (hsum_Iic_maj.mul_left 2) hterm_Iic_le
      _ = 2 * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)},
            ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) := tsum_mul_left
      _ = 2 * ∑' η : {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)},
            ‖b (-η.1)‖ * Real.exp (-2 * Real.pi * (-η.1) * y) := by
          congr 1
          exact tsum_neg_Iic_eq (w := fun u : ℝ ↦ ‖b u‖ * Real.exp (-2 * Real.pi * u * y))
            (fun u hu ↦ by simp [hb_supp u hu]) (fun u hu ↦ by simp [hb_neg_supp u hu])
      _ = 2 * ∑' η : {η : ℝ // η ∈ Γ ∩ Ici (1 : ℝ)},
            ‖b η.1‖ * Real.exp (-2 * Real.pi * η.1 * (-y)) := by
          congr 1; refine tsum_congr fun η ↦ ?_; rw [hconj η.1, Complex.norm_conj]; congr 2; ring
      _ ≤ 2 * B_tail := mul_le_mul_of_nonneg_left (htail_le (-y) (by linarith [hy.2])) zero_le_two
  have hW_re : W.re ≤ B := by
    rw [hW_eq, Complex.add_re, hpure_re0, add_zero]
    let S₁ := ∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (gTerm η.1 - gZero η.1)
    let S₂ := ∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, (term (-η.1) - tZero η.1)
    let S₃ := ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Iic (-1 : ℝ)}, term γ.1
    calc (S₁ + S₂ + S₃).re ≤ ‖(S₁ + S₂) + S₃‖ := Complex.re_le_norm _
      _ ≤ ‖S₁ + S₂‖ + ‖S₃‖ := norm_add_le _ _
      _ ≤ (‖S₁‖ + ‖S₂‖) + ‖S₃‖ := add_le_add_left (norm_add_le S₁ S₂) ‖S₃‖
      _ ≤ C₁ * (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, ‖b η.1‖) +
            (2 * C₁) * (∑' η : {η : ℝ // η ∈ Γ ∩ Ioo 0 1}, ‖b η.1‖) + 2 * B_tail :=
          add_le_add (add_le_add h1_le h2_le) h3_le
      _ = B := by dsimp only [B]; ring
  exact mul_le_mul hmf_y (Real.exp_le_exp.2 hW_re) (Real.exp_pos _).le (le_max_right Mf 0)

private lemma canonicalEntireAP_substrip_bound {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {α β : ℝ} :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (x : ℝ) (y : ℝ), y ∈ Icc α β →
      ‖canonicalEntireAP a Γ b ((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ M := by
  let A : ℝ := min α (-1)
  let B : ℝ := max β 1
  have hA_neg : A < 0 := lt_of_le_of_lt (min_le_right α (-1)) (by norm_num)
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right β 1)
  obtain ⟨MA, hMA0, hMA⟩ := canonicalEntireAP_substrip_bound_lower ha hmono hzero hft hA_neg le_rfl
  obtain ⟨MB, hMB0, hMB⟩ := canonicalEntireAP_substrip_bound_upper ha hmono hzero hft hB_pos le_rfl
  obtain ⟨C₁, C₂, hC₁, hC₂, hgrowth⟩ :=
    canonicalEntireAP_strip_exp_growth ha hmono hzero hft (M := max (-A) B) (by positivity)
  have hF_diff : Differentiable ℂ (canonicalEntireAP a Γ b) :=
    (differentiable_smallFreqExponent hft).cexp.mul
      (differentiable_canonicalProduct ha hmono hzero)
  refine ⟨max MA MB, le_max_of_le_left hMA0, fun x y hy ↦ ?_⟩
  exact bounded_on_strip_of_exp_growth (hA_neg.trans hB_pos) hF_diff.diffContOnCl
    ⟨C₁, C₂, hC₁, hC₂, fun w hAw hwB ↦ hgrowth w
      (by linarith [le_max_left (-A) B]) (hwB.trans (le_max_right (-A) B))⟩
    ⟨fun t ↦ (hMA t A (left_mem_Icc.2 le_rfl)).trans (le_max_left _ _),
     fun t ↦ (hMB t B (left_mem_Icc.2 le_rfl)).trans (le_max_right _ _)⟩
    (le_max_of_le_left hMA0) ((x : ℂ) + (y : ℂ) * Complex.I)
    (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
        exact (min_le_left α (-1)).trans hy.1)
    (by simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re, zero_add]
        exact hy.2.trans (le_max_left β 1))

private lemma canonicalEntireAP_line_one_isBohrAlmostPeriodic {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) :
    IsAlmostPeriodic (fun x : ℝ ↦
      canonicalEntireAP a Γ b ((x : ℂ) + (1 : ℂ) * Complex.I)) := by
  obtain ⟨B, _, hB⟩ := smallFreqExponent_add_horizLogIntegral_upper_bound hmono hzero hft
    zero_lt_one le_rfl
  let Ψ : ℝ → ℂ := fun x ↦
    smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I) +
      horizLogIntegral a 1 x + Real.pi * Complex.I * b 0 * (x : ℂ)
  have hΨ_bd : ∃ M : ℝ, ∀ x : ℝ, ‖Ψ x‖ ≤ M :=
    ⟨B, fun x ↦ by simpa [Ψ] using hB x 1 (left_mem_Icc.2 le_rfl)⟩
  have hg_diff := differentiable_smallFreqExponent hft
  have hf_diff := differentiable_canonicalProduct ha hmono hzero
  have hf_ne : ∀ t : ℝ, canonicalProduct a ((t : ℂ) + (1 : ℂ) * Complex.I) ≠ 0 := fun t ↦
    canonicalProduct_ne_zero_of_not_mem ha hmono hzero fun n h ↦ by
      have him := congrArg Complex.im h; simp at him
  let ld : ℝ → ℂ := fun t ↦
    deriv (canonicalProduct a) ((t : ℂ) + (1 : ℂ) * Complex.I) /
      canonicalProduct a ((t : ℂ) + (1 : ℂ) * Complex.I)
  have hld_cont : Continuous ld := by
    have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (1 : ℂ) * Complex.I) := by fun_prop
    exact ((hf_diff.contDiff (n := 2)).continuous_deriv (by norm_num) |>.comp hline).div
      (hf_diff.continuous.comp hline) hf_ne
  have hΨ_deriv : ∀ x : ℝ, HasDerivAt Ψ
      (deriv (smallFreqExponent Γ b) ((x : ℂ) + (1 : ℂ) * Complex.I) +
        ld x + Real.pi * Complex.I * b 0) x := by
    intro x
    have hline : HasDerivAt (fun t : ℝ ↦ (t : ℂ) + (1 : ℂ) * Complex.I) 1 x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).add_const ((1 : ℂ) * Complex.I)
    have h1 : HasDerivAt (fun t : ℝ ↦ smallFreqExponent Γ b ((t : ℂ) + (1 : ℂ) * Complex.I))
        (deriv (smallFreqExponent Γ b) ((x : ℂ) + (1 : ℂ) * Complex.I)) x := by
      have hc := (hg_diff _).hasDerivAt.comp x hline; rw [mul_one] at hc; exact hc
    have h2 : HasDerivAt (horizLogIntegral a 1) (ld x) x :=
      intervalIntegral.integral_hasDerivAt_right (hld_cont.intervalIntegrable _ _)
        (hld_cont.stronglyMeasurableAtFilter _ _) hld_cont.continuousAt
    have h3 : HasDerivAt (fun t : ℝ ↦ Real.pi * Complex.I * b 0 * (t : ℂ))
        (Real.pi * Complex.I * b 0) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Real.pi * Complex.I * b 0)
    exact (h1.add h2).add h3
  have hderiv_g_ap : IsAlmostPeriodic
      (fun x : ℝ ↦ deriv (smallFreqExponent Γ b) ((x : ℂ) + (1 : ℂ) * Complex.I)) := by
    have hsum0 := summable_norm_b_Ioo_zero_one hft
    have h0sum : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
        b γ.1 *
          ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (0 : ℂ)) - 1) / (γ.1 : ℂ))) := by
      simp
    let f' : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} → ℂ → ℂ := fun γ z ↦
      b γ.1 * (2 * Real.pi * Complex.I * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * z))
    have hderiv_at : ∀ z : ℂ, deriv (smallFreqExponent Γ b) z = ∑' γ, f' γ z := by
      intro z
      let R : ℝ := ‖z‖ + 1
      have hR : 0 < R := by positivity
      have hmaj := hsum0.mul_left (2 * Real.pi * Real.exp (2 * Real.pi * R))
      exact (hasDerivAt_tsum_of_isPreconnected hmaj isOpen_ball
        (convex_ball (0 : ℂ) R).isPreconnected
        (fun γ w _ ↦ hasDerivAt_smallFreqTerm (b γ.1) γ.2.2.1.ne' w)
        (fun γ w hw ↦ norm_smallFreqDerivTerm_le (b γ.1) γ.2.2.1 γ.2.2.2 hw)
        (Metric.mem_ball_self hR) h0sum (by simp [R])).deriv
    simp_rw [hderiv_at]
    have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
    refine isAlmostPeriodic_tsum_of_summable_norm (fun γ ↦ ?_)
      (hsum0.mul_left (2 * Real.pi)) (fun γ x ↦ ?_)
    · have hbase := isAlmostPeriodic_smul (isBohrAlmostPeriodic_exp_I_mul (2 * Real.pi * γ.1))
        (b γ.1 * (2 * Real.pi * Complex.I * Complex.exp ((-2 * Real.pi * γ.1 : ℝ) : ℂ)))
      refine isAlmostPeriodic_congr hbase fun x ↦ ?_
      dsimp only [f']
      simp only [smul_eq_mul, mul_assoc, ← Complex.exp_add]
      congr 5
      have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
      push_cast
      linear_combination (-2 * Real.pi * (γ.1 : ℂ)) * hI2
    · have hre : (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
          ((x : ℂ) + (1 : ℂ) * Complex.I)).re = -2 * Real.pi * γ.1 := by simp [Complex.mul_re]
      dsimp only [f']
      rw [norm_mul, norm_mul, norm_mul, norm_mul, h2norm, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_exp, hre]
      have hexp1 : Real.exp (-2 * Real.pi * γ.1) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [Real.pi_pos, γ.2.2.1])
      calc ‖b γ.1‖ * (2 * Real.pi * Real.exp (-2 * Real.pi * γ.1))
          ≤ ‖b γ.1‖ * (2 * Real.pi * 1) := by gcongr
        _ = 2 * Real.pi * ‖b γ.1‖ := by ring
  have hΨ_ap : IsAlmostPeriodic Ψ := by
    refine isBohrAlmostPeriodic_complex_of_bounded_deriv
      (fun x ↦ (hΨ_deriv x).differentiableAt) hΨ_bd ?_
    rw [funext fun x ↦ (hΨ_deriv x).deriv]
    exact isAlmostPeriodic_add
      (isAlmostPeriodic_add hderiv_g_ap
        (prop4_logDeriv_isBohrAlmostPeriodic hmono hzero hft one_ne_zero))
      (isAlmostPeriodic_const _)
  have hphase_ap : IsAlmostPeriodic
      (fun x : ℝ ↦ Complex.exp (-Real.pi * Complex.I * b 0 * (x : ℂ))) := by
    refine isAlmostPeriodic_congr (isBohrAlmostPeriodic_exp_I_mul (-Real.pi * (b 0).re))
      fun x ↦ ?_
    congr 1; rw [b_zero_ofReal hft]
    simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_re]; ring
  have hprod_ap := isAlmostPeriodic_smul
    (isAlmostPeriodic_mul hphase_ap (isBohrAlmostPeriodic_cexp hΨ_ap))
    (canonicalProduct a ((1 : ℂ) * Complex.I))
  refine isAlmostPeriodic_congr hprod_ap fun x ↦ ?_
  dsimp only [Ψ]
  have h1eq := canonicalProduct_eq_mul_cexp_horizLogIntegral ha hmono hzero one_ne_zero x
  simp only [Complex.ofReal_one] at h1eq
  rw [canonicalEntireAP_def, smul_eq_mul, h1eq, ← Complex.exp_add,
    mul_left_comm (Complex.exp (smallFreqExponent Γ b ((x : ℂ) + (1 : ℂ) * Complex.I))),
    ← Complex.exp_add]
  congr 2; ring

public section

/-- **Theorem 2 (`main.tex:445`, almost periodic entire function with zero set `A`):** for every
monotone almost periodic multiset `a : ℤ → ℝ` (`0 ∉ A`) whose counting measure `μ_A` has
pure-point tempered Fourier transform `∑_{γ ∈ Γ} b_γ δ_γ`, `F(z) = e^{g(z)} f(z)` is an entire
almost periodic function on `ℂ` whose zeros are precisely `{a_n : n ∈ ℤ}` with exact analytic
vanishing multiplicities `multisetCount a {x}`. -/
theorem theorem2_canonicalEntireAP {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) :
    IsEntireAlmostPeriodic (canonicalEntireAP a Γ b) ∧
      (∀ z : ℂ, canonicalEntireAP a Γ b z = 0 ↔ ∃ n : ℤ, z = (a n : ℂ)) ∧
      (∀ x : ℝ, analyticOrderAt (canonicalEntireAP a Γ b) (x : ℂ) =
        (multisetCount a {x} : ℕ∞)) := by
  have ha : IsAlmostPeriodicMultiset a := favorov2019_lemma1 hft
  have hFeq : canonicalEntireAP a Γ b =
      fun z : ℂ ↦ Complex.exp (smallFreqExponent Γ b z) * canonicalProduct a z :=
    funext fun z ↦ canonicalEntireAP_def a Γ b z
  have hF_diff : Differentiable ℂ (canonicalEntireAP a Γ b) := by
    rw [hFeq]; exact (differentiable_smallFreqExponent hft).cexp.mul
      (differentiable_canonicalProduct ha hmono hzero)
  refine ⟨⟨hF_diff, isStripAlmostPeriodic_of_bounded_and_line hF_diff.differentiableOn
      (fun α β _ _ _ ↦ canonicalEntireAP_substrip_bound ha hmono hzero hft)
      (EReal.bot_lt_coe 1) (EReal.coe_lt_top 1)
      (canonicalEntireAP_line_one_isBohrAlmostPeriodic ha hmono hzero hft)⟩,
    fun z ↦ ?_, fun x ↦ ?_⟩
  · rw [canonicalEntireAP_def, mul_eq_zero, or_iff_right (Complex.exp_ne_zero _)]
    exact canonicalProduct_eq_zero_iff ha hmono hzero z
  · have h1 := (differentiable_smallFreqExponent hft).cexp.analyticAt (x : ℂ)
    have h2 := (differentiable_canonicalProduct ha hmono hzero).analyticAt (x : ℂ)
    rw [hFeq]
    exact (analyticOrderAt_mul h1 h2).trans (by
      rw [h1.analyticOrderAt_eq_zero.2 (Complex.exp_ne_zero _), zero_add]
      exact canonicalProduct_analyticOrderAt ha hmono hzero x)

end

end Papers.arxiv_2308_07585
