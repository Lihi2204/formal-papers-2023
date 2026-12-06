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

public import Papers.arxiv_2308_07585.Prop4

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Small-Frequency Exponential `g(z)` and Horizontal Logarithmic Integrals

Formalization of Theorem 2 (`main.tex:451-523`) from Section 3 of S. Yu. Favorov,
*"Generalized Fourier quasicrystals and almost periodic sets"* (`arXiv:2308.07585v1`):

1. **Small-frequency exponential `g(z)` (`differentiable_smallFreqExponent`,
   `smallFreqExponent_sub_real_bound`, `smallFreqExponent_real_sublinear`)**:
   the series `g(z) = ∑_{γ ∈ Γ ∩ (0, 1)} b_γ (e^{2π i γ z} - 1) / γ` is entire, uniformly bounded
   in vertical variation `g(x + i y) - g(x)` on horizontal strips, and sublinear `g(x) = o(|x|)`
   on `ℝ`.
2. **Bohr's primitive theorem (`isBohrAlmostPeriodic_complex_of_bounded_deriv`)**:
   a bounded differentiable function `F : ℝ → ℂ` with Bohr almost periodic derivative `deriv F` is
   itself Bohr almost periodic.
3. **Horizontal logarithmic integrals and Theorem 2 (`horizLogIntegral`,
   `canonicalProduct_eq_mul_cexp_horizLogIntegral`,
   `smallFreqExponent_add_horizLogIntegral_upper_bound`, `theorem2_canonicalEntireAP`)**:
   integrating `f'/f` along horizontal lines bounds `F(z) = e^{g(z)} f(z)` on every closed
   substrip of `ℂ₊` and `ℂ₋`, Phragmén–Lindelöf bridges across `ℝ`, and Hadamard three-lines plus
   Bohr's primitive theorem establish `IsEntireAlmostPeriodic (canonicalEntireAP a Γ b)` with zero
   set `A` and exact analytic vanishing multiplicities `multisetCount a {x}`.

## Main declarations

* `Papers.arxiv_2308_07585.differentiable_smallFreqExponent`,
  `Papers.arxiv_2308_07585.smallFreqExponent_sub_real_bound`,
  `Papers.arxiv_2308_07585.smallFreqExponent_real_sublinear`,
  `Papers.arxiv_2308_07585.isBohrAlmostPeriodic_complex_of_bounded_deriv`,
  `Papers.arxiv_2308_07585.horizLogIntegral`,
  `Papers.arxiv_2308_07585.canonicalProduct_eq_mul_cexp_horizLogIntegral`,
  `Papers.arxiv_2308_07585.smallFreqExponent_add_horizLogIntegral_upper_bound`,
  `Papers.arxiv_2308_07585.theorem2_canonicalEntireAP`.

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
  calc ‖Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) - 1‖
      ≤ ‖Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
    _ = 1 + 1 := by
        rw [two_pi_I_mul_real_mul_real, Complex.norm_exp_ofReal_mul_I, norm_one]
    _ = 2 := by norm_num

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
  have hγne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
  have h1 : HasDerivAt (fun w : ℂ ↦ 2 * Real.pi * Complex.I * (γ : ℂ) * w)
      (2 * Real.pi * Complex.I * (γ : ℂ)) z := by
    simpa using (hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (γ : ℂ))
  have h2 := (h1.cexp.sub_const (1 : ℂ)).div_const (γ : ℂ)
  convert h2.const_mul b₀ using 1
  field_simp [hγne]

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

public section

/-- **Theorem 2 (`main.tex:445`, entireness of `g`):** the small-frequency exponential
`smallFreqExponent Γ b` is holomorphic everywhere on `ℂ`. -/
theorem differentiable_smallFreqExponent {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) :
    Differentiable ℂ (smallFreqExponent Γ b) := by
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  have hsum0 := summable_norm_b_Ioo_zero_one hft
  have h0sum : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
      b γ.1 * ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (0 : ℂ)) - 1) / (γ.1 : ℂ))) := by
    simp
  have hd_ball := hasDerivAt_tsum_of_isPreconnected (hsum0.mul_left _) isOpen_ball
    (convex_ball (0 : ℂ) R).isPreconnected
    (fun γ z _ ↦ hasDerivAt_smallFreqTerm (b γ.1) γ.2.2.1.ne' z)
    (fun γ z hz ↦ norm_smallFreqDerivTerm_le (b γ.1) γ.2.2.1 γ.2.2.2 hz)
    (Metric.mem_ball_self hR) h0sum (y := z₀) (by simp [R])
  exact hd_ball.differentiableAt

/-- Uniform bound on `‖smallFreqExponent Γ b (x + i y) - smallFreqExponent Γ b x‖` for `|y| ≤ M`. -/
lemma smallFreqExponent_sub_real_bound {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : ℝ) (y : ℝ), |y| ≤ M →
      ‖smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) -
        smallFreqExponent Γ b (x : ℂ)‖ ≤ C := by
  have hsum0 := summable_norm_b_Ioo_zero_one hft
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  let K : ℝ := 2 * Real.pi * M * Real.exp (2 * Real.pi * M)
  refine ⟨K * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖, by positivity, fun x y hy ↦ ?_⟩
  let termZ : ℝ → ℂ := fun γ ↦
    b γ * ((Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I)) - 1) /
      (γ : ℂ))
  let termX : ℝ → ℂ := fun γ ↦
    b γ * ((Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) - 1) / (γ : ℂ))
  have hterm_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖termZ γ.1 - termX γ.1‖ ≤ K * ‖b γ.1‖ := by
    intro γ
    have hγpos : 0 < γ.1 := γ.2.2.1
    have hγne : (γ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγpos.ne'
    have hexp : 2 * Real.pi * Complex.I * (γ.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ) + ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) := by
      push_cast; linear_combination (2 * Real.pi * (γ.1 : ℂ) * (y : ℂ)) * Complex.I_sq
    have hid : termZ γ.1 - termX γ.1 =
        b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) *
          ((Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) - 1) / (γ.1 : ℂ)) := by
      dsimp only [termZ, termX]; rw [hexp, Complex.exp_add]; field_simp [hγne]; ring
    have hw_norm : ‖((-2 * Real.pi * γ.1 * y : ℝ) : ℂ)‖ ≤ 2 * Real.pi * M := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [abs_mul, abs_neg, habs2, abs_of_pos Real.pi_pos, abs_of_pos hγpos]
      calc 2 * Real.pi * γ.1 * |y|
          ≤ 2 * Real.pi * 1 * M := by gcongr; exact γ.2.2.2.le
        _ = 2 * Real.pi * M := by ring
    have hsub1 := norm_cexp_sub_one_le hw_norm
    rw [Complex.norm_real, Real.norm_eq_abs] at hsub1
    simp only [abs_mul, abs_neg, habs2, abs_of_pos Real.pi_pos, abs_of_pos hγpos] at hsub1
    have hexp_ix : ‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ))‖ = 1 := by
      rw [two_pi_I_mul_real_mul_real, Complex.norm_exp_ofReal_mul_I]
    rw [hid, norm_mul, norm_mul, hexp_ix, mul_one, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hγpos.le]
    calc ‖b γ.1‖ * (‖Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) - 1‖ / γ.1)
        ≤ ‖b γ.1‖ * ((Real.exp (2 * Real.pi * M) * (2 * Real.pi * γ.1 * |y|)) / γ.1) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub1 hγpos.le) (norm_nonneg _)
      _ = ‖b γ.1‖ * (2 * Real.pi * |y| * Real.exp (2 * Real.pi * M)) := by field_simp [hγpos.ne']
      _ ≤ ‖b γ.1‖ * (2 * Real.pi * M * Real.exp (2 * Real.pi * M)) := by gcongr
      _ = K * ‖b γ.1‖ := by dsimp only [K]; ring
  have hterm_x_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
      ‖termX γ.1‖ ≤ (2 * Real.pi * |x|) * ‖b γ.1‖ := by
    intro γ
    dsimp only [termX]
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg γ.2.2.1.le,
      two_pi_I_mul_real_mul_real]
    have hsub := norm_cexp_ofReal_mul_I_sub_one_le (2 * Real.pi * γ.1 * x)
    simp only [abs_mul, habs2, abs_of_pos Real.pi_pos, abs_of_pos γ.2.2.1] at hsub
    calc ‖b γ.1‖ * (‖Complex.exp (((2 * Real.pi * γ.1 * x : ℝ) : ℂ) * Complex.I) - 1‖ / γ.1)
        ≤ ‖b γ.1‖ * ((2 * Real.pi * γ.1 * |x|) / γ.1) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub γ.2.2.1.le) (norm_nonneg _)
      _ = (2 * Real.pi * |x|) * ‖b γ.1‖ := by field_simp [γ.2.2.1.ne']
  have hsum_z : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦ termZ γ.1) := by
    refine Summable.of_norm_bounded (hsum0.mul_left (K + 2 * Real.pi * |x|)) fun γ ↦ ?_
    have h1 := hterm_le γ; have h2 := hterm_x_le γ
    have htri := norm_sub_norm_le (termZ γ.1) (termX γ.1); nlinarith
  have hsum_x : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦ termX γ.1) :=
    Summable.of_norm_bounded (hsum0.mul_left (2 * Real.pi * |x|)) hterm_x_le
  rw [smallFreqExponent_def, smallFreqExponent_def, ← hsum_z.tsum_sub hsum_x]
  calc ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, _‖
      ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖_‖ :=
        norm_tsum_le_tsum_norm (hsum_z.sub hsum_x).norm
    _ ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, K * ‖b γ.1‖ :=
        (hsum_z.sub hsum_x).norm.tsum_mono (hsum0.mul_left K) hterm_le
    _ = K * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ := tsum_mul_left

/-- Sublinear growth `‖smallFreqExponent Γ b x‖ ≤ K + η * |x|` on `ℝ` for every `η > 0`. -/
lemma smallFreqExponent_real_sublinear {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hft : IsPurePointTemperedFourier a Γ b) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x : ℝ, ‖smallFreqExponent Γ b (x : ℂ)‖ ≤ K + η * |x| := by
  have hsum0 := summable_norm_b_Ioo_zero_one hft
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  let tail : ℕ → {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} → ℝ := fun m γ ↦
    if γ.1 < 1 / ((m + 1 : ℕ) : ℝ) then ‖b γ.1‖ else 0
  have htail_lim : Tendsto (fun m : ℕ ↦ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, tail m γ)
      atTop (𝓝 0) := by
    have hlim := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := tail)
      (g := fun _ ↦ (0 : ℝ))
      hsum0 (fun γ ↦ ?_) (Eventually.of_forall fun m γ ↦ ?_)
    · rwa [tsum_zero] at hlim
    · obtain ⟨N, hN⟩ := exists_nat_gt γ.1⁻¹
      refine tendsto_const_nhds.congr' ?_
      rw [Filter.EventuallyEq, Filter.eventually_atTop]
      refine ⟨N, fun m hm ↦ ?_⟩
      have hnot : ¬ γ.1 < 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [not_lt, div_le_iff₀ (by positivity)]
        have h1 : γ.1⁻¹ < (N : ℝ) := hN
        have h2 : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hm.trans (Nat.le_succ m)
        have h3 := (mul_lt_mul_iff_right₀ γ.2.2.1).2 (h1.trans_le h2)
        rw [mul_inv_cancel₀ γ.2.2.1.ne'] at h3
        linarith
      dsimp only [tail]
      exact (ite_eq_right_iff.2 fun h ↦ absurd h hnot).symm
    · dsimp only [tail]
      split_ifs <;> simp
  rw [Metric.tendsto_nhds] at htail_lim
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.1 (htail_lim (η / (2 * Real.pi)) (by positivity))
  let δ : ℝ := 1 / ((m + 1 : ℕ) : ℝ)
  have hδ : 0 < δ := by positivity
  have htail_small : (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, tail m γ) < η / (2 * Real.pi) := by
    have hnn : 0 ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, tail m γ :=
      tsum_nonneg fun _ ↦ by dsimp [tail]; split_ifs <;> positivity
    have h1 := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn] at h1
    exact h1
  refine ⟨(2 / δ) * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖, by positivity, fun x ↦ ?_⟩
  let dom : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} → ℝ := fun γ ↦
    2 * Real.pi * |x| * tail m γ + (2 / δ) * ‖b γ.1‖
  have hdom_summ : Summable dom :=
    ((hsum0.of_nonneg_of_le (fun _ ↦ by dsimp [tail]; split_ifs <;> positivity)
      (fun _ ↦ by dsimp [tail]; split_ifs <;> simp)).mul_left (2 * Real.pi * |x|)).add
      (hsum0.mul_left (2 / δ))
  have hterm_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
      ‖b γ.1 * ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1) / (γ.1 : ℂ))‖ ≤
        dom γ := by
    intro γ
    have hγpos : 0 < γ.1 := γ.2.2.1
    by_cases hlt : γ.1 < δ
    · have hsub := norm_cexp_ofReal_mul_I_sub_one_le (2 * Real.pi * γ.1 * x)
      simp only [abs_mul, habs2, abs_of_pos Real.pi_pos, abs_of_pos hγpos] at hsub
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hγpos.le,
        two_pi_I_mul_real_mul_real]
      calc ‖b γ.1‖ * (‖Complex.exp (((2 * Real.pi * γ.1 * x : ℝ) : ℂ) * Complex.I) - 1‖ / γ.1)
          ≤ ‖b γ.1‖ * ((2 * Real.pi * γ.1 * |x|) / γ.1) :=
            mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub hγpos.le) (norm_nonneg _)
        _ = 2 * Real.pi * |x| * tail m γ := by
            simp only [tail, δ, hlt, ↓reduceIte]
            field_simp [hγpos.ne']
        _ ≤ dom γ := le_add_of_nonneg_right (by positivity)
    · have hge : δ ≤ γ.1 := not_lt.1 hlt
      have hnum := norm_cexp_two_pi_I_sub_one_le γ.1 x
      rw [norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hγpos.le]
      calc ‖b γ.1‖ * (‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1‖ / γ.1)
          ≤ ‖b γ.1‖ * (2 / δ) :=
            mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two hnum hδ hge) (norm_nonneg _)
        _ = (2 / δ) * ‖b γ.1‖ := by ring
        _ ≤ dom γ := le_add_of_nonneg_left
            (mul_nonneg (by positivity) (by dsimp [tail]; split_ifs <;> positivity))
  have hsum_x : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦
      b γ.1 * ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1) / (γ.1 : ℂ))) :=
    Summable.of_norm_bounded hdom_summ hterm_le
  rw [smallFreqExponent_def]
  calc ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, _‖
      ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖_‖ := norm_tsum_le_tsum_norm hsum_x.norm
    _ ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, dom γ := hsum_x.norm.tsum_mono hdom_summ hterm_le
    _ = 2 * Real.pi * |x| * (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, tail m γ) +
          (2 / δ) * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ := by
        dsimp only [dom]
        rw [Summable.tsum_add
          ((hsum0.of_nonneg_of_le (fun _ ↦ by dsimp [tail]; split_ifs <;> positivity)
            (fun _ ↦ by dsimp [tail]; split_ifs <;> simp)).mul_left _)
          (hsum0.mul_left _), tsum_mul_left, tsum_mul_left]
    _ ≤ 2 * Real.pi * |x| * (η / (2 * Real.pi)) +
          (2 / δ) * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ := by gcongr
    _ = (2 / δ) * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ + η * |x| := by
        field_simp [Real.pi_pos.ne']
        ring

end

private lemma isBohrAlmostPeriodic_real_of_bounded_deriv {F : ℝ → ℝ}
    (hF_diff : Differentiable ℝ F) (hF_bd : ∃ M : ℝ, ∀ t : ℝ, |F t| ≤ M)
    (hF'_ap : IsAlmostPeriodic (deriv F)) :
    IsAlmostPeriodic F := by
  refine isAlmostPeriodic_normed_iff.2 ⟨hF_diff.continuous, fun ε hε ↦ ?_⟩
  obtain ⟨M₀, hM₀⟩ := hF_bd
  have hne : (Set.range F).Nonempty := ⟨F 0, 0, rfl⟩
  have hbdd_above : BddAbove (Set.range F) :=
    ⟨M₀, by rintro _ ⟨t, rfl⟩; exact (abs_le.1 (hM₀ t)).2⟩
  have hbdd_below : BddBelow (Set.range F) :=
    ⟨-M₀, by rintro _ ⟨t, rfl⟩; exact (abs_le.1 (hM₀ t)).1⟩
  let m : ℝ := sInf (Set.range F)
  let M : ℝ := sSup (Set.range F)
  have hm_le_M : m ≤ M := csInf_le_csSup hne hbdd_below hbdd_above
  obtain ⟨_, ⟨x₁, rfl⟩, hx₁⟩ := exists_lt_of_csInf_lt hne (by linarith : m < m + ε / 8)
  obtain ⟨_, ⟨x₂, rfl⟩, hx₂⟩ := exists_lt_of_lt_csSup hne (by linarith : M - ε / 8 < M)
  let d : ℝ := x₂ - x₁
  let D : ℝ := max (|d| + 1) 1
  have hD : 0 < D := by positivity
  let η : ℝ := ε / (8 * D)
  have hη : 0 < η := by positivity
  obtain ⟨L, hL, hrel⟩ :=
    isRelativelyDense_real_iff_Ioo.1 ((isAlmostPeriodic_normed_iff.1 hF'_ap).2 η hη)
  let L' : ℝ := L + 1
  have hL' : 0 < L' := by positivity
  let W : ℝ := L' + |d| + 1
  have hW : 0 < W := by positivity
  let η' : ℝ := ε / (8 * W)
  have hη' : 0 < η' := by positivity
  refine ((isAlmostPeriodic_normed_iff.1 hF'_ap).2 η' hη').mono fun τ hτ ↦ ?_
  intro t
  rw [Real.norm_eq_abs, abs_lt]
  have hdiff_bound : ∀ a b : ℝ, |b - a| ≤ W →
      |(F (b + τ) - F b) - (F (a + τ) - F a)| ≤ ε / 8 := by
    intro a b hab
    have hftc1 : F (b + τ) - F (a + τ) = ∫ u in a..b, deriv F (u + τ) := by
      have hd : ∀ u ∈ uIcc a b, HasDerivAt (fun x : ℝ ↦ F (x + τ)) (deriv F (u + τ)) u := by
        intro u _
        have hc := (hF_diff (u + τ)).hasDerivAt.comp u ((hasDerivAt_id u).add_const τ)
        rw [mul_one] at hc
        exact hc
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hF'_ap.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable a b)).symm
    have hftc2 : F b - F a = ∫ u in a..b, deriv F u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hF_diff u).hasDerivAt)
        (hF'_ap.continuous.intervalIntegrable a b)).symm
    have hid : (F (b + τ) - F b) - (F (a + τ) - F a) =
        ∫ u in a..b, (deriv F (u + τ) - deriv F u) := by
      calc (F (b + τ) - F b) - (F (a + τ) - F a)
          = (F (b + τ) - F (a + τ)) - (F b - F a) := by ring
        _ = (∫ u in a..b, deriv F (u + τ)) - ∫ u in a..b, deriv F u := by rw [hftc1, hftc2]
        _ = ∫ u in a..b, (deriv F (u + τ) - deriv F u) :=
            (intervalIntegral.integral_sub
              ((hF'_ap.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable a b)
              (hF'_ap.continuous.intervalIntegrable a b)).symm
    rw [hid, ← Real.norm_eq_abs]
    calc ‖∫ u in a..b, (deriv F (u + τ) - deriv F u)‖
        ≤ η' * |b - a| := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun u _ ↦ (hτ u).le)
      _ ≤ η' * W := mul_le_mul_of_nonneg_left hab hη'.le
      _ = ε / 8 := by dsimp only [η']; field_simp [hW.ne']
  obtain ⟨s₁, hs₁I, hs₁⟩ := hrel (t - x₁)
  have hshift_d : |(F (x₂ + s₁) - F (x₁ + s₁)) - (F x₂ - F x₁)| ≤ ε / 8 := by
    have hftc1 : F (x₂ + s₁) - F (x₁ + s₁) = ∫ u in x₁..x₂, deriv F (u + s₁) := by
      have hd : ∀ u ∈ uIcc x₁ x₂, HasDerivAt (fun x : ℝ ↦ F (x + s₁)) (deriv F (u + s₁)) u := by
        intro u _
        have hc := (hF_diff (u + s₁)).hasDerivAt.comp u ((hasDerivAt_id u).add_const s₁)
        rw [mul_one] at hc
        exact hc
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((hF'_ap.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable
          x₁ x₂)).symm
    have hftc2 : F x₂ - F x₁ = ∫ u in x₁..x₂, deriv F u :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ ↦ (hF_diff u).hasDerivAt)
        (hF'_ap.continuous.intervalIntegrable x₁ x₂)).symm
    have hid : (F (x₂ + s₁) - F (x₁ + s₁)) - (F x₂ - F x₁) =
        ∫ u in x₁..x₂, (deriv F (u + s₁) - deriv F u) := by
      rw [hftc1, hftc2]
      exact (intervalIntegral.integral_sub
        ((hF'_ap.continuous.comp (continuous_id.add continuous_const)).intervalIntegrable x₁ x₂)
        (hF'_ap.continuous.intervalIntegrable x₁ x₂)).symm
    rw [hid, ← Real.norm_eq_abs]
    calc ‖∫ u in x₁..x₂, (deriv F (u + s₁) - deriv F u)‖
        ≤ η * |d| := intervalIntegral.norm_integral_le_of_norm_le_const
          (fun u _ ↦ (hs₁ u).le)
      _ ≤ η * D := mul_le_mul_of_nonneg_left
          ((le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)) hη.le
      _ = ε / 8 := by dsimp only [η]; field_simp [hD.ne']
  have hm_le₁ : m ≤ F (x₁ + s₁) := csInf_le hbdd_below ⟨x₁ + s₁, rfl⟩
  have hM_ge₂ : F (x₂ + s₁) ≤ M := le_csSup hbdd_above ⟨x₂ + s₁, rfl⟩
  have hm_le₁τ : m ≤ F (x₁ + s₁ + τ) := csInf_le hbdd_below ⟨x₁ + s₁ + τ, rfl⟩
  have hM_ge₂τ : F (x₂ + s₁ + τ) ≤ M := le_csSup hbdd_above ⟨x₂ + s₁ + τ, rfl⟩
  have hstep1 := abs_le.1 (hdiff_bound t (x₁ + s₁) (by
    rw [abs_le]
    constructor <;> dsimp only [W, L'] <;> linarith [hs₁I.1, hs₁I.2, abs_nonneg d]))
  have hstep2 := abs_le.1 (hdiff_bound (x₁ + s₁) (x₂ + s₁) (by
    have heq : (x₂ + s₁) - (x₁ + s₁) = d := by dsimp only [d]; ring
    rw [heq]
    dsimp only [W, L']; linarith))
  have hsd := abs_le.1 hshift_d
  constructor <;> linarith

public section

/-- **Bohr's primitive theorem:** a bounded differentiable function `F : ℝ → ℂ` with Bohr almost
periodic derivative `deriv F` is Bohr almost periodic. -/
lemma isBohrAlmostPeriodic_complex_of_bounded_deriv {F : ℝ → ℂ}
    (hF_diff : Differentiable ℝ F) (hF_bd : ∃ M : ℝ, ∀ t : ℝ, ‖F t‖ ≤ M)
    (hF'_ap : IsAlmostPeriodic (deriv F)) :
    IsAlmostPeriodic F := by
  obtain ⟨M, hM⟩ := hF_bd
  have hre_diff : Differentiable ℝ (fun t : ℝ ↦ (F t).re) :=
    Complex.reCLM.differentiable.comp hF_diff
  have him_diff : Differentiable ℝ (fun t : ℝ ↦ (F t).im) :=
    Complex.imCLM.differentiable.comp hF_diff
  have hre_deriv : deriv (fun t : ℝ ↦ (F t).re) = fun t : ℝ ↦ (deriv F t).re := by
    ext t
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hF_diff t).hasDerivAt).deriv
  have him_deriv : deriv (fun t : ℝ ↦ (F t).im) = fun t : ℝ ↦ (deriv F t).im := by
    ext t
    exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hF_diff t).hasDerivAt).deriv
  have hre_ap := isBohrAlmostPeriodic_real_of_bounded_deriv hre_diff
    ⟨M, fun t ↦ (Complex.abs_re_le_norm (F t)).trans (hM t)⟩
    (hre_deriv ▸ isAlmostPeriodic_re hF'_ap)
  have him_ap := isBohrAlmostPeriodic_real_of_bounded_deriv him_diff
    ⟨M, fun t ↦ (Complex.abs_im_le_norm (F t)).trans (hM t)⟩
    (him_deriv ▸ isAlmostPeriodic_im hF'_ap)
  refine isAlmostPeriodic_congr
    (isAlmostPeriodic_add (isBohrAlmostPeriodic_ofReal hre_ap)
      (isAlmostPeriodic_smul (isBohrAlmostPeriodic_ofReal him_ap) Complex.I)) fun t ↦ ?_
  simp only [smul_eq_mul]
  rw [mul_comm Complex.I, Complex.re_add_im]

end

/-! ### Section 4: Horizontal Substrip Boundedness and Theorem 2 -/

public section

/-- Exponential growth bound `‖F z‖ ≤ C₁ * exp (C₂ * |z.re|)` for `F = canonicalEntireAP a Γ b`
on any horizontal strip `-M ≤ z.im ≤ M`. -/
lemma canonicalEntireAP_strip_exp_growth {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      ∀ z : ℂ, -M ≤ z.im → z.im ≤ M →
        ‖canonicalEntireAP a Γ b z‖ ≤ C₁ * Real.exp (C₂ * |z.re|) := by
  obtain ⟨Cf₁, Cf₂, hCf₁, hCf₂, hf_exp⟩ := canonicalProduct_exponential_type ha hmono hzero
  obtain ⟨Cg₁, hCg₁, hg_vert⟩ := smallFreqExponent_sub_real_bound hft hM
  obtain ⟨Cg₂, hCg₂, hg_real⟩ := smallFreqExponent_real_sublinear hft one_pos
  refine ⟨Real.exp (Cg₁ + Cg₂) * (Cf₁ * Real.exp (Cf₂ * M)), 1 + Cf₂,
    by positivity, by positivity, fun z hza hzb ↦ ?_⟩
  have hzeq : z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := (Complex.re_add_im z).symm
  have hzim : |z.im| ≤ M := abs_le.2 ⟨hza, hzb⟩
  have hg_bound : ‖smallFreqExponent Γ b z‖ ≤ Cg₁ + Cg₂ + 1 * |z.re| := by
    calc ‖smallFreqExponent Γ b z‖
        = ‖(smallFreqExponent Γ b ((z.re : ℂ) + (z.im : ℂ) * Complex.I) -
            smallFreqExponent Γ b (z.re : ℂ)) + smallFreqExponent Γ b (z.re : ℂ)‖ := by
          rw [← hzeq, sub_add_cancel]
      _ ≤ ‖smallFreqExponent Γ b ((z.re : ℂ) + (z.im : ℂ) * Complex.I) -
            smallFreqExponent Γ b (z.re : ℂ)‖ +
            ‖smallFreqExponent Γ b (z.re : ℂ)‖ := norm_add_le _ _
      _ ≤ Cg₁ + (Cg₂ + 1 * |z.re|) := add_le_add (hg_vert z.re z.im hzim) (hg_real z.re)
      _ = Cg₁ + Cg₂ + 1 * |z.re| := by ring
  have hnorm_z : ‖z‖ ≤ |z.re| + M := by
    calc ‖z‖ ≤ |z.re| + |z.im| := Complex.norm_le_abs_re_add_abs_im z
      _ ≤ |z.re| + M := add_le_add_right hzim |z.re|
  rw [canonicalEntireAP_def, norm_mul, Complex.norm_exp]
  calc Real.exp (smallFreqExponent Γ b z).re * ‖canonicalProduct a z‖
      ≤ Real.exp (Cg₁ + Cg₂ + 1 * |z.re|) * (Cf₁ * Real.exp (Cf₂ * (|z.re| + M))) :=
        mul_le_mul (Real.exp_le_exp.2 ((Complex.re_le_norm _).trans hg_bound))
          ((hf_exp z).trans (by gcongr)) (norm_nonneg _) (Real.exp_pos _).le
    _ = (Real.exp (Cg₁ + Cg₂) * (Cf₁ * Real.exp (Cf₂ * M))) *
          Real.exp ((1 + Cf₂) * |z.re|) := by
        rw [mul_add Cf₂, Real.exp_add (Cg₁ + Cg₂), Real.exp_add (Cf₂ * |z.re|)]
        calc Real.exp (Cg₁ + Cg₂) * Real.exp (1 * |z.re|) *
              (Cf₁ * (Real.exp (Cf₂ * |z.re|) * Real.exp (Cf₂ * M)))
            = Real.exp (Cg₁ + Cg₂) * (Cf₁ * Real.exp (Cf₂ * M)) *
                (Real.exp (1 * |z.re|) * Real.exp (Cf₂ * |z.re|)) := by ring
          _ = Real.exp (Cg₁ + Cg₂) * (Cf₁ * Real.exp (Cf₂ * M)) *
                Real.exp ((1 + Cf₂) * |z.re|) := by rw [← Real.exp_add, add_mul]

end

public section

/-- Horizontal logarithmic derivative integral `∫_{0}^{x} (f'/f)(t + i y) dt` for `y ≠ 0`. -/
@[expose] noncomputable def horizLogIntegral (a : ℤ → ℝ) (y x : ℝ) : ℂ :=
  ∫ t in (0 : ℝ)..x,
    deriv (canonicalProduct a) ((t : ℂ) + (y : ℂ) * Complex.I) /
      canonicalProduct a ((t : ℂ) + (y : ℂ) * Complex.I)

/-- Defining equation for `horizLogIntegral`. -/
theorem horizLogIntegral_def (a : ℤ → ℝ) (y x : ℝ) :
    horizLogIntegral a y x =
      ∫ t in (0 : ℝ)..x,
        deriv (canonicalProduct a) ((t : ℂ) + (y : ℂ) * Complex.I) /
          canonicalProduct a ((t : ℂ) + (y : ℂ) * Complex.I) := rfl

end

public section

/-- Exponential primitive identity
`f(x + i y) = f(i y) * exp (horizLogIntegral a y x)` for `y ≠ 0`. -/
lemma canonicalProduct_eq_mul_cexp_horizLogIntegral {a : ℤ → ℝ}
    (ha : IsAlmostPeriodicMultiset a) (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    canonicalProduct a ((x : ℂ) + (y : ℂ) * Complex.I) =
      canonicalProduct a ((y : ℂ) * Complex.I) * Complex.exp (horizLogIntegral a y x) := by
  let f := canonicalProduct a
  have hf_diff : Differentiable ℂ f := differentiable_canonicalProduct ha hmono hzero
  have hne : ∀ t : ℝ, f ((t : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := fun t ↦
    canonicalProduct_ne_zero_of_not_mem ha hmono hzero fun n h ↦ by
      have him := congrArg Complex.im h
      simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
        zero_add] at him
      exact hy him
  let ld : ℝ → ℂ := fun t ↦
    deriv f ((t : ℂ) + (y : ℂ) * Complex.I) / f ((t : ℂ) + (y : ℂ) * Complex.I)
  have hld_cont : Continuous ld := by
    have hline : Continuous (fun t : ℝ ↦ (t : ℂ) + (y : ℂ) * Complex.I) := by fun_prop
    exact ((hf_diff.contDiff (n := 2)).continuous_deriv (by norm_num) |>.comp hline).div
      (hf_diff.continuous.comp hline) hne
  have hL_deriv : ∀ t : ℝ, HasDerivAt (horizLogIntegral a y) (ld t) t := fun t ↦
    intervalIntegral.integral_hasDerivAt_right
      (hld_cont.intervalIntegrable _ _)
      (hld_cont.stronglyMeasurableAtFilter _ _)
      hld_cont.continuousAt
  let P : ℝ → ℂ := fun t ↦
    f ((t : ℂ) + (y : ℂ) * Complex.I) * Complex.exp (-horizLogIntegral a y t)
  have hP_deriv : ∀ t : ℝ, HasDerivAt P 0 t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ ↦ f ((s : ℂ) + (y : ℂ) * Complex.I))
        (deriv f ((t : ℂ) + (y : ℂ) * Complex.I)) t := by
      have hline : HasDerivAt (fun s : ℝ ↦ (s : ℂ) + (y : ℂ) * Complex.I) 1 t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).add_const ((y : ℂ) * Complex.I)
      have hc := (hf_diff _).hasDerivAt.comp t hline
      rw [mul_one] at hc
      exact hc
    have h2 : HasDerivAt (fun s : ℝ ↦ Complex.exp (-horizLogIntegral a y s))
        (-ld t * Complex.exp (-horizLogIntegral a y t)) t := by
      convert (hL_deriv t).neg.cexp using 1
      exact mul_comm _ _
    convert h1.mul h2 using 1
    dsimp only [ld]
    have hne_t := hne t
    field_simp [hne_t]
    ring
  have hP_const : P x = P 0 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t _ ↦ hP_deriv t) (continuous_const.intervalIntegrable 0 x)
    rw [intervalIntegral.integral_zero] at hftc
    exact sub_eq_zero.1 hftc.symm
  dsimp only [P] at hP_const
  have hL0 : horizLogIntegral a y 0 = 0 := by
    simp [horizLogIntegral]
  rw [hL0, neg_zero, Complex.exp_zero, mul_one, Complex.ofReal_zero, zero_add] at hP_const
  calc f ((x : ℂ) + (y : ℂ) * Complex.I)
      = (f ((x : ℂ) + (y : ℂ) * Complex.I) * Complex.exp (-horizLogIntegral a y x)) *
          Complex.exp (horizLogIntegral a y x) := by
        rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
    _ = f ((y : ℂ) * Complex.I) * Complex.exp (horizLogIntegral a y x) := by
        rw [hP_const]

end

private lemma intervalIntegral_tsum_of_norm_le {ι : Type*} [Countable ι]
    {F : ι → ℝ → ℂ} {M : ι → ℝ} (hF_cont : ∀ i : ι, Continuous (F i))
    (hM : Summable M) (hbd : ∀ i t, ‖F i t‖ ≤ M i) (x : ℝ) :
    (∫ t in (0 : ℝ)..x, ∑' i, F i t) = ∑' i, ∫ t in (0 : ℝ)..x, F i t := by
  have hset : ∀ u v : ℝ, u ≤ v →
      (∫ t in Ioc u v, ∑' i, F i t) = ∑' i, ∫ t in Ioc u v, F i t := by
    intro u v huv
    let μ := volume.restrict (Ioc u v)
    have hF_int : ∀ i : ι, Integrable (F i) μ := fun i ↦
      (hF_cont i).integrableOn_Ioc
    have hF_sum : Summable (fun i : ι ↦ ∫ t, ‖F i t‖ ∂μ) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
        (fun i ↦ ?_) (hM.mul_right (v - u))
      calc ∫ t, ‖F i t‖ ∂μ
          ≤ ∫ _t, M i ∂μ := integral_mono (hF_int i).norm
              (integrableOn_const (hs := measure_Ioc_lt_top.ne)) (fun t ↦ hbd i t)
        _ = M i * (v - u) := by
            simp [μ, Measure.real, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.2 huv),
              mul_comm]
    exact (integral_tsum_of_summable_integral_norm hF_int hF_sum).symm
  rcases le_total 0 x with hx | hx
  · rw [intervalIntegral.integral_of_le hx, hset 0 x hx]
    simp_rw [intervalIntegral.integral_of_le hx]
  · rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_of_le hx, hset x 0 hx,
      ← tsum_neg]
    refine tsum_congr fun i ↦ ?_
    rw [intervalIntegral.integral_symm x 0, intervalIntegral.integral_of_le hx]

private lemma integral_exp_horiz (b₀ : ℂ) {γ : ℝ} (hγ : γ ≠ 0) (y x : ℝ) :
    (∫ t in (0 : ℝ)..x,
      b₀ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I))) =
    -Complex.I / (2 * Real.pi * (γ : ℂ)) * b₀ *
      Complex.exp ((-2 * Real.pi * γ * y : ℝ) : ℂ) *
      (Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) - 1) := by
  let c : ℂ := 2 * Real.pi * Complex.I * (γ : ℂ)
  have hc_ne : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero
      (Complex.ofReal_ne_zero.2 Real.pi_pos.ne')) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.2 hγ)
  let A : ℂ := b₀ * Complex.exp ((-2 * Real.pi * γ * y : ℝ) : ℂ)
  have hrew : ∀ t : ℝ,
      b₀ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)) =
      A * Complex.exp (c * (t : ℂ)) := by
    intro t
    dsimp only [A, c]
    rw [mul_assoc b₀, ← Complex.exp_add]
    congr 2
    push_cast
    linear_combination (2 * Real.pi * (γ : ℂ) * (y : ℂ)) * Complex.I_sq
  simp_rw [hrew, intervalIntegral.integral_const_mul]
  let F : ℝ → ℂ := fun t ↦ c⁻¹ * Complex.exp (c * (t : ℂ))
  have hF_deriv : ∀ t ∈ uIcc (0 : ℝ) x, HasDerivAt F (Complex.exp (c * (t : ℂ))) t := by
    intro t _
    have h1 : HasDerivAt (fun s : ℝ ↦ c * (s : ℂ)) c t := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c
    have h2 := h1.cexp.const_mul c⁻¹
    convert h2 using 1
    field_simp [hc_ne]
  have hcont_exp : Continuous (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv (hcont_exp.intervalIntegrable 0 x)]
  simp only [F, Complex.ofReal_zero, mul_zero, Complex.exp_zero, A, c]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγ
  field_simp [hpi_ne, hγ_ne]
  rw [Complex.I_sq]
  ring

private lemma norm_two_pi_I_mul_b_mul_cexp_horiz (b : ℝ → ℂ) (γ t y : ℝ) :
    ‖(2 * Real.pi * Complex.I) *
      (b γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * ((t : ℂ) + (y : ℂ) * Complex.I)))‖ =
    2 * Real.pi *
      ‖b γ * Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * ((y : ℂ) * Complex.I))‖ := by
  have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
  have h1 := norm_b_mul_cexp_eq (b := b) γ ((t : ℂ) + (y : ℂ) * Complex.I)
  have h2 := norm_b_mul_cexp_eq (b := b) γ ((y : ℂ) * Complex.I)
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
    zero_add] at h1 h2
  rw [norm_mul, norm_mul, norm_mul, h2norm, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, h1, h2]

public section

/-- Explicit formula for `horizLogIntegral a y x` when `0 < y`. -/
lemma horizLogIntegral_upper_formula {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {y : ℝ} (hy : 0 < y) (x : ℝ) :
    horizLogIntegral a y x =
      -Real.pi * Complex.I * b 0 * (x : ℂ) -
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
          b γ.1 * Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) *
            ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1) / (γ.1 : ℂ)) := by
  have : Countable {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0} :=
    (hft.2.choose_spec.1.mono inter_subset_left).to_subtype
  have hcongr : ∀ t : ℝ,
      deriv (canonicalProduct a) ((t : ℂ) + (y : ℂ) * Complex.I) /
        canonicalProduct a ((t : ℂ) + (y : ℂ) * Complex.I) =
      -Real.pi * Complex.I * b 0 +
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
          (-2 * Real.pi * Complex.I) *
            (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
              ((t : ℂ) + (y : ℂ) * Complex.I))) := fun t ↦ by
    rw [prop4_logDeriv_upper hmono hzero hft (by simp [hy]), ← tsum_mul_left, sub_eq_add_neg,
      ← tsum_neg]
    congr 1
    refine tsum_congr fun γ ↦ by ring
  have hterm_bd : ∀ (γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0}) (t : ℝ),
      ‖(-2 * Real.pi * Complex.I) *
        (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
          ((t : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      2 * Real.pi * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
    intro γ t
    have h2 := norm_b_mul_cexp_eq (b := b) γ.1 ((y : ℂ) * Complex.I)
    simp only [Complex.mul_I_im, Complex.ofReal_re] at h2
    have hneg : (-2 : ℂ) * Real.pi * Complex.I = -(2 * Real.pi * Complex.I) := by ring
    rw [hneg, norm_mul, norm_neg, ← norm_mul, norm_two_pi_I_mul_b_mul_cexp_horiz, h2]
  dsimp only [horizLogIntegral]
  simp_rw [hcongr]
  have hsum_norm := (summable_norm_b_mul_exp_Ioi hft hy).mul_left (2 * Real.pi)
  have htsum_cont : Continuous (fun t : ℝ ↦
      ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0},
        (-2 * Real.pi * Complex.I) *
          (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
            ((t : ℂ) + (y : ℂ) * Complex.I)))) :=
    continuous_tsum (fun γ ↦ by fun_prop) hsum_norm hterm_bd
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 x)
      (htsum_cont.intervalIntegrable 0 x),
    intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_comm (x : ℂ),
    intervalIntegral_tsum_of_norm_le (fun γ ↦ by fun_prop) hsum_norm hterm_bd x,
    sub_eq_add_neg, ← tsum_neg]
  congr 1
  refine tsum_congr fun γ ↦ ?_
  simp_rw [← mul_assoc]
  rw [integral_exp_horiz _ γ.2.2.ne' y x]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hγ_ne : (γ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 γ.2.2.ne'
  field_simp [hpi_ne, hγ_ne]
  have hcomm : Complex.I * 2 * (Real.pi : ℂ) * (γ.1 : ℂ) * (x : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (γ.1 : ℂ) * (x : ℂ) := by ring
  rw [hcomm, Complex.I_sq]
  ring

/-- Explicit formula for `horizLogIntegral a y x` when `y < 0`. -/
lemma horizLogIntegral_lower_formula {a : ℤ → ℝ} {Γ : Set ℝ} {b : ℝ → ℂ}
    (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {y : ℝ} (hy : y < 0) (x : ℝ) :
    horizLogIntegral a y x =
      Real.pi * Complex.I * b 0 * (x : ℂ) +
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0},
          b γ.1 * Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) *
            ((Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1) / (γ.1 : ℂ)) := by
  have : Countable {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0} :=
    (hft.2.choose_spec.1.mono inter_subset_left).to_subtype
  have hcongr : ∀ t : ℝ,
      deriv (canonicalProduct a) ((t : ℂ) + (y : ℂ) * Complex.I) /
        canonicalProduct a ((t : ℂ) + (y : ℂ) * Complex.I) =
      Real.pi * Complex.I * b 0 +
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0},
          (2 * Real.pi * Complex.I) *
            (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
              ((t : ℂ) + (y : ℂ) * Complex.I))) := fun t ↦ by
    rw [prop4_logDeriv_lower hmono hzero hft (by simp [hy]), ← tsum_mul_left]
  have hterm_bd : ∀ (γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0}) (t : ℝ),
      ‖(2 * Real.pi * Complex.I) *
        (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
          ((t : ℂ) + (y : ℂ) * Complex.I)))‖ ≤
      2 * Real.pi * ‖b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
        ((y : ℂ) * Complex.I))‖ := fun γ t ↦
    (norm_two_pi_I_mul_b_mul_cexp_horiz b γ.1 t y).le
  dsimp only [horizLogIntegral]
  simp_rw [hcongr]
  have hsum_norm :=
    (prop4_summable_lower hft (z := (y : ℂ) * Complex.I) (by simp [hy])).norm.mul_left
      (2 * Real.pi)
  have htsum_cont : Continuous (fun t : ℝ ↦
      ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Iio 0},
        (2 * Real.pi * Complex.I) *
          (b γ.1 * Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) *
            ((t : ℂ) + (y : ℂ) * Complex.I)))) :=
    continuous_tsum (fun γ ↦ by fun_prop) hsum_norm hterm_bd
  rw [intervalIntegral.integral_add (continuous_const.intervalIntegrable 0 x)
      (htsum_cont.intervalIntegrable 0 x),
    intervalIntegral.integral_const, Complex.real_smul, sub_zero, mul_comm (x : ℂ),
    intervalIntegral_tsum_of_norm_le (fun γ ↦ by fun_prop) hsum_norm hterm_bd x]
  congr 1
  refine tsum_congr fun γ ↦ ?_
  simp_rw [← mul_assoc]
  rw [integral_exp_horiz _ γ.2.2.ne y x]
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_pos.ne'
  have hγ_ne : (γ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 γ.2.2.ne
  field_simp [hpi_ne, hγ_ne]
  have hcomm : Complex.I * 2 * (Real.pi : ℂ) * (γ.1 : ℂ) * (x : ℂ) =
      2 * (Real.pi : ℂ) * Complex.I * (γ.1 : ℂ) * (x : ℂ) := by ring
  rw [hcomm, Complex.I_sq]
  ring

/-- Uniform bound on `smallFreqExponent Γ b (x + i y) + horizLogIntegral a y x + π i b_0 x` on
any closed upper substrip `y ∈ [α, β] ⊂ (0, ∞)`. -/
lemma smallFreqExponent_add_horizLogIntegral_upper_bound {a : ℤ → ℝ} {Γ : Set ℝ}
    {b : ℝ → ℂ} (hmono : Monotone a) (hzero : ∀ n : ℤ, a n ≠ 0)
    (hft : IsPurePointTemperedFourier a Γ b) {α β : ℝ} (hα : 0 < α) (hαβ : α ≤ β) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (x : ℝ) (y : ℝ), y ∈ Icc α β →
      ‖smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) +
        horizLogIntegral a y x + Real.pi * Complex.I * b 0 * (x : ℂ)‖ ≤ B := by
  have hβ : 0 < β := lt_of_lt_of_le hα hαβ
  have hsum0 := summable_norm_b_Ioo_zero_one hft
  have habs2 : |(2 : ℝ)| = 2 := by norm_num
  have hsum0_nonneg : 0 ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ :=
    tsum_nonneg fun _ ↦ norm_nonneg _
  obtain ⟨B_tail, hB_tail, htail_le⟩ := tsum_norm_b_mul_exp_Ici_le_of_ge hft hα
  let C₁ : ℝ := 2 * Real.pi * β * Real.exp (2 * Real.pi * β)
  have hC₁ : 0 ≤ C₁ := by positivity
  refine ⟨C₁ * (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖) + 2 * B_tail,
    add_nonneg (mul_nonneg hC₁ hsum0_nonneg) (by positivity), fun x y hy ↦ ?_⟩
  have hypos : 0 < y := lt_of_lt_of_le hα hy.1
  rw [horizLogIntegral_upper_formula hmono hzero hft hypos x]
  let term : ℝ → ℂ := fun γ ↦
    b γ * Complex.exp ((-2 * Real.pi * γ * y : ℝ) : ℂ) *
      ((Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) * (x : ℂ)) - 1) / (γ : ℂ))
  let gTerm : ℝ → ℂ := fun γ ↦
    b γ * ((Complex.exp (2 * Real.pi * Complex.I * (γ : ℂ) *
      ((x : ℂ) + (y : ℂ) * Complex.I)) - 1) / (γ : ℂ))
  have hdiff_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖gTerm γ.1 - term γ.1‖ ≤ C₁ * ‖b γ.1‖ := by
    intro γ
    have hγpos : 0 < γ.1 := γ.2.2.1
    have hγne : (γ.1 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hγpos.ne'
    have hexp : 2 * Real.pi * Complex.I * (γ.1 : ℂ) * ((x : ℂ) + (y : ℂ) * Complex.I) =
        2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ) + ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) := by
      push_cast
      linear_combination (2 * Real.pi * (γ.1 : ℂ) * (y : ℂ)) * Complex.I_sq
    have hid : gTerm γ.1 - term γ.1 =
        b γ.1 * ((Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) - 1) / (γ.1 : ℂ)) := by
      dsimp only [gTerm, term]
      rw [hexp, Complex.exp_add]
      field_simp [hγne]
      ring
    have hw_norm : ‖((-2 * Real.pi * γ.1 * y : ℝ) : ℂ)‖ ≤ 2 * Real.pi * β := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      simp only [abs_mul, abs_neg, habs2, abs_of_pos Real.pi_pos, abs_of_pos hγpos,
        abs_of_pos hypos]
      calc 2 * Real.pi * γ.1 * y
          ≤ 2 * Real.pi * 1 * y := by gcongr; exact γ.2.2.2.le
        _ ≤ 2 * Real.pi * 1 * β := by gcongr; exact hy.2
        _ = 2 * Real.pi * β := by ring
    have hsub1 := norm_cexp_sub_one_le hw_norm
    rw [Complex.norm_real, Real.norm_eq_abs] at hsub1
    simp only [abs_mul, abs_neg, habs2, abs_of_pos Real.pi_pos, abs_of_pos hγpos,
      abs_of_pos hypos] at hsub1
    rw [hid, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hγpos.le]
    calc ‖b γ.1‖ * (‖Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ) - 1‖ / γ.1)
        ≤ ‖b γ.1‖ * ((Real.exp (2 * Real.pi * β) * (2 * Real.pi * γ.1 * y)) / γ.1) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hsub1 hγpos.le) (norm_nonneg _)
      _ = ‖b γ.1‖ * (2 * Real.pi * y * Real.exp (2 * Real.pi * β)) := by
          field_simp [hγpos.ne']
      _ ≤ ‖b γ.1‖ * (2 * Real.pi * β * Real.exp (2 * Real.pi * β)) := by gcongr; exact hy.2
      _ = C₁ * ‖b γ.1‖ := by dsimp only [C₁]; ring
  have hterm_Ioo_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1},
      ‖term γ.1‖ ≤ (2 * Real.pi * |x|) * ‖b γ.1‖ := by
    intro γ
    have hγpos : 0 < γ.1 := γ.2.2.1
    have hsub := norm_cexp_ofReal_mul_I_sub_one_le (2 * Real.pi * γ.1 * x)
    simp only [abs_mul, habs2, abs_of_pos Real.pi_pos, abs_of_pos hγpos] at hsub
    have hexp_le : ‖Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_exp, Complex.ofReal_re, Real.exp_le_one_iff]
      have hpos : 0 ≤ 2 * Real.pi * γ.1 * y := by positivity
      linarith
    dsimp only [term]
    rw [norm_mul, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg hγpos.le,
      two_pi_I_mul_real_mul_real]
    calc ‖b γ.1‖ * ‖Complex.exp ((-2 * Real.pi * γ.1 * y : ℝ) : ℂ)‖ *
          (‖Complex.exp (((2 * Real.pi * γ.1 * x : ℝ) : ℂ) * Complex.I) - 1‖ / γ.1)
        ≤ ‖b γ.1‖ * 1 * ((2 * Real.pi * γ.1 * |x|) / γ.1) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _))
            (div_le_div_of_nonneg_right hsub hγpos.le) (by positivity) (by positivity)
      _ = (2 * Real.pi * |x|) * ‖b γ.1‖ := by field_simp [hγpos.ne']
  have hterm_Ici_le : ∀ γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
      ‖term γ.1‖ ≤ 2 * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by
    intro γ
    have hγ1 : 1 ≤ γ.1 := γ.2.2
    have hγpos : 0 < γ.1 := zero_lt_one.trans_le hγ1
    have hnum := norm_cexp_two_pi_I_sub_one_le γ.1 x
    dsimp only [term]
    rw [norm_mul, norm_mul, Complex.norm_exp, Complex.ofReal_re,
      norm_div, Complex.norm_real, Real.norm_of_nonneg hγpos.le]
    calc ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) *
          (‖Complex.exp (2 * Real.pi * Complex.I * (γ.1 : ℂ) * (x : ℂ)) - 1‖ / γ.1)
        ≤ ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) * (2 / 1) :=
          mul_le_mul_of_nonneg_left (div_le_div₀ zero_le_two hnum zero_lt_one hγ1) (by positivity)
      _ = 2 * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) := by ring
  let e1 : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ≃ {γ : ℝ // γ ∈ Γ ∩ Ici ((1 : ℕ) : ℝ)} :=
    Equiv.subtypeEquivRight fun _ ↦ by simp
  have hsum_maj2 : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦
      2 * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y))) :=
    e1.summable_iff.2 ((summable_b_mul_exp_Ici hft hypos 1 le_rfl).mul_left 2)
  have hsum_term_Ioo : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦ term γ.1) :=
    Summable.of_norm_bounded (hsum0.mul_left (2 * Real.pi * |x|)) hterm_Ioo_le
  have hsum_term_Ici : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ↦ term γ.1) :=
    Summable.of_norm_bounded hsum_maj2 hterm_Ici_le
  have hsum_g : Summable (fun γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ↦ gTerm γ.1) := by
    refine Summable.of_norm_bounded (hsum0.mul_left (C₁ + 2 * Real.pi * |x|)) fun γ ↦ ?_
    have h1 := hdiff_le γ; have h2 := hterm_Ioo_le γ
    have htri := norm_sub_norm_le (gTerm γ.1) (term γ.1); nlinarith
  have hsplit_term : (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0}, term γ.1) =
      (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, term γ.1) +
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, term γ.1 := by
    let eIoi : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1} ⊕ {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)} ≃
        {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0} :=
      { toFun := Sum.elim (fun γ ↦ ⟨γ.1, ⟨γ.2.1, γ.2.2.1⟩⟩)
          (fun γ ↦ ⟨γ.1, ⟨γ.2.1, lt_of_lt_of_le zero_lt_one γ.2.2⟩⟩)
        invFun := fun γ ↦ if h : γ.1 < 1 then Sum.inl ⟨γ.1, ⟨γ.2.1, ⟨γ.2.2, h⟩⟩⟩
          else Sum.inr ⟨γ.1, ⟨γ.2.1, not_lt.1 h⟩⟩
        left_inv := fun s ↦ by cases s with
          | inl γ => simp [γ.2.2.2]
          | inr γ => simp [not_lt.2 γ.2.2]
        right_inv := fun γ ↦ by dsimp only; split_ifs <;> rfl }
    have heq1 : (∑' s, term (eIoi s).1) = ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0}, term γ.1 :=
      eIoi.tsum_eq (fun γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0} ↦ term γ.1)
    have heq2 : (∑' s, term (eIoi s).1) =
        (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, term γ.1) +
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, term γ.1 :=
      Summable.tsum_sum hsum_term_Ioo hsum_term_Ici
    exact heq1.symm.trans heq2
  have hid_all : smallFreqExponent Γ b ((x : ℂ) + (y : ℂ) * Complex.I) +
      (-Real.pi * Complex.I * b 0 * (x : ℂ) -
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Set.Ioi 0}, term γ.1) +
      Real.pi * Complex.I * b 0 * (x : ℂ) =
      (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, (gTerm γ.1 - term γ.1)) -
        ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, term γ.1 := by
    rw [smallFreqExponent_def, hsplit_term, hsum_g.tsum_sub hsum_term_Ioo]
    dsimp only [gTerm, term]
    ring
  rw [hid_all]
  have h1_le : ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, (gTerm γ.1 - term γ.1)‖ ≤
      C₁ * (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖) := by
    calc ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, (gTerm γ.1 - term γ.1)‖
        ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖gTerm γ.1 - term γ.1‖ :=
          norm_tsum_le_tsum_norm (hsum_g.sub hsum_term_Ioo).norm
      _ ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, C₁ * ‖b γ.1‖ :=
          (hsum_g.sub hsum_term_Ioo).norm.tsum_mono (hsum0.mul_left C₁) hdiff_le
      _ = C₁ * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖ := tsum_mul_left
  have h2_le : ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, term γ.1‖ ≤ 2 * B_tail := by
    calc ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, term γ.1‖
        ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, ‖term γ.1‖ :=
          norm_tsum_le_tsum_norm hsum_term_Ici.norm
      _ ≤ ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
            2 * (‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y)) :=
          hsum_term_Ici.norm.tsum_mono hsum_maj2 hterm_Ici_le
      _ = 2 * ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)},
            ‖b γ.1‖ * Real.exp (-2 * Real.pi * γ.1 * y) := tsum_mul_left
      _ ≤ 2 * B_tail := mul_le_mul_of_nonneg_left (htail_le y hy.1) zero_le_two
  calc ‖(∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, (gTerm γ.1 - term γ.1)) -
          ∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, term γ.1‖
      ≤ ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, (gTerm γ.1 - term γ.1)‖ +
          ‖∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ici (1 : ℝ)}, term γ.1‖ := norm_sub_le _ _
    _ ≤ C₁ * (∑' γ : {γ : ℝ // γ ∈ Γ ∩ Ioo 0 1}, ‖b γ.1‖) + 2 * B_tail :=
        add_le_add h1_le h2_le

end

end Papers.arxiv_2308_07585
