module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13722.PoissonExample

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-!
# Poisson Kernel Closed-Ball Rate and Section 4 Errata Counterexamples

Complements `Papers/arxiv_2306_13722/PoissonExample.lean` with the Euclidean closed-ball `1 / n`
rate for the Poisson-kernel universality remainder (`Section 1`, lines 131–133 of
`RatesArxiv.tex`) and the four explicit counterexample witnesses documenting and repairing Section 4
intermediate calculation discrepancies.

## Main declarations

* Section 1 Euclidean closed-ball Poisson `1 / n` rate:
  `Papers.arxiv_2306_13722.poissonExample_closedBall_sup_asymp`.
* Section 4 errata counterexamples:
  `Papers.arxiv_2306_13722.erratum_line652_kernel_formula`,
  `Papers.arxiv_2306_13722.erratum_line666_norm_sq_sub_neg`,
  `Papers.arxiv_2306_13722.erratum_line666_re_match_sq_decay`,
  `Papers.arxiv_2306_13722.erratum_line721_poissonExampleDelta_gt_inv`.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Section 1 (Euclidean closed-ball Poisson `1 / n` display, lines 131–133):
  `poissonExample_closedBall_sup_asymp`.
* Section 4, lines 652, 666–668, and 721: errata counterexamples below.

## Formalization Notes

Four discrepancies in Section 4 of `RatesArxiv.tex` (`arXiv:2306.13722v1`) are recorded and fixed:
1. Line 652 omits the `k = 0` term `φ_0(z) = 1` and treats `k = 0` as `(z^0 - \bar λ z^{-1})`,
   giving `3 / 4` instead of `1` at `λ = 1 / 2`, `z = 2`, `n = 1`
   (`erratum_line652_kernel_formula`).
2. Lines 666–668 mis-factor `(1 - |z|^2)` in `|z - \bar λ|^2 - |z|^2 |ζ - \bar λ|^2` and claim
   it is `≳ (1 - |z|^2)|λ|^2 ≳ 1 / n`. For `λ = 1 / 2`, `ζ = 1`, `z = 9 / 10` it is negative
   (`erratum_line666_norm_sq_sub_neg`), and for `λ = (1 + i) / 2`, `ζ = 1`, `z_n = 1 - 1 / n`
   it equals `(1 / 2) n^{-2}` (`erratum_line666_re_match_sq_decay`).
3. Line 721 drops the implicit constant and writes `\sup_{|u|, |v| ≤ 1} |δ_n(u, v)| ≤ 1 / n`,
   whereas for `λ = 1 / 2`, `ζ = 1`, `n · \mathrm{Re}(δ_n(1, 1)) → 2 > 1`
   (`erratum_line721_poissonExampleDelta_gt_inv`).
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Real
open scoped ComplexOrder ComplexConjugate Topology

namespace Papers.arxiv_2306_13722

private lemma complex_conj_mul_self_cb (z : ℂ) :
    starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.conj_mul']; push_cast; rfl

private lemma conj_zeta_mul_zeta_cb (ζ : Circle) :
    starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [complex_conj_mul_self_cb, Circle.norm_coe]; simp

private lemma tendsto_nat_mul_exp_sub_one_cb (c : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (Real.exp (c / (n : ℝ)) - 1)) atTop (𝓝 c) := by
  have hlim : Tendsto (fun n : ℕ ↦ |(n : ℝ) * (Real.exp (c / (n : ℝ)) - 1) - c|) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ c ^ 2 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    refine squeeze_zero' (Eventually.of_forall fun n ↦ abs_nonneg _) ?_ h0
    refine Filter.eventually_atTop.mpr ⟨Nat.ceil |c| + 1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hcn : |c / (n : ℝ)| ≤ 1 := by
      rw [abs_div, abs_of_pos hn_pos, div_le_one hn_pos]
      have hceil : |c| ≤ Nat.ceil |c| := Nat.le_ceil _
      have hcast : (Nat.ceil |c| : ℝ) ≤ n := by exact_mod_cast (by omega : Nat.ceil |c| ≤ n)
      linarith
    have hbound := Real.abs_exp_sub_one_sub_id_le hcn
    have heq : (n : ℝ) * (Real.exp (c / (n : ℝ)) - 1) - c =
        (n : ℝ) * (Real.exp (c / (n : ℝ)) - 1 - c / (n : ℝ)) := by
      field_simp [hn_pos.ne']
    rw [heq, abs_mul, abs_of_pos hn_pos]
    calc
      (n : ℝ) * |Real.exp (c / (n : ℝ)) - 1 - c / (n : ℝ)|
          ≤ (n : ℝ) * (c / (n : ℝ)) ^ 2 := mul_le_mul_of_nonneg_left hbound hn_pos.le
      _ = c ^ 2 / (n : ℝ) := by field_simp [hn_pos.ne']
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hlim

private lemma tendsto_nat_inv_cb :
    Tendsto (fun n : ℕ ↦ ((n : ℝ))⁻¹) atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop

private lemma opucReproKernel_poissonKernelCircleMeasure_self_circle_eq_ofReal_cb {lam : ℂ}
    (hlam : ‖lam‖ < 1) {n : ℕ} (hn : 1 ≤ n) (ζ : Circle) :
    opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) =
      ((1 + ((n : ℝ) - 1) * ((1 - ‖lam‖ ^ 2)⁻¹ *
        ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2) : ℝ) : ℂ) := by
  rw [opucReproKernel_poissonKernelCircleMeasure_self_circle hlam hn ζ]
  push_cast
  rfl

private lemma tendsto_mul_poissonExampleDelta_half_neg_half_im {lam : ℂ} (hlam1 : ‖lam‖ < 1)
    (ζ : Circle) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (-1 / 2)).im) atTop
      (𝓝 (-(lam * (ζ : ℂ)).im / ‖1 - lam * (ζ : ℂ)‖ ^ 2)) := by
  let w : ℂ := lam * (ζ : ℂ)
  have h1_pos : 0 < 1 - ‖lam‖ ^ 2 := by
    have hsq : ‖lam‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlam1 (norm_nonneg _) (by norm_num)
    linarith
  let K : ℝ := (1 - ‖lam‖ ^ 2)⁻¹
  let A_real : ℝ := K * ‖1 - w‖ ^ 2
  have hw_norm : ‖w‖ = ‖lam‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  have h1w_pos : 0 < ‖1 - w‖ := by
    have := norm_sub_norm_le (1 : ℂ) w
    rw [norm_one, hw_norm] at this
    linarith
  have hA_pos : 0 < A_real := mul_pos (inv_pos.mpr h1_pos) (sq_pos_iff.mpr h1w_pos.ne')
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (-1 / 2)).im =
        ((n : ℝ) - 1) / (n : ℝ) *
          ((K * (-((n : ℝ) * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) -
              Real.exp ((-1 / 2 : ℝ) / (n : ℝ)))) * w.im)) /
            (A_real + (1 - A_real) / (n : ℝ))) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnorm_zeta : ‖(ζ : ℂ) - starRingEnd ℂ lam‖ = ‖1 - w‖ := by
      have hfac : (ζ : ℂ) - starRingEnd ℂ lam = (ζ : ℂ) * (1 - starRingEnd ℂ w) := by
        dsimp [w]
        rw [map_mul]
        calc
          (ζ : ℂ) - starRingEnd ℂ lam =
              (ζ : ℂ) - ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * starRingEnd ℂ lam := by
            rw [mul_comm (ζ : ℂ), conj_zeta_mul_zeta_cb, one_mul]
          _ = (ζ : ℂ) * (1 - starRingEnd ℂ lam * starRingEnd ℂ (ζ : ℂ)) := by ring
      rw [hfac, norm_mul, Circle.norm_coe, one_mul, ← Complex.norm_conj]
      simp
    have hD_eq : opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) =
        ((n : ℝ) * A_real + (1 - A_real) : ℝ) := by
      rw [opucReproKernel_poissonKernelCircleMeasure_self_circle_eq_ofReal_cb hlam1 hn ζ,
        hnorm_zeta]
      dsimp [A_real, K]; push_cast; ring
    have harg0 : (starRingEnd ℂ ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) / (n : ℂ) = 0 := by
      rw [Complex.conj_ofReal]; push_cast; ring
    have hx_eq :
        Complex.exp ((starRingEnd ℂ ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) / (n : ℂ)) = 1 := by
      rw [harg0, Complex.exp_zero]
    have hS_eq : ∑ k ∈ Finset.range n,
        (Complex.exp ((starRingEnd ℂ ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) / (n : ℂ))) ^ k =
        (n : ℂ) := by
      have hcongr : ∑ k ∈ Finset.range n,
          (Complex.exp ((starRingEnd ℂ ((-1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) / (n : ℂ))) ^ k =
          ∑ _k ∈ Finset.range n, (1 : ℂ) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [hx_eq, one_pow]
      rw [hcongr, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hdelta := poissonExampleDeltaℂ_identity hlam1 ζ hn ((1 / 2 : ℝ) : ℂ) ((-1 / 2 : ℝ) : ℂ)
    dsimp only at hdelta
    rw [← poissonExampleDelta_eq_complex, hD_eq, hS_eq, hx_eq, one_pow] at hdelta
    set B : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
      ((Complex.exp (starRingEnd ℂ ((-1 / 2 : ℝ) : ℂ) / (n : ℂ)) - w) *
        (Complex.exp (((1 / 2 : ℝ) : ℂ) / (n : ℂ)) - starRingEnd ℂ w))
    set A : ℂ := (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ)
    have hA_real_eq : A = (A_real : ℂ) := by
      dsimp [A, A_real, K]; rw [hnorm_zeta]; push_cast; rfl
    have hnum_simp : (n : ℂ) * (B - A) * (n : ℂ) + (n : ℂ) * (1 - B * 1) - (1 - A) * (n : ℂ) =
        (n : ℂ) * ((n : ℂ) - 1) * (B - A) := by ring
    rw [hnum_simp] at hdelta
    have hD_pos : 0 < (n : ℝ) * A_real + (1 - A_real) := by
      have : (n : ℝ) * A_real + (1 - A_real) = 1 + ((n : ℝ) - 1) * A_real := by ring
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    have hdn_ne : (n : ℂ) * (((n : ℝ) * A_real + (1 - A_real) : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Complex.ofReal_ne_zero.mpr hD_pos.ne')
    have hdelta_simp : poissonExampleDelta lam ζ n (1 / 2) (-1 / 2) =
        ((n : ℂ) - 1) * (B - A) / (((n : ℝ) * A_real + (1 - A_real) : ℝ) : ℂ) := by
      rw [hdelta, div_eq_div_iff hdn_ne (Complex.ofReal_ne_zero.mpr hD_pos.ne')]; ring
    have hB_im : B.im =
        K * (-(Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - Real.exp ((-1 / 2 : ℝ) / (n : ℝ))) * w.im) := by
      have hexp1 : Complex.exp (((1 / 2 : ℝ) : ℂ) / (n : ℂ)) =
          (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_exp]
      have hexpm1 : Complex.exp (starRingEnd ℂ ((-1 / 2 : ℝ) : ℂ) / (n : ℂ)) =
          (Real.exp ((-1 / 2 : ℝ) / (n : ℝ)) : ℂ) := by
        rw [Complex.conj_ofReal, ← Complex.ofReal_natCast, ← Complex.ofReal_div,
          ← Complex.ofReal_exp]
      have hK_eq : (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ = (K : ℂ) := by dsimp [K]; push_cast; rfl
      dsimp [B]
      rw [hK_eq, hexp1, hexpm1, Complex.im_ofReal_mul]
      have him_prod : (((Real.exp ((-1 / 2 : ℝ) / (n : ℝ)) : ℂ) - w) *
          ((Real.exp ((1 / 2 : ℝ) / (n : ℝ)) : ℂ) - starRingEnd ℂ w)).im =
          -(Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - Real.exp ((-1 / 2 : ℝ) / (n : ℝ))) * w.im := by
        simp only [Complex.mul_im, Complex.sub_im, Complex.sub_re, Complex.ofReal_re,
          Complex.ofReal_im, Complex.conj_re, Complex.conj_im]
        ring
      rw [him_prod]
    have hBA_im : (B - A).im = B.im := by
      rw [hA_real_eq, Complex.sub_im, Complex.ofReal_im, sub_zero]
    rw [hdelta_simp, Complex.div_ofReal_im, Complex.mul_im, hBA_im, hB_im]
    have hreal_part : ((n : ℂ) - 1).re = (n : ℝ) - 1 := by simp
    have him_part : ((n : ℂ) - 1).im = 0 := by simp
    rw [hreal_part, him_part, zero_mul, add_zero]
    field_simp [hn_pos.ne', hD_pos.ne']
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have h1 : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
    have hsub : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 1) / (n : ℝ) = 1 - ((n : ℝ))⁻¹ :=
      Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
        have hn0 : (n : ℝ) ≠ 0 := by positivity
        field_simp [hn0]⟩
    refine Tendsto.congr' (EventuallyEq.symm hsub) ?_
    simpa using tendsto_const_nhds.sub tendsto_nat_inv_cb
  have h2 : Tendsto (fun n : ℕ ↦
      (n : ℝ) * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - Real.exp ((-1 / 2 : ℝ) / (n : ℝ))))
      atTop (𝓝 1) := by
    have heq : (fun n : ℕ ↦
        (n : ℝ) * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - Real.exp ((-1 / 2 : ℝ) / (n : ℝ)))) =
        fun n : ℕ ↦ (n : ℝ) * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - 1) -
          (n : ℝ) * (Real.exp ((-1 / 2 : ℝ) / (n : ℝ)) - 1) := by ext n; ring
    rw [heq]
    have hsub :=
      (tendsto_nat_mul_exp_sub_one_cb (1 / 2)).sub (tendsto_nat_mul_exp_sub_one_cb (-1 / 2))
    rwa [show (1 / 2 : ℝ) - (-1 / 2 : ℝ) = 1 by norm_num] at hsub
  have h3 : Tendsto (fun n : ℕ ↦ A_real + (1 - A_real) / (n : ℝ)) atTop (𝓝 A_real) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := A_real)).add
        ((tendsto_const_nhds (x := 1 - A_real)).mul tendsto_nat_inv_cb)
  have hnum_t : Tendsto (fun n : ℕ ↦
      K * (-((n : ℝ) * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) -
          Real.exp ((-1 / 2 : ℝ) / (n : ℝ)))) * w.im)) atTop (𝓝 (K * (-1 * w.im))) :=
    (tendsto_const_nhds (x := K)).mul ((h2.neg).mul (tendsto_const_nhds (x := w.im)))
  have hlim := h1.mul (hnum_t.div h3 hA_pos.ne')
  have hlim_eq : 1 * (K * (-1 * w.im) / A_real) =
      -(lam * (ζ : ℂ)).im / ‖1 - lam * (ζ : ℂ)‖ ^ 2 := by
    dsimp [A_real, K, w]
    field_simp [h1_pos.ne', h1w_pos.ne']
  rwa [hlim_eq] at hlim

private lemma tendsto_mul_poissonExampleDelta_half_half_re {lam : ℂ} (hlam1 : ‖lam‖ < 1)
    {ζ : Circle} (him : (lam * (ζ : ℂ)).im = 0) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (1 / 2)).re) atTop
      (𝓝 ((lam * (ζ : ℂ)).re * (3 - Real.exp 1) / (1 - (lam * (ζ : ℂ)).re))) := by
  let w : ℂ := lam * (ζ : ℂ)
  let wr : ℝ := w.re
  have hw_eq : w = (wr : ℂ) := Complex.ext rfl him
  have hw_norm : |wr| = ‖lam‖ := by
    calc |wr| = ‖(wr : ℂ)‖ := (Complex.norm_real wr).symm
      _ = ‖w‖ := by rw [← hw_eq]
      _ = ‖lam‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  have hwr_lt : |wr| < 1 := by rwa [hw_norm]
  have h1m_pos : 0 < 1 - wr := by linarith [(abs_lt.mp hwr_lt).2]
  have h1p_pos : 0 < 1 + wr := by linarith [(abs_lt.mp hwr_lt).1]
  have h1_pos : 0 < 1 - ‖lam‖ ^ 2 := by
    have hsq : ‖lam‖ ^ 2 < 1 ^ 2 := pow_lt_pow_left₀ hlam1 (norm_nonneg _) (by norm_num)
    linarith
  let K : ℝ := (1 - ‖lam‖ ^ 2)⁻¹
  have hK_eq : K = (1 - wr ^ 2)⁻¹ := by dsimp [K]; rw [← hw_norm, sq_abs]
  let A_real : ℝ := K * (1 - wr) ^ 2
  have hA_eq_frac : A_real = (1 - wr) / (1 + wr) := by
    rw [show A_real = K * (1 - wr) ^ 2 from rfl, hK_eq]
    have hsq : 1 - wr ^ 2 = (1 - wr) * (1 + wr) := by ring
    rw [hsq]; field_simp [h1m_pos.ne', h1p_pos.ne']
  have hA_pos : 0 < A_real := by rw [hA_eq_frac]; exact div_pos h1m_pos h1p_pos
  have h_eq : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (1 / 2)).re =
        (((n : ℝ) * (K * ((Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - 1) *
              (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) + 1 - 2 * wr)))) *
            ((Real.exp 1 - 1) / ((n : ℝ) * (Real.exp ((1 : ℝ) / (n : ℝ)) - 1))) +
          (1 - K * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - wr) ^ 2 *
            Real.exp (((n : ℝ) - 1) / (n : ℝ))) -
          (1 - A_real) * ((Real.exp 1 - 1) / ((n : ℝ) * (Real.exp ((1 : ℝ) / (n : ℝ)) - 1)))) /
          (A_real + (1 - A_real) / (n : ℝ)) := by
    refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hnorm_zeta : ‖(ζ : ℂ) - starRingEnd ℂ lam‖ = |1 - wr| := by
      have hfac : (ζ : ℂ) - starRingEnd ℂ lam = (ζ : ℂ) * (1 - (wr : ℂ)) := by
        rw [← hw_eq]
        have hc : starRingEnd ℂ w = w := by rw [hw_eq, Complex.conj_ofReal]
        dsimp [w] at hc ⊢
        calc
          (ζ : ℂ) - starRingEnd ℂ lam =
              (ζ : ℂ) - ((ζ : ℂ) * starRingEnd ℂ (ζ : ℂ)) * starRingEnd ℂ lam := by
            rw [mul_comm (ζ : ℂ), conj_zeta_mul_zeta_cb, one_mul]
          _ = (ζ : ℂ) * (1 - starRingEnd ℂ (lam * (ζ : ℂ))) := by rw [map_mul]; ring
          _ = (ζ : ℂ) * (1 - lam * (ζ : ℂ)) := by rw [hc]
      rw [hfac, norm_mul, Circle.norm_coe, one_mul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_real, Real.norm_eq_abs]
    have hnorm_zeta_sq : ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 = (1 - wr) ^ 2 := by
      rw [hnorm_zeta, sq_abs]
    have hD_eq : opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) =
        ((n : ℝ) * A_real + (1 - A_real) : ℝ) := by
      rw [opucReproKernel_poissonKernelCircleMeasure_self_circle_eq_ofReal_cb hlam1 hn ζ,
        hnorm_zeta_sq]
      dsimp [A_real, K]; push_cast; ring
    have hx_eq :
        Complex.exp ((starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) / (n : ℂ)) =
          (Real.exp (1 / (n : ℝ)) : ℂ) := by
      rw [Complex.conj_ofReal, ← Complex.ofReal_add, show (1 / 2 : ℝ) + 1 / 2 = 1 by ring,
        ← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_exp]
    have hx_ne : Real.exp (1 / (n : ℝ)) ≠ 1 := (Real.one_lt_exp_iff.mpr (by positivity)).ne'
    have hS_real : ∑ k ∈ Finset.range n, (Real.exp (1 / (n : ℝ))) ^ k =
        (Real.exp 1 - 1) / (Real.exp (1 / (n : ℝ)) - 1) := by
      have hgeom := geom_sum_mul_neg (Real.exp (1 / (n : ℝ))) n
      have hpow : Real.exp (1 / (n : ℝ)) ^ n = Real.exp 1 := by
        rw [← Real.exp_nat_mul]; congr 1; field_simp [hn_pos.ne']
      rw [hpow] at hgeom
      have hsub_ne : Real.exp (1 / (n : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hx_ne
      rw [eq_div_iff hsub_ne]; linarith
    let S_real : ℝ := (Real.exp 1 - 1) / (Real.exp (1 / (n : ℝ)) - 1)
    have hS_eq : ∑ k ∈ Finset.range n,
        (Complex.exp ((starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ)) / (n : ℂ))) ^ k =
        (S_real : ℂ) := by
      rw [hx_eq]; dsimp [S_real]; rw [← hS_real]; push_cast; rfl
    have hx_pow_eq : (Real.exp (1 / (n : ℝ))) ^ (n - 1) =
        Real.exp (((n : ℝ) - 1) / (n : ℝ)) := by
      rw [← Real.exp_nat_mul, Nat.cast_sub hn]; congr 1; ring
    let B_real : ℝ := K * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - wr) ^ 2
    have hB_eq : (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ *
        ((Complex.exp (starRingEnd ℂ ((1 / 2 : ℝ) : ℂ) / (n : ℂ)) - w) *
          (Complex.exp (((1 / 2 : ℝ) : ℂ) / (n : ℂ)) - starRingEnd ℂ w)) = (B_real : ℂ) := by
      have hexp1 : Complex.exp (((1 / 2 : ℝ) : ℂ) / (n : ℂ)) =
          (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_exp]
      rw [Complex.conj_ofReal, hexp1, hw_eq, Complex.conj_ofReal]
      dsimp [B_real, K]; push_cast; ring
    have hA_eq : (1 - (‖lam‖ : ℂ) ^ 2)⁻¹ * ((‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 : ℝ) : ℂ) =
        (A_real : ℂ) := by
      rw [hnorm_zeta_sq]; dsimp [A_real, K]; push_cast; rfl
    have hdelta := poissonExampleDeltaℂ_identity hlam1 ζ hn ((1 / 2 : ℝ) : ℂ) ((1 / 2 : ℝ) : ℂ)
    dsimp only at hdelta
    rw [← poissonExampleDelta_eq_complex, hD_eq, hS_eq, hx_eq, hB_eq, hA_eq] at hdelta
    have hpow_cast : ((Real.exp (1 / (n : ℝ)) : ℂ) ^ (n - 1)) =
        ((Real.exp (((n : ℝ) - 1) / (n : ℝ)) : ℝ) : ℂ) := by
      rw [← hx_pow_eq]; push_cast; rfl
    rw [hpow_cast] at hdelta
    have h_all_real : poissonExampleDelta lam ζ n (1 / 2) (1 / 2) =
        ((((n : ℝ) * (B_real - A_real) * S_real +
            (n : ℝ) * (1 - B_real * Real.exp (((n : ℝ) - 1) / (n : ℝ))) -
            (1 - A_real) * S_real) /
          ((n : ℝ) * ((n : ℝ) * A_real + (1 - A_real))) : ℝ) : ℂ) := by
      rw [hdelta]; push_cast; rfl
    rw [h_all_real, Complex.ofReal_re]
    have hBA_diff : B_real - A_real =
        K * ((Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - 1) *
          (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) + 1 - 2 * wr)) := by
      dsimp [B_real, A_real]; ring
    have hS_div : S_real / (n : ℝ) =
        (Real.exp 1 - 1) / ((n : ℝ) * (Real.exp ((1 : ℝ) / (n : ℝ)) - 1)) := by
      dsimp [S_real]; rw [div_div, mul_comm _ (n : ℝ)]
    have hD_pos : 0 < (n : ℝ) * A_real + (1 - A_real) := by
      have : (n : ℝ) * A_real + (1 - A_real) = 1 + ((n : ℝ) - 1) * A_real := by ring
      have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
        have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      nlinarith
    have hx_sub_ne : Real.exp (1 / (n : ℝ)) - 1 ≠ 0 := sub_ne_zero.mpr hx_ne
    rw [← hS_div, ← hBA_diff]; dsimp [B_real]; field_simp [hn_pos.ne', hD_pos.ne', hx_sub_ne]
  refine Tendsto.congr' (EventuallyEq.symm h_eq) ?_
  have ht_half := tendsto_nat_mul_exp_sub_one_cb (1 / 2)
  have ht1 := tendsto_nat_mul_exp_sub_one_cb 1
  have hexp_half : Tendsto (fun n : ℕ ↦ Real.exp ((1 / 2 : ℝ) / (n : ℝ))) atTop (𝓝 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp h0
  have hexp1_tail : Tendsto (fun n : ℕ ↦ Real.exp (((n : ℝ) - 1) / (n : ℝ)))
      atTop (𝓝 (Real.exp 1)) := by
    have harg : Tendsto (fun n : ℕ ↦ ((n : ℝ) - 1) / (n : ℝ)) atTop (𝓝 1) := by
      have hsub : ∀ᶠ n : ℕ in atTop, ((n : ℝ) - 1) / (n : ℝ) = 1 - ((n : ℝ))⁻¹ :=
        Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          field_simp [hn0]⟩
      refine Tendsto.congr' (EventuallyEq.symm hsub) ?_
      simpa using tendsto_const_nhds.sub tendsto_nat_inv_cb
    exact (Real.continuous_exp.tendsto 1).comp harg
  let L : ℝ := Real.exp 1 - 1
  have hS : Tendsto (fun n : ℕ ↦
      (Real.exp 1 - 1) / ((n : ℝ) * (Real.exp ((1 : ℝ) / (n : ℝ)) - 1))) atTop (𝓝 L) := by
    have ht : Tendsto (fun n : ℕ ↦
        (Real.exp 1 - 1) / ((n : ℝ) * (Real.exp ((1 : ℝ) / (n : ℝ)) - 1))) atTop
        (𝓝 ((Real.exp 1 - 1) / 1)) :=
      (tendsto_const_nhds (x := Real.exp 1 - 1)).div ht1 one_ne_zero
    simpa [L] using ht
  have hBA : Tendsto (fun n : ℕ ↦ (n : ℝ) * (K * ((Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - 1) *
      (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) + 1 - 2 * wr))))
      atTop (𝓝 (K * ((1 / 2 : ℝ) * (1 + 1 - 2 * wr)))) := by
    have hrw : (fun n : ℕ ↦ (n : ℝ) * (K * ((Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - 1) *
        (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) + 1 - 2 * wr)))) =
        fun n : ℕ ↦ K * (((n : ℝ) * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - 1)) *
          (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) + 1 - 2 * wr)) := by ext n; ring
    rw [hrw]
    exact (tendsto_const_nhds (x := K)).mul
      (ht_half.mul ((hexp_half.add (tendsto_const_nhds (x := (1 : ℝ)))).sub
        (tendsto_const_nhds (x := 2 * wr))))
  have hBtail : Tendsto (fun n : ℕ ↦
      1 - K * (Real.exp ((1 / 2 : ℝ) / (n : ℝ)) - wr) ^ 2 *
        Real.exp (((n : ℝ) - 1) / (n : ℝ)))
      atTop (𝓝 (1 - K * (1 - wr) ^ 2 * Real.exp 1)) :=
    (tendsto_const_nhds (x := (1 : ℝ))).sub
      (((tendsto_const_nhds (x := K)).mul
        ((hexp_half.sub (tendsto_const_nhds (x := wr))).pow 2)).mul hexp1_tail)
  have hden : Tendsto (fun n : ℕ ↦ A_real + (1 - A_real) / (n : ℝ)) atTop (𝓝 A_real) := by
    simpa [div_eq_mul_inv] using
      (tendsto_const_nhds (x := A_real)).add
        ((tendsto_const_nhds (x := 1 - A_real)).mul tendsto_nat_inv_cb)
  have hlim := (((hBA.mul hS).add hBtail).sub
    ((tendsto_const_nhds (x := 1 - A_real)).mul hS)).div hden hA_pos.ne'
  have hlim_eq :
      (K * ((1 / 2 : ℝ) * (1 + 1 - 2 * wr)) * L + (1 - K * (1 - wr) ^ 2 * Real.exp 1) -
          (1 - A_real) * L) / A_real =
        (lam * (ζ : ℂ)).re * (3 - Real.exp 1) / (1 - (lam * (ζ : ℂ)).re) := by
    have hE1 : Real.exp 1 = L + 1 := by dsimp [L]; ring
    change (K * ((1 / 2 : ℝ) * (1 + 1 - 2 * wr)) * L + (1 - K * (1 - wr) ^ 2 * Real.exp 1) -
        (1 - A_real) * L) / A_real = wr * (3 - Real.exp 1) / (1 - wr)
    rw [hA_eq_frac, hK_eq, hE1]
    have h1m2 : 1 - wr ^ 2 = (1 - wr) * (1 + wr) := by ring
    rw [h1m2]; field_simp [h1m_pos.ne', h1p_pos.ne']; ring
  rwa [hlim_eq] at hlim

private lemma poissonExampleDelta_half_lower_witness {lam : ℂ} (hlam0 : lam ≠ 0)
    (hlam1 : ‖lam‖ < 1) (ζ : Circle) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∃ N₁ : ℕ, 1 ≤ N₁ ∧ ∀ n : ℕ, N₁ ≤ n →
      ∃ u v : ℝ, |u| ≤ 1 / 2 ∧ |v| ≤ 1 / 2 ∧ c₁ / (n : ℝ) ≤ ‖poissonExampleDelta lam ζ n u v‖ := by
  let w : ℂ := lam * (ζ : ℂ)
  have hw_ne : w ≠ 0 := mul_ne_zero hlam0 ζ.coe_ne_zero
  have hw_norm : ‖w‖ = ‖lam‖ := by rw [norm_mul, Circle.norm_coe, mul_one]
  by_cases him : w.im ≠ 0
  · have ht := (tendsto_mul_poissonExampleDelta_half_neg_half_im hlam1 ζ).abs
    let L : ℝ := |-w.im / ‖1 - w‖ ^ 2|
    have h1w_ne : ‖1 - w‖ ≠ 0 := by
      have hle : 1 - ‖lam‖ ≤ ‖1 - w‖ := by
        have := norm_sub_norm_le (1 : ℂ) w; rwa [norm_one, hw_norm] at this
      linarith
    have hL_pos : 0 < L :=
      abs_pos.mpr (div_ne_zero (neg_ne_zero.mpr him) (pow_ne_zero 2 h1w_ne))
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (L / 2) (half_pos hL_pos)
    refine ⟨L / 2, half_pos hL_pos, max N₁ 1, le_max_right _ _, fun n hn ↦ ?_⟩
    refine ⟨1 / 2, -1 / 2, by norm_num, by norm_num, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      ((le_max_right N₁ 1).trans hn))
    have hdist := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist
    have hge : L / 2 ≤ |(n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (-1 / 2)).im| := by linarith
    have him_le : |(n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (-1 / 2)).im| ≤
        (n : ℝ) * ‖poissonExampleDelta lam ζ n (1 / 2) (-1 / 2)‖ := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) hn_pos.le
    rw [div_le_iff₀ hn_pos]; linarith
  · push Not at him
    have hwr_ne : w.re ≠ 0 := fun hre ↦ hw_ne (Complex.ext hre him)
    have hwr_lt : |w.re| < 1 := by
      have : |w.re| = ‖w‖ := by
        have hw_eq : w = (w.re : ℂ) := Complex.ext rfl him
        calc |w.re| = ‖(w.re : ℂ)‖ := (Complex.norm_real _).symm
          _ = ‖w‖ := by rw [← hw_eq]
      linarith
    have h1m_ne : 1 - w.re ≠ 0 := by linarith [(abs_lt.mp hwr_lt).2]
    have hexp_ne : 3 - Real.exp 1 ≠ 0 := by linarith [Real.exp_one_lt_three]
    have ht := (tendsto_mul_poissonExampleDelta_half_half_re hlam1 him).abs
    let L : ℝ := |w.re * (3 - Real.exp 1) / (1 - w.re)|
    have hL_pos : 0 < L := abs_pos.mpr (div_ne_zero (mul_ne_zero hwr_ne hexp_ne) h1m_ne)
    obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (L / 2) (half_pos hL_pos)
    refine ⟨L / 2, half_pos hL_pos, max N₁ 1, le_max_right _ _, fun n hn ↦ ?_⟩
    refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, ?_⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le zero_lt_one
      ((le_max_right N₁ 1).trans hn))
    have hdist := hN₁ n ((le_max_left N₁ 1).trans hn)
    rw [Real.dist_eq, abs_lt] at hdist
    have hge : L / 2 ≤ |(n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (1 / 2)).re| := by linarith
    have hre_le : |(n : ℝ) * (poissonExampleDelta lam ζ n (1 / 2) (1 / 2)).re| ≤
        (n : ℝ) * ‖poissonExampleDelta lam ζ n (1 / 2) (1 / 2)‖ := by
      rw [abs_mul, abs_of_pos hn_pos]
      exact mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) hn_pos.le
    rw [div_le_iff₀ hn_pos]; linarith

/-- Euclidean closed-ball `1 / n` asymptotics for the Poisson-kernel universality remainder:
for `lam ≠ 0` with `‖lam‖ < 1` and `ζ : Circle`,
`sup_{z₁, z₂ ∈ closedBall ζ (1 / n)}`
`‖k_{μ,n}(z₁, z₂) / k_{μ,n}(ζ, ζ) - freeReproKernelRatio n z₁ z₂‖`
is comparable to `1 / n` for all sufficiently large `n`. -/
theorem poissonExample_closedBall_sup_asymp {lam : ℂ} (hlam0 : lam ≠ 0) (hlam1 : ‖lam‖ < 1)
    (ζ : Circle) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
      c₁ / (n : ℝ) ≤
          sSup {r : ℝ | ∃ z₁ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)),
            ∃ z₂ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)),
            r = ‖opucReproKernel (poissonKernelCircleMeasure lam) n z₁ z₂ /
                opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
              freeReproKernelRatio n z₁ z₂‖} ∧
        sSup {r : ℝ | ∃ z₁ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)),
            ∃ z₂ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)),
            r = ‖opucReproKernel (poissonKernelCircleMeasure lam) n z₁ z₂ /
                opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
              freeReproKernelRatio n z₁ z₂‖} ≤
          c₂ / (n : ℝ) := by
  obtain ⟨c₂, hc₂, hupper⟩ :=
    norm_poissonExampleDeltaℂ_le_of_radius hlam1 ζ (by norm_num : (1 : ℝ) ≤ 2)
  obtain ⟨c₁, hc₁, N₁, hN₁_ge, hlow⟩ := poissonExampleDelta_half_lower_witness hlam0 hlam1 ζ
  refine ⟨c₁, c₂, hc₁, hc₂, max N₁ 2, fun n hn ↦ ?_⟩
  have hn2 : 2 ≤ n := (le_max_right N₁ 2).trans hn
  have hn1 : 1 ≤ n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  let S : Set ℝ :=
    {r : ℝ | ∃ z₁ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)),
      ∃ z₂ ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)),
      r = ‖opucReproKernel (poissonKernelCircleMeasure lam) n z₁ z₂ /
          opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
        freeReproKernelRatio n z₁ z₂‖}
  have hmem_err : ∀ {z : ℂ}, z ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) →
      ∃ u : ℂ, ‖u‖ ≤ 2 ∧ (ζ : ℂ) * Complex.exp (u / (n : ℂ)) = z := by
    intro z hz
    rw [mem_closedBall, dist_eq_norm] at hz
    let h : ℂ := starRingEnd ℂ (ζ : ℂ) * z - 1
    have hh_le : ‖h‖ ≤ 1 / (n : ℝ) := by
      have hfac : h = starRingEnd ℂ (ζ : ℂ) * (z - (ζ : ℂ)) := by
        dsimp [h]; rw [mul_sub, conj_zeta_mul_zeta_cb]
      rw [hfac, norm_mul, Complex.norm_conj, Circle.norm_coe, one_mul]; exact hz
    have hh_half : ‖h‖ ≤ 1 / 2 :=
      hh_le.trans (div_le_div_of_nonneg_left zero_le_one two_pos (by exact_mod_cast hn2))
    let u : ℂ := (n : ℂ) * Complex.log (1 + h)
    refine ⟨u, ?_, ?_⟩
    · have hlog_le : ‖Complex.log (1 + h)‖ ≤ 2 * ‖h‖ := by
        have hlt1 : ‖h‖ < 1 := hh_half.trans_lt (by norm_num)
        have h1 := Complex.norm_log_one_add_le hlt1
        have hinv_le : (1 - ‖h‖)⁻¹ ≤ 2 := by
          rw [inv_le_iff_one_le_mul₀ (by linarith)]; linarith
        have hsq_le : ‖h‖ ^ 2 * (1 - ‖h‖)⁻¹ / 2 ≤ ‖h‖ := by
          nlinarith [norm_nonneg h, sq_nonneg ‖h‖]
        linarith
      rw [show ‖u‖ = (n : ℝ) * ‖Complex.log (1 + h)‖ by
        dsimp [u]; rw [norm_mul, Complex.norm_natCast]]
      calc (n : ℝ) * ‖Complex.log (1 + h)‖
          ≤ (n : ℝ) * (2 * ‖h‖) := mul_le_mul_of_nonneg_left hlog_le hn_pos.le
        _ ≤ (n : ℝ) * (2 * (1 / (n : ℝ))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh_le zero_le_two) hn_pos.le
        _ = 2 := by field_simp [hn_pos.ne']
    · have h1h_ne : 1 + h ≠ 0 := by
        intro h0
        have h1 : ‖h‖ = 1 := by rw [show h = -1 by linear_combination h0, norm_neg, norm_one]
        linarith
      rw [show u / (n : ℂ) = Complex.log (1 + h) by
          dsimp [u]; exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        Complex.exp_log h1h_ne]
      dsimp [h]
      rw [show (1 : ℂ) + (starRingEnd ℂ (ζ : ℂ) * z - 1) = starRingEnd ℂ (ζ : ℂ) * z by ring,
        ← mul_assoc, mul_comm (ζ : ℂ), conj_zeta_mul_zeta_cb, one_mul]
  have hupper_set : ∀ r ∈ S, r ≤ c₂ / (n : ℝ) := by
    rintro r ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hmem_err hz₁
    obtain ⟨v, hv, rfl⟩ := hmem_err hz₂
    exact hupper n (by simpa using hn2) u v hu hv
  have hS_ne : S.Nonempty :=
    ⟨‖opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) /
        opucReproKernel (poissonKernelCircleMeasure lam) n (ζ : ℂ) (ζ : ℂ) -
      freeReproKernelRatio n (ζ : ℂ) (ζ : ℂ)‖,
      (ζ : ℂ), mem_closedBall_self (by positivity),
      (ζ : ℂ), mem_closedBall_self (by positivity), rfl⟩
  have hS_bdd : BddAbove S := ⟨c₂ / (n : ℝ), hupper_set⟩
  have hsup_le : sSup S ≤ c₂ / (n : ℝ) := csSup_le hS_ne hupper_set
  obtain ⟨u₀, v₀, hu₀, hv₀, hle⟩ := hlow n ((le_max_left N₁ 2).trans hn)
  have hexp_mem : ∀ {w : ℝ}, |w| ≤ 1 / 2 →
      (ζ : ℂ) * Complex.exp ((w : ℂ) / (n : ℂ)) ∈ closedBall (ζ : ℂ) (1 / (n : ℝ)) := by
    intro w hw
    rw [mem_closedBall, dist_eq_norm,
      show (ζ : ℂ) * Complex.exp ((w : ℂ) / (n : ℂ)) - (ζ : ℂ) =
        (ζ : ℂ) * (Complex.exp ((w : ℂ) / (n : ℂ)) - 1) by ring,
      norm_mul, Circle.norm_coe, one_mul]
    have hw_div : ‖(w : ℂ) / (n : ℂ)‖ ≤ 1 / (2 * (n : ℝ)) := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast]
      calc |w| / (n : ℝ) ≤ (1 / 2) / (n : ℝ) := div_le_div_of_nonneg_right hw hn_pos.le
        _ = 1 / (2 * (n : ℝ)) := by ring
    have hw1 : ‖(w : ℂ) / (n : ℂ)‖ ≤ 1 := hw_div.trans (by
      rw [div_le_one (by positivity)]; linarith [show (2 : ℝ) ≤ n by exact_mod_cast hn2])
    calc ‖Complex.exp ((w : ℂ) / (n : ℂ)) - 1‖
        ≤ 2 * ‖(w : ℂ) / (n : ℂ)‖ := Complex.norm_exp_sub_one_le hw1
      _ ≤ 2 * (1 / (2 * (n : ℝ))) := mul_le_mul_of_nonneg_left hw_div zero_le_two
      _ = 1 / (n : ℝ) := by field_simp [hn_pos.ne']
  have hsup_ge : c₁ / (n : ℝ) ≤ sSup S :=
    hle.trans (le_csSup hS_bdd ⟨(ζ : ℂ) * Complex.exp ((u₀ : ℂ) / (n : ℂ)), hexp_mem hu₀,
      (ζ : ℂ) * Complex.exp ((v₀ : ℂ) / (n : ℂ)), hexp_mem hv₀, rfl⟩)
  exact ⟨hsup_ge, hsup_le⟩

/-! ### Section 4 Errata Counterexamples -/

/-- Counterexample to the missing `k = 0` reproducing-kernel formula: for `lam = 1 / 2`, `n = 1`,
`z = 2`, the true diagonal reproducing kernel equals `1`, whereas the shifted formula without the
`k = 0` correction evaluates to `3 / 4 ≠ 1`. -/
theorem erratum_line652_kernel_formula :
    opucReproKernel (poissonKernelCircleMeasure (1 / 2)) 1 2 2 = 1 ∧
      (‖(2 : ℂ) - starRingEnd ℂ (1 / 2)‖ ^ 2 /
          (‖(2 : ℂ)‖ ^ 2 * (1 - ‖(1 / 2 : ℂ)‖ ^ 2))) *
        ((1 - ‖(2 : ℂ)‖ ^ (2 * 1)) / (1 - ‖(2 : ℂ)‖ ^ 2)) = (3 / 4 : ℝ) ∧
      (((‖(2 : ℂ) - starRingEnd ℂ (1 / 2)‖ ^ 2 /
            (‖(2 : ℂ)‖ ^ 2 * (1 - ‖(1 / 2 : ℂ)‖ ^ 2))) *
          ((1 - ‖(2 : ℂ)‖ ^ (2 * 1)) / (1 - ‖(2 : ℂ)‖ ^ 2)) : ℝ) : ℂ) ≠
        opucReproKernel (poissonKernelCircleMeasure (1 / 2)) 1 2 2 := by
  have hlam : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have hk : opucReproKernel (poissonKernelCircleMeasure (1 / 2)) 1 2 2 = 1 := by
    rw [opucReproKernel_poissonKernelCircleMeasure hlam le_rfl]
    simp
  have hrhs : (‖(2 : ℂ) - starRingEnd ℂ (1 / 2)‖ ^ 2 /
        (‖(2 : ℂ)‖ ^ 2 * (1 - ‖(1 / 2 : ℂ)‖ ^ 2))) *
      ((1 - ‖(2 : ℂ)‖ ^ (2 * 1)) / (1 - ‖(2 : ℂ)‖ ^ 2)) = (3 / 4 : ℝ) := by
    have hconj : starRingEnd ℂ (1 / 2 : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.conj_ofReal]
    have h1 : (‖(2 : ℂ) - starRingEnd ℂ (1 / 2)‖ : ℝ) = 3 / 2 := by
      have hsub : (2 : ℂ) - starRingEnd ℂ (1 / 2) = ((3 / 2 : ℝ) : ℂ) := by
        rw [hconj]; norm_num
      rw [hsub, Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    have h2 : (‖(1 / 2 : ℂ)‖ : ℝ) = 1 / 2 := by norm_num
    have h3 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
    rw [h1, h2, h3]
    norm_num
  refine ⟨hk, hrhs, ?_⟩
  rw [hk, hrhs]
  norm_num

/-- Counterexample showing `‖z - conj lam‖ ^ 2 - ‖z‖ ^ 2 * ‖ζ - conj lam‖ ^ 2` can be strictly
negative for `lam ≠ 0`, `‖lam‖ < 1`, and `‖z‖ < 1`: at `lam = 1 / 2`, `ζ = 1`, `z = 9 / 10`. -/
theorem erratum_line666_norm_sq_sub_neg :
    let lam : ℂ := 1 / 2
    let ζ : Circle := 1
    let z : ℂ := 9 / 10
    lam ≠ 0 ∧ ‖lam‖ < 1 ∧ 0 < 1 - ‖z‖ ∧
      ‖z - starRingEnd ℂ lam‖ ^ 2 - ‖z‖ ^ 2 * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 < 0 := by
  let lam : ℂ := 1 / 2
  let ζ : Circle := 1
  let z : ℂ := 9 / 10
  have h1 : lam ≠ 0 := by norm_num [lam]
  have h2 : ‖lam‖ < 1 := by norm_num [lam]
  have h3 : 0 < 1 - ‖z‖ := by norm_num [z]
  have hconj : starRingEnd ℂ lam = 1 / 2 := by
    dsimp [lam]
    rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_div, Complex.conj_ofReal]
  have h4 : ‖z - starRingEnd ℂ lam‖ ^ 2 - ‖z‖ ^ 2 * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 < 0 := by
    have ha : z - starRingEnd ℂ lam = ((2 / 5 : ℝ) : ℂ) := by rw [hconj]; norm_num [z]
    have hb : (ζ : ℂ) - starRingEnd ℂ lam = ((1 / 2 : ℝ) : ℂ) := by rw [hconj]; norm_num [ζ]
    have hc : ‖z‖ = 9 / 10 := by norm_num [z]
    rw [ha, hb, hc, Complex.norm_real, Complex.norm_real]
    norm_num
  exact ⟨h1, h2, h3, h4⟩

/-- Counterexample showing `‖z_n - conj lam‖ ^ 2 - ‖z_n‖ ^ 2 * ‖ζ - conj lam‖ ^ 2` can decay as
`O(n⁻²)` rather than `≳ (1 - ‖z_n‖ ^ 2) ‖lam‖ ^ 2`: at `lam = (1 + I) / 2`, `ζ = 1`, and
`z_n = 1 - 1 / n` (`n ≥ 2`), the difference equals `(1 / 2) * n ^ (-2)`. -/
theorem erratum_line666_re_match_sq_decay {n : ℕ} (hn : 2 ≤ n) :
    let lam : ℂ := (1 + Complex.I) / 2
    let ζ : Circle := 1
    let z : ℂ := 1 - 1 / (n : ℂ)
    lam ≠ 0 ∧ ‖lam‖ < 1 ∧ ‖z‖ < 1 ∧
      ‖z - starRingEnd ℂ lam‖ ^ 2 - ‖z‖ ^ 2 * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 =
        (1 / 2 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
  let lam : ℂ := (1 + Complex.I) / 2
  let ζ : Circle := 1
  let z : ℂ := 1 - 1 / (n : ℂ)
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_ge : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hlam0 : lam ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    simp [lam] at hre
  have hlam_sq : ‖lam‖ ^ 2 = 1 / 2 := by
    rw [← Complex.normSq_eq_norm_sq]
    simp [lam, Complex.normSq_apply]
    norm_num
  have hlam1 : ‖lam‖ < 1 :=
    lt_of_pow_lt_pow_left₀ 2 zero_le_one (by rw [hlam_sq]; norm_num)
  have hz_eq : z = ((1 - 1 / (n : ℝ) : ℝ) : ℂ) := by dsimp [z]; push_cast; rfl
  have hz_nonneg : 0 ≤ 1 - 1 / (n : ℝ) := by
    have : 1 / (n : ℝ) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) hn_ge
    linarith
  have hz_norm : ‖z‖ = 1 - 1 / (n : ℝ) := by
    rw [hz_eq, Complex.norm_real, Real.norm_of_nonneg hz_nonneg]
  have hz1 : ‖z‖ < 1 := by
    rw [hz_norm]
    have : 0 < 1 / (n : ℝ) := by positivity
    linarith
  have hconj : starRingEnd ℂ lam = (1 - Complex.I) / 2 := by
    dsimp [lam]
    rw [map_div₀, map_add, map_one, Complex.conj_I, ← Complex.ofReal_ofNat, Complex.conj_ofReal]
    ring
  have hdiff :
      ‖z - starRingEnd ℂ lam‖ ^ 2 - ‖z‖ ^ 2 * ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 =
        (1 / 2 : ℝ) * (n : ℝ) ^ (-2 : ℤ) := by
    have h1 : ‖z - starRingEnd ℂ lam‖ ^ 2 = (1 / 2 - 1 / (n : ℝ)) ^ 2 + 1 / 4 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hconj]
      have hre : (z - (1 - Complex.I) / 2).re = 1 / 2 - 1 / (n : ℝ) := by
        rw [hz_eq]
        simp
        ring
      have him : (z - (1 - Complex.I) / 2).im = 1 / 2 := by
        rw [hz_eq]
        simp
        norm_num
      rw [hre, him]
      ring
    have h2 : ‖(ζ : ℂ) - starRingEnd ℂ lam‖ ^ 2 = 1 / 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hconj]
      simp [ζ]
      norm_num
    rw [h1, h2, hz_norm, zpow_neg, zpow_two]
    field_simp [hn_pos.ne']
    ring
  exact ⟨hlam0, hlam1, hz1, hdiff⟩

/-- Counterexample showing the constant `1` upper bound `≤ 1 / n` fails: for `lam = 1 / 2` and
`ζ = 1`, `(n : ℝ) * (poissonExampleDelta (1 / 2) 1 n 1 1).re → 2`, so both `1 / n < ‖δ_n(1, 1)‖`
and `1 / n < sup_{|u|, |v| ≤ 1} ‖δ_n(u, v)‖` for all sufficiently large `n`. -/
theorem erratum_line721_poissonExampleDelta_gt_inv :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (poissonExampleDelta (1 / 2) 1 n 1 1).re) atTop (𝓝 2) ∧
      ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n →
        1 / (n : ℝ) < ‖poissonExampleDelta (1 / 2) 1 n 1 1‖ ∧
          1 / (n : ℝ) < sSup {r : ℝ | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧
            r = ‖poissonExampleDelta (1 / 2) 1 n u v‖} := by
  have hlam1 : ‖(1 / 2 : ℂ)‖ < 1 := by norm_num
  have him : ((1 / 2 : ℂ) * ((1 : Circle) : ℂ)).im = 0 := by simp
  have hre : ((1 / 2 : ℂ) * ((1 : Circle) : ℂ)).re = 1 / 2 := by simp
  have ht := tendsto_mul_poissonExampleDelta_one_one_re hlam1 him
  rw [hre] at ht
  have hlim : 2 * (1 / 2 : ℝ) / (1 - 1 / 2) = 2 := by norm_num
  rw [hlim] at ht
  refine ⟨ht, ?_⟩
  obtain ⟨c₂, _, hupper⟩ := norm_poissonExampleDelta_le hlam1 1
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp ht) (1 / 2) (by norm_num)
  refine ⟨max N₁ 1, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := (le_max_right N₁ 1).trans hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
  have hdist := hN₁ n ((le_max_left N₁ 1).trans hn)
  rw [Real.dist_eq, abs_lt] at hdist
  have hgt : 1 < (n : ℝ) * (poissonExampleDelta (1 / 2) 1 n 1 1).re := by linarith
  have hle : (n : ℝ) * (poissonExampleDelta (1 / 2) 1 n 1 1).re ≤
      (n : ℝ) * ‖poissonExampleDelta (1 / 2) 1 n 1 1‖ :=
    mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hn_pos.le
  have hlt : 1 / (n : ℝ) < ‖poissonExampleDelta (1 / 2) 1 n 1 1‖ := by
    rw [div_lt_iff₀ hn_pos]
    linarith
  let S : Set ℝ :=
    {r : ℝ | ∃ u v : ℝ, |u| ≤ 1 ∧ |v| ≤ 1 ∧ r = ‖poissonExampleDelta (1 / 2) 1 n u v‖}
  have hS_bdd : BddAbove S := by
    refine ⟨c₂ / (n : ℝ), ?_⟩
    rintro r ⟨u, v, hu, hv, rfl⟩
    exact hupper n hn1 u v hu hv
  have hsup : 1 / (n : ℝ) < sSup S :=
    lt_of_lt_of_le hlt (le_csSup hS_bdd ⟨1, 1, by norm_num, by norm_num, rfl⟩)
  exact ⟨hlt, hsup⟩

end Papers.arxiv_2306_13722
end
