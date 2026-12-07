/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Esmaily, Dongjie Jia,
   "Stabilized finite element methods for the time-spectral convection-diffusion equation",
   arXiv:2305.12038 (v4), https://arxiv.org/abs/2305.12038v4. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_12038.Asymptotics1DConvective
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Appendix D (Diffusive Limit): Diffusive Asymptotics and Cross-Term Analysis of $\hat{\omega}$

This module formalizes the diffusive-limit ($\alpha \to 0$) asymptotic expansions and cross-term
analysis (–) from Appendix D of Esmaily and Jia
(`arXiv:2305.12038v4`), building on `Papers.arxiv_2305_12038.Asymptotics1DConvective`.

## Main declarations

* Diffusive limit and cross-term analysis (`C4`–`C6`): `asympGamma_asymptotic_nhds_zero`,
  `cosh_sqrt_six_I_mul_eq_tsum`, `cosh_asympGamma_joint_bound`,
  `cosh_asympGamma_joint_bound_sub_cross`, `cosh_asympGamma_joint_bound_of_sq_le_cube`,
  `cosh_asympGamma_c5_cross_term_counterexample`, `cosh_asympGamma_asymptotic_nhds_zero`,
  `cosh_sqrt_six_I_mul_asymptotic_nhds_zero`, `asympOmegaHatExact_asymptotic_nhds_zero`,
  `asympOmegaHatExact_zero_coeff_asymptotic_nhds_zero`.

## Source correspondence

* `main.tex` (`arXiv:2305.12038v4`, Appendix D):
  * –: `asympGamma_asymptotic_nhds_zero`, `cosh_sqrt_six_I_mul_eq_tsum`,
    `cosh_asympGamma_joint_bound`, `cosh_asympGamma_joint_bound_sub_cross`,
    `cosh_asympGamma_joint_bound_of_sq_le_cube`, `cosh_asympGamma_c5_cross_term_counterexample`,
    `cosh_asympGamma_asymptotic_nhds_zero`, `cosh_sqrt_six_I_mul_asymptotic_nhds_zero`,
    `asympOmegaHatExact_asymptotic_nhds_zero`,
    `asympOmegaHatExact_zero_coeff_asymptotic_nhds_zero`.

## Formalization Notes

* Equation `C5` (`main.tex` line 1297) writes
  $\cosh\gamma = 1 + 3i\beta + \frac{\alpha^2}{2} - \frac{3\beta^2}{2} - \frac{3i\beta^3}{10} +
  \mathcal{O}(\beta^4) + \mathcal{O}(\alpha^4)$. Expanding $(\alpha^2 + 6i\beta)^2 / 24$ produces an
  additional cross-term $\frac{i}{2}\alpha^2\beta$ which is not $\mathcal{O}(\alpha^4 + \beta^4)$
  uniformly on $|\alpha|, |\beta| \le 1$ (refuted along $\alpha = \beta \to 0$ in
  `cosh_asympGamma_c5_cross_term_counterexample`); it is bounded by $\mathcal{O}(\alpha^2|\beta| +
  \alpha^4 + \beta^4)$, and becomes $\mathcal{O}(\alpha^4 + \beta^4)$ when $\alpha^2 \le
  |\beta|^3$ (refining line 1290's $\alpha \ll \beta$). When substituted into `asympOmegaHatExact`,
  this cross-term cancels against the leading expansion of $\alpha / \sinh\alpha$, leaving
  $\mathcal{O}(\alpha^2|\beta| + \alpha^4 + |\beta|^3)$ (where line 1303 omits the $\beta$-series
  truncation remainder).
-/

public section

noncomputable section

open Asymptotics Filter
open scoped Topology

namespace Papers.arxiv_2305_12038

/-! ### 1. Diffusive-Limit Asymptotics (`α → 0`) and Cross-Term Analysis -/

section AppendixDDiffusive

private lemma norm_cosh_sub_one_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.cosh z - 1‖ ≤ ‖z‖ ^ 2 := by
  have hp := Complex.exp_bound hz (n := 2) (by decide)
  have hn := Complex.exp_bound (x := -z) (by simpa [norm_neg] using hz) (n := 2) (by decide)
  have hsum : ((∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) +
      ∑ m ∈ Finset.range 2, (-z) ^ m / (m.factorial : ℂ)) / 2 = 1 := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  have hcosh : Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := by
    linear_combination (Complex.two_cosh z) / 2
  have hcd : Complex.cosh z - 1 =
      ((Complex.exp z - ∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)) +
        (Complex.exp (-z) - ∑ m ∈ Finset.range 2, (-z) ^ m / (m.factorial : ℂ))) / 2 := by
    rw [hcosh, ← hsum]; ring
  rw [hcd, norm_div, Complex.norm_ofNat]
  have hc1 : ‖Complex.exp z - ∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ)‖ ≤
      ‖z‖ ^ 2 * ((3 : ℝ) / 4) := hp.trans_eq (by norm_num [Nat.factorial])
  have hc2 : ‖Complex.exp (-z) - ∑ m ∈ Finset.range 2, (-z) ^ m / (m.factorial : ℂ)‖ ≤
      ‖z‖ ^ 2 * ((3 : ℝ) / 4) := by
    rw [norm_neg] at hn; exact hn.trans_eq (by norm_num [Nat.factorial])
  have htri := norm_add_le (Complex.exp z - ∑ m ∈ Finset.range 2, z ^ m / (m.factorial : ℂ))
    (Complex.exp (-z) - ∑ m ∈ Finset.range 2, (-z) ^ m / (m.factorial : ℂ))
  nlinarith [sq_nonneg ‖z‖]

private lemma norm_sinh_sub_self_le {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖Complex.sinh z - z‖ ≤ ‖z‖ ^ 2 := by
  have hp := Complex.exp_bound hz (n := 3) (by decide)
  have hn := Complex.exp_bound (x := -z) (by simpa [norm_neg] using hz) (n := 3) (by decide)
  have hsum : ((∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) -
      ∑ m ∈ Finset.range 3, (-z) ^ m / (m.factorial : ℂ)) / 2 = z := by
    simp [Finset.sum_range_succ, Nat.factorial]
  have hs : Complex.sinh z = (Complex.exp z - Complex.exp (-z)) / 2 := by
    linear_combination (Complex.two_sinh z) / 2
  have hsd : Complex.sinh z - z =
      ((Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) -
        (Complex.exp (-z) - ∑ m ∈ Finset.range 3, (-z) ^ m / (m.factorial : ℂ))) / 2 := by
    calc Complex.sinh z - z = (Complex.exp z - Complex.exp (-z)) / 2 -
            ((∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)) -
              ∑ m ∈ Finset.range 3, (-z) ^ m / (m.factorial : ℂ)) / 2 := by rw [hs, hsum]
      _ = _ := by ring
  rw [hsd, norm_div, Complex.norm_ofNat]
  have h3_le : ‖z‖ ^ 3 ≤ ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
  have hc1 : ‖Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ)‖ ≤
      ‖z‖ ^ 2 * ((4 : ℝ) / 18) :=
    (hp.trans_eq (by norm_num [Nat.factorial])).trans
      (mul_le_mul_of_nonneg_right h3_le (by norm_num))
  have hc2 : ‖Complex.exp (-z) - ∑ m ∈ Finset.range 3, (-z) ^ m / (m.factorial : ℂ)‖ ≤
      ‖z‖ ^ 2 * ((4 : ℝ) / 18) := by
    rw [norm_neg] at hn
    exact (hn.trans_eq (by norm_num [Nat.factorial])).trans
      (mul_le_mul_of_nonneg_right h3_le (by norm_num))
  have htri := norm_sub_le (Complex.exp z - ∑ m ∈ Finset.range 3, z ^ m / (m.factorial : ℂ))
    (Complex.exp (-z) - ∑ m ∈ Finset.range 3, (-z) ^ m / (m.factorial : ℂ))
  nlinarith [sq_nonneg ‖z‖]

private lemma nhds_zero_alpha4_le_alpha2 :
    (fun α : ℝ ↦ α ^ 4) =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 2) := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with α hα
  rw [one_mul, Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (sq_nonneg α)]
  have h2 : α ^ 2 ≤ 1 := by nlinarith [hα.1, hα.2]
  calc α ^ 4 = α ^ 2 * α ^ 2 := by ring
    _ ≤ 1 * α ^ 2 := by gcongr
    _ = α ^ 2 := one_mul _

/-- Diffusive asymptotic expansion of $\gamma$ (`C4`) as `α → 0` for fixed `β ≠ 0`:
`γ = √(6 i β) (1 + α² / (12 i β)) + O(α⁴)`. -/
theorem asympGamma_asymptotic_nhds_zero {β : ℝ} (hβ : β ≠ 0) :
    (fun α : ℝ ↦ asympGamma α β -
      Complex.sqrt (6 * Complex.I * (β : ℂ)) *
        (1 + (α : ℂ) ^ 2 / (12 * Complex.I * (β : ℂ)))) =O[𝓝 (0 : ℝ)]
      (fun α : ℝ ↦ α ^ 4) := by
  set z₀ : ℂ := 6 * Complex.I * (β : ℂ)
  set w₀ : ℂ := Complex.sqrt z₀
  have hw₀_re : 0 < w₀.re := (Complex.sqrt_re_pos_iff z₀).mpr
    (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp [z₀, Complex.mul_im, hβ])))
  let s : ℝ → ℂ := fun α ↦ w₀ * (1 + (α : ℂ) ^ 2 / (12 * Complex.I * (β : ℂ)))
  have hs_pos_ev : ∀ᶠ α in 𝓝 (0 : ℝ), w₀.re / 2 ≤ (s α).re := by
    have hc : Continuous s := by dsimp [s]; fun_prop
    have hs0 : s 0 = w₀ := by simp [s]
    exact ((Complex.continuous_re.tendsto w₀).comp (hs0 ▸ hc.tendsto (0 : ℝ)))
      (Ici_mem_nhds (by linarith))
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ
  refine IsBigO.of_bound ((12 * |β| * w₀.re)⁻¹) ?_
  filter_upwards [hs_pos_ev] with α hs_ge
  have hsum_norm : w₀.re / 2 ≤ ‖asympGamma α β + s α‖ := by
    have hre : w₀.re / 2 ≤ (asympGamma α β + s α).re := by
      rw [Complex.add_re]; linarith [asympGamma_re_nonneg α β, hs_ge]
    exact hre.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hsum_ne : asympGamma α β + s α ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hsum_norm; linarith
  have hw₀_sq : w₀ ^ 2 = z₀ := Complex.sq_sqrt z₀
  have hdiff_sq : asympGamma α β ^ 2 - s α ^ 2 = Complex.I * (α : ℂ) ^ 4 / (24 * (β : ℂ)) := by
    rw [asympGamma_sq]; dsimp [s]; rw [mul_pow, hw₀_sq]; dsimp [z₀]
    field_simp [hβ_ne]; ring_nf; rw [Complex.I_sq]; ring
  have hfac : asympGamma α β - s α = (asympGamma α β ^ 2 - s α ^ 2) / (asympGamma α β + s α) := by
    field_simp [hsum_ne]; ring
  have hsq_norm : ‖asympGamma α β ^ 2 - s α ^ 2‖ = α ^ 4 / (24 * |β|) := by
    rw [hdiff_sq]
    simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Real.norm_eq_abs, one_mul,
      show |α| ^ 4 = α ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
  rw [hfac, norm_div, Real.norm_of_nonneg (by positivity)]
  calc
    ‖asympGamma α β ^ 2 - s α ^ 2‖ / ‖asympGamma α β + s α‖
      ≤ (α ^ 4 / (24 * |β|)) / (w₀.re / 2) :=
        div_le_div₀ (by positivity) hsq_norm.le (by positivity) hsum_norm
    _ = (12 * |β| * w₀.re)⁻¹ * α ^ 4 := by field_simp [abs_pos.mpr hβ, hw₀_re.ne']; ring

/-- Exact power-series expansion of $\cosh(\sqrt{6 i \beta})$ showing the $6^n / (2n)!$ scaling
(line 1300). -/
theorem cosh_sqrt_six_I_mul_eq_tsum (β : ℝ) :
    Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) =
      ∑' n : ℕ, (6 * Complex.I * (β : ℂ)) ^ n / ((2 * n).factorial : ℂ) := by
  rw [Complex.cosh_eq_tsum]
  exact tsum_congr fun n ↦ by rw [pow_mul, Complex.sq_sqrt]

private lemma norm_cosh_sub_poly4 {z : ℂ} (hz : ‖z ^ 2‖ ≤ 7) :
    ‖Complex.cosh z - ∑ k ∈ Finset.range 4, (z ^ 2) ^ k / ((2 * k).factorial : ℂ)‖ ≤
      ‖z ^ 2‖ ^ 4 / 20160 := by
  have hz_n : ‖z‖ / (8 : ℕ).succ ≤ 1 / 2 := by
    have hsq : ‖z‖ ^ 2 ≤ (9 / 2 : ℝ) ^ 2 := by rw [← norm_pow]; exact hz.trans (by norm_num)
    have hle : ‖z‖ ≤ 9 / 2 := by nlinarith [norm_nonneg z]
    linarith
  have hp := Complex.exp_bound' (x := z) (n := 8) hz_n
  have hn := Complex.exp_bound' (x := -z) (n := 8) (by simpa [norm_neg] using hz_n)
  have hsum_even :
      ((∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ)) +
        ∑ m ∈ Finset.range 8, (-z) ^ m / (m.factorial : ℂ)) / 2 =
        ∑ k ∈ Finset.range 4, (z ^ 2) ^ k / ((2 * k).factorial : ℂ) := by
    simp [Finset.sum_range_succ, Nat.factorial]; ring
  have hcosh : Complex.cosh z = (Complex.exp z + Complex.exp (-z)) / 2 := by
    linear_combination (Complex.two_cosh z) / 2
  have hcosh_diff :
      Complex.cosh z - ∑ k ∈ Finset.range 4, (z ^ 2) ^ k / ((2 * k).factorial : ℂ) =
        ((Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ)) +
          (Complex.exp (-z) - ∑ m ∈ Finset.range 8, (-z) ^ m / (m.factorial : ℂ))) / 2 := by
    rw [hcosh, ← hsum_even]; ring
  rw [hcosh_diff, norm_div, Complex.norm_ofNat]
  calc
    ‖(Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ)) +
        (Complex.exp (-z) - ∑ m ∈ Finset.range 8, (-z) ^ m / (m.factorial : ℂ))‖ / 2
      ≤ (‖Complex.exp z - ∑ m ∈ Finset.range 8, z ^ m / (m.factorial : ℂ)‖ +
          ‖Complex.exp (-z) - ∑ m ∈ Finset.range 8, (-z) ^ m / (m.factorial : ℂ)‖) / 2 := by
        gcongr; exact norm_add_le _ _
    _ ≤ (‖z‖ ^ 8 / (Nat.factorial 8 : ℝ) * 2 + ‖-z‖ ^ 8 / (Nat.factorial 8 : ℝ) * 2) / 2 := by
        gcongr
    _ = ‖z ^ 2‖ ^ 4 / 20160 := by
        rw [norm_neg, norm_pow, show (8 : ℕ) = 2 * 4 by rfl, pow_mul]
        norm_num [Nat.factorial]; ring

/-- Joint Taylor bound for `cosh (asympGamma α β)` on `|α| ≤ 1`, `|β| ≤ 1` including the exact
cross-term `(i / 2) α² β` (`C5` joint bound). -/
theorem cosh_asympGamma_joint_bound :
    ∃ C > 0, ∀ α β : ℝ, |α| ≤ 1 → |β| ≤ 1 →
      ‖Complex.cosh (asympGamma α β) -
        (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
          ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
          (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ))‖ ≤ C * (α ^ 4 + β ^ 4) := by
  refine ⟨10, by norm_num, fun α β hα hβ ↦ ?_⟩
  set z : ℂ := asympGamma α β
  set w : ℂ := (α : ℂ) ^ 2 + 6 * Complex.I * (β : ℂ)
  have hz2 : z ^ 2 = w := asympGamma_sq α β
  have hα2 : α ^ 2 ≤ 1 := by nlinarith [abs_le.mp hα]
  have hw_le : ‖w‖ ≤ α ^ 2 + 6 * |β| := by
    have h := norm_add_le ((α : ℂ) ^ 2) (6 * Complex.I * (β : ℂ))
    simpa [norm_mul, norm_pow, Complex.norm_real, Complex.norm_I, Complex.norm_ofNat,
      Real.norm_eq_abs, sq_abs] using h
  have htail := norm_cosh_sub_poly4 (show ‖z ^ 2‖ ≤ 7 by rw [hz2]; linarith)
  rw [hz2] at htail
  have hw4 : ‖w‖ ^ 4 ≤ 8 * α ^ 8 + 10368 * β ^ 4 := by
    have h1 : ‖w‖ ^ 2 ≤ 2 * (α ^ 4 + 36 * β ^ 2) := by
      have h0 : ‖w‖ ^ 2 ≤ (α ^ 2 + 6 * |β|) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hw_le 2
      nlinarith [sq_nonneg (α ^ 2 - 6 * |β|), sq_abs β]
    have h2 : ‖w‖ ^ 4 ≤ 4 * (α ^ 4 + 36 * β ^ 2) ^ 2 := by
      rw [show ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 by ring]
      exact (pow_le_pow_left₀ (sq_nonneg _) h1 2).trans_eq (by ring)
    nlinarith [sq_nonneg (α ^ 4 - 36 * β ^ 2), show β ^ 4 = (β ^ 2) ^ 2 by ring,
      show α ^ 8 = (α ^ 4) ^ 2 by ring]
  have hα8 : α ^ 8 ≤ α ^ 4 := by
    have hα4_1 : α ^ 4 ≤ 1 := by nlinarith [hα2]
    nlinarith [show 0 ≤ α ^ 4 by positivity]
  have htail_le : ‖w‖ ^ 4 / 20160 ≤ α ^ 4 + β ^ 4 := by nlinarith [sq_nonneg (β ^ 2)]
  have hpoly_id :
      (∑ k ∈ Finset.range 4, w ^ k / ((2 * k).factorial : ℂ)) -
        (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
          ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
          (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ)) =
        ((α : ℂ) ^ 4 / 24 + (α : ℂ) ^ 6 / 720 +
          Complex.I * (α : ℂ) ^ 4 * (β : ℂ) / 40 -
          3 * (α : ℂ) ^ 2 * (β : ℂ) ^ 2 / 20) := by
    dsimp [w]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.factorial]
    push_cast; ring_nf
    rw [show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]; ring
  have hpoly_le : ‖(∑ k ∈ Finset.range 4, w ^ k / ((2 * k).factorial : ℂ)) -
      (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
        ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
        (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ))‖ ≤ 9 * (α ^ 4 + β ^ 4) := by
    rw [hpoly_id]
    have hα6 : α ^ 6 ≤ α ^ 4 := by nlinarith [show 0 ≤ α ^ 4 by positivity]
    have hα4β : |α ^ 4 * β| ≤ α ^ 4 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]; exact mul_le_of_le_one_right (by positivity) hβ
    have hα2β2 : α ^ 2 * β ^ 2 ≤ α ^ 4 + β ^ 4 := by nlinarith [sq_nonneg (α ^ 2 - β ^ 2)]
    have t1 : ‖(α : ℂ) ^ 4 / 24‖ ≤ α ^ 4 := by
      simp only [norm_div, norm_pow, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
        show |α| ^ 4 = α ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      linarith [show 0 ≤ α ^ 4 by positivity]
    have t2 : ‖(α : ℂ) ^ 6 / 720‖ ≤ α ^ 4 := by
      simp only [norm_div, norm_pow, Complex.norm_real, Complex.norm_ofNat, Real.norm_eq_abs,
        show |α| ^ 6 = α ^ 6 by rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, pow_mul, sq_abs]]
      linarith [show 0 ≤ α ^ 6 by positivity]
    have t3 : ‖Complex.I * (α : ℂ) ^ 4 * (β : ℂ) / 40‖ ≤ α ^ 4 := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_I,
        Complex.norm_ofNat, Real.norm_eq_abs, one_mul,
        show |α| ^ 4 = α ^ 4 by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]]
      nth_rw 1 [← abs_of_nonneg (show 0 ≤ α ^ 4 by positivity)]
      rw [← abs_mul]; linarith [show 0 ≤ α ^ 4 by positivity]
    have t4 : ‖3 * (α : ℂ) ^ 2 * (β : ℂ) ^ 2 / 20‖ ≤ α ^ 4 + β ^ 4 := by
      simp only [norm_div, norm_mul, norm_pow, Complex.norm_real, Complex.norm_ofNat,
        Real.norm_eq_abs, sq_abs]
      linarith [mul_nonneg (sq_nonneg α) (sq_nonneg β)]
    have hn1 := norm_sub_le ((α : ℂ) ^ 4 / 24 + (α : ℂ) ^ 6 / 720 +
        Complex.I * (α : ℂ) ^ 4 * (β : ℂ) / 40) (3 * (α : ℂ) ^ 2 * (β : ℂ) ^ 2 / 20)
    have hn2 := norm_add_le ((α : ℂ) ^ 4 / 24 + (α : ℂ) ^ 6 / 720)
        (Complex.I * (α : ℂ) ^ 4 * (β : ℂ) / 40)
    have hn3 := norm_add_le ((α : ℂ) ^ 4 / 24) ((α : ℂ) ^ 6 / 720)
    have hnn : 0 ≤ α ^ 4 ∧ 0 ≤ β ^ 4 := ⟨by positivity, by positivity⟩
    linarith
  have hsplit : Complex.cosh z - (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
      ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
      (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ)) =
      (Complex.cosh z - ∑ k ∈ Finset.range 4, w ^ k / ((2 * k).factorial : ℂ)) +
      ((∑ k ∈ Finset.range 4, w ^ k / ((2 * k).factorial : ℂ)) -
        (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
          ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
          (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ))) := by ring
  have htri := norm_add_le (Complex.cosh z - ∑ k ∈ Finset.range 4, w ^ k / ((2 * k).factorial : ℂ))
    ((∑ k ∈ Finset.range 4, w ^ k / ((2 * k).factorial : ℂ)) -
      (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
        ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
        (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ)))
  rw [hsplit]; linarith

/-- Joint Taylor bound for `cosh (asympGamma α β)` without the cross-term `(i / 2) α² β`,
including `α² |β|` in the remainder (`C5` unconditional joint bound). -/
theorem cosh_asympGamma_joint_bound_sub_cross :
    ∃ C > 0, ∀ α β : ℝ, |α| ≤ 1 → |β| ≤ 1 →
      ‖Complex.cosh (asympGamma α β) -
        (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
          ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ))‖ ≤
        C * (α ^ 2 * |β| + α ^ 4 + β ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := cosh_asympGamma_joint_bound
  refine ⟨C + 1, by linarith, fun α β hα hβ ↦ ?_⟩
  have hb := hbound α β hα hβ
  have hcross : ‖(Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ)‖ = (1 / 2 : ℝ) * (α ^ 2 * |β|) := by
    rw [norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg α)]
  have hsub :
      Complex.cosh (asympGamma α β) -
          (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
            ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ)) =
        (Complex.cosh (asympGamma α β) -
          (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
            ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
            (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ))) +
          (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ) := by ring
  have htri := norm_add_le
    (Complex.cosh (asympGamma α β) -
      (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
        ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ) +
        (Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ)))
    ((Complex.I / 2) * ((α ^ 2 * β : ℝ) : ℂ))
  rw [hsub]
  nlinarith [mul_nonneg (sq_nonneg α) (abs_nonneg β), sq_nonneg (α ^ 2), sq_nonneg (β ^ 2)]

/-- Under the asymptotic regime `α² ≤ |β|³` (refining `α ≪ β`, line 1290), the `O(α⁴ + β⁴)`
bound (`C5`) holds without the cross-term `(i / 2) α² β`. -/
theorem cosh_asympGamma_joint_bound_of_sq_le_cube :
    ∃ C > 0, ∀ α β : ℝ, |α| ≤ 1 → |β| ≤ 1 → α ^ 2 ≤ |β| ^ 3 →
      ‖Complex.cosh (asympGamma α β) -
        (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
          ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ))‖ ≤
        C * (α ^ 4 + β ^ 4) := by
  obtain ⟨C, hC, hbound⟩ := cosh_asympGamma_joint_bound_sub_cross
  refine ⟨2 * C, by linarith, fun α β hα hβ hregime ↦ ?_⟩
  have hcross : α ^ 2 * |β| ≤ β ^ 4 := by
    have h4 : |β| ^ 4 = β ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
    calc α ^ 2 * |β| ≤ |β| ^ 3 * |β| := mul_le_mul_of_nonneg_right hregime (abs_nonneg β)
      _ = β ^ 4 := by rw [← h4]; ring
  have hb := hbound α β hα hβ
  nlinarith [sq_nonneg (α ^ 2), sq_nonneg (β ^ 2)]

/-- Counterexample showing that without the `(i / 2) α² β` cross-term (or `α ≪ β` regime
hypothesis), the uniform `O(α⁴ + β⁴)` bound in `C5` fails along `α = β → 0`. -/
theorem cosh_asympGamma_c5_cross_term_counterexample :
    ¬ ∃ C > 0, ∀ α β : ℝ, |α| ≤ 1 → |β| ≤ 1 →
      ‖Complex.cosh (asympGamma α β) -
        (1 + 3 * Complex.I * (β : ℂ) + ((α ^ 2 / 2 : ℝ) : ℂ) -
          ((3 * β ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ))‖ ≤
        C * (α ^ 4 + β ^ 4) := by
  rintro ⟨C, hC, hall⟩
  obtain ⟨C₀, hC₀, hjoint⟩ := cosh_asympGamma_joint_bound
  let ε : ℝ := min 1 (1 / (8 * (C + C₀ + 1)))
  have hε_pos : 0 < ε := lt_min zero_lt_one (by positivity)
  have hε_le1 : |ε| ≤ 1 := by rw [abs_of_pos hε_pos]; exact min_le_left _ _
  have hε_small : ε ≤ 1 / (8 * (C + C₀ + 1)) := min_le_right _ _
  have h1 := hall ε ε hε_le1 hε_le1
  have h2 := hjoint ε ε hε_le1 hε_le1
  set z₁ : ℂ := Complex.cosh (asympGamma ε ε) -
    (1 + 3 * Complex.I * (ε : ℂ) + ((ε ^ 2 / 2 : ℝ) : ℂ) -
      ((3 * ε ^ 2 / 2 : ℝ) : ℂ) - Complex.I * ((3 * ε ^ 3 / 10 : ℝ) : ℂ))
  set z₂ : ℂ := z₁ - (Complex.I / 2) * ((ε ^ 2 * ε : ℝ) : ℂ)
  have hcross : ‖z₁ - z₂‖ = ε ^ 3 / 2 := by
    have hz : z₁ - z₂ = (Complex.I / 2) * ((ε ^ 2 * ε : ℝ) : ℂ) := by dsimp [z₂]; ring
    rw [hz, norm_mul, norm_div, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_eq_abs, abs_mul, abs_sq, abs_of_pos hε_pos]; ring
  have htri : ε ^ 3 / 2 ≤ ‖z₁‖ + ‖z₂‖ := by rw [← hcross]; exact norm_sub_le z₁ z₂
  have h2' : ‖z₂‖ ≤ C₀ * (ε ^ 4 + ε ^ 4) := by
    convert h2 using 2; dsimp [z₂, z₁]; ring
  have hsum : ε ^ 3 / 2 ≤ 2 * (C + C₀) * ε ^ 4 := by linarith
  have hlt : 2 * (C + C₀) * ε < 1 / 2 := by
    have hmul : 2 * (C + C₀) * ε ≤ 2 * (C + C₀) / (8 * (C + C₀ + 1)) := by
      calc 2 * (C + C₀) * ε ≤ 2 * (C + C₀) * (1 / (8 * (C + C₀ + 1))) :=
            mul_le_mul_of_nonneg_left hε_small (by positivity)
        _ = 2 * (C + C₀) / (8 * (C + C₀ + 1)) := by ring
    have hlt2 : 2 * (C + C₀) / (8 * (C + C₀ + 1)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    linarith
  have hε3 : 0 < ε ^ 3 := pow_pos hε_pos 3
  nlinarith

/-- For any fixed `β ≠ 0`, `cosh (asympGamma α β) = cosh (√(6iβ)) + (sinh (√(6iβ)) /
(2 √(6iβ))) α² + O(α⁴)` as `α → 0` (`C5` fixed-`β` asymptotic). -/
theorem cosh_asympGamma_asymptotic_nhds_zero {β : ℝ} (hβ : β ≠ 0) :
    (fun α : ℝ ↦ Complex.cosh (asympGamma α β) -
      (Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) +
        (Complex.sinh (Complex.sqrt (6 * Complex.I * (β : ℂ))) /
          (2 * Complex.sqrt (6 * Complex.I * (β : ℂ)))) * (α : ℂ) ^ 2)) =O[𝓝 (0 : ℝ)]
      (fun α : ℝ ↦ α ^ 4) := by
  set z₀ : ℂ := Complex.sqrt (6 * Complex.I * (β : ℂ))
  have hz₀_sq : z₀ ^ 2 = 6 * Complex.I * (β : ℂ) := Complex.sq_sqrt _
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by
    have h2 : (0 : ℂ) = 6 * Complex.I * (β : ℂ) := by simpa [h0] using hz₀_sq
    have him := congrArg Complex.im h2; simp [hβ] at him
  let lin : ℝ → ℂ := fun α ↦ z₀ * ((α : ℂ) ^ 2 / (12 * Complex.I * (β : ℂ)))
  let δ : ℝ → ℂ := fun α ↦ asympGamma α β - z₀
  let r : ℝ → ℂ := fun α ↦ δ α - lin α
  have hr : r =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 4) :=
    (asympGamma_asymptotic_nhds_zero hβ).congr'
      (Eventually.of_forall fun α ↦ by dsimp [r, δ, lin, z₀]; ring) EventuallyEq.rfl
  have hlin : lin =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 2) :=
    IsBigO.of_bound (‖z₀‖ / (12 * |β|)) (Eventually.of_forall fun α ↦ by
      dsimp [lin]
      simp only [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_ofNat, Complex.norm_I, mul_one, abs_of_nonneg (sq_nonneg α), sq_abs]
      exact le_of_eq (by ring))
  have hδ : δ =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 2) :=
    (hlin.add (hr.trans nhds_zero_alpha4_le_alpha2)).congr'
      (Eventually.of_forall fun α ↦ by dsimp [r]; ring) EventuallyEq.rfl
  have hδ_le_one : ∀ᶠ α in 𝓝 (0 : ℝ), ‖δ α‖ ≤ 1 :=
    (hδ.trans_tendsto
      (by simpa using (continuous_pow 2 : Continuous fun α : ℝ ↦ α ^ 2).tendsto 0)).norm.eventually
      (Iic_mem_nhds (by norm_num : ‖(0 : ℂ)‖ < 1))
  have hδ2_to_4 : (fun α : ℝ ↦ ‖δ α‖ ^ 2) =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 4) :=
    (hδ.norm_left.pow 2).congr' EventuallyEq.rfl (Eventually.of_forall fun α ↦ by ring)
  have hcosh_δ : (fun α : ℝ ↦ Complex.cosh (δ α) - 1) =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 4) :=
    (IsBigO.of_bound 1 (hδ_le_one.mono fun α h ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using norm_cosh_sub_one_le h)).trans hδ2_to_4
  have hsinh_δ : (fun α : ℝ ↦ Complex.sinh (δ α) - δ α) =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 4) :=
    (IsBigO.of_bound 1 (hδ_le_one.mono fun α h ↦ by
      simpa [Real.norm_of_nonneg (sq_nonneg _)] using norm_sinh_sub_self_le h)).trans hδ2_to_4
  have h_sinh_lin : (fun α : ℝ ↦ Complex.sinh (δ α) - lin α) =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 4) :=
    (hsinh_δ.add hr).congr' (Eventually.of_forall fun α ↦ by dsimp [r]; ring) EventuallyEq.rfl
  refine ((hcosh_δ.const_mul_left (Complex.cosh z₀)).add
    (h_sinh_lin.const_mul_left (Complex.sinh z₀))).congr' ?_ EventuallyEq.rfl
  filter_upwards with α
  have hadd : Complex.cosh (asympGamma α β) =
      Complex.cosh z₀ * Complex.cosh (δ α) + Complex.sinh z₀ * Complex.sinh (δ α) := by
    rw [show asympGamma α β = z₀ + δ α by dsimp [δ]; ring, Complex.cosh_add]
  have hcoeff : Complex.sinh z₀ * lin α = (Complex.sinh z₀ / (2 * z₀)) * (α : ℂ) ^ 2 := by
    dsimp [lin]; rw [show 12 * Complex.I * (β : ℂ) = 2 * z₀ ^ 2 by rw [hz₀_sq]; ring]
    field_simp [hz₀_ne]
  rw [hadd, ← hcoeff]; ring

/-- Taylor remainder of `cosh (√(6 i β))` at `β = 0` (`C5` pure-`β` limit). -/
theorem cosh_sqrt_six_I_mul_asymptotic_nhds_zero :
    (fun β : ℝ ↦ Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) -
      (1 + 3 * Complex.I * (β : ℂ) - ((3 * β ^ 2 / 2 : ℝ) : ℂ) -
        Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ))) =O[𝓝 (0 : ℝ)] (fun β : ℝ ↦ β ^ 4) := by
  obtain ⟨C, _, hbound⟩ := cosh_asympGamma_joint_bound
  refine IsBigO.of_bound C ?_
  filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with β hβ
  rw [Real.norm_of_nonneg (by positivity)]
  simpa using hbound 0 β (by norm_num) (abs_le.mpr ⟨hβ.1, hβ.2⟩)

private lemma inv_sinh_diff_bound {α : ℝ} (hα0 : α ≠ 0) (hα1 : |α| ≤ 1) :
    ‖((α : ℂ) / Complex.sinh (α : ℂ) - (1 - (α : ℂ) ^ 2 / 6))‖ ≤ α ^ 4 := by
  have hα_norm : ‖(α : ℂ)‖ ≤ 1 := by simpa [Complex.norm_real] using hα1
  have h5 : ‖Complex.sinh (α : ℂ) - ((α : ℂ) + (α : ℂ) ^ 3 / 6)‖ ≤ |α| ^ 5 / 60 := by
    have hz_n : ‖(α : ℂ)‖ / (5 : ℕ).succ ≤ 1 / 2 := by linarith
    have hp := Complex.exp_bound' (x := (α : ℂ)) (n := 5) hz_n
    have hn := Complex.exp_bound' (x := -(α : ℂ)) (n := 5) (by simpa [norm_neg] using hz_n)
    have hsum : ((∑ m ∈ Finset.range 5, (α : ℂ) ^ m / (m.factorial : ℂ)) -
        ∑ m ∈ Finset.range 5, (-(α : ℂ)) ^ m / (m.factorial : ℂ)) / 2 =
        (α : ℂ) + (α : ℂ) ^ 3 / 6 := by simp [Finset.sum_range_succ, Nat.factorial]; ring
    have hs : Complex.sinh (α : ℂ) = (Complex.exp (α : ℂ) - Complex.exp (-(α : ℂ))) / 2 := by
      linear_combination (Complex.two_sinh (α : ℂ)) / 2
    have hsd : Complex.sinh (α : ℂ) - ((α : ℂ) + (α : ℂ) ^ 3 / 6) =
        ((Complex.exp (α : ℂ) - ∑ m ∈ Finset.range 5, (α : ℂ) ^ m / (m.factorial : ℂ)) -
          (Complex.exp (-(α : ℂ)) -
            ∑ m ∈ Finset.range 5, (-(α : ℂ)) ^ m / (m.factorial : ℂ))) / 2 := by
      rw [hs, ← hsum]; ring
    rw [hsd, norm_div, Complex.norm_ofNat]
    have htri := norm_sub_le
      (Complex.exp (α : ℂ) - ∑ m ∈ Finset.range 5, (α : ℂ) ^ m / (m.factorial : ℂ))
      (Complex.exp (-(α : ℂ)) - ∑ m ∈ Finset.range 5, (-(α : ℂ)) ^ m / (m.factorial : ℂ))
    rw [Complex.norm_real, Real.norm_eq_abs] at hp
    rw [norm_neg, Complex.norm_real, Real.norm_eq_abs] at hn
    norm_num [Nat.factorial] at hp hn; linarith
  have h_sinh_ge : |α| ≤ |Real.sinh α| := by
    rw [Real.abs_sinh]
    by_contra! hlt
    exact absurd (Real.sinh_le_self_iff.mp hlt.le) (not_le_of_gt (abs_pos.mpr hα0))
  have h_sinh_ne : Complex.sinh (α : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0
    rw [Complex.sinh_ofReal_re, Complex.zero_re] at hre
    rw [hre, abs_zero] at h_sinh_ge
    exact hα0 (abs_eq_zero.mp (le_antisymm h_sinh_ge (abs_nonneg α)))
  have hid : (α : ℂ) / Complex.sinh (α : ℂ) - (1 - (α : ℂ) ^ 2 / 6) =
      (((α : ℂ) + (α : ℂ) ^ 3 / 6 - Complex.sinh (α : ℂ)) +
        ((α : ℂ) ^ 2 / 6) * (Complex.sinh (α : ℂ) - (α : ℂ))) / Complex.sinh (α : ℂ) := by
    field_simp [h_sinh_ne]; ring
  have h3 : ‖Complex.sinh (α : ℂ) - (α : ℂ)‖ ≤ |α| ^ 3 / 4 := by
    have heq : Complex.sinh (α : ℂ) - (α : ℂ) =
        (Complex.sinh (α : ℂ) - ((α : ℂ) + (α : ℂ) ^ 3 / 6)) + (α : ℂ) ^ 3 / 6 := by ring
    have htri := norm_add_le (Complex.sinh (α : ℂ) - ((α : ℂ) + (α : ℂ) ^ 3 / 6))
      ((α : ℂ) ^ 3 / 6)
    have ht : ‖(α : ℂ) ^ 3 / 6‖ = |α| ^ 3 / 6 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
    have hsq : |α| ^ 2 ≤ 1 := by have h := abs_le.mp hα1; nlinarith [abs_nonneg α]
    rw [heq]; nlinarith [pow_nonneg (abs_nonneg α) 3]
  have hden : |α| ≤ ‖Complex.sinh (α : ℂ)‖ := by
    rw [← Complex.ofReal_sinh, Complex.norm_real, Real.norm_eq_abs]; exact h_sinh_ge
  have hnum : ‖((α : ℂ) + (α : ℂ) ^ 3 / 6 - Complex.sinh (α : ℂ)) +
      ((α : ℂ) ^ 2 / 6) * (Complex.sinh (α : ℂ) - (α : ℂ))‖ ≤ |α| ^ 5 := by
    have h1 : ‖(α : ℂ) + (α : ℂ) ^ 3 / 6 - Complex.sinh (α : ℂ)‖ ≤ |α| ^ 5 / 60 := by
      rw [← norm_neg]; simpa [neg_sub] using h5
    have h2 : ‖((α : ℂ) ^ 2 / 6) * (Complex.sinh (α : ℂ) - (α : ℂ))‖ ≤ |α| ^ 5 / 24 := by
      rw [norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat]
      calc (|α| ^ 2 / 6) * ‖Complex.sinh (α : ℂ) - (α : ℂ)‖ ≤ (|α| ^ 2 / 6) * (|α| ^ 3 / 4) := by
            gcongr
        _ = |α| ^ 5 / 24 := by ring
    have htri := norm_add_le ((α : ℂ) + (α : ℂ) ^ 3 / 6 - Complex.sinh (α : ℂ))
      (((α : ℂ) ^ 2 / 6) * (Complex.sinh (α : ℂ) - (α : ℂ)))
    linarith [pow_nonneg (abs_nonneg α) 5]
  rw [hid, norm_div]
  have hα_abs_pos : 0 < |α| := abs_pos.mpr hα0
  calc
    ‖((α : ℂ) + (α : ℂ) ^ 3 / 6 - Complex.sinh (α : ℂ)) +
        ((α : ℂ) ^ 2 / 6) * (Complex.sinh (α : ℂ) - (α : ℂ))‖ / ‖Complex.sinh (α : ℂ)‖
      ≤ |α| ^ 5 / |α| := div_le_div₀ (by positivity) hnum hα_abs_pos hden
    _ = α ^ 4 := by
        rw [show |α| ^ 5 / |α| = |α| ^ 4 by field_simp [hα_abs_pos.ne'],
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]

/-- Diffusive limit of `asympOmegaHatExact` as `α → 0` (`𝓝[≠] 0`) for fixed `β ≠ 0` (`C6` exact
leading coefficient):
`ω̂_exact = ((cosh(√(6 i β)) - 1) / (3 i β)) ω + O(α²)`. -/
theorem asympOmegaHatExact_asymptotic_nhds_zero (ω : ℝ) {β : ℝ} (hβ : β ≠ 0) :
    (fun α : ℝ ↦ asympOmegaHatExact ω α β -
      ((Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) - 1) /
        (3 * Complex.I * (β : ℂ))) * (ω : ℂ)) =O[𝓝[≠] (0 : ℝ)] (fun α : ℝ ↦ α ^ 2) := by
  set L : ℂ := Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) - 1
  have h_num :
      (fun α : ℝ ↦ (Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ)) - L) =O[𝓝 (0 : ℝ)]
        (fun α : ℝ ↦ α ^ 2) := by
    have h_lin : (fun α : ℝ ↦ (Complex.sinh (Complex.sqrt (6 * Complex.I * (β : ℂ))) /
        (2 * Complex.sqrt (6 * Complex.I * (β : ℂ)))) * (α : ℂ) ^ 2) =O[𝓝 (0 : ℝ)]
        (fun α : ℝ ↦ α ^ 2) :=
      IsBigO.of_bound ‖Complex.sinh (Complex.sqrt (6 * Complex.I * (β : ℂ))) /
          (2 * Complex.sqrt (6 * Complex.I * (β : ℂ)))‖ (Eventually.of_forall fun α ↦ by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_of_nonneg (sq_nonneg α), sq_abs])
    have h_γ2 : (fun α : ℝ ↦ Complex.cosh (asympGamma α β) -
        Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ)))) =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 2) :=
      (((cosh_asympGamma_asymptotic_nhds_zero hβ).trans nhds_zero_alpha4_le_alpha2).add
        h_lin).congr' (Eventually.of_forall fun α ↦ by ring) EventuallyEq.rfl
    have h_cosh_α : (fun α : ℝ ↦ Complex.cosh (α : ℂ) - 1) =O[𝓝 (0 : ℝ)] (fun α : ℝ ↦ α ^ 2) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards [Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with
        α hα
      have h1 : ‖(α : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; exact abs_le.mpr ⟨hα.1, hα.2⟩
      simpa [Complex.norm_real, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg α), sq_abs] using
        norm_cosh_sub_one_le h1
    exact (h_γ2.sub h_cosh_α).congr' (Eventually.of_forall fun α ↦ by dsimp [L]; ring)
      EventuallyEq.rfl
  have h_inv_sinh : (fun α : ℝ ↦ (α : ℂ) / Complex.sinh (α : ℂ) - 1) =O[𝓝[≠] (0 : ℝ)]
      (fun α : ℝ ↦ α ^ 2) := by
    refine IsBigO.of_bound 2 ?_
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0)
        (by norm_num : (0 : ℝ) < 1))] with α hα0 hα1
    have hb := inv_sinh_diff_bound hα0 (abs_le.mpr ⟨hα1.1, hα1.2⟩)
    have h_id : (α : ℂ) / Complex.sinh (α : ℂ) - 1 =
        ((α : ℂ) / Complex.sinh (α : ℂ) - (1 - (α : ℂ) ^ 2 / 6)) - (α : ℂ) ^ 2 / 6 := by ring
    have hsq : ‖(α : ℂ) ^ 2 / 6‖ = α ^ 2 / 6 := by
      rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.norm_ofNat, sq_abs]
    have htri := norm_sub_le ((α : ℂ) / Complex.sinh (α : ℂ) - (1 - (α : ℂ) ^ 2 / 6))
      ((α : ℂ) ^ 2 / 6)
    have hα2 : α ^ 2 ≤ 1 := by nlinarith [hα1.1, hα1.2]
    rw [Real.norm_of_nonneg (sq_nonneg α), h_id]
    nlinarith [sq_nonneg α]
  have h_inv_sinh_bdd : (fun α : ℝ ↦ (α : ℂ) / Complex.sinh (α : ℂ)) =O[𝓝[≠] (0 : ℝ)]
      (fun _ : ℝ ↦ (1 : ℝ)) := by
    have h2 : (fun α : ℝ ↦ (α : ℂ) / Complex.sinh (α : ℂ) - 1) =O[𝓝[≠] (0 : ℝ)]
        (fun _ : ℝ ↦ (1 : ℝ)) :=
      h_inv_sinh.trans (IsBigO.of_bound 1 (by
        filter_upwards [nhdsWithin_le_nhds
          (Icc_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))] with α hα1
        rw [norm_one, mul_one, Real.norm_of_nonneg (sq_nonneg α)]; nlinarith [hα1.1, hα1.2]))
    have h1 : (fun _ : ℝ ↦ (1 : ℂ)) =O[𝓝[≠] (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
      IsBigO.of_bound 1 (Eventually.of_forall fun _ ↦ by norm_num)
    exact (h2.add h1).congr' (Eventually.of_forall fun α ↦ by ring) EventuallyEq.rfl
  have h1 : (fun α : ℝ ↦ ((α : ℂ) / Complex.sinh (α : ℂ)) *
      ((Complex.cosh (asympGamma α β) - Complex.cosh (α : ℂ)) - L)) =O[𝓝[≠] (0 : ℝ)]
      (fun α : ℝ ↦ α ^ 2) :=
    (h_inv_sinh_bdd.mul (h_num.mono nhdsWithin_le_nhds)).congr'
      EventuallyEq.rfl (Eventually.of_forall fun α ↦ by ring)
  refine ((h1.add (h_inv_sinh.const_mul_left L)).const_mul_left
    ((ω : ℂ) / (3 * Complex.I * (β : ℂ)))).congr' ?_ EventuallyEq.rfl
  filter_upwards [self_mem_nhdsWithin] with α hα0
  rw [asympOmegaHatExact_def]; field_simp [Complex.ofReal_ne_zero.mpr hβ]; ring

/-- Polynomial truncation of the `β`-series coefficient in `C6`:
`(cosh(√(6 i β)) - 1) / (3 i β) = 1 + i β / 2 - β² / 10 + O(β³)` as `β → 0` (`𝓝[≠] 0`). -/
theorem asympOmegaHatExact_zero_coeff_asymptotic_nhds_zero :
    (fun β : ℝ ↦ (Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) - 1) /
      (3 * Complex.I * (β : ℂ)) - (1 + Complex.I * (β : ℂ) / 2 - ((β ^ 2 / 10 : ℝ) : ℂ))) =O[
      𝓝[≠] (0 : ℝ)] (fun β : ℝ ↦ β ^ 3) := by
  obtain ⟨C, hC⟩ := (cosh_sqrt_six_I_mul_asymptotic_nhds_zero.mono nhdsWithin_le_nhds).bound
  refine IsBigO.of_bound (C / 3) ?_
  filter_upwards [self_mem_nhdsWithin, hC] with β hβ0 hβ_b
  have hβ_ne : (β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hβ0
  have hid : (Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) - 1) /
      (3 * Complex.I * (β : ℂ)) - (1 + Complex.I * (β : ℂ) / 2 - ((β ^ 2 / 10 : ℝ) : ℂ)) =
      (Complex.cosh (Complex.sqrt (6 * Complex.I * (β : ℂ))) -
        (1 + 3 * Complex.I * (β : ℂ) - ((3 * β ^ 2 / 2 : ℝ) : ℂ) -
          Complex.I * ((3 * β ^ 3 / 10 : ℝ) : ℂ))) / (3 * Complex.I * (β : ℂ)) := by
    push_cast; field_simp [hβ_ne]; ring_nf; rw [Complex.I_sq]; ring
  rw [hid, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_pow]
  rw [Real.norm_of_nonneg (by positivity)] at hβ_b
  have hdiv := div_le_div_of_nonneg_right hβ_b (show 0 ≤ 3 * |β| by positivity)
  refine hdiv.trans_eq ?_
  have h4 : β ^ 4 = |β| ^ 4 := by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]
  rw [h4]; field_simp [abs_ne_zero.mpr hβ0]

end AppendixDDiffusive

end Papers.arxiv_2305_12038

end
