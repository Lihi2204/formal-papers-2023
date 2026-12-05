module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.AbsolutelyMonotone
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import TauCeti.Analysis.CompletelyMonotone.Basic

import PaperLib.Analysis.QCalculus.QGauss
import PaperLib.NumberTheory.QSeries.ThetaAsymptotics
import Mathlib.Analysis.Calculus.LogDerivUniformlyOn
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Normed.Module.MultipliableUniformlyOn
import TauCeti.Analysis.SpecialFunctions.Gaussian.PoissonSummation

/-!
# Jacobi Theta Functions, Triple Product, and Monotonicity

Formalizes the 1D Jacobi theta function `jacobiTheta3`, Poisson summation and Gaussian
periodization, the complex Jacobi triple product identity, the cosine-variable theta function
`thetaTilde`, and the strict absolute monotonicity of `thetaTilde` together with the strict
complete monotonicity of its logarithmic derivative on `[-1, 1]` from Section 2.5 of Hardin and
Tenpas, *Universally Optimal Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2307_15822.jacobiTheta3`, `Papers.arxiv_2307_15822.jacobiTheta3_def`,
  `Papers.arxiv_2307_15822.summable_jacobiTheta3_coeff`,
  `Papers.arxiv_2307_15822.summable_jacobiTheta3_term`,
  `Papers.arxiv_2307_15822.hasSum_jacobiTheta3`,
  `Papers.arxiv_2307_15822.jacobiTheta3_eq_tsum_complex`,
  `Papers.arxiv_2307_15822.jacobiTheta3_neg`,
  `Papers.arxiv_2307_15822.jacobiTheta3_add_intCast`,
  `Papers.arxiv_2307_15822.jacobiTheta3_intCast_sub`,
  `Papers.arxiv_2307_15822.jacobiTheta3_periodic`,
  `Papers.arxiv_2307_15822.jacobiTheta3_eq_one_add_two_tsum`,
  `Papers.arxiv_2307_15822.jacobiTheta3_eq_gaussian_sum`,
  `Papers.arxiv_2307_15822.summable_exp_neg_mul_sq`,
  `Papers.arxiv_2307_15822.tsum_exp_neg_mul_sq_eq_jacobiTheta3`,
  `Papers.arxiv_2307_15822.jacobiTheta3_pos`.
* `Papers.arxiv_2307_15822.jacobi_triple_product`.
* `Papers.arxiv_2307_15822.thetaTilde`, `Papers.arxiv_2307_15822.thetaTilde_def`,
  `Papers.arxiv_2307_15822.thetaTilde_cos`, `Papers.arxiv_2307_15822.thetaTilde_neg_cos`,
  `Papers.arxiv_2307_15822.thetaTilde_eq_jacobiTheta3_arccos`,
  `Papers.arxiv_2307_15822.thetaTilde_eq_chebyshev_tsum`,
  `Papers.arxiv_2307_15822.thetaTilde_pos`, `Papers.arxiv_2307_15822.contDiff_thetaTilde`.
* `Papers.arxiv_2307_15822.iteratedDeriv_thetaTilde_pos`,
  `Papers.arxiv_2307_15822.deriv_thetaTilde_pos`,
  `Papers.arxiv_2307_15822.strictMonoOn_thetaTilde`,
  `Papers.arxiv_2307_15822.absolutelyMonotoneOn_thetaTilde`,
  `Papers.arxiv_2307_15822.neg_one_pow_mul_iteratedDeriv_logDeriv_thetaTilde_pos`,
  `Papers.arxiv_2307_15822.completelyMonotoneOn_logDeriv_thetaTilde`,
  `Papers.arxiv_2307_15822.thetaTilde_mul_second_deriv_lt_sq_deriv`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.15822v4`):
* Section 2.5 (`\eqref{thetasmallaformula}`, `\eqref{thetabigaformula}`, line 646): `jacobiTheta3`
  and Poisson summation / Gaussian periodization identities.
* Section 2.5 (line 659): `jacobi_triple_product`.
* Section 2.5 (line 652, `\eqref{tildethetaProd}`, Proposition `\label{absmonotone}`):
  `thetaTilde`, `thetaTilde_cos`, `thetaTilde_eq_chebyshev_tsum`,
  `absolutelyMonotoneOn_thetaTilde`, `completelyMonotoneOn_logDeriv_thetaTilde`,
  `thetaTilde_mul_second_deriv_lt_sq_deriv`.

## Formalization Notes

In `main.tex` (`arXiv:2307.15822v4`):
* Line 646 writes `F_{a, \mathbb{Z}}(x) = (a/\pi)^{1/2} \theta(\pi/a; x)`;
  `tsum_exp_neg_mul_sq_eq_jacobiTheta3` establishes the prefactor `(\pi/a)^{1/2}` (matching lines
  839 and 927–929).
* Line 668 (`\eqref{tildethetaProd}`) prints `-2\pi r c` in the linear term where
  `-(2r - 1)\pi c` (`r \ge 1`) holds; `thetaTilde` uses the `0`-indexed exponent `-(2r + 1)\pi c`
  (`r \ge 0`).
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

open Complex Filter Real Set Topology
open scoped ContDiff

/-! ### 1. Jacobi Theta Function and Poisson Summation -/

/-- Classical Jacobi theta function of the third type:
`θ(c; x) = ∑' k : ℤ, exp (-π k² c) cos (2π k x)`. -/
noncomputable def jacobiTheta3 (c x : ℝ) : ℝ :=
  ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.cos (2 * Real.pi * (k : ℝ) * x)

/-- Defining series for `jacobiTheta3`. -/
theorem jacobiTheta3_def (c x : ℝ) :
    jacobiTheta3 c x =
      ∑' k : ℤ, Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.cos (2 * Real.pi * (k : ℝ) * x) :=
  rfl

/-- Summability of `exp (-π k² c)` for `0 < c`. -/
theorem summable_jacobiTheta3_coeff {c : ℝ} (hc : 0 < c) :
    Summable fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) := by
  refine (Real.summable_abs_pow_mul_exp_neg_sub_sq_div 0 0
    (div_pos one_pos (mul_pos Real.pi_pos hc))).congr fun k ↦ ?_
  rw [pow_zero, one_mul, sub_zero]; congr 1; field_simp [Real.pi_ne_zero, hc.ne']

/-- Summability of the terms in `jacobiTheta3 c x` for `0 < c`. -/
theorem summable_jacobiTheta3_term {c : ℝ} (hc : 0 < c) (x : ℝ) :
    Summable fun k : ℤ ↦
      Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.cos (2 * Real.pi * (k : ℝ) * x) :=
  (summable_jacobiTheta3_coeff hc).of_norm_bounded fun k ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- `HasSum` statement for `jacobiTheta3 c x` when `0 < c`. -/
theorem hasSum_jacobiTheta3 {c : ℝ} (hc : 0 < c) (x : ℝ) :
    HasSum
      (fun k : ℤ ↦ Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.cos (2 * Real.pi * (k : ℝ) * x))
      (jacobiTheta3 c x) :=
  (summable_jacobiTheta3_term hc x).hasSum

private lemma not_summable_of_nonpos_real {c : ℝ} (hc : c ≤ 0) (x : ℝ) :
    ¬ Summable fun k : ℤ ↦
      Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.cos (2 * Real.pi * (k : ℝ) * x) := by
  intro hsum
  have hmem : ∀ᶠ k : ℤ in cofinite,
      Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.cos (2 * Real.pi * (k : ℝ) * x) ∈
        Metric.ball 0 (1 / 2) :=
    hsum.tendsto_cofinite_zero (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_cofinite] at hmem
  have hbdd := (hmem.toFinset.image Int.toNat).bddAbove
  obtain ⟨N, -, hN⟩ := hbdd.exists_ge 0
  let m : ℤ := (N + 1 : ℕ)
  have hge : ∀ k : ℤ, m ≤ k → ¬ 1 / 2 ≤ |Real.cos (2 * Real.pi * (k : ℝ) * x)| :=
    fun k hk hcos ↦ by
      have hk_not : k ∉ hmem.toFinset := fun hkS ↦ by
        have := hN k.toNat (Finset.mem_image_of_mem _ hkS); omega
      have hb := hmem.mem_toFinset.not.mp hk_not
      simp only [Set.mem_ofPred_eq, not_not, Metric.mem_ball, dist_zero_right,
        Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)] at hb
      have hexp1 : 1 ≤ Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) := Real.one_le_exp
        (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) hc)
      nlinarith
  by_cases h1 : 1 / 2 ≤ |Real.cos (2 * Real.pi * (m : ℝ) * x)|
  · exact hge m le_rfl h1
  · push Not at h1
    apply hge (2 * m) (by omega)
    have hsq : Real.cos (2 * Real.pi * (m : ℝ) * x) ^ 2 < 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (Real.cos (2 * Real.pi * (m : ℝ) * x))]
    have h2 : Real.cos (2 * Real.pi * ((2 * m : ℤ) : ℝ) * x) =
        2 * Real.cos (2 * Real.pi * (m : ℝ) * x) ^ 2 - 1 := by
      rw [show 2 * Real.pi * ((2 * m : ℤ) : ℝ) * x = 2 * (2 * Real.pi * (m : ℝ) * x) by
        push_cast; ring, Real.cos_two_mul]
    exact le_trans (by linarith) (neg_le_abs _)

private lemma not_summable_of_nonpos_complex {c : ℝ} (hc : c ≤ 0) (x : ℝ) :
    ¬ Summable fun k : ℤ ↦
      (Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
  intro hsum
  have hmem : ∀ᶠ k : ℤ in cofinite,
      (Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) ∈ Metric.ball 0 1 :=
    hsum.tendsto_cofinite_zero (Metric.ball_mem_nhds 0 one_pos)
  rw [Filter.eventually_cofinite] at hmem
  have hbdd := (hmem.toFinset.image Int.toNat).bddAbove
  obtain ⟨N, -, hN⟩ := hbdd.exists_ge 0
  have hk_not : ((N + 1 : ℕ) : ℤ) ∉ hmem.toFinset := fun hkS ↦ by
    have := hN (N + 1) (Finset.mem_image_of_mem _ hkS); omega
  have hb := hmem.mem_toFinset.not.mp hk_not
  simp only [Set.mem_ofPred_eq, not_not, Metric.mem_ball, dist_zero_right,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le] at hb
  have hexp : 2 * (Real.pi : ℂ) * Complex.I * (((N + 1 : ℕ) : ℤ) : ℂ) * (x : ℂ) =
      ((2 * Real.pi * (((N + 1 : ℕ) : ℤ) : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hexp, Complex.norm_exp_ofReal_mul_I, mul_one] at hb
  have hexp1 : 1 ≤ Real.exp (-Real.pi * (((N + 1 : ℕ) : ℤ) : ℝ) ^ 2 * c) := Real.one_le_exp
    (mul_nonneg_of_nonpos_of_nonpos
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr Real.pi_pos.le) (sq_nonneg _)) hc)
  linarith

/-- Complex exponential series representation of `jacobiTheta3`. -/
theorem jacobiTheta3_eq_tsum_complex (c x : ℝ) :
    (jacobiTheta3 c x : ℂ) =
      ∑' k : ℤ, (Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
  rcases le_or_gt c 0 with hc | hc
  · rw [jacobiTheta3_def, tsum_eq_zero_of_not_summable (not_summable_of_nonpos_real hc x),
      tsum_eq_zero_of_not_summable (not_summable_of_nonpos_complex hc x), Complex.ofReal_zero]
  · have hsumC : Summable fun k : ℤ ↦ (Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
      refine (summable_jacobiTheta3_coeff hc).of_norm_bounded fun k ↦ ?_
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hexp,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    have hre : (∑' k : ℤ, (Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))).re = jacobiTheta3 c x := by
      rw [Complex.re_tsum hsumC, jacobiTheta3_def]
      refine tsum_congr fun k ↦ ?_
      have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
          ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [hexp, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have him : (∑' k : ℤ, (Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))).im = 0 := by
      rw [Complex.im_tsum hsumC]
      let g : ℤ → ℝ := fun k ↦
        Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.sin (2 * Real.pi * (k : ℝ) * x)
      have hterm : (fun k : ℤ ↦ ((Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ))).im) = g := by
        ext k
        have hexp : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) * (x : ℂ) =
            ((2 * Real.pi * (k : ℝ) * x : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [hexp, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      have hodd : ∀ k : ℤ, g (-k) = -g k := fun k ↦ by
        simp only [g, Int.cast_neg, neg_sq]
        rw [show 2 * Real.pi * -(k : ℝ) * x = -(2 * Real.pi * (k : ℝ) * x) by ring, Real.sin_neg,
          mul_neg]
      have heq_neg : ∑' k : ℤ, g k = -∑' k : ℤ, g k := by
        calc ∑' k : ℤ, g k = ∑' k : ℤ, g (-k) := ((Equiv.neg ℤ).tsum_eq g).symm
          _ = ∑' k : ℤ, -g k := tsum_congr hodd
          _ = -∑' k : ℤ, g k := tsum_neg
      rw [hterm]; linarith
    exact Complex.ext (by rw [Complex.ofReal_re, hre]) (by rw [Complex.ofReal_im, him])

/-- `jacobiTheta3 c` is even in `x`. -/
@[simp]
theorem jacobiTheta3_neg (c x : ℝ) : jacobiTheta3 c (-x) = jacobiTheta3 c x := by
  rw [jacobiTheta3_def, jacobiTheta3_def]
  exact tsum_congr fun k ↦ by rw [mul_neg, Real.cos_neg]

/-- `jacobiTheta3 c` is invariant under integer shifts in `x`. -/
@[simp]
theorem jacobiTheta3_add_intCast (c x : ℝ) (m : ℤ) : jacobiTheta3 c (x + m) = jacobiTheta3 c x := by
  rw [jacobiTheta3_def, jacobiTheta3_def]
  refine tsum_congr fun k ↦ ?_
  have hang : 2 * Real.pi * (k : ℝ) * (x + (m : ℝ)) =
      2 * Real.pi * (k : ℝ) * x + ((k * m : ℤ) : ℝ) * (2 * Real.pi) := by push_cast; ring
  rw [hang, Real.cos_add_int_mul_two_pi]

/-- `jacobiTheta3 c` is invariant under integer reflections `m - x`. -/
@[simp]
theorem jacobiTheta3_intCast_sub (c : ℝ) (m : ℤ) (x : ℝ) :
    jacobiTheta3 c (m - x) = jacobiTheta3 c x := by
  rw [sub_eq_neg_add, jacobiTheta3_add_intCast, jacobiTheta3_neg]

/-- `jacobiTheta3 c` is `1`-periodic in `x`. -/
theorem jacobiTheta3_periodic (c : ℝ) : Function.Periodic (jacobiTheta3 c) 1 := fun x ↦ by
  simpa using jacobiTheta3_add_intCast c x 1

/-- One-sided cosine series representation of `jacobiTheta3 c x` for `0 < c`. -/
theorem jacobiTheta3_eq_one_add_two_tsum {c : ℝ} (hc : 0 < c) (x : ℝ) :
    jacobiTheta3 c x =
      1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
        Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * x) := by
  let f : ℤ → ℝ := fun k ↦
    Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) * Real.cos (2 * Real.pi * (k : ℝ) * x)
  have hf : f.Even := fun k ↦ by
    simp only [f, Int.cast_neg, neg_sq]
    rw [show 2 * Real.pi * -(k : ℝ) * x = -(2 * Real.pi * (k : ℝ) * x) by ring, Real.cos_neg]
  rw [jacobiTheta3_def, tsum_int_eq_zero_add_two_mul_tsum_pnat hf (summable_jacobiTheta3_term hc x),
    tsum_pnat_eq_tsum_succ (f := fun k : ℕ ↦ f k)]
  simp [f, nsmul_eq_mul]

/-- **Poisson summation for `jacobiTheta3`**: for `0 < c`,
`θ(c; x) = c^(-1/2) ∑' k : ℤ, exp (-π (k + x)² / c)`. -/
theorem jacobiTheta3_eq_gaussian_sum {c : ℝ} (hc : 0 < c) (x : ℝ) :
    jacobiTheta3 c x =
      (Real.sqrt c)⁻¹ * ∑' k : ℤ, Real.exp (-Real.pi * ((k : ℝ) + x) ^ 2 / c) := by
  set s : ℝ := Real.sqrt (c / (2 * Real.pi))
  have hs2 : s ^ 2 = c / (2 * Real.pi) := Real.sq_sqrt (by positivity)
  have hfourier := Real.gaussianLatticeSum_eq_fourier (-x) s
  rw [abs_of_pos (Real.sqrt_pos.mpr (by positivity))] at hfourier
  have hpre : Real.sqrt (2 * Real.pi) * s = Real.sqrt c := by
    rw [← Real.sqrt_mul (by positivity)]; congr 1; field_simp [Real.pi_ne_zero]
  have hsum_cos :
      (∑' n : ℤ, Real.exp (-2 * Real.pi ^ 2 * s ^ 2 * (n : ℝ) ^ 2) *
          Real.cos (2 * Real.pi * (n : ℝ) * (-x))) = jacobiTheta3 c x := by
    rw [jacobiTheta3_def]
    exact tsum_congr fun n ↦ by
      rw [hs2, mul_neg, Real.cos_neg]; congr 2; field_simp [Real.pi_ne_zero]
  have hsum_gauss :
      Real.gaussianLatticeSum (-x) s =
        ∑' k : ℤ, Real.exp (-Real.pi * ((k : ℝ) + x) ^ 2 / c) := by
    rw [Real.gaussianLatticeSum_def]
    exact tsum_congr fun k ↦ by
      rw [hs2]; congr 1; field_simp [Real.pi_ne_zero, hc.ne']; ring
  rw [hpre, hsum_cos, hsum_gauss] at hfourier
  exact (eq_inv_mul_iff_mul_eq₀ (Real.sqrt_ne_zero'.mpr hc)).mpr hfourier.symm

/-- Summability of `∑' k : ℤ, exp (-a (x + k)²)` for `0 < a`. -/
theorem summable_exp_neg_mul_sq {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Summable fun k : ℤ ↦ Real.exp (-a * (x + (k : ℝ)) ^ 2) := by
  have hs : Real.sqrt (1 / (2 * a)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine (Real.summable_pow_mul_exp_neg_sub_sq 0 (-x) hs).congr fun k ↦ ?_
  rw [pow_zero, one_mul, Real.sq_sqrt (by positivity), sub_neg_eq_add]
  congr 1; field_simp [ha.ne']; ring

/-- **1D Gaussian periodization identity**: for `0 < a`,
`∑' k : ℤ, exp (-a (x + k)²) = √(π / a) θ(π / a; x)`. -/
theorem tsum_exp_neg_mul_sq_eq_jacobiTheta3 {a : ℝ} (ha : 0 < a) (x : ℝ) :
    (∑' k : ℤ, Real.exp (-a * (x + (k : ℝ)) ^ 2)) =
      Real.sqrt (Real.pi / a) * jacobiTheta3 (Real.pi / a) x := by
  have hc : 0 < Real.pi / a := div_pos Real.pi_pos ha
  rw [jacobiTheta3_eq_gaussian_sum hc x, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr hc), one_mul]
  exact tsum_congr fun k ↦ by congr 1; field_simp [Real.pi_ne_zero, ha.ne']; ring

/-- `jacobiTheta3 c x` is strictly positive for `0 < c`. -/
theorem jacobiTheta3_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : 0 < jacobiTheta3 c x := by
  rw [jacobiTheta3_eq_gaussian_sum hc x]
  refine mul_pos (inv_pos.mpr (Real.sqrt_pos.mpr hc)) ?_
  have hsum : Summable fun k : ℤ ↦ Real.exp (-Real.pi * ((k : ℝ) + x) ^ 2 / c) :=
    (summable_exp_neg_mul_sq (div_pos Real.pi_pos hc) x).congr fun k ↦ by congr 1; ring
  exact hsum.tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0 (Real.exp_pos _)

/-! ### 2. Jacobi Triple Product Formula -/

/-- **Jacobi Triple Product Formula**: for `z, q ∈ ℂ` with `‖q‖ < 1` and `z ≠ 0`,
`∏' r : ℕ, (1 - q^(2(r+1))) (1 + q^(2r+1) z²) (1 + q^(2r+1) z⁻²) = ∑' k : ℤ, q^(k²) z^(2k)`. -/
theorem jacobi_triple_product {z q : ℂ} (hq : ‖q‖ < 1) (hz : z ≠ 0) :
    (∏' r : ℕ, (1 - q ^ (2 * (r + 1))) * (1 + q ^ (2 * r + 1) * z ^ 2) *
        (1 + q ^ (2 * r + 1) * z⁻¹ ^ 2)) =
      ∑' k : ℤ, q ^ (k ^ 2) * z ^ (2 * k) := by
  by_cases hq0 : q = 0
  · subst hq0
    have hprod : (∏' r : ℕ, (1 - (0 : ℂ) ^ (2 * (r + 1))) * (1 + (0 : ℂ) ^ (2 * r + 1) * z ^ 2) *
        (1 + (0 : ℂ) ^ (2 * r + 1) * z⁻¹ ^ 2)) = 1 := by simp [tprod_one]
    have hsum : (∑' k : ℤ, (0 : ℂ) ^ (k ^ 2) * z ^ (2 * k)) = 1 :=
      (tsum_eq_single (0 : ℤ) fun k hk ↦ by rw [zero_zpow _ (pow_ne_zero 2 hk), zero_mul]).trans
        (by simp)
    exact hprod.trans hsum.symm
  · have hq2 : ‖q ^ 2‖ < 1 := by rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg q) hq two_ne_zero
    have hjtp := QCalculus.tsum_jacobi_triple_product_pos hq2 (mul_ne_zero hq0 (pow_ne_zero 2 hz))
    have hRHS : (∑' k : ℤ, (q ^ 2) ^ (k * (k - 1) / 2) * (q * z ^ 2) ^ k) =
        ∑' k : ℤ, q ^ (k ^ 2) * z ^ (2 * k) := by
      refine tsum_congr fun k ↦ ?_
      have hk2 : 2 * (k * (k - 1) / 2) + k = k ^ 2 := by
        obtain ⟨m, hm⟩ := (Int.even_mul_pred_self k).two_dvd
        rw [show k * (k - 1) / 2 = m by omega]; linarith
      rw [mul_zpow, ← zpow_natCast q 2, ← zpow_mul, Nat.cast_ofNat, ← mul_assoc,
        ← zpow_add₀ hq0, hk2, ← zpow_natCast z 2, ← zpow_mul, Nat.cast_ofNat]
    have hm1 : Multipliable fun r : ℕ ↦ 1 - (q ^ 2) ^ (r + 1) := by
      simpa only [mul_one] using TauCeti.multipliable_one_sub_pow_mul hq2 (1 : ℂ)
    have hm_geom : ∀ w : ℂ, Multipliable fun r : ℕ ↦ 1 - w * (q ^ 2) ^ r := fun w ↦ by
      refine (multipliable_one_add_of_summable ?_).congr fun r ↦ (sub_eq_add_neg _ _).symm
      simpa only [norm_neg, norm_mul, norm_pow] using
        (summable_geometric_of_lt_one (norm_nonneg _) hq2).mul_left ‖w‖
    have hm2 := hm_geom (-(q * z ^ 2))
    have hm3 := hm_geom (-(q ^ 2) / (q * z ^ 2))
    rw [QSeries.qPochhammerInf_self_eq_tprod hq2, QSeries.qPochhammerInf_eq_tprod _ hq2,
      QSeries.qPochhammerInf_eq_tprod _ hq2, ← hm1.tprod_mul hm2,
      ← (hm1.mul hm2).tprod_mul hm3] at hjtp
    rw [← hRHS, hjtp]
    refine tprod_congr fun r ↦ ?_
    have h1 : 1 - (q ^ 2) ^ (r + 1) = 1 - q ^ (2 * (r + 1)) := by rw [← pow_mul]
    have h2 : 1 - -(q * z ^ 2) * (q ^ 2) ^ r = 1 + q ^ (2 * r + 1) * z ^ 2 := by
      rw [neg_mul, sub_neg_eq_add, ← pow_mul, pow_succ']; ring
    have h3 : 1 - -(q ^ 2) / (q * z ^ 2) * (q ^ 2) ^ r = 1 + q ^ (2 * r + 1) * z⁻¹ ^ 2 := by
      rw [neg_div, neg_mul, sub_neg_eq_add, ← pow_mul, pow_succ', inv_pow]
      field_simp [hq0, hz]; ring
    rw [h1, h2, h3]

/-! ### 3. Cosine-Variable Theta Function `thetaTilde` -/

/-- Cosine-variable Jacobi theta function defined via its Jacobi triple product expansion:
`θ̃(c; t) = (∏_{r≥0} (1 - e^{-2π(r+1)c})) ∏_{r≥0} (1 + 2 e^{-(2r+1)π c} t + e^{-2(2r+1)π c})`. -/
noncomputable def thetaTilde (c t : ℝ) : ℝ :=
  (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) *
    ∏' r : ℕ, (1 + 2 * Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) * t +
      Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c))

/-- Unfolding formula for `thetaTilde`. -/
theorem thetaTilde_def (c t : ℝ) :
    thetaTilde c t =
      (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) *
        ∏' r : ℕ, (1 + 2 * Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) * t +
          Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c)) :=
  rfl

private noncomputable def thetaQ (c : ℝ) : ℝ := Real.exp (-Real.pi * c)

private noncomputable def thetaCoeff (c : ℝ) (r : ℕ) : ℝ :=
  Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c)

private lemma thetaCoeff_eq_pow (c : ℝ) (r : ℕ) : thetaCoeff c r = thetaQ c ^ (2 * r + 1) := by
  simp only [thetaCoeff, thetaQ, ← Real.exp_nat_mul]; congr 1; push_cast; ring

private lemma thetaCoeff_pos (c : ℝ) (r : ℕ) : 0 < thetaCoeff c r := Real.exp_pos _

private lemma thetaCoeff_lt_one {c : ℝ} (hc : 0 < c) (r : ℕ) : thetaCoeff c r < 1 := by
  rw [thetaCoeff_eq_pow]
  exact pow_lt_one₀ (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos]))
    (Nat.succ_ne_zero _)

private lemma thetaCoeff_antitone {c : ℝ} (hc : 0 < c) : Antitone (thetaCoeff c) := fun m n hmn ↦
  Real.exp_le_exp.mpr <| by
    have hle : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn
    nlinarith [mul_pos Real.pi_pos hc]

private lemma summable_thetaCoeff_pow {c : ℝ} (hc : 0 < c) {m : ℕ} (hm : 0 < m) :
    Summable fun r : ℕ ↦ thetaCoeff c r ^ m := by
  have hq0 : 0 ≤ thetaQ c := Real.exp_pos _ |>.le
  have hq : thetaQ c ^ 2 < 1 :=
    pow_lt_one₀ hq0 (Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])) two_ne_zero
  have hq2m : (thetaQ c ^ 2) ^ m < 1 := pow_lt_one₀ (sq_nonneg _) hq hm.ne'
  refine Summable.of_nonneg_of_le (fun _ ↦ pow_nonneg (thetaCoeff_pos c _).le m) (fun r ↦ ?_)
    ((summable_geometric_of_lt_one (pow_nonneg (sq_nonneg _) m) hq2m).mul_left (thetaQ c ^ m))
  apply le_of_eq
  rw [thetaCoeff_eq_pow, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add]
  congr 1; ring

private lemma thetaPrefactor_pos {c : ℝ} (hc : 0 < c) :
    0 < ∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c)) := by
  set u : ℝ := Real.exp (-2 * Real.pi * c)
  have hu0 : 0 < u := Real.exp_pos _
  have hu1 : u < 1 := Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hcongr : (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) =
      ∏' r : ℕ, (1 - u ^ (r + 1)) := tprod_congr fun r ↦ by
    simp only [u, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [hcongr]
  have hle : ∀ r : ℕ, 0 ≤ 1 - u ^ (r + 1) := fun r ↦ sub_nonneg.mpr (pow_le_one₀ hu0.le hu1.le)
  exact lt_of_le_of_ne (tprod_nonneg hle)
    (TauCeti.tprod_one_sub_pow_ne_zero (by rw [Real.norm_of_nonneg hu0.le]; exact hu1)).symm

private lemma summable_thetaFactor_sub_one {c : ℝ} (hc : 0 < c) (m : ℕ) (t : ℝ) :
    Summable fun r : ℕ ↦ ‖2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2‖ := by
  have hinj : Function.Injective (fun r : ℕ ↦ r + m) := fun a b h ↦ Nat.add_right_cancel h
  have h1 := ((summable_thetaCoeff_pow hc one_pos).comp_injective hinj).mul_left (2 * |t|)
  have h2 := (summable_thetaCoeff_pow hc two_pos).comp_injective hinj
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun r ↦ ?_) (h1.add h2)
  calc ‖2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2‖
      ≤ ‖2 * thetaCoeff c (r + m) * t‖ + ‖thetaCoeff c (r + m) ^ 2‖ := norm_add_le _ _
    _ = 2 * |t| * ((fun r ↦ thetaCoeff c r ^ 1) ∘ fun r ↦ r + m) r +
          ((fun r ↦ thetaCoeff c r ^ 2) ∘ fun r ↦ r + m) r := by
        simp only [Function.comp_apply, pow_one, Real.norm_eq_abs, abs_mul,
          abs_of_pos (two_pos : (0 : ℝ) < 2), abs_of_pos (thetaCoeff_pos c (r + m)), abs_sq]
        ring

private lemma multipliable_thetaFactor {c : ℝ} (hc : 0 < c) (m : ℕ) (t : ℝ) :
    Multipliable fun r : ℕ ↦ 1 + 2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2 :=
  (multipliable_one_add_of_summable (summable_thetaFactor_sub_one hc m t)).congr fun r ↦ by ring

private lemma thetaTail_pos_of_forall_pos {c : ℝ} (hc : 0 < c) (m : ℕ) {t : ℝ}
    (hterm : ∀ r : ℕ, 0 < 1 + 2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2) :
    0 < ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2) := by
  rw [show (∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2)) =
      ∏' r : ℕ, (1 + (2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2)) from
    tprod_congr fun _ ↦ by ring]
  exact lt_of_le_of_ne (tprod_nonneg fun r ↦ by linarith [hterm r])
    (tprod_one_add_ne_zero_of_summable (fun r ↦ by linarith [hterm r])
      (summable_thetaFactor_sub_one hc m t)).symm

/-- Cosine specialization of `thetaTilde`: `θ̃(c; cos(2π x)) = θ(c; x)`. -/
theorem thetaTilde_cos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    thetaTilde c (Real.cos (2 * Real.pi * x)) = jacobiTheta3 c x := by
  set q : ℂ := (Real.exp (-Real.pi * c) : ℂ)
  set z : ℂ := Complex.exp (Real.pi * Complex.I * x)
  have hq : ‖q‖ < 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
  have hjtp := jacobi_triple_product hq (Complex.exp_ne_zero (Real.pi * Complex.I * x))
  have hRHS : (∑' k : ℤ, q ^ (k ^ 2) * z ^ (2 * k)) = (jacobiTheta3 c x : ℂ) := by
    rw [jacobiTheta3_eq_tsum_complex]
    refine tsum_congr fun k ↦ ?_
    have hq_pow : q ^ (k ^ 2) = (Real.exp (-Real.pi * (k : ℝ) ^ 2 * c) : ℂ) := by
      dsimp only [q]; rw [← Complex.ofReal_zpow, ← Real.rpow_intCast _ (k ^ 2),
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp]; push_cast; ring_nf
    have hz_pow : z ^ (2 * k) = Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) * (x : ℂ)) := by
      dsimp only [z]; rw [← Complex.exp_int_mul]; congr 1; push_cast; ring
    rw [hq_pow, hz_pow]
  have hm1 : Multipliable fun r : ℕ ↦ 1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c) := by
    have hu : ‖Real.exp (-2 * Real.pi * c)‖ < 1 := by
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_lt_one_iff.mpr (by nlinarith [Real.pi_pos])
    exact (TauCeti.multipliable_one_sub_pow_mul hu (1 : ℝ)).congr fun r ↦ by
      rw [mul_one, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  have hm2 : Multipliable fun r : ℕ ↦
      1 + 2 * Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) * Real.cos (2 * Real.pi * x) +
        Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c) :=
    (multipliable_thetaFactor hc 0 (Real.cos (2 * Real.pi * x))).congr fun r ↦ by
      simp only [thetaCoeff, add_zero, ← Real.exp_nat_mul]; congr 2; ring
  have hmap1 : HasProd (fun r : ℕ ↦ ((1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c) : ℝ) : ℂ))
      ((∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c)) : ℝ) : ℂ) :=
    hm1.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  have hmap2 : HasProd (fun r : ℕ ↦ ((1 + 2 * Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) *
        Real.cos (2 * Real.pi * x) + Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c) : ℝ) : ℂ))
      ((∏' r : ℕ, (1 + 2 * Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) * Real.cos (2 * Real.pi * x) +
        Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c)) : ℝ) : ℂ) :=
    hm2.hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  have hLHS :
      (∏' r : ℕ, (1 - q ^ (2 * (r + 1))) * (1 + q ^ (2 * r + 1) * z ^ 2) *
          (1 + q ^ (2 * r + 1) * z⁻¹ ^ 2)) =
        (thetaTilde c (Real.cos (2 * Real.pi * x)) : ℂ) := by
    rw [thetaTilde_def, Complex.ofReal_mul, ← hmap1.tprod_eq, ← hmap2.tprod_eq,
      ← hmap1.multipliable.tprod_mul hmap2.multipliable]
    refine tprod_congr fun r ↦ ?_
    have hz2 : z ^ 2 + z⁻¹ ^ 2 = (2 * Real.cos (2 * Real.pi * x) : ℂ) := by
      have hzsq : z ^ 2 = Complex.exp (((2 * Real.pi * x : ℝ) : ℂ) * Complex.I) := by
        dsimp only [z]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hzinv : z⁻¹ ^ 2 = Complex.exp (((-(2 * Real.pi * x) : ℝ) : ℂ) * Complex.I) := by
        dsimp only [z]; rw [← Complex.exp_neg, ← Complex.exp_nat_mul]; congr 1; push_cast; ring
      rw [hzsq, hzinv]
      refine Complex.ext ?_ ?_
      · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.mul_re,
          Complex.re_ofNat, Complex.ofReal_re, Complex.im_ofNat, Complex.ofReal_im, mul_zero,
          sub_zero]
        ring
      · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.mul_im,
          Complex.re_ofNat, Complex.ofReal_im, Complex.im_ofNat, Complex.ofReal_re, mul_zero]
        ring
    have hzprod : z ^ 2 * z⁻¹ ^ 2 = 1 := by
      rw [← mul_pow, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_pow]
    have hq_even : q ^ (2 * (r + 1)) = (Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c) : ℂ) := by
      dsimp only [q]; rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hq_odd : q ^ (2 * r + 1) = (Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) : ℂ) := by
      dsimp only [q]; rw [← Complex.ofReal_pow, ← Real.exp_nat_mul]; congr 2; push_cast; ring
    have hq_sq : q ^ (2 * r + 1) * q ^ (2 * r + 1) =
        (Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c) : ℂ) := by
      rw [hq_odd, ← Complex.ofReal_mul, ← Real.exp_add]; congr 2; ring
    calc (1 - q ^ (2 * (r + 1))) * (1 + q ^ (2 * r + 1) * z ^ 2) *
          (1 + q ^ (2 * r + 1) * z⁻¹ ^ 2)
        = (1 - q ^ (2 * (r + 1))) * (1 + q ^ (2 * r + 1) * (z ^ 2 + z⁻¹ ^ 2) +
            (q ^ (2 * r + 1) * q ^ (2 * r + 1)) * (z ^ 2 * z⁻¹ ^ 2)) := by ring
      _ = (1 - (Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c) : ℂ)) *
            (1 + (Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) : ℂ) *
              (2 * Real.cos (2 * Real.pi * x) : ℂ) +
              (Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c) : ℂ) * 1) := by
          rw [hz2, hzprod, hq_even, hq_sq, hq_odd]
      _ = _ := by push_cast; ring
  exact Complex.ofReal_injective (hLHS.symm.trans (hjtp.trans hRHS))

/-- Negated cosine relation for `thetaTilde`: `θ̃(c; -cos(2π x)) = θ(c; x + 1/2)`. -/
theorem thetaTilde_neg_cos {c : ℝ} (hc : 0 < c) (x : ℝ) :
    thetaTilde c (-Real.cos (2 * Real.pi * x)) = jacobiTheta3 c (x + 1 / 2) := by
  have hcos : -Real.cos (2 * Real.pi * x) = Real.cos (2 * Real.pi * (x + 1 / 2)) := by
    rw [show 2 * Real.pi * (x + 1 / 2) = 2 * Real.pi * x + Real.pi by ring, Real.cos_add_pi]
  rw [hcos, thetaTilde_cos hc]

/-- Equivalence between `thetaTilde c t` and `jacobiTheta3 c (arccos t / (2π))` on `[-1, 1]`. -/
theorem thetaTilde_eq_jacobiTheta3_arccos {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    thetaTilde c t = jacobiTheta3 c (Real.arccos t / (2 * Real.pi)) := by
  have hcos : Real.cos (2 * Real.pi * (Real.arccos t / (2 * Real.pi))) = t := by
    rw [mul_div_cancel₀ _ (by positivity), Real.cos_arccos ht.1 ht.2]
  conv_lhs => rw [← hcos]
  exact thetaTilde_cos hc _

/-- Chebyshev first-kind series expansion of `thetaTilde c t` on `[-1, 1]`. -/
theorem thetaTilde_eq_chebyshev_tsum {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    thetaTilde c t =
      1 + 2 * ∑' k : ℕ, Real.exp (-Real.pi * ((k + 1 : ℕ) : ℝ) ^ 2 * c) *
        (Polynomial.Chebyshev.T ℝ (k + 1)).eval t := by
  rw [thetaTilde_eq_jacobiTheta3_arccos hc ht, jacobiTheta3_eq_one_add_two_tsum hc]
  congr 2
  refine tsum_congr fun k ↦ ?_
  congr 1
  have hcos : Real.cos (2 * Real.pi * ((k + 1 : ℕ) : ℝ) * (Real.arccos t / (2 * Real.pi))) =
      Real.cos (((((k + 1 : ℕ) : ℤ) : ℝ)) * Real.arccos t) := by
    congr 1; push_cast; field_simp [Real.pi_ne_zero]
  rw [hcos, ← Polynomial.Chebyshev.T_real_cos (Real.arccos t) ((k + 1 : ℕ) : ℤ),
    Real.cos_arccos ht.1 ht.2]
  push_cast; rfl

/-- `thetaTilde c t` is strictly positive for all `0 < c` and `-1 ≤ t`. -/
theorem thetaTilde_pos {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : -1 ≤ t) : 0 < thetaTilde c t := by
  rw [thetaTilde_def]
  refine mul_pos (thetaPrefactor_pos hc) ?_
  rw [show (∏' r : ℕ, (1 + 2 * Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) * t +
        Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c))) =
      ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + 0) * t + thetaCoeff c (r + 0) ^ 2) from
    tprod_congr fun r ↦ by simp only [thetaCoeff, add_zero, ← Real.exp_nat_mul]; congr 2; ring]
  exact thetaTail_pos_of_forall_pos hc 0 fun r ↦ by
    nlinarith [sq_pos_of_pos (sub_pos.mpr (thetaCoeff_lt_one hc (r + 0))), thetaCoeff_pos c (r + 0)]

/-! ### 4. Smoothness and Absolute / Complete Monotonicity -/

private noncomputable def thetaFactorC (c : ℝ) (r : ℕ) (w : ℂ) : ℂ :=
  1 + 2 * (thetaCoeff c r : ℂ) * w + (thetaCoeff c r : ℂ) ^ 2

private lemma hasProdLocallyUniformlyOn_thetaFactorC {c : ℝ} (hc : 0 < c) (m : ℕ) :
    HasProdLocallyUniformlyOn (fun r w ↦ thetaFactorC c (r + m) w)
      (fun w ↦ ∏' r : ℕ, thetaFactorC c (r + m) w) Set.univ := by
  refine hasProdLocallyUniformlyOn_of_forall_compact isOpen_univ fun K _ hK ↦ ?_
  obtain ⟨R₀, hR₀⟩ := hK.isBounded.subset_closedBall (0 : ℂ)
  set R : ℝ := max R₀ 1
  have hKR : K ⊆ Metric.closedBall (0 : ℂ) R :=
    hR₀.trans (Metric.closedBall_subset_closedBall (le_max_left _ _))
  have hinj : Function.Injective (fun r : ℕ ↦ r + m) := fun a b h ↦ Nat.add_right_cancel h
  have hu : Summable fun r : ℕ ↦ 2 * R * thetaCoeff c (r + m) + thetaCoeff c (r + m) ^ 2 := by
    have h1 := ((summable_thetaCoeff_pow hc one_pos).comp_injective hinj).mul_left (2 * R)
    have h2 := (summable_thetaCoeff_pow hc two_pos).comp_injective hinj
    simpa only [Function.comp_def, pow_one] using h1.add h2
  have hhp := Summable.hasProdUniformlyOn_nat_one_add
    (f := fun r w ↦ thetaFactorC c (r + m) w - 1) hK hu
    (.of_forall fun r w hw ↦ by
      have hwR : ‖w‖ ≤ R := by simpa [Metric.mem_closedBall, dist_zero_right] using hKR hw
      calc ‖thetaFactorC c (r + m) w - 1‖
          = ‖2 * (thetaCoeff c (r + m) : ℂ) * w + (thetaCoeff c (r + m) : ℂ) ^ 2‖ := by
            simp only [thetaFactorC]; ring_nf
        _ ≤ ‖2 * (thetaCoeff c (r + m) : ℂ) * w‖ + ‖(thetaCoeff c (r + m) : ℂ) ^ 2‖ :=
            norm_add_le _ _
        _ = 2 * thetaCoeff c (r + m) * ‖w‖ + thetaCoeff c (r + m) ^ 2 := by
            rw [norm_mul, norm_mul, norm_pow, Complex.norm_ofNat, Complex.norm_real,
              Real.norm_of_nonneg (thetaCoeff_pos c (r + m)).le]
        _ ≤ 2 * R * thetaCoeff c (r + m) + thetaCoeff c (r + m) ^ 2 := by
            nlinarith [thetaCoeff_pos c (r + m)])
    fun r ↦ by simp only [thetaFactorC]; fun_prop
  simpa only [add_sub_cancel] using hhp

private lemma differentiable_thetaTailC {c : ℝ} (hc : 0 < c) (m : ℕ) :
    Differentiable ℂ (fun w ↦ ∏' r : ℕ, thetaFactorC c (r + m) w) := by
  have hlim := (hasProdLocallyUniformlyOn_thetaFactorC hc m).tendstoLocallyUniformlyOn_finsetRange
  refine differentiableOn_univ.mp <| hlim.differentiableOn (.of_forall fun N ↦ ?_) isOpen_univ
  simpa only [Finset.prod_fn] using DifferentiableOn.finsetProd (s := Set.univ) fun r _ ↦ by
    change DifferentiableOn ℂ
      (fun w ↦ 1 + 2 * (thetaCoeff c (r + m) : ℂ) * w + (thetaCoeff c (r + m) : ℂ) ^ 2) Set.univ
    fun_prop

private lemma thetaTailC_ofReal {c : ℝ} (hc : 0 < c) (m : ℕ) (t : ℝ) :
    (∏' r : ℕ, thetaFactorC c (r + m) (t : ℂ)) =
      ((∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2) : ℝ) : ℂ) := by
  have hmap : HasProd (fun r : ℕ ↦ ((1 + 2 * thetaCoeff c (r + m) * t +
        thetaCoeff c (r + m) ^ 2 : ℝ) : ℂ))
      ((∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2) : ℝ) : ℂ) :=
    (multipliable_thetaFactor hc m t).hasProd.map Complex.ofRealHom Complex.continuous_ofReal
  rw [← hmap.tprod_eq]
  exact tprod_congr fun r ↦ by simp only [thetaFactorC]; push_cast; ring

private lemma contDiff_thetaTail {c : ℝ} (hc : 0 < c) (m : ℕ) :
    ContDiff ℝ ⊤ fun t : ℝ ↦ ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * t +
      thetaCoeff c (r + m) ^ 2) := by
  have hC : ContDiff ℝ ⊤ fun t : ℝ ↦ ∏' r : ℕ, thetaFactorC c (r + m) (t : ℂ) :=
    ((differentiable_thetaTailC hc m).contDiff (n := ⊤)).restrict_scalars ℝ |>.comp
      Complex.ofRealCLM.contDiff
  have hre : (fun t : ℝ ↦ ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * t +
      thetaCoeff c (r + m) ^ 2)) =
      fun t : ℝ ↦ (∏' r : ℕ, thetaFactorC c (r + m) (t : ℂ)).re := by
    ext t; rw [thetaTailC_ofReal hc m t, Complex.ofReal_re]
  rw [hre]
  exact Complex.reCLM.contDiff.comp hC

private lemma thetaTilde_eq_mul_prefix_tail {c : ℝ} (hc : 0 < c) (m : ℕ) (t : ℝ) :
    thetaTilde c t = (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) *
      ((∏ r ∈ Finset.range m, (1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2)) *
        ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * t + thetaCoeff c (r + m) ^ 2)) := by
  have hsplit := (multipliable_thetaFactor hc m t).prod_mul_tprod_nat_mul'
    (f := fun r ↦ 1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2)
  rw [thetaTilde_def]
  congr 1
  have hcongr : (∏' r : ℕ, (1 + 2 * Real.exp (-(2 * r + 1 : ℝ) * Real.pi * c) * t +
        Real.exp (-2 * (2 * r + 1 : ℝ) * Real.pi * c))) =
      ∏' r : ℕ, (1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2) :=
    tprod_congr fun r ↦ by simp only [thetaCoeff, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  exact hcongr.trans hsplit.symm

/-- `thetaTilde c` is infinitely differentiable (real-analytic, `C^⊤`) on `ℝ` for `0 < c`. -/
theorem contDiff_thetaTilde {c : ℝ} (hc : 0 < c) : ContDiff ℝ ⊤ (thetaTilde c) := by
  have heq : thetaTilde c = fun t ↦
      (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) *
        ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + 0) * t + thetaCoeff c (r + 0) ^ 2) := by
    ext t; rw [thetaTilde_eq_mul_prefix_tail hc 0 t, Finset.prod_range_zero, one_mul]
  rw [heq]
  exact contDiff_const.mul (contDiff_thetaTail hc 0)

private lemma iteratedDeriv_ofReal_re {F : ℂ → ℂ} (hF : Differentiable ℂ F) (f : ℝ → ℝ)
    (hf : ∀ t : ℝ, F (t : ℂ) = (f t : ℂ)) (k : ℕ) (t : ℝ) :
    iteratedDeriv k f t = (iteratedDeriv k F (t : ℂ)).re := by
  induction k generalizing F f with
  | zero => simpa [iteratedDeriv_zero] using congrArg Complex.re (hf t).symm
  | succ k ih =>
    have hdiff_deriv : Differentiable ℂ (deriv F) :=
      (hF.contDiff (n := 2)).differentiable_deriv_two
    have hcd_f : ContDiff ℝ ⊤ f := by
      have hre : f = fun x : ℝ ↦ (F (x : ℂ)).re := by ext x; rw [hf x, Complex.ofReal_re]
      rw [hre]
      exact Complex.reCLM.contDiff.comp
        (((hF.contDiff (n := ⊤)).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff)
    have hderiv_re : ∀ s : ℝ, deriv F (s : ℂ) = ((deriv f s : ℝ) : ℂ) := fun s ↦ by
      have h1 : HasDerivAt (fun x : ℝ ↦ F (x : ℂ)) (deriv F (s : ℂ)) s :=
        (hF (s : ℂ)).hasDerivAt.comp_ofReal
      have hf_diff : DifferentiableAt ℝ f s := (hcd_f.differentiable (by simp)) s
      have h2 : HasDerivAt (fun x : ℝ ↦ F (x : ℂ)) ((deriv f s : ℝ) : ℂ) s := by
        have hcomp : (fun x : ℝ ↦ F (x : ℂ)) = fun x : ℝ ↦ (f x : ℂ) := funext hf
        rw [hcomp]
        exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt s hf_diff.hasDerivAt).congr_deriv rfl
      exact h1.unique h2
    rw [iteratedDeriv_succ', iteratedDeriv_succ']
    exact ih hdiff_deriv (deriv f) hderiv_re

private lemma tendstoLocallyUniformlyOn_iteratedDeriv {F : ℕ → ℂ → ℂ} {G : ℂ → ℂ}
    (hF : ∀ n : ℕ, Differentiable ℂ (F n))
    (hlim : TendstoLocallyUniformlyOn F G atTop Set.univ) (k : ℕ) :
    TendstoLocallyUniformlyOn (fun n ↦ iteratedDeriv k (F n))
      (iteratedDeriv k G) atTop Set.univ := by
  induction k generalizing F G with
  | zero => simpa only [iteratedDeriv_zero] using hlim
  | succ k ih =>
    simp only [iteratedDeriv_succ']
    exact ih (fun n ↦ ((hF n).contDiff (n := 2)).differentiable_deriv_two)
      (hlim.deriv (.of_forall fun n ↦ (hF n).differentiableOn) isOpen_univ)

private lemma iteratedDeriv_linearFactor_nonneg {a b t : ℝ} (ht : 0 ≤ 1 + 2 * a * t + b)
    (ha : 0 ≤ a) (i : ℕ) : 0 ≤ iteratedDeriv i (fun x : ℝ ↦ 1 + 2 * a * x + b) t := by
  rcases i with _ | _ | i'
  · simpa [iteratedDeriv_zero] using ht
  · have hd : HasDerivAt (fun x : ℝ ↦ 1 + 2 * a * x + b) (2 * a) t := by
      simpa using (((hasDerivAt_id t).const_mul (2 * a)).const_add 1).add_const b
    rw [iteratedDeriv_one, hd.deriv]; positivity
  · have hderiv : deriv (fun x : ℝ ↦ 1 + 2 * a * x + b) = fun _ ↦ 2 * a := funext fun x ↦
      (by simpa using (((hasDerivAt_id x).const_mul (2 * a)).const_add 1).add_const b :
        HasDerivAt _ (2 * a) x).deriv
    have h2 : deriv^[2] (fun x : ℝ ↦ 1 + 2 * a * x + b) = 0 := by
      ext x; simp [Function.iterate_succ, hderiv]
    have hzero : ∀ k : ℕ, deriv^[k] (0 : ℝ → ℝ) = 0 := fun k ↦ by
      induction k with
      | zero => rfl
      | succ k ih => ext x; simp only [Function.iterate_succ', Function.comp_apply, ih]; simp
    rw [iteratedDeriv_eq_iterate, show i' + 1 + 1 = i' + 2 by omega,
      Function.iterate_add_apply, h2, hzero]; rfl

private lemma iteratedDeriv_prod_linear_pos {c : ℝ} (hc : 0 < c) (m N : ℕ) {t : ℝ} (ht : -1 ≤ t) :
    (∀ k : ℕ, 0 ≤ iteratedDeriv k
        (fun s ↦ ∏ r ∈ Finset.range N, (1 + 2 * thetaCoeff c (r + m) * s +
          thetaCoeff c (r + m) ^ 2)) t) ∧
      0 < iteratedDeriv N
        (fun s ↦ ∏ r ∈ Finset.range N, (1 + 2 * thetaCoeff c (r + m) * s +
          thetaCoeff c (r + m) ^ 2)) t := by
  induction N with
  | zero =>
    refine ⟨fun k ↦ ?_, by simp⟩
    cases k with
    | zero => simp
    | succ k' => simp [iteratedDeriv_const]
  | succ N ih =>
    let f_N : ℝ → ℝ := fun x ↦ 1 + 2 * thetaCoeff c (N + m) * x + thetaCoeff c (N + m) ^ 2
    let P_N : ℝ → ℝ := fun s ↦ ∏ r ∈ Finset.range N,
      (1 + 2 * thetaCoeff c (r + m) * s + thetaCoeff c (r + m) ^ 2)
    have hsplit : (fun s ↦ ∏ r ∈ Finset.range (N + 1),
        (1 + 2 * thetaCoeff c (r + m) * s + thetaCoeff c (r + m) ^ 2)) = f_N * P_N := by
      ext x; simp only [f_N, P_N, Pi.mul_apply]; rw [Finset.prod_range_succ, mul_comm]
    have hf0 : 0 < f_N t := by
      dsimp only [f_N]
      nlinarith [sq_pos_of_pos (sub_pos.mpr (thetaCoeff_lt_one hc (N + m))),
        thetaCoeff_pos c (N + m)]
    have hf1 : deriv f_N t = 2 * thetaCoeff c (N + m) := by
      have hd : HasDerivAt f_N (2 * thetaCoeff c (N + m)) t := by
        dsimp only [f_N]
        simpa using (((hasDerivAt_id t).const_mul (2 * thetaCoeff c (N + m))).const_add
          1).add_const (thetaCoeff c (N + m) ^ 2)
      exact hd.deriv
    have hf_diff : ContDiff ℝ ⊤ f_N := by dsimp only [f_N]; fun_prop
    have hP_diff : ContDiff ℝ ⊤ P_N := by
      dsimp only [P_N]; exact contDiff_prod fun r _ ↦ by fun_prop
    have hterm_nn : ∀ k i : ℕ,
        0 ≤ (k.choose i : ℝ) * iteratedDeriv i f_N t * iteratedDeriv (k - i) P_N t := fun k i ↦
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
        (iteratedDeriv_linearFactor_nonneg hf0.le (thetaCoeff_pos c (N + m)).le i)) (ih.1 (k - i))
    rw [hsplit]
    refine ⟨fun k ↦ ?_, ?_⟩
    · rw [iteratedDeriv_mul (hf_diff.contDiffAt.of_le (by simp))
        (hP_diff.contDiffAt.of_le (by simp))]
      exact Finset.sum_nonneg fun i _ ↦ hterm_nn k i
    · rw [iteratedDeriv_mul (hf_diff.contDiffAt.of_le (by simp))
        (hP_diff.contDiffAt.of_le (by simp))]
      have hterm1 : 0 < ((N + 1).choose 1 : ℝ) * iteratedDeriv 1 f_N t *
          iteratedDeriv (N + 1 - 1) P_N t := by
        rw [Nat.choose_one_right, iteratedDeriv_one, hf1, Nat.add_sub_cancel]
        exact mul_pos (mul_pos (by positivity) (mul_pos two_pos (thetaCoeff_pos c (N + m)))) ih.2
      exact lt_of_lt_of_le hterm1 (Finset.single_le_sum (fun i _ ↦ hterm_nn (N + 1) i)
        (Finset.mem_range.mpr (by omega)))

private lemma iteratedDeriv_thetaTail_nonneg {c : ℝ} (hc : 0 < c) (m k : ℕ) {t : ℝ}
    (ht : -1 ≤ t) :
    0 ≤ iteratedDeriv k
      (fun s ↦ ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * s + thetaCoeff c (r + m) ^ 2)) t := by
  let P_C : ℕ → ℂ → ℂ := fun N w ↦ ∏ r ∈ Finset.range N, thetaFactorC c (r + m) w
  let P_R : ℕ → ℝ → ℝ := fun N s ↦ ∏ r ∈ Finset.range N, (1 + 2 * thetaCoeff c (r + m) * s +
    thetaCoeff c (r + m) ^ 2)
  have hP_C_diff : ∀ N : ℕ, Differentiable ℂ (P_C N) := fun N ↦
    Differentiable.fun_finsetProd fun r _ ↦ by
      change Differentiable ℂ
        (fun w ↦ 1 + 2 * (thetaCoeff c (r + m) : ℂ) * w + (thetaCoeff c (r + m) : ℂ) ^ 2)
      fun_prop
  have hlim := tendstoLocallyUniformlyOn_iteratedDeriv hP_C_diff
    (hasProdLocallyUniformlyOn_thetaFactorC hc m).tendstoLocallyUniformlyOn_finsetRange k
  have htend : Tendsto (fun N : ℕ ↦ (iteratedDeriv k (P_C N) (t : ℂ)).re) atTop
      (𝓝 (iteratedDeriv k (fun w ↦ ∏' r : ℕ, thetaFactorC c (r + m) w) (t : ℂ)).re) :=
    (Complex.continuous_re.tendsto _).comp (hlim.tendsto_at (Set.mem_univ (t : ℂ)))
  have hPR_eq : ∀ N : ℕ, iteratedDeriv k (P_R N) t = (iteratedDeriv k (P_C N) (t : ℂ)).re :=
    fun N ↦ iteratedDeriv_ofReal_re (hP_C_diff N) (P_R N) (fun s ↦ by
      simp only [P_C, P_R, thetaFactorC]; push_cast; rfl) k t
  have htail_eq : iteratedDeriv k
      (fun s ↦ ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + m) * s + thetaCoeff c (r + m) ^ 2)) t =
      (iteratedDeriv k (fun w ↦ ∏' r : ℕ, thetaFactorC c (r + m) w) (t : ℂ)).re :=
    iteratedDeriv_ofReal_re (differentiable_thetaTailC hc m) _ (thetaTailC_ofReal hc m) k t
  rw [htail_eq]
  refine ge_of_tendsto htend (.of_forall fun N ↦ ?_)
  rw [← hPR_eq N]
  exact (iteratedDeriv_prod_linear_pos hc m N ht).1 k

/-- **Strict absolute monotonicity of `thetaTilde`**: for `0 < c`, every iterated derivative of
`thetaTilde c` is strictly positive on `[-1, 1]`. -/
theorem iteratedDeriv_thetaTilde_pos {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) : 0 < iteratedDeriv n (thetaTilde c) t := by
  let P_R : ℝ → ℝ := fun s ↦
    ∏ r ∈ Finset.range n, (1 + 2 * thetaCoeff c r * s + thetaCoeff c r ^ 2)
  let T_R : ℝ → ℝ := fun s ↦
    ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + n) * s + thetaCoeff c (r + n) ^ 2)
  have heq : thetaTilde c = fun s ↦
      (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) * (P_R s * T_R s) :=
    funext (thetaTilde_eq_mul_prefix_tail hc n)
  have hP_diff : ContDiff ℝ ⊤ P_R := by
    dsimp only [P_R]; exact contDiff_prod fun r _ ↦ by fun_prop
  rw [heq, iteratedDeriv_const_mul_field, iteratedDeriv_fun_mul
    (hP_diff.contDiffAt.of_le (by simp)) ((contDiff_thetaTail hc n).contDiffAt.of_le (by simp))]
  refine mul_pos (thetaPrefactor_pos hc) ?_
  have hpre := iteratedDeriv_prod_linear_pos hc 0 n ht.1
  simp only [add_zero] at hpre
  have hterm_nn : ∀ i : ℕ, 0 ≤ (n.choose i : ℝ) * iteratedDeriv i P_R t *
      iteratedDeriv (n - i) T_R t :=
    fun i ↦ mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hpre.1 i))
      (iteratedDeriv_thetaTail_nonneg hc n (n - i) ht.1)
  have htail_pos : 0 < T_R t := thetaTail_pos_of_forall_pos hc n fun r ↦ by
    nlinarith [sq_pos_of_pos (sub_pos.mpr (thetaCoeff_lt_one hc (r + n))),
      thetaCoeff_pos c (r + n), ht.1]
  have hlast : 0 < (n.choose n : ℝ) * iteratedDeriv n P_R t * iteratedDeriv (n - n) T_R t := by
    rw [Nat.choose_self, Nat.sub_self, iteratedDeriv_zero]
    exact mul_pos (mul_pos (by norm_num) hpre.2) htail_pos
  exact lt_of_lt_of_le hlast (Finset.single_le_sum (fun i _ ↦ hterm_nn i)
    (Finset.mem_range.mpr (Nat.lt_succ_self n)))

/-- `thetaTilde c` is strictly increasing on `[-1, 1]` for `0 < c`. -/
theorem deriv_thetaTilde_pos {c : ℝ} (hc : 0 < c) {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < deriv (thetaTilde c) t := by
  simpa only [iteratedDeriv_one] using iteratedDeriv_thetaTilde_pos hc 1 ht

/-- `thetaTilde c` is strictly monotone on `[-1, 1]` for `0 < c`. -/
theorem strictMonoOn_thetaTilde {c : ℝ} (hc : 0 < c) :
    StrictMonoOn (thetaTilde c) (Set.Icc (-1 : ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc (-1 : ℝ) 1) (contDiff_thetaTilde hc).continuous.continuousOn
    fun _ hx ↦ deriv_thetaTilde_pos hc (interior_subset hx)

/-- `thetaTilde c` is `AbsolutelyMonotoneOn` on `[-1, 1]` for `0 < c`. -/
theorem absolutelyMonotoneOn_thetaTilde {c : ℝ} (hc : 0 < c) :
    AbsolutelyMonotoneOn (thetaTilde c) (Set.Icc (-1) 1) :=
  AbsolutelyMonotoneOn.of_contDiff ((contDiff_thetaTilde hc).of_le (by simp))
    fun n _ ht ↦ (iteratedDeriv_thetaTilde_pos hc n ht).le

private noncomputable def logDerivMargin (c : ℝ) : ℝ :=
  (1 - thetaCoeff c 0) ^ 2 / (4 * thetaCoeff c 0)

private noncomputable def logDerivFloor (c : ℝ) : ℝ :=
  (1 - thetaCoeff c 0) ^ 2 / 2

private lemma logDerivMargin_pos {c : ℝ} (hc : 0 < c) : 0 < logDerivMargin c :=
  div_pos (sq_pos_of_pos (sub_pos.mpr (thetaCoeff_lt_one hc 0)))
    (mul_pos (by norm_num) (thetaCoeff_pos c 0))

private lemma logDerivFloor_pos {c : ℝ} (hc : 0 < c) : 0 < logDerivFloor c :=
  div_pos (sq_pos_of_pos (sub_pos.mpr (thetaCoeff_lt_one hc 0))) two_pos

private lemma re_thetaFactorC_gt_floor {c : ℝ} (hc : 0 < c) {w : ℂ}
    (hw : -1 - logDerivMargin c < w.re) (r : ℕ) :
    logDerivFloor c < (thetaFactorC c r w).re := by
  have har : thetaCoeff c r ≤ thetaCoeff c 0 := thetaCoeff_antitone hc (Nat.zero_le r)
  have har0 := thetaCoeff_pos c r
  have har1 := thetaCoeff_lt_one hc r
  have ha01 := thetaCoeff_lt_one hc 0
  have hre : (thetaFactorC c r w).re = 1 + 2 * thetaCoeff c r * w.re + thetaCoeff c r ^ 2 := by
    simp [thetaFactorC, Complex.add_re, Complex.mul_re, sq]
  rw [hre]
  have h1 : 1 + 2 * thetaCoeff c r * (-1 - logDerivMargin c) + thetaCoeff c r ^ 2 <
      1 + 2 * thetaCoeff c r * w.re + thetaCoeff c r ^ 2 := by nlinarith
  have h2 : (1 - thetaCoeff c 0) ^ 2 ≤ (1 - thetaCoeff c r) ^ 2 := by nlinarith
  have h3 : 2 * thetaCoeff c r * logDerivMargin c ≤ 2 * thetaCoeff c 0 * logDerivMargin c :=
    mul_le_mul_of_nonneg_right (by linarith) (logDerivMargin_pos hc).le
  have h4 : 2 * thetaCoeff c 0 * logDerivMargin c = logDerivFloor c := by
    dsimp only [logDerivMargin, logDerivFloor]; field_simp [(thetaCoeff_pos c 0).ne']; norm_num
  have h5 : 1 + 2 * thetaCoeff c r * (-1 - logDerivMargin c) + thetaCoeff c r ^ 2 =
      (1 - thetaCoeff c r) ^ 2 - 2 * thetaCoeff c r * logDerivMargin c := by ring
  dsimp only [logDerivFloor] at h4 ⊢
  linarith

private lemma real_thetaFactor_gt_floor {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : -1 - logDerivMargin c < t) (r : ℕ) :
    logDerivFloor c < 1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2 := by
  have h := re_thetaFactorC_gt_floor hc (w := (t : ℂ)) (by simpa using ht) r
  have hre : (thetaFactorC c r (t : ℂ)).re = 1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2 := by
    simp [thetaFactorC, sq]
  rwa [hre] at h

private lemma logDeriv_thetaTilde_eq {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : -1 - logDerivMargin c < t) :
    deriv (thetaTilde c) t / thetaTilde c t =
      ∑' r : ℕ, 2 * thetaCoeff c r / (1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2) := by
  let U : Set ℂ := {w : ℂ | -1 - logDerivMargin c < w.re}
  have hne : ∀ r : ℕ, thetaFactorC c (r + 0) (t : ℂ) ≠ 0 := fun r h0 ↦ by
    have := congrArg Complex.re h0; rw [Complex.zero_re] at this
    linarith [re_thetaFactorC_gt_floor hc (w := (t : ℂ)) (by simpa using ht) (r + 0),
      logDerivFloor_pos hc]
  have hloc : MultipliableLocallyUniformlyOn (fun r w ↦ thetaFactorC c (r + 0) w) U :=
    ((hasProdLocallyUniformlyOn_thetaFactorC hc 0).mono
      (Set.subset_univ U)).multipliableLocallyUniformlyOn
  have hld_val : ∀ r : ℕ, logDeriv (thetaFactorC c (r + 0)) (t : ℂ) =
      ((2 * thetaCoeff c r /
        (1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2) : ℝ) : ℂ) := fun r ↦ by
    have hd : HasDerivAt (thetaFactorC c (r + 0)) (2 * (thetaCoeff c r : ℂ)) (t : ℂ) := by
      convert (((hasDerivAt_id (t : ℂ)).const_mul
        (2 * (thetaCoeff c r : ℂ))).const_add 1).add_const
        ((thetaCoeff c r : ℂ) ^ 2) using 1
      · funext x; simp [thetaFactorC, add_zero]
      · ring
    rw [logDeriv_apply, hd.deriv]; simp only [thetaFactorC, add_zero]; push_cast; ring
  have hsum_ld : Summable fun r : ℕ ↦ logDeriv (thetaFactorC c (r + 0)) (t : ℂ) := by
    refine ((summable_thetaCoeff_pow hc one_pos).mul_left (2 / logDerivFloor c)).of_norm_bounded
      fun r ↦ ?_
    rw [hld_val r, Complex.norm_real, Real.norm_eq_abs, abs_div,
      abs_of_pos (mul_pos two_pos (thetaCoeff_pos c r))]
    have hden := real_thetaFactor_gt_floor hc ht r
    have hden_pos := lt_trans (logDerivFloor_pos hc) hden
    rw [abs_of_pos hden_pos]
    calc 2 * thetaCoeff c r / (1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2)
        ≤ 2 * thetaCoeff c r / logDerivFloor c :=
          div_le_div_of_nonneg_left (mul_pos two_pos (thetaCoeff_pos c r)).le
            (logDerivFloor_pos hc) hden.le
      _ = 2 / logDerivFloor c * thetaCoeff c r ^ 1 := by rw [pow_one]; ring
  let T_R : ℝ → ℝ :=
    fun s ↦ ∏' r : ℕ, (1 + 2 * thetaCoeff c (r + 0) * s + thetaCoeff c (r + 0) ^ 2)
  have htail_pos : 0 < T_R t := thetaTail_pos_of_forall_pos hc 0 fun r ↦
    lt_trans (logDerivFloor_pos hc) (real_thetaFactor_gt_floor hc ht (r + 0))
  have hprod_ne : (∏' r : ℕ, thetaFactorC c (r + 0) (t : ℂ)) ≠ 0 := by
    rw [thetaTailC_ofReal hc 0 t, Complex.ofReal_ne_zero]; exact htail_pos.ne'
  have hlog := logDeriv_tprod_eq_tsum (isOpen_lt continuous_const Complex.continuous_re)
    (by simpa [U] using ht) hne
    (fun r ↦ by
      change DifferentiableOn ℂ
        (fun w ↦ 1 + 2 * (thetaCoeff c (r + 0) : ℂ) * w + (thetaCoeff c (r + 0) : ℂ) ^ 2) U
      fun_prop)
    hsum_ld hloc hprod_ne
  have hderiv_C : deriv (fun w ↦ ∏' r : ℕ, thetaFactorC c (r + 0) w) (t : ℂ) =
      ((deriv T_R t : ℝ) : ℂ) := by
    have h1 : HasDerivAt (fun x : ℝ ↦ ∏' r : ℕ, thetaFactorC c (r + 0) (x : ℂ))
        (deriv (fun w ↦ ∏' r : ℕ, thetaFactorC c (r + 0) w) (t : ℂ)) t :=
      ((differentiable_thetaTailC hc 0) (t : ℂ)).hasDerivAt.comp_ofReal
    have ht_diff : DifferentiableAt ℝ T_R t :=
      ((contDiff_thetaTail hc 0).differentiable (by simp)) t
    have h2 : HasDerivAt (fun x : ℝ ↦ ∏' r : ℕ, thetaFactorC c (r + 0) (x : ℂ))
        ((deriv T_R t : ℝ) : ℂ) t := by
      have hcomp : (fun x : ℝ ↦ ∏' r : ℕ, thetaFactorC c (r + 0) (x : ℂ)) =
          fun x : ℝ ↦ (T_R x : ℂ) := funext (thetaTailC_ofReal hc 0)
      rw [hcomp]
      exact (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t ht_diff.hasDerivAt).congr_deriv rfl
    exact h1.unique h2
  have hLHS : logDeriv (fun w ↦ ∏' r : ℕ, thetaFactorC c (r + 0) w) (t : ℂ) =
      ((deriv (thetaTilde c) t / thetaTilde c t : ℝ) : ℂ) := by
    have hpre : (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) ≠ 0 :=
      (thetaPrefactor_pos hc).ne'
    have htilde : thetaTilde c = fun s ↦
        (∏' r : ℕ, (1 - Real.exp (-2 * Real.pi * (r + 1 : ℝ) * c))) * T_R s := by
      ext s; rw [thetaTilde_eq_mul_prefix_tail hc 0 s, Finset.prod_range_zero, one_mul]
    rw [logDeriv_apply, hderiv_C, thetaTailC_ofReal hc 0 t, ← Complex.ofReal_div]
    congr 1; rw [htilde, deriv_const_mul_field]
    exact (mul_div_mul_left (deriv T_R t) (T_R t) hpre).symm
  rw [hLHS] at hlog
  have hre := congrArg Complex.re hlog
  rw [Complex.ofReal_re, Complex.re_tsum hsum_ld] at hre
  rw [hre]
  exact tsum_congr fun r ↦ by rw [hld_val r, Complex.ofReal_re]

private noncomputable def logDerivTerm (c : ℝ) (n r : ℕ) (s : ℝ) : ℝ :=
  (-1 : ℝ) ^ n * (n.factorial : ℝ) * (2 * thetaCoeff c r) ^ (n + 1) /
    (1 + 2 * thetaCoeff c r * s + thetaCoeff c r ^ 2) ^ (n + 1)

private lemma hasDerivAt_logDerivTerm {c : ℝ} (hc : 0 < c) (n r : ℕ) {s : ℝ}
    (hs : -1 - logDerivMargin c < s) :
    HasDerivAt (logDerivTerm c n r) (logDerivTerm c (n + 1) r s) s := by
  have hden := (lt_trans (logDerivFloor_pos hc) (real_thetaFactor_gt_floor hc hs r)).ne'
  have hd : HasDerivAt (fun x : ℝ ↦ 1 + 2 * thetaCoeff c r * x + thetaCoeff c r ^ 2)
      (2 * thetaCoeff c r) s := by
    simpa using (((hasDerivAt_id s).const_mul (2 * thetaCoeff c r)).const_add 1).add_const
      (thetaCoeff c r ^ 2)
  have hmul := ((hd.fun_pow (n + 1)).inv (pow_ne_zero (n + 1) hden)).const_mul
    ((-1 : ℝ) ^ n * (n.factorial : ℝ) * (2 * thetaCoeff c r) ^ (n + 1))
  convert hmul using 1
  · funext x; simp [logDerivTerm, div_eq_mul_inv]
  · simp only [logDerivTerm, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      pow_succ (-1 : ℝ) n, pow_succ (2 * thetaCoeff c r) (n + 1), Nat.add_sub_cancel]
    have hp : (1 + 2 * thetaCoeff c r * s + thetaCoeff c r ^ 2) ^ (n + 1) =
        (1 + 2 * thetaCoeff c r * s + thetaCoeff c r ^ 2) ^ n *
          (1 + 2 * thetaCoeff c r * s + thetaCoeff c r ^ 2) := pow_succ _ n
    rw [pow_succ _ (n + 1), hp]; field_simp [hden]

private lemma summable_logDerivTerm_bound {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Summable fun r : ℕ ↦ (n.factorial : ℝ) * (2 / logDerivFloor c) ^ (n + 1) *
      thetaCoeff c r ^ (n + 1) :=
  (summable_thetaCoeff_pow hc (Nat.succ_pos n)).mul_left _

private lemma norm_logDerivTerm_le {c : ℝ} (hc : 0 < c) (n r : ℕ) {s : ℝ}
    (hs : -1 - logDerivMargin c < s) :
    ‖logDerivTerm c n r s‖ ≤
      (n.factorial : ℝ) * (2 / logDerivFloor c) ^ (n + 1) * thetaCoeff c r ^ (n + 1) := by
  have hf_gt := real_thetaFactor_gt_floor hc hs r
  have hf_pos := lt_trans (logDerivFloor_pos hc) hf_gt
  rw [logDerivTerm, Real.norm_eq_abs, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one,
    one_pow, one_mul, abs_of_pos (Nat.cast_pos.mpr n.factorial_pos),
    abs_of_pos (pow_pos (mul_pos two_pos (thetaCoeff_pos c r)) _),
    abs_of_pos (pow_pos hf_pos _), mul_pow, div_pow,
    show (n.factorial : ℝ) * (2 ^ (n + 1) / logDerivFloor c ^ (n + 1)) * thetaCoeff c r ^ (n + 1) =
      (n.factorial : ℝ) * (2 ^ (n + 1) * thetaCoeff c r ^ (n + 1)) / logDerivFloor c ^ (n + 1) by
      ring]
  exact div_le_div_of_nonneg_left
    (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg (by positivity)
      (pow_nonneg (thetaCoeff_pos c r).le _)))
    (pow_pos (logDerivFloor_pos hc) _)
    (pow_le_pow_left₀ (logDerivFloor_pos hc).le hf_gt.le _)

private lemma iteratedDeriv_logDeriv_thetaTilde_eq {c : ℝ} (hc : 0 < c) (n : ℕ) {t : ℝ}
    (ht : -1 - logDerivMargin c < t) :
    iteratedDeriv n (fun s ↦ deriv (thetaTilde c) s / thetaTilde c s) t =
      ∑' r : ℕ, logDerivTerm c n r t := by
  have hs₀ : (-1 : ℝ) ∈ Set.Ioi (-1 - logDerivMargin c) := by
    simp only [Set.mem_Ioi]; linarith [logDerivMargin_pos hc]
  induction n generalizing t with
  | zero =>
    rw [iteratedDeriv_zero, logDeriv_thetaTilde_eq hc ht]
    exact tsum_congr fun r ↦ by simp [logDerivTerm]
  | succ n ih =>
    have hev : iteratedDeriv n (fun s ↦ deriv (thetaTilde c) s / thetaTilde c s) =ᶠ[𝓝 t]
        fun x ↦ ∑' r : ℕ, logDerivTerm c n r x := by
      filter_upwards [isOpen_Ioi.mem_nhds ht] with x hx; exact ih hx
    have hsum₀ : Summable fun r : ℕ ↦ logDerivTerm c n r (-1) :=
      (summable_logDerivTerm_bound hc n).of_norm_bounded fun r ↦ norm_logDerivTerm_le hc n r hs₀
    have hd := hasDerivAt_tsum_of_isPreconnected (summable_logDerivTerm_bound hc (n + 1))
      isOpen_Ioi isPreconnected_Ioi (fun r x hx ↦ hasDerivAt_logDerivTerm hc n r hx)
      (fun r x hx ↦ norm_logDerivTerm_le hc (n + 1) r hx) hs₀ hsum₀ ht
    rw [iteratedDeriv_succ, hev.deriv_eq, hd.deriv]

/-- **Strict complete monotonicity of `thetaTilde`'s logarithmic derivative (derivative signs)**:
for `0 < c`, `n : ℕ`, and `t ∈ [-1, 1]`,
`0 < (-1)^n * iteratedDeriv n (fun s ↦ deriv (thetaTilde c) s / thetaTilde c s) t`. -/
theorem neg_one_pow_mul_iteratedDeriv_logDeriv_thetaTilde_pos {c : ℝ} (hc : 0 < c) (n : ℕ)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    0 < (-1 : ℝ) ^ n * iteratedDeriv n (fun s ↦ deriv (thetaTilde c) s / thetaTilde c s) t := by
  have ht' : -1 - logDerivMargin c < t := by linarith [ht.1, logDerivMargin_pos hc]
  rw [iteratedDeriv_logDeriv_thetaTilde_eq hc n ht', ← tsum_mul_left]
  have hsum : Summable fun r : ℕ ↦ (-1 : ℝ) ^ n * logDerivTerm c n r t :=
    ((summable_logDerivTerm_bound hc n).of_norm_bounded fun r ↦
      norm_logDerivTerm_le hc n r ht').mul_left _
  have hpos_term : ∀ r : ℕ, 0 < (-1 : ℝ) ^ n * logDerivTerm c n r t := fun r ↦ by
    have hden := lt_trans (logDerivFloor_pos hc) (real_thetaFactor_gt_floor hc ht' r)
    have hmul : (-1 : ℝ) ^ n * logDerivTerm c n r t =
        (n.factorial : ℝ) * (2 * thetaCoeff c r) ^ (n + 1) /
          (1 + 2 * thetaCoeff c r * t + thetaCoeff c r ^ 2) ^ (n + 1) := by
      dsimp only [logDerivTerm]
      rw [mul_div_assoc', ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq,
        one_pow, one_mul]
    rw [hmul]
    exact div_pos (mul_pos (Nat.cast_pos.mpr n.factorial_pos)
      (pow_pos (mul_pos two_pos (thetaCoeff_pos c r)) _)) (pow_pos hden _)
  exact hsum.tsum_pos (fun r ↦ (hpos_term r).le) 0 (hpos_term 0)

/-- `fun s ↦ deriv (thetaTilde c) s / thetaTilde c s` is `TauCeti.CompletelyMonotoneOn` on
`[-1, 1]` for `0 < c`. -/
theorem completelyMonotoneOn_logDeriv_thetaTilde {c : ℝ} (hc : 0 < c) :
    TauCeti.CompletelyMonotoneOn (fun s ↦ deriv (thetaTilde c) s / thetaTilde c s)
      (Set.Icc (-1) 1) := by
  have hu : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) := uniqueDiffOn_Icc (by norm_num)
  rw [TauCeti.CompletelyMonotoneOn.iff_neg_one_pow_mul_iteratedDerivWithin_nonneg hu]
  have hcd_deriv : ContDiff ℝ ∞ (deriv (thetaTilde c)) :=
    ((contDiff_thetaTilde hc).of_le (by simp)).iterate_deriv 1
  have hcd_at : ∀ x ∈ Set.Icc (-1 : ℝ) 1,
      ContDiffAt ℝ ∞ (fun s ↦ deriv (thetaTilde c) s / thetaTilde c s) x := fun x hx ↦
    hcd_deriv.contDiffAt.div (((contDiff_thetaTilde hc).of_le (by simp)).contDiffAt)
      (thetaTilde_pos hc hx.1).ne'
  refine ⟨fun x hx ↦ (hcd_at x hx).contDiffWithinAt, fun n x hx ↦ ?_⟩
  rw [iteratedDerivWithin_eq_iteratedDeriv hu ((hcd_at x hx).of_le (by simp)) hx]
  exact (neg_one_pow_mul_iteratedDeriv_logDeriv_thetaTilde_pos hc n hx).le

/-- Strict log-concavity inequality `θ̃(c; t) θ̃''(c; t) < θ̃'(c; t)²` on `[-1, 1]` for `0 < c`. -/
theorem thetaTilde_mul_second_deriv_lt_sq_deriv {c : ℝ} (hc : 0 < c) {t : ℝ}
    (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    thetaTilde c t * iteratedDeriv 2 (thetaTilde c) t < (deriv (thetaTilde c) t) ^ 2 := by
  have h1 := neg_one_pow_mul_iteratedDeriv_logDeriv_thetaTilde_pos hc 1 ht
  rw [pow_one, iteratedDeriv_one] at h1
  have hcd : ContDiff ℝ ∞ (thetaTilde c) := (contDiff_thetaTilde hc).of_le (by simp)
  have hd1 : DifferentiableAt ℝ (deriv (thetaTilde c)) t :=
    ((hcd.iterate_deriv 1).differentiable (by simp)) t
  have hd0 : DifferentiableAt ℝ (thetaTilde c) t := (hcd.differentiable (by simp)) t
  have hpos := thetaTilde_pos hc ht.1
  rw [deriv_fun_div hd1 hd0 hpos.ne'] at h1
  have hlt : (deriv (deriv (thetaTilde c)) t * thetaTilde c t -
      deriv (thetaTilde c) t * deriv (thetaTilde c) t) / thetaTilde c t ^ 2 < 0 := by linarith
  have hneg : deriv (deriv (thetaTilde c)) t * thetaTilde c t -
      deriv (thetaTilde c) t * deriv (thetaTilde c) t < 0 :=
    (div_neg_iff.mp hlt).elim (fun h ↦ absurd (sq_pos_of_pos hpos) h.2.not_gt) fun h ↦ h.1
  rw [iteratedDeriv_succ', iteratedDeriv_one]
  nlinarith

end Papers.arxiv_2307_15822
