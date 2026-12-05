module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Khalid Ahbli, "New results on the
   associated Meixner, Charlier, Laguerre, and Krawtchouk polynomials", arXiv:2306.05371 (v1),
   https://arxiv.org/abs/2306.05371. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_05371.AssocMeixnerRep
public import Papers.arxiv_2306_05371.BivariateHypergeom

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Balanced
import TauCeti.Analysis.Analytic.Binomial

/-!
# Generating Functions and Convolution Formula for Classical and Associated Meixner Polynomials

This module formalizes under standard Lean axioms the classical and weighted Meixner generating
functions (`\eqref{gener_MPP}` and `\eqref{gen_MP}`), the convolution identity expressing
associated Meixner polynomials in terms of classical Meixner polynomials (Proposition 2.2), and
the convergence-domain counterexample for the weighted generating function from Section 2 (with
Section 7 proofs) of Khalid Ahbli, *New results on the associated Meixner, Charlier, Laguerre, and
Krawtchouk polynomials* (`arXiv:2306.05371v1`).

## Main declarations

* `Papers.«arxiv-2306.05371».eval_meixnerPoly_eq_sum_choose_inv`,
  `Papers.«arxiv-2306.05371».hasSum_meixnerPoly_genFun`,
  `Papers.«arxiv-2306.05371».tsum_meixnerPoly_genFun`,
  `Papers.«arxiv-2306.05371».summable_norm_meixnerPoly_genFun`:
  exponential generating function and absolute summability for classical Meixner polynomials.
* `Papers.«arxiv-2306.05371».hasSum_meixnerPoly_weighted_genFun`,
  `Papers.«arxiv-2306.05371».tsum_meixnerPoly_weighted_genFun`:
  weighted Meixner generating function in terms of Appell's $F_1$.
* `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_convolution`,
  `Papers.«arxiv-2306.05371».eval_assocMeixnerPoly_convolution_pos`:
  convolution identity expressing $\mathscr{M}_n(x; \beta, c, \gamma)$ as a binomial sum of
  $M_{n-k}(x; \beta, c) M_k(-x - 1; 2 - \beta, c)$.
* `Papers.«arxiv-2306.05371».meixner_weighted_genFun_diverges_counterexample`:
  concrete real counterexample showing divergence at $|t| > 1$ despite $|t| < |c|^{-1}$.

## Source correspondence

Source file: `main.tex` (`arXiv:2306.05371v1`), Sections 2 and 7.
-/

public section

namespace Papers.arxiv_2306_05371

open Finset Polynomial
open scoped Nat

section FirstGeneratingFunctionAndConvolution

/-- Finite expansion of the classical Meixner polynomial in powers of `c⁻¹`:
`M_n(x; β, c) = ∑_{k=0}^n (n.choose k) * (β + x)_{n - k} * (-x)_k * c⁻¹ ^ k` (`c ≠ 0`). -/
theorem eval_meixnerPoly_eq_sum_choose_inv (K : Type*) [Field K] [CharZero K] (β : K) {c : K}
    (x : K) (n : ℕ) (hc : c ≠ 0) :
    (meixnerPoly K β c n).eval x = ∑ k ∈ range (n + 1),
      (n.choose k : K) * (ascPochhammer K (n - k)).eval (β + x) *
        (ascPochhammer K k).eval (-x) * c⁻¹ ^ k := by
  have hexpand : ∀ k ∈ range (n + 1),
      (n.choose k : K) * (ascPochhammer K (n - k)).eval (β + x) *
          (ascPochhammer K k).eval (-x) * c⁻¹ ^ k =
        ∑ r ∈ range (n - k + 1),
          (n.choose (k + r) : K) * ((k + r).choose k : K) *
            (ascPochhammer K (n - (k + r))).eval (β + ((k + r : ℕ) : K)) *
            (ascPochhammer K (k + r)).eval (-x) * (c⁻¹ ^ k * (-1 : K) ^ r) := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [← sum_choose_neg_one_pow_ascPochhammer (β + x) (β + (k : K)) (n - k),
      mul_sum, sum_mul, sum_mul]
    refine sum_congr rfl fun r hr ↦ ?_
    have hr_le : r ≤ n - k := Nat.lt_succ_iff.mp (mem_range.mp hr)
    have hcomb : (n.choose k : K) * ((n - k).choose r : K) =
        (n.choose (k + r) : K) * ((k + r).choose k : K) := by
      have h1 := Nat.choose_mul (n := n) (k := k + r) (s := k) (Nat.le_add_right k r)
      rw [Nat.add_sub_cancel_left] at h1
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → K) h1.symm
    have hx_split : (ascPochhammer K k).eval (-x) *
        (ascPochhammer K r).eval ((β + (k : K)) - (β + x)) =
        (ascPochhammer K (k + r)).eval (-x) := by
      rw [show (β + (k : K)) - (β + x) = -x + (k : K) by ring, ← ascPochhammer_add_eq (-x) k r]
    rw [show n - k - r = n - (k + r) by omega,
      show β + (k : K) + (r : K) = β + ((k + r : ℕ) : K) by push_cast; ring]
    linear_combination (ascPochhammer K (n - (k + r))).eval (β + ((k + r : ℕ) : K)) *
      (ascPochhammer K (k + r)).eval (-x) * (c⁻¹ ^ k * (-1 : K) ^ r) * hcomb +
      (n.choose k : K) * ((n - k).choose r : K) *
        (ascPochhammer K (n - (k + r))).eval (β + ((k + r : ℕ) : K)) *
        (c⁻¹ ^ k * (-1 : K) ^ r) * hx_split
  symm
  rw [sum_congr rfl hexpand]
  let F : ℕ → ℕ → K := fun k j ↦
    (n.choose j : K) * (j.choose k : K) *
      (ascPochhammer K (n - j)).eval (β + (j : K)) *
      (ascPochhammer K j).eval (-x) * (c⁻¹ ^ k * (-1 : K) ^ (j - k))
  have htri : (∑ k ∈ range (n + 1), ∑ r ∈ range (n - k + 1),
        (n.choose (k + r) : K) * ((k + r).choose k : K) *
          (ascPochhammer K (n - (k + r))).eval (β + ((k + r : ℕ) : K)) *
          (ascPochhammer K (k + r)).eval (-x) * (c⁻¹ ^ k * (-1 : K) ^ r)) =
      ∑ k ∈ range (n + 1), ∑ j ∈ Ico k (n + 1), F k j := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [sum_Ico_eq_sum_range, show n + 1 - k = n - k + 1 by omega]
    exact sum_congr rfl fun r _ ↦ by dsimp only [F]; rw [Nat.add_sub_cancel_left]
  rw [htri]
  simp_rw [range_eq_Ico]
  rw [sum_Ico_Ico_comm]
  simp_rw [← range_eq_Ico]
  rw [eval_meixnerPoly_eq_sum_choose K β x n hc]
  refine sum_congr rfl fun j _ ↦ ?_
  have hbin : ∑ k ∈ range (j + 1), F k j =
      (n.choose j : K) * (ascPochhammer K (n - j)).eval (β + (j : K)) *
        (ascPochhammer K j).eval (-x) *
        ∑ k ∈ range (j + 1), c⁻¹ ^ k * (-1 : K) ^ (j - k) * (j.choose k : K) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by dsimp only [F]; ring
  rw [hbin, ← add_pow c⁻¹ (-1 : K) j,
    show c⁻¹ + (-1 : K) = (1 - c) / c by field_simp [hc]; ring]

private lemma hasSum_binom_rpow_neg (a : ℝ) {z : ℝ} (hz : |z| < 1) :
    HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval a / (m ! : ℝ) * z ^ m) ((1 - z) ^ (-a)) ∧
      Summable (fun m : ℕ ↦ ‖(ascPochhammer ℝ m).eval a / (m ! : ℝ) * z ^ m‖) := by
  have hmc : ∀ m : ℕ, (ascPochhammer ℝ m).eval a / (m ! : ℝ) = Ring.multichoose a m := fun m ↦ by
    have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer a m
    rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at h1
    rw [div_eq_iff (Nat.cast_ne_zero.mpr m.factorial_ne_zero), ← h1, mul_comm]
  have hs : HasSum (fun m : ℕ ↦ (ascPochhammer ℝ m).eval a / (m ! : ℝ) * z ^ m)
      ((1 - z) ^ (-a)) := by
    have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := a) hz
    rw [Real.rpow_neg (by linarith [(abs_lt.mp hz).2]), ← one_div]
    exact h.congr_fun fun m ↦ by rw [hmc]
  have hmaj : HasSum (fun m : ℕ ↦
      (ascPochhammer ℝ m).eval (|a| + 1) / (m ! : ℝ) * |z| ^ m)
      ((1 - |z|) ^ (-(|a| + 1))) := by
    have hz' : |(|z|)| < 1 := by rwa [abs_abs]
    have h := TauCeti.hasSum_multichoose_mul_geometric_of_abs_lt_one (r := |a| + 1) hz'
    rw [Real.rpow_neg (by linarith), ← one_div]
    exact h.congr_fun fun m ↦ by
      have h1 := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (|a| + 1) m
      rw [nsmul_eq_mul, ascPochhammer_smeval_eq_eval] at h1
      rw [← h1, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr m.factorial_ne_zero)]
  refine ⟨hs, hmaj.summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun m ↦ ?_⟩
  have hle : |(ascPochhammer ℝ m).eval a| ≤ (ascPochhammer ℝ m).eval (|a| + 1) := by
    induction m with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_eval, ascPochhammer_succ_eval, abs_mul]
      exact mul_le_mul ih
        (by linarith [abs_add_le a (k : ℝ), abs_of_nonneg (Nat.cast_nonneg (α := ℝ) k)])
        (abs_nonneg _) (ascPochhammer_pos k (|a| + 1) (by positivity)).le
  have hmf : (0 : ℝ) < m ! := Nat.cast_pos.mpr m.factorial_pos
  rw [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_pos hmf]
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hle hmf.le)
    (pow_nonneg (abs_nonneg z) m)

private lemma meixnerPoly_cauchy_summand_eq (β x c t : ℝ) (hc : c ≠ 0) (n : ℕ) :
    ∑ k ∈ range (n + 1),
      ((ascPochhammer ℝ k).eval (β + x) / (k ! : ℝ) * (c * t) ^ k) *
        ((ascPochhammer ℝ (n - k)).eval (-x) / ((n - k)! : ℝ) * t ^ (n - k)) =
    (c * t) ^ n / (n ! : ℝ) * (meixnerPoly ℝ β c n).eval x := by
  have hrefl : ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ k).eval (β + x) / (k ! : ℝ) * (c * t) ^ k) *
          ((ascPochhammer ℝ (n - k)).eval (-x) / ((n - k)! : ℝ) * t ^ (n - k)) =
      ∑ k ∈ range (n + 1),
        ((ascPochhammer ℝ (n - k)).eval (β + x) / ((n - k)! : ℝ) * (c * t) ^ (n - k)) *
          ((ascPochhammer ℝ k).eval (-x) / (k ! : ℝ) * t ^ k) := by
    rw [← sum_range_reflect (fun k ↦
      ((ascPochhammer ℝ (n - k)).eval (β + x) / ((n - k)! : ℝ) * (c * t) ^ (n - k)) *
        ((ascPochhammer ℝ k).eval (-x) / (k ! : ℝ) * t ^ k)) (n + 1)]
    simp only [Nat.add_succ_sub_one, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.sub_sub_self hkn]
  rw [hrefl, eval_meixnerPoly_eq_sum_choose_inv ℝ β x n hc, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hch : (n.choose k : ℝ) * (k ! : ℝ) * (((n - k)! : ℝ)) = (n ! : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hpow : (c * t) ^ (n - k) * t ^ k = (c * t) ^ n * c⁻¹ ^ k := by
    rw [mul_pow, mul_pow, mul_assoc (c ^ (n - k)), mul_comm (t ^ (n - k)) (t ^ k), ← pow_add,
      Nat.add_sub_of_le hkn]
    have hcp : c ^ (n - k) = c ^ n * c⁻¹ ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hkn, pow_add, mul_assoc, ← mul_pow,
        mul_inv_cancel₀ hc, one_pow, mul_one]
    rw [hcp]; ring
  have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : (((n - k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hchn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
  calc ((ascPochhammer ℝ (n - k)).eval (β + x) / ((n - k)! : ℝ) * (c * t) ^ (n - k)) *
        ((ascPochhammer ℝ k).eval (-x) / (k ! : ℝ) * t ^ k)
      = ((c * t) ^ (n - k) * t ^ k) * ((ascPochhammer ℝ (n - k)).eval (β + x) *
          (ascPochhammer ℝ k).eval (-x) / ((k ! : ℝ) * ((n - k)! : ℝ))) := by ring
    _ = (c * t) ^ n / (n ! : ℝ) *
          ((n.choose k : ℝ) * (ascPochhammer ℝ (n - k)).eval (β + x) *
            (ascPochhammer ℝ k).eval (-x) * c⁻¹ ^ k) := by
        rw [hpow, ← hch]; field_simp [hkf, hnkf, hnf, hchn]

/-- Exponential-type generating function (`HasSum` form) for the classical Meixner polynomials:
`∑' n, (c * t)^n / n! * M_n(x; β, c) = (1 - c * t) ^ (-β - x) * (1 - t) ^ x`
when `c ≠ 0`, `|t| < 1`, and `|c * t| < 1`. -/
theorem hasSum_meixnerPoly_genFun (β x : ℝ) {c t : ℝ} (hc : c ≠ 0) (ht : |t| < 1)
    (hct : |c * t| < 1) :
    HasSum (fun n : ℕ ↦ (c * t) ^ n / (n ! : ℝ) * (meixnerPoly ℝ β c n).eval x)
      ((1 - c * t) ^ (-β - x) * (1 - t) ^ x) := by
  obtain ⟨h1, hn1⟩ := hasSum_binom_rpow_neg (β + x) hct
  obtain ⟨h2, hn2⟩ := hasSum_binom_rpow_neg (-x) ht
  rw [show -(β + x) = -β - x by ring] at h1
  rw [neg_neg] at h2
  have hcauchy := hasSum_sum_range_mul_of_summable_norm hn1 hn2
  rw [h1.tsum_eq, h2.tsum_eq] at hcauchy
  exact hcauchy.congr_fun fun n ↦ (meixnerPoly_cauchy_summand_eq β x c t hc n).symm

/-- `tsum` form of the classical Meixner generating function (`\eqref{gener_MPP}`). -/
theorem tsum_meixnerPoly_genFun (β x : ℝ) {c t : ℝ} (hc : c ≠ 0) (ht : |t| < 1)
    (hct : |c * t| < 1) :
    (∑' n : ℕ, (c * t) ^ n / (n ! : ℝ) * (meixnerPoly ℝ β c n).eval x) =
      (1 - c * t) ^ (-β - x) * (1 - t) ^ x :=
  (hasSum_meixnerPoly_genFun β x hc ht hct).tsum_eq

/-- Absolute summability of the classical Meixner generating function series for `c ≠ 0`,
`|t| < 1`, and `|c * t| < 1`. -/
theorem summable_norm_meixnerPoly_genFun (β x : ℝ) {c t : ℝ} (hc : c ≠ 0) (ht : |t| < 1)
    (hct : |c * t| < 1) :
    Summable (fun n : ℕ ↦ ‖(c * t) ^ n / (n ! : ℝ) * (meixnerPoly ℝ β c n).eval x‖) := by
  obtain ⟨_, hn1⟩ := hasSum_binom_rpow_neg (β + x) hct
  obtain ⟨_, hn2⟩ := hasSum_binom_rpow_neg (-x) ht
  exact (summable_norm_sum_mul_range_of_summable_norm hn1 hn2).congr fun n ↦
    congrArg norm (meixnerPoly_cauchy_summand_eq β x c t hc n)

private lemma ascPochhammer_div_succ_eq {K : Type*} [Field K] {γ : K} (n : ℕ)
    (hγ : ∀ k ≤ n, (k : K) + γ ≠ 0) :
    (ascPochhammer K n).eval γ / (ascPochhammer K n).eval (γ + 1) = γ / ((n : K) + γ) ∧
      (ascPochhammer K n).eval (γ + 1) ≠ 0 := by
  have hpoch_ne : (ascPochhammer K n).eval (γ + 1) ≠ 0 := by
    rw [Ne, ascPochhammer_eval_eq_zero_iff]; rintro ⟨j, hj, hj0⟩
    exact hγ (j + 1) (by omega) (by push_cast; linear_combination hj0)
  have hnγ : (n : K) + γ ≠ 0 := hγ n le_rfl
  refine ⟨(div_eq_div_iff hpoch_ne hnγ).mpr ?_, hpoch_ne⟩
  have h1 := Hypergeometric.ascPochhammer_eval_succ_left n γ
  have h2 := ascPochhammer_succ_eval n γ
  linear_combination h2.symm.trans h1

/-- Weighted generating function (`HasSum` form) for the classical Meixner polynomials in terms of
Appell's `F₁` (`\eqref{gen_MP}`), valid for `c ≠ 0`, `|t| < 1`, `|c * t| < 1`, and
`∀ n : ℕ, (n : ℝ) + γ ≠ 0`. -/
theorem hasSum_meixnerPoly_weighted_genFun (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) (hγ : ∀ n : ℕ, (n : ℝ) + γ ≠ 0) :
    HasSum (fun n : ℕ ↦
        γ * (c * t) ^ n / (((n : ℝ) + γ) * (n ! : ℝ)) * (meixnerPoly ℝ β c n).eval x)
      (appellF1 γ (x + β) (-x) (γ + 1) (c * t) t) := by
  have hF1_norm := summable_norm_appellF1Coeff γ (x + β) (-x) (γ + 1) hct ht
  have hdiag : appellF1 γ (x + β) (-x) (γ + 1) (c * t) t =
      ∑' n : ℕ, ∑ k ∈ range (n + 1),
        appellF1Coeff γ (x + β) (-x) (γ + 1) (c * t) t (n - k) k := by
    rw [appellF1_eq_tsum_tsum γ (x + β) (-x) (γ + 1) hct ht,
      ← tsum_cauchy_diag (fun k m ↦ appellF1Coeff γ (x + β) (-x) (γ + 1) (c * t) t m k)
        ((Equiv.summable_iff (Equiv.prodComm ℕ ℕ)).mpr hF1_norm)]
  have hterm_eq : ∀ n : ℕ,
      γ * (c * t) ^ n / (((n : ℝ) + γ) * (n ! : ℝ)) * (meixnerPoly ℝ β c n).eval x =
        ∑ k ∈ range (n + 1), appellF1Coeff γ (x + β) (-x) (γ + 1) (c * t) t (n - k) k := by
    intro n
    obtain ⟨hrat, hpoch_ne⟩ := ascPochhammer_div_succ_eq n (fun k _ ↦ hγ k)
    rw [eval_meixnerPoly_eq_sum_choose_inv ℝ β x n hc, mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hch : (n.choose k : ℝ) * (k ! : ℝ) * (((n - k)! : ℝ)) = (n ! : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
    have hpow : (c * t) ^ (n - k) * t ^ k = (c * t) ^ n * c⁻¹ ^ k := by
      rw [mul_pow, mul_pow, mul_assoc (c ^ (n - k)), mul_comm (t ^ (n - k)) (t ^ k), ← pow_add,
        Nat.add_sub_of_le hkn]
      have hcp : c ^ (n - k) = c ^ n * c⁻¹ ^ k := by
        conv_rhs => rw [← Nat.sub_add_cancel hkn, pow_add, mul_assoc, ← mul_pow,
          mul_inv_cancel₀ hc, one_pow, mul_one]
      rw [hcp]; ring
    have hkf : (k ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
    have hnkf : (((n - k)! : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    have hnγ : (n : ℝ) + γ ≠ 0 := hγ n
    have hchn : (n.choose k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
    rw [appellF1Coeff_def, Nat.sub_add_cancel hkn, show x + β = β + x by ring]
    calc γ * (c * t) ^ n / (((n : ℝ) + γ) * (n ! : ℝ)) *
          ((n.choose k : ℝ) * (ascPochhammer ℝ (n - k)).eval (β + x) *
            (ascPochhammer ℝ k).eval (-x) * c⁻¹ ^ k)
        = (γ / ((n : ℝ) + γ)) * (((c * t) ^ n * c⁻¹ ^ k) *
            ((n.choose k : ℝ) / (n ! : ℝ)) *
            ((ascPochhammer ℝ (n - k)).eval (β + x) * (ascPochhammer ℝ k).eval (-x))) := by
          field_simp [hnγ, hnf]
      _ = ((ascPochhammer ℝ n).eval γ * (ascPochhammer ℝ (n - k)).eval (β + x) *
            (ascPochhammer ℝ k).eval (-x)) /
          ((ascPochhammer ℝ n).eval (γ + 1) * ((n - k)! : ℝ) * (k ! : ℝ)) *
          (c * t) ^ (n - k) * t ^ k := by
        rw [← hrat, ← hpow, ← hch]; field_simp [hpoch_ne, hkf, hnkf, hnf, hchn]
  have hsummable : Summable (fun n : ℕ ↦
      γ * (c * t) ^ n / (((n : ℝ) + γ) * (n ! : ℝ)) * (meixnerPoly ℝ β c n).eval x) := by
    obtain ⟨C, _, hC⟩ : ∃ C > 0, ∀ n : ℕ, |γ / ((n : ℝ) + γ)| ≤ C := by
      let N : ℕ := ⌈|γ|⌉₊ + 1
      let C₀ : ℝ := ∑ k ∈ range N, |γ / ((k : ℝ) + γ)|
      refine ⟨C₀ + |γ| + 1, by positivity, fun n ↦ ?_⟩
      by_cases hn : n < N
      · exact (Finset.single_le_sum (s := range N) (f := fun k : ℕ ↦ |γ / ((k : ℝ) + γ)|)
          (fun _ _ ↦ abs_nonneg _) (mem_range.mpr hn)).trans (by linarith [abs_nonneg γ])
      · have hge1 : 1 ≤ (n : ℝ) + γ := by
          have h1 : (N : ℝ) ≤ n := by exact_mod_cast not_lt.mp hn
          have h2 : |γ| ≤ ⌈|γ|⌉₊ := Nat.le_ceil |γ|
          have h3 : -|γ| ≤ γ := neg_abs_le γ
          dsimp [N] at h1; push_cast at h1; linarith
        have hpos : 0 < (n : ℝ) + γ := by linarith
        have hle : |γ / ((n : ℝ) + γ)| ≤ |γ| := by
          rw [abs_div, abs_of_pos hpos]
          exact div_le_self (abs_nonneg γ) hge1
        have hC0_nonneg : 0 ≤ C₀ := sum_nonneg fun k _ ↦ abs_nonneg (γ / ((k : ℝ) + γ))
        linarith
    refine ((summable_norm_meixnerPoly_genFun β x hc ht hct).mul_left C).of_norm_bounded fun n ↦ ?_
    have hnγ : (n : ℝ) + γ ≠ 0 := hγ n
    have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
    rw [show γ * (c * t) ^ n / (((n : ℝ) + γ) * (n ! : ℝ)) * (meixnerPoly ℝ β c n).eval x =
      (γ / ((n : ℝ) + γ)) * ((c * t) ^ n / (n ! : ℝ) * (meixnerPoly ℝ β c n).eval x) by
        field_simp [hnγ, hnf],
      norm_mul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hC n) (norm_nonneg _)
  rw [hdiag, ← tsum_congr hterm_eq]
  exact hsummable.hasSum

/-- `tsum` form of the weighted classical Meixner generating function (`\eqref{gen_MP}`). -/
theorem tsum_meixnerPoly_weighted_genFun (β x : ℝ) {γ c t : ℝ} (hc : c ≠ 0)
    (ht : |t| < 1) (hct : |c * t| < 1) (hγ : ∀ n : ℕ, (n : ℝ) + γ ≠ 0) :
    (∑' n : ℕ, γ * (c * t) ^ n / (((n : ℝ) + γ) * (n ! : ℝ)) * (meixnerPoly ℝ β c n).eval x) =
      appellF1 γ (x + β) (-x) (γ + 1) (c * t) t :=
  (hasSum_meixnerPoly_weighted_genFun β x hc ht hct hγ).tsum_eq

/-! ### Subsection 2.2: Convolution Formula in Terms of Classical Meixner Polynomials -/

private noncomputable def truncPoly {R : Type*} [CommSemiring R] (N : ℕ) (f : ℕ → R) :
    Polynomial R :=
  ∑ r ∈ range (N + 1), Polynomial.monomial r (f r)

private lemma coeff_truncPoly_of_le {R : Type*} [CommSemiring R] {N r : ℕ} (f : ℕ → R)
    (hr : r ≤ N) : (truncPoly N f).coeff r = f r := by
  change (Polynomial.lcoeff R r) (∑ j ∈ range (N + 1), Polynomial.monomial j (f j)) = f r
  rw [map_sum, sum_eq_single r]
  · simp
  · intro j _ hj; simp [Polynomial.lcoeff_apply, hj]
  · intro hnot; exact (hnot (mem_range.mpr (Nat.lt_succ_of_le hr))).elim

private lemma coeff_mul_truncPoly_of_le {R : Type*} [CommSemiring R] {N m : ℕ} (f g : ℕ → R)
    (hm : m ≤ N) :
    (truncPoly N f * truncPoly N g).coeff m = ∑ k ∈ range (m + 1), f (m - k) * g k := by
  rw [Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  have hrefl : ∑ k ∈ range (m + 1), (truncPoly N f).coeff k * (truncPoly N g).coeff (m - k) =
      ∑ k ∈ range (m + 1), (truncPoly N f).coeff (m - k) * (truncPoly N g).coeff k := by
    rw [← sum_range_reflect (fun k ↦ (truncPoly N f).coeff (m - k) * (truncPoly N g).coeff k)
      (m + 1)]
    simp only [Nat.add_succ_sub_one, add_zero]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [Nat.sub_sub_self hkm]
  rw [hrefl]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
  rw [coeff_truncPoly_of_le f (by omega), coeff_truncPoly_of_le g (by omega)]

private lemma pochhammer_div_factorial_conv {K : Type*} [Field K] [CharZero K]
    (a b u : K) (s : ℕ) :
    ∑ k ∈ range (s + 1),
      ((ascPochhammer K (s - k)).eval a / (((s - k)! : K)) * u ^ (s - k)) *
        ((ascPochhammer K k).eval b / (k ! : K) * u ^ k) =
      (ascPochhammer K s).eval (a + b) / (s ! : K) * u ^ s := by
  have hsf : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
  have hrefl : ∑ k ∈ range (s + 1),
        ((ascPochhammer K (s - k)).eval a / (((s - k)! : K)) * u ^ (s - k)) *
          ((ascPochhammer K k).eval b / (k ! : K) * u ^ k) =
      ∑ j ∈ range (s + 1),
        ((ascPochhammer K j).eval a / (j ! : K) * u ^ j) *
          ((ascPochhammer K (s - j)).eval b / ((s - j)! : K) * u ^ (s - j)) := by
    rw [← sum_range_reflect (fun j ↦
      ((ascPochhammer K j).eval a / (j ! : K) * u ^ j) *
        ((ascPochhammer K (s - j)).eval b / ((s - j)! : K) * u ^ (s - j))) (s + 1)]
    simp only [Nat.add_succ_sub_one, add_zero]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    rw [Nat.sub_sub_self hjs]
  rw [hrefl]
  have hterm : ∀ j ∈ range (s + 1),
      ((ascPochhammer K j).eval a / (j ! : K) * u ^ j) *
        ((ascPochhammer K (s - j)).eval b / ((s - j)! : K) * u ^ (s - j)) =
      ((s.choose j : K) * (ascPochhammer K j).eval a * (ascPochhammer K (s - j)).eval b) *
        (u ^ s / (s ! : K)) := by
    intro j hj
    have hjs : j ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hch : (s.choose j : K) * (j ! : K) * (((s - j)! : K)) = (s ! : K) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hjs
    have hjf : (j ! : K) ≠ 0 := Nat.cast_ne_zero.mpr j.factorial_ne_zero
    have hsjf : (((s - j)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (s - j).factorial_ne_zero
    have hsj : (s.choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjs).ne'
    calc ((ascPochhammer K j).eval a / (j ! : K) * u ^ j) *
          ((ascPochhammer K (s - j)).eval b / ((s - j)! : K) * u ^ (s - j))
        = (u ^ j * u ^ (s - j)) *
            ((ascPochhammer K j).eval a * (ascPochhammer K (s - j)).eval b /
              ((j ! : K) * ((s - j)! : K))) := by ring
      _ = ((s.choose j : K) * (ascPochhammer K j).eval a * (ascPochhammer K (s - j)).eval b) *
            (u ^ s / (s ! : K)) := by
          rw [← pow_add, Nat.add_sub_of_le hjs, ← hch]; field_simp [hjf, hsjf, hsf, hsj]
  rw [sum_congr rfl hterm, ← sum_mul, ← ascPochhammer_eval_add_eq_sum a b s]; ring

private lemma meixner_scale_conv {K : Type*} [Field K] [CharZero K] (β : K) {c : K}
    (x : K) (r : ℕ) (hc : c ≠ 0) :
    c ^ r / (r ! : K) * (meixnerPoly K β c r).eval x =
      ∑ i ∈ range (r + 1),
        ((ascPochhammer K (r - i)).eval (β + x) / (((r - i)! : K)) * c ^ (r - i)) *
          ((ascPochhammer K i).eval (-x) / (i ! : K)) := by
  rw [eval_meixnerPoly_eq_sum_choose_inv K β x r hc, mul_sum]
  refine sum_congr rfl fun i hi ↦ ?_
  have hir : i ≤ r := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hch : (r.choose i : K) * (i ! : K) * (((r - i)! : K)) = (r ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hir
  have hcp : c ^ r * c⁻¹ ^ i = c ^ (r - i) := by
    conv_lhs => rw [← Nat.sub_add_cancel hir, pow_add, mul_assoc, ← mul_pow,
      mul_inv_cancel₀ hc, one_pow, mul_one]
  have hif : (i ! : K) ≠ 0 := Nat.cast_ne_zero.mpr i.factorial_ne_zero
  have hrif : (((r - i)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (r - i).factorial_ne_zero
  have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
  have hchn : (r.choose i : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hir).ne'
  calc c ^ r / (r ! : K) * ((r.choose i : K) * (ascPochhammer K (r - i)).eval (β + x) *
          (ascPochhammer K i).eval (-x) * c⁻¹ ^ i)
      = (c ^ r * c⁻¹ ^ i) * ((r.choose i : K) / (r ! : K)) *
          ((ascPochhammer K (r - i)).eval (β + x) * (ascPochhammer K i).eval (-x)) := by ring
    _ = _ := by rw [hcp, ← hch]; field_simp [hif, hrif, hrf, hchn]

private lemma meixner_dual_convolution_eq_geom {K : Type*} [Field K] [CharZero K] (β : K) {c : K}
    (x : K) (m : ℕ) (hc : c ≠ 0) :
    ∑ k ∈ range (m + 1),
      (c ^ (m - k) / (((m - k)! : K)) * (meixnerPoly K β c (m - k)).eval x) *
        (c ^ k / (k ! : K) * (meixnerPoly K (2 - β) c k).eval (-x - 1)) =
      ∑ p ∈ range (m + 1), c ^ p := by
  let f₁ : ℕ → K := fun r ↦ (ascPochhammer K r).eval (β + x) / (r ! : K) * c ^ r
  let f₂ : ℕ → K := fun r ↦ (ascPochhammer K r).eval (-x) / (r ! : K)
  let g₁ : ℕ → K := fun r ↦ (ascPochhammer K r).eval (1 - β - x) / (r ! : K) * c ^ r
  let g₂ : ℕ → K := fun r ↦ (ascPochhammer K r).eval (x + 1) / (r ! : K)
  have hv : ∀ r : ℕ, c ^ r / (r ! : K) * (meixnerPoly K β c r).eval x =
      ∑ i ∈ range (r + 1), f₁ (r - i) * f₂ i := fun r ↦ meixner_scale_conv β x r hc
  have hw : ∀ r : ℕ, c ^ r / (r ! : K) * (meixnerPoly K (2 - β) c r).eval (-x - 1) =
      ∑ i ∈ range (r + 1), g₁ (r - i) * g₂ i := fun r ↦ by
    simpa only [g₁, g₂, show 2 - β + (-x - 1) = 1 - β - x by ring,
      show -(-x - 1) = x + 1 by ring] using meixner_scale_conv (2 - β) (-x - 1) r hc
  have hpoly_lhs : ∑ k ∈ range (m + 1),
        (c ^ (m - k) / (((m - k)! : K)) * (meixnerPoly K β c (m - k)).eval x) *
          (c ^ k / (k ! : K) * (meixnerPoly K (2 - β) c k).eval (-x - 1)) =
      ((truncPoly m f₁ * truncPoly m f₂) * (truncPoly m g₁ * truncPoly m g₂)).coeff m := by
    rw [Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    have hrefl : ∑ k ∈ range (m + 1), (truncPoly m f₁ * truncPoly m f₂).coeff k *
          (truncPoly m g₁ * truncPoly m g₂).coeff (m - k) =
        ∑ k ∈ range (m + 1), (truncPoly m f₁ * truncPoly m f₂).coeff (m - k) *
          (truncPoly m g₁ * truncPoly m g₂).coeff k := by
      rw [← sum_range_reflect (fun k ↦ (truncPoly m f₁ * truncPoly m f₂).coeff (m - k) *
        (truncPoly m g₁ * truncPoly m g₂).coeff k) (m + 1)]
      simp only [Nat.add_succ_sub_one, add_zero]
      refine sum_congr rfl fun k hk ↦ ?_
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [Nat.sub_sub_self hkm]
    rw [hrefl]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [coeff_mul_truncPoly_of_le f₁ f₂ (by omega),
      coeff_mul_truncPoly_of_le g₁ g₂ hkm, ← hv (m - k), ← hw k]
  have hpoly_comm :
      ((truncPoly m f₁ * truncPoly m f₂) * (truncPoly m g₁ * truncPoly m g₂)).coeff m =
      ((truncPoly m f₁ * truncPoly m g₁) * (truncPoly m f₂ * truncPoly m g₂)).coeff m :=
    congrArg (fun p : Polynomial K ↦ p.coeff m) (by ring)
  rw [hpoly_lhs, hpoly_comm, Polynomial.coeff_mul, Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  dsimp only
  refine sum_congr rfl fun p hp ↦ ?_
  have hpm : p ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hp)
  rw [coeff_mul_truncPoly_of_le f₁ g₁ hpm, coeff_mul_truncPoly_of_le f₂ g₂ (by omega)]
  have hc1 : ∑ k ∈ range (p + 1), f₁ (p - k) * g₁ k = c ^ p := by
    dsimp only [f₁, g₁]
    rw [pochhammer_div_factorial_conv (β + x) (1 - β - x) c p,
      show β + x + (1 - β - x) = (1 : K) by ring, ascPochhammer_eval_one K p,
      div_self (Nat.cast_ne_zero.mpr p.factorial_ne_zero), one_mul]
  have hc2 : ∑ k ∈ range (m - p + 1), f₂ (m - p - k) * g₂ k = 1 := by
    have h := pochhammer_div_factorial_conv (-x) (x + 1) (1 : K) (m - p)
    simp only [one_pow, mul_one] at h
    dsimp only [f₂, g₂]
    rw [h, show -x + (x + 1) = (1 : K) by ring, ascPochhammer_eval_one K (m - p),
      div_self (Nat.cast_ne_zero.mpr (m - p).factorial_ne_zero)]
  rw [hc1, hc2, mul_one]

/-- Convolution formula expressing the associated Meixner polynomial in terms of classical Meixner
polynomials over any characteristic-zero field `K` (`c ≠ 0`, `∀ k ≤ n, k + γ ≠ 0`). -/
theorem eval_assocMeixnerPoly_convolution (K : Type*) [Field K] [CharZero K] (β : K) {c γ : K}
    (x : K) {n : ℕ} (hc : c ≠ 0) (hγ : ∀ k ≤ n, (k : K) + γ ≠ 0) :
    (n ! : K) * (assocMeixnerPoly K β c γ n).eval x / (ascPochhammer K n).eval (γ + 1) =
      ∑ k ∈ range (n + 1), (n.choose k : K) * (γ / ((k : K) + γ)) *
        (meixnerPoly K β c (n - k)).eval x * (meixnerPoly K (2 - β) c k).eval (-x - 1) := by
  let v : ℕ → K := fun r ↦ c ^ r / (r ! : K) * (meixnerPoly K β c r).eval x
  let w : ℕ → K := fun k ↦ c ^ k / (k ! : K) * (meixnerPoly K (2 - β) c k).eval (-x - 1)
  let h : ℕ → K := fun k ↦ (γ / ((k : K) + γ)) * w k
  let d : ℕ → K := fun m ↦ ∑ k ∈ range (m + 1), v (m - k) * h k
  let P : ℕ → K := fun m ↦ c⁻¹ ^ m * (ascPochhammer K m).eval (γ + 1) * d m
  have hv_rec : ∀ r : ℕ,
      ((r : K) + 1) * v (r + 1) - (c + 1) * (r : K) * v r +
        (if r = 0 then 0 else c * ((r : K) - 1) * v (r - 1)) =
      ((c - 1) * x + β * c) * v r - (if r = 0 then 0 else β * c * v (r - 1)) := fun r ↦ by
    have hm := mul_eval_meixnerPoly_succ K β x r hc
    dsimp only [v]
    have hrf : (r ! : K) ≠ 0 := Nat.cast_ne_zero.mpr r.factorial_ne_zero
    have hr1_ne : (r : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    have hv_succ : ((r : K) + 1) * (c ^ (r + 1) / ((r + 1)! : K) *
        (meixnerPoly K β c (r + 1)).eval x) =
        c ^ r / (r ! : K) * (c * (meixnerPoly K β c (r + 1)).eval x) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
      field_simp [hrf, hr1_ne]
    rw [hv_succ, hm]
    cases r with
    | zero => simp only [↓reduceIte, Nat.cast_zero, zero_mul, sub_zero, add_zero]; ring
    | succ s =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
      have hsf : (s ! : K) ≠ 0 := Nat.cast_ne_zero.mpr s.factorial_ne_zero
      have hs1 : ((s + 1 : ℕ) : K) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero s
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ c s]
      field_simp [hsf, hs1]; push_cast; ring
  have hd_theta : ∀ m ≤ n, ((m : K) + γ) * d m =
      (∑ k ∈ range (m + 1), ((m - k : ℕ) : K) * v (m - k) * h k) +
        γ * ∑ p ∈ range (m + 1), c ^ p := fun m hm ↦ by
    dsimp only [d]
    rw [← meixner_dual_convolution_eq_geom β x m hc, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have hkγ : (k : K) + γ ≠ 0 := hγ k (hkm.trans hm)
    dsimp only [h]
    rw [Nat.cast_sub hkm]; field_simp [hkγ]; ring
  have hP0 : P 0 = 1 := by
    have h0 : ((0 : ℕ) : K) + γ ≠ 0 := hγ 0 (Nat.zero_le n)
    rw [Nat.cast_zero, zero_add] at h0
    dsimp only [P, d, v, h, w]
    simp [div_self h0]
  have hPn : P n = (assocMeixnerPoly K β c γ n).eval x := by
    rw [assocMeixnerPoly_def]
    refine eq_eval_threeTermPoly_of_recurrence (q := P) hP0 (fun _ _ ↦ hc) fun m hm ↦ ?_
    have hm1_le : m + 1 ≤ n := hm
    have hd_step : (((m + 1 : ℕ) : K) + γ) * d (m + 1) -
        (c + 1) * ((m : K) + γ) * d m +
        (if m = 0 then 0 else c * (((m - 1 : ℕ) : K) + γ) * d (m - 1)) =
        ((c - 1) * x + β * c) * d m -
          (if m = 0 then 0 else β * c * d (m - 1)) := by
      have ht1 := hd_theta (m + 1) hm1_le
      have ht0 := hd_theta m (Nat.le_of_lt hm)
      have hgeom : (∑ p ∈ range (m + 2), c ^ p) - (c + 1) * (∑ p ∈ range (m + 1), c ^ p) +
          (if m = 0 then 0 else c * ∑ p ∈ range m, c ^ p) = 0 := by
        cases m with
        | zero => simp [sum_range_succ]; ring
        | succ s =>
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          rw [show s + 1 + 2 = (s + 2) + 1 by omega, show s + 1 + 1 = s + 2 by omega,
            sum_range_succ (fun p ↦ c ^ p) (s + 2), sum_range_succ (fun p ↦ c ^ p) (s + 1),
            pow_succ c (s + 1), pow_succ c s]; ring
      have htop_split : ∑ k ∈ range (m + 2), ((m + 1 - k : ℕ) : K) * v (m + 1 - k) * h k =
          ∑ k ∈ range (m + 1), ((m - k : ℕ) + 1 : K) * v (m - k + 1) * h k := by
        rw [sum_range_succ _ (m + 1), Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, add_zero]
        refine sum_congr rfl fun k hk ↦ ?_
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hk)
        rw [show m + 1 - k = m - k + 1 by omega, Nat.cast_add, Nat.cast_one]
      cases m with
      | zero =>
        simp only [↓reduceIte, add_zero, sub_zero] at hgeom htop_split ⊢
        rw [mul_assoc (c + 1), ht1, ht0, htop_split]
        have hv0 := hv_rec 0
        simp only [↓reduceIte, Nat.cast_zero, zero_add, mul_zero, sub_zero, add_zero] at hv0
        dsimp only [d]
        simp only [zero_add, range_one, sum_singleton, Nat.sub_zero, Nat.cast_zero, pow_zero]
          at hgeom ⊢
        linear_combination h 0 * hv0 + γ * hgeom
      | succ s =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
          at hgeom ⊢
        have htm1 := hd_theta s (by omega)
        rw [mul_assoc (c + 1), mul_assoc c, ht1, ht0, htm1, htop_split]
        have hprev_ext1 : ∑ k ∈ range (s + 1), ((s - k : ℕ) : K) * v (s - k) * h k =
            ∑ k ∈ range (s + 2),
              (if s + 1 - k = 0 then 0 else (((s + 1 - k : ℕ) : K) - 1) * v (s + 1 - k - 1)) *
                h k := by
          rw [sum_range_succ _ (s + 1)]
          simp only [Nat.sub_self, ↓reduceIte, zero_mul, add_zero]
          refine sum_congr rfl fun k hk ↦ ?_
          have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hne : s + 1 - k ≠ 0 := by omega
          rw [ite_eq_right hne, show s + 1 - k - 1 = s - k by omega,
            show ((s + 1 - k : ℕ) : K) - 1 = ((s - k : ℕ) : K) by
              rw [show s + 1 - k = (s - k) + 1 by omega]; push_cast; ring]
        have hprev_ext2 : d s = ∑ k ∈ range (s + 2),
            (if s + 1 - k = 0 then 0 else v (s + 1 - k - 1)) * h k := by
          dsimp only [d]
          rw [sum_range_succ _ (s + 1)]
          simp only [Nat.sub_self, ↓reduceIte, zero_mul, add_zero]
          refine sum_congr rfl fun k hk ↦ ?_
          have hks : k ≤ s := Nat.lt_succ_iff.mp (mem_range.mp hk)
          rw [ite_eq_right (by omega : s + 1 - k ≠ 0), show s + 1 - k - 1 = s - k by omega]
        have hsum_v : ∑ k ∈ range (s + 2),
            ((((s + 1 - k : ℕ) + 1 : K) * v (s + 1 - k + 1) -
              (c + 1) * ((s + 1 - k : ℕ) : K) * v (s + 1 - k) +
              (if s + 1 - k = 0 then 0
                else c * (((s + 1 - k : ℕ) : K) - 1) * v (s + 1 - k - 1))) -
              (((c - 1) * x + β * c) * v (s + 1 - k) -
                (if s + 1 - k = 0 then 0 else β * c * v (s + 1 - k - 1)))) * h k = 0 :=
          sum_eq_zero fun k _ ↦ by
            have hvr := hv_rec (s + 1 - k)
            rw [sub_eq_zero.mpr hvr, zero_mul]
        rw [hprev_ext1, hprev_ext2]; dsimp only [d]
        have hsum_v' : (∑ k ∈ range (s + 2), ((s + 1 - k : ℕ) + 1 : K) * v (s + 1 - k + 1) * h k) -
            (c + 1) * (∑ k ∈ range (s + 2), ((s + 1 - k : ℕ) : K) * v (s + 1 - k) * h k) +
            c * (∑ k ∈ range (s + 2), (if s + 1 - k = 0 then 0
              else (((s + 1 - k : ℕ) : K) - 1) * v (s + 1 - k - 1)) * h k) -
            (((c - 1) * x + β * c) * (∑ k ∈ range (s + 2), v (s + 1 - k) * h k) -
              β * c * ∑ k ∈ range (s + 2),
                (if s + 1 - k = 0 then 0 else v (s + 1 - k - 1)) * h k) = 0 := by
          conv_rhs => rw [← hsum_v]
          simp only [mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
          exact sum_congr rfl fun k _ ↦ by split_ifs <;> ring
        linear_combination hsum_v' + γ * hgeom
    dsimp only [P]
    have hpoch_m1 : (ascPochhammer K (m + 1)).eval (γ + 1) =
        (ascPochhammer K m).eval (γ + 1) * (((m + 1 : ℕ) : K) + γ) := by
      rw [ascPochhammer_succ_eval]; push_cast; ring
    have hc_pow : c * c⁻¹ ^ (m + 1) = c⁻¹ ^ m := by
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    cases m with
    | zero =>
      simp only [↓reduceIte, Nat.cast_zero, zero_add, mul_zero, sub_zero, pow_zero, one_mul,
        ascPochhammer_zero, Polynomial.eval_one] at hd_step hpoch_m1 ⊢
      rw [pow_one, ← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hc, one_mul, hpoch_m1]
      linear_combination hd_step
    | succ s =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        at hd_step ⊢
      have hpoch_s1 : (ascPochhammer K (s + 1)).eval (γ + 1) =
          (ascPochhammer K s).eval (γ + 1) * (((s + 1 : ℕ) : K) + γ) := by
        rw [ascPochhammer_succ_eval]; push_cast; ring
      have hc_inv_s : c⁻¹ ^ (s + 1) * c = c⁻¹ ^ s := by
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ hc, mul_one]
      have hL : c * (c⁻¹ ^ (s + 1 + 1) * (ascPochhammer K (s + 1 + 1)).eval (γ + 1) *
          d (s + 1 + 1)) =
          c⁻¹ ^ (s + 1) * (ascPochhammer K (s + 1)).eval (γ + 1) *
            ((((s + 1 + 1 : ℕ) : K) + γ) * d (s + 1 + 1)) := by
        rw [hpoch_m1, ← mul_assoc, ← mul_assoc, hc_pow]; ring
      have hR_prev : c⁻¹ ^ (s + 1) * (ascPochhammer K (s + 1)).eval (γ + 1) * (c * d s) =
          (((s + 1 : ℕ) : K) + γ) * (c⁻¹ ^ s * (ascPochhammer K s).eval (γ + 1) * d s) := by
        rw [hpoch_s1]; linear_combination (ascPochhammer K s).eval (γ + 1) *
          (((s + 1 : ℕ) : K) + γ) * d s * hc_inv_s
      rw [hL]
      have hd_rearr : (((s + 1 + 1 : ℕ) : K) + γ) * d (s + 1 + 1) =
          ((c - 1) * x + (c + 1) * (((s + 1 : ℕ) : K) + γ) + β * c) * d (s + 1) -
            (((s + 1 : ℕ) : K) + γ + β - 1) * (c * d s) := by
        push_cast at hd_step ⊢; linear_combination hd_step
      rw [hd_rearr]
      linear_combination -(((s + 1 : ℕ) : K) + γ + β - 1) * hR_prev
  obtain ⟨_, hpoch_ne⟩ := ascPochhammer_div_succ_eq n hγ
  rw [← hPn]
  dsimp only [P]
  rw [show (n ! : K) * (c⁻¹ ^ n * (ascPochhammer K n).eval (γ + 1) * d n) /
      (ascPochhammer K n).eval (γ + 1) = (n ! : K) * (c⁻¹ ^ n * d n) by
    field_simp [hpoch_ne]]
  dsimp only [d, v, h, w]
  rw [mul_sum, mul_sum]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hch : (n.choose k : K) * (k ! : K) * (((n - k)! : K)) = (n ! : K) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
  have hcp : c⁻¹ ^ n * (c ^ (n - k) * c ^ k) = 1 := by
    rw [← pow_add, Nat.sub_add_cancel hkn, ← mul_pow, inv_mul_cancel₀ hc, one_pow]
  have hkf : (k ! : K) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hnkf : (((n - k)! : K)) ≠ 0 := Nat.cast_ne_zero.mpr (n - k).factorial_ne_zero
  calc (n ! : K) * (c⁻¹ ^ n * ((c ^ (n - k) / ((n - k)! : K) * (meixnerPoly K β c (n - k)).eval x) *
        (γ / ((k : K) + γ) * (c ^ k / (k ! : K) * (meixnerPoly K (2 - β) c k).eval (-x - 1)))))
      = (c⁻¹ ^ n * (c ^ (n - k) * c ^ k)) * ((n ! : K) / ((k ! : K) * ((n - k)! : K))) *
          (γ / ((k : K) + γ)) * (meixnerPoly K β c (n - k)).eval x *
          (meixnerPoly K (2 - β) c k).eval (-x - 1) := by ring
    _ = _ := by rw [hcp, one_mul, ← hch]; field_simp [hkf, hnkf]

/-- Real `0 < γ` specialization of `eval_assocMeixnerPoly_convolution` (matching Proposition 2.2).
-/
theorem eval_assocMeixnerPoly_convolution_pos (β x : ℝ) {c γ : ℝ} (n : ℕ) (hc : c ≠ 0)
    (hγ : 0 < γ) :
    (n ! : ℝ) * (assocMeixnerPoly ℝ β c γ n).eval x / (ascPochhammer ℝ n).eval (γ + 1) =
      ∑ k ∈ range (n + 1), (n.choose k : ℝ) * (γ / ((k : ℝ) + γ)) *
        (meixnerPoly ℝ β c (n - k)).eval x * (meixnerPoly ℝ (2 - β) c k).eval (-x - 1) :=
  eval_assocMeixnerPoly_convolution ℝ β x hc fun k _ ↦ by linarith [Nat.cast_nonneg (α := ℝ) k]

/-- Counterexample to the stated convergence condition `|t| < |c|⁻¹` of `\eqref{gen_MP}` when
`|c| < 1`: at `c = 1 / 4`, `β = 2`, `γ = 1`, `x = -1`, `t = 2`, all stated conditions `0 < c`,
`c < 1`, `0 < β`, `0 < γ`, and `|t| = 2 < |c|⁻¹ = 4` hold, yet both the LHS generating series and
the RHS Appell `F₁` double series diverge because `|t| > 1`. -/
theorem meixner_weighted_genFun_diverges_counterexample :
    let c : ℝ := 1 / 4
    let β : ℝ := 2
    let γ : ℝ := 1
    let x : ℝ := -1
    let t : ℝ := 2
    0 < c ∧ c < 1 ∧ 0 < β ∧ 0 < γ ∧ |t| < |c|⁻¹ ∧
      ¬ Summable (fun n : ℕ ↦
          γ * (c * t) ^ n / (((n : ℝ) + γ) * (n ! : ℝ)) * (meixnerPoly ℝ β c n).eval x) ∧
      ¬ Summable (fun p : ℕ × ℕ ↦ appellF1Coeff γ (x + β) (-x) (γ + 1) (c * t) t p.1 p.2) := by
  dsimp only
  have h2pow_ge : ∀ n : ℕ, (n : ℝ) + 1 ≤ 2 ^ n := fun n ↦ by
    induction n with
    | zero => norm_num
    | succ m ih =>
      have h1 : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
      rw [pow_succ]; push_cast; linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, fun hsum ↦ ?_,
    fun hF1 ↦ ?_⟩
  · have hge1 : ∀ n : ℕ,
        1 ≤ ‖(1 : ℝ) * ((1 / 4 : ℝ) * 2) ^ n / (((n : ℝ) + 1) * (n ! : ℝ)) *
          (meixnerPoly ℝ 2 (1 / 4) n).eval (-1)‖ := by
      intro n
      have hM_ge : (n ! : ℝ) * 4 ^ n ≤ (meixnerPoly ℝ 2 (1 / 4) n).eval (-1) := by
        rw [eval_meixnerPoly_eq_sum_choose_inv ℝ 2 (-1) n (by norm_num)]
        have hterm : ∀ k ∈ range (n + 1),
            (n.choose k : ℝ) * (ascPochhammer ℝ (n - k)).eval (2 + (-1 : ℝ)) *
              (ascPochhammer ℝ k).eval (-(-1 : ℝ)) * (1 / 4 : ℝ)⁻¹ ^ k =
            (n ! : ℝ) * 4 ^ k := fun k hk ↦ by
          have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
          have hch : (n.choose k : ℝ) * (k ! : ℝ) * (((n - k)! : ℝ)) = (n ! : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn
          rw [show (2 : ℝ) + (-1 : ℝ) = 1 by norm_num, neg_neg,
            ascPochhammer_eval_one ℝ (n - k), ascPochhammer_eval_one ℝ k,
            show (1 / 4 : ℝ)⁻¹ = 4 by norm_num, ← hch]; ring
        rw [sum_congr rfl hterm]
        exact single_le_sum (f := fun k ↦ (n ! : ℝ) * 4 ^ k) (fun k _ ↦ by positivity)
          (mem_range.mpr (Nat.lt_succ_self n))
      have hpos_den : (0 : ℝ) < ((n : ℝ) + 1) * (n ! : ℝ) :=
        mul_pos (by positivity) (Nat.cast_pos.mpr n.factorial_pos)
      have hval_ge : 1 ≤ (1 : ℝ) * ((1 / 4 : ℝ) * 2) ^ n / (((n : ℝ) + 1) * (n ! : ℝ)) *
          (meixnerPoly ℝ 2 (1 / 4) n).eval (-1) := by
        have hbase : 1 ≤ ((1 / 2 : ℝ) ^ n / (((n : ℝ) + 1) * (n ! : ℝ))) *
            ((n ! : ℝ) * 4 ^ n) := by
          have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
          have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
          have hpow2 : (1 / 2 : ℝ) ^ n * 4 ^ n = 2 ^ n := by
            rw [← mul_pow]; norm_num
          have hsimp : ((1 / 2 : ℝ) ^ n / (((n : ℝ) + 1) * (n ! : ℝ))) * ((n ! : ℝ) * 4 ^ n) =
              2 ^ n / ((n : ℝ) + 1) := by
            rw [← hpow2]; field_simp [hnf, hn1]
          rw [hsimp, one_le_div (by positivity)]
          exact h2pow_ge n
        rw [one_mul, show (1 / 4 : ℝ) * 2 = 1 / 2 by norm_num]
        exact hbase.trans (mul_le_mul_of_nonneg_left hM_ge (by positivity))
      rw [Real.norm_eq_abs]
      exact hval_ge.trans (le_abs_self _)
    have ht0 := hsum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    obtain ⟨N, hN⟩ := ht0 (1 / 2) (by norm_num)
    have hlt := hN N le_rfl
    rw [dist_zero_right] at hlt
    linarith [hge1 N]
  · have hrow : Summable (fun n : ℕ ↦
        appellF1Coeff 1 (-1 + 2) (-(-1 : ℝ)) (1 + 1) ((1 / 4 : ℝ) * 2) 2 0 n) :=
      hF1.comp_injective (Prod.mk_right_injective 0)
    have hge1 : ∀ n : ℕ,
        1 ≤ ‖appellF1Coeff 1 (-1 + 2) (-(-1 : ℝ)) (1 + 1) ((1 / 4 : ℝ) * 2) 2 0 n‖ := by
      intro n
      have hval : appellF1Coeff 1 (-1 + 2) (-(-1 : ℝ)) (1 + 1) ((1 / 4 : ℝ) * 2) 2 0 n =
          2 ^ n / ((n : ℝ) + 1) := by
        rw [appellF1Coeff_def, zero_add, neg_neg, show (1 : ℝ) + 1 = 2 by norm_num,
          ascPochhammer_zero, Polynomial.eval_one, mul_one, Nat.factorial_zero, Nat.cast_one,
          pow_zero, mul_one, ascPochhammer_eval_one ℝ n]
        have hp2 : (ascPochhammer ℝ n).eval (2 : ℝ) = ((n : ℝ) + 1) * (n ! : ℝ) := by
          have h1 := Hypergeometric.ascPochhammer_eval_succ_left n (1 : ℝ)
          have h2 := ascPochhammer_succ_eval n (1 : ℝ)
          rw [one_mul, show (1 : ℝ) + 1 = 2 by norm_num] at h1
          rw [ascPochhammer_eval_one ℝ n] at h2
          linear_combination h1.symm.trans h2
        have hnf : (n ! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        rw [hp2]; field_simp [hnf, hn1]
      rw [hval, Real.norm_eq_abs, abs_of_nonneg (by positivity), one_le_div (by positivity)]
      exact h2pow_ge n
    have ht0 := hrow.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht0
    obtain ⟨N, hN⟩ := ht0 (1 / 2) (by norm_num)
    have hlt := hN N le_rfl
    rw [dist_zero_right] at hlt
    linarith [hge1 N]

end FirstGeneratingFunctionAndConvolution

end Papers.arxiv_2306_05371
