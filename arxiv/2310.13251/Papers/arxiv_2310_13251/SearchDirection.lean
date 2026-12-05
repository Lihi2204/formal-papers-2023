module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Jiangshan Wang, Zheng Peng, "Stochastic Conjugate Frameworks for Nonconvex and Nonsmooth
Optimization", arXiv:2310.13251, https://arxiv.org/abs/2310.13251. Original paper copyright
(c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2310_13251.Defs

import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Stochastic Conjugate Search-Direction Bounds and Strong Wolfe Recursion

Pathwise and expectation upper bounds on the squared norms of stochastic conjugate search
directions under the strong Wolfe curvature condition, the bounded Fletcher–Reeves ratio
condition, and regular-interval switching updates, for Wang and Peng, *Stochastic Conjugate
Frameworks for Nonconvex and Nonsmooth Optimization* (`arXiv:2310.13251`), from
`SCG.tex`.

## Main declarations

* `Papers.arxiv_2310_13251.dirBoundCoeff_succ`,
  `Papers.arxiv_2310_13251.sum_dirBoundCoeff_le_mul_one_sub_pow`: one-step recurrence and
  finite-horizon switching sum upper bound for `dirBoundCoeff`.
* `Papers.arxiv_2310_13251.abs_le_of_abs_le_betaFR`,
  `Papers.arxiv_2310_13251.neg_inner_searchDir_le`,
  `Papers.arxiv_2310_13251.neg_inner_searchDir_le_of_neg_init`,
  `Papers.arxiv_2310_13251.abs_inner_next_searchDir_le`: pathwise Gilbert–Nocedal strong Wolfe
  inner-product recursion on arbitrary real inner product spaces.
* `Papers.arxiv_2310_13251.norm_searchDir_succ_sq_le`,
  `Papers.arxiv_2310_13251.norm_searchDir_sq_le_add_sub`,
  `Papers.arxiv_2310_13251.norm_searchDir_sq_le_add_abs`,
  `Papers.arxiv_2310_13251.norm_searchDir_sq_le_of_neg_init`: pathwise one-step and `k`-step
  squared-norm recursions for conjugate search directions.
* `Papers.arxiv_2310_13251.integral_norm_searchDir_sq_le_alg1`,
  `Papers.arxiv_2310_13251.integral_norm_searchDir_sq_le_of_neg_init`,
  `Papers.arxiv_2310_13251.sum_integral_norm_searchDir_sq_le_alg1`,
  `Papers.arxiv_2310_13251.sum_integral_norm_searchDir_sq_le_of_neg_init`: expectation search
  direction bounds and inner-loop partial-sum bounds on arbitrary measure spaces.
* `Papers.arxiv_2310_13251.integral_norm_searchDir_switching_le_alg4`,
  `Papers.arxiv_2310_13251.sum_integral_norm_searchDir_switching_le`,
  `Papers.arxiv_2310_13251.sum_integral_norm_searchDir_switching_le_of_neg_init`: regular-interval
  `t`-step conjugate search-direction recursion and finite-sum bounds for the switching variant.
* `Papers.arxiv_2310_13251.lemma2CounterexampleObj`,
  `Papers.arxiv_2310_13251.lemma2CounterexampleGrad`,
  `Papers.arxiv_2310_13251.lemma2CounterexampleMeasure`,
  `Papers.arxiv_2310_13251.hasAvgSmoothGrad_lemma2Counterexample`,
  `Papers.arxiv_2310_13251.exists_alg1_trajectory_gt_lemma2_bound`,
  `Papers.arxiv_2310_13251.not_exists_uniform_tau_lemma2_of_bounded_deviation`,
  `Papers.arxiv_2310_13251.not_exists_tau_without_init_inner_bound`: concrete counterexamples
  witnessing the sharpness of both repaired initial-epoch hypotheses.

## Source correspondence

Read against `SCG.tex`:
* Section 4.2, Lemma `\label{lemma2}` (lines 485–493), and Appendix A (`\label{lemma2_1}`, lines
  1200–1239): `neg_inner_searchDir_le`,
  `neg_inner_searchDir_le_of_neg_init`, `abs_inner_next_searchDir_le`,
  `norm_searchDir_succ_sq_le`, `norm_searchDir_sq_le_add_sub`, `norm_searchDir_sq_le_add_abs`,
  `norm_searchDir_sq_le_of_neg_init`, `integral_norm_searchDir_sq_le_alg1`,
  `integral_norm_searchDir_sq_le_of_neg_init`.
* Appendix C, `\label{Thm_3}` (lines 1378–1385): `sum_integral_norm_searchDir_sq_le_alg1`,
  `sum_integral_norm_searchDir_sq_le_of_neg_init`.
* Section 5.1, `\label{Wolfe3}` (line 712), and Appendix D (lines 1469–1476):
  `sum_dirBoundCoeff_le_mul_one_sub_pow`, `integral_norm_searchDir_switching_le_alg4`,
  `sum_integral_norm_searchDir_switching_le`,
  `sum_integral_norm_searchDir_switching_le_of_neg_init`.

## Source notes

Two formalization notes apply to the non-restarted claim of Lemma `\label{lemma2}` (Section 4.2,
lines 485–490, and Appendix A, lines 1200–1238) when `d₀` is not reset to `-v₀`:
1. In Appendix A (line 1237), deducing a uniform `τ > 0` with `𝔼[|‖d₀‖² - ‖v₀‖²|] ≤ τ σ²` from
   bounded estimator deviation `𝔼[‖v_k - ∇f(w_k)‖²] ≤ σ²` alone does not hold uniformly over
   initial points, since `‖v_m‖² - ‖∇f(w_m)‖²` contains `2 ⟪∇f(w_m), v_m - ∇f(w_m)⟫`, which can
   grow linearly with `‖∇f(w_m)‖`; see `exists_alg1_trajectory_gt_lemma2_bound` and
   `not_exists_uniform_tau_lemma2_of_bounded_deviation`.
2. In Appendix A (line 1204), invoking the strong Wolfe inner-product bound at `k = 0` when
   `d₀ ≠ -v₀` requires `-⟪v₀, d₀⟫ ≤ (1 / (1 - c₂)) ‖v₀‖²`; see
   `not_exists_tau_without_init_inner_bound`.

The restarted case `d₀ = -v₀` (`integral_norm_searchDir_sq_le_of_neg_init`) holds verbatim.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped BigOperators NNReal ENNReal InnerProductSpace

namespace Papers.arxiv_2310_13251

/-! ### Auxiliary recurrences and finite-horizon coefficient sums -/

section CoefficientLemmas

/-- One-step recurrence for the search-direction bound coefficient: for `βHat ≠ 1`,
`dirBoundCoeff α βHat (k + 1) = α * βHat ^ (k + 1) + βHat ^ 2 * dirBoundCoeff α βHat k`. -/
theorem dirBoundCoeff_succ (α : ℝ) {βHat : ℝ} (hβ : βHat ≠ 1) (k : ℕ) :
    dirBoundCoeff α βHat (k + 1) = α * βHat ^ (k + 1) + βHat ^ 2 * dirBoundCoeff α βHat k := by
  have h1 : 1 - βHat ≠ 0 := sub_ne_zero.2 hβ.symm
  rw [dirBoundCoeff_def, dirBoundCoeff_def]
  have hpow : βHat ^ (2 * (k + 1)) = βHat ^ 2 * βHat ^ (2 * k) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, pow_succ]; field_simp [h1]; ring

/-- Finite-horizon upper bound on the partial sum of `dirBoundCoeff`: for `0 ≤ βHat < 1` and
`1 ≤ α`, `∑ k ∈ Finset.range q, dirBoundCoeff α βHat k ≤
(α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat))`. -/
theorem sum_dirBoundCoeff_le_mul_one_sub_pow {α βHat : ℝ} (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    (hα : 1 ≤ α) (q : ℕ) :
    ∑ k ∈ Finset.range q, dirBoundCoeff α βHat k ≤
      (α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) := by
  rw [sum_dirBoundCoeff_eq α hβ1.ne (by linarith) q]
  refine div_le_div_of_nonneg_right ?_
    (mul_pos (sq_pos_of_pos (sub_pos.2 hβ1)) (by linarith)).le
  have hpow0 : 0 ≤ βHat ^ q := pow_nonneg hβ0 q
  have hpow1 : βHat ^ q ≤ 1 := pow_le_one₀ hβ0 hβ1.le
  have hmul1 : (α - 1) * βHat ≤ α - 1 := by
    simpa using mul_le_mul_of_nonneg_left hβ1.le (sub_nonneg.2 hα)
  have hmul2 : 0 ≤ (α - 1 + βHat) * βHat ^ q := mul_nonneg (by linarith) hpow0
  exact mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.2 hpow1)

private lemma sum_geom_sq_eq {βHat : ℝ} (hβ1 : βHat ≠ 1) (hβm1 : βHat ≠ -1) (q : ℕ) :
    ∑ j ∈ Finset.range q, βHat ^ (2 * j) = (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2) := by
  have hsq1 : βHat ^ 2 ≠ 1 := fun h ↦ (sq_eq_one_iff.1 h).elim hβ1 hβm1
  have hrew : ∑ j ∈ Finset.range q, βHat ^ (2 * j) = ∑ j ∈ Finset.range q, (βHat ^ 2) ^ j :=
    Finset.sum_congr rfl fun j _ ↦ pow_mul βHat 2 j
  rw [hrew, geom_sum_eq hsq1 q, ← pow_mul]
  field_simp [sub_ne_zero.2 hsq1, sub_ne_zero.2 hsq1.symm]; ring

private lemma sum_geom_sq_le {βHat : ℝ} (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) (q : ℕ) :
    ∑ j ∈ Finset.range q, βHat ^ (2 * j) ≤ 1 / (1 - βHat ^ 2) := by
  rw [sum_geom_sq_eq hβ1.ne (by linarith) q]
  have hden : 0 < 1 - βHat ^ 2 := by nlinarith
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hβ0 _)) hden.le

private lemma one_le_phiAux_of_nonneg {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) :
    1 ≤ phiAux c₂ := by rw [phiAux_def, one_le_div (sub_pos.2 hc₂1)]; linarith

end CoefficientLemmas

/-! ### Pathwise strong Wolfe inner-product and squared-norm recursions -/

section NormedBounds

variable {H : Type*} [NormedAddCommGroup H]

/-- If `|β| ≤ betaFR vPrev vCurr` and `‖vCurr‖ ^ 2 ≤ βHat * ‖vPrev‖ ^ 2` with `0 ≤ βHat`, then
`|β| ≤ βHat` (including when `vPrev = 0`). -/
theorem abs_le_of_abs_le_betaFR {vPrev vCurr : H} {β βHat : ℝ} (hβ0 : 0 ≤ βHat)
    (hβ : |β| ≤ betaFR vPrev vCurr) (hv : ‖vCurr‖ ^ 2 ≤ βHat * ‖vPrev‖ ^ 2) :
    |β| ≤ βHat := by
  by_cases h0 : vPrev = 0
  · subst h0; rw [betaFR_zero_left] at hβ; exact hβ.trans hβ0
  · refine hβ.trans ?_; rw [betaFR_def, div_le_iff₀ (pow_pos (norm_pos_iff.2 h0) 2)]; exact hv

private lemma norm_sq_le_pow_mul_of_step {βHat : ℝ} (hβ0 : 0 ≤ βHat) {v : ℕ → H}
    (hv : ∀ k, ‖v (k + 1)‖ ^ 2 ≤ βHat * ‖v k‖ ^ 2) (k : ℕ) :
    ‖v k‖ ^ 2 ≤ βHat ^ k * ‖v 0‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ‖v (k + 1)‖ ^ 2 ≤ βHat * ‖v k‖ ^ 2 := hv k
      _ ≤ βHat * (βHat ^ k * ‖v 0‖ ^ 2) := mul_le_mul_of_nonneg_left ih hβ0
      _ = βHat ^ (k + 1) * ‖v 0‖ ^ 2 := by rw [← mul_assoc, ← pow_succ']

private lemma integrable_and_zero_dev_of_neg_init {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {v0 d0 : Ω → H} (hd0 : ∀ ω, d0 ω = -v0 ω) :
    Integrable (fun ω ↦ |‖d0 ω‖ ^ 2 - ‖v0 ω‖ ^ 2|) μ ∧
      ∫ ω, |‖d0 ω‖ ^ 2 - ‖v0 ω‖ ^ 2| ∂μ ≤ (0 : ℝ) * (0 : ℝ) ^ 2 := by
  have hzero : (fun ω ↦ |‖d0 ω‖ ^ 2 - ‖v0 ω‖ ^ 2|) = 0 := by ext ω; simp [hd0 ω]
  rw [hzero]; exact ⟨integrable_zero _ _ _, by simp⟩

end NormedBounds

section PathwiseRecursion

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma neg_inner_of_neg_eq {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1) {v d : H}
    (hd : d = -v) : -⟪v, d⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v‖ ^ 2 := by
  have h1c : 0 < 1 - c₂ := sub_pos.2 hc₂1
  rw [hd, inner_neg_right, neg_neg, real_inner_self_eq_norm_sq]
  have h1le : (1 : ℝ) ≤ 1 / (1 - c₂) := by rw [le_div_iff₀ h1c]; linarith
  simpa using mul_le_mul_of_nonneg_right h1le (sq_nonneg ‖v‖)

/-- Pathwise Gilbert–Nocedal strong Wolfe inner-product recursion: if `0 ≤ c₂ < 1`,
`-⟪v 0, d 0⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0‖ ^ 2`, `d (k + 1) = -v (k + 1) + β (k + 1) • d k`,
`|β (k + 1)| ≤ betaFR (v k) (v (k + 1))`, and `|⟪v (k + 1), d k⟫_ℝ| ≤ -c₂ * ⟪v k, d k⟫_ℝ` for
all `k`, then `-⟪v k, d k⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v k‖ ^ 2` for every `k : ℕ`. -/
theorem neg_inner_searchDir_le {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    {v d : ℕ → H} {β : ℕ → ℝ} (hinit : -⟪v 0, d 0⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0‖ ^ 2)
    (hd : ∀ k, d (k + 1) = -v (k + 1) + β (k + 1) • d k)
    (hβ : ∀ k, |β (k + 1)| ≤ betaFR (v k) (v (k + 1)))
    (hwolfe : ∀ k, |⟪v (k + 1), d k⟫_ℝ| ≤ -c₂ * ⟪v k, d k⟫_ℝ) (k : ℕ) :
    -⟪v k, d k⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v k‖ ^ 2 := by
  have h1c : 0 < 1 - c₂ := sub_pos.2 hc₂1
  induction k with
  | zero => exact hinit
  | succ k ih =>
    have hexp : -⟪v (k + 1), d (k + 1)⟫_ℝ =
        ‖v (k + 1)‖ ^ 2 - β (k + 1) * ⟪v (k + 1), d k⟫_ℝ := by
      rw [hd k, inner_add_right, inner_neg_right, real_inner_self_eq_norm_sq,
        real_inner_smul_right]; ring
    have hcross : -(β (k + 1) * ⟪v (k + 1), d k⟫_ℝ) ≤
        |β (k + 1)| * |⟪v (k + 1), d k⟫_ℝ| := by rw [← abs_mul]; exact neg_le_abs _
    have hprod : |β (k + 1)| * |⟪v (k + 1), d k⟫_ℝ| ≤ (c₂ / (1 - c₂)) * ‖v (k + 1)‖ ^ 2 := by
      by_cases hv0 : v k = 0
      · have hβ0' : |β (k + 1)| = 0 := le_antisymm
          (by simpa [hv0, betaFR_zero_left] using hβ k) (abs_nonneg _)
        rw [hβ0', zero_mul]; exact mul_nonneg (div_nonneg hc₂0 h1c.le) (sq_nonneg _)
      · have hnorm_pos : 0 < ‖v k‖ ^ 2 := pow_pos (norm_pos_iff.2 hv0) 2
        have hβfr : |β (k + 1)| ≤ ‖v (k + 1)‖ ^ 2 / ‖v k‖ ^ 2 := by
          simpa only [betaFR_def] using hβ k
        have hcurv : |⟪v (k + 1), d k⟫_ℝ| ≤ c₂ * ((1 / (1 - c₂)) * ‖v k‖ ^ 2) := by
          refine (?_ : |⟪v (k + 1), d k⟫_ℝ| ≤ c₂ * (-⟪v k, d k⟫_ℝ)).trans
            (mul_le_mul_of_nonneg_left ih hc₂0)
          simpa only [mul_neg, neg_mul] using hwolfe k
        calc |β (k + 1)| * |⟪v (k + 1), d k⟫_ℝ|
            ≤ (‖v (k + 1)‖ ^ 2 / ‖v k‖ ^ 2) * (c₂ * ((1 / (1 - c₂)) * ‖v k‖ ^ 2)) :=
              mul_le_mul hβfr hcurv (abs_nonneg _) (div_nonneg (sq_nonneg _) hnorm_pos.le)
          _ = (c₂ / (1 - c₂)) * ‖v (k + 1)‖ ^ 2 := by field_simp [hnorm_pos.ne', h1c.ne']
    have hcomb : ‖v (k + 1)‖ ^ 2 + (c₂ / (1 - c₂)) * ‖v (k + 1)‖ ^ 2 =
        (1 / (1 - c₂)) * ‖v (k + 1)‖ ^ 2 := by field_simp [h1c.ne']; ring
    linarith

/-- Specialization of `neg_inner_searchDir_le` to restarted initialization `d 0 = -v 0`. -/
theorem neg_inner_searchDir_le_of_neg_init {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    {v d : ℕ → H} {β : ℕ → ℝ} (hd0 : d 0 = -v 0)
    (hd : ∀ k, d (k + 1) = -v (k + 1) + β (k + 1) • d k)
    (hβ : ∀ k, |β (k + 1)| ≤ betaFR (v k) (v (k + 1)))
    (hwolfe : ∀ k, |⟪v (k + 1), d k⟫_ℝ| ≤ -c₂ * ⟪v k, d k⟫_ℝ) (k : ℕ) :
    -⟪v k, d k⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v k‖ ^ 2 :=
  neg_inner_searchDir_le hc₂0 hc₂1 (neg_inner_of_neg_eq hc₂0 hc₂1 hd0) hd hβ hwolfe k

/-- Consequent strong Wolfe cross-inner-product bound
`|⟪v (k + 1), d k⟫_ℝ| ≤ (c₂ / (1 - c₂)) * ‖v k‖ ^ 2` under the hypotheses of
`neg_inner_searchDir_le`. -/
theorem abs_inner_next_searchDir_le {c₂ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    {v d : ℕ → H} {β : ℕ → ℝ} (hinit : -⟪v 0, d 0⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0‖ ^ 2)
    (hd : ∀ k, d (k + 1) = -v (k + 1) + β (k + 1) • d k)
    (hβ : ∀ k, |β (k + 1)| ≤ betaFR (v k) (v (k + 1)))
    (hwolfe : ∀ k, |⟪v (k + 1), d k⟫_ℝ| ≤ -c₂ * ⟪v k, d k⟫_ℝ) (k : ℕ) :
    |⟪v (k + 1), d k⟫_ℝ| ≤ (c₂ / (1 - c₂)) * ‖v k‖ ^ 2 := by
  have hk := neg_inner_searchDir_le hc₂0 hc₂1 hinit hd hβ hwolfe k
  calc |⟪v (k + 1), d k⟫_ℝ| ≤ c₂ * (-⟪v k, d k⟫_ℝ) := by simpa [mul_neg, neg_mul] using hwolfe k
    _ ≤ c₂ * ((1 / (1 - c₂)) * ‖v k‖ ^ 2) := mul_le_mul_of_nonneg_left hk hc₂0
    _ = (c₂ / (1 - c₂)) * ‖v k‖ ^ 2 := by ring

/-- One-step squared-norm recursion for a conjugate search direction under the strong Wolfe
curvature condition and bounded Fletcher–Reeves ratio:
`‖dNext‖ ^ 2 ≤ α * βHat * ‖v‖ ^ 2 + βHat ^ 2 * ‖d‖ ^ 2`. -/
theorem norm_searchDir_succ_sq_le {c₂ α βHat βNext : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) {v vNext d dNext : H}
    (hd : dNext = -vNext + βNext • d) (hβ : |βNext| ≤ betaFR v vNext)
    (hv : ‖vNext‖ ^ 2 ≤ βHat * ‖v‖ ^ 2) (hwolfe : |⟪vNext, d⟫_ℝ| ≤ -c₂ * ⟪v, d⟫_ℝ)
    (hinner : -⟪v, d⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v‖ ^ 2) :
    ‖dNext‖ ^ 2 ≤ α * βHat * ‖v‖ ^ 2 + βHat ^ 2 * ‖d‖ ^ 2 := by
  have h1c : 0 < 1 - c₂ := sub_pos.2 hc₂1
  have hβabs : |βNext| ≤ βHat := abs_le_of_abs_le_betaFR hβ0 hβ hv
  have hβsq : βNext ^ 2 ≤ βHat ^ 2 := by rw [← sq_abs βNext]; nlinarith [abs_nonneg βNext]
  have hcurv : |⟪vNext, d⟫_ℝ| ≤ (c₂ / (1 - c₂)) * ‖v‖ ^ 2 := by
    calc |⟪vNext, d⟫_ℝ| ≤ c₂ * (-⟪v, d⟫_ℝ) := by simpa [mul_neg, neg_mul] using hwolfe
      _ ≤ c₂ * ((1 / (1 - c₂)) * ‖v‖ ^ 2) := mul_le_mul_of_nonneg_left hinner hc₂0
      _ = (c₂ / (1 - c₂)) * ‖v‖ ^ 2 := by ring
  have hexp : ‖dNext‖ ^ 2 = ‖vNext‖ ^ 2 - 2 * βNext * ⟪vNext, d⟫_ℝ + βNext ^ 2 * ‖d‖ ^ 2 := by
    have hsub : dNext = βNext • d - vNext := by rw [hd]; abel
    rw [hsub, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_left, real_inner_comm]; ring
  have hcross : -(2 * βNext * ⟪vNext, d⟫_ℝ) ≤ 2 * (βHat * ((c₂ / (1 - c₂)) * ‖v‖ ^ 2)) := by
    have h1 : -(βNext * ⟪vNext, d⟫_ℝ) ≤ |βNext| * |⟪vNext, d⟫_ℝ| := by
      rw [← abs_mul]; exact neg_le_abs _
    linarith [mul_le_mul hβabs hcurv (abs_nonneg _) hβ0]
  have hterm3 := mul_le_mul_of_nonneg_right hβsq (sq_nonneg ‖d‖)
  have hphi : βHat * ‖v‖ ^ 2 + 2 * (βHat * ((c₂ / (1 - c₂)) * ‖v‖ ^ 2)) =
      phiAux c₂ * βHat * ‖v‖ ^ 2 := by rw [phiAux_def]; field_simp [h1c.ne']; ring
  have hαmul : phiAux c₂ * βHat * ‖v‖ ^ 2 ≤ α * βHat * ‖v‖ ^ 2 := by
    rw [mul_assoc, mul_assoc]; exact mul_le_mul_of_nonneg_right hα (mul_nonneg hβ0 (sq_nonneg _))
  linarith

/-- Pathwise `k`-step conjugate search-direction squared-norm bound with exact signed initial
excess:
`‖d k‖ ^ 2 ≤ dirBoundCoeff α βHat k * ‖v 0‖ ^ 2 + βHat ^ (2 * k) * (‖d 0‖ ^ 2 - ‖v 0‖ ^ 2)`. -/
theorem norm_searchDir_sq_le_add_sub {c₂ α βHat : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    {v d : ℕ → H} {β : ℕ → ℝ} (hinit : -⟪v 0, d 0⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0‖ ^ 2)
    (hd : ∀ k, d (k + 1) = -v (k + 1) + β (k + 1) • d k)
    (hβ : ∀ k, |β (k + 1)| ≤ betaFR (v k) (v (k + 1)))
    (hv : ∀ k, ‖v (k + 1)‖ ^ 2 ≤ βHat * ‖v k‖ ^ 2)
    (hwolfe : ∀ k, |⟪v (k + 1), d k⟫_ℝ| ≤ -c₂ * ⟪v k, d k⟫_ℝ) (k : ℕ) :
    ‖d k‖ ^ 2 ≤
      dirBoundCoeff α βHat k * ‖v 0‖ ^ 2 + βHat ^ (2 * k) * (‖d 0‖ ^ 2 - ‖v 0‖ ^ 2) := by
  have hα0 : 0 ≤ α := (zero_le_one.trans (one_le_phiAux_of_nonneg hc₂0 hc₂1)).trans hα
  induction k with
  | zero => rw [dirBoundCoeff_zero α hβ1.ne, mul_zero, pow_zero, one_mul, one_mul]; linarith
  | succ k ih =>
    have hstep := norm_searchDir_succ_sq_le hc₂0 hc₂1 hα hβ0 (hd k) (hβ k) (hv k) (hwolfe k)
      (neg_inner_searchDir_le hc₂0 hc₂1 hinit hd hβ hwolfe k)
    have h1 : α * βHat * ‖v k‖ ^ 2 ≤ α * βHat ^ (k + 1) * ‖v 0‖ ^ 2 := by
      calc α * βHat * ‖v k‖ ^ 2
          ≤ α * βHat * (βHat ^ k * ‖v 0‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (norm_sq_le_pow_mul_of_step hβ0 hv k) (mul_nonneg hα0 hβ0)
        _ = α * βHat ^ (k + 1) * ‖v 0‖ ^ 2 := by rw [pow_succ']; ring
    have h2 := mul_le_mul_of_nonneg_left ih (sq_nonneg βHat)
    have hpow : βHat ^ 2 * βHat ^ (2 * k) = βHat ^ (2 * (k + 1)) := by
      rw [← pow_add]; congr 1; omega
    calc ‖d (k + 1)‖ ^ 2 ≤ α * βHat * ‖v k‖ ^ 2 + βHat ^ 2 * ‖d k‖ ^ 2 := hstep
      _ ≤ α * βHat ^ (k + 1) * ‖v 0‖ ^ 2 +
            βHat ^ 2 * (dirBoundCoeff α βHat k * ‖v 0‖ ^ 2 +
              βHat ^ (2 * k) * (‖d 0‖ ^ 2 - ‖v 0‖ ^ 2)) := add_le_add h1 h2
      _ = (α * βHat ^ (k + 1) + βHat ^ 2 * dirBoundCoeff α βHat k) * ‖v 0‖ ^ 2 +
            (βHat ^ 2 * βHat ^ (2 * k)) * (‖d 0‖ ^ 2 - ‖v 0‖ ^ 2) := by ring
      _ = dirBoundCoeff α βHat (k + 1) * ‖v 0‖ ^ 2 +
            βHat ^ (2 * (k + 1)) * (‖d 0‖ ^ 2 - ‖v 0‖ ^ 2) := by
          rw [← dirBoundCoeff_succ α hβ1.ne k, hpow]

/-- Pathwise `k`-step conjugate search-direction squared-norm bound with absolute initial
norm-squared difference `|‖d 0‖ ^ 2 - ‖v 0‖ ^ 2|`. -/
theorem norm_searchDir_sq_le_add_abs {c₂ α βHat : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    {v d : ℕ → H} {β : ℕ → ℝ} (hinit : -⟪v 0, d 0⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0‖ ^ 2)
    (hd : ∀ k, d (k + 1) = -v (k + 1) + β (k + 1) • d k)
    (hβ : ∀ k, |β (k + 1)| ≤ betaFR (v k) (v (k + 1)))
    (hv : ∀ k, ‖v (k + 1)‖ ^ 2 ≤ βHat * ‖v k‖ ^ 2)
    (hwolfe : ∀ k, |⟪v (k + 1), d k⟫_ℝ| ≤ -c₂ * ⟪v k, d k⟫_ℝ) (k : ℕ) :
    ‖d k‖ ^ 2 ≤
      dirBoundCoeff α βHat k * ‖v 0‖ ^ 2 + βHat ^ (2 * k) * |‖d 0‖ ^ 2 - ‖v 0‖ ^ 2| := by
  have h1 := norm_searchDir_sq_le_add_sub hc₂0 hc₂1 hα hβ0 hβ1 hinit hd hβ hv hwolfe k
  have h2 := mul_le_mul_of_nonneg_left
    (le_abs_self (‖d 0‖ ^ 2 - ‖v 0‖ ^ 2)) (pow_nonneg hβ0 (2 * k))
  linarith

/-- Pathwise `k`-step conjugate search-direction squared-norm bound under restarted initialization
`d 0 = -v 0`: `‖d k‖ ^ 2 ≤ dirBoundCoeff α βHat k * ‖v 0‖ ^ 2`. -/
theorem norm_searchDir_sq_le_of_neg_init {c₂ α βHat : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    {v d : ℕ → H} {β : ℕ → ℝ} (hd0 : d 0 = -v 0)
    (hd : ∀ k, d (k + 1) = -v (k + 1) + β (k + 1) • d k)
    (hβ : ∀ k, |β (k + 1)| ≤ betaFR (v k) (v (k + 1)))
    (hv : ∀ k, ‖v (k + 1)‖ ^ 2 ≤ βHat * ‖v k‖ ^ 2)
    (hwolfe : ∀ k, |⟪v (k + 1), d k⟫_ℝ| ≤ -c₂ * ⟪v k, d k⟫_ℝ) (k : ℕ) :
    ‖d k‖ ^ 2 ≤ dirBoundCoeff α βHat k * ‖v 0‖ ^ 2 := by
  have hle := norm_searchDir_sq_le_add_sub hc₂0 hc₂1 hα hβ0 hβ1
    (neg_inner_of_neg_eq hc₂0 hc₂1 hd0) hd hβ hv hwolfe k
  simpa only [hd0, norm_neg, sub_self, mul_zero, add_zero] using hle

end PathwiseRecursion

/-! ### Expectation bounds and inner-loop partial sums -/

section ExpectationBounds

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Expectation squared-norm bound for non-restarted stochastic conjugate search directions under
strong Wolfe curvature, bounded Fletcher–Reeves ratio, initial alignment
`-⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2`, and bounded initial squared-norm discrepancy
`∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2`: `∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤
dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * k) * τ * σ ^ 2`. -/
theorem integral_norm_searchDir_sq_le_alg1 {c₂ α βHat τ σ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ)
    (hdiff_int : Integrable (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) μ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hd : ∀ k ω, d (k + 1) ω = -v (k + 1) ω + β (k + 1) ω • d k ω)
    (hβ : ∀ k ω, |β (k + 1) ω| ≤ betaFR (v k ω) (v (k + 1) ω))
    (hv : ∀ k ω, ‖v (k + 1) ω‖ ^ 2 ≤ βHat * ‖v k ω‖ ^ 2)
    (hwolfe : ∀ k ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ) (k : ℕ) :
    ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤
      dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * k) * τ * σ ^ 2 := by
  have hα0 : 0 ≤ α := (zero_le_one.trans (one_le_phiAux_of_nonneg hc₂0 hc₂1)).trans hα
  have hτσ : 0 ≤ τ * σ ^ 2 := (integral_nonneg fun _ ↦ abs_nonneg _).trans hdev
  by_cases hf : Integrable (fun ω ↦ ‖d k ω‖ ^ 2) μ
  · have hbound : ∀ ω, ‖d k ω‖ ^ 2 ≤
        dirBoundCoeff α βHat k * ‖v 0 ω‖ ^ 2 +
          βHat ^ (2 * k) * |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| := fun ω ↦
      norm_searchDir_sq_le_add_abs (v := fun j ↦ v j ω) (d := fun j ↦ d j ω)
        (β := fun j ↦ β j ω) hc₂0 hc₂1 hα hβ0 hβ1 (hinit ω)
        (fun j ↦ hd j ω) (fun j ↦ hβ j ω) (fun j ↦ hv j ω) (fun j ↦ hwolfe j ω) k
    have hrhs_int := (hv0_int.const_mul (dirBoundCoeff α βHat k)).add
      (hdiff_int.const_mul (βHat ^ (2 * k)))
    have hdev_mul := mul_le_mul_of_nonneg_left hdev (pow_nonneg hβ0 (2 * k))
    calc ∫ ω, ‖d k ω‖ ^ 2 ∂μ
        ≤ ∫ ω, (dirBoundCoeff α βHat k * ‖v 0 ω‖ ^ 2 +
            βHat ^ (2 * k) * |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) ∂μ := integral_mono hf hrhs_int hbound
      _ = dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
            βHat ^ (2 * k) * ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ := by
          rw [integral_add (hv0_int.const_mul _) (hdiff_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ ≤ dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
            βHat ^ (2 * k) * (τ * σ ^ 2) := by linarith
      _ = dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * k) * τ * σ ^ 2 := by ring
  · rw [integral_undef hf]
    have hterm1 := mul_nonneg (dirBoundCoeff_nonneg hα0 hβ0 hβ1 k)
      (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖v 0 ω‖)
    have hterm2 : 0 ≤ βHat ^ (2 * k) * τ * σ ^ 2 := by
      rw [mul_assoc]; exact mul_nonneg (pow_nonneg hβ0 _) hτσ
    exact add_nonneg hterm1 hterm2

/-- Expectation squared-norm bound for restarted stochastic conjugate search directions
(`d 0 ω = -v 0 ω`): `∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤ dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ`. -/
theorem integral_norm_searchDir_sq_le_of_neg_init {c₂ α βHat : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ) (hd0 : ∀ ω, d 0 ω = -v 0 ω)
    (hd : ∀ k ω, d (k + 1) ω = -v (k + 1) ω + β (k + 1) ω • d k ω)
    (hβ : ∀ k ω, |β (k + 1) ω| ≤ betaFR (v k ω) (v (k + 1) ω))
    (hv : ∀ k ω, ‖v (k + 1) ω‖ ^ 2 ≤ βHat * ‖v k ω‖ ^ 2)
    (hwolfe : ∀ k ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ) (k : ℕ) :
    ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤ dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := by
  obtain ⟨hdiff_int, hdev⟩ := integrable_and_zero_dev_of_neg_init (μ := μ) hd0
  have hle := integral_norm_searchDir_sq_le_alg1 hc₂0 hc₂1 hα hβ0 hβ1 hv0_int hdiff_int
    (fun ω ↦ neg_inner_of_neg_eq hc₂0 hc₂1 (hd0 ω)) hdev hd hβ hv hwolfe k
  linarith

/-- Inner-loop partial-sum bound for non-restarted stochastic conjugate search directions over
`k ∈ Finset.range m`: `∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤
(α / ((1 - βHat) ^ 2 * (1 + βHat))) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + (1 / (1 - βHat ^ 2)) * τ * σ ^ 2`. -/
theorem sum_integral_norm_searchDir_sq_le_alg1 {c₂ α βHat τ σ : ℝ} (hc₂0 : 0 ≤ c₂) (hc₂1 : c₂ < 1)
    (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1) {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ)
    (hdiff_int : Integrable (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) μ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hd : ∀ k ω, d (k + 1) ω = -v (k + 1) ω + β (k + 1) ω • d k ω)
    (hβ : ∀ k ω, |β (k + 1) ω| ≤ betaFR (v k ω) (v (k + 1) ω))
    (hv : ∀ k ω, ‖v (k + 1) ω‖ ^ 2 ≤ βHat * ‖v k ω‖ ^ 2)
    (hwolfe : ∀ k ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤
      (α / ((1 - βHat) ^ 2 * (1 + βHat))) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
        (1 / (1 - βHat ^ 2)) * τ * σ ^ 2 := by
  have hα1 : 1 ≤ α := (one_le_phiAux_of_nonneg hc₂0 hc₂1).trans hα
  have hv0_nonneg : 0 ≤ ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hτσ : 0 ≤ τ * σ ^ 2 := (integral_nonneg fun _ ↦ abs_nonneg _).trans hdev
  have hsum_dir : ∑ k ∈ Finset.range m, dirBoundCoeff α βHat k ≤
      α / ((1 - βHat) ^ 2 * (1 + βHat)) := by
    refine (sum_dirBoundCoeff_le_mul_one_sub_pow hβ0 hβ1 hα1 m).trans ?_
    refine div_le_div_of_nonneg_right ?_
      (mul_pos (sq_pos_of_pos (sub_pos.2 hβ1)) (by linarith)).le
    simpa using mul_le_mul_of_nonneg_left (sub_le_self 1 (pow_nonneg hβ0 m)) (by linarith : 0 ≤ α)
  calc ∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ
      ≤ ∑ k ∈ Finset.range m,
          (dirBoundCoeff α βHat k * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * k) * τ * σ ^ 2) :=
        Finset.sum_le_sum fun k _ ↦
          integral_norm_searchDir_sq_le_alg1 hc₂0 hc₂1 hα hβ0 hβ1 hv0_int hdiff_int hinit hdev
            hd hβ hv hwolfe k
    _ = (∑ k ∈ Finset.range m, dirBoundCoeff α βHat k) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
          (∑ k ∈ Finset.range m, βHat ^ (2 * k)) * (τ * σ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ ≤ (α / ((1 - βHat) ^ 2 * (1 + βHat))) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
          (1 / (1 - βHat ^ 2)) * (τ * σ ^ 2) :=
        add_le_add (mul_le_mul_of_nonneg_right hsum_dir hv0_nonneg)
          (mul_le_mul_of_nonneg_right (sum_geom_sq_le hβ0 hβ1 m) hτσ)
    _ = (α / ((1 - βHat) ^ 2 * (1 + βHat))) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
          (1 / (1 - βHat ^ 2)) * τ * σ ^ 2 := by ring

/-- Inner-loop partial-sum bound for restarted stochastic conjugate search directions
(`d 0 ω = -v 0 ω`) over `k ∈ Finset.range m`: `∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤
(α / ((1 - βHat) ^ 2 * (1 + βHat))) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ`. -/
theorem sum_integral_norm_searchDir_sq_le_of_neg_init {c₂ α βHat : ℝ} (hc₂0 : 0 ≤ c₂)
    (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ) (hd0 : ∀ ω, d 0 ω = -v 0 ω)
    (hd : ∀ k ω, d (k + 1) ω = -v (k + 1) ω + β (k + 1) ω • d k ω)
    (hβ : ∀ k ω, |β (k + 1) ω| ≤ betaFR (v k ω) (v (k + 1) ω))
    (hv : ∀ k ω, ‖v (k + 1) ω‖ ^ 2 ≤ βHat * ‖v k ω‖ ^ 2)
    (hwolfe : ∀ k ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -c₂ * ⟪v k ω, d k ω⟫_ℝ) (m : ℕ) :
    ∑ k ∈ Finset.range m, ∫ ω, ‖d k ω‖ ^ 2 ∂μ ≤
      (α / ((1 - βHat) ^ 2 * (1 + βHat))) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := by
  obtain ⟨hdiff_int, hdev⟩ := integrable_and_zero_dev_of_neg_init (μ := μ) hd0
  have hle := sum_integral_norm_searchDir_sq_le_alg1 hc₂0 hc₂1 hα hβ0 hβ1 hv0_int hdiff_int
    (fun ω ↦ neg_inner_of_neg_eq hc₂0 hc₂1 (hd0 ω)) hdev hd hβ hv hwolfe m
  linarith

end ExpectationBounds

/-! ### Regular-interval `t`-step switching recursion -/

section SwitchingRecursion

variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Single conjugate-index expectation bound for regular-interval `t`-step switching updates at
`k = j * t`: `∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ ≤
dirBoundCoeff α βHat j * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * j) * τ * σ ^ 2`. -/
theorem integral_norm_searchDir_switching_le_alg4 {c₂ α βHat τ σ : ℝ} (hc₂0 : 0 ≤ c₂)
    (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    {t : ℕ} {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ)
    (hdiff_int : Integrable (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) μ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hd : ∀ j ω, d ((j + 1) * t) ω = -v ((j + 1) * t) ω + β ((j + 1) * t) ω • d (j * t) ω)
    (hβ : ∀ j ω, |β ((j + 1) * t) ω| ≤ betaFR (v (j * t) ω) (v ((j + 1) * t) ω))
    (hv : ∀ j ω, ‖v ((j + 1) * t) ω‖ ^ 2 ≤ βHat * ‖v (j * t) ω‖ ^ 2)
    (hwolfe : ∀ j ω, |⟪v ((j + 1) * t) ω, d (j * t) ω⟫_ℝ| ≤ -c₂ * ⟪v (j * t) ω, d (j * t) ω⟫_ℝ)
    (j : ℕ) :
    ∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ ≤
      dirBoundCoeff α βHat j * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * j) * τ * σ ^ 2 := by
  simpa only [Nat.zero_mul] using
    integral_norm_searchDir_sq_le_alg1 (v := fun j ↦ v (j * t)) (d := fun j ↦ d (j * t))
      (β := fun j ↦ β (j * t)) hc₂0 hc₂1 hα hβ0 hβ1
      (by simpa only [Nat.zero_mul] using hv0_int)
      (by simpa only [Nat.zero_mul] using hdiff_int)
      (by simpa only [Nat.zero_mul] using hinit)
      (by simpa only [Nat.zero_mul] using hdev) hd hβ hv hwolfe j

/-- Finite-horizon conjugate-step sum bound for regular-interval `t`-step switching updates over
`j ∈ Finset.range q`: `∑ j ∈ Finset.range q, ∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ ≤
(α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
(1 - βHat ^ (2 * q)) / (1 - βHat ^ 2) * τ * σ ^ 2`. -/
theorem sum_integral_norm_searchDir_switching_le {c₂ α βHat τ σ : ℝ} (hc₂0 : 0 ≤ c₂)
    (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    {t : ℕ} {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ)
    (hdiff_int : Integrable (fun ω ↦ |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2|) μ)
    (hinit : ∀ ω, -⟪v 0 ω, d 0 ω⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0 ω‖ ^ 2)
    (hdev : ∫ ω, |‖d 0 ω‖ ^ 2 - ‖v 0 ω‖ ^ 2| ∂μ ≤ τ * σ ^ 2)
    (hd : ∀ j ω, d ((j + 1) * t) ω = -v ((j + 1) * t) ω + β ((j + 1) * t) ω • d (j * t) ω)
    (hβ : ∀ j ω, |β ((j + 1) * t) ω| ≤ betaFR (v (j * t) ω) (v ((j + 1) * t) ω))
    (hv : ∀ j ω, ‖v ((j + 1) * t) ω‖ ^ 2 ≤ βHat * ‖v (j * t) ω‖ ^ 2)
    (hwolfe : ∀ j ω, |⟪v ((j + 1) * t) ω, d (j * t) ω⟫_ℝ| ≤ -c₂ * ⟪v (j * t) ω, d (j * t) ω⟫_ℝ)
    (q : ℕ) :
    ∑ j ∈ Finset.range q, ∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ ≤
      (α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
        (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2) * τ * σ ^ 2 := by
  have hα1 : 1 ≤ α := (one_le_phiAux_of_nonneg hc₂0 hc₂1).trans hα
  have hv0_nonneg : 0 ≤ ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hmul := mul_le_mul_of_nonneg_right
    (sum_dirBoundCoeff_le_mul_one_sub_pow hβ0 hβ1 hα1 q) hv0_nonneg
  calc ∑ j ∈ Finset.range q, ∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ
      ≤ ∑ j ∈ Finset.range q,
          (dirBoundCoeff α βHat j * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ + βHat ^ (2 * j) * τ * σ ^ 2) :=
        Finset.sum_le_sum fun j _ ↦
          integral_norm_searchDir_switching_le_alg4 hc₂0 hc₂1 hα hβ0 hβ1 hv0_int hdiff_int
            hinit hdev hd hβ hv hwolfe j
    _ = (∑ j ∈ Finset.range q, dirBoundCoeff α βHat j) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
          (∑ j ∈ Finset.range q, βHat ^ (2 * j)) * (τ * σ ^ 2) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1
        simp_rw [mul_assoc, ← Finset.sum_mul]
    _ = (∑ j ∈ Finset.range q, dirBoundCoeff α βHat j) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
          (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2) * τ * σ ^ 2 := by
        rw [sum_geom_sq_eq hβ1.ne (by linarith) q, mul_assoc]
    _ ≤ (α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ +
          (1 - βHat ^ (2 * q)) / (1 - βHat ^ 2) * τ * σ ^ 2 := by linarith

/-- Restarted (`d 0 ω = -v 0 ω`) conjugate-step sum bound for regular-interval `t`-step switching
updates over `j ∈ Finset.range q`: `∑ j ∈ Finset.range q, ∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ ≤
(α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ`. -/
theorem sum_integral_norm_searchDir_switching_le_of_neg_init {c₂ α βHat : ℝ} (hc₂0 : 0 ≤ c₂)
    (hc₂1 : c₂ < 1) (hα : phiAux c₂ ≤ α) (hβ0 : 0 ≤ βHat) (hβ1 : βHat < 1)
    {t : ℕ} {v d : ℕ → Ω → H} {β : ℕ → Ω → ℝ}
    (hv0_int : Integrable (fun ω ↦ ‖v 0 ω‖ ^ 2) μ) (hd0 : ∀ ω, d 0 ω = -v 0 ω)
    (hd : ∀ j ω, d ((j + 1) * t) ω = -v ((j + 1) * t) ω + β ((j + 1) * t) ω • d (j * t) ω)
    (hβ : ∀ j ω, |β ((j + 1) * t) ω| ≤ betaFR (v (j * t) ω) (v ((j + 1) * t) ω))
    (hv : ∀ j ω, ‖v ((j + 1) * t) ω‖ ^ 2 ≤ βHat * ‖v (j * t) ω‖ ^ 2)
    (hwolfe : ∀ j ω, |⟪v ((j + 1) * t) ω, d (j * t) ω⟫_ℝ| ≤ -c₂ * ⟪v (j * t) ω, d (j * t) ω⟫_ℝ)
    (q : ℕ) :
    ∑ j ∈ Finset.range q, ∫ ω, ‖d (j * t) ω‖ ^ 2 ∂μ ≤
      (α * (1 - βHat ^ q)) / ((1 - βHat) ^ 2 * (1 + βHat)) * ∫ ω, ‖v 0 ω‖ ^ 2 ∂μ := by
  obtain ⟨hdiff_int, hdev⟩ := integrable_and_zero_dev_of_neg_init (μ := μ) hd0
  have hle := sum_integral_norm_searchDir_switching_le hc₂0 hc₂1 hα hβ0 hβ1 hv0_int hdiff_int
    (fun ω ↦ neg_inner_of_neg_eq hc₂0 hc₂1 (hd0 ω)) hdev hd hβ hv hwolfe q
  linarith

end SwitchingRecursion

/-! ### Sharpness counterexamples for the non-restarted hypotheses -/

section Counterexamples

/-- Two-component smooth objective `w ^ 2 / 2 ± Real.sin w` on `ℝ` with average `w ^ 2 / 2`. -/
def lemma2CounterexampleObj (i : Fin 2) (w : ℝ) : ℝ :=
  w ^ 2 / 2 + (if i = 0 then (1 : ℝ) else -1) * Real.sin w

/-- Defining formula for `Papers.arxiv_2310_13251.lemma2CounterexampleObj`. -/
theorem lemma2CounterexampleObj_def (i : Fin 2) (w : ℝ) :
    lemma2CounterexampleObj i w = w ^ 2 / 2 + (if i = 0 then (1 : ℝ) else -1) * Real.sin w := rfl

/-- Component gradients `w ± Real.cos w` of `lemma2CounterexampleObj`. -/
def lemma2CounterexampleGrad (i : Fin 2) (w : ℝ) : ℝ :=
  w + (if i = 0 then (1 : ℝ) else -1) * Real.cos w

/-- Defining formula for `Papers.arxiv_2310_13251.lemma2CounterexampleGrad`. -/
theorem lemma2CounterexampleGrad_def (i : Fin 2) (w : ℝ) :
    lemma2CounterexampleGrad i w = w + (if i = 0 then (1 : ℝ) else -1) * Real.cos w := rfl

/-- The finite-sum objective of `lemma2CounterexampleObj` is `w ^ 2 / 2`. -/
@[simp, grind =]
theorem finiteSumObj_lemma2Counterexample (w : ℝ) :
    TauCeti.finiteSumObj lemma2CounterexampleObj w = w ^ 2 / 2 := by
  rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two, lemma2CounterexampleObj_def,
    lemma2CounterexampleObj_def]; simp; ring

/-- The finite-sum gradient of `lemma2CounterexampleGrad` is the identity `w`. -/
@[simp, grind =]
theorem finiteSumGrad_lemma2Counterexample (w : ℝ) :
    TauCeti.finiteSumGrad lemma2CounterexampleGrad w = w := by
  rw [TauCeti.finiteSumGrad_def, Fin.sum_univ_two, lemma2CounterexampleGrad_def,
    lemma2CounterexampleGrad_def]; simp; ring

/-- `lemma2CounterexampleObj` with gradient `lemma2CounterexampleGrad` satisfies `2`-average
smoothness (`HasAvgSmoothGrad 2`). -/
theorem hasAvgSmoothGrad_lemma2Counterexample :
    HasAvgSmoothGrad 2 lemma2CounterexampleObj lemma2CounterexampleGrad := by
  refine hasAvgSmoothGrad_of_uniform (by norm_num) fun i ↦ ?_
  refine TauCeti.hasLipschitzGrad_iff.2 ⟨by norm_num, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hquad : HasDerivAt (fun w : ℝ ↦ w ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const (2 : ℝ))
    have htrig := (Real.hasDerivAt_sin x).const_mul (if i = 0 then (1 : ℝ) else -1)
    have hsum : HasDerivAt (lemma2CounterexampleObj i) (lemma2CounterexampleGrad i x) x :=
      hquad.add htrig
    refine hsum.hasFDerivAt.congr_fderiv ?_; ext; simp
  · rw [lemma2CounterexampleGrad_def, lemma2CounterexampleGrad_def, Real.norm_eq_abs,
      Real.norm_eq_abs]
    have hcos : |Real.cos x - Real.cos y| ≤ |x - y| := Real.abs_cos_sub_cos_le x y
    have hs : |if i = 0 then (1 : ℝ) else -1| = 1 := by fin_cases i <;> norm_num
    have hrew : x + (if i = 0 then (1 : ℝ) else -1) * Real.cos x -
        (y + (if i = 0 then (1 : ℝ) else -1) * Real.cos y) =
        (x - y) + (if i = 0 then (1 : ℝ) else -1) * (Real.cos x - Real.cos y) := by ring
    rw [hrew]
    calc |(x - y) + (if i = 0 then (1 : ℝ) else -1) * (Real.cos x - Real.cos y)|
        ≤ |x - y| + |(if i = 0 then (1 : ℝ) else -1) * (Real.cos x - Real.cos y)| := abs_add_le _ _
      _ = |x - y| + |Real.cos x - Real.cos y| := by rw [abs_mul, hs, one_mul]
      _ ≤ 2 * |x - y| := by linarith

/-- Uniform probability measure on `Fin 2 × Fin 2` modeling two independent uniform size-`1`
mini-batch draws from `Fin 2`. -/
def lemma2CounterexampleMeasure : Measure (Fin 2 × Fin 2) := (4⁻¹ : ℝ≥0∞) • Measure.count

/-- Defining formula for `Papers.arxiv_2310_13251.lemma2CounterexampleMeasure`. -/
theorem lemma2CounterexampleMeasure_def :
    lemma2CounterexampleMeasure = (4⁻¹ : ℝ≥0∞) • Measure.count := rfl

/-- `lemma2CounterexampleMeasure` is a probability measure. -/
theorem isProbabilityMeasure_lemma2CounterexampleMeasure :
    IsProbabilityMeasure lemma2CounterexampleMeasure where
  measure_univ := by
    rw [lemma2CounterexampleMeasure_def]
    simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_univ]
    have hcard : (ENat.card (Fin 2 × Fin 2) : ℝ≥0∞) = 4 := by
      rw [ENat.card_eq_coe_fintype_card]; norm_num
    rw [hcard]; exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Every outcome `(i₁, i₂) : Fin 2 × Fin 2` has probability `1 / 4` under
`lemma2CounterexampleMeasure`. -/
@[simp, grind =]
theorem lemma2CounterexampleMeasure_singleton (ω : Fin 2 × Fin 2) :
    lemma2CounterexampleMeasure {ω} = (4⁻¹ : ℝ≥0∞) := by
  rw [lemma2CounterexampleMeasure_def]
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, Measure.count_singleton, mul_one]

/-- Integration against `lemma2CounterexampleMeasure` is the uniform average over the four
outcomes of `Fin 2 × Fin 2`. -/
theorem integral_lemma2CounterexampleMeasure (F : Fin 2 × Fin 2 → ℝ) :
    ∫ ω, F ω ∂lemma2CounterexampleMeasure =
      (1 / 4 : ℝ) * (F (0, 0) + F (0, 1) + F (1, 0) + F (1, 1)) := by
  let : IsProbabilityMeasure lemma2CounterexampleMeasure :=
    isProbabilityMeasure_lemma2CounterexampleMeasure
  rw [integral_fintype (f := F) Integrable.of_finite]
  simp only [Measure.real, lemma2CounterexampleMeasure_singleton, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, smul_eq_mul, Fintype.sum_prod_type, Fin.sum_univ_two]; ring

private lemma cos_two_pi_mul_odd (K : ℕ) : Real.cos (2 * Real.pi * (2 * (K : ℝ) + 1)) = 1 := by
  have h : 2 * Real.pi * (2 * (K : ℝ) + 1) = ((2 * K + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.cos_nat_mul_two_pi]
private lemma cos_pi_mul_odd (K : ℕ) : Real.cos (2 * Real.pi * (2 * (K : ℝ) + 1) / 2) = -1 := by
  have h : 2 * Real.pi * (2 * (K : ℝ) + 1) / 2 = Real.pi + (K : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.cos_add_nat_mul_two_pi, Real.cos_pi]
private lemma sin_two_pi_mul_odd (K : ℕ) : Real.sin (2 * Real.pi * (2 * (K : ℝ) + 1)) = 0 := by
  have h : 2 * Real.pi * (2 * (K : ℝ) + 1) = 0 + ((2 * K + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
    push_cast; ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_zero]
private lemma sin_pi_mul_odd (K : ℕ) : Real.sin (2 * Real.pi * (2 * (K : ℝ) + 1) / 2) = 0 := by
  have h : 2 * Real.pi * (2 * (K : ℝ) + 1) / 2 = Real.pi + (K : ℝ) * (2 * Real.pi) := by ring
  rw [h, Real.sin_add_nat_mul_two_pi, Real.sin_pi]
private lemma fin2_eq_zero_or_one (i : Fin 2) : i = 0 ∨ i = 1 := by
  fin_cases i; exacts [Or.inl rfl, Or.inr rfl]

private def ceEta : ℕ → Fin 2 × Fin 2 → ℝ≥0
  | 0, _ => (2⁻¹ : ℝ≥0) | 1, ω => if ω.1 = 0 then (2⁻¹ : ℝ≥0) else (4⁻¹ : ℝ≥0)
  | _ + 2, _ => (2⁻¹ : ℝ≥0)
private def ceW2 (w₀ : ℝ) (ω : Fin 2 × Fin 2) : ℝ :=
  if ω.1 = 0 then (1 / 5 : ℝ) * w₀ + 1 else (7 / 20 : ℝ) * w₀ - 1 / 2
private def ceV1 (w₀ : ℝ) (ω : Fin 2 × Fin 2) : ℝ :=
  w₀ / 2 - 2 * (if ω.1 = 0 then (1 : ℝ) else -1)
private def ceD1 (w₀ : ℝ) (ω : Fin 2 × Fin 2) : ℝ :=
  -(3 / 5 : ℝ) * w₀ + 2 * (if ω.1 = 0 then (1 : ℝ) else -1)
private def ceV2 (w₀ : ℝ) (ω : Fin 2 × Fin 2) : ℝ :=
  ceW2 w₀ ω + (if ω.2 = 0 then (1 : ℝ) else -1) * (1 + Real.cos (ceW2 w₀ ω)) -
    2 * (if ω.1 = 0 then (1 : ℝ) else -1)
private def ceW (w₀ : ℝ) : ℕ → Fin 2 × Fin 2 → ℝ
  | 0, _ => w₀ | 1, _ => w₀ / 2 | 2, ω => ceW2 w₀ ω | _ + 3, _ => 0
private def ceY (w₀ : ℝ) : ℕ → Fin 2 × Fin 2 → ℝ
  | 0, _ => w₀ / 2 | 1, ω => ceW2 w₀ ω | _ + 2, _ => 0
private def ceV (w₀ : ℝ) : ℕ → Fin 2 × Fin 2 → ℝ
  | 0, _ => w₀ | 1, ω => ceV1 w₀ ω | 2, ω => ceV2 w₀ ω | _ + 3, _ => 0
private def ceD (w₀ : ℝ) : ℕ → Fin 2 × Fin 2 → ℝ
  | 0, _ => -w₀ | 1, ω => ceD1 w₀ ω | _ + 2, _ => 0

private lemma ce_armijo {K : ℕ} (hw₀ : 120 ≤ 2 * Real.pi * (2 * (K : ℝ) + 1)) :
    let w₀ := 2 * Real.pi * (2 * (K : ℝ) + 1)
    ∀ k < 2, ∀ ω (i : Fin 2),
      lemma2CounterexampleObj i (ceW w₀ k ω + (ceEta k ω : ℝ) * ceD w₀ k ω) ≤
        lemma2CounterexampleObj i (ceW w₀ k ω) + (1 / 10 : ℝ) * (ceEta k ω : ℝ) *
          ⟪lemma2CounterexampleGrad i (ceW w₀ k ω), ceD w₀ k ω⟫_ℝ := by
  intro w₀ k hk ω i
  have hcos0 := cos_two_pi_mul_odd K; have hcos1 := cos_pi_mul_odd K
  have hsin0 := sin_two_pi_mul_odd K; have hsin1 := sin_pi_mul_odd K
  interval_cases k
  · rw [show (ceEta 0 ω : ℝ) = 1 / 2 by norm_num [ceEta]]
    change lemma2CounterexampleObj i (w₀ + (1 / 2 : ℝ) * (-w₀)) ≤
      lemma2CounterexampleObj i w₀ +
        (1 / 10 : ℝ) * (1 / 2 : ℝ) * ⟪lemma2CounterexampleGrad i w₀, -w₀⟫_ℝ
    rw [show w₀ + (1 / 2 : ℝ) * (-w₀) = w₀ / 2 by ring, lemma2CounterexampleObj_def,
      lemma2CounterexampleObj_def, lemma2CounterexampleGrad_def, hsin0, hsin1, hcos0,
      real_inner_eq_re_inner]
    rcases fin2_eq_zero_or_one i with rfl | rfl <;> (simp; nlinarith)
  · rcases ω with ⟨i1, i2⟩
    have hsa := abs_le.1 (Real.abs_sin_le_one ((1 / 5 : ℝ) * w₀ + 1))
    have hsb := abs_le.1 (Real.abs_sin_le_one ((7 / 20 : ℝ) * w₀ - 1 / 2))
    rcases fin2_eq_zero_or_one i1 with rfl | rfl
    · have hη : (ceEta 1 (0, i2) : ℝ) = 1 / 2 := by norm_num [ceEta]
      have hd : ceD w₀ 1 (0, i2) = -(3 / 5 : ℝ) * w₀ + 2 := by simp [ceD, ceD1]
      have harg : w₀ / 2 + (1 / 2 : ℝ) * (-(3 / 5 : ℝ) * w₀ + 2) = (1 / 5 : ℝ) * w₀ + 1 := by ring
      rw [show ceW w₀ 1 (0, i2) = w₀ / 2 from rfl, hη, hd, harg, lemma2CounterexampleObj_def,
        lemma2CounterexampleObj_def, lemma2CounterexampleGrad_def, hsin1, hcos1]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> (simp; nlinarith [hsa.1, hsa.2])
    · have hη : (ceEta 1 (1, i2) : ℝ) = 1 / 4 := by norm_num [ceEta]
      have hd : ceD w₀ 1 (1, i2) = -(3 / 5 : ℝ) * w₀ - 2 := by simp [ceD, ceD1]; ring
      have harg : w₀ / 2 + (1 / 4 : ℝ) * (-(3 / 5 : ℝ) * w₀ - 2) =
          (7 / 20 : ℝ) * w₀ - 1 / 2 := by ring
      rw [show ceW w₀ 1 (1, i2) = w₀ / 2 from rfl, hη, hd, harg, lemma2CounterexampleObj_def,
        lemma2CounterexampleObj_def, lemma2CounterexampleGrad_def, hsin1, hcos1]
      rcases fin2_eq_zero_or_one i with rfl | rfl <;> (simp; nlinarith [hsb.1, hsb.2])

private lemma ce_wolfe_and_assump2 {w₀ : ℝ} (hw₀ : 120 ≤ w₀) :
    (∀ k < 2, ∀ ω, |⟪ceV w₀ (k + 1) ω, ceD w₀ k ω⟫_ℝ| ≤ -(4 / 5 : ℝ) * ⟪ceV w₀ k ω, ceD w₀ k ω⟫_ℝ) ∧
    (∀ k < 2, ∀ ω, betaFR (ceV w₀ k ω) (ceV w₀ (k + 1) ω) ≤ 3 / 4 ∧
      ‖ceV w₀ (k + 1) ω‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ceV w₀ k ω‖ ^ 2) ∧
    (∀ k ≤ 2, ∫ ω, ‖ceV w₀ k ω - TauCeti.finiteSumGrad lemma2CounterexampleGrad (ceW w₀ k ω)‖ ^ 2
      ∂lemma2CounterexampleMeasure ≤ (4 : ℝ) ^ 2) ∧
    (∀ ω, -⟪TauCeti.finiteSumGrad lemma2CounterexampleGrad (ceW w₀ 2 ω), -ceV w₀ 2 ω⟫_ℝ ≤
      (1 / (1 - (4 / 5 : ℝ))) *
        ‖TauCeti.finiteSumGrad lemma2CounterexampleGrad (ceW w₀ 2 ω)‖ ^ 2) := by
  have hca := abs_le.1 (Real.abs_cos_le_one ((1 / 5 : ℝ) * w₀ + 1))
  have hcb := abs_le.1 (Real.abs_cos_le_one ((7 / 20 : ℝ) * w₀ - 1 / 2))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k hk ω; rcases ω with ⟨i1, i2⟩; rw [RCLike.inner_apply, RCLike.inner_apply]
    rw [conj_trivial, conj_trivial, abs_le]; interval_cases k
    · rcases fin2_eq_zero_or_one i1 with rfl | rfl <;>
        (simp only [ceV, ceD, ceV1]; norm_num; constructor <;> nlinarith)
    · rcases fin2_eq_zero_or_one i1 with rfl | rfl <;>
        rcases fin2_eq_zero_or_one i2 with rfl | rfl <;>
        (simp only [ceV, ceD, ceV1, ceV2, ceD1, ceW2]; norm_num
         constructor <;> nlinarith [hca.1, hca.2, hcb.1, hcb.2])
  · intro k hk ω
    have hsq_only : ‖ceV w₀ (k + 1) ω‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖ceV w₀ k ω‖ ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      rcases ω with ⟨i1, i2⟩; interval_cases k
      · rcases fin2_eq_zero_or_one i1 with rfl | rfl <;>
          (simp only [ceV, ceV1]; norm_num; nlinarith)
      · rcases fin2_eq_zero_or_one i1 with rfl | rfl <;>
          rcases fin2_eq_zero_or_one i2 with rfl | rfl <;>
          (simp only [ceV, ceV1, ceV2, ceW2]; norm_num; nlinarith [hca.1, hca.2, hcb.1, hcb.2])
    refine ⟨?_, hsq_only⟩; by_cases h0 : ceV w₀ k ω = 0
    · rw [h0, betaFR_zero_left]; norm_num
    · rw [betaFR_def, div_le_iff₀ (pow_pos (norm_pos_iff.2 h0) 2)]; exact hsq_only
  · intro k hk; rw [integral_lemma2CounterexampleMeasure]
    have hpt : ∀ ω,
        ‖ceV w₀ k ω - TauCeti.finiteSumGrad lemma2CounterexampleGrad (ceW w₀ k ω)‖ ^ 2 ≤
          (4 : ℝ) ^ 2 := by
      intro ω; rw [finiteSumGrad_lemma2Counterexample, Real.norm_eq_abs, sq_abs]
      rcases ω with ⟨i1, i2⟩; interval_cases k
      · simp [ceV, ceW]
      · rcases fin2_eq_zero_or_one i1 with rfl | rfl <;> (simp [ceV, ceW, ceV1]; norm_num)
      · rcases fin2_eq_zero_or_one i1 with rfl | rfl <;>
          rcases fin2_eq_zero_or_one i2 with rfl | rfl <;>
          (simp only [ceV, ceW, ceV2, ceW2]; norm_num; nlinarith [hca.1, hca.2, hcb.1, hcb.2])
    linarith [hpt (0, 0), hpt (0, 1), hpt (1, 0), hpt (1, 1)]
  · intro ω
    rw [finiteSumGrad_lemma2Counterexample, inner_neg_right, neg_neg, Real.norm_eq_abs, sq_abs,
      RCLike.inner_apply, conj_trivial]; rcases ω with ⟨i1, i2⟩
    rcases fin2_eq_zero_or_one i1 with rfl | rfl <;>
      rcases fin2_eq_zero_or_one i2 with rfl | rfl <;>
      (simp only [ceV, ceW, ceV2, ceW2]; norm_num; nlinarith [hca.1, hca.2, hcb.1, hcb.2])

/-- Explicit 1-epoch (`m = 2`) stochastic conjugate gradient trajectory on `H = ℝ` for
`lemma2CounterexampleObj` (`HasAvgSmoothGrad 2`, `b = 1`, `φ = 0`, `γ = 1`, `β_o = 1 / 10`,
`ρ = 4 / 5`, `η ∈ [1 / 4, 1 / 2]`, Armijo `c₁ = 1 / 10`, strong Wolfe `c₂ = 4 / 5`,
`βHat = 3 / 4`, and uniform deviation bound `σ = 4`) whose next-epoch initial direction
`d₀' = -v 2` violates the `k = 0` squared-norm bound for any prescribed `τ : ℝ` and `α : ℝ`. -/
theorem exists_alg1_trajectory_gt_lemma2_bound (α τ : ℝ) :
    ∃ (w₀ : ℝ) (w y v d : ℕ → Fin 2 × Fin 2 → ℝ) (η : ℕ → Fin 2 × Fin 2 → ℝ≥0),
      (∀ ω, w 0 ω = w₀) ∧ (∀ ω, v 0 ω = TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 0 ω)) ∧
      (∀ ω, d 0 ω = -v 0 ω) ∧ (∀ k < 2, ∀ ω, y k ω = scgProxStep 0 (η k ω) (w k ω) (d k ω)) ∧
      (∀ k < 2, ∀ ω, w (k + 1) ω = scgMomentumStep 1 (w k ω) (y k ω)) ∧
      (∀ ω, v 1 ω = sarahGradUpdate lemma2CounterexampleGrad {ω.1} (w 0 ω) (w 1 ω) (v 0 ω)) ∧
      (∀ ω, d 1 ω = -v 1 ω + betaAFR (1 / 10) (4 / 5) (v 0 ω) (v 1 ω) • d 0 ω) ∧
      (∀ ω, v 2 ω = sarahGradUpdate lemma2CounterexampleGrad {ω.2} (w 1 ω) (w 2 ω) (v 1 ω)) ∧
      (∀ k < 2, ∀ ω, (1 / 4 : ℝ) ≤ (η k ω : ℝ) ∧ (η k ω : ℝ) ≤ 1 / 2) ∧
      (∀ k < 2, ∀ ω (i : Fin 2), lemma2CounterexampleObj i (w k ω + (η k ω : ℝ) * d k ω) ≤
        lemma2CounterexampleObj i (w k ω) +
          (1 / 10 : ℝ) * (η k ω : ℝ) * ⟪lemma2CounterexampleGrad i (w k ω), d k ω⟫_ℝ) ∧
      (∀ k < 2, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -(4 / 5 : ℝ) * ⟪v k ω, d k ω⟫_ℝ) ∧
      (∀ k < 2, ∀ ω, betaFR (v k ω) (v (k + 1) ω) ≤ 3 / 4 ∧
        ‖v (k + 1) ω‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖v k ω‖ ^ 2) ∧
      (∀ k ≤ 2, ∫ ω, ‖v k ω - TauCeti.finiteSumGrad lemma2CounterexampleGrad (w k ω)‖ ^ 2
        ∂lemma2CounterexampleMeasure ≤ (4 : ℝ) ^ 2) ∧
      (∀ ω, -⟪TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 2 ω), -v 2 ω⟫_ℝ ≤
        (1 / (1 - (4 / 5 : ℝ))) * ‖TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 2 ω)‖ ^ 2) ∧
      dirBoundCoeff α (3 / 4) 0 *
          ∫ ω, ‖TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 2 ω)‖ ^ 2
            ∂lemma2CounterexampleMeasure + (3 / 4 : ℝ) ^ (2 * 0) * τ * (4 : ℝ) ^ 2 <
        ∫ ω, ‖-v 2 ω‖ ^ 2 ∂lemma2CounterexampleMeasure := by
  let K : ℕ := max 10 ⌈10 * max τ 0⌉₊
  let w₀ : ℝ := 2 * Real.pi * (2 * (K : ℝ) + 1)
  have hK10 : (10 : ℝ) ≤ K := by exact_mod_cast le_max_left 10 ⌈10 * max τ 0⌉₊
  have hKτ : 10 * max τ 0 ≤ K :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 10 ⌈10 * max τ 0⌉₊)
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hw₀_ge : (120 : ℝ) ≤ w₀ := by dsimp only [w₀]; nlinarith
  have hw₀_τ : 120 * τ + 6 < w₀ := by dsimp only [w₀]; nlinarith [le_max_left τ 0, le_max_right τ 0]
  have hcos0 := cos_two_pi_mul_odd K; have hcos1 := cos_pi_mul_odd K
  have hv1_sarah : ∀ ω, ceV w₀ 1 ω =
      sarahGradUpdate lemma2CounterexampleGrad {ω.1} (ceW w₀ 0 ω) (ceW w₀ 1 ω) (ceV w₀ 0 ω) :=
    fun ω ↦ by
      change ceV1 w₀ ω = sarahGradUpdate lemma2CounterexampleGrad {ω.1} w₀ (w₀ / 2) w₀
      rw [sarahGradUpdate_def, ProbabilityTheory.miniBatchAvg_singleton,
        ProbabilityTheory.miniBatchAvg_singleton, lemma2CounterexampleGrad_def,
        lemma2CounterexampleGrad_def, hcos0, hcos1]; dsimp only [ceV1]; ring
  have hbeta1 : ∀ ω, betaAFR (1 / 10) (4 / 5) (ceV w₀ 0 ω) (ceV w₀ 1 ω) = 1 / 10 := fun ω ↦ by
    change betaAFR (1 / 10) (4 / 5) w₀ (ceV1 w₀ ω) = 1 / 10
    rw [betaAFR_def, betaFR_def, min_eq_left_iff, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, ← mul_div_assoc, le_div_iff₀ (by nlinarith : 0 < w₀ ^ 2)]
    rcases ω with ⟨i1, _⟩
    rcases fin2_eq_zero_or_one i1 with rfl | rfl <;> (dsimp only [ceV1]; norm_num; nlinarith)
  have hd1_eq : ∀ ω,
      ceD w₀ 1 ω = -ceV w₀ 1 ω + betaAFR (1 / 10) (4 / 5) (ceV w₀ 0 ω) (ceV w₀ 1 ω) • ceD w₀ 0 ω :=
    fun ω ↦ by
      rw [hbeta1 ω]; change ceD1 w₀ ω = -ceV1 w₀ ω + (1 / 10 : ℝ) * (-w₀)
      dsimp only [ceD1, ceV1]; ring
  have hv2_sarah : ∀ ω, ceV w₀ 2 ω =
      sarahGradUpdate lemma2CounterexampleGrad {ω.2} (ceW w₀ 1 ω) (ceW w₀ 2 ω) (ceV w₀ 1 ω) :=
    fun ω ↦ by
      change ceV2 w₀ ω = sarahGradUpdate lemma2CounterexampleGrad {ω.2} (w₀ / 2) (ceW2 w₀ ω)
        (ceV1 w₀ ω)
      rw [sarahGradUpdate_def, ProbabilityTheory.miniBatchAvg_singleton,
        ProbabilityTheory.miniBatchAvg_singleton, lemma2CounterexampleGrad_def,
        lemma2CounterexampleGrad_def, hcos1]; dsimp only [ceV2, ceV1]; ring
  have hy_eq : ∀ k < 2, ∀ ω, ceY w₀ k ω = scgProxStep 0 (ceEta k ω) (ceW w₀ k ω) (ceD w₀ k ω) := by
    intro k hk ω; interval_cases k
    · rw [scgProxStep_zero_regularizer, smul_eq_mul]; norm_num [ceY, ceW, ceD, ceEta]; ring
    · rcases ω with ⟨i1, _⟩; rcases fin2_eq_zero_or_one i1 with rfl | rfl <;>
        (rw [scgProxStep_zero_regularizer, smul_eq_mul]
         norm_num [ceY, ceW, ceD, ceEta, ceW2, ceD1]; ring)
  have hw_eq : ∀ k < 2, ∀ ω, ceW w₀ (k + 1) ω = scgMomentumStep 1 (ceW w₀ k ω) (ceY w₀ k ω) := by
    intro k hk ω; interval_cases k <;> simp [scgMomentumStep_one, ceW, ceY]
  have hη_bounds : ∀ k < 2, ∀ ω, (1 / 4 : ℝ) ≤ (ceEta k ω : ℝ) ∧ (ceEta k ω : ℝ) ≤ 1 / 2 := by
    intro k hk ω; interval_cases k
    · norm_num [ceEta]
    · rcases ω with ⟨i1, _⟩; rcases fin2_eq_zero_or_one i1 with rfl | rfl <;> norm_num [ceEta]
  obtain ⟨hwolfe, hassump2, hdev_bound, hinit2⟩ := ce_wolfe_and_assump2 hw₀_ge
  have hviolate : dirBoundCoeff α (3 / 4) 0 *
      ∫ ω, ‖TauCeti.finiteSumGrad lemma2CounterexampleGrad (ceW w₀ 2 ω)‖ ^ 2
        ∂lemma2CounterexampleMeasure + (3 / 4 : ℝ) ^ (2 * 0) * τ * (4 : ℝ) ^ 2 <
      ∫ ω, ‖-ceV w₀ 2 ω‖ ^ 2 ∂lemma2CounterexampleMeasure := by
    rw [dirBoundCoeff_zero α (by norm_num), mul_zero, pow_zero, one_mul, one_mul]
    simp_rw [finiteSumGrad_lemma2Counterexample, norm_neg, Real.norm_eq_abs, sq_abs]
    rw [integral_lemma2CounterexampleMeasure, integral_lemma2CounterexampleMeasure]
    have h0 : (ceV w₀ 2 (0, 0)) ^ 2 + (ceV w₀ 2 (0, 1)) ^ 2 - 2 * (ceW w₀ 2 (0, 0)) ^ 2 =
        2 * (1 + Real.cos ((1 / 5 : ℝ) * w₀ + 1)) ^ 2 - (8 / 5 : ℝ) * w₀ := by
      simp only [ceV, ceW, ceV2, ceW2]; norm_num; ring
    have h1 : (ceV w₀ 2 (1, 0)) ^ 2 + (ceV w₀ 2 (1, 1)) ^ 2 - 2 * (ceW w₀ 2 (1, 0)) ^ 2 =
        2 * (1 + Real.cos ((7 / 20 : ℝ) * w₀ - 1 / 2)) ^ 2 + (14 / 5 : ℝ) * w₀ + 4 := by
      simp only [ceV, ceW, ceV2, ceW2]; norm_num; ring
    rw [show ceW w₀ 2 (0, 1) = ceW w₀ 2 (0, 0) from rfl,
      show ceW w₀ 2 (1, 1) = ceW w₀ 2 (1, 0) from rfl]
    nlinarith [sq_nonneg (1 + Real.cos ((1 / 5 : ℝ) * w₀ + 1)),
      sq_nonneg (1 + Real.cos ((7 / 20 : ℝ) * w₀ - 1 / 2))]
  exact ⟨w₀, ceW w₀, ceY w₀, ceV w₀, ceD w₀, ceEta, fun _ ↦ rfl, fun _ ↦ by simp [ceV, ceW],
    fun _ ↦ rfl, hy_eq, hw_eq, hv1_sarah, hd1_eq, hv2_sarah, hη_bounds, ce_armijo hw₀_ge,
    hwolfe, hassump2, hdev_bound, hinit2, hviolate⟩

/-- No uniform constant `τ > 0` makes the non-restarted search-direction bound hold across all
initial points `w₀ : ℝ` under `2`-average smoothness, uniform mini-batch SARAH updates, AFR
conjugate parameters, Armijo and strong Wolfe line searches, bounded Fletcher–Reeves ratio
`βHat = 3 / 4`, and fixed estimator deviation `σ = 4` alone. -/
theorem not_exists_uniform_tau_lemma2_of_bounded_deviation (α : ℝ) :
    ¬ ∃ τ : ℝ, 0 < τ ∧
      ∀ (w₀ : ℝ) (w y v d : ℕ → Fin 2 × Fin 2 → ℝ) (η : ℕ → Fin 2 × Fin 2 → ℝ≥0),
        (∀ ω, w 0 ω = w₀) → (∀ ω, v 0 ω = TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 0 ω)) →
        (∀ ω, d 0 ω = -v 0 ω) → (∀ k < 2, ∀ ω, y k ω = scgProxStep 0 (η k ω) (w k ω) (d k ω)) →
        (∀ k < 2, ∀ ω, w (k + 1) ω = scgMomentumStep 1 (w k ω) (y k ω)) →
        (∀ ω, v 1 ω = sarahGradUpdate lemma2CounterexampleGrad {ω.1} (w 0 ω) (w 1 ω) (v 0 ω)) →
        (∀ ω, d 1 ω = -v 1 ω + betaAFR (1 / 10) (4 / 5) (v 0 ω) (v 1 ω) • d 0 ω) →
        (∀ ω, v 2 ω = sarahGradUpdate lemma2CounterexampleGrad {ω.2} (w 1 ω) (w 2 ω) (v 1 ω)) →
        (∀ k < 2, ∀ ω, (1 / 4 : ℝ) ≤ (η k ω : ℝ) ∧ (η k ω : ℝ) ≤ 1 / 2) →
        (∀ k < 2, ∀ ω (i : Fin 2), lemma2CounterexampleObj i (w k ω + (η k ω : ℝ) * d k ω) ≤
          lemma2CounterexampleObj i (w k ω) +
            (1 / 10 : ℝ) * (η k ω : ℝ) * ⟪lemma2CounterexampleGrad i (w k ω), d k ω⟫_ℝ) →
        (∀ k < 2, ∀ ω, |⟪v (k + 1) ω, d k ω⟫_ℝ| ≤ -(4 / 5 : ℝ) * ⟪v k ω, d k ω⟫_ℝ) →
        (∀ k < 2, ∀ ω, betaFR (v k ω) (v (k + 1) ω) ≤ 3 / 4 ∧
          ‖v (k + 1) ω‖ ^ 2 ≤ (3 / 4 : ℝ) * ‖v k ω‖ ^ 2) →
        (∀ k ≤ 2, ∫ ω, ‖v k ω - TauCeti.finiteSumGrad lemma2CounterexampleGrad (w k ω)‖ ^ 2
          ∂lemma2CounterexampleMeasure ≤ (4 : ℝ) ^ 2) →
        (∀ ω, -⟪TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 2 ω), -v 2 ω⟫_ℝ ≤
          (1 / (1 - (4 / 5 : ℝ))) * ‖TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 2 ω)‖ ^ 2) →
        ∫ ω, ‖-v 2 ω‖ ^ 2 ∂lemma2CounterexampleMeasure ≤
          dirBoundCoeff α (3 / 4) 0 *
            ∫ ω, ‖TauCeti.finiteSumGrad lemma2CounterexampleGrad (w 2 ω)‖ ^ 2
              ∂lemma2CounterexampleMeasure + (3 / 4 : ℝ) ^ (2 * 0) * τ * (4 : ℝ) ^ 2 := by
  rintro ⟨τ, _, hτ⟩
  rcases exists_alg1_trajectory_gt_lemma2_bound α τ with
    ⟨w₀, w, y, v, d, η, hw0, hv0, hd0, hy, hw, hv1, hd1, hv2, hη, harm, hwolfe, ha2, hdev,
      hinit2, hgt⟩
  exact not_lt_of_ge
    (hτ w₀ w y v d η hw0 hv0 hd0 hy hw hv1 hd1 hv2 hη harm hwolfe ha2 hdev hinit2) hgt

/-- Sharpness of the initial alignment hypothesis `-⟪v 0, d 0⟫_ℝ ≤ (1 / (1 - c₂)) * ‖v 0‖ ^ 2`:
on `H = ℝ` with `c₂ = 1 / 3`, `α = 2 = phiAux (1 / 3)`, `βHat = 1 / 9`, and `σ = 1`, there exist
sequences `v d : ℕ → ℝ` and `β : ℕ → ℝ` satisfying the conjugate recursion,
`|β (k + 1)| = betaFR (v k) (v (k + 1)) = 1 / 9`, strong Wolfe curvature with equality for every
`k`, and `‖d 0 - (-v 0)‖ ^ 2 = 1 ≤ σ ^ 2`, yet for every `τ : ℝ` there exists `k : ℕ` with
`dirBoundCoeff 2 (1 / 9) k * ‖v 0‖ ^ 2 + (1 / 9) ^ (2 * k) * τ * 1 ^ 2 < ‖d k‖ ^ 2`. -/
theorem not_exists_tau_without_init_inner_bound :
    ∃ (v d : ℕ → ℝ) (β : ℕ → ℝ), phiAux (1 / 3) = 2 ∧ ‖d 0 - (-v 0)‖ ^ 2 ≤ (1 : ℝ) ^ 2 ∧
      (∀ k, d (k + 1) = -v (k + 1) + β (k + 1) • d k) ∧
      (∀ k, |β (k + 1)| ≤ betaFR (v k) (v (k + 1))) ∧
      (∀ k, ‖v (k + 1)‖ ^ 2 ≤ (1 / 9 : ℝ) * ‖v k‖ ^ 2) ∧
      (∀ k, |⟪v (k + 1), d k⟫_ℝ| ≤ -(1 / 3 : ℝ) * ⟪v k, d k⟫_ℝ) ∧
      ∀ τ : ℝ, ∃ k : ℕ, dirBoundCoeff 2 (1 / 9) k * ‖v 0‖ ^ 2 +
        (1 / 9 : ℝ) ^ (2 * k) * τ * (1 : ℝ) ^ 2 < ‖d k‖ ^ 2 := by
  let v : ℕ → ℝ := fun k ↦ (1 / 3 : ℝ) ^ k
  let d : ℕ → ℝ := fun k ↦ -((3 / 2 : ℝ) * (1 / 3 : ℝ) ^ k + (1 / 2 : ℝ) * (1 / 9 : ℝ) ^ k)
  let β : ℕ → ℝ := fun _ ↦ 1 / 9
  refine ⟨v, d, β, by rw [phiAux_def]; norm_num, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only [v, d]; rw [Real.norm_eq_abs, sq_abs]; norm_num
  · intro k; simp only [v, d, β, smul_eq_mul, pow_succ]; ring
  · intro k; rw [betaFR_def, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; dsimp only [v, β]
    rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 9), le_div_iff₀ (by positivity), pow_succ]
    ring_nf; exact le_rfl
  · intro k; rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; dsimp only [v]; rw [pow_succ]
    ring_nf; exact le_rfl
  · intro k
    have hvpos : 0 < v k := by dsimp only [v]; positivity
    have hdneg : d k < 0 := by
      dsimp only [d]; linarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 3) k,
        pow_pos (by norm_num : (0 : ℝ) < 1 / 9) k]
    have hvsucc : v (k + 1) = (1 / 3 : ℝ) * v k := by dsimp only [v]; rw [pow_succ']
    simp only [RCLike.inner_apply, conj_trivial, hvsucc]
    rw [abs_of_nonpos (by nlinarith : d k * ((1 / 3 : ℝ) * v k) ≤ 0)]; ring_nf; exact le_rfl
  · intro τ; refine ⟨⌈max τ 0⌉₊, ?_⟩; set k : ℕ := ⌈max τ 0⌉₊
    have hτk : τ ≤ (k : ℝ) := (le_max_left τ 0).trans (Nat.le_ceil _)
    have h3pow : (k : ℝ) < (3 : ℝ) ^ k := by
      have hnat : k < 3 ^ k := by
        induction k with
        | zero => norm_num
        | succ n ih => omega
      exact_mod_cast hnat
    have hpow81 : (1 / 9 : ℝ) ^ (2 * k) = (1 / 81 : ℝ) ^ k := by rw [pow_mul]; norm_num
    have hdir : dirBoundCoeff 2 (1 / 9) k =
        (9 / 4 : ℝ) * (1 / 9 : ℝ) ^ k - (5 / 4 : ℝ) * (1 / 81 : ℝ) ^ k := by
      rw [dirBoundCoeff_def, hpow81]; ring
    have hd_sq : ‖d k‖ ^ 2 = (9 / 4 : ℝ) * (1 / 9 : ℝ) ^ k + (3 / 2 : ℝ) * (1 / 27 : ℝ) ^ k +
        (1 / 4 : ℝ) * (1 / 81 : ℝ) ^ k := by
      rw [Real.norm_eq_abs, sq_abs]; dsimp only [d]
      have h1 : ((1 / 3 : ℝ) ^ k) ^ 2 = (1 / 9 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have h2 : (1 / 3 : ℝ) ^ k * (1 / 9 : ℝ) ^ k = (1 / 27 : ℝ) ^ k := by rw [← mul_pow]; norm_num
      have h3 : ((1 / 9 : ℝ) ^ k) ^ 2 = (1 / 81 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      linear_combination (9 / 4 : ℝ) * h1 + (3 / 2 : ℝ) * h2 + (1 / 4 : ℝ) * h3
    have hpow27 : (1 / 27 : ℝ) ^ k = (3 : ℝ) ^ k * (1 / 81 : ℝ) ^ k := by rw [← mul_pow]; norm_num
    have hpos81 : (0 : ℝ) < (1 / 81 : ℝ) ^ k := by positivity
    rw [hdir, hd_sq, hpow27, hpow81, (by simp [v] : ‖v 0‖ ^ 2 = 1)]; nlinarith

end Counterexamples

end Papers.arxiv_2310_13251

end

end
