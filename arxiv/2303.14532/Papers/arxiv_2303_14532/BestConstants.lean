module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yogesh J. Bagul, "Stringent bounds for the
   non-zero Bernoulli numbers", arXiv:2303.14532 (v7), https://arxiv.org/abs/2303.14532.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14532.EulerProductBounds
public import Papers.arxiv_2303_14532.SievedZetaLogDeriv

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import PaperLib.NumberTheory.BernoulliPolynomial.EvenBounds

/-!
# Best Possible Constants and Sharpness Comparisons for Even Bernoulli Numbers

This module formalizes Theorems 2.6 and 2.8 and Remark 3 from Section 2 of Yogesh J. Bagul,
"Stringent bounds for the non-zero Bernoulli numbers" (`arXiv:2303.14532v7`), proved under
standard Lean axioms:
* Auxiliary monotonicity function $h_m(x) = p_m^x \left(1 - \frac{1}{\zeta_m(x)}\right)$ ($m \ge 1$,
  $x \ge 2$), its strict antitonicity on $[2, \infty)$, its limit $\lim_{x \to \infty} h_m(x) = 1$,
  and its exact boundary value at $x = 2$.
* **Theorem 2.6** (`thm2_6_non_strict`, `thm2_6_strict_of_two_le`, `thm2_6_lower_best_possible`,
  `thm2_6_upper_best_possible`): determination of the best possible constants $\alpha = 1$ and
  $\beta = 9(1 - 8/\pi^2)$, together with the $k = 1$ equality witness and counterexample
  (`thm2_6_eq_at_one`, `thm2_6_strict_counterexample_at_one`) to the strict upper inequality at
  $k = 1$.
* **Remark 3** (`remark3_lower_stronger`, `remark3_upper_stronger`): proof that both the lower
  and upper bounds in (2.7) strictly sharpen Alzer's bounds (1.9) for all $k \ge 1$.
* **Theorem 2.8** (`thm2_8_non_strict`, `thm2_8_strict_of_two_le`, `thm2_8_lower_best_possible`,
  `thm2_8_upper_best_possible`): general best possible constants $\alpha' = 1$ and
  $\beta' = p_m^2 \left(1 - \frac{8}{\pi^2} \prod_{n=1}^{m-1} \frac{p_n^2}{p_n^2 - 1}\right)$
  for every $m \ge 2$, together with the $k = 1$ equality witness and counterexample
  (`thm2_8_eq_at_one`, `thm2_8_strict_counterexample_at_one`).

## Main declarations
* `Papers.arxiv_2303_14532.bagulAuxFun`: auxiliary function $h_m(x)$ on $[2, \infty)$.
* `Papers.arxiv_2303_14532.bagulAuxFun_strictAntiOn`: strict antitonicity on $[2, \infty)$.
* `Papers.arxiv_2303_14532.thm2_6_non_strict`: double inequality (2.7) for all $k \ge 1$.
* `Papers.arxiv_2303_14532.thm2_6_strict_of_two_le`: strict double inequality (2.7) for $k \ge 2$.
* `Papers.arxiv_2303_14532.remark3_lower_stronger`: strict improvement over Alzer's lower bound.
* `Papers.arxiv_2303_14532.remark3_upper_stronger`: strict improvement over Alzer's upper bound.
* `Papers.arxiv_2303_14532.thm2_8_non_strict`: general double inequality for $m \ge 2, k \ge 1$.
* `Papers.arxiv_2303_14532.thm2_8_strict_of_two_le`: strict general inequality for
  $m \ge 2, k \ge 2$.
-/

namespace Papers.arxiv_2303_14532

open scoped Nat

private lemma nthPrime_pos_real (m : ℕ) : (0 : ℝ) < (nthPrime m : ℝ) :=
  Nat.cast_pos.mpr (nthPrime_prime m).pos

private lemma one_lt_nthPrime_real (m : ℕ) : (1 : ℝ) < (nthPrime m : ℝ) := by
  exact_mod_cast (nthPrime_prime m).one_lt

private lemma log_nthPrime_pos (m : ℕ) : 0 < Real.log (nthPrime m : ℝ) :=
  Real.log_pos (one_lt_nthPrime_real m)

private lemma eight_lt_pi_sq : (8 : ℝ) < Real.pi ^ 2 := by
  have h1 := Real.two_le_pi
  have h2 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  nlinarith

private lemma pi_sq_lt_ten : Real.pi ^ 2 < (10 : ℝ) := by
  have h1 : Real.pi < (315 : ℝ) / 100 := by linarith [Real.pi_lt_d2]
  have h2 : (0 : ℝ) < Real.pi := Real.pi_pos
  nlinarith

public section

/-- Auxiliary monotonicity function
$h_m(x) := p_m^x \left(1 - \frac{1}{\zeta_m(x)}\right)$ for $m \ge 1$ and $x > 1$. -/
@[expose] noncomputable def bagulAuxFun (m : ℕ) (x : ℝ) : ℝ :=
  (nthPrime m : ℝ) ^ x * (1 - 1 / sievedZetaReal m x)

/-- Definitional formula for `bagulAuxFun`. -/
theorem bagulAuxFun_def (m : ℕ) (x : ℝ) :
    bagulAuxFun m x = (nthPrime m : ℝ) ^ x * (1 - 1 / sievedZetaReal m x) := rfl

/-- Equivalent quotient form $h_m(x) = \frac{p_m^x (\zeta_m(x) - 1)}{\zeta_m(x)}$ for $x > 1$. -/
theorem bagulAuxFun_eq_div (m : ℕ) {x : ℝ} (hx : 1 < x) :
    bagulAuxFun m x = (nthPrime m : ℝ) ^ x * (sievedZetaReal m x - 1) / sievedZetaReal m x := by
  have hz : sievedZetaReal m x ≠ 0 := (sievedZetaReal_pos hx).ne'
  rw [bagulAuxFun_def]
  field_simp [hz]

/-- Limit $\lim_{x \to \infty} h_m(x) = 1$ for every $m \in \mathbb{N}$. -/
theorem tendsto_bagulAuxFun_atTop (m : ℕ) :
    Filter.Tendsto (bagulAuxFun m) Filter.atTop (nhds 1) := by
  have hlim : Filter.Tendsto
      (fun x : ℝ ↦ (nthPrime m : ℝ) ^ x * (sievedZetaReal m x - 1) / sievedZetaReal m x)
      Filter.atTop (nhds (1 / 1)) :=
    (tendsto_nthPrime_pow_mul_sievedZetaReal_sub_one_atTop m).div
      (tendsto_sievedZetaReal_atTop m) one_ne_zero
  rw [div_one] at hlim
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  exact (bagulAuxFun_eq_div m hx).symm

/-- Exact value of $h_m(2)$ for $m \ge 1$:
$h_m(2) = p_m^2 \left(1 - \frac{8}{\pi^2} \prod_{n=1}^{m-1} \frac{p_n^2}{p_n^2 - 1}\right)$. -/
theorem bagulAuxFun_two {m : ℕ} (hm : 1 ≤ m) :
    bagulAuxFun m 2 = (nthPrime m : ℝ) ^ 2 *
      (1 - 8 / Real.pi ^ 2 * ∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ 2 / ((nthPrime n : ℝ) ^ 2 - 1)) := by
  rw [bagulAuxFun_def, sievedZetaReal_two_eq hm]
  have hsq : (nthPrime m : ℝ) ^ (2 : ℝ) = (nthPrime m : ℝ) ^ 2 := by norm_num
  have hprod_inv :
      (∏ n ∈ Finset.Icc 1 (m - 1),
        ((Nat.nth Nat.Prime n : ℝ) ^ 2 - 1) / (Nat.nth Nat.Prime n : ℝ) ^ 2)⁻¹ =
      ∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ 2 / ((nthPrime n : ℝ) ^ 2 - 1) := by
    rw [← Finset.prod_inv_distrib]
    refine Finset.prod_congr rfl fun n _ ↦ ?_
    rw [nthPrime_def, inv_div]
  rw [hsq]
  congr 1
  rw [one_div, mul_inv, hprod_inv, inv_div]

/-- Special value $h_1(2) = 9\left(1 - \frac{8}{\pi^2}\right)$. -/
theorem bagulAuxFun_one_two : bagulAuxFun 1 2 = 9 * (1 - 8 / Real.pi ^ 2) := by
  rw [bagulAuxFun_two le_rfl, nthPrime_one]
  norm_num

/-- Differentiability of `bagulAuxFun m` at every $x > 1$. -/
theorem differentiableAt_bagulAuxFun (m : ℕ) {x : ℝ} (hx : 1 < x) :
    DifferentiableAt ℝ (bagulAuxFun m) x := by
  have h1 : DifferentiableAt ℝ (fun t : ℝ ↦ (nthPrime m : ℝ) ^ t) x :=
    (HasDerivAt.const_rpow (nthPrime_pos_real m) (hasDerivAt_id x)).differentiableAt
  have h2 : DifferentiableAt ℝ (fun t : ℝ ↦ 1 - 1 / sievedZetaReal m t) x :=
    (differentiableAt_const (1 : ℝ)).sub
      ((differentiableAt_const (1 : ℝ)).div
        (differentiableAt_sievedZetaReal m hx) (sievedZetaReal_pos hx).ne')
  exact h1.mul h2

/-- Derivative formula for `bagulAuxFun m` at any $x > 1$:
$h_m'(x) = \frac{p_m^x \ln p_m}{\zeta_m(x)} \left[(\zeta_m(x) - 1) -
\sum_{n=0}^\infty \frac{\log p_{m+n} / \log p_m}{p_{m+n}^x - 1}\right]$. -/
theorem deriv_bagulAuxFun (m : ℕ) {x : ℝ} (hx : 1 < x) :
    deriv (bagulAuxFun m) x =
      (nthPrime m : ℝ) ^ x * Real.log (nthPrime m : ℝ) / sievedZetaReal m x *
        ((sievedZetaReal m x - 1) -
          ∑' n : ℕ,
            (Real.log (nthPrime (m + n) : ℝ) / Real.log (nthPrime m : ℝ)) /
              ((nthPrime (m + n) : ℝ) ^ x - 1)) := by
  let p : ℝ := nthPrime m
  have hp_pos : 0 < p := nthPrime_pos_real m
  have hp_gt1 : 1 < p := one_lt_nthPrime_real m
  have hlog_ne : Real.log p ≠ 0 := (Real.log_pos hp_gt1).ne'
  have hz_pos : 0 < sievedZetaReal m x := sievedZetaReal_pos hx
  have hz_ne : sievedZetaReal m x ≠ 0 := hz_pos.ne'
  have hd_pow : HasDerivAt (fun t : ℝ ↦ p ^ t) (Real.log p * p ^ x) x := by
    simpa using HasDerivAt.const_rpow hp_pos (hasDerivAt_id x)
  have hd_sieve : HasDerivAt (sievedZetaReal m) (deriv (sievedZetaReal m) x) x :=
    (differentiableAt_sievedZetaReal m hx).hasDerivAt
  have hd_inv : HasDerivAt (fun t : ℝ ↦ 1 - (sievedZetaReal m t)⁻¹)
      (deriv (sievedZetaReal m) x / sievedZetaReal m x ^ 2) x := by
    have h1 := (hasDerivAt_const x (1 : ℝ)).sub (hd_sieve.inv hz_ne)
    refine h1.congr_deriv ?_
    ring
  have hd_prod : HasDerivAt (bagulAuxFun m)
      ((Real.log p * p ^ x) * (1 - (sievedZetaReal m x)⁻¹) +
        p ^ x * (deriv (sievedZetaReal m) x / sievedZetaReal m x ^ 2)) x := by
    have hmul := hd_pow.mul hd_inv
    have hfun : ((fun t : ℝ ↦ p ^ t) * fun t : ℝ ↦ 1 - (sievedZetaReal m t)⁻¹) =
        bagulAuxFun m := by
      ext t
      simp [bagulAuxFun_def, p, one_div]
    rwa [hfun] at hmul
  rw [hd_prod.deriv]
  have hlog_deriv := deriv_sievedZetaReal_div (m := m) hx
  have htsum_eq : (∑' n : ℕ,
      (Real.log (nthPrime (m + n) : ℝ) / Real.log (nthPrime m : ℝ)) /
        ((nthPrime (m + n) : ℝ) ^ x - 1)) =
      (∑' n : ℕ,
        Real.log (Nat.nth Nat.Prime (m + n) : ℝ) /
          ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) / Real.log p := by
    rw [← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    simp [p, nthPrime_def, div_div, mul_comm]
  rw [htsum_eq]
  have hderiv_sub : deriv (sievedZetaReal m) x =
      -(∑' n : ℕ,
        Real.log (Nat.nth Nat.Prime (m + n) : ℝ) /
          ((Nat.nth Nat.Prime (m + n) : ℝ) ^ x - 1)) * sievedZetaReal m x := by
    exact (div_eq_iff hz_ne).mp hlog_deriv
  rw [hderiv_sub]
  dsimp only [p] at hlog_ne ⊢
  field_simp [hz_ne, hlog_ne]
  ring

/-- Strict negativity $h_m'(x) < 0$ for all $m \ge 1$ and $x \ge 2$. -/
theorem deriv_bagulAuxFun_neg {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 2 ≤ x) :
    deriv (bagulAuxFun m) x < 0 := by
  have hx1 : (1 : ℝ) < x := by linarith
  rw [deriv_bagulAuxFun m hx1]
  have hpref : 0 < (nthPrime m : ℝ) ^ x * Real.log (nthPrime m : ℝ) / sievedZetaReal m x :=
    div_pos (mul_pos (Real.rpow_pos_of_pos (nthPrime_pos_real m) x) (log_nthPrime_pos m))
      (sievedZetaReal_pos hx1)
  have hsign := sievedZetaReal_sub_one_lt_log_ratio_sum hm hx
  have hdiff_neg : (sievedZetaReal m x - 1) -
      ∑' n : ℕ,
        (Real.log (nthPrime (m + n) : ℝ) / Real.log (nthPrime m : ℝ)) /
          ((nthPrime (m + n) : ℝ) ^ x - 1) < 0 := by
    simpa only [nthPrime_def, sub_neg] using hsign
  exact mul_neg_of_pos_of_neg hpref hdiff_neg

/-- Strict antitonicity of $h_m$ on $[2, \infty)$ for every $m \ge 1$. -/
theorem bagulAuxFun_strictAntiOn {m : ℕ} (hm : 1 ≤ m) :
    StrictAntiOn (bagulAuxFun m) (Set.Ici 2) := by
  refine strictAntiOn_of_deriv_neg (convex_Ici 2) ?_ ?_
  · intro x hx
    exact (differentiableAt_bagulAuxFun m
      (lt_of_lt_of_le one_lt_two hx)).continuousAt.continuousWithinAt
  · intro x hx
    rw [interior_Ici] at hx
    exact deriv_bagulAuxFun_neg hm hx.le

/-- Strict lower bound $1 < h_m(x)$ for all $m \ge 1$ and $x \ge 2$. -/
theorem one_lt_bagulAuxFun {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 2 ≤ x) :
    1 < bagulAuxFun m x := by
  have hanti := bagulAuxFun_strictAntiOn hm
  have hle_succ : 1 ≤ bagulAuxFun m (x + 1) := by
    by_contra hlt; push Not at hlt
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((tendsto_bagulAuxFun_atTop m).eventually (Ioi_mem_nhds hlt))
    let y : ℝ := max (x + 2) (N + 1)
    have hyN : N ≤ y := le_trans (by linarith) (le_max_right _ _)
    have hy1 : x + 1 < y := lt_of_lt_of_le (by linarith) (le_max_left _ _)
    have h1 : bagulAuxFun m (x + 1) < bagulAuxFun m y := hN y hyN
    have h2 : bagulAuxFun m y < bagulAuxFun m (x + 1) :=
      hanti (by simp; linarith : x + 1 ∈ Set.Ici 2) (by simp; linarith : y ∈ Set.Ici 2) hy1
    linarith
  have hlt_succ : bagulAuxFun m (x + 1) < bagulAuxFun m x :=
    hanti hx (by simp; linarith : x + 1 ∈ Set.Ici 2) (by linarith)
  linarith

/-- Upper bound $h_m(x) \le h_m(2)$ for all $m \ge 1$ and $x \ge 2$. -/
theorem bagulAuxFun_le_two {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 2 ≤ x) :
    bagulAuxFun m x ≤ bagulAuxFun m 2 := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · exact le_rfl
  · exact (bagulAuxFun_strictAntiOn hm (by simp : (2 : ℝ) ∈ Set.Ici 2) hx hlt).le

/-- Strict upper bound $h_m(x) < h_m(2)$ for all $m \ge 1$ and $x > 2$. -/
theorem bagulAuxFun_lt_two {m : ℕ} (hm : 1 ≤ m) {x : ℝ} (hx : 2 < x) :
    bagulAuxFun m x < bagulAuxFun m 2 :=
  bagulAuxFun_strictAntiOn hm (by simp : (2 : ℝ) ∈ Set.Ici 2) hx.le hx

end

private lemma bernoulli_ratio_eq_prod_mul_sieved {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| =
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
        sievedZetaReal m (2 * k) := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2sub_ne : (2 : ℝ) ^ (2 * k) - 1 ≠ 0 := by linarith
  have hpi_ne : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hfac_ne : ((2 * k)! : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hsieve : sievedZetaReal m (2 * k) =
      (((2 : ℝ) ^ (2 * k) - 1) / (2 : ℝ) ^ (2 * k)) *
        (∏ n ∈ Finset.Icc 1 (m - 1),
          ((nthPrime n : ℝ) ^ (2 * k) - 1) / (nthPrime n : ℝ) ^ (2 * k)) *
        zetaReal (2 * k) := by
    rw [sievedZetaReal_def]
    have hrange : Finset.range m = insert 0 (Finset.Icc 1 (m - 1)) := by
      ext n
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
      omega
    rw [hrange, Finset.prod_insert (by simp)]
    have h0 : 1 - (Nat.nth Nat.Prime 0 : ℝ) ^ (-(2 * (k : ℝ))) =
        ((2 : ℝ) ^ (2 * k) - 1) / (2 : ℝ) ^ (2 * k) := by
      have hnth0 : Nat.nth Nat.Prime 0 = 2 := by
        simpa [nthPrime_def] using nthPrime_zero
      rw [hnth0, Nat.cast_ofNat,
        show -(2 * (k : ℝ)) = -((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (by norm_num), Real.rpow_natCast]
      field_simp [h2pow_ne]
    have hprod : ∏ n ∈ Finset.Icc 1 (m - 1),
        (1 - (Nat.nth Nat.Prime n : ℝ) ^ (-(2 * (k : ℝ)))) =
        ∏ n ∈ Finset.Icc 1 (m - 1),
          ((nthPrime n : ℝ) ^ (2 * k) - 1) / (nthPrime n : ℝ) ^ (2 * k) := by
      refine Finset.prod_congr rfl fun n _ ↦ ?_
      have hp_ne : (nthPrime n : ℝ) ^ (2 * k) ≠ 0 :=
        pow_ne_zero _ (nthPrime_pos_real n).ne'
      rw [← nthPrime_def,
        show -(2 * (k : ℝ)) = -((2 * k : ℕ) : ℝ) by push_cast; ring,
        Real.rpow_neg (Nat.cast_nonneg _), Real.rpow_natCast]
      field_simp [hp_ne]
    rw [h0, hprod]
  have hcancel :
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      (∏ n ∈ Finset.Icc 1 (m - 1),
        ((nthPrime n : ℝ) ^ (2 * k) - 1) / (nthPrime n : ℝ) ^ (2 * k)) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun n _ ↦ ?_
    have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := one_lt_nthPrime_real n
    have hpow_gt1 : (1 : ℝ) < (nthPrime n : ℝ) ^ (2 * k) := one_lt_pow₀ hp_gt1 (by omega)
    have hsub_ne : (nthPrime n : ℝ) ^ (2 * k) - 1 ≠ 0 := by linarith
    have hp_ne : (nthPrime n : ℝ) ^ (2 * k) ≠ 0 := by linarith
    field_simp [hsub_ne, hp_ne]
  rw [hsieve, zetaReal_two_mul_nat hk, mul_pow]
  calc Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)|
    _ = 1 * ((((2 : ℝ) ^ (2 * k) - 1) / (2 : ℝ) ^ (2 * k)) *
          ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k) / (2 * ((2 * k)! : ℝ)) *
            |(_root_.bernoulli (2 * k) : ℝ)|)) := by
        field_simp [h2pow_ne, h2sub_ne, hpi_ne, hfac_ne]
    _ = ((∏ n ∈ Finset.Icc 1 (m - 1),
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
        (∏ n ∈ Finset.Icc 1 (m - 1),
          ((nthPrime n : ℝ) ^ (2 * k) - 1) / (nthPrime n : ℝ) ^ (2 * k))) *
        ((((2 : ℝ) ^ (2 * k) - 1) / (2 : ℝ) ^ (2 * k)) *
          ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k) / (2 * ((2 * k)! : ℝ)) *
            |(_root_.bernoulli (2 * k) : ℝ)|)) := by
        rw [hcancel]
    _ = (∏ n ∈ Finset.Icc 1 (m - 1),
          (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
        ((((2 : ℝ) ^ (2 * k) - 1) / (2 : ℝ) ^ (2 * k)) *
          (∏ n ∈ Finset.Icc 1 (m - 1),
            ((nthPrime n : ℝ) ^ (2 * k) - 1) / (nthPrime n : ℝ) ^ (2 * k)) *
          ((2 : ℝ) ^ (2 * k) * Real.pi ^ (2 * k) / (2 * ((2 * k)! : ℝ)) *
            |(_root_.bernoulli (2 * k) : ℝ)|)) := by
        ring

private lemma prod_nthPrime_ratio_pos (m : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    0 < ∏ n ∈ Finset.Icc 1 (m - 1),
      (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1) := by
  refine Finset.prod_pos fun n _ ↦ ?_
  have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := one_lt_nthPrime_real n
  have hpow_gt1 : (1 : ℝ) < (nthPrime n : ℝ) ^ (2 * k) := one_lt_pow₀ hp_gt1 (by omega)
  have hsub_pos : 0 < (nthPrime n : ℝ) ^ (2 * k) - 1 := by linarith
  positivity

private lemma lower_ineq_iff_lt_bagulAuxFun {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k)
    {α : ℝ} (hα : α < (nthPrime m : ℝ) ^ (2 * k)) :
    (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - α)) <
      Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| ↔
      α < bagulAuxFun m (2 * k) := by
  have hx : (1 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 1 < 2 * k)
  have hz_pos : 0 < sievedZetaReal m (2 * k) := sievedZetaReal_pos hx
  have hprod_pos := prod_nthPrime_ratio_pos m hk
  have hpm_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) := pow_pos (nthPrime_pos_real m) (2 * k)
  have hsub_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) - α := by linarith
  have hpow_rpow : (nthPrime m : ℝ) ^ (2 * (k : ℝ)) = (nthPrime m : ℝ) ^ (2 * k) := by
    rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [bernoulli_ratio_eq_prod_mul_sieved hm hk, mul_lt_mul_iff_right₀ hprod_pos,
    div_lt_iff₀ hsub_pos, bagulAuxFun_def, hpow_rpow]
  constructor
  · intro h
    have h1 : (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) <
        (nthPrime m : ℝ) ^ (2 * k) - α := (div_lt_iff₀ hz_pos).mpr (by linarith)
    have h2 : (nthPrime m : ℝ) ^ (2 * k) * (1 - 1 / sievedZetaReal m (2 * k)) =
        (nthPrime m : ℝ) ^ (2 * k) - (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by
      ring
    linarith
  · intro h
    have h2 : (nthPrime m : ℝ) ^ (2 * k) * (1 - 1 / sievedZetaReal m (2 * k)) =
        (nthPrime m : ℝ) ^ (2 * k) - (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by
      ring
    have h1 : (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) <
        (nthPrime m : ℝ) ^ (2 * k) - α := by linarith
    have h1' := (div_lt_iff₀ hz_pos).mp h1
    linarith

private lemma upper_le_iff_bagulAuxFun_le {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (β : ℝ) :
    Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| ≤
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
        ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - β)) ↔
      bagulAuxFun m (2 * k) ≤ β ∧ β < (nthPrime m : ℝ) ^ (2 * k) := by
  have hx : (1 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 1 < 2 * k)
  have hz_gt1 : 1 < sievedZetaReal m (2 * k) := one_lt_sievedZetaReal hx
  have hz_pos : 0 < sievedZetaReal m (2 * k) := by linarith
  have hprod_pos := prod_nthPrime_ratio_pos m hk
  have hpm_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) := pow_pos (nthPrime_pos_real m) (2 * k)
  have hpow_rpow : (nthPrime m : ℝ) ^ (2 * (k : ℝ)) = (nthPrime m : ℝ) ^ (2 * k) := by
    rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [bernoulli_ratio_eq_prod_mul_sieved hm hk, mul_le_mul_iff_right₀ hprod_pos,
    bagulAuxFun_def, hpow_rpow]
  constructor
  · intro h
    have hsub_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) - β := by
      by_contra hle
      have hdiv_nonpos : (nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - β) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hpm_pos.le (not_lt.mp hle)
      linarith
    have h1 := (le_div_iff₀ hsub_pos).mp h
    have h2 : (nthPrime m : ℝ) ^ (2 * k) - β ≤
        (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) :=
      (le_div_iff₀ hz_pos).mpr (by rw [mul_comm]; exact h1)
    have h3 : (nthPrime m : ℝ) ^ (2 * k) * (1 - 1 / sievedZetaReal m (2 * k)) =
        (nthPrime m : ℝ) ^ (2 * k) - (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by
      ring
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨haux, hβ⟩
    have hsub_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) - β := by linarith
    have h3 : (nthPrime m : ℝ) ^ (2 * k) * (1 - 1 / sievedZetaReal m (2 * k)) =
        (nthPrime m : ℝ) ^ (2 * k) - (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by
      ring
    have h2 : (nthPrime m : ℝ) ^ (2 * k) - β ≤
        (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by linarith
    exact (le_div_iff₀ hsub_pos).mpr (by rw [mul_comm]; exact (le_div_iff₀ hz_pos).mp h2)

private lemma upper_lt_iff_bagulAuxFun_lt {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (β : ℝ) :
    Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| <
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
        ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - β)) ↔
      bagulAuxFun m (2 * k) < β ∧ β < (nthPrime m : ℝ) ^ (2 * k) := by
  have hx : (1 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 1 < 2 * k)
  have hz_gt1 : 1 < sievedZetaReal m (2 * k) := one_lt_sievedZetaReal hx
  have hz_pos : 0 < sievedZetaReal m (2 * k) := by linarith
  have hprod_pos := prod_nthPrime_ratio_pos m hk
  have hpm_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) := pow_pos (nthPrime_pos_real m) (2 * k)
  have hpow_rpow : (nthPrime m : ℝ) ^ (2 * (k : ℝ)) = (nthPrime m : ℝ) ^ (2 * k) := by
    rw [show 2 * (k : ℝ) = ((2 * k : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
  rw [bernoulli_ratio_eq_prod_mul_sieved hm hk, mul_lt_mul_iff_right₀ hprod_pos,
    bagulAuxFun_def, hpow_rpow]
  constructor
  · intro h
    have hsub_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) - β := by
      by_contra hle
      have hdiv_nonpos : (nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - β) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hpm_pos.le (not_lt.mp hle)
      linarith
    have h1 := (lt_div_iff₀ hsub_pos).mp h
    have h2 : (nthPrime m : ℝ) ^ (2 * k) - β <
        (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) :=
      (lt_div_iff₀ hz_pos).mpr (by rw [mul_comm]; exact h1)
    have h3 : (nthPrime m : ℝ) ^ (2 * k) * (1 - 1 / sievedZetaReal m (2 * k)) =
        (nthPrime m : ℝ) ^ (2 * k) - (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by
      ring
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨haux, hβ⟩
    have hsub_pos : 0 < (nthPrime m : ℝ) ^ (2 * k) - β := by linarith
    have h3 : (nthPrime m : ℝ) ^ (2 * k) * (1 - 1 / sievedZetaReal m (2 * k)) =
        (nthPrime m : ℝ) ^ (2 * k) - (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by
      ring
    have h2 : (nthPrime m : ℝ) ^ (2 * k) - β <
        (nthPrime m : ℝ) ^ (2 * k) / sievedZetaReal m (2 * k) := by linarith
    exact (lt_div_iff₀ hsub_pos).mpr (by rw [mul_comm]; exact (lt_div_iff₀ hz_pos).mp h2)

private lemma m1_prefactor_mul_iff_lt {k : ℕ} (hk : 1 ≤ k) (lhs rhs : ℝ) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) * lhs < rhs ↔
      lhs < Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) * rhs := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) /
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by positivity
  have hinv_pos : 0 < Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) /
      (2 * ((2 * k)! : ℝ)) := by positivity
  have hprod :
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ))) *
      (2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1))) = 1 := by
    field_simp [(by positivity : Real.pi ^ (2 * k) ≠ 0), h2sub_pos.ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)) : ((2 * k)! : ℝ) ≠ 0)]
  constructor
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hinv_pos
    rwa [← mul_assoc, hprod, one_mul] at h1
  · intro h
    have h1 := mul_lt_mul_of_pos_left h hpref_pos
    have hprod' :
        (2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1))) *
        (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ))) = 1 := by
      rw [mul_comm, hprod]
    rwa [← mul_assoc, hprod', one_mul] at h1

private lemma m1_prefactor_mul_iff_le {k : ℕ} (hk : 1 ≤ k) (lhs rhs : ℝ) :
    lhs ≤ 2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) * rhs ↔
      Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) * lhs ≤ rhs := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) /
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by positivity
  have hinv_pos : 0 < Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) /
      (2 * ((2 * k)! : ℝ)) := by positivity
  have hprod :
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ))) *
      (2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1))) = 1 := by
    field_simp [(by positivity : Real.pi ^ (2 * k) ≠ 0), h2sub_pos.ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)) : ((2 * k)! : ℝ) ≠ 0)]
  constructor
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hinv_pos.le
    rwa [← mul_assoc, hprod, one_mul] at h1
  · intro h
    have h1 := mul_le_mul_of_nonneg_left h hpref_pos.le
    have hprod' :
        (2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1))) *
        (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ))) = 1 := by
      rw [mul_comm, hprod]
    rwa [← mul_assoc, hprod', one_mul] at h1

public section

/-- The optimal upper-bound constant $\beta = 9\left(1 - \frac{8}{\pi^2}\right)$ in Theorem 2.6
of Bagul (`arXiv:2303.14532v7`, eq. (2.7)). -/
@[expose] noncomputable def thm2_6_beta : ℝ :=
  9 * (1 - 8 / Real.pi ^ 2)

/-- Definitional formula for `thm2_6_beta`. -/
theorem thm2_6_beta_def : thm2_6_beta = 9 * (1 - 8 / Real.pi ^ 2) := rfl

/-- Positivity and upper bound $0 < \beta < 2$ for `thm2_6_beta`. -/
theorem thm2_6_beta_bounds : 0 < thm2_6_beta ∧ thm2_6_beta < 2 := by
  have h8 : (8 : ℝ) < Real.pi ^ 2 := eight_lt_pi_sq
  have h10 : Real.pi ^ 2 < (10 : ℝ) := pi_sq_lt_ten
  have hpi_pos : 0 < Real.pi ^ 2 := by positivity
  rw [thm2_6_beta_def]
  constructor
  · have : 8 / Real.pi ^ 2 < 1 := (div_lt_one hpi_pos).mpr h8
    linarith
  · have : 8 / 10 < 8 / Real.pi ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) hpi_pos h10
    linarith

/-- Numerical enclosure $1.704 < 9\left(1 - \frac{8}{\pi^2}\right) < 1.705$ matching
$\beta \approx 1.704875$ in Theorem 2.6 of Bagul (`arXiv:2303.14532v7`). -/
theorem thm2_6_beta_approx : (1704 / 1000 : ℝ) < thm2_6_beta ∧ thm2_6_beta < (1705 / 1000 : ℝ) := by
  have hlo : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  have hhi : Real.pi < (31416 / 10000 : ℝ) := by linarith [Real.pi_lt_d4]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi2_lo : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hpi2_hi : Real.pi ^ 2 < (31416 / 10000 : ℝ) ^ 2 := by nlinarith
  rw [thm2_6_beta_def]
  constructor
  · have hdiv : 8 / Real.pi ^ 2 < 8 / (31415 / 10000 : ℝ) ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2_lo
    linarith
  · have hdiv : 8 / (31416 / 10000 : ℝ) ^ 2 < 8 / Real.pi ^ 2 :=
      div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2_hi
    linarith

/-- **Theorem 2.6** (Bagul, `arXiv:2303.14532v7`, eq. (2.7), valid for all $k \ge 1$):
for every $k \ge 1$,
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \frac{3^{2k}}{3^{2k} - 1} < |B_{2k}| \le
\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \frac{3^{2k}}{3^{2k} - \beta}$
with $\beta = 9(1 - 8/\pi^2)$. -/
theorem thm2_6_non_strict {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| ∧
    |(_root_.bernoulli (2 * k) : ℝ)| ≤
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - thm2_6_beta)) := by
  have hx : (2 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  have h3_gt1 : (1 : ℝ) < (nthPrime 1 : ℝ) ^ (2 * k) := by
    rw [nthPrime_one]; exact one_lt_pow₀ (by norm_num) (by omega)
  have h3_gt9 : (9 : ℝ) ≤ (nthPrime 1 : ℝ) ^ (2 * k) := by
    rw [nthPrime_one]
    calc (9 : ℝ) = (3 : ℝ) ^ (2 * 1) := by norm_num
      _ ≤ (3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨eqn2_2 hk, ?_⟩
  rw [m1_prefactor_mul_iff_le hk]
  have hiff := (upper_le_iff_bagulAuxFun_le (m := 1) le_rfl hk thm2_6_beta).mpr
    ⟨(bagulAuxFun_le_two le_rfl hx).trans_eq bagulAuxFun_one_two,
     lt_of_lt_of_le thm2_6_beta_bounds.2 (by linarith)⟩
  have hprod_empty : Finset.Icc 1 (1 - 1) = ∅ := by decide
  rw [hprod_empty, Finset.prod_empty, one_mul, nthPrime_one] at hiff
  exact hiff

/-- **Theorem 2.6** (strict upper inequality for $k \ge 2$): for every $k \ge 2$,
$\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \frac{3^{2k}}{3^{2k} - 1} < |B_{2k}| <
\frac{2(2k)!}{\pi^{2k}(2^{2k} - 1)} \frac{3^{2k}}{3^{2k} - \beta}$. -/
theorem thm2_6_strict_of_two_le {k : ℕ} (hk : 2 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - 1)) <
      |(_root_.bernoulli (2 * k) : ℝ)| ∧
    |(_root_.bernoulli (2 * k) : ℝ)| <
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - thm2_6_beta)) := by
  have hk1 : 1 ≤ k := by omega
  have hx : (2 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 < 2 * k)
  have h3_gt9 : (9 : ℝ) ≤ (nthPrime 1 : ℝ) ^ (2 * k) := by
    rw [nthPrime_one]
    calc (9 : ℝ) = (3 : ℝ) ^ (2 * 1) := by norm_num
      _ ≤ (3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  refine ⟨eqn2_2 hk1, ?_⟩
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) /
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by positivity
  have hiff := (upper_lt_iff_bagulAuxFun_lt (m := 1) le_rfl hk1 thm2_6_beta).mpr
    ⟨(bagulAuxFun_lt_two le_rfl hx).trans_eq bagulAuxFun_one_two,
     lt_of_lt_of_le thm2_6_beta_bounds.2 (by linarith)⟩
  have hprod_empty : Finset.Icc 1 (1 - 1) = ∅ := by decide
  rw [hprod_empty, Finset.prod_empty, one_mul, nthPrime_one] at hiff
  have h1 := mul_lt_mul_of_pos_left hiff hpref_pos
  have hcancel :
      (2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1))) *
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ))) = 1 := by
    field_simp [(by positivity : Real.pi ^ (2 * k) ≠ 0), h2sub_pos.ne',
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (2 * k)) : ((2 * k)! : ℝ) ≠ 0)]
  rwa [← mul_assoc, hcancel, one_mul] at h1

/-- Boundary equality at $k = 1$ in Theorem 2.6: $|B_2| = 1/6$ equals the upper bound
$\frac{2 \cdot 2!}{\pi^2 (2^2 - 1)} \frac{3^2}{3^2 - \beta}$. -/
theorem thm2_6_eq_at_one :
    |(_root_.bernoulli (2 * 1) : ℝ)| =
      2 * ((2 * 1)! : ℝ) / (Real.pi ^ (2 * 1) * ((2 : ℝ) ^ (2 * 1) - 1)) *
        ((3 : ℝ) ^ (2 * 1) / ((3 : ℝ) ^ (2 * 1) - thm2_6_beta)) := by
  have hb2 : (_root_.bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_two]
    norm_num
  rw [Nat.mul_one, hb2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), thm2_6_beta_def]
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  field_simp [hpi]
  ring

/-- Counterexample at $k = 1$ to the strict upper inequality stated for all $k \in \mathbb{N}$
in Theorem 2.6 (eq. (2.7)) of Bagul (`arXiv:2303.14532v7`). -/
theorem thm2_6_strict_counterexample_at_one :
    ¬ (|(_root_.bernoulli (2 * 1) : ℝ)| <
      2 * ((2 * 1)! : ℝ) / (Real.pi ^ (2 * 1) * ((2 : ℝ) ^ (2 * 1) - 1)) *
        ((3 : ℝ) ^ (2 * 1) / ((3 : ℝ) ^ (2 * 1) - thm2_6_beta))) := by
  rw [thm2_6_eq_at_one]
  exact lt_irrefl _

/-- Best-possible characterization of $\alpha = 1$ in Theorem 2.6: for any $\alpha < 9$,
the lower inequality holds for all $k \ge 1$ if and only if $\alpha \le 1$. -/
theorem thm2_6_lower_best_possible {α : ℝ} (hα : α < 9) :
    (∀ {k : ℕ}, 1 ≤ k →
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - α)) <
      |(_root_.bernoulli (2 * k) : ℝ)|) ↔ α ≤ 1 := by
  have hprod_empty : Finset.Icc 1 (1 - 1) = ∅ := by decide
  constructor
  · intro hall
    by_contra hgt
    push Not at hgt
    have hev := (tendsto_bagulAuxFun_atTop 1).eventually (Iio_mem_nhds hgt)
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    obtain ⟨k, hk1, hNk⟩ : ∃ k : ℕ, 1 ≤ k ∧ N ≤ 2 * (k : ℝ) := by
      obtain ⟨n, hn⟩ := exists_nat_ge N
      refine ⟨max 1 n, le_max_left _ _, ?_⟩
      have hn' : (n : ℝ) ≤ (max 1 n : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hlt_α : bagulAuxFun 1 (2 * k) < α := hN (2 * k) hNk
    have hα_lt_pow : α < (nthPrime 1 : ℝ) ^ (2 * k) := by
      rw [nthPrime_one]; norm_num
      have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (2 * k) := by
        calc (9 : ℝ) = (3 : ℝ) ^ (2 * 1) := by norm_num
          _ ≤ (3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    have hbound := (m1_prefactor_mul_iff_lt hk1 _ _).mp (hall hk1)
    have hiff := (lower_ineq_iff_lt_bagulAuxFun (m := 1) le_rfl hk1 hα_lt_pow).mp
    rw [hprod_empty, Finset.prod_empty, one_mul, nthPrime_one] at hiff
    norm_num at hiff
    linarith [hiff hbound]
  · intro hα1 k hk1
    have hα_lt_pow : α < (nthPrime 1 : ℝ) ^ (2 * k) := by
      rw [nthPrime_one]; norm_num
      have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (2 * k) := by
        calc (9 : ℝ) = (3 : ℝ) ^ (2 * 1) := by norm_num
          _ ≤ (3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
      linarith
    rw [m1_prefactor_mul_iff_lt hk1]
    have hiff := (lower_ineq_iff_lt_bagulAuxFun (m := 1) le_rfl hk1 hα_lt_pow).mpr
    rw [hprod_empty, Finset.prod_empty, one_mul, nthPrime_one] at hiff
    norm_num at hiff
    have hx : (2 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
    exact hiff (lt_of_le_of_lt hα1 (one_lt_bagulAuxFun le_rfl hx))

/-- Best-possible characterization of $\beta = 9(1 - 8/\pi^2)$ in Theorem 2.6:
the upper inequality holds for all $k \ge 1$ if and only if $\beta \in [9(1 - 8/\pi^2), 9)$. -/
theorem thm2_6_upper_best_possible (β : ℝ) :
    (∀ {k : ℕ}, 1 ≤ k →
      |(_root_.bernoulli (2 * k) : ℝ)| ≤
        2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
          ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - β))) ↔
      thm2_6_beta ≤ β ∧ β < 9 := by
  have hprod_empty : Finset.Icc 1 (1 - 1) = ∅ := by decide
  constructor
  · intro hall
    have h1 := (m1_prefactor_mul_iff_le le_rfl _ _).mp (hall le_rfl)
    have hiff := (upper_le_iff_bagulAuxFun_le (m := 1) le_rfl le_rfl β).mp
    rw [hprod_empty, Finset.prod_empty, one_mul, nthPrime_one] at hiff
    have ⟨haux, h9⟩ := hiff h1
    rw [show (2 * (1 : ℕ) : ℝ) = 2 by norm_num, bagulAuxFun_one_two, ← thm2_6_beta_def] at haux
    norm_num at h9
    exact ⟨haux, h9⟩
  · rintro ⟨hβ_lo, hβ_hi⟩ k hk1
    rw [m1_prefactor_mul_iff_le hk1]
    have hiff := (upper_le_iff_bagulAuxFun_le (m := 1) le_rfl hk1 β).mpr
    rw [hprod_empty, Finset.prod_empty, one_mul, nthPrime_one] at hiff
    norm_num at hiff
    have hx : (2 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
    have h9 : (9 : ℝ) ≤ (3 : ℝ) ^ (2 * k) := by
      calc (9 : ℝ) = (3 : ℝ) ^ (2 * 1) := by norm_num
        _ ≤ (3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
    exact hiff (((bagulAuxFun_le_two le_rfl hx).trans_eq bagulAuxFun_one_two).trans hβ_lo)
      (by linarith)

/-- Alzer's optimal upper-bound exponent $\delta = 2 + \frac{\ln(1 - 6/\pi^2)}{\ln 2}$
from eq. (1.9) of Bagul (`arXiv:2303.14532v7`). -/
@[expose] noncomputable def alzerDelta : ℝ :=
  2 + Real.log (1 - 6 / Real.pi ^ 2) / Real.log 2

/-- Definitional formula for `alzerDelta`. -/
theorem alzerDelta_def : alzerDelta = 2 + Real.log (1 - 6 / Real.pi ^ 2) / Real.log 2 := rfl

/-- Fundamental identity $2^\delta = 4\left(1 - \frac{6}{\pi^2}\right)$ for Alzer's constant. -/
theorem two_rpow_alzerDelta : (2 : ℝ) ^ alzerDelta = 4 * (1 - 6 / Real.pi ^ 2) := by
  have hpi_pos : 0 < Real.pi ^ 2 := by positivity
  have h6_lt : 6 / Real.pi ^ 2 < 1 := (div_lt_one hpi_pos).mpr (by linarith [eight_lt_pi_sq])
  have harg_pos : 0 < 1 - 6 / Real.pi ^ 2 := by linarith
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  rw [alzerDelta_def, Real.rpow_add zero_lt_two, show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num,
    Real.rpow_def_of_pos zero_lt_two,
    show Real.log 2 * (Real.log (1 - 6 / Real.pi ^ 2) / Real.log 2) =
      Real.log (1 - 6 / Real.pi ^ 2) by field_simp [hlog2_ne],
    Real.exp_log harg_pos]

/-- **Remark 3** (Bagul, `arXiv:2303.14532v7`, lower-bound comparison with Alzer (1.9)):
for every $k \ge 1$, the lower bound in (2.7) strictly dominates Alzer's lower bound (1.9)
with $\theta = 0$. -/
theorem remark3_lower_stronger {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) * (1 / (1 - (2 : ℝ) ^ (0 - (2 * (k : ℝ))))) <
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - 1)) := by
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have h3pow_gt : (1 : ℝ) < (3 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h3sub_pos : 0 < (3 : ℝ) ^ (2 * k) - 1 := by linarith
  have hpi_ne : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) /
      (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by positivity
  have hlhs_eq :
      2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) * (1 / (1 - (2 : ℝ) ^ (0 - (2 * (k : ℝ))))) =
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) := by
    rw [zero_sub, show -(2 * (k : ℝ)) = -((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_pow]
    field_simp [h2pow_ne, h2sub_pos.ne', hpi_ne]
  rw [hlhs_eq]
  have h3_gt1 : 1 < (3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - 1) := by
    rw [one_lt_div h3sub_pos]
    linarith
  exact lt_mul_of_one_lt_right hpref_pos h3_gt1

/-- **Remark 3** (Bagul, `arXiv:2303.14532v7`, upper-bound comparison with Alzer (1.9)):
for every $k \ge 2$, the upper bound in (2.7) strictly improves upon Alzer's upper bound (1.9)
with $\delta = 2 + \frac{\ln(1 - 6/\pi^2)}{\ln 2}$. -/
theorem remark3_upper_stronger {k : ℕ} (hk : 2 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - thm2_6_beta)) <
      2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
        (1 / (1 - (2 : ℝ) ^ (alzerDelta - (2 * (k : ℝ))))) := by
  have hk1 : 1 ≤ k := by omega
  have h2pow_gt : (1 : ℝ) < (2 : ℝ) ^ (2 * k) := one_lt_pow₀ (by norm_num) (by omega)
  have h2pow_ne : (2 : ℝ) ^ (2 * k) ≠ 0 := pow_ne_zero _ two_ne_zero
  have h2sub_pos : 0 < (2 : ℝ) ^ (2 * k) - 1 := by linarith
  have h3_ge9 : (9 : ℝ) ≤ (3 : ℝ) ^ (2 * k) := by
    calc (9 : ℝ) = (3 : ℝ) ^ (2 * 1) := by norm_num
      _ ≤ (3 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h3sub_pos : 0 < (3 : ℝ) ^ (2 * k) - thm2_6_beta := by
    linarith [thm2_6_beta_bounds.2]
  have hpi_ne : Real.pi ^ (2 * k) ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  have hdelta_lt4 : (2 : ℝ) ^ alzerDelta < 4 := by
    rw [two_rpow_alzerDelta]
    have : 0 < 6 / Real.pi ^ 2 := by positivity
    linarith
  have h2_ge4 : (4 : ℝ) ≤ (2 : ℝ) ^ (2 * k) := by
    calc (4 : ℝ) = (2 : ℝ) ^ (2 * 1) := by norm_num
      _ ≤ (2 : ℝ) ^ (2 * k) := pow_le_pow_right₀ (by norm_num) (by omega)
  have h2sub_delta_pos : 0 < (2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ alzerDelta := by linarith
  have hrhs_eq :
      2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
        (1 / (1 - (2 : ℝ) ^ (alzerDelta - (2 * (k : ℝ))))) =
      2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) *
        (1 / ((2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ alzerDelta)) := by
    rw [show alzerDelta - 2 * (k : ℝ) = alzerDelta + -((2 * k : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_add zero_lt_two, Real.rpow_neg (by norm_num), Real.rpow_natCast, mul_pow]
    field_simp [h2pow_ne, h2sub_delta_pos.ne', hpi_ne]
  have hlhs_eq :
      2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - thm2_6_beta)) =
      (2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k)) *
        ((1 / ((2 : ℝ) ^ (2 * k) - 1)) *
          ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - thm2_6_beta))) := by
    field_simp [hpi_ne, h2sub_pos.ne', h3sub_pos.ne']
  rw [hrhs_eq, hlhs_eq]
  have hpref_pos : 0 < 2 * ((2 * k)! : ℝ) / Real.pi ^ (2 * k) := by positivity
  refine mul_lt_mul_of_pos_left ?_ hpref_pos
  have hkey : thm2_6_beta * ((2 : ℝ) ^ (2 * k) - 1) <
      ((2 : ℝ) ^ alzerDelta - 1) * (3 : ℝ) ^ (2 * k) := by
    have hratio : thm2_6_beta = 3 * ((2 : ℝ) ^ alzerDelta - 1) := by
      rw [thm2_6_beta_def, two_rpow_alzerDelta]
      ring
    have hdelta_sub_pos : 0 < (2 : ℝ) ^ alzerDelta - 1 := by
      have hβ_pos := thm2_6_beta_bounds.1
      linarith
    have hpow_cmp : 3 * ((2 : ℝ) ^ (2 * k) - 1) < (3 : ℝ) ^ (2 * k) := by
      have hexp : k = 2 + (k - 2) := by omega
      have h2eq : (2 : ℝ) ^ (2 * k) = 16 * (4 : ℝ) ^ (k - 2) := by
        conv_lhs => rw [hexp, show 2 * (2 + (k - 2)) = 4 + 2 * (k - 2) by omega,
          pow_add, pow_mul]
        norm_num
      have h3eq : (3 : ℝ) ^ (2 * k) = 81 * (9 : ℝ) ^ (k - 2) := by
        conv_lhs => rw [hexp, show 2 * (2 + (k - 2)) = 4 + 2 * (k - 2) by omega,
          pow_add, pow_mul]
        norm_num
      have hle : (4 : ℝ) ^ (k - 2) ≤ (9 : ℝ) ^ (k - 2) :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have hpos : (0 : ℝ) < (9 : ℝ) ^ (k - 2) := by positivity
      rw [h2eq, h3eq]
      nlinarith
    rw [hratio]
    nlinarith
  have hmul_lt : (3 : ℝ) ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - (2 : ℝ) ^ alzerDelta) <
      ((2 : ℝ) ^ (2 * k) - 1) * ((3 : ℝ) ^ (2 * k) - thm2_6_beta) := by
    nlinarith
  have hden_pos : 0 < ((2 : ℝ) ^ (2 * k) - 1) * ((3 : ℝ) ^ (2 * k) - thm2_6_beta) :=
    mul_pos h2sub_pos h3sub_pos
  rw [div_mul_div_comm, one_mul, div_lt_div_iff₀ hden_pos h2sub_delta_pos]
  linarith

/-- Boundary equality at $k = 1$ in Remark 3: both Bagul's upper bound (2.7) and Alzer's
upper bound (1.9) equal $|B_2| = 1/6$. -/
theorem remark3_upper_eq_at_one :
    2 * ((2 * 1)! : ℝ) / (Real.pi ^ (2 * 1) * ((2 : ℝ) ^ (2 * 1) - 1)) *
        ((3 : ℝ) ^ (2 * 1) / ((3 : ℝ) ^ (2 * 1) - thm2_6_beta)) =
      2 * ((2 * 1)! : ℝ) / (2 * Real.pi) ^ (2 * 1) *
        (1 / (1 - (2 : ℝ) ^ (alzerDelta - (2 * (1 : ℝ))))) := by
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hrhs :
      2 * ((2 * 1)! : ℝ) / (2 * Real.pi) ^ (2 * 1) *
        (1 / (1 - (2 : ℝ) ^ (alzerDelta - (2 * (1 : ℝ))))) = 1 / 6 := by
    rw [show alzerDelta - 2 * (1 : ℝ) = alzerDelta + -(2 : ℝ) by ring,
      Real.rpow_add zero_lt_two, Real.rpow_neg (by norm_num),
      show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num, two_rpow_alzerDelta,
      Nat.mul_one, Nat.factorial_two, Nat.cast_ofNat]
    field_simp [hpi]
    ring
  have hlhs :
      2 * ((2 * 1)! : ℝ) / (Real.pi ^ (2 * 1) * ((2 : ℝ) ^ (2 * 1) - 1)) *
        ((3 : ℝ) ^ (2 * 1) / ((3 : ℝ) ^ (2 * 1) - thm2_6_beta)) = 1 / 6 := by
    have hb2 : (_root_.bernoulli 2 : ℝ) = 1 / 6 := by
      rw [bernoulli_two]; norm_num
    rw [← thm2_6_eq_at_one, Nat.mul_one, hb2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6)]
  rw [hlhs, hrhs]

/-- Counterexample at $k = 1$ to strict `<` in Remark 3's upper-bound comparison. -/
theorem remark3_upper_strict_counterexample_at_one :
    ¬ (2 * ((2 * 1)! : ℝ) / (Real.pi ^ (2 * 1) * ((2 : ℝ) ^ (2 * 1) - 1)) *
        ((3 : ℝ) ^ (2 * 1) / ((3 : ℝ) ^ (2 * 1) - thm2_6_beta)) <
      2 * ((2 * 1)! : ℝ) / (2 * Real.pi) ^ (2 * 1) *
        (1 / (1 - (2 : ℝ) ^ (alzerDelta - (2 * (1 : ℝ)))))) := by
  rw [remark3_upper_eq_at_one]
  exact lt_irrefl _

/-- Non-strict upper-bound comparison in Remark 3 valid for all $k \ge 1$. -/
theorem remark3_upper_le {k : ℕ} (hk : 1 ≤ k) :
    2 * ((2 * k)! : ℝ) / (Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1)) *
        ((3 : ℝ) ^ (2 * k) / ((3 : ℝ) ^ (2 * k) - thm2_6_beta)) ≤
      2 * ((2 * k)! : ℝ) / (2 * Real.pi) ^ (2 * k) *
        (1 / (1 - (2 : ℝ) ^ (alzerDelta - (2 * (k : ℝ))))) := by
  rcases eq_or_lt_of_le hk with rfl | hgt
  · rw [Nat.cast_one]
    exact remark3_upper_eq_at_one.le
  · exact (remark3_upper_stronger hgt).le

/-- The optimal upper-bound constant
$\beta' = p_m^2 \left[1 - \frac{8}{\pi^2} \prod_{n=1}^{m-1} \frac{p_n^2}{p_n^2 - 1}\right]$
in Theorem 2.8 of Bagul (`arXiv:2303.14532v7`). -/
@[expose] noncomputable def thm2_8_beta (m : ℕ) : ℝ :=
  (nthPrime m : ℝ) ^ 2 *
    (1 - 8 / Real.pi ^ 2 * ∏ n ∈ Finset.Icc 1 (m - 1),
      (nthPrime n : ℝ) ^ 2 / ((nthPrime n : ℝ) ^ 2 - 1))

/-- Definitional formula for `thm2_8_beta`. -/
theorem thm2_8_beta_def (m : ℕ) :
    thm2_8_beta m = (nthPrime m : ℝ) ^ 2 *
      (1 - 8 / Real.pi ^ 2 * ∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ 2 / ((nthPrime n : ℝ) ^ 2 - 1)) := rfl

/-- Boundary identity $\beta'(m) = h_m(2)$ for every $m \ge 1$. -/
theorem thm2_8_beta_eq_bagulAuxFun_two {m : ℕ} (hm : 1 ≤ m) :
    thm2_8_beta m = bagulAuxFun m 2 :=
  (bagulAuxFun_two hm).symm

/-- At $m = 1$, `thm2_8_beta 1` reduces to `thm2_6_beta`. -/
theorem thm2_8_beta_one : thm2_8_beta 1 = thm2_6_beta := by
  rw [thm2_8_beta_eq_bagulAuxFun_two le_rfl, bagulAuxFun_one_two, thm2_6_beta_def]

/-- Bounds $1 < \beta'(m) < p_m^2$ for every $m \ge 1$. -/
theorem thm2_8_beta_bounds {m : ℕ} (hm : 1 ≤ m) :
    1 < thm2_8_beta m ∧ thm2_8_beta m < (nthPrime m : ℝ) ^ 2 := by
  rw [thm2_8_beta_eq_bagulAuxFun_two hm]
  refine ⟨one_lt_bagulAuxFun hm le_rfl, ?_⟩
  rw [bagulAuxFun_def, show (nthPrime m : ℝ) ^ (2 : ℝ) = (nthPrime m : ℝ) ^ 2 by norm_num]
  have hz_gt1 : 1 < sievedZetaReal m 2 := one_lt_sievedZetaReal one_lt_two
  have hz_pos : 0 < sievedZetaReal m 2 := by linarith
  have hpm_pos : 0 < (nthPrime m : ℝ) ^ 2 := pow_pos (nthPrime_pos_real m) 2
  have hfac_lt1 : 1 - 1 / sievedZetaReal m 2 < 1 := by
    have : 0 < 1 / sievedZetaReal m 2 := one_div_pos.mpr hz_pos
    linarith
  nlinarith

/-- **Theorem 2.8** (Bagul, `arXiv:2303.14532v7`, valid for all $m \ge 2$ and $k \ge 1$):
for every $m \ge 2$ and $k \ge 1$,
$\prod_{n=1}^{m-1} \frac{p_n^{2k}}{p_n^{2k} - 1} \cdot \frac{p_m^{2k}}{p_m^{2k} - 1} <
\frac{\pi^{2k}(2^{2k} - 1)}{2(2k)!} |B_{2k}| \le
\prod_{n=1}^{m-1} \frac{p_n^{2k}}{p_n^{2k} - 1} \cdot \frac{p_m^{2k}}{p_m^{2k} - \beta'}$. -/
theorem thm2_8_non_strict {m k : ℕ} (hm : 2 ≤ m) (hk : 1 ≤ k) :
    (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - 1)) <
      Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| ∧
    Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| ≤
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - thm2_8_beta m)) := by
  have hm1 : 1 ≤ m := by omega
  have hx : (2 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
  have hpm_gt1 : (1 : ℝ) < (nthPrime m : ℝ) := one_lt_nthPrime_real m
  have hpm_sq_le : (nthPrime m : ℝ) ^ 2 ≤ (nthPrime m : ℝ) ^ (2 * k) := by
    calc (nthPrime m : ℝ) ^ 2 = (nthPrime m : ℝ) ^ (2 * 1) := by norm_num
      _ ≤ (nthPrime m : ℝ) ^ (2 * k) := pow_le_pow_right₀ hpm_gt1.le (by omega)
  have h1_lt : (1 : ℝ) < (nthPrime m : ℝ) ^ (2 * k) := one_lt_pow₀ hpm_gt1 (by omega)
  refine ⟨?_, ?_⟩
  · exact (lower_ineq_iff_lt_bagulAuxFun hm1 hk h1_lt).mpr (one_lt_bagulAuxFun hm1 hx)
  · exact (upper_le_iff_bagulAuxFun_le hm1 hk (thm2_8_beta m)).mpr
      ⟨(bagulAuxFun_le_two hm1 hx).trans_eq (thm2_8_beta_eq_bagulAuxFun_two hm1).symm,
       lt_of_lt_of_le (thm2_8_beta_bounds hm1).2 hpm_sq_le⟩

/-- **Theorem 2.8** (strict upper inequality for $m \ge 2$ and $k \ge 2$):
for every $m \ge 2$ and $k \ge 2$, strict inequality holds on both sides. -/
theorem thm2_8_strict_of_two_le {m k : ℕ} (hm : 2 ≤ m) (hk : 2 ≤ k) :
    (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - 1)) <
      Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| ∧
    Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| <
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - thm2_8_beta m)) := by
  have hm1 : 1 ≤ m := by omega
  have hk1 : 1 ≤ k := by omega
  have hx : (2 : ℝ) < 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 < 2 * k)
  have hpm_gt1 : (1 : ℝ) < (nthPrime m : ℝ) := one_lt_nthPrime_real m
  have hpm_sq_le : (nthPrime m : ℝ) ^ 2 ≤ (nthPrime m : ℝ) ^ (2 * k) := by
    calc (nthPrime m : ℝ) ^ 2 = (nthPrime m : ℝ) ^ (2 * 1) := by norm_num
      _ ≤ (nthPrime m : ℝ) ^ (2 * k) := pow_le_pow_right₀ hpm_gt1.le (by omega)
  have h1_lt : (1 : ℝ) < (nthPrime m : ℝ) ^ (2 * k) := one_lt_pow₀ hpm_gt1 (by omega)
  refine ⟨?_, ?_⟩
  · exact (lower_ineq_iff_lt_bagulAuxFun hm1 hk1 h1_lt).mpr (one_lt_bagulAuxFun hm1 hx.le)
  · exact (upper_lt_iff_bagulAuxFun_lt hm1 hk1 (thm2_8_beta m)).mpr
      ⟨(bagulAuxFun_lt_two hm1 hx).trans_eq (thm2_8_beta_eq_bagulAuxFun_two hm1).symm,
       lt_of_lt_of_le (thm2_8_beta_bounds hm1).2 hpm_sq_le⟩

/-- Boundary equality at $k = 1$ in Theorem 2.8 for every $m \ge 1$. -/
theorem thm2_8_eq_at_one {m : ℕ} (hm : 1 ≤ m) :
    Real.pi ^ (2 * 1) * ((2 : ℝ) ^ (2 * 1) - 1) / (2 * ((2 * 1)! : ℝ)) *
        |(_root_.bernoulli (2 * 1) : ℝ)| =
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * 1) / ((nthPrime n : ℝ) ^ (2 * 1) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * 1) / ((nthPrime m : ℝ) ^ (2 * 1) - thm2_8_beta m)) := by
  have _ := hm
  have hb2 : (_root_.bernoulli 2 : ℝ) = 1 / 6 := by
    rw [bernoulli_two]
    norm_num
  have hpi : Real.pi ^ 2 ≠ 0 := pow_ne_zero 2 Real.pi_ne_zero
  have hprod_ne : (∏ n ∈ Finset.Icc 1 (m - 1),
      (nthPrime n : ℝ) ^ 2 / ((nthPrime n : ℝ) ^ 2 - 1)) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun n _ ↦ ?_
    have hp_gt1 : (1 : ℝ) < (nthPrime n : ℝ) := one_lt_nthPrime_real n
    have hnum : (nthPrime n : ℝ) ^ 2 ≠ 0 := by positivity
    have hden : (nthPrime n : ℝ) ^ 2 - 1 ≠ 0 := by nlinarith
    exact div_ne_zero hnum hden
  have hpm_ne : (nthPrime m : ℝ) ^ 2 ≠ 0 := pow_ne_zero 2 (nthPrime_pos_real m).ne'
  rw [Nat.mul_one, hb2, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6), thm2_8_beta_def]
  simp only [Nat.factorial_two, Nat.cast_ofNat]
  generalize ∏ n ∈ Finset.Icc 1 (m - 1),
    (nthPrime n : ℝ) ^ 2 / ((nthPrime n : ℝ) ^ 2 - 1) = P at hprod_ne ⊢
  field_simp [hpi, hprod_ne, hpm_ne, (nthPrime_pos_real m).ne']
  ring

/-- Counterexample at $k = 1$ to the strict upper inequality stated for all $k \in \mathbb{N}$
in Theorem 2.8 of Bagul (`arXiv:2303.14532v7`). -/
theorem thm2_8_strict_counterexample_at_one {m : ℕ} (hm : 2 ≤ m) :
    ¬ (Real.pi ^ (2 * 1) * ((2 : ℝ) ^ (2 * 1) - 1) / (2 * ((2 * 1)! : ℝ)) *
        |(_root_.bernoulli (2 * 1) : ℝ)| <
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * 1) / ((nthPrime n : ℝ) ^ (2 * 1) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * 1) / ((nthPrime m : ℝ) ^ (2 * 1) - thm2_8_beta m))) := by
  rw [thm2_8_eq_at_one (Nat.le_of_succ_le hm)]
  exact lt_irrefl _

/-- Best-possible characterization of $\alpha' = 1$ in Theorem 2.8: for any $m \ge 2$ and
$\alpha' < p_m^2$, the lower inequality holds for all $k \ge 1$ if and only if $\alpha' \le 1$. -/
theorem thm2_8_lower_best_possible {m : ℕ} (hm : 2 ≤ m) {α' : ℝ}
    (hα' : α' < (nthPrime m : ℝ) ^ 2) :
    (∀ {k : ℕ}, 1 ≤ k →
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - α')) <
      Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)|) ↔ α' ≤ 1 := by
  have hm1 : 1 ≤ m := Nat.le_of_succ_le hm
  have hpm_gt1 : (1 : ℝ) < (nthPrime m : ℝ) := one_lt_nthPrime_real m
  constructor
  · intro hall
    by_contra hgt
    push Not at hgt
    have hev := (tendsto_bagulAuxFun_atTop m).eventually (Iio_mem_nhds hgt)
    rcases Filter.eventually_atTop.mp hev with ⟨N, hN⟩
    obtain ⟨k, hk1, hNk⟩ : ∃ k : ℕ, 1 ≤ k ∧ N ≤ 2 * (k : ℝ) := by
      obtain ⟨n, hn⟩ := exists_nat_ge N
      refine ⟨max 1 n, le_max_left _ _, ?_⟩
      have hn' : (n : ℝ) ≤ (max 1 n : ℕ) := Nat.cast_le.mpr (le_max_right _ _)
      linarith
    have hlt_α : bagulAuxFun m (2 * k) < α' := hN (2 * k) hNk
    have hpm_sq_le : (nthPrime m : ℝ) ^ 2 ≤ (nthPrime m : ℝ) ^ (2 * k) := by
      calc (nthPrime m : ℝ) ^ 2 = (nthPrime m : ℝ) ^ (2 * 1) := by norm_num
        _ ≤ (nthPrime m : ℝ) ^ (2 * k) := pow_le_pow_right₀ hpm_gt1.le (by omega)
    have hbound := (lower_ineq_iff_lt_bagulAuxFun hm1 hk1 (lt_of_lt_of_le hα' hpm_sq_le)).mp
      (hall hk1)
    linarith
  · intro hα1 k hk1
    have hx : (2 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
    have hpm_sq_le : (nthPrime m : ℝ) ^ 2 ≤ (nthPrime m : ℝ) ^ (2 * k) := by
      calc (nthPrime m : ℝ) ^ 2 = (nthPrime m : ℝ) ^ (2 * 1) := by norm_num
        _ ≤ (nthPrime m : ℝ) ^ (2 * k) := pow_le_pow_right₀ hpm_gt1.le (by omega)
    exact (lower_ineq_iff_lt_bagulAuxFun hm1 hk1 (lt_of_lt_of_le hα' hpm_sq_le)).mpr
      (lt_of_le_of_lt hα1 (one_lt_bagulAuxFun hm1 hx))

/-- Best-possible characterization of $\beta' = \text{thm2\_8\_beta } m$ in Theorem 2.8:
for any $m \ge 2$, the upper inequality holds for all $k \ge 1$ if and only if
$\beta' \in [\text{thm2\_8\_beta } m, p_m^2)$. -/
theorem thm2_8_upper_best_possible {m : ℕ} (hm : 2 ≤ m) (β' : ℝ) :
    (∀ {k : ℕ}, 1 ≤ k →
      Real.pi ^ (2 * k) * ((2 : ℝ) ^ (2 * k) - 1) / (2 * ((2 * k)! : ℝ)) *
        |(_root_.bernoulli (2 * k) : ℝ)| ≤
      (∏ n ∈ Finset.Icc 1 (m - 1),
        (nthPrime n : ℝ) ^ (2 * k) / ((nthPrime n : ℝ) ^ (2 * k) - 1)) *
      ((nthPrime m : ℝ) ^ (2 * k) / ((nthPrime m : ℝ) ^ (2 * k) - β'))) ↔
      thm2_8_beta m ≤ β' ∧ β' < (nthPrime m : ℝ) ^ 2 := by
  have hm1 : 1 ≤ m := Nat.le_of_succ_le hm
  have hpm_gt1 : (1 : ℝ) < (nthPrime m : ℝ) := one_lt_nthPrime_real m
  constructor
  · intro hall
    have ⟨haux, hpm⟩ := (upper_le_iff_bagulAuxFun_le hm1 le_rfl β').mp (hall le_rfl)
    rw [show (2 * (1 : ℕ) : ℝ) = 2 by norm_num,
      ← thm2_8_beta_eq_bagulAuxFun_two hm1] at haux
    norm_num at hpm
    exact ⟨haux, hpm⟩
  · rintro ⟨hβ_lo, hβ_hi⟩ k hk1
    have hx : (2 : ℝ) ≤ 2 * (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * k)
    have hpm_sq_le : (nthPrime m : ℝ) ^ 2 ≤ (nthPrime m : ℝ) ^ (2 * k) := by
      calc (nthPrime m : ℝ) ^ 2 = (nthPrime m : ℝ) ^ (2 * 1) := by norm_num
        _ ≤ (nthPrime m : ℝ) ^ (2 * k) := pow_le_pow_right₀ hpm_gt1.le (by omega)
    exact (upper_le_iff_bagulAuxFun_le hm1 hk1 β').mpr
      ⟨((bagulAuxFun_le_two hm1 hx).trans_eq
        (thm2_8_beta_eq_bagulAuxFun_two hm1).symm).trans hβ_lo,
       lt_of_lt_of_le hβ_hi hpm_sq_le⟩

end

end Papers.arxiv_2303_14532
