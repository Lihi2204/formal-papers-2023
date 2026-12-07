module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_12634.OrderStatistics
public import Papers.arxiv_2311_12634.QIdentities

/-!
# Univariate and Joint $\nu$-Variate $q$-Order Statistic Distributions for $q$-Uniform Marginals

Formalization of the explicit univariate $q$-distribution functions and $q$-density functions of
the maximum, minimum, and $k$-th $q$-order statistics (Theorem 3.3), together with
the full $\nu$-variate joint $q$-order density and its nested Jackson $q$-integral normalization
(Corollary 3.11), from Section 3.1 of Malvina Vamvakari, *On $q$-Order
Statistics* (`arXiv:2311.12634`).

## Main declarations

* **Univariate $q$-order statistic distributions**:
  - `Papers.arxiv_2311_12634.qUniformMaxCDF`, `Papers.arxiv_2311_12634.qUniformMaxQDensity`,
    `Papers.arxiv_2311_12634.prod_qUniform_scaled_eq_qUniformMaxCDF`,
    `Papers.arxiv_2311_12634.qDeriv_qUniformMaxCDF`,
    `Papers.arxiv_2311_12634.jacksonIntegral_qUniformMaxQDensity`: maximum $q$-order statistic
    $Y_{(\nu)}$.
  - `Papers.arxiv_2311_12634.qUniformMinCDF`, `Papers.arxiv_2311_12634.qUniformMinQDensity`,
    `Papers.arxiv_2311_12634.qDeriv_qUniformMinCDF`,
    `Papers.arxiv_2311_12634.jacksonIntegral_qUniformMinQDensity`: minimum $q$-order statistic
    $Y_{(1)}$.
  - `Papers.arxiv_2311_12634.qUniformOrderCDF`,
    `Papers.arxiv_2311_12634.qUniformOrderQDensity`,
    `Papers.arxiv_2311_12634.qUniformOrderQDensity_eq`,
    `Papers.arxiv_2311_12634.qUniformOrderCDF_eq_sum_powersetCard`,
    `Papers.arxiv_2311_12634.qDeriv_qUniformOrderCDF`,
    `Papers.arxiv_2311_12634.jacksonIntegral_qUniformOrderQDensity`: general $k$-th $q$-order
    statistic $Y_{(k)}$.
* **Joint $\nu$-variate $q$-order density and nested Jackson integral**:
  - `Papers.arxiv_2311_12634.qUniformJointOrderQDensity`,
    `Papers.arxiv_2311_12634.qUniformJointOrderClosedQDensity`,
    `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral`,
    `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderClosedQDensity`,
    `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderQDensity`: unit nested
    Jackson integral over the $q$-ordered simplex.
  - `Papers.arxiv_2311_12634.mutlquniform2_perm_sum_ne`: erratum witness showing that summing
    the $\nu!$ uniform marginal density products yields $\nu! / (q^{\binom{\nu}{2}} t^\nu)$
    rather than $[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$ when $\nu \ge 2$.

## Source correspondence

From `Vamvakari.tex` (Section 3.1, lines 550--676 and 990--1026):

* Theorem 3.3 (lines 550--676, Eqs. (41)--(46)):
  `Papers.arxiv_2311_12634.qUniformMaxCDF`, `Papers.arxiv_2311_12634.qUniformMaxQDensity`,
  `Papers.arxiv_2311_12634.qDeriv_qUniformMaxCDF`,
  `Papers.arxiv_2311_12634.jacksonIntegral_qUniformMaxQDensity`,
  `Papers.arxiv_2311_12634.qUniformMinCDF`, `Papers.arxiv_2311_12634.qUniformMinQDensity`,
  `Papers.arxiv_2311_12634.qDeriv_qUniformMinCDF`,
  `Papers.arxiv_2311_12634.jacksonIntegral_qUniformMinQDensity`,
  `Papers.arxiv_2311_12634.qUniformOrderCDF`, `Papers.arxiv_2311_12634.qUniformOrderQDensity`,
  `Papers.arxiv_2311_12634.qDeriv_qUniformOrderCDF`,
  `Papers.arxiv_2311_12634.jacksonIntegral_qUniformOrderQDensity`.
* Corollary 3.11 (lines 990--1026):
  `Papers.arxiv_2311_12634.qUniformJointOrderQDensity`,
  `Papers.arxiv_2311_12634.qUniformJointOrderClosedQDensity`,
  `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral`,
  `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderClosedQDensity`,
  `Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderQDensity`,
  `Papers.arxiv_2311_12634.mutlquniform2_perm_sum_ne`.

## Formalization Notes

* Line 585, line 658, and line 667:
  write the product index as $j = 1, \ldots, \nu - k$ while writing $q^{i - 1}$ in the denominator;
  formalized with matching index $i \in \{0, \ldots, \nu - k - 1\}$.
* Lines 1006--1016 (proof of Corollary 3.11): substituting the product of
  $q$-uniform marginal densities $\prod_{m=1}^\nu (q^{i_m - 1} t)^{-1} =
  (q^{\binom{\nu}{2}} t^\nu)^{-1}$
  for every permutation $(i_1, \ldots, i_\nu) \in S_\nu$ sums $\nu!$ identical terms to
  $\nu! / (q^{\binom{\nu}{2}} t^\nu)$, which differs from $[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$
  for every $\nu \ge 2$ (`Papers.arxiv_2311_12634.mutlquniform2_perm_sum_ne`), even though the
  claimed density in Eq. (71) integrates to $1$ over the grid-closed
  $q$-ordered simplex
  (`Papers.arxiv_2311_12634.nestedOrderJacksonIntegral_qUniformJointOrderClosedQDensity`).
-/

public section

namespace Papers.arxiv_2311_12634

open QCalculus

/-! ### Auxiliary $q$-product expansions and $q$-derivative identities -/

section QProductHelpers

lemma prod_fin_one_sub_div_qInv (q t y : ℝ) (m : ℕ) :
    (∏ i : Fin m, (1 - y / (q ^ (i : ℕ) * t))) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (q ^ (j.choose 2))⁻¹ * QAnalogue.qBinom q⁻¹ m j * (y / t) ^ j := by
  rw [Finset.prod_fin_eq_prod_range, ← prod_one_sub_mul_inv_pow_qInv q (y / t) m]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_range.mp hi, ↓reduceDIte]
  ring

lemma prod_fin_one_sub_div {q : ℝ} (hq : q ≠ 0) (t y : ℝ) (m : ℕ) :
    (∏ i : Fin m, (1 - y / (q ^ (i : ℕ) * t))) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (m - j)))⁻¹ *
          QAnalogue.qBinom q m j * (y / t) ^ j := by
  rw [Finset.prod_fin_eq_prod_range, ← prod_one_sub_mul_inv_pow hq (y / t) m]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_range.mp hi, ↓reduceDIte]
  ring

lemma prod_fin_one_sub_div_shift {q : ℝ} (hq : q ≠ 0) (z y : ℝ) (m : ℕ) :
    (∏ i : Fin m, (1 - y / (q ^ ((i : ℕ) + 1) * z))) =
      ∑ j ∈ Finset.range (m + 1),
        (-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (m - j)))⁻¹ * QAnalogue.qBinom q m j *
          (y / (q * z)) ^ j := by
  have hprod : (∏ i : Fin m, (1 - y / (q ^ ((i : ℕ) + 1) * z))) =
      ∏ i : Fin m, (1 - y / (q ^ (i : ℕ) * (q * z))) :=
    Finset.prod_congr rfl fun i _ ↦ by rw [pow_succ']; ring
  rw [hprod, prod_fin_one_sub_div hq (q * z) y m]

lemma qBinom_succ_mul_qInt_succ {q : ℝ} (hq0 : 0 < q) {m r : ℕ} (hrm : r < m) :
    QAnalogue.qBinom q m (r + 1) * QAnalogue.qInt q (r + 1) =
      QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) r := by
  have hm1 : 1 ≤ m := by omega
  have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show r + 1 ≤ m by omega)
  have h2 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show r ≤ m - 1 by omega)
  have hsub : m - (r + 1) = m - 1 - r := by omega
  have hfm : QAnalogue.qFactorial q m = QAnalogue.qInt q m * QAnalogue.qFactorial q (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
    congr 2; omega
  have hfr : QAnalogue.qFactorial q (r + 1) =
      QAnalogue.qInt q (r + 1) * QAnalogue.qFactorial q r := by
    rw [QAnalogue.qFactorial_succ, mul_comm]
  have hne_r : QAnalogue.qFactorial q r ≠ 0 := (qFactorial_pos hq0.le r).ne'
  have hne_mr : QAnalogue.qFactorial q (m - 1 - r) ≠ 0 := (qFactorial_pos hq0.le (m - 1 - r)).ne'
  rw [hsub] at h1
  have hmul : QAnalogue.qBinom q m (r + 1) * QAnalogue.qInt q (r + 1) *
      (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (m - 1 - r)) =
      QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) r *
        (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (m - 1 - r)) := by
    calc
      QAnalogue.qBinom q m (r + 1) * QAnalogue.qInt q (r + 1) *
          (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (m - 1 - r))
        = QAnalogue.qBinom q m (r + 1) *
            ((QAnalogue.qInt q (r + 1) * QAnalogue.qFactorial q r) *
              QAnalogue.qFactorial q (m - 1 - r)) := by ring
      _ = QAnalogue.qFactorial q m := by rw [← hfr, ← mul_assoc, h1]
      _ = QAnalogue.qInt q m *
            (QAnalogue.qBinom q (m - 1) r *
              (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (m - 1 - r))) := by
          rw [← mul_assoc (QAnalogue.qBinom q (m - 1) r), h2, ← hfm]
      _ = QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) r *
            (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (m - 1 - r)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hne_r hne_mr) hmul

lemma qBinom_mul_qInt_sub {q : ℝ} (hq0 : 0 < q) {m j : ℕ} (hjm : j < m) :
    QAnalogue.qBinom q m j * QAnalogue.qInt q (m - j) =
      QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) j := by
  have hm1 : 1 ≤ m := by omega
  have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show j ≤ m by omega)
  have h2 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show j ≤ m - 1 by omega)
  have hfm : QAnalogue.qFactorial q m = QAnalogue.qInt q m * QAnalogue.qFactorial q (m - 1) := by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
    congr 2; omega
  have hfmj : QAnalogue.qFactorial q (m - j) =
      QAnalogue.qInt q (m - j) * QAnalogue.qFactorial q (m - 1 - j) := by
    conv_lhs => rw [show m - j = (m - 1 - j) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
    congr 2; omega
  have hne_j : QAnalogue.qFactorial q j ≠ 0 := (qFactorial_pos hq0.le j).ne'
  have hne_mj : QAnalogue.qFactorial q (m - 1 - j) ≠ 0 := (qFactorial_pos hq0.le (m - 1 - j)).ne'
  have hmul : QAnalogue.qBinom q m j * QAnalogue.qInt q (m - j) *
      (QAnalogue.qFactorial q j * QAnalogue.qFactorial q (m - 1 - j)) =
      QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) j *
        (QAnalogue.qFactorial q j * QAnalogue.qFactorial q (m - 1 - j)) := by
    calc
      QAnalogue.qBinom q m j * QAnalogue.qInt q (m - j) *
          (QAnalogue.qFactorial q j * QAnalogue.qFactorial q (m - 1 - j))
        = QAnalogue.qBinom q m j *
            (QAnalogue.qFactorial q j *
              (QAnalogue.qInt q (m - j) * QAnalogue.qFactorial q (m - 1 - j))) := by ring
      _ = QAnalogue.qFactorial q m := by rw [← hfmj, ← mul_assoc, h1]
      _ = QAnalogue.qInt q m *
            (QAnalogue.qBinom q (m - 1) j *
              (QAnalogue.qFactorial q j * QAnalogue.qFactorial q (m - 1 - j))) := by
          rw [← mul_assoc (QAnalogue.qBinom q (m - 1) j), h2, ← hfm]
      _ = QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) j *
            (QAnalogue.qFactorial q j * QAnalogue.qFactorial q (m - 1 - j)) := by ring
  exact mul_right_cancel₀ (mul_ne_zero hne_j hne_mj) hmul

lemma qBinom_mul_qInt_eq_div {q : ℝ} (hq0 : 0 < q) {ν r : ℕ} (hr1 : 1 ≤ r) (hrν : r ≤ ν) :
    QAnalogue.qBinom q ν r * QAnalogue.qInt q r =
      QAnalogue.qFactorial q ν /
        (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r)) := by
  have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hrν
  have hfr : QAnalogue.qFactorial q r =
      QAnalogue.qInt q r * QAnalogue.qFactorial q (r - 1) := by
    conv_lhs => rw [show r = (r - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
    congr 2; omega
  have hne1 : QAnalogue.qFactorial q (r - 1) ≠ 0 := (qFactorial_pos hq0.le (r - 1)).ne'
  have hne2 : QAnalogue.qFactorial q (ν - r) ≠ 0 := (qFactorial_pos hq0.le (ν - r)).ne'
  rw [eq_div_iff (mul_ne_zero hne1 hne2)]
  calc
    QAnalogue.qBinom q ν r * QAnalogue.qInt q r *
        (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r))
      = QAnalogue.qBinom q ν r *
          ((QAnalogue.qInt q r * QAnalogue.qFactorial q (r - 1)) *
            QAnalogue.qFactorial q (ν - r)) := by ring
    _ = QAnalogue.qFactorial q ν := by rw [← hfr, ← mul_assoc, h1]

lemma qBinom_mul_qInt_sub_eq_div {q : ℝ} (hq0 : 0 < q) {ν r : ℕ} (hrν : r < ν) :
    QAnalogue.qBinom q ν r * QAnalogue.qInt q (ν - r) =
      QAnalogue.qFactorial q ν /
        (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (ν - r - 1)) := by
  have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show r ≤ ν by omega)
  have hfnr : QAnalogue.qFactorial q (ν - r) =
      QAnalogue.qInt q (ν - r) * QAnalogue.qFactorial q (ν - r - 1) := by
    conv_lhs => rw [show ν - r = (ν - r - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
    congr 2; omega
  have hne1 : QAnalogue.qFactorial q r ≠ 0 := (qFactorial_pos hq0.le r).ne'
  have hne2 : QAnalogue.qFactorial q (ν - r - 1) ≠ 0 := (qFactorial_pos hq0.le (ν - r - 1)).ne'
  rw [eq_div_iff (mul_ne_zero hne1 hne2)]
  calc
    QAnalogue.qBinom q ν r * QAnalogue.qInt q (ν - r) *
        (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (ν - r - 1))
      = QAnalogue.qBinom q ν r *
          (QAnalogue.qFactorial q r *
            (QAnalogue.qInt q (ν - r) * QAnalogue.qFactorial q (ν - r - 1))) := by ring
    _ = QAnalogue.qFactorial q ν := by rw [← hfnr, ← mul_assoc, h1]


private lemma qDeriv_const_mul_pow {𝕜 : Type*} [NontriviallyNormedField 𝕜] (q c : 𝕜) (n : ℕ)
    (x : 𝕜) :
    qDeriv q (fun y ↦ c * y ^ n) x = c * qDeriv q (fun y ↦ y ^ n) x := by
  by_cases hx : x = 0
  · subst hx
    simp only [qDeriv_zero]
    exact deriv_const_mul c (differentiableAt_pow n)
  · exact QCalculus.qDeriv_const_mul q c (fun y ↦ y ^ n) hx

lemma qDeriv_prod_one_sub_div {q t y : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ht : t ≠ 0)
    (hy : y ≠ 0) {m : ℕ} (hm : 1 ≤ m) :
    qDeriv q (fun u ↦ ∏ i : Fin m, (1 - u / (q ^ (i : ℕ) * t))) y =
      -(QAnalogue.qInt q m / (q ^ (m - 1) * t)) *
        ∏ i : Fin (m - 1), (1 - y / (q ^ (i : ℕ) * t)) := by
  have hfun : (fun u ↦ ∏ i : Fin m, (1 - u / (q ^ (i : ℕ) * t))) =
      fun u ↦ ∑ j ∈ Finset.range (m + 1),
        ((-1 : ℝ) ^ j * (q ^ (j.choose 2))⁻¹ * QAnalogue.qBinom q⁻¹ m j / t ^ j) * u ^ j := by
    ext u
    rw [prod_fin_one_sub_div_qInv q t u m]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [div_pow]; ring
  rw [hfun, QCalculus.qDeriv_fun_sum _ q _ hy]
  simp_rw [QCalculus.qDeriv_const_mul q _ _ hy]
  rw [Finset.sum_range_succ',
    prod_fin_one_sub_div_qInv q t y (m - 1), Finset.mul_sum]
  simp only [pow_zero, qDeriv_const, mul_zero, add_zero]
  refine Finset.sum_congr (by congr 1; omega) fun r hr ↦ ?_
  have hrm : r < m := by have := Finset.mem_range.mp hr; omega
  rw [qDeriv_pow hq1 (r + 1) y, Nat.add_sub_cancel,
    qBinom_inv hq0.ne' (show r + 1 ≤ m by omega), qBinom_inv hq0.ne' (show r ≤ m - 1 by omega)]
  have hch : (r + 1).choose 2 = r.choose 2 + r := by
    rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
  have hexp : (r + 1) * (m - (r + 1)) + r = (m - 1) + r * (m - 1 - r) := by
    zify [show r + 1 ≤ m by omega, show r ≤ m - 1 by omega, hm]
    ring
  have hpow_rel : q ^ ((r + 1) * (m - (r + 1))) * q ^ r =
      q ^ (m - 1) * q ^ (r * (m - 1 - r)) := by
    rw [← pow_add, ← pow_add, hexp]
  have habs := qBinom_succ_mul_qInt_succ hq0 hrm
  rw [hch, pow_add, pow_add, pow_succ t r, div_pow, pow_one (-1 : ℝ)]
  have hqr_ne : q ^ (r.choose 2) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hqmr_ne : q ^ (r * (m - 1 - r)) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hqm1r_ne : q ^ ((r + 1) * (m - (r + 1))) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hqm1_ne : q ^ (m - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
  have htr_ne : t ^ r ≠ 0 := pow_ne_zero _ ht
  calc
    (-1 : ℝ) ^ r * -1 * (q ^ r.choose 2 * q ^ r)⁻¹ *
        ((q ^ ((r + 1) * (m - (r + 1))))⁻¹ * QAnalogue.qBinom q m (r + 1)) / (t ^ r * t) *
        (QAnalogue.qInt q (r + 1) * y ^ r)
      = -((QAnalogue.qBinom q m (r + 1) * QAnalogue.qInt q (r + 1)) * (-1 : ℝ) ^ r *
          (q ^ r.choose 2)⁻¹ * (y ^ r / t ^ r) /
          (t * (q ^ ((r + 1) * (m - (r + 1))) * q ^ r))) := by
        field_simp [hqr_ne, hqm1r_ne, htr_ne, ht, pow_ne_zero r hq0.ne']
    _ = -((QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) r) * (-1 : ℝ) ^ r *
          (q ^ r.choose 2)⁻¹ * (y ^ r / t ^ r) /
          (t * (q ^ (m - 1) * q ^ (r * (m - 1 - r))))) := by
        rw [habs, hpow_rel]
    _ = -(QAnalogue.qInt q m / (q ^ (m - 1) * t)) *
          ((-1 : ℝ) ^ r * (q ^ r.choose 2)⁻¹ *
            ((q ^ (r * (m - 1 - r)))⁻¹ * QAnalogue.qBinom q (m - 1) r) * (y ^ r / t ^ r)) := by
        field_simp [hqr_ne, hqm1_ne, hqmr_ne, htr_ne, ht]

lemma qDeriv_pow_mul_prod_one_sub_div {q y z : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (hz : z ≠ 0)
    {m : ℕ} (hm : 1 ≤ m) :
    qDeriv q (fun u ↦ u ^ m * ∏ i : Fin m, (1 - y / (q ^ (i : ℕ) * u))) z =
      QAnalogue.qInt q m * z ^ (m - 1) *
        ∏ i : Fin (m - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z)) := by
  let g : ℝ → ℝ := fun u ↦ ∑ j ∈ Finset.range (m + 1),
    ((-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (m - j)))⁻¹ * QAnalogue.qBinom q m j * y ^ j) *
      u ^ (m - j)
  have hval : ∀ u : ℝ, u ≠ 0 →
      u ^ m * (∏ i : Fin m, (1 - y / (q ^ (i : ℕ) * u))) = g u := fun u hu ↦ by
    dsimp only [g]
    rw [prod_fin_one_sub_div hq0.ne' u y m, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [div_pow, show u ^ m = u ^ j * u ^ (m - j) by rw [← pow_add, Nat.add_sub_of_le hjm]]
    field_simp [pow_ne_zero j hu]
  have hcongr :
      qDeriv q (fun u ↦ u ^ m * ∏ i : Fin m, (1 - y / (q ^ (i : ℕ) * u))) z =
        qDeriv q g z := by
    simp only [qDeriv_of_ne_zero hz, hval z hz, hval (q * z) (mul_ne_zero hq0.ne' hz)]
  rw [hcongr]
  dsimp only [g]
  rw [QCalculus.qDeriv_fun_sum _ q _ hz]
  simp_rw [QCalculus.qDeriv_const_mul q _ _ hz]
  rw [Finset.sum_range_succ, Nat.sub_self,
    prod_fin_one_sub_div_shift hq0.ne' z y (m - 1), Finset.mul_sum]
  simp only [pow_zero, qDeriv_const, mul_zero, add_zero]
  refine Finset.sum_congr (by congr 1; omega) fun j hj ↦ ?_
  have hjm : j < m := by have := Finset.mem_range.mp hj; omega
  rw [qDeriv_pow hq1 (m - j) z]
  have hexp : j.choose 2 + j * (m - j) = (j.choose 2 + j * (m - 1 - j)) + j := by
    zify [show j ≤ m by omega, show j ≤ m - 1 by omega, hm]
    ring
  have habs := qBinom_mul_qInt_sub hq0 hjm
  rw [hexp, pow_add, div_pow, mul_pow, show m - j - 1 = m - 1 - j by omega]
  have hq1_ne : q ^ (j.choose 2 + j * (m - 1 - j)) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hqj_ne : q ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
  have hzj_ne : z ^ j ≠ 0 := pow_ne_zero _ hz
  have hzm_eq : z ^ (m - 1) = z ^ j * z ^ (m - 1 - j) := by
    rw [← pow_add, Nat.add_sub_of_le (show j ≤ m - 1 by omega)]
  rw [hzm_eq]
  calc
    (-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (m - 1 - j)) * q ^ j)⁻¹ *
        QAnalogue.qBinom q m j * y ^ j * (QAnalogue.qInt q (m - j) * z ^ (m - 1 - j))
      = (QAnalogue.qBinom q m j * QAnalogue.qInt q (m - j)) * (-1 : ℝ) ^ j *
          (q ^ (j.choose 2 + j * (m - 1 - j)))⁻¹ * y ^ j * z ^ (m - 1 - j) / q ^ j := by
        field_simp [hq1_ne, hqj_ne]
    _ = (QAnalogue.qInt q m * QAnalogue.qBinom q (m - 1) j) * (-1 : ℝ) ^ j *
          (q ^ (j.choose 2 + j * (m - 1 - j)))⁻¹ * y ^ j * z ^ (m - 1 - j) / q ^ j := by
        rw [habs]
    _ = QAnalogue.qInt q m * (z ^ j * z ^ (m - 1 - j)) *
          ((-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (m - 1 - j)))⁻¹ *
            QAnalogue.qBinom q (m - 1) j * (y ^ j / (q ^ j * z ^ j))) := by
        field_simp [hq1_ne, hqj_ne, hzj_ne]

end QProductHelpers

/-! ### Univariate $q$-order statistic distributions -/

section UnivariateQUniformOrder

/-- $q$-distribution function of the maximum $q$-order statistic $Y_{(\nu)}$ for $q$-uniform
marginals on $[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (41)). -/
@[expose, nolint defsWithUnderscore] noncomputable def qUniformMaxCDF (t : ℝ) (ν : ℕ) (y : ℝ) : ℝ :=
  y ^ ν / t ^ ν

/-- Unfolding lemma for `qUniformMaxCDF`. -/
theorem qUniformMaxCDF_def (t : ℝ) (ν : ℕ) (y : ℝ) :
    qUniformMaxCDF t ν y = y ^ ν / t ^ ν :=
  rfl

/-- $q$-density function of the maximum $q$-order statistic $Y_{(\nu)}$ for $q$-uniform marginals
on $[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (42)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformMaxQDensity (q t : ℝ) (ν : ℕ) (y : ℝ) : ℝ :=
  QAnalogue.qInt q ν * (y ^ (ν - 1) / t ^ ν)

/-- Derivation of `qUniformMaxCDF` from the product $\prod_{i=0}^{\nu-1} F_{Y_i}(q^i y)$
(`Vamvakari.tex` line 594). -/
theorem prod_qUniform_scaled_eq_qUniformMaxCDF {q : ℝ} (hq : q ≠ 0) (t : ℝ) (ν : ℕ) (y : ℝ) :
    (∏ i : Fin ν, (q ^ (i : ℕ) * y) / (q ^ (i : ℕ) * t)) = qUniformMaxCDF t ν y := by
  have hfac : ∀ i : Fin ν, (q ^ (i : ℕ) * y) / (q ^ (i : ℕ) * t) = y / t := fun i ↦
    mul_div_mul_left y t (pow_ne_zero (i : ℕ) hq)
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin, div_pow, qUniformMaxCDF]

/-- $q$-derivative verification $d_q F_{Y_{(\nu)}}(y) = f_{Y_{(\nu)}}(y)$. -/
theorem qDeriv_qUniformMaxCDF {q t y : ℝ} (hq : q ≠ 1) (ν : ℕ) :
    qDeriv q (qUniformMaxCDF t ν) y = qUniformMaxQDensity q t ν y := by
  have hfun : qUniformMaxCDF t ν = fun u ↦ (t ^ ν)⁻¹ * u ^ ν := by
    ext u; simp [qUniformMaxCDF, div_eq_mul_inv, mul_comm]
  rw [hfun, qDeriv_const_mul_pow, qDeriv_pow hq ν y, qUniformMaxQDensity]
  ring

/-- Total $q$-integral $\int_0^t f_{Y_{(\nu)}}(y)\,d_q y = 1$ (`Vamvakari.tex` line 605). -/
theorem jacksonIntegral_qUniformMaxQDensity {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : t ≠ 0)
    {ν : ℕ} (hν : 1 ≤ ν) :
    jacksonIntegral q (qUniformMaxQDensity q t ν) t = 1 := by
  have hfun : qUniformMaxQDensity q t ν = fun y ↦ (QAnalogue.qInt q ν / t ^ ν) * y ^ (ν - 1) := by
    ext y; simp [qUniformMaxQDensity]; ring
  rw [hfun, jacksonIntegral_const_mul, jacksonIntegral_pow hq0 hq1,
    Nat.sub_add_cancel hν]
  have hqint_ne : QAnalogue.qInt q ν ≠ 0 := (qInt_pos hq0.le hν).ne'
  field_simp [pow_ne_zero ν ht, hqint_ne]

/-- $q$-distribution function of the minimum $q$-order statistic $Y_{(1)}$ for $q$-uniform
marginals on $[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (43)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformMinCDF (q t : ℝ) (ν : ℕ) (y : ℝ) : ℝ :=
  1 - ∏ i : Fin ν, (1 - y / (q ^ (i : ℕ) * t))

theorem qUniformMinCDF_def (q t : ℝ) (ν : ℕ) (y : ℝ) :
    qUniformMinCDF q t ν y = 1 - ∏ i : Fin ν, (1 - y / (q ^ (i : ℕ) * t)) := rfl

/-- $q$-density function of the minimum $q$-order statistic $Y_{(1)}$ for $q$-uniform marginals
on $[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (44)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformMinQDensity (q t : ℝ) (ν : ℕ) (y : ℝ) : ℝ :=
  (QAnalogue.qInt q ν / (q ^ (ν - 1) * t)) * ∏ i : Fin (ν - 1), (1 - y / (q ^ (i : ℕ) * t))

theorem qUniformMinQDensity_def (q t : ℝ) (ν : ℕ) (y : ℝ) :
    qUniformMinQDensity q t ν y =
      (QAnalogue.qInt q ν / (q ^ (ν - 1) * t)) * ∏ i : Fin (ν - 1), (1 - y / (q ^ (i : ℕ) * t)) :=
  rfl

/-- $q$-derivative verification $d_q F_{Y_{(1)}}(y) = f_{Y_{(1)}}(y)$. -/
theorem qDeriv_qUniformMinCDF {q t y : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ht : t ≠ 0)
    (hy : y ≠ 0) {ν : ℕ} (hν : 1 ≤ ν) :
    qDeriv q (qUniformMinCDF q t ν) y = qUniformMinQDensity q t ν y := by
  rw [qDeriv_of_ne_zero hy]
  have hprod := qDeriv_prod_one_sub_div hq0 hq1 ht hy (m := ν) hν
  rw [qDeriv_of_ne_zero hy] at hprod
  simp only [qUniformMinCDF, qUniformMinQDensity]
  calc
    (1 - ∏ i : Fin ν, (1 - y / (q ^ (i : ℕ) * t)) -
        (1 - ∏ i : Fin ν, (1 - q * y / (q ^ (i : ℕ) * t)))) / ((1 - q) * y)
      = -(((∏ i : Fin ν, (1 - y / (q ^ (i : ℕ) * t))) -
          ∏ i : Fin ν, (1 - q * y / (q ^ (i : ℕ) * t))) / ((1 - q) * y)) := by ring
    _ = -(-(QAnalogue.qInt q ν / (q ^ (ν - 1) * t)) *
          ∏ i : Fin (ν - 1), (1 - y / (q ^ (i : ℕ) * t))) := by rw [hprod]
    _ = _ := by ring

/-- Total $q$-integral $\int_0^t f_{Y_{(1)}}(y)\,d_q y = 1$. -/
theorem jacksonIntegral_qUniformMinQDensity {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : t ≠ 0)
    {ν : ℕ} (hν : 1 ≤ ν) :
    jacksonIntegral q (qUniformMinQDensity q t ν) t = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j ↦
      (QAnalogue.qInt q ν / (q ^ (ν - 1) * t)) *
        ((-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (ν - 1 - j)))⁻¹ *
          QAnalogue.qBinom q (ν - 1) j / t ^ j) := ⟨_, rfl⟩
  have hfun : qUniformMinQDensity q t ν =
      fun y ↦ ∑ j ∈ Finset.range ((ν - 1) + 1), a j * y ^ j := by
    ext y
    rw [qUniformMinQDensity, prod_fin_one_sub_div hq0.ne' t y (ν - 1), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha]; dsimp only; rw [div_pow]; ring
  have hlin := jacksonIntegral_finset_sum (Finset.range ((ν - 1) + 1)) q
    (fun j u ↦ a j * u ^ j) t fun j _ ↦
      ((summable_pow_mul_pow hq0 hq1 j t).mul_left (a j)).congr fun n ↦ by ring
  rw [hfun, hlin]
  simp_rw [jacksonIntegral_const_mul, jacksonIntegral_pow hq0 hq1]
  have hsum : (∑ k ∈ Finset.range ((ν - 1) + 1),
      a k * (t ^ (k + 1) / QAnalogue.qInt q (k + 1))) =
      QAnalogue.qInt q ν *
        ∑ k ∈ Finset.range ((ν - 1) + 1),
          (-1 : ℝ) ^ k * QAnalogue.qBinom q (ν - 1) k *
            q ^ (((k + 1).choose 2 : ℤ) - ((ν - 1 : ℕ) : ℤ) * ((1 : ℤ) + k)) *
            (QAnalogue.qInt q 1 / QAnalogue.qInt q (1 + k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ ν - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hch2 : 2 * j.choose 2 = j * (j - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
    have hnat : (j + 1).choose 2 + (j.choose 2 + j * (ν - 1 - j) + (ν - 1)) =
        (ν - 1) * (1 + j) := by
      have h1 : (j + 1).choose 2 + j.choose 2 = j * j := by
        rcases j with _ | j
        · simp
        · simp only [Nat.add_sub_cancel] at hch2
          have hstep : (j + 1 + 1).choose 2 = (j + 1).choose 2 + (j + 1) := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          linarith
      have h2 : j * j + j * (ν - 1 - j) = j * (ν - 1) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hjle]
      linarith
    have hexp : (((j + 1).choose 2 : ℤ) - ((ν - 1 : ℕ) : ℤ) * ((1 : ℤ) + j)) =
        -((j.choose 2 + j * (ν - 1 - j) + (ν - 1) : ℕ) : ℤ) := by
      zify at hnat
      push_cast at hnat ⊢
      linarith
    have hq1_one : QAnalogue.qInt q 1 = 1 := by simp
    rw [ha]; dsimp only
    rw [hexp, zpow_neg, zpow_natCast, pow_add, pow_add, pow_one, add_comm 1 j, hq1_one]
    have hq1_ne : q ^ j.choose 2 ≠ 0 := pow_ne_zero _ hq0.ne'
    have hq2_ne : q ^ (j * (ν - 1 - j)) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hq3_ne : q ^ (ν - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
    have htj_ne : t ^ j ≠ 0 := pow_ne_zero _ ht
    field_simp [hq1_ne, hq2_ne, hq3_ne, htj_ne, ht]
    ring
  have hiden := sum_neg_one_pow_qBinom_div_qInt hq0 hq1.ne (ν - 1) zero_lt_one
  simp only [Nat.cast_one] at hiden
  have hqbin_self : QAnalogue.qBinom q ν (ν - 1) = QAnalogue.qInt q ν := by
    have hb := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show ν - 1 ≤ ν by omega)
    rw [show ν - (ν - 1) = 1 by omega] at hb
    have hf1 : QAnalogue.qFactorial q 1 = 1 := by simp
    have hfn : QAnalogue.qFactorial q ν = QAnalogue.qInt q ν * QAnalogue.qFactorial q (ν - 1) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
      congr 2; omega
    rw [hf1, mul_one, hfn] at hb
    exact mul_right_cancel₀ (qFactorial_pos hq0.le (ν - 1)).ne' hb
  rw [hsum, hiden, show 1 + (ν - 1) = ν by omega, hqbin_self,
    mul_inv_cancel₀ (qInt_pos hq0.le hν).ne']

/-- Off-grid sign behavior of `qUniformMinQDensity` (`Vamvakari.tex` Eq. (44)): for `ν ≥ 3`,
the polynomial formula can take negative values off the Fermat grid on `(q ^ (ν - 1) * t, t)`,
e.g. at `q = 1 / 2`, `t = 1`, `ν = 3`, and `y = 3 / 4`, while remaining nonnegative on every
Fermat grid point `t * q ^ m`. -/
theorem qUniformMinQDensity_three_four_neg :
    qUniformMinQDensity (1 / 2 : ℝ) 1 3 (3 / 4) < 0 := by
  rw [qUniformMinQDensity_def, Fin.prod_univ_two]
  have hq3 : QAnalogue.qInt (1 / 2 : ℝ) 3 = 7 / 4 := by
    simp [QAnalogue.qInt_succ, QAnalogue.qInt_zero]
    norm_num
  rw [hq3]
  norm_num

/-- $q$-distribution function of the $k$-th $q$-order statistic $Y_{(k)}$ for $q$-uniform
marginals on $[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (45)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformOrderCDF (q t : ℝ) (ν k : ℕ) (y : ℝ) : ℝ :=
  ∑ r ∈ Finset.Icc k ν,
    QAnalogue.qBinom q⁻¹ ν r * (y ^ r / t ^ r) * ∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t))

theorem qUniformOrderCDF_def (q t : ℝ) (ν k : ℕ) (y : ℝ) :
    qUniformOrderCDF q t ν k y =
      ∑ r ∈ Finset.Icc k ν,
        QAnalogue.qBinom q⁻¹ ν r * (y ^ r / t ^ r) *
          ∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t)) := rfl

/-- $q$-density function of the $k$-th $q$-order statistic $Y_{(k)}$ for $q$-uniform marginals on
$[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (46)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformOrderQDensity (q t : ℝ) (ν k : ℕ) (y : ℝ) : ℝ :=
  ((QAnalogue.qFactorial q ν * q ^ ((ν - k).choose 2)) /
      (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (ν - k) *
        q ^ (ν.choose 2 - k.choose 2))) *
    (y ^ (k - 1) / t ^ k) * ∏ i : Fin (ν - k), (1 - y / (q ^ (i : ℕ) * t))

/-- Simplified $q$-exponent form of `qUniformOrderQDensity` (`Vamvakari.tex` line 658). -/
theorem qUniformOrderQDensity_eq {q : ℝ} (hq : q ≠ 0) (t : ℝ) {ν k : ℕ} (hkν : k ≤ ν) (y : ℝ) :
    qUniformOrderQDensity q t ν k y =
      (q ^ (k * (ν - k)))⁻¹ *
        (QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (ν - k))) *
        (y ^ (k - 1) / t ^ k) * ∏ i : Fin (ν - k), (1 - y / (q ^ (i : ℕ) * t)) := by
  have hchoose : ν.choose 2 - k.choose 2 = (ν - k).choose 2 + k * (ν - k) := by
    have h2 : 2 * (ν.choose 2 - k.choose 2) = 2 * ((ν - k).choose 2 + k * (ν - k)) := by
      have c1 : 2 * ν.choose 2 = ν * (ν - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self ν).two_dvd
      have c2 : 2 * k.choose 2 = k * (k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self k).two_dvd
      have c3 : 2 * (ν - k).choose 2 = (ν - k) * (ν - k - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (ν - k)).two_dvd
      have hmul : ν * (ν - 1) - k * (k - 1) = (ν - k) * (ν - k - 1) + 2 * (k * (ν - k)) := by
        rcases eq_or_lt_of_le hkν with rfl | hlt
        · simp
        · have hle1 : k * (k - 1) ≤ ν * (ν - 1) :=
            Nat.mul_le_mul hkν (Nat.sub_le_sub_right hkν 1)
          zify [hle1, hkν, show 1 ≤ ν by omega, show 1 ≤ ν - k by omega]
          rcases k with _ | k
          · simp_all
          · simp_all; ring
      omega
    omega
  rw [qUniformOrderQDensity, hchoose, pow_add]
  have hq1_ne : q ^ ((ν - k).choose 2) ≠ 0 := pow_ne_zero _ hq
  have hq2_ne : q ^ (k * (ν - k)) ≠ 0 := pow_ne_zero _ hq
  field_simp [hq1_ne, hq2_ne]

/-- Subset-sum derivation of `qUniformOrderCDF` (`Vamvakari.tex` line 645). -/
theorem qUniformOrderCDF_eq_sum_powersetCard {q : ℝ} (hq : q ≠ 0) (t : ℝ) (ν k : ℕ) (y : ℝ) :
    qUniformOrderCDF q t ν k y =
      ∑ r ∈ Finset.Icc k ν,
        (∑ S ∈ Finset.powersetCard r (Finset.univ : Finset (Fin ν)),
          (q ^ ((∑ i ∈ S, (i : ℕ)) - r.choose 2))⁻¹ * (y ^ r / t ^ r)) *
          ∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t)) := by
  rw [qUniformOrderCDF]
  refine Finset.sum_congr rfl fun r hr ↦ ?_
  have hrν : r ≤ ν := (Finset.mem_Icc.mp hr).2
  rw [← Finset.sum_mul, sum_powersetCard_qBinom_inv hq hrν, qBinom_inv hq hrν]

/-- $q$-derivative verification $d_q F_{Y_{(k)}}(y) = f_{Y_{(k)}}(y)$. -/
theorem qDeriv_qUniformOrderCDF {q t y : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ht : t ≠ 0)
    (hy : y ≠ 0) {ν k : ℕ} (hk1 : 1 ≤ k) (hkν : k ≤ ν) :
    qDeriv q (qUniformOrderCDF q t ν k) y = qUniformOrderQDensity q t ν k y := by
  let T : ℕ → ℝ := fun r ↦
    if r ≤ ν then
      (q ^ (r * (ν - r)))⁻¹ *
        (QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r))) *
        (y ^ (r - 1) / t ^ r) * ∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t))
    else 0
  have hstep : ∀ r : ℕ, 1 ≤ r → r ≤ ν →
      qDeriv q (fun u ↦ QAnalogue.qBinom q⁻¹ ν r * (u ^ r / t ^ r) *
        ∏ i : Fin (ν - r), (1 - u / (q ^ (i : ℕ) * t))) y = T r - T (r + 1) := by
    intro r hr1 hrν
    have hfun : (fun u ↦ QAnalogue.qBinom q⁻¹ ν r * (u ^ r / t ^ r) *
        ∏ i : Fin (ν - r), (1 - u / (q ^ (i : ℕ) * t))) =
        fun u ↦ (QAnalogue.qBinom q⁻¹ ν r / t ^ r) *
          ((fun v ↦ v ^ r) u * (fun v ↦ ∏ i : Fin (ν - r), (1 - v / (q ^ (i : ℕ) * t))) u) := by
      ext u; ring
    rw [hfun, QCalculus.qDeriv_const_mul q _ _ hy,
      QCalculus.qDeriv_mul q (fun v ↦ v ^ r)
        (fun v ↦ ∏ i : Fin (ν - r), (1 - v / (q ^ (i : ℕ) * t))) hy,
      qDeriv_pow hq1 r y]
    have hbin_r : QAnalogue.qBinom q⁻¹ ν r * QAnalogue.qInt q r =
        (q ^ (r * (ν - r)))⁻¹ *
          (QAnalogue.qFactorial q ν /
            (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r))) := by
      rw [qBinom_inv hq0.ne' hrν, mul_assoc, qBinom_mul_qInt_eq_div hq0 hr1 hrν]
    have hTr : T r = (q ^ (r * (ν - r)))⁻¹ *
        (QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r))) *
        (y ^ (r - 1) / t ^ r) * ∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t)) := by
      simp only [T, hrν, ↓reduceIte]
    by_cases hr_eq : r = ν
    · subst hr_eq
      have hTsucc : T (r + 1) = 0 := by simp [T]
      have hprod0 : (fun v : ℝ ↦ ∏ i : Fin (r - r), (1 - v / (q ^ (i : ℕ) * t))) =
          fun _ ↦ (1 : ℝ) := by
        ext v; simp
      have hempty : (∏ i : Fin (r - r), (1 - y / (q ^ (i : ℕ) * t))) = 1 := by simp
      rw [hTr, hTsucc, sub_zero, hprod0, qDeriv_const, mul_zero, add_zero, hempty, mul_one, mul_one]
      simp only [Nat.sub_self, mul_zero, pow_zero, inv_one, one_mul] at hbin_r ⊢
      have htr_ne : t ^ r ≠ 0 := pow_ne_zero _ ht
      calc
        QAnalogue.qBinom q⁻¹ r r / t ^ r * (QAnalogue.qInt q r * y ^ (r - 1))
          = (QAnalogue.qBinom q⁻¹ r r * QAnalogue.qInt q r) * (y ^ (r - 1) / t ^ r) := by
            field_simp [htr_ne]
        _ = QAnalogue.qFactorial q r /
              (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q 0) *
              (y ^ (r - 1) / t ^ r) := by rw [hbin_r]
    · have hrlt : r < ν := Nat.lt_of_le_of_ne hrν hr_eq
      have hTsucc : T (r + 1) = (q ^ ((r + 1) * (ν - (r + 1))))⁻¹ *
          (QAnalogue.qFactorial q ν /
            (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (ν - (r + 1)))) *
          (y ^ r / t ^ (r + 1)) * ∏ i : Fin (ν - (r + 1)), (1 - y / (q ^ (i : ℕ) * t)) := by
        simp only [T, show r + 1 ≤ ν by omega, ↓reduceIte, Nat.add_sub_cancel]
      rw [hTr, hTsucc, qDeriv_prod_one_sub_div hq0 hq1 ht hy (show 1 ≤ ν - r by omega)]
      have hbin_nr : QAnalogue.qBinom q⁻¹ ν r * QAnalogue.qInt q (ν - r) =
          (q ^ (r * (ν - r)))⁻¹ *
            (QAnalogue.qFactorial q ν /
              (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (ν - r - 1))) := by
        rw [qBinom_inv hq0.ne' hrν, mul_assoc, qBinom_mul_qInt_sub_eq_div hq0 hrlt]
      have hsub_eq : ν - r - 1 = ν - (r + 1) := by omega
      have hexp : r * (ν - r) + (ν - r - 1) = (r + 1) * (ν - (r + 1)) + r := by
        rw [hsub_eq]
        zify [hrlt, show r + 1 ≤ ν by omega]
        ring
      have hpow_rel : q ^ (r * (ν - r)) * q ^ (ν - r - 1) =
          q ^ ((r + 1) * (ν - (r + 1))) * q ^ r := by
        rw [← pow_add, ← pow_add, hexp]
      rw [hsub_eq] at hbin_nr
      have htr_ne : t ^ r ≠ 0 := pow_ne_zero _ ht
      have hqr1_ne : q ^ (r * (ν - r)) ≠ 0 := pow_ne_zero _ hq0.ne'
      have hqr3_ne : q ^ ((r + 1) * (ν - (r + 1))) ≠ 0 := pow_ne_zero _ hq0.ne'
      have hqr_ne : q ^ r ≠ 0 := pow_ne_zero _ hq0.ne'
      rw [mul_pow, pow_succ t r, hsub_eq]
      have hterm1 : (QAnalogue.qBinom q⁻¹ ν r / t ^ r) *
          (QAnalogue.qInt q r * y ^ (r - 1) *
            ∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t))) =
          (q ^ (r * (ν - r)))⁻¹ *
            (QAnalogue.qFactorial q ν /
              (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r))) *
            (y ^ (r - 1) / t ^ r) * ∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t)) := by
        generalize (∏ i : Fin (ν - r), (1 - y / (q ^ (i : ℕ) * t))) = P1
        calc
          (QAnalogue.qBinom q⁻¹ ν r / t ^ r) *
              (QAnalogue.qInt q r * y ^ (r - 1) * P1)
            = (QAnalogue.qBinom q⁻¹ ν r * QAnalogue.qInt q r) *
                (y ^ (r - 1) / t ^ r) * P1 := by
              field_simp [htr_ne]
          _ = _ := by rw [hbin_r]
      have hterm2 : (QAnalogue.qBinom q⁻¹ ν r / t ^ r) *
          (q ^ r * y ^ r * (-(QAnalogue.qInt q (ν - r) / (q ^ (ν - (r + 1)) * t)) *
            ∏ i : Fin (ν - (r + 1)), (1 - y / (q ^ (i : ℕ) * t)))) =
          -((q ^ ((r + 1) * (ν - (r + 1))))⁻¹ *
            (QAnalogue.qFactorial q ν /
              (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (ν - (r + 1)))) *
            (y ^ r / (t ^ r * t)) * ∏ i : Fin (ν - (r + 1)), (1 - y / (q ^ (i : ℕ) * t))) := by
        rw [hsub_eq] at hpow_rel
        generalize (∏ i : Fin (ν - (r + 1)), (1 - y / (q ^ (i : ℕ) * t))) = P
        calc
          (QAnalogue.qBinom q⁻¹ ν r / t ^ r) *
              (q ^ r * y ^ r * (-(QAnalogue.qInt q (ν - r) / (q ^ (ν - (r + 1)) * t)) * P))
            = -((QAnalogue.qBinom q⁻¹ ν r * QAnalogue.qInt q (ν - r)) * q ^ r *
                (y ^ r / (t ^ r * t)) * P / q ^ (ν - (r + 1))) := by
              field_simp [htr_ne, ht, hqr3_ne, pow_ne_zero (ν - (r + 1)) hq0.ne']
          _ = -(((q ^ (r * (ν - r)))⁻¹ *
                (QAnalogue.qFactorial q ν /
                  (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (ν - (r + 1))))) * q ^ r *
                (y ^ r / (t ^ r * t)) * P / q ^ (ν - (r + 1))) := by rw [hbin_nr]
          _ = -((q ^ (r * (ν - r)) * q ^ (ν - (r + 1)))⁻¹ * q ^ r *
                (QAnalogue.qFactorial q ν /
                  (QAnalogue.qFactorial q r * QAnalogue.qFactorial q (ν - (r + 1)))) *
                (y ^ r / (t ^ r * t)) * P) := by
              rw [mul_inv]; ring
          _ = _ := by
              rw [hpow_rel]
              field_simp [hqr3_ne, hqr_ne]
      rw [mul_add, hterm1, hterm2, sub_eq_add_neg]
  have hcdf_eq : qUniformOrderCDF q t ν k = fun u ↦ ∑ r ∈ Finset.Icc k ν,
      QAnalogue.qBinom q⁻¹ ν r * (u ^ r / t ^ r) *
        ∏ i : Fin (ν - r), (1 - u / (q ^ (i : ℕ) * t)) := funext fun _ ↦ rfl
  rw [hcdf_eq, QCalculus.qDeriv_fun_sum _ q _ hy]
  have hbij : (∑ r ∈ Finset.Icc k ν, qDeriv q (fun u ↦ QAnalogue.qBinom q⁻¹ ν r * (u ^ r / t ^ r) *
      ∏ i : Fin (ν - r), (1 - u / (q ^ (i : ℕ) * t))) y) =
      ∑ m ∈ Finset.range (ν + 1 - k), (T (k + m) - T (k + (m + 1))) := by
    refine Finset.sum_bij (fun r hr ↦ r - k)
      (fun r hr ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hr; omega))
      (fun a ha b hb h ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun m hm ↦ ⟨k + m, Finset.mem_coe.mpr
        (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩),
        Nat.add_sub_cancel_left k m⟩)
      (fun r hr ↦ ?_)
    have hmem := Finset.mem_Icc.mp hr
    rw [hstep r (by omega) hmem.2, Nat.add_sub_of_le hmem.1,
      show k + (r - k + 1) = r + 1 by omega]
  rw [hbij, Finset.sum_range_sub' (fun m ↦ T (k + m)) (ν + 1 - k), add_zero,
    show k + (ν + 1 - k) = ν + 1 by omega]
  have hTnu1 : T (ν + 1) = 0 := by simp [T]
  have hTk : T k = qUniformOrderQDensity q t ν k y := by
    simp only [T, hkν, ↓reduceIte, qUniformOrderQDensity_eq hq0.ne' t hkν y]
  rw [hTnu1, sub_zero, hTk]

/-- Total $q$-integral $\int_0^t f_{Y_{(k)}}(y)\,d_q y = 1$. -/
theorem jacksonIntegral_qUniformOrderQDensity {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : t ≠ 0)
    {ν k : ℕ} (hk1 : 1 ≤ k) (hkν : k ≤ ν) :
    jacksonIntegral q (qUniformOrderQDensity q t ν k) t = 1 := by
  obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j ↦
      ((q ^ (k * (ν - k)))⁻¹ *
        (QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (ν - k)))) *
        ((-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (ν - k - j)))⁻¹ *
          QAnalogue.qBinom q (ν - k) j / t ^ (k + j)) := ⟨_, rfl⟩
  have hfun : qUniformOrderQDensity q t ν k =
      fun y ↦ ∑ j ∈ Finset.range ((ν - k) + 1), a j * y ^ (k - 1 + j) := by
    ext y
    rw [qUniformOrderQDensity_eq hq0.ne' t hkν y, prod_fin_one_sub_div hq0.ne' t y (ν - k),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [ha]; dsimp only; rw [div_pow, pow_add t k j, pow_add y (k - 1) j]; ring
  have hlin := jacksonIntegral_finset_sum (Finset.range ((ν - k) + 1)) q
    (fun j u ↦ a j * u ^ (k - 1 + j)) t fun j _ ↦
      ((summable_pow_mul_pow hq0 hq1 (k - 1 + j) t).mul_left (a j)).congr fun n ↦ by ring
  rw [hfun, hlin]
  simp_rw [jacksonIntegral_const_mul, jacksonIntegral_pow hq0 hq1]
  have hsum : (∑ m ∈ Finset.range ((ν - k) + 1),
      a m * (t ^ (k - 1 + m + 1) / QAnalogue.qInt q (k - 1 + m + 1))) =
      (QAnalogue.qFactorial q ν /
        (QAnalogue.qFactorial q k * QAnalogue.qFactorial q (ν - k))) *
        ∑ m ∈ Finset.range ((ν - k) + 1),
          (-1 : ℝ) ^ m * QAnalogue.qBinom q (ν - k) m *
            q ^ (((m + 1).choose 2 : ℤ) - ((ν - k : ℕ) : ℤ) * ((k : ℤ) + m)) *
            (QAnalogue.qInt q k / QAnalogue.qInt q (k + m)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ ν - k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hch2 : 2 * j.choose 2 = j * (j - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
    have hnat : (j + 1).choose 2 + (j.choose 2 + j * (ν - k - j) + k * (ν - k)) =
        (ν - k) * (k + j) := by
      have h1 : (j + 1).choose 2 + j.choose 2 = j * j := by
        rcases j with _ | j
        · simp
        · simp only [Nat.add_sub_cancel] at hch2
          have hstep : (j + 1 + 1).choose 2 = (j + 1).choose 2 + (j + 1) := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          linarith
      have h2 : j * j + j * (ν - k - j) = j * (ν - k) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hjle]
      calc
        (j + 1).choose 2 + (j.choose 2 + j * (ν - k - j) + k * (ν - k))
          = (j * j + j * (ν - k - j)) + k * (ν - k) := by linarith
        _ = j * (ν - k) + k * (ν - k) := by rw [h2]
        _ = (ν - k) * (k + j) := by ring
    have hexp : (((j + 1).choose 2 : ℤ) - ((ν - k : ℕ) : ℤ) * ((k : ℤ) + j)) =
        -((j.choose 2 + j * (ν - k - j) + k * (ν - k) : ℕ) : ℤ) := by
      zify at hnat
      push_cast at hnat ⊢
      linarith
    have hfk : QAnalogue.qFactorial q k =
        QAnalogue.qInt q k * QAnalogue.qFactorial q (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
      congr 2; omega
    rw [ha]; dsimp only
    rw [hexp, zpow_neg, zpow_natCast, pow_add, pow_add,
      show k - 1 + j + 1 = k + j by omega, hfk]
    have hq1_ne : q ^ j.choose 2 ≠ 0 := pow_ne_zero _ hq0.ne'
    have hq2_ne : q ^ (j * (ν - k - j)) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hq3_ne : q ^ (k * (ν - k)) ≠ 0 := pow_ne_zero _ hq0.ne'
    have htk_ne : t ^ (k + j) ≠ 0 := pow_ne_zero _ ht
    have hfk1_ne : QAnalogue.qFactorial q (k - 1) ≠ 0 := (qFactorial_pos hq0.le (k - 1)).ne'
    have hfnk_ne : QAnalogue.qFactorial q (ν - k) ≠ 0 := (qFactorial_pos hq0.le (ν - k)).ne'
    have hqik_ne : QAnalogue.qInt q k ≠ 0 := (qInt_pos hq0.le hk1).ne'
    field_simp [hq1_ne, hq2_ne, hq3_ne, htk_ne, hfk1_ne, hfnk_ne, hqik_ne]
    ring
  rw [hsum, sum_neg_one_pow_qBinom_div_qInt hq0 hq1.ne (ν - k) hk1,
    show k + (ν - k) = ν by omega]
  have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show ν - k ≤ ν by omega)
  rw [show ν - (ν - k) = k by omega] at hbin
  have hfk_ne : QAnalogue.qFactorial q k ≠ 0 := (qFactorial_pos hq0.le k).ne'
  have hfnk_ne : QAnalogue.qFactorial q (ν - k) ≠ 0 := (qFactorial_pos hq0.le (ν - k)).ne'
  have hbin_ne : QAnalogue.qBinom q ν (ν - k) ≠ 0 := by
    intro h0; rw [h0, zero_mul, zero_mul] at hbin; exact (qFactorial_pos hq0.le ν).ne' hbin.symm
  field_simp [hfk_ne, hfnk_ne, hbin_ne]
  rw [← hbin]; ring

end UnivariateQUniformOrder

/-! ### Joint $\nu$-variate $q$-order density -/

section JointOrderQUniform

/-- Joint $\nu$-variate $q$-density of $(Y_{(1)}, \ldots, Y_{(\nu)})$ on the open $q$-ordered
simplex `qorderedSet q t ν` (`Vamvakari.tex` Eq. (71)). -/
@[nolint defsWithUnderscore]
noncomputable def qUniformJointOrderQDensity (q t : ℝ) (ν : ℕ) (y : Fin ν → ℝ) : ℝ := by
  classical
  exact if y ∈ qorderedSet q t ν then
    QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν)
  else 0

/-- Joint $\nu$-variate $q$-density of $(Y_{(1)}, \ldots, Y_{(\nu)})$ on the grid-closed
$q$-ordered simplex `qorderedClosedSet q t ν` (`Vamvakari.tex` Eq. (71)
on the discrete Fermat support of Proposition 3.10). -/
@[nolint defsWithUnderscore]
noncomputable def qUniformJointOrderClosedQDensity (q t : ℝ) (ν : ℕ) (y : Fin ν → ℝ) : ℝ := by
  classical
  exact if y ∈ qorderedClosedSet q t ν then
    QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν)
  else 0

/-- Value of `qUniformJointOrderClosedQDensity` on `qorderedClosedSet q t ν`. -/
theorem qUniformJointOrderClosedQDensity_of_mem {q t : ℝ} {ν : ℕ} {y : Fin ν → ℝ}
    (hy : y ∈ qorderedClosedSet q t ν) :
    qUniformJointOrderClosedQDensity q t ν y =
      QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν) := by
  classical
  simp [qUniformJointOrderClosedQDensity, hy]

/-- Value of `qUniformJointOrderClosedQDensity` outside `qorderedClosedSet q t ν`. -/
theorem qUniformJointOrderClosedQDensity_of_notMem {q t : ℝ} {ν : ℕ} {y : Fin ν → ℝ}
    (hy : y ∉ qorderedClosedSet q t ν) :
    qUniformJointOrderClosedQDensity q t ν y = 0 := by
  classical
  simp [qUniformJointOrderClosedQDensity, hy]

/-- Nonnegativity of `qUniformJointOrderClosedQDensity` for `0 ≤ q` and `0 ≤ t`. -/
theorem qUniformJointOrderClosedQDensity_nonneg {q t : ℝ} (hq : 0 ≤ q) (ht : 0 ≤ t)
    (ν : ℕ) (y : Fin ν → ℝ) :
    0 ≤ qUniformJointOrderClosedQDensity q t ν y := by
  classical
  rw [qUniformJointOrderClosedQDensity]
  split_ifs
  · exact div_nonneg (qFactorial_pos hq ν).le (mul_nonneg (pow_nonneg hq _) (pow_nonneg ht _))
  · exact le_rfl

/-- Nested Jackson $q$-integral over the $q$-ordered simplex
$0 < y_0 \le q y_1 \le \cdots \le q y_{\nu-1} < y_{\nu-1} \le t$:
$\int_0^t \int_0^{q y_{\nu-1}} \cdots \int_0^{q y_1} f(y_0, \ldots, y_{\nu-1})\,d_q y_0 \cdots
d_q y_{\nu-1}$ (`Vamvakari.tex` Eq. (75)). -/
@[nolint defsWithUnderscore] noncomputable def nestedOrderJacksonIntegral (q : ℝ) :
    (ν : ℕ) → ((Fin ν → ℝ) → ℝ) → ℝ → ℝ
  | 0, f, _ => f Fin.elim0
  | ν + 1, f, t =>
      jacksonIntegral q
        (fun x ↦ nestedOrderJacksonIntegral q ν (fun y ↦ f (Fin.snoc y x)) (q * x)) t

private lemma nestedOrderJacksonIntegral_zero (q : ℝ) (ν : ℕ) (t : ℝ) :
    nestedOrderJacksonIntegral q ν (fun _ ↦ 0) t = 0 := by
  induction ν generalizing t with
  | zero => rfl
  | succ ν ih =>
    simp [nestedOrderJacksonIntegral, ih, jacksonIntegral_def]

private lemma snoc_mem_qorderedClosedSet_iff {q t x : ℝ} (hq1 : q < 1)
    (hx0 : 0 < x) (hxt : x ≤ t) {ν : ℕ} (y : Fin ν → ℝ) :
    Fin.snoc y x ∈ qorderedClosedSet q t (ν + 1) ↔ y ∈ qorderedClosedSet q (q * x) ν := by
  simp only [qorderedClosedSet_def]
  constructor
  · rintro ⟨hb, hstep⟩
    have hupper : ∀ d : ℕ, ∀ i : Fin ν, ν - 1 - i.1 = d → y i ≤ q * x := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hst := hstep (Fin.castSucc i) (by simp)
        have hidx : (⟨(Fin.castSucc i).1 + 1, by simp⟩ : Fin (ν + 1)) = Fin.last ν :=
          Fin.ext (by simp; omega)
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_last] at hst
        exact hst
      | succ d ihd =>
        intro i hi
        have hlt : i.1 + 1 < ν := by omega
        have hst := hstep (Fin.castSucc i) (by simp)
        have hidx : (⟨(Fin.castSucc i).1 + 1, by simp⟩ : Fin (ν + 1)) =
            Fin.castSucc ⟨i.1 + 1, hlt⟩ := Fin.ext (by simp)
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc] at hst
        have hpos : 0 < y ⟨i.1 + 1, hlt⟩ := by
          have h0 := (hb (Fin.castSucc ⟨i.1 + 1, hlt⟩)).1
          simp only [Fin.snoc_castSucc] at h0
          exact h0
        have hnext := ihd ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
        exact hst.trans ((mul_lt_of_lt_one_left hpos hq1).le.trans hnext)
    refine ⟨fun i ↦ ⟨?_, hupper (ν - 1 - i.1) i rfl⟩, fun i hi ↦ ?_⟩
    · have h0 := (hb (Fin.castSucc i)).1
      simp only [Fin.snoc_castSucc] at h0
      exact h0
    · have hst := hstep (Fin.castSucc i) (by simp)
      have hidx : (⟨(Fin.castSucc i).1 + 1, by simp⟩ : Fin (ν + 1)) =
          Fin.castSucc ⟨i.1 + 1, hi⟩ := Fin.ext (by simp)
      rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc] at hst
      exact hst
  · rintro ⟨hb, hstep⟩
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using ⟨hx0, hxt⟩
      · simp only [Fin.snoc_castSucc]
        exact ⟨(hb i).1, (hb i).2.trans ((mul_lt_of_lt_one_left hx0 hq1).le.trans hxt)⟩
    · have hjne : j ≠ Fin.last ν := by intro h; subst h; simp at hj
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
      by_cases hlast : i.1 + 1 = ν
      · have hidx : (⟨(Fin.castSucc i).1 + 1, hj⟩ : Fin (ν + 1)) = Fin.last ν :=
          Fin.ext (by simp [hlast])
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_last]
        exact (hb i).2
      · have hlt : i.1 + 1 < ν := by omega
        have hidx : (⟨(Fin.castSucc i).1 + 1, hj⟩ : Fin (ν + 1)) =
            Fin.castSucc ⟨i.1 + 1, hlt⟩ := Fin.ext (by simp)
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep i hlt

private lemma snoc_mem_qorderedSet_iff {q t x : ℝ} (hq1 : q < 1)
    (hx0 : 0 < x) (hxt : x < t) {ν : ℕ} (y : Fin ν → ℝ) :
    Fin.snoc y x ∈ qorderedSet q t (ν + 1) ↔ y ∈ qorderedSet q (q * x) ν := by
  simp only [qorderedSet_def]
  constructor
  · rintro ⟨hb, hstep⟩
    have hupper : ∀ d : ℕ, ∀ i : Fin ν, ν - 1 - i.1 = d → y i < q * x := by
      intro d
      induction d with
      | zero =>
        intro i hi
        have hst := hstep (Fin.castSucc i) (by simp)
        have hidx : (⟨(Fin.castSucc i).1 + 1, by simp⟩ : Fin (ν + 1)) = Fin.last ν :=
          Fin.ext (by simp; omega)
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_last] at hst
        exact hst
      | succ d ihd =>
        intro i hi
        have hlt : i.1 + 1 < ν := by omega
        have hst := hstep (Fin.castSucc i) (by simp)
        have hidx : (⟨(Fin.castSucc i).1 + 1, by simp⟩ : Fin (ν + 1)) =
            Fin.castSucc ⟨i.1 + 1, hlt⟩ := Fin.ext (by simp)
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc] at hst
        have hpos : 0 < y ⟨i.1 + 1, hlt⟩ := by
          have h0 := (hb (Fin.castSucc ⟨i.1 + 1, hlt⟩)).1
          simp only [Fin.snoc_castSucc] at h0
          exact h0
        have hnext := ihd ⟨i.1 + 1, hlt⟩ (by dsimp; omega)
        exact hst.trans ((mul_lt_of_lt_one_left hpos hq1).trans hnext)
    refine ⟨fun i ↦ ⟨?_, hupper (ν - 1 - i.1) i rfl⟩, fun i hi ↦ ?_⟩
    · have h0 := (hb (Fin.castSucc i)).1
      simp only [Fin.snoc_castSucc] at h0
      exact h0
    · have hst := hstep (Fin.castSucc i) (by simp)
      have hidx : (⟨(Fin.castSucc i).1 + 1, by simp⟩ : Fin (ν + 1)) =
          Fin.castSucc ⟨i.1 + 1, hi⟩ := Fin.ext (by simp)
      rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc] at hst
      exact hst
  · rintro ⟨hb, hstep⟩
    refine ⟨fun j ↦ ?_, fun j hj ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i ↦ ?_) j
      · simpa using ⟨hx0, hxt⟩
      · simp only [Fin.snoc_castSucc]
        exact ⟨(hb i).1, (hb i).2.trans ((mul_lt_of_lt_one_left hx0 hq1).trans hxt)⟩
    · have hjne : j ≠ Fin.last ν := by intro h; subst h; simp at hj
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr hjne
      by_cases hlast : i.1 + 1 = ν
      · have hidx : (⟨(Fin.castSucc i).1 + 1, hj⟩ : Fin (ν + 1)) = Fin.last ν :=
          Fin.ext (by simp [hlast])
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_last]
        exact (hb i).2
      · have hlt : i.1 + 1 < ν := by omega
        have hidx : (⟨(Fin.castSucc i).1 + 1, hj⟩ : Fin (ν + 1)) =
            Fin.castSucc ⟨i.1 + 1, hlt⟩ := Fin.ext (by simp)
        rw [hidx, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hstep i hlt

private lemma nestedOrderJacksonIntegral_const_mul (q c : ℝ) (ν : ℕ) (f : (Fin ν → ℝ) → ℝ)
    (t : ℝ) :
    nestedOrderJacksonIntegral q ν (fun y ↦ c * f y) t =
      c * nestedOrderJacksonIntegral q ν f t := by
  induction ν generalizing t with
  | zero => rfl
  | succ ν ih =>
    simp only [nestedOrderJacksonIntegral, ih, jacksonIntegral_const_mul]

/-- Unit nested Jackson $q$-integral of `qUniformJointOrderClosedQDensity` over the grid-closed
$q$-ordered simplex $0 < y_0 \le q y_1 \le \cdots \le q y_{\nu-1} < y_{\nu-1} \le t$
(`Vamvakari.tex` Eq. (75)). -/
theorem nestedOrderJacksonIntegral_qUniformJointOrderClosedQDensity {q t : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ht : 0 < t) (ν : ℕ) :
    nestedOrderJacksonIntegral q ν (qUniformJointOrderClosedQDensity q t ν) t = 1 := by
  induction ν generalizing t with
  | zero =>
    have hmem : Fin.elim0 ∈ qorderedClosedSet q t 0 := by simp [qorderedClosedSet_def]
    simp [nestedOrderJacksonIntegral, qUniformJointOrderClosedQDensity, hmem]
  | succ ν ih =>
    rw [nestedOrderJacksonIntegral]
    have hgrid : ∀ n : ℕ,
        nestedOrderJacksonIntegral q ν
          (fun y ↦ qUniformJointOrderClosedQDensity q t (ν + 1) (Fin.snoc y (t * q ^ n)))
          (q * (t * q ^ n)) =
          (QAnalogue.qInt q (ν + 1) / t ^ (ν + 1)) * (t * q ^ n) ^ ν := by
      intro n
      let x : ℝ := t * q ^ n
      have hx0 : 0 < x := mul_pos ht (pow_pos hq0 n)
      have hxt : x ≤ t := mul_le_of_le_one_right ht.le (pow_le_one₀ hq0.le hq1.le)
      have hfun : (fun y ↦ qUniformJointOrderClosedQDensity q t (ν + 1) (Fin.snoc y x)) =
          fun y ↦ ((QAnalogue.qInt q (ν + 1) / t ^ (ν + 1)) * x ^ ν) *
            qUniformJointOrderClosedQDensity q (q * x) ν y := by
        ext y
        have hiff := snoc_mem_qorderedClosedSet_iff hq1 hx0 hxt y
        simp only [qUniformJointOrderClosedQDensity]
        by_cases hy : y ∈ qorderedClosedSet q (q * x) ν
        · simp only [hiff.mpr hy, hy, ↓reduceIte, QAnalogue.qFactorial_succ, Nat.choose_succ_succ,
            Nat.choose_one_right, pow_add, mul_pow, pow_succ' t ν]
          have hqnu_ne : q ^ ν ≠ 0 := pow_ne_zero ν hq0.ne'
          have hqch_ne : q ^ ν.choose 2 ≠ 0 := pow_ne_zero _ hq0.ne'
          have htnu_ne : t ^ ν ≠ 0 := pow_ne_zero ν ht.ne'
          have hxnu_ne : x ^ ν ≠ 0 := pow_ne_zero ν hx0.ne'
          field_simp [hqnu_ne, hqch_ne, htnu_ne, ht.ne', hxnu_ne]
        · have hnot : Fin.snoc y x ∉ qorderedClosedSet q t (ν + 1) := fun h ↦ hy (hiff.mp h)
          simp only [hnot, hy, ↓reduceIte, mul_zero]
      rw [hfun, nestedOrderJacksonIntegral_const_mul, ih (mul_pos hq0 hx0), mul_one]
    have hjack : jacksonIntegral q
        (fun x ↦ nestedOrderJacksonIntegral q ν
          (fun y ↦ qUniformJointOrderClosedQDensity q t (ν + 1) (Fin.snoc y x)) (q * x)) t =
        jacksonIntegral q (fun x ↦ (QAnalogue.qInt q (ν + 1) / t ^ (ν + 1)) * x ^ ν) t := by
      simp only [jacksonIntegral_def, hgrid]
    rw [hjack, jacksonIntegral_const_mul, jacksonIntegral_pow hq0 hq1]
    have hqi_ne : QAnalogue.qInt q (ν + 1) ≠ 0 := (qInt_pos hq0.le (Nat.succ_pos ν)).ne'
    field_simp [pow_ne_zero (ν + 1) ht.ne', hqi_ne]

/-- Nested Jackson $q$-integral of `qUniformJointOrderQDensity` over the strict open $q$-ordered
simplex $0 < y_0 < q y_1 < \cdots < q y_{\nu-1} < y_{\nu-1} < t$: excluding the upper boundary
$y_{\nu-1} = t$ ($n = 0$ in the Jackson sum) multiplies the integral by $q^{\binom{\nu+1}{2}}$. -/
theorem nestedOrderJacksonIntegral_qUniformJointOrderQDensity {q t : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ht : 0 < t) (ν : ℕ) :
    nestedOrderJacksonIntegral q ν (qUniformJointOrderQDensity q t ν) t =
      q ^ ((ν + 1).choose 2) := by
  induction ν generalizing t with
  | zero =>
    have hmem : Fin.elim0 ∈ qorderedSet q t 0 := by simp [qorderedSet_def]
    simp [nestedOrderJacksonIntegral, qUniformJointOrderQDensity, hmem]
  | succ ν ih =>
    rw [nestedOrderJacksonIntegral]
    have hzero0 : nestedOrderJacksonIntegral q ν
        (fun y ↦ qUniformJointOrderQDensity q t (ν + 1) (Fin.snoc y (t * q ^ 0)))
        (q * (t * q ^ 0)) = 0 := by
      have hfun : (fun y ↦ qUniformJointOrderQDensity q t (ν + 1) (Fin.snoc y (t * q ^ 0))) =
          fun _ ↦ 0 := by
        ext y
        have hnot : Fin.snoc y (t * q ^ 0) ∉ qorderedSet q t (ν + 1) := by
          intro hmem
          have hlt := (hmem.1 (Fin.last ν)).2
          simp at hlt
        simp only [qUniformJointOrderQDensity, ite_eq_right_iff]
        intro hmem
        exact False.elim (hnot hmem)
      rw [hfun, nestedOrderJacksonIntegral_zero]
    have hgrid_succ : ∀ m : ℕ,
        nestedOrderJacksonIntegral q ν
          (fun y ↦ qUniformJointOrderQDensity q t (ν + 1) (Fin.snoc y (t * q ^ (m + 1))))
          (q * (t * q ^ (m + 1))) =
          (QAnalogue.qInt q (ν + 1) / t ^ (ν + 1) * q ^ (ν + 1).choose 2) *
            (t * q ^ (m + 1)) ^ ν := by
      intro m
      let x : ℝ := t * q ^ (m + 1)
      have hx0 : 0 < x := mul_pos ht (pow_pos hq0 (m + 1))
      have hxt : x < t :=
        mul_lt_of_lt_one_right ht (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero m))
      have hfun : (fun y ↦ qUniformJointOrderQDensity q t (ν + 1) (Fin.snoc y x)) =
          fun y ↦ ((QAnalogue.qInt q (ν + 1) / t ^ (ν + 1)) * x ^ ν) *
            qUniformJointOrderQDensity q (q * x) ν y := by
        ext y
        have hiff := snoc_mem_qorderedSet_iff hq1 hx0 hxt y
        simp only [qUniformJointOrderQDensity]
        by_cases hy : y ∈ qorderedSet q (q * x) ν
        · simp only [hiff.mpr hy, hy, ↓reduceIte, QAnalogue.qFactorial_succ, Nat.choose_succ_succ,
            Nat.choose_one_right, pow_add, mul_pow, pow_succ' t ν]
          have hqnu_ne : q ^ ν ≠ 0 := pow_ne_zero ν hq0.ne'
          have hqch_ne : q ^ ν.choose 2 ≠ 0 := pow_ne_zero _ hq0.ne'
          have htnu_ne : t ^ ν ≠ 0 := pow_ne_zero ν ht.ne'
          have hxnu_ne : x ^ ν ≠ 0 := pow_ne_zero ν hx0.ne'
          field_simp [hqnu_ne, hqch_ne, htnu_ne, ht.ne', hxnu_ne]
        · have hnot : Fin.snoc y x ∉ qorderedSet q t (ν + 1) := fun h ↦ hy (hiff.mp h)
          simp only [hnot, hy, ↓reduceIte, mul_zero]
      rw [hfun, nestedOrderJacksonIntegral_const_mul, ih (mul_pos hq0 hx0)]
      ring
    rw [jacksonIntegral_def, Summable.tsum_eq_zero_add]
    · simp_rw [hzero0, mul_zero, zero_add, hgrid_succ]
      have hterm : (fun m : ℕ ↦ q ^ (m + 1) *
          ((QAnalogue.qInt q (ν + 1) / t ^ (ν + 1) * q ^ (ν + 1).choose 2) *
            (t * q ^ (m + 1)) ^ ν)) =
          fun m : ℕ ↦ (q ^ (ν + 1) * q ^ (ν + 1).choose 2 *
            (QAnalogue.qInt q (ν + 1) / t ^ (ν + 1))) *
            (q ^ m * (t * q ^ m) ^ ν) := by
        ext m
        have h1 : q ^ (m + 1) = q * q ^ m := pow_succ' q m
        rw [h1, mul_pow]
        ring
      rw [hterm, tsum_mul_left]
      have hjack := jacksonIntegral_pow hq0 hq1 ν t
      rw [jacksonIntegral_def] at hjack
      have hsum_eq : (∑' m : ℕ, q ^ m * (t * q ^ m) ^ ν) =
          (t ^ (ν + 1) / QAnalogue.qInt q (ν + 1)) / ((1 - q) * t) := by
        rw [← hjack]
        field_simp [sub_ne_zero.mpr hq1.ne', ht.ne']
        simp only [mul_comm t (q ^ _)]
      have hch : (ν + 1 + 1).choose 2 = (ν + 1).choose 2 + (ν + 1) := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      rw [hsum_eq, hch, pow_add]
      have hqi_ne : QAnalogue.qInt q (ν + 1) ≠ 0 := (qInt_pos hq0.le (Nat.succ_pos ν)).ne'
      have h1q_ne : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.ne'
      field_simp [pow_ne_zero (ν + 1) ht.ne', hqi_ne, h1q_ne, ht.ne']
      ring
    · have hsum_base := (summable_pow_mul_pow hq0 hq1 ν t).mul_left
        (q ^ (ν + 1) * (QAnalogue.qInt q (ν + 1) / t ^ (ν + 1) * q ^ (ν + 1).choose 2))
      rw [← summable_nat_add_iff 1]
      refine hsum_base.congr fun m ↦ ?_
      rw [hgrid_succ]
      have hqm : q ^ (m + 1) = q * q ^ m := pow_succ' q m
      rw [hqm, mul_pow]
      ring

/-- For every `ν ≥ 1`, `0 < q < 1`, and `0 < t`, the nested Jackson $q$-integral of
`qUniformJointOrderQDensity` over the literal strict open simplex `qorderedSet q t ν` fails to
equal `1` (since `0 < (ν + 1).choose 2` gives `q ^ ((ν + 1).choose 2) < 1`). -/
theorem nestedOrderJacksonIntegral_qUniformJointOrderQDensity_ne_one {q t : ℝ} (hq0 : 0 < q)
    (hq1 : q < 1) (ht : 0 < t) {ν : ℕ} (hν : 1 ≤ ν) :
    nestedOrderJacksonIntegral q ν (qUniformJointOrderQDensity q t ν) t ≠ 1 := by
  rw [nestedOrderJacksonIntegral_qUniformJointOrderQDensity hq0 hq1 ht ν]
  have hpos : 0 < (ν + 1).choose 2 := by
    rw [Nat.choose_two_right, Nat.add_sub_cancel]
    exact Nat.div_pos (by nlinarith) (by decide)
  exact (pow_lt_one₀ hq0.le hq1 hpos.ne').ne

private lemma qInt_lt_natCast {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ k : ℕ, 2 ≤ k → QAnalogue.qInt q k < (k : ℝ) := by
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one,
      Nat.cast_ofNat]
    linarith
  | succ m hm ih =>
    rw [QAnalogue.qInt_succ, Nat.cast_add, Nat.cast_one]
    have hpow : q ^ m < 1 := pow_lt_one₀ hq0.le hq1 (by omega)
    linarith

private lemma qFactorial_lt_factorial {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ n : ℕ, 2 ≤ n → QAnalogue.qFactorial q n < (n.factorial : ℝ) := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    simp only [QAnalogue.qFactorial_succ, QAnalogue.qFactorial_zero, mul_one,
      QAnalogue.qInt_succ, QAnalogue.qInt_zero, zero_add, pow_zero, pow_one, Nat.factorial_two,
      Nat.cast_ofNat]
    linarith
  | succ k hk ih =>
    rw [QAnalogue.qFactorial_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm (↑(k + 1) : ℝ)]
    exact mul_lt_mul'' ih (qInt_lt_natCast hq0 hq1 (k + 1) (by omega))
      (qFactorial_pos hq0.le k).le (qInt_pos hq0.le (Nat.succ_pos k)).le

/-- Erratum witness for Corollary 3.11 (`Vamvakari.tex` lines 1006--1016):
summing the product of $q$-uniform marginal densities $\prod_{m=1}^\nu \frac{1}{q^{i_m - 1} t}$
over all $\nu!$ permutations $(i_1, \ldots, i_\nu) \in S_\nu$ yields
$\nu! / (q^{\binom{\nu}{2}} t^\nu)$, which differs from $[\nu]_q! / (q^{\binom{\nu}{2}} t^\nu)$
for every $\nu \ge 2$ and $0 < q < 1$. -/
theorem mutlquniform2_perm_sum_ne {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : 0 < t)
    {ν : ℕ} (hν : 2 ≤ ν) :
    (∑ σ : Equiv.Perm (Fin ν), ∏ i : Fin ν, (q ^ (σ i : ℕ) * t)⁻¹) ≠
      QAnalogue.qFactorial q ν / (q ^ (ν.choose 2) * t ^ ν) := by
  have hprod : ∀ σ : Equiv.Perm (Fin ν),
      (∏ i : Fin ν, (q ^ (σ i : ℕ) * t)⁻¹) = (q ^ (ν.choose 2) * t ^ ν)⁻¹ := by
    intro σ
    rw [Equiv.prod_comp σ (fun i : Fin ν ↦ (q ^ (i : ℕ) * t)⁻¹)]
    simp only [mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
    have hqprod : (∏ i : Fin ν, (q ^ (i : ℕ))⁻¹) = (∏ i : Fin ν, q ^ (i : ℕ))⁻¹ :=
      Finset.prod_inv_distrib _
    rw [hqprod, Finset.prod_pow_eq_pow_sum, Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i),
      Finset.sum_range_id, Nat.choose_two_right, inv_pow]
  simp_rw [hprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, div_eq_mul_inv]
  intro heq
  have hinv_ne : (q ^ (ν.choose 2) * t ^ ν)⁻¹ ≠ 0 :=
    inv_ne_zero (mul_ne_zero (pow_ne_zero _ hq0.ne') (pow_ne_zero _ ht.ne'))
  have hfact_eq : (ν.factorial : ℝ) = QAnalogue.qFactorial q ν :=
    mul_right_cancel₀ hinv_ne heq
  have hlt := qFactorial_lt_factorial hq0 hq1 ν hν
  linarith

end JointOrderQUniform

end Papers.arxiv_2311_12634
