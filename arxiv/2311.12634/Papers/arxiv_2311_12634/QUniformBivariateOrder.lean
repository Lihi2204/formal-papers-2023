module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Malvina Vamvakari, "On q-Order Statistics", arXiv:2311.12634 (published in Seminaire Lotharingien
de Combinatoire 87B, 2023, Article 9), https://arxiv.org/abs/2311.12634. Original paper copyright
(c) 2023 Malvina Vamvakari, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2311_12634.QUniformOrderDistributions

/-!
# Bivariate Extreme and $(k, r)$-th $q$-Order Statistic Distributions for $q$-Uniform Marginals

Formalization of the explicit bivariate joint $q$-distribution functions and joint $q$-density
functions of the extreme $q$-order statistics $(Y_{(1)}, Y_{(\nu)})$ (Theorem 3.6)
and of general pairs $(Y_{(k)}, Y_{(r)})$ for $1 \le k < r \le \nu$
(Theorem 3.8),
together with their mixed partial $q$-derivative verifications and unit double Jackson $q$-integral
normalizations, from Section 3.1 of Malvina Vamvakari, *On $q$-Order Statistics*
(`arXiv:2311.12634`).

## Main declarations

* **Bivariate extreme joint distribution**:
  - `Papers.arxiv_2311_12634.qUniformMinMaxCDF`,
    `Papers.arxiv_2311_12634.qUniformMinMaxQDensity`,
    `Papers.arxiv_2311_12634.qDeriv_qUniformMinMaxCDF`,
    `Papers.arxiv_2311_12634.jacksonIntegral_qUniformMinMaxQDensity`: joint distribution and
    joint $q$-density of $(Y_{(1)}, Y_{(\nu)})$.
* **Bivariate $(k, r)$-th joint distribution**:
  - `Papers.arxiv_2311_12634.qUniformKRCDF`, `Papers.arxiv_2311_12634.qUniformKRQDensity`,
    `Papers.arxiv_2311_12634.qDeriv_qUniformKRCDF`,
    `Papers.arxiv_2311_12634.jacksonIntegral_qUniformKRQDensity`: joint distribution and joint
    $q$-density of $(Y_{(k)}, Y_{(r)})$ for $1 \le k < r \le \nu$.

## Source correspondence

From `Vamvakari.tex` (Section 3.1, lines 730--947):

* Theorem 3.6 (lines 730--768, Eqs. (58)--(62)):
  `Papers.arxiv_2311_12634.qUniformMinMaxCDF`, `Papers.arxiv_2311_12634.qUniformMinMaxQDensity`,
  `Papers.arxiv_2311_12634.qDeriv_qUniformMinMaxCDF`,
  `Papers.arxiv_2311_12634.jacksonIntegral_qUniformMinMaxQDensity`.
* Theorem 3.8 (lines 851--947):
  `Papers.arxiv_2311_12634.qUniformKRCDF`, `Papers.arxiv_2311_12634.qUniformKRQDensity`,
  `Papers.arxiv_2311_12634.qDeriv_qUniformKRCDF`,
  `Papers.arxiv_2311_12634.jacksonIntegral_qUniformKRQDensity`.

## Formalization Notes

* Theorem 3.6 (line 744): `Vamvakari.tex` states Eqs. (58), (59), and (62) for $\nu \ge 1$,
  whereas at $\nu = 1$ `qUniformMinMaxQDensity` vanishes identically (since
  $[\nu - 1]_q = [0]_q = 0$), so the double Jackson integral in Eq. (62) evaluates to $0 \ne 1$
  (`Papers.arxiv_2311_12634.jacksonIntegral_qUniformMinMaxQDensity_one_ne`). Accordingly,
  `qDeriv_qUniformMinMaxCDF` and `jacksonIntegral_qUniformMinMaxQDensity` require `2 ≤ ν`.
* Lines 922, 929, 938, 940 (proof of Theorem 3.8): misprint the upper/lower
  limits of the last product as $\prod_{m=r}^{\nu-j}$ instead of $\prod_{m=1}^{\nu-r}$ (which is
  correctly stated in Eq. (66), line 863).
-/

public section

namespace Papers.arxiv_2311_12634

open QCalculus

/-! ### Bivariate extreme joint distribution -/

section MinMaxQUniform

/-- Joint $q$-distribution function of $(Y_{(1)}, Y_{(\nu)})$ for $q$-uniform marginals on
$[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (58)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformMinMaxCDF (q t : ℝ) (ν : ℕ) (y z : ℝ) : ℝ :=
  z ^ ν / t ^ ν - (z ^ ν / t ^ ν) * ∏ i : Fin ν, (1 - y / (q ^ (i : ℕ) * z))

/-- Unfolding lemma for `qUniformMinMaxCDF`. -/
theorem qUniformMinMaxCDF_def (q t : ℝ) (ν : ℕ) (y z : ℝ) :
    qUniformMinMaxCDF q t ν y z =
      z ^ ν / t ^ ν - (z ^ ν / t ^ ν) * ∏ i : Fin ν, (1 - y / (q ^ (i : ℕ) * z)) :=
  rfl

/-- Joint $q$-density function of $(Y_{(1)}, Y_{(\nu)})$ for $q$-uniform marginals on
$[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (59)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformMinMaxQDensity (q t : ℝ) (ν : ℕ) (y z : ℝ) : ℝ :=
  q ^ (1 - (ν : ℤ)) * QAnalogue.qInt q ν * QAnalogue.qInt q (ν - 1) * (z ^ (ν - 2) / t ^ ν) *
    ∏ i : Fin (ν - 2), (1 - y / (q ^ ((i : ℕ) + 1) * z))

/-- Unfolding lemma for `qUniformMinMaxQDensity`. -/
theorem qUniformMinMaxQDensity_def (q t : ℝ) (ν : ℕ) (y z : ℝ) :
    qUniformMinMaxQDensity q t ν y z =
      q ^ (1 - (ν : ℤ)) * QAnalogue.qInt q ν * QAnalogue.qInt q (ν - 1) *
        (z ^ (ν - 2) / t ^ ν) * ∏ i : Fin (ν - 2), (1 - y / (q ^ ((i : ℕ) + 1) * z)) :=
  rfl

/-- Mixed partial $q$-derivative verification
$\frac{\partial_q^2}{\partial_q z\,\partial_q y} F_{Y_{(1)}, Y_{(\nu)}}(y, z) =
f_{Y_{(1)}, Y_{(\nu)}}(y, z)$. -/
theorem qDeriv_qUniformMinMaxCDF {q t y z : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ht : t ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) {ν : ℕ} (hν : 2 ≤ ν) :
    qDeriv q (fun z' ↦ qDeriv q (fun y' ↦ qUniformMinMaxCDF q t ν y' z') y) z =
      qUniformMinMaxQDensity q t ν y z := by
  have hy_step : ∀ z' : ℝ, z' ≠ 0 →
      qDeriv q (fun y' ↦ qUniformMinMaxCDF q t ν y' z') y =
        (QAnalogue.qInt q ν / (q ^ (ν - 1) * t ^ ν)) *
          (z' ^ (ν - 1) * ∏ i : Fin (ν - 1), (1 - y / (q ^ (i : ℕ) * z'))) := fun z' hz' ↦ by
    have hfun : (fun y' ↦ qUniformMinMaxCDF q t ν y' z') =
        fun y' ↦ (z' ^ ν / t ^ ν) * qUniformMinCDF q z' ν y' := by
      ext y'; simp [qUniformMinMaxCDF, qUniformMinCDF_def]; ring
    rw [hfun, QCalculus.qDeriv_const_mul q _ _ hy, qDeriv_qUniformMinCDF hq0 hq1 hz' hy (by omega),
      qUniformMinQDensity_def]
    have hpow : z' ^ ν = z' * z' ^ (ν - 1) := by
      conv_lhs => rw [show ν = (ν - 1) + 1 by omega, pow_succ']
    rw [hpow]
    have hq_ne : q ^ (ν - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
    have ht_ne : t ^ ν ≠ 0 := pow_ne_zero _ ht
    field_simp [hq_ne, ht_ne, hz']
  have hcongr :
      qDeriv q (fun z' ↦ qDeriv q (fun y' ↦ qUniformMinMaxCDF q t ν y' z') y) z =
        qDeriv q (fun z' ↦ (QAnalogue.qInt q ν / (q ^ (ν - 1) * t ^ ν)) *
          (z' ^ (ν - 1) * ∏ i : Fin (ν - 1), (1 - y / (q ^ (i : ℕ) * z')))) z := by
    simp only [qDeriv_of_ne_zero hz, hy_step z hz, hy_step (q * z) (mul_ne_zero hq0.ne' hz)]
  rw [hcongr,
    QCalculus.qDeriv_const_mul q _ _ hz,
    qDeriv_pow_mul_prod_one_sub_div hq0 hq1 hz (show 1 ≤ ν - 1 by omega),
    qUniformMinMaxQDensity]
  have hexp : (1 : ℤ) - (ν : ℤ) = -((ν - 1 : ℕ) : ℤ) := by
    zify [show 1 ≤ ν by omega]; ring
  rw [hexp, zpow_neg, zpow_natCast, show ν - 1 - 1 = ν - 2 by omega]
  have hq_ne : q ^ (ν - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
  have ht_ne : t ^ ν ≠ 0 := pow_ne_zero _ ht
  field_simp [hq_ne, ht_ne]
  simp only [mul_comm (q ^ _)]

/-- Double Jackson $q$-integral $\int_0^t \int_0^{q^{\nu-1} z} f_{Y_{(1)}, Y_{(\nu)}}(y, z)
\,d_q y\,d_q z = 1$. -/
theorem jacksonIntegral_qUniformMinMaxQDensity {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : t ≠ 0)
    {ν : ℕ} (hν : 2 ≤ ν) :
    jacksonIntegral q
        (fun z ↦ jacksonIntegral q (fun y ↦ qUniformMinMaxQDensity q t ν y z)
          (q ^ (ν - 1) * z)) t = 1 := by
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C =
      q ^ (1 - (ν : ℤ)) * QAnalogue.qInt q ν * QAnalogue.qInt q (ν - 1) / t ^ ν := ⟨_, rfl⟩
  obtain ⟨S_y, hSy_def⟩ : ∃ S_y : ℝ, S_y = ∑ j ∈ Finset.range ((ν - 2) + 1),
      (-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (ν - 2 - j)))⁻¹ *
        QAnalogue.qBinom q (ν - 2) j *
        (q ^ ((ν - 1) * (j + 1)) / (q ^ j * QAnalogue.qInt q (j + 1))) := ⟨_, rfl⟩
  have hinner : ∀ z : ℝ,
      jacksonIntegral q (fun y ↦ qUniformMinMaxQDensity q t ν y z) (q ^ (ν - 1) * z) =
        (C * S_y) * z ^ (ν - 1) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp [jacksonIntegral_def, zero_pow (show ν - 1 ≠ 0 by omega)]
    · obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun j ↦
          C * z ^ (ν - 2) *
            ((-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (ν - 2 - j)))⁻¹ *
              QAnalogue.qBinom q (ν - 2) j / (q ^ j * z ^ j)) := ⟨_, rfl⟩
      have hfun : (fun y ↦ qUniformMinMaxQDensity q t ν y z) =
          fun y ↦ ∑ j ∈ Finset.range ((ν - 2) + 1), a j * y ^ j := by
        ext y
        rw [qUniformMinMaxQDensity, prod_fin_one_sub_div_shift hq0.ne' z y (ν - 2),
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [ha, hC_def]; dsimp only
        rw [div_pow, mul_pow]; ring
      have hlin := jacksonIntegral_finset_sum (Finset.range ((ν - 2) + 1)) q
        (fun j u ↦ a j * u ^ j) (q ^ (ν - 1) * z) fun j _ ↦
          ((summable_pow_mul_pow hq0 hq1 j (q ^ (ν - 1) * z)).mul_left (a j)).congr
            fun n ↦ by ring
      rw [hfun, hlin]
      simp_rw [jacksonIntegral_const_mul, jacksonIntegral_pow hq0 hq1]
      rw [hSy_def, mul_assoc C, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j ≤ ν - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      rw [mul_pow, ← pow_mul]
      have hz_pow : z ^ (ν - 2) / z ^ j * z ^ (j + 1) = z ^ (ν - 1) := by
        have h1 : z ^ (ν - 2) = z ^ j * z ^ (ν - 2 - j) := by
          rw [← pow_add, Nat.add_sub_of_le hjle]
        have h2 : z ^ (ν - 2 - j) * z ^ (j + 1) = z ^ (ν - 1) := by
          rw [← pow_add, show ν - 2 - j + (j + 1) = ν - 1 by omega]
        rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero j hz), h2]
      have hqj_ne : q ^ j ≠ 0 := pow_ne_zero j hq0.ne'
      have hqij_ne : QAnalogue.qInt q (j + 1) ≠ 0 := (qInt_pos hq0.le (Nat.succ_pos j)).ne'
      rw [ha]; dsimp only
      calc
        C * z ^ (ν - 2) *
            ((-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (ν - 2 - j)))⁻¹ *
              QAnalogue.qBinom q (ν - 2) j / (q ^ j * z ^ j)) *
            (q ^ ((ν - 1) * (j + 1)) * z ^ (j + 1) / QAnalogue.qInt q (j + 1))
          = C * ((-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (ν - 2 - j)))⁻¹ *
              QAnalogue.qBinom q (ν - 2) j *
              (q ^ ((ν - 1) * (j + 1)) / (q ^ j * QAnalogue.qInt q (j + 1)))) *
              (z ^ (ν - 2) / z ^ j * z ^ (j + 1)) := by
            field_simp [hqj_ne, hqij_ne, pow_ne_zero j hz]
        _ = _ := by rw [hz_pow]; ring
  simp_rw [hinner]
  rw [jacksonIntegral_const_mul, jacksonIntegral_pow hq0 hq1,
    show ν - 1 + 1 = ν by omega]
  have hsum : S_y = (q ^ (ν - 1) / q ^ (ν - 2)) *
      ∑ k ∈ Finset.range ((ν - 2) + 1),
        (-1 : ℝ) ^ k * QAnalogue.qBinom q (ν - 2) k *
          q ^ (((k + 1).choose 2 : ℤ) + ((ν - 2 : ℕ) : ℤ) * (1 : ℤ)) *
          (QAnalogue.qInt q 1 / QAnalogue.qInt q (1 + k)) := by
    rw [hSy_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ ν - 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hch : (j + 1).choose 2 = j.choose 2 + j := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
    have hch2 : 2 * j.choose 2 = j * (j - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self j).two_dvd
    have hnat : (j + 1).choose 2 + (ν - 2) * 1 +
        (j.choose 2 + j * (ν - 2 - j) + j + (ν - 1)) =
        (ν - 1) * (j + 1) + (ν - 2) := by
      have h1 : (j + 1).choose 2 + j.choose 2 = j * j := by
        rcases j with _ | j
        · simp
        · simp only [Nat.add_sub_cancel] at hch2
          have hstep : (j + 1 + 1).choose 2 = (j + 1).choose 2 + (j + 1) := by
            rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
          linarith
      have h2 : j * j + j * (ν - 2 - j) = j * (ν - 2) := by
        rw [← Nat.mul_add, Nat.add_sub_of_le hjle]
      have h3 : j * (ν - 2) + j = j * (ν - 1) := by
        conv_rhs => rw [show ν - 1 = (ν - 2) + 1 by omega]
        ring
      have h4 : (ν - 2) * 1 + (ν - 1) = ν - 1 + (ν - 2) := by ring
      calc
        (j + 1).choose 2 + (ν - 2) * 1 + (j.choose 2 + j * (ν - 2 - j) + j + (ν - 1))
          = ((j * j + j * (ν - 2 - j)) + j) + ((ν - 2) * 1 + (ν - 1)) := by linarith
        _ = j * (ν - 1) + (ν - 1 + (ν - 2)) := by rw [h2, h3, h4]
        _ = (ν - 1) * (j + 1) + (ν - 2) := by ring
    have hexp : (((j + 1).choose 2 : ℤ) + ((ν - 2 : ℕ) : ℤ) * (1 : ℤ)) +
        ((j.choose 2 + j * (ν - 2 - j) + j + (ν - 1) : ℕ) : ℤ) =
        (((ν - 1) * (j + 1) + (ν - 2) : ℕ) : ℤ) := by
      zify at hnat
      push_cast at hnat ⊢
      linarith
    have hpow_rel : q ^ (((j + 1).choose 2 : ℤ) + ((ν - 2 : ℕ) : ℤ) * (1 : ℤ)) *
        (q ^ (j.choose 2 + j * (ν - 2 - j)) * q ^ j * q ^ (ν - 1)) =
        q ^ ((ν - 1) * (j + 1)) * q ^ (ν - 2) := by
      have hprod : q ^ (j.choose 2 + j * (ν - 2 - j)) * q ^ j * q ^ (ν - 1) =
          q ^ ((j.choose 2 + j * (ν - 2 - j) + j + (ν - 1) : ℕ) : ℤ) := by
        rw [zpow_natCast, pow_add, pow_add]; ring
      rw [hprod, ← zpow_add₀ hq0.ne', hexp, zpow_natCast, pow_add]
    have hq1_one : QAnalogue.qInt q 1 = 1 := by simp
    rw [add_comm 1 j, hq1_one]
    have hq1_ne : q ^ (j.choose 2 + j * (ν - 2 - j)) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqj_ne : q ^ j ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqnu_ne : q ^ (ν - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqnu2_ne : q ^ (ν - 2) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hqij_ne : QAnalogue.qInt q (j + 1) ≠ 0 := (qInt_pos hq0.le (Nat.succ_pos j)).ne'
    have h1 : (-1 : ℝ) ^ j * (q ^ (j.choose 2 + j * (ν - 2 - j)))⁻¹ *
        QAnalogue.qBinom q (ν - 2) j *
        (q ^ ((ν - 1) * (j + 1)) / (q ^ j * QAnalogue.qInt q (j + 1))) =
        (-1 : ℝ) ^ j * QAnalogue.qBinom q (ν - 2) j *
          (q ^ ((ν - 1) * (j + 1)) /
            (q ^ (j.choose 2 + j * (ν - 2 - j)) * q ^ j * QAnalogue.qInt q (j + 1))) := by ring
    have h2 : q ^ (ν - 1) / q ^ (ν - 2) *
        ((-1 : ℝ) ^ j * QAnalogue.qBinom q (ν - 2) j *
          q ^ (((j + 1).choose 2 : ℤ) + ((ν - 2 : ℕ) : ℤ) * (1 : ℤ)) *
          (1 / QAnalogue.qInt q (j + 1))) =
        (-1 : ℝ) ^ j * QAnalogue.qBinom q (ν - 2) j *
          ((q ^ (((j + 1).choose 2 : ℤ) + ((ν - 2 : ℕ) : ℤ) * (1 : ℤ)) * q ^ (ν - 1)) /
            (q ^ (ν - 2) * QAnalogue.qInt q (j + 1))) := by ring
    rw [h1, h2]
    congr 1
    rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero hq1_ne hqj_ne) hqij_ne)
      (mul_ne_zero hqnu2_ne hqij_ne)]
    calc
      q ^ ((ν - 1) * (j + 1)) * (q ^ (ν - 2) * QAnalogue.qInt q (j + 1))
        = (q ^ ((ν - 1) * (j + 1)) * q ^ (ν - 2)) * QAnalogue.qInt q (j + 1) := by ring
      _ = (q ^ (((j + 1).choose 2 : ℤ) + ((ν - 2 : ℕ) : ℤ) * (1 : ℤ)) *
            (q ^ (j.choose 2 + j * (ν - 2 - j)) * q ^ j * q ^ (ν - 1))) *
            QAnalogue.qInt q (j + 1) := by rw [← hpow_rel]
      _ = q ^ (((j + 1).choose 2 : ℤ) + ((ν - 2 : ℕ) : ℤ) * (1 : ℤ)) * q ^ (ν - 1) *
            (q ^ (j.choose 2 + j * (ν - 2 - j)) * q ^ j * QAnalogue.qInt q (j + 1)) := by ring
  have hiden := sum_neg_one_pow_qBinom_div_qInt_inv hq0 hq1.ne (ν - 2) zero_lt_one
  simp only [Nat.cast_one] at hiden
  have hqbin_self : QAnalogue.qBinom q⁻¹ (ν - 1) (ν - 2) = QAnalogue.qInt q⁻¹ (ν - 1) := by
    have hm1 : 1 ≤ ν - 1 := by omega
    rw [qBinom_inv hq0.ne' (show ν - 2 ≤ ν - 1 by omega),
      show ν - 1 - (ν - 2) = 1 by omega, mul_one,
      qInt_inv hq0.ne' hm1, show ν - 1 - 1 = ν - 2 by omega]
    congr 1
    have hb := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show ν - 2 ≤ ν - 1 by omega)
    rw [show ν - 1 - (ν - 2) = 1 by omega] at hb
    have hf1 : QAnalogue.qFactorial q 1 = 1 := by simp
    have hfn : QAnalogue.qFactorial q (ν - 1) =
        QAnalogue.qInt q (ν - 1) * QAnalogue.qFactorial q (ν - 2) := by
      conv_lhs => rw [show ν - 1 = (ν - 2) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
      congr 2; omega
    rw [hf1, mul_one, hfn] at hb
    exact mul_right_cancel₀ (qFactorial_pos hq0.le (ν - 2)).ne' hb
  rw [hsum, hiden, show 1 + (ν - 2) = ν - 1 by omega, hqbin_self,
    qInt_inv hq0.ne' (show 1 ≤ ν - 1 by omega), show ν - 1 - 1 = ν - 2 by omega,
    mul_inv, inv_inv, hC_def]
  have hexp_nu : (1 : ℤ) - (ν : ℤ) = -((ν - 1 : ℕ) : ℤ) := by
    zify [show 1 ≤ ν by omega]; ring
  rw [hexp_nu, zpow_neg, zpow_natCast]
  have hqnu_ne : q ^ (ν - 1) ≠ 0 := pow_ne_zero _ hq0.ne'
  have hqnu2_ne : q ^ (ν - 2) ≠ 0 := pow_ne_zero _ hq0.ne'
  have ht_ne : t ^ ν ≠ 0 := pow_ne_zero _ ht
  have hqi1_ne : QAnalogue.qInt q ν ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
  have hqi2_ne : QAnalogue.qInt q (ν - 1) ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
  field_simp [hqnu_ne, hqnu2_ne, ht_ne, hqi1_ne, hqi2_ne]

/-- Discrepancy at $\nu = 1$ for Theorem 3.6 (`Vamvakari.tex` line 744): at $\nu = 1$,
`qUniformMinMaxQDensity` vanishes identically because $[\nu - 1]_q = [0]_q = 0$. -/
@[simp]
theorem qUniformMinMaxQDensity_one (q t y z : ℝ) :
    qUniformMinMaxQDensity q t 1 y z = 0 := by
  simp [qUniformMinMaxQDensity_def]

/-- Discrepancy at $\nu = 1$ for Theorem 3.6 (`Vamvakari.tex` Eq. (62), line 744): the double
Jackson $q$-integral of `qUniformMinMaxQDensity q t 1` evaluates to `0 ≠ 1`. -/
theorem jacksonIntegral_qUniformMinMaxQDensity_one_ne (q t : ℝ) :
    jacksonIntegral q
        (fun z ↦ jacksonIntegral q (fun y ↦ qUniformMinMaxQDensity q t 1 y z)
          (q ^ (1 - 1) * z)) t ≠ 1 := by
  simp [jacksonIntegral_def]

end MinMaxQUniform

/-! ### Bivariate $(k, r)$-th joint distribution -/

section KRQUniform

/-- Joint $q$-distribution function of $(Y_{(k)}, Y_{(r)})$ for $1 \le k < r \le \nu$ and
$q$-uniform marginals on $[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (65)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformKRCDF (q t : ℝ) (ν k r : ℕ) (y z : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc r ν, ∑ s ∈ Finset.Icc k j,
    QAnalogue.qMultinom q⁻¹ [s, j - s, ν - j] * (y ^ s / t ^ s) * (z ^ (j - s) / t ^ (j - s)) *
      (∏ i : Fin (j - s), (1 - y / (q ^ (i : ℕ) * z))) *
      (∏ m : Fin (ν - j), (1 - z / (q ^ (m : ℕ) * t)))

/-- Unfolding lemma for `qUniformKRCDF`. -/
theorem qUniformKRCDF_def (q t : ℝ) (ν k r : ℕ) (y z : ℝ) :
    qUniformKRCDF q t ν k r y z =
      ∑ j ∈ Finset.Icc r ν, ∑ s ∈ Finset.Icc k j,
        QAnalogue.qMultinom q⁻¹ [s, j - s, ν - j] * (y ^ s / t ^ s) *
          (z ^ (j - s) / t ^ (j - s)) *
          (∏ i : Fin (j - s), (1 - y / (q ^ (i : ℕ) * z))) *
          (∏ m : Fin (ν - j), (1 - z / (q ^ (m : ℕ) * t))) :=
  rfl

/-- Joint $q$-density function of $(Y_{(k)}, Y_{(r)})$ for $1 \le k < r \le \nu$ and $q$-uniform
marginals on $[0, q^{i-1} t]$ (`Vamvakari.tex` Eq. (66)). -/
@[expose, nolint defsWithUnderscore]
noncomputable def qUniformKRQDensity (q t : ℝ) (ν k r : ℕ) (y z : ℝ) : ℝ :=
  (q ^ (-((r : ℤ) * (ν - r)) - (k : ℤ) * (r - k)) * QAnalogue.qFactorial q ν /
      (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (r - k - 1) *
        QAnalogue.qFactorial q (ν - r))) *
    (y ^ (k - 1) / t ^ r) * z ^ (r - k - 1) *
    (∏ i : Fin (r - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
    (∏ m : Fin (ν - r), (1 - z / (q ^ (m : ℕ) * t)))

/-- Unfolding lemma for `qUniformKRQDensity`. -/
theorem qUniformKRQDensity_def (q t : ℝ) (ν k r : ℕ) (y z : ℝ) :
    qUniformKRQDensity q t ν k r y z =
      (q ^ (-((r : ℤ) * (ν - r)) - (k : ℤ) * (r - k)) * QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (r - k - 1) *
            QAnalogue.qFactorial q (ν - r))) *
        (y ^ (k - 1) / t ^ r) * z ^ (r - k - 1) *
        (∏ i : Fin (r - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
        (∏ m : Fin (ν - r), (1 - z / (q ^ (m : ℕ) * t))) :=
  rfl

private lemma qMultinom_triple_eq_qBinom_mul {q : ℝ} (hq0 : 0 < q) {ν j s : ℕ}
    (hsj : s ≤ j) (hjν : j ≤ ν) :
    QAnalogue.qMultinom q⁻¹ [s, j - s, ν - j] =
      QAnalogue.qBinom q⁻¹ ν j * QAnalogue.qBinom q⁻¹ j s := by
  rw [qMultinom_inv_three hq0.ne' s (j - s) (ν - j),
    qBinom_inv hq0.ne' hjν, qBinom_inv hq0.ne' hsj]
  have hmult : QAnalogue.qMultinom q [s, j - s, ν - j] =
      QAnalogue.qBinom q ν j * QAnalogue.qBinom q j s := by
    have hsum1 : ([j - s, ν - j] : List ℕ).sum = ν - s := by simp; omega
    have hsum2 : ([ν - j] : List ℕ).sum = ν - j := by simp
    have hsum3 : ([] : List ℕ).sum = 0 := rfl
    rw [QAnalogue.qMultinom_cons, hsum1, QAnalogue.qMultinom_cons, hsum2,
      QAnalogue.qMultinom_cons, hsum3, QAnalogue.qMultinom_nil,
      Nat.add_zero, QAnalogue.qBinom_self, mul_one, mul_one,
      show s + (ν - s) = ν by omega, show j - s + (ν - j) = ν - s by omega]
    have h1 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hjν
    have h2 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hsj
    have h3 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show s ≤ ν by omega)
    have h4 := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show j - s ≤ ν - s by omega)
    have hsub1 : ν - s - (j - s) = ν - j := by omega
    rw [hsub1] at h4
    have hne1 : QAnalogue.qFactorial q s ≠ 0 := (qFactorial_pos hq0.le s).ne'
    have hne2 : QAnalogue.qFactorial q (j - s) ≠ 0 := (qFactorial_pos hq0.le (j - s)).ne'
    have hne3 : QAnalogue.qFactorial q (ν - j) ≠ 0 := (qFactorial_pos hq0.le (ν - j)).ne'
    have hne4 : QAnalogue.qFactorial q j ≠ 0 := (qFactorial_pos hq0.le j).ne'
    have hne5 : QAnalogue.qFactorial q (ν - s) ≠ 0 := (qFactorial_pos hq0.le (ν - s)).ne'
    have hmul : (QAnalogue.qBinom q ν s * QAnalogue.qBinom q (ν - s) (j - s)) *
        (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (j - s) *
          QAnalogue.qFactorial q (ν - j) * QAnalogue.qFactorial q j *
          QAnalogue.qFactorial q (ν - s)) =
        (QAnalogue.qBinom q ν j * QAnalogue.qBinom q j s) *
        (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (j - s) *
          QAnalogue.qFactorial q (ν - j) * QAnalogue.qFactorial q j *
          QAnalogue.qFactorial q (ν - s)) := by
      calc
        (QAnalogue.qBinom q ν s * QAnalogue.qBinom q (ν - s) (j - s)) *
            (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (j - s) *
              QAnalogue.qFactorial q (ν - j) * QAnalogue.qFactorial q j *
              QAnalogue.qFactorial q (ν - s))
          = (QAnalogue.qBinom q ν s * QAnalogue.qFactorial q s * QAnalogue.qFactorial q (ν - s)) *
              (QAnalogue.qBinom q (ν - s) (j - s) * QAnalogue.qFactorial q (j - s) *
                QAnalogue.qFactorial q (ν - j)) * QAnalogue.qFactorial q j := by ring
        _ = QAnalogue.qFactorial q ν * QAnalogue.qFactorial q (ν - s) *
              QAnalogue.qFactorial q j := by rw [h3, h4]
        _ = (QAnalogue.qBinom q ν j * QAnalogue.qFactorial q j * QAnalogue.qFactorial q (ν - j)) *
              (QAnalogue.qBinom q j s * QAnalogue.qFactorial q s * QAnalogue.qFactorial q (j - s)) *
              QAnalogue.qFactorial q (ν - s) := by rw [h1, h2]; ring
        _ = (QAnalogue.qBinom q ν j * QAnalogue.qBinom q j s) *
              (QAnalogue.qFactorial q s * QAnalogue.qFactorial q (j - s) *
                QAnalogue.qFactorial q (ν - j) * QAnalogue.qFactorial q j *
                QAnalogue.qFactorial q (ν - s)) := by ring
    exact mul_right_cancel₀
      (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hne1 hne2) hne3) hne4) hne5) hmul
  have hexp : s * (j - s + (ν - j)) + (j - s) * (ν - j) = j * (ν - j) + s * (j - s) := by
    zify [hsj, hjν]
    ring
  rw [hmult, hexp, pow_add, mul_inv]
  ring

/-- Mixed partial $q$-derivative verification
$\frac{\partial_q^2}{\partial_q z\,\partial_q y} F_{Y_{(k)}, Y_{(r)}}(y, z) =
f_{Y_{(k)}, Y_{(r)}}(y, z)$. -/
theorem qDeriv_qUniformKRCDF {q t y z : ℝ} (hq0 : 0 < q) (hq1 : q ≠ 1) (ht : t ≠ 0)
    (hy : y ≠ 0) (hz : z ≠ 0) {ν k r : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) (hrν : r ≤ ν) :
    qDeriv q (fun z' ↦ qDeriv q (fun y' ↦ qUniformKRCDF q t ν k r y' z') y) z =
      qUniformKRQDensity q t ν k r y z := by
  have hy_step : ∀ z' : ℝ, z' ≠ 0 →
      qDeriv q (fun y' ↦ qUniformKRCDF q t ν k r y' z') y =
        ∑ j ∈ Finset.Icc r ν,
          (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
              (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
                QAnalogue.qFactorial q (ν - j))) *
            (y ^ (k - 1) / t ^ j) *
            (z' ^ (j - k) * ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * z'))) *
            (∏ m : Fin (ν - j), (1 - z' / (q ^ (m : ℕ) * t))) := fun z' hz' ↦ by
    have hfun : (fun y' ↦ qUniformKRCDF q t ν k r y' z') = fun y' ↦
        ∑ j ∈ Finset.Icc r ν,
          (QAnalogue.qBinom q⁻¹ ν j * (z' ^ j / t ^ j) *
            ∏ m : Fin (ν - j), (1 - z' / (q ^ (m : ℕ) * t))) *
            qUniformOrderCDF q z' j k y' := by
      ext y'
      rw [qUniformKRCDF]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjν : j ≤ ν := (Finset.mem_Icc.mp hj).2
      rw [qUniformOrderCDF_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      have hsj : s ≤ j := (Finset.mem_Icc.mp hs).2
      rw [qMultinom_triple_eq_qBinom_mul hq0 hsj hjν,
        show t ^ j = t ^ s * t ^ (j - s) by rw [← pow_add, Nat.add_sub_of_le hsj],
        show z' ^ j = z' ^ s * z' ^ (j - s) by rw [← pow_add, Nat.add_sub_of_le hsj]]
      field_simp [pow_ne_zero s ht, pow_ne_zero (j - s) ht, pow_ne_zero s hz']
      simp only [mul_comm (q ^ _)]
      ring
    rw [hfun, QCalculus.qDeriv_fun_sum _ q _ hy]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjr : r ≤ j := (Finset.mem_Icc.mp hj).1
    have hjν : j ≤ ν := (Finset.mem_Icc.mp hj).2
    rw [QCalculus.qDeriv_const_mul q _ _ hy,
      qDeriv_qUniformOrderCDF hq0 hq1 hz' hy hk1 (by omega),
      qUniformOrderQDensity_eq hq0.ne' z' (by omega) y, qBinom_inv hq0.ne' hjν]
    have hbin_j := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q hjν
    have hfj_ne : QAnalogue.qFactorial q j ≠ 0 := (qFactorial_pos hq0.le j).ne'
    have hfnj_ne : QAnalogue.qFactorial q (ν - j) ≠ 0 := (qFactorial_pos hq0.le (ν - j)).ne'
    have hfk_ne : QAnalogue.qFactorial q (k - 1) ≠ 0 := (qFactorial_pos hq0.le (k - 1)).ne'
    have hfjk_ne : QAnalogue.qFactorial q (j - k) ≠ 0 := (qFactorial_pos hq0.le (j - k)).ne'
    have hbin_div : QAnalogue.qBinom q ν j =
        QAnalogue.qFactorial q ν / (QAnalogue.qFactorial q j * QAnalogue.qFactorial q (ν - j)) := by
      rw [eq_div_iff (mul_ne_zero hfj_ne hfnj_ne), ← mul_assoc]; exact hbin_j
    have hz1 : ((j : ℤ) * ((ν : ℤ) - (j : ℤ))) = ((j * (ν - j) : ℕ) : ℤ) := by
      zify [hjν]
    have hz2 : ((k : ℤ) * ((j : ℤ) - (k : ℤ))) = ((k * (j - k) : ℕ) : ℤ) := by
      zify [show k ≤ j by omega]
    rw [hbin_div, hz1, hz2, zpow_sub₀ hq0.ne', zpow_neg, zpow_natCast, zpow_natCast,
      show z' ^ j = z' ^ k * z' ^ (j - k) by rw [← pow_add, Nat.add_sub_of_le (by omega)]]
    have hq1_ne : q ^ (j * (ν - j)) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hq2_ne : q ^ (k * (j - k)) ≠ 0 := pow_ne_zero _ hq0.ne'
    have htj_ne : t ^ j ≠ 0 := pow_ne_zero _ ht
    have hzk_ne : z' ^ k ≠ 0 := pow_ne_zero _ hz'
    field_simp [hfj_ne, hfnj_ne, hfk_ne, hfjk_ne, hq1_ne, hq2_ne, htj_ne, hzk_ne]
    simp only [mul_comm (q ^ _)]
    ring
  have hcongr :
      qDeriv q (fun z' ↦ qDeriv q (fun y' ↦ qUniformKRCDF q t ν k r y' z') y) z =
        qDeriv q (fun z' ↦ ∑ j ∈ Finset.Icc r ν,
          (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
              (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
                QAnalogue.qFactorial q (ν - j))) *
            (y ^ (k - 1) / t ^ j) *
            (z' ^ (j - k) * ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * z'))) *
            (∏ m : Fin (ν - j), (1 - z' / (q ^ (m : ℕ) * t)))) z := by
    simp only [qDeriv_of_ne_zero hz, hy_step z hz, hy_step (q * z) (mul_ne_zero hq0.ne' hz)]
  rw [hcongr,
    QCalculus.qDeriv_fun_sum _ q _ hz]
  let U : ℕ → ℝ := fun j ↦
    if j ≤ ν then
      (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k - 1) *
            QAnalogue.qFactorial q (ν - j))) *
        (y ^ (k - 1) / t ^ j) * z ^ (j - k - 1) *
        (∏ i : Fin (j - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
        (∏ m : Fin (ν - j), (1 - z / (q ^ (m : ℕ) * t)))
    else 0
  have hstep : ∀ j : ℕ, r ≤ j → j ≤ ν →
      qDeriv q (fun z' ↦
        (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
            (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
              QAnalogue.qFactorial q (ν - j))) *
          (y ^ (k - 1) / t ^ j) *
          (z' ^ (j - k) * ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * z'))) *
          (∏ m : Fin (ν - j), (1 - z' / (q ^ (m : ℕ) * t)))) z = U j - U (j + 1) := by
    intro j hjr hjν
    have hfun : (fun z' ↦
        (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
            (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
              QAnalogue.qFactorial q (ν - j))) *
          (y ^ (k - 1) / t ^ j) *
          (z' ^ (j - k) * ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * z'))) *
          (∏ m : Fin (ν - j), (1 - z' / (q ^ (m : ℕ) * t)))) =
        fun z' ↦
          ((q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
              (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
                QAnalogue.qFactorial q (ν - j))) *
            (y ^ (k - 1) / t ^ j)) *
          ((fun u ↦ u ^ (j - k) * ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * u))) z' *
            (fun u ↦ ∏ m : Fin (ν - j), (1 - u / (q ^ (m : ℕ) * t))) z') := by
      ext z'; ring
    rw [hfun, QCalculus.qDeriv_const_mul q _ _ hz, QCalculus.qDeriv_mul q _ _ hz,
      qDeriv_pow_mul_prod_one_sub_div hq0 hq1 hz (show 1 ≤ j - k by omega)]
    have hfjk : QAnalogue.qFactorial q (j - k) =
        QAnalogue.qInt q (j - k) * QAnalogue.qFactorial q (j - k - 1) := by
      conv_lhs => rw [show j - k = (j - k - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
      congr 2; omega
    have hUj : U j = (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
        (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k - 1) *
          QAnalogue.qFactorial q (ν - j))) *
        (y ^ (k - 1) / t ^ j) * z ^ (j - k - 1) *
        (∏ i : Fin (j - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
        (∏ m : Fin (ν - j), (1 - z / (q ^ (m : ℕ) * t))) := by
      simp only [U, hjν, ↓reduceIte]
    by_cases hj_eq : j = ν
    · subst hj_eq
      have hUsucc : U (j + 1) = 0 := by simp [U]
      have hprod0 : (fun u : ℝ ↦ ∏ m : Fin (j - j), (1 - u / (q ^ (m : ℕ) * t))) =
          fun _ ↦ (1 : ℝ) := by
        ext u; simp
      rw [hUj, hUsucc, sub_zero, hprod0, qDeriv_const, mul_zero, add_zero, hfjk]
      have hne1 : QAnalogue.qFactorial q (k - 1) ≠ 0 := (qFactorial_pos hq0.le (k - 1)).ne'
      have hne2 : QAnalogue.qFactorial q (j - k - 1) ≠ 0 := (qFactorial_pos hq0.le (j - k - 1)).ne'
      have hne3 : QAnalogue.qFactorial q (j - j) ≠ 0 := (qFactorial_pos hq0.le (j - j)).ne'
      have hne4 : QAnalogue.qInt q (j - k) ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
      field_simp [hne1, hne2, hne3, hne4, pow_ne_zero j ht]
      simp only [mul_comm (q ^ _)]
    · have hjlt : j < ν := Nat.lt_of_le_of_ne hjν hj_eq
      have hUsucc : U (j + 1) =
          (q ^ (-(((j + 1 : ℕ) : ℤ) * ((ν : ℤ) - ((j + 1 : ℕ) : ℤ))) -
              (k : ℤ) * (((j + 1 : ℕ) : ℤ) - (k : ℤ))) *
              QAnalogue.qFactorial q ν /
            (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j + 1 - k - 1) *
              QAnalogue.qFactorial q (ν - (j + 1)))) *
          (y ^ (k - 1) / t ^ (j + 1)) * z ^ (j + 1 - k - 1) *
          (∏ i : Fin (j + 1 - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
          (∏ m : Fin (ν - (j + 1)), (1 - z / (q ^ (m : ℕ) * t))) := by
        simp only [U, show j + 1 ≤ ν by omega, ↓reduceIte]
      rw [hUj, hUsucc, qDeriv_prod_one_sub_div hq0 hq1 ht hz (show 1 ≤ ν - j by omega)]
      have hfnj : QAnalogue.qFactorial q (ν - j) =
          QAnalogue.qInt q (ν - j) * QAnalogue.qFactorial q (ν - j - 1) := by
        conv_lhs => rw [show ν - j = (ν - j - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
        congr 2; omega
      have hsub_eq : ν - j - 1 = ν - (j + 1) := by omega
      rw [hsub_eq] at hfnj
      have hshift_prod : ((q * z) ^ (j - k) *
          ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * (q * z)))) =
          q ^ (j - k) * z ^ (j - k) *
            ∏ i : Fin (j - k), (1 - y / (q ^ ((i : ℕ) + 1) * z)) := by
        rw [mul_pow]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [pow_succ']; ring
      have hexp_z : (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) + ((j - k : ℕ) : ℤ) -
          ((ν - (j + 1) : ℕ) : ℤ) =
          -(((j + 1 : ℕ) : ℤ) * ((ν : ℤ) - ((j + 1 : ℕ) : ℤ))) -
            (k : ℤ) * (((j + 1 : ℕ) : ℤ) - (k : ℤ)) := by
        zify [hjlt, show j + 1 ≤ ν by omega, show k ≤ j by omega]
        ring
      have hpow_z : q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * q ^ (j - k) /
          q ^ (ν - (j + 1)) =
          q ^ (-(((j + 1 : ℕ) : ℤ) * ((ν : ℤ) - ((j + 1 : ℕ) : ℤ))) -
            (k : ℤ) * (((j + 1 : ℕ) : ℤ) - (k : ℤ))) := by
        rw [← zpow_natCast q (j - k), ← zpow_natCast q (ν - (j + 1)), ← zpow_add₀ hq0.ne',
          ← zpow_sub₀ hq0.ne', hexp_z]
      have hne1 : QAnalogue.qFactorial q (k - 1) ≠ 0 := (qFactorial_pos hq0.le (k - 1)).ne'
      have hne2 : QAnalogue.qFactorial q (j - k - 1) ≠ 0 := (qFactorial_pos hq0.le (j - k - 1)).ne'
      have hne3 : QAnalogue.qFactorial q (ν - j) ≠ 0 := (qFactorial_pos hq0.le (ν - j)).ne'
      have hne4 : QAnalogue.qFactorial q (j - k) ≠ 0 := (qFactorial_pos hq0.le (j - k)).ne'
      have hne5 : QAnalogue.qFactorial q (ν - (j + 1)) ≠ 0 :=
        (qFactorial_pos hq0.le (ν - (j + 1))).ne'
      have hne6 : QAnalogue.qInt q (j - k) ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
      have hne7 : QAnalogue.qInt q (ν - j) ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
      have ht1 : ((q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
            QAnalogue.qFactorial q (ν - j))) *
          (y ^ (k - 1) / t ^ j)) *
          (QAnalogue.qInt q (j - k) * z ^ (j - k - 1) *
            (∏ i : Fin (j - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
            ∏ m : Fin (ν - j), (1 - z / (q ^ (m : ℕ) * t))) =
          (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
            (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k - 1) *
              QAnalogue.qFactorial q (ν - j))) *
            (y ^ (k - 1) / t ^ j) * z ^ (j - k - 1) *
            (∏ i : Fin (j - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
            ∏ m : Fin (ν - j), (1 - z / (q ^ (m : ℕ) * t)) := by
        rw [hfjk]
        field_simp [hne1, hne2, hne3, hne6, pow_ne_zero j ht]
        simp only [mul_comm (q ^ _)]
      have hprod_jk : (∏ i : Fin (j + 1 - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) =
          ∏ i : Fin (j - k), (1 - y / (q ^ ((i : ℕ) + 1) * z)) := by
        refine Finset.prod_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ _ ↦ Finset.mem_univ _)
          (fun a _ b _ h ↦ Fin.ext (Fin.mk.inj h))
          (fun b _ ↦ ⟨⟨b.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
          (fun _ _ ↦ rfl)
      have ht2 : ((q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
            QAnalogue.qFactorial q (ν - j))) *
          (y ^ (k - 1) / t ^ j)) *
          (((q * z) ^ (j - k) * ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * (q * z)))) *
            (-(QAnalogue.qInt q (ν - j) / (q ^ (ν - j - 1) * t)) *
              ∏ m : Fin (ν - j - 1), (1 - z / (q ^ (m : ℕ) * t)))) =
          -((q ^ (-(((j + 1 : ℕ) : ℤ) * ((ν : ℤ) - ((j + 1 : ℕ) : ℤ))) -
              (k : ℤ) * (((j + 1 : ℕ) : ℤ) - (k : ℤ))) *
              QAnalogue.qFactorial q ν /
              (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j + 1 - k - 1) *
                QAnalogue.qFactorial q (ν - (j + 1)))) *
            (y ^ (k - 1) / t ^ (j + 1)) * z ^ (j + 1 - k - 1) *
            (∏ i : Fin (j + 1 - k - 1), (1 - y / (q ^ ((i : ℕ) + 1) * z))) *
            ∏ m : Fin (ν - (j + 1)), (1 - z / (q ^ (m : ℕ) * t))) := by
        rw [hshift_prod, hsub_eq, hfnj, pow_succ t j, ← hpow_z, hprod_jk,
          show j + 1 - k - 1 = j - k by omega]
        field_simp [hne1, hne4, hne5, hne7, pow_ne_zero j ht, ht,
          pow_ne_zero (ν - (j + 1)) hq0.ne']
        simp only [mul_comm (q ^ _)]
        ring
      rw [mul_add, ht1, ht2, ← sub_eq_add_neg]
  have hbij : (∑ j ∈ Finset.Icc r ν, qDeriv q (fun z' ↦
      (q ^ (-((j : ℤ) * (ν - j)) - (k : ℤ) * (j - k)) * QAnalogue.qFactorial q ν /
          (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (j - k) *
            QAnalogue.qFactorial q (ν - j))) *
        (y ^ (k - 1) / t ^ j) *
        (z' ^ (j - k) * ∏ i : Fin (j - k), (1 - y / (q ^ (i : ℕ) * z'))) *
        (∏ m : Fin (ν - j), (1 - z' / (q ^ (m : ℕ) * t)))) z) =
      ∑ m ∈ Finset.range (ν + 1 - r), (U (r + m) - U (r + (m + 1))) := by
    refine Finset.sum_bij (fun j hj ↦ j - r)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun a ha b hb h ↦ by
        have := Finset.mem_Icc.mp ha; have := Finset.mem_Icc.mp hb; omega)
      (fun m hm ↦ ⟨r + m, Finset.mem_coe.mpr
        (Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hm; omega⟩),
        Nat.add_sub_cancel_left r m⟩)
      (fun j hj ↦ ?_)
    have hmem := Finset.mem_Icc.mp hj
    rw [hstep j hmem.1 hmem.2, Nat.add_sub_of_le hmem.1, show r + (j - r + 1) = j + 1 by omega]
  rw [hbij, Finset.sum_range_sub' (fun m ↦ U (r + m)) (ν + 1 - r), add_zero,
    show r + (ν + 1 - r) = ν + 1 by omega]
  have hUnu1 : U (ν + 1) = 0 := by simp [U]
  have hUr : U r = qUniformKRQDensity q t ν k r y z := by
    simp only [U, hrν, ↓reduceIte, qUniformKRQDensity]
  rw [hUnu1, sub_zero, hUr]

/-- Double Jackson $q$-integral $\int_0^t \int_0^{q^{r-k} z} f_{Y_{(k)}, Y_{(r)}}(y, z)
\,d_q y\,d_q z = 1$ (`Vamvakari.tex` line 943). -/
theorem jacksonIntegral_qUniformKRQDensity {q t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ht : t ≠ 0)
    {ν k r : ℕ} (hk1 : 1 ≤ k) (hkr : k < r) (hrν : r ≤ ν) :
    jacksonIntegral q
        (fun z ↦ jacksonIntegral q (fun y ↦ qUniformKRQDensity q t ν k r y z)
          (q ^ (r - k) * z)) t = 1 := by
  obtain ⟨C, hC_def⟩ : ∃ C : ℝ, C =
      q ^ (-((r : ℤ) * (ν - r)) - (k : ℤ) * (r - k)) * QAnalogue.qFactorial q ν /
        (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (r - k - 1) *
          QAnalogue.qFactorial q (ν - r)) := ⟨_, rfl⟩
  obtain ⟨S_y, hSy_def⟩ : ∃ S_y : ℝ, S_y = ∑ m ∈ Finset.range ((r - k - 1) + 1),
      (-1 : ℝ) ^ m * (q ^ (m.choose 2 + m * (r - k - 1 - m)))⁻¹ *
        QAnalogue.qBinom q (r - k - 1) m *
        (q ^ ((r - k) * (k + m)) / (q ^ m * QAnalogue.qInt q (k + m))) := ⟨_, rfl⟩
  have hinner : ∀ z : ℝ,
      jacksonIntegral q (fun y ↦ qUniformKRQDensity q t ν k r y z) (q ^ (r - k) * z) =
        (C * S_y / t ^ r) * (z ^ (r - 1) * ∏ m : Fin (ν - r), (1 - z / (q ^ (m : ℕ) * t))) := by
    intro z
    by_cases hz : z = 0
    · subst hz
      simp [jacksonIntegral_def, zero_pow (show r - 1 ≠ 0 by omega)]
    · obtain ⟨a, ha⟩ : ∃ a : ℕ → ℝ, a = fun m ↦
          C * (1 / t ^ r) * z ^ (r - k - 1) *
            (∏ l : Fin (ν - r), (1 - z / (q ^ (l : ℕ) * t))) *
            ((-1 : ℝ) ^ m * (q ^ (m.choose 2 + m * (r - k - 1 - m)))⁻¹ *
              QAnalogue.qBinom q (r - k - 1) m / (q ^ m * z ^ m)) := ⟨_, rfl⟩
      have hfun : (fun y ↦ qUniformKRQDensity q t ν k r y z) =
          fun y ↦ ∑ m ∈ Finset.range ((r - k - 1) + 1), a m * y ^ (k - 1 + m) := by
        ext y
        rw [qUniformKRQDensity, prod_fin_one_sub_div_shift hq0.ne' z y (r - k - 1),
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [ha, hC_def]; dsimp only
        rw [div_pow, mul_pow, pow_add y (k - 1) m]
        ring
      have hlin := jacksonIntegral_finset_sum (Finset.range ((r - k - 1) + 1)) q
        (fun m u ↦ a m * u ^ (k - 1 + m)) (q ^ (r - k) * z) fun m _ ↦
          ((summable_pow_mul_pow hq0 hq1 (k - 1 + m) (q ^ (r - k) * z)).mul_left (a m)).congr
            fun n ↦ by ring
      rw [hfun, hlin]
      simp_rw [jacksonIntegral_const_mul, jacksonIntegral_pow hq0 hq1]
      rw [hSy_def, div_mul_eq_mul_div, mul_assoc C, Finset.sum_mul, Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ r - k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [show k - 1 + m + 1 = k + m by omega, mul_pow, ← pow_mul]
      have hz_pow : z ^ (r - k - 1) / z ^ m * z ^ (k + m) = z ^ (r - 1) := by
        have h1 : z ^ (r - k - 1) = z ^ m * z ^ (r - k - 1 - m) := by
          rw [← pow_add, Nat.add_sub_of_le hmle]
        have h2 : z ^ (r - k - 1 - m) * z ^ (k + m) = z ^ (r - 1) := by
          rw [← pow_add, show r - k - 1 - m + (k + m) = r - 1 by omega]
        rw [h1, mul_div_cancel_left₀ _ (pow_ne_zero m hz), h2]
      have hqm_ne : q ^ m ≠ 0 := pow_ne_zero m hq0.ne'
      have hqik_ne : QAnalogue.qInt q (k + m) ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
      rw [ha]; dsimp only
      calc
        C * (1 / t ^ r) * z ^ (r - k - 1) *
            (∏ l : Fin (ν - r), (1 - z / (q ^ (l : ℕ) * t))) *
            ((-1 : ℝ) ^ m * (q ^ (m.choose 2 + m * (r - k - 1 - m)))⁻¹ *
              QAnalogue.qBinom q (r - k - 1) m / (q ^ m * z ^ m)) *
            (q ^ ((r - k) * (k + m)) * z ^ (k + m) / QAnalogue.qInt q (k + m))
          = C * ((-1 : ℝ) ^ m * (q ^ (m.choose 2 + m * (r - k - 1 - m)))⁻¹ *
              QAnalogue.qBinom q (r - k - 1) m *
              (q ^ ((r - k) * (k + m)) / (q ^ m * QAnalogue.qInt q (k + m)))) *
              (z ^ (r - k - 1) / z ^ m * z ^ (k + m)) *
              (∏ l : Fin (ν - r), (1 - z / (q ^ (l : ℕ) * t))) / t ^ r := by
            field_simp [hqm_ne, hqik_ne, pow_ne_zero m hz, pow_ne_zero r ht]
            simp only [mul_comm (q ^ _)]
            ring
        _ = _ := by rw [hz_pow]; ring
  have hSy_val : S_y = q ^ (k * (r - k)) *
      (QAnalogue.qFactorial q (k - 1) * QAnalogue.qFactorial q (r - k - 1) /
        QAnalogue.qFactorial q (r - 1)) := by
    have hsum : S_y = (q ^ k / QAnalogue.qInt q k) *
        ∑ m ∈ Finset.range ((r - k - 1) + 1),
          (-1 : ℝ) ^ m * QAnalogue.qBinom q (r - k - 1) m *
            q ^ (((m + 1).choose 2 : ℤ) + ((r - k - 1 : ℕ) : ℤ) * (k : ℤ)) *
            (QAnalogue.qInt q k / QAnalogue.qInt q (k + m)) := by
      rw [hSy_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      have hmle : m ≤ r - k - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hch : (m + 1).choose 2 = m.choose 2 + m := by
        rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
      have hch2 : 2 * m.choose 2 = m * (m - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
      have hnat : (m + 1).choose 2 + (r - k - 1) * k +
          (m.choose 2 + m * (r - k - 1 - m) + m + k) = (r - k) * (k + m) := by
        have h1 : (m + 1).choose 2 + m.choose 2 = m * m := by
          rcases m with _ | m
          · simp
          · simp only [Nat.add_sub_cancel] at hch2
            have hstep : (m + 1 + 1).choose 2 = (m + 1).choose 2 + (m + 1) := by
              rw [Nat.choose_succ_succ, Nat.choose_one_right, add_comm]
            linarith
        have h2 : m * m + m * (r - k - 1 - m) = m * (r - k - 1) := by
          rw [← Nat.mul_add, Nat.add_sub_of_le hmle]
        have h3 : m * (r - k - 1) + m = m * (r - k) := by
          conv_rhs => rw [show r - k = (r - k - 1) + 1 by omega]
          ring
        have h4 : (r - k - 1) * k + k = (r - k) * k := by
          conv_rhs => rw [show r - k = (r - k - 1) + 1 by omega]
          ring
        calc
          (m + 1).choose 2 + (r - k - 1) * k + (m.choose 2 + m * (r - k - 1 - m) + m + k)
            = ((m * m + m * (r - k - 1 - m)) + m) + ((r - k - 1) * k + k) := by linarith
          _ = m * (r - k) + (r - k) * k := by rw [h2, h3, h4]
          _ = (r - k) * (k + m) := by ring
      have hexp : (((m + 1).choose 2 : ℤ) + ((r - k - 1 : ℕ) : ℤ) * (k : ℤ)) +
          ((m.choose 2 + m * (r - k - 1 - m) + m + k : ℕ) : ℤ) =
          (((r - k) * (k + m) : ℕ) : ℤ) := by
        zify at hnat
        push_cast at hnat ⊢
        linarith
      have hpow_rel : q ^ (((m + 1).choose 2 : ℤ) + ((r - k - 1 : ℕ) : ℤ) * (k : ℤ)) *
          (q ^ (m.choose 2 + m * (r - k - 1 - m)) * q ^ m * q ^ k) =
          q ^ ((r - k) * (k + m)) := by
        have hprod : q ^ (m.choose 2 + m * (r - k - 1 - m)) * q ^ m * q ^ k =
            q ^ ((m.choose 2 + m * (r - k - 1 - m) + m + k : ℕ) : ℤ) := by
          rw [zpow_natCast, pow_add, pow_add]; ring
        rw [hprod, ← zpow_add₀ hq0.ne', hexp, zpow_natCast]
      have hq1_ne : q ^ (m.choose 2 + m * (r - k - 1 - m)) ≠ 0 := pow_ne_zero _ hq0.ne'
      have hqm_ne : q ^ m ≠ 0 := pow_ne_zero _ hq0.ne'
      have hqk_ne : q ^ k ≠ 0 := pow_ne_zero _ hq0.ne'
      have hqik_ne : QAnalogue.qInt q (k + m) ≠ 0 := (qInt_pos hq0.le (by omega)).ne'
      have hqik0_ne : QAnalogue.qInt q k ≠ 0 := (qInt_pos hq0.le hk1).ne'
      rw [← hpow_rel]
      field_simp [hq1_ne, hqm_ne, hqk_ne, hqik_ne, hqik0_ne]
    rw [hsum, sum_neg_one_pow_qBinom_div_qInt_inv hq0 hq1.ne (r - k - 1) hk1,
      show k + (r - k - 1) = r - 1 by omega,
      qBinom_inv hq0.ne' (show r - k - 1 ≤ r - 1 by omega),
      show r - 1 - (r - k - 1) = k by omega, mul_inv, inv_inv]
    have hpow_k : q ^ k * q ^ ((r - k - 1) * k) = q ^ (k * (r - k)) := by
      rw [← pow_add, show k + (r - k - 1) * k = k * (r - k) by
        zify [show k ≤ r by omega, show 1 ≤ r - k by omega]; ring]
    have hbin := QAnalogue.qBinom_mul_qFactorial_mul_qFactorial q (show r - k - 1 ≤ r - 1 by omega)
    rw [show r - 1 - (r - k - 1) = k by omega] at hbin
    have hfk : QAnalogue.qFactorial q k =
        QAnalogue.qInt q k * QAnalogue.qFactorial q (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega, QAnalogue.qFactorial_succ, mul_comm]
      congr 2; omega
    have hbin_ne : QAnalogue.qBinom q (r - 1) (r - k - 1) ≠ 0 := by
      intro h0
      rw [h0, zero_mul, zero_mul] at hbin
      exact (qFactorial_pos hq0.le (r - 1)).ne' hbin.symm
    have hfr1_ne : QAnalogue.qFactorial q (r - 1) ≠ 0 := (qFactorial_pos hq0.le (r - 1)).ne'
    have hqi_ne : QAnalogue.qInt q k ≠ 0 := (qInt_pos hq0.le hk1).ne'
    field_simp [hbin_ne, hfr1_ne, hqi_ne]
    rw [hpow_k, ← hbin, hfk]
    ring
  have hCSy : C * S_y = (q ^ (r * (ν - r)))⁻¹ *
      (QAnalogue.qFactorial q ν /
        (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r))) := by
    have hz1 : ((r : ℤ) * ((ν : ℤ) - (r : ℤ))) = ((r * (ν - r) : ℕ) : ℤ) := by
      zify [hrν]
    have hz2 : ((k : ℤ) * ((r : ℤ) - (k : ℤ))) = ((k * (r - k) : ℕ) : ℤ) := by
      zify [show k ≤ r by omega]
    rw [hC_def, hSy_val, hz1, hz2, zpow_sub₀ hq0.ne', zpow_neg, zpow_natCast, zpow_natCast]
    have hne1 : QAnalogue.qFactorial q (k - 1) ≠ 0 := (qFactorial_pos hq0.le (k - 1)).ne'
    have hne2 : QAnalogue.qFactorial q (r - k - 1) ≠ 0 :=
      (qFactorial_pos hq0.le (r - k - 1)).ne'
    have hne3 : QAnalogue.qFactorial q (ν - r) ≠ 0 := (qFactorial_pos hq0.le (ν - r)).ne'
    have hne4 : QAnalogue.qFactorial q (r - 1) ≠ 0 := (qFactorial_pos hq0.le (r - 1)).ne'
    have hq1_ne : q ^ (r * (ν - r)) ≠ 0 := pow_ne_zero _ hq0.ne'
    have hq2_ne : q ^ (k * (r - k)) ≠ 0 := pow_ne_zero _ hq0.ne'
    field_simp [hne1, hne2, hne3, hne4, hq1_ne, hq2_ne]
  simp_rw [hinner, hCSy]
  have hz_fun : (fun z ↦ ((q ^ (r * (ν - r)))⁻¹ *
      (QAnalogue.qFactorial q ν /
        (QAnalogue.qFactorial q (r - 1) * QAnalogue.qFactorial q (ν - r))) /
      t ^ r) * (z ^ (r - 1) * ∏ m : Fin (ν - r), (1 - z / (q ^ (m : ℕ) * t)))) =
      qUniformOrderQDensity q t ν r := by
    ext z
    rw [qUniformOrderQDensity_eq hq0.ne' t hrν z]
    ring
  rw [hz_fun, jacksonIntegral_qUniformOrderQDensity hq0 hq1 ht (show 1 ≤ r by omega) hrν]

end KRQUniform

end Papers.arxiv_2311_12634
