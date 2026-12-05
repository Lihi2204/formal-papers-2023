module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renrong Mao, Ernest X.W. Xia, "A proof of a
   conjecture of Mao on Beck's partition statistics modulo 8", arXiv:2307.09853,
   https://arxiv.org/abs/2307.09853, DOI: https://doi.org/10.1016/j.jmaa.2023.127837. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_09853/README.md.
-/

public import Papers.arxiv_2307_09853.MOmegaModEight

/-!
# Product and Generalized Lambert Identities (`\eqref{j1}`, `\eqref{x4}`, `\eqref{x22}`)

Proves the product/theta identity `\eqref{j1}` (`main.tex` line 540) and the generalized Lambert
series evaluations `\eqref{x4}` (`main.tex` line 542) and `\eqref{x22}` (`main.tex` line 550)
via `chan_genchan`.

## Main declarations

* `Papers.arxiv_2307_09853.q_mul_bracket_neg_two_sub_neg_six`,
  `Papers.arxiv_2307_09853.bracket_neg_six_sub_two_eq`:
  product identity `\eqref{j1}`.
* `Papers.arxiv_2307_09853.xlam_neg_q12_q16`: evaluation `\eqref{x4}` for $X(-q^{12}; q^{16})$.
* `Papers.arxiv_2307_09853.xlam_q22_q16`: evaluation `\eqref{x22}` for $X(q^{22}; q^{16})$.

## Source correspondence

`main.tex`: Lemma in Section 3 (`\eqref{j1}`–`\eqref{x22}`,
lines 537–599).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Order, Nonvanishing, and Zero-Value Helpers -/

section Helpers

private lemma orderTop_pow_pos {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    {m : ℕ} (hm : 0 < m) : 0 < (q ^ m).orderTop := by
  by_cases hq0 : q = 0
  · simp [hq0, hm.ne']
  · exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑m)).trans_le (orderTop_pow_ge_nat hq0 hq m)

private lemma order_zpow_eq {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (n : ℤ) :
    (q ^ n).order = n * q.order := by
  cases n with
  | ofNat k =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.order_pow, nsmul_eq_mul]
  | negSucc k =>
    have hinv : q ^ Int.negSucc k * q ^ (k + 1) = 1 := by
      rw [zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero (k + 1) hq0)]
    have hmul := congrArg HahnSeries.order hinv
    rw [HahnSeries.order_mul (zpow_ne_zero _ hq0) (pow_ne_zero _ hq0),
      HahnSeries.order_pow, HahnSeries.order_one, nsmul_eq_mul] at hmul
    have h1 : (q ^ Int.negSucc k).order = -((k + 1 : ℕ) : ℤ) * q.order := by linarith
    rw [h1, Int.negSucc_eq]
    push_cast
    ring

private lemma two_ne_zero_laurent {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) :
    (2 : K⸨X⸩) ≠ 0 := by
  intro h0
  apply h2
  have hC : (HahnSeries.C (2 : K) : K⸨X⸩) = 0 := by simpa only [map_ofNat] using h0
  have hc := congrArg (fun f : K⸨X⸩ ↦ f.coeff 0) hC
  simpa [HahnSeries.C_apply, HahnSeries.coeff_single_same, HahnSeries.coeff_zero] using hc

private lemma pm_zpow_ne_zpow_of_not_dvd {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {s : K⸨X⸩} (hs : s = 1 ∨ s = -1)
    {k : ℤ} {m : ℕ} (hnd : ¬ (m : ℤ) ∣ k) (n : ℤ) :
    s * q ^ k ≠ (q ^ m) ^ n := by
  intro h
  have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs_ord : s.order = 0 := by rcases hs with rfl | rfl <;> simp [HahnSeries.order_neg]
  have hord := congrArg HahnSeries.order h
  rw [HahnSeries.order_mul hs0 (zpow_ne_zero k hq0), hs_ord, zero_add, order_zpow_eq hq0,
    ← zpow_natCast, ← zpow_mul, order_zpow_eq hq0] at hord
  have heq : k = (m : ℤ) * n := mul_right_cancel₀ hqo.ne' hord
  exact hnd ⟨n, heq⟩

private lemma neg_pow_ne_self_zpow {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {m : ℕ} (hm : 0 < m) (n : ℤ) :
    -(q ^ m) ≠ (q ^ m) ^ n := by
  intro h
  have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
  have hqm0 : q ^ m ≠ 0 := pow_ne_zero m hq0
  have hord := congrArg HahnSeries.order h
  rw [HahnSeries.order_neg, ← zpow_natCast, ← zpow_mul, order_zpow_eq hq0,
    order_zpow_eq hq0] at hord
  have hmn : (m : ℤ) = (m : ℤ) * n := mul_right_cancel₀ hqo.ne' hord
  have hn1 : n = 1 := mul_left_cancel₀ (by positivity : (m : ℤ) ≠ 0) (by linarith)
  subst hn1
  rw [zpow_one] at h
  have h2q : (2 : K⸨X⸩) * q ^ m = 0 := by linear_combination -h
  rcases mul_eq_zero.mp h2q with h20 | hqm0'
  · exact two_ne_zero_laurent h2 h20
  · exact hqm0 hqm0'

private lemma jSeries_zero {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) :
    jSeries m (0 : K⸨X⸩) = 1 := by
  rw [jSeries_def, zero_pow hm.ne', qPochInf_zero_left]

private lemma qBracket_zero_zero {K : Type*} [Field K] : qBracket (0 : K⸨X⸩) 0 = 1 := by
  rw [qBracket_def, zero_div, qPochInf_zero_left, mul_one]

end Helpers

/-! ### Section 2: Lemma `\eqref{j1}`, `\eqref{x4}`, and `\eqref{x22}` -/

section LemmaJ1AndXlam

/-- **Product identity `\eqref{j1}`** (`main.tex` line 540):
$q[-q^2; q^{16}]_\infty - [-q^6; q^{16}]_\infty =
-\frac{[q^2, q^4, q^4, q^6, q^8; q^{16}]_\infty J_1 J_{16}}{J_2^2}$
for `0 < q.orderTop`. -/
theorem q_mul_bracket_neg_two_sub_neg_six {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    q * qBracket (-q ^ 2) (q ^ 16) - qBracket (-q ^ 6) (q ^ 16) =
      -(qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) ^ 2 *
          qBracket (q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16) *
          jSeries 1 q * jSeries 16 q / jSeries 2 q ^ 2) := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [qBracket_zero_zero, jSeries_zero]
  have hnq : 0 < (-q).orderTop := by rwa [orderTop_neg]
  have hj1 : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hj1n : jSeries 1 (-q) ≠ 0 := jSeries_ne_zero one_pos hnq
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hj16 : jSeries 16 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have hzp := j16_div_j2_sq_mul_bracket_add_eq_inv_j1 hnq
  rw [jSeries_def 16, show (-q) ^ 16 = q ^ 16 by ring, ← jSeries_def,
    jSeries_def 2, show (-q) ^ 2 = q ^ 2 by ring, ← jSeries_def,
    show (-q) ^ 6 = q ^ 6 by ring, neg_mul] at hzp
  have h1n : jSeries 1 q * jSeries 1 (-q) =
      qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) * jSeries 2 q ^ 2 := by
    have h1 : jSeries 1 q = qPochInf q (q ^ 2) * jSeries 2 q := by
      rw [jSeries_def, jSeries_def, pow_one, qPochInf_even_odd_split q hq, ← sq]
    have hm : qPochInf q (q ^ 2) * qPochInf (-q) (q ^ 2) = qPochInf (q ^ 2) (q ^ 4) := by
      simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using
        qPochInf_mul_qPochInf_neg q (orderTop_pow_pos hq (by omega : 0 < 2))
    have hs4 : qPochInf (q ^ 2) (q ^ 4) =
        qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) := by
      rw [qPochInf_mod_split (q ^ 2) (orderTop_pow_pos hq (by omega : 0 < 4)) (by omega : 0 < 4),
        show Finset.range 4 = {0, 1, 2, 3} from by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      rw [show (q ^ 4) ^ 4 = q ^ 16 by ring, pow_zero, pow_one, mul_one,
        show q ^ 2 * q ^ 4 = q ^ 6 by ring,
        show q ^ 2 * (q ^ 4) ^ 2 = q ^ 10 by ring,
        show q ^ 2 * (q ^ 4) ^ 3 = q ^ 14 by ring,
        qBracket_def, qBracket_def,
        show q ^ 16 / q ^ 2 = q ^ 14 by rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add],
        show q ^ 16 / q ^ 6 = q ^ 10 by rw [div_eq_iff (pow_ne_zero 6 hq0), ← pow_add]]
      ring
    rw [jSeries_one_neg_eq_qPochInf_mul_jSeries_two hq, h1]
    calc (qPochInf q (q ^ 2) * jSeries 2 q) * (qPochInf (-q) (q ^ 2) * jSeries 2 q)
        = (qPochInf q (q ^ 2) * qPochInf (-q) (q ^ 2)) * jSeries 2 q ^ 2 := by ring
      _ = _ := by rw [hm, hs4]
  have hj2sq : jSeries 2 q ^ 2 =
      qBracket (q ^ 2) (q ^ 16) ^ 2 * qBracket (q ^ 4) (q ^ 16) ^ 2 *
        qBracket (q ^ 6) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) * jSeries 16 q ^ 2 := by
    have hj2_1 : jSeries 2 q =
        qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) * qBracket (q ^ 6) (q ^ 16) *
          qPochInf (q ^ 8) (q ^ 16) * jSeries 16 q := by
      rw [jSeries_def, qPochInf_mod_split (q ^ 2) (orderTop_pow_pos hq (by omega : 0 < 2))
        (by omega : 0 < 8), show Finset.range 8 = {0, 1, 2, 3, 4, 5, 6, 7} from by decide]
      simp only [Finset.mem_insert, Finset.mem_singleton, OfNat.zero_ne_ofNat,
        Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.prod_insert, Finset.prod_singleton]
      rw [show (q ^ 2) ^ 8 = q ^ 16 by ring, pow_zero, mul_one, pow_one,
        show q ^ 2 * q ^ 2 = q ^ 4 by ring,
        show q ^ 2 * (q ^ 2) ^ 2 = q ^ 6 by ring,
        show q ^ 2 * (q ^ 2) ^ 3 = q ^ 8 by ring,
        show q ^ 2 * (q ^ 2) ^ 4 = q ^ 10 by ring,
        show q ^ 2 * (q ^ 2) ^ 5 = q ^ 12 by ring,
        show q ^ 2 * (q ^ 2) ^ 6 = q ^ 14 by ring,
        show q ^ 2 * (q ^ 2) ^ 7 = q ^ 16 by ring,
        ← jSeries_def 16 q, qBracket_def, qBracket_def, qBracket_def,
        show q ^ 16 / q ^ 2 = q ^ 14 by rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add],
        show q ^ 16 / q ^ 4 = q ^ 12 by rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add],
        show q ^ 16 / q ^ 6 = q ^ 10 by rw [div_eq_iff (pow_ne_zero 6 hq0), ← pow_add]]
      ring
    have hb8 : qBracket (q ^ 8) (q ^ 16) = qPochInf (q ^ 8) (q ^ 16) ^ 2 := by
      rw [qBracket_def,
        show q ^ 16 / q ^ 8 = q ^ 8 by rw [div_eq_iff (pow_ne_zero 8 hq0), ← pow_add], sq]
    rw [hj2_1, hb8]
    ring
  have hsub : qBracket (-q ^ 6) (q ^ 16) - q * qBracket (-q ^ 2) (q ^ 16) =
      jSeries 2 q ^ 2 / (jSeries 16 q * jSeries 1 (-q)) := by
    field_simp [hj2, hj16, hj1n] at hzp ⊢
    linear_combination hzp
  have hpos : qBracket (-q ^ 6) (q ^ 16) - q * qBracket (-q ^ 2) (q ^ 16) =
      qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) ^ 2 *
        qBracket (q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16) *
        jSeries 1 q * jSeries 16 q / jSeries 2 q ^ 2 := by
    rw [hsub]
    field_simp [hj2, hj16, hj1n]
    calc jSeries 2 q ^ 4 = (jSeries 2 q ^ 2) * jSeries 2 q ^ 2 := by ring
      _ = (qBracket (q ^ 2) (q ^ 16) ^ 2 * qBracket (q ^ 4) (q ^ 16) ^ 2 *
            qBracket (q ^ 6) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) *
            jSeries 16 q ^ 2) * jSeries 2 q ^ 2 := by rw [← hj2sq]
      _ = qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) ^ 2 *
            qBracket (q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16) * jSeries 16 q ^ 2 *
            (jSeries 1 q * jSeries 1 (-q)) := by rw [h1n]; ring
      _ = _ := by ring
  linear_combination -hpos

/-- Positive-sign rearrangement of `\eqref{j1}` (`main.tex` line 540). -/
theorem bracket_neg_six_sub_two_eq {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    qBracket (-q ^ 6) (q ^ 16) - q * qBracket (-q ^ 2) (q ^ 16) =
      qBracket (q ^ 2) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) ^ 2 *
        qBracket (q ^ 6) (q ^ 16) * qBracket (q ^ 8) (q ^ 16) *
        jSeries 1 q * jSeries 16 q / jSeries 2 q ^ 2 := by
  linear_combination -(q_mul_bracket_neg_two_sub_neg_six hq)

private lemma xlam_neg_pow_shift16 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) {s : K⸨X⸩} (hs : s = 1 ∨ s = -1)
    {k : ℤ} (hnd : ¬ (16 : ℤ) ∣ k) :
    Xlam (s * q ^ (k + 16)) (q ^ 16) = -Xlam (s * q ^ (-k)) (q ^ 16) := by
  have hq16 : 0 < (q ^ 16).orderTop := orderTop_pow_pos hq (by omega : 0 < 16)
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hne0 : s * q ^ k ≠ 0 := mul_ne_zero hs0 (zpow_ne_zero k hq0)
  have hne1 : s * q ^ k ≠ 1 := by
    simpa using pm_zpow_ne_zpow_of_not_dvd hq0 hq hs hnd 0
  have hinv_eq : (s * q ^ k)⁻¹ = s * q ^ (-k) := by
    apply inv_eq_of_mul_eq_one_right
    rw [mul_mul_mul_comm, hs2, one_mul, ← zpow_add₀ hq0, add_neg_cancel, zpow_zero]
  have hinv := Xlam_inv hq16 hne0 hne1
  rw [hinv_eq] at hinv
  have hmul := Xlam_mul_q hq16 hq16_0 hne0 hne1
  rw [show s * q ^ k * q ^ 16 = s * q ^ (k + 16) by
    rw [mul_assoc, ← zpow_natCast q 16, ← zpow_add₀ hq0]; rfl] at hmul
  linear_combination hmul + hinv

/-- **Generalized Lambert evaluation `\eqref{x4}`** (`main.tex` line 542):
$X(-q^{12}; q^{16}) = \frac{1}{4} -
\frac{[q^4, q^4, q^8; q^{16}]_\infty J_{16}^2}{2[-q^4; q^{16}]_\infty^2[-1, -q^8; q^{16}]_\infty}$
for `(2 : K) ≠ 0`, `q ≠ 0`, and `0 < q.orderTop`. -/
theorem xlam_neg_q12_q16 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (-q ^ 12) (q ^ 16) =
      1 / 4 - qBracket (q ^ 4) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) *
          jSeries 16 q ^ 2 /
        (2 * qBracket (-q ^ 4) (q ^ 16) ^ 2 *
          (qBracket (-1) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16))) := by
  have h2q : (2 : K⸨X⸩) ≠ 0 := two_ne_zero_laurent h2
  have h4q : (4 : K⸨X⸩) ≠ 0 := by
    rw [show (4 : K⸨X⸩) = 2 * 2 by ring]; exact mul_ne_zero h2q h2q
  have hq16 : 0 < (q ^ 16).orderTop := orderTop_pow_pos hq (by omega : 0 < 16)
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have ha0 : -q ^ 4 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 4 hq0)
  have hc0 : -q ^ 8 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 8 hq0)
  have hqa : ∀ n : ℤ, -q ^ 4 ≠ (q ^ 16) ^ n := by
    simpa using pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := -1) (Or.inr rfl)
      (by decide : ¬ (16 : ℤ) ∣ 4)
  have hqc : ∀ n : ℤ, -q ^ 8 ≠ (q ^ 16) ^ n := by
    simpa using pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := -1) (Or.inr rfl)
      (by decide : ¬ (16 : ℤ) ∣ 8)
  have hqabc : ∀ n : ℤ, (-q ^ 4) * (-q ^ 4) * (-q ^ 8) ≠ (q ^ 16) ^ n := by
    rw [show (-q ^ 4) * (-q ^ 4) * (-q ^ 8) = -(q ^ 16) by ring]
    exact neg_pow_ne_self_zpow h2 hq0 hq (by omega : 0 < 16)
  have hchan := chan_genchan h2 hq16 hq16_0 ha0 ha0 hc0 hqa hqa hqc hqabc
  have hmid : Xlam (-q ^ 8) (q ^ 16) = 0 := by
    simpa [show (q ^ 8) ^ 2 = q ^ 16 by ring] using
      Xlam_neg_mid (pow_ne_zero 8 hq0) (orderTop_pow_pos hq (by omega : 0 < 8))
  have hself : Xlam (-q ^ 16) (q ^ 16) = (2 : K⸨X⸩)⁻¹ :=
    Xlam_neg_self h2 hq16_0 hq16
  have hshift : Xlam (-q ^ 12) (q ^ 16) = -Xlam (-q ^ 4) (q ^ 16) := by
    have hs := xlam_neg_pow_shift16 hq hq0 (s := -1) (Or.inr rfl)
      (k := -4) (by decide : ¬ (16 : ℤ) ∣ (-4))
    simpa [show (-4 : ℤ) + 16 = 12 by omega, neg_neg] using hs
  have hq12 : qBracket (q ^ 12) (q ^ 16) = qBracket (q ^ 4) (q ^ 16) := by
    simpa [show q ^ 16 / q ^ 4 = q ^ 12 by
      rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add]] using
      qBracket_symm (pow_ne_zero 4 hq0) hq16_0
  have hqm16 : qBracket (-q ^ 16) (q ^ 16) = qBracket (-1) (q ^ 16) := by
    simpa using qBracket_mul_q (a := (-1 : K⸨X⸩)) (q := q ^ 16) (by simp) hq16_0 hq16
  have hj16 : jSeries 1 (q ^ 16) = jSeries 16 q := by
    simp only [jSeries_def, pow_one]
  rw [show (-q ^ 4) * (-q ^ 4) = q ^ 8 by ring,
    show q ^ 8 * (-q ^ 8) = -q ^ 16 by ring,
    show (-q ^ 4) * (-q ^ 8) = q ^ 12 by ring,
    show (-q ^ 8) * (-q ^ 4) = q ^ 12 by ring,
    hq12, hj16, hmid, hself, hqm16] at hchan
  have hchan' : qBracket (q ^ 4) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) *
        jSeries 16 q ^ 2 /
      (qBracket (-q ^ 4) (q ^ 16) ^ 2 *
        (qBracket (-1) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16))) =
      1 / 2 - 2 * Xlam (-q ^ 12) (q ^ 16) := by
    have hL : qBracket (q ^ 4) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) *
          jSeries 16 q ^ 2 /
        (qBracket (-q ^ 4) (q ^ 16) ^ 2 *
          (qBracket (-1) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16))) =
        qBracket (q ^ 8) (q ^ 16) * qBracket (q ^ 4) (q ^ 16) *
            qBracket (q ^ 4) (q ^ 16) * jSeries 16 q ^ 2 /
          (qBracket (-q ^ 4) (q ^ 16) * qBracket (-q ^ 4) (q ^ 16) *
            qBracket (-q ^ 8) (q ^ 16) * qBracket (-1) (q ^ 16)) := by ring
    rw [hL, hchan, hshift]
    field_simp [h2q]
    ring
  rw [show qBracket (q ^ 4) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) *
        jSeries 16 q ^ 2 /
      (2 * qBracket (-q ^ 4) (q ^ 16) ^ 2 *
        (qBracket (-1) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16))) =
      (qBracket (q ^ 4) (q ^ 16) ^ 2 * qBracket (q ^ 8) (q ^ 16) *
        jSeries 16 q ^ 2 /
      (qBracket (-q ^ 4) (q ^ 16) ^ 2 *
        (qBracket (-1) (q ^ 16) * qBracket (-q ^ 8) (q ^ 16)))) / 2 by ring,
    hchan']
  field_simp [h2q, h4q]
  ring

private lemma qBracket_pow_add_sixteen {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (k : ℕ) :
    qBracket (q ^ (k + 16)) (q ^ 16) = -(q ^ k)⁻¹ * qBracket (q ^ k) (q ^ 16) := by
  have hq16 : 0 < (q ^ 16).orderTop := orderTop_pow_pos hq (by omega : 0 < 16)
  have h := qBracket_mul_q (pow_ne_zero k hq0) (pow_ne_zero 16 hq0) hq16
  rwa [← pow_add] at h

private lemma qBracket_zpow_neg_nat {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) (k : ℕ) :
    qBracket (q ^ (-(k : ℤ))) (q ^ 16) = -(q ^ k)⁻¹ * qBracket (q ^ k) (q ^ 16) := by
  have hq16 : 0 < (q ^ 16).orderTop := orderTop_pow_pos hq (by omega : 0 < 16)
  have h1 : q ^ (-(k : ℤ)) = (q ^ k)⁻¹ := by rw [zpow_neg, zpow_natCast]
  rw [h1]
  exact qBracket_inv (pow_ne_zero k hq0) hq16

/-- **Generalized Lambert evaluation `\eqref{x22}`** (`main.tex` line 550):
$X(q^{22}; q^{16}) = \frac{7}{8} -
\frac{3 q^2 [q^4; q^{16}]_\infty^3 J_{16}^2}{8 [q^6; q^{16}]_\infty^3 [q^2; q^{16}]_\infty} +
\frac{[q^4; q^{16}]_\infty^3 J_{16}^2}{8 [q^2; q^{16}]_\infty^3 [q^6; q^{16}]_\infty}$
for `(2 : K) ≠ 0`, `q ≠ 0`, and `0 < q.orderTop`. -/
theorem xlam_q22_q16 {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) :
    Xlam (q ^ 22) (q ^ 16) =
      7 / 8 - 3 * q ^ 2 * qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
          (8 * qBracket (q ^ 6) (q ^ 16) ^ 3 * qBracket (q ^ 2) (q ^ 16)) +
        qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
          (8 * qBracket (q ^ 2) (q ^ 16) ^ 3 * qBracket (q ^ 6) (q ^ 16)) := by
  have h2q : (2 : K⸨X⸩) ≠ 0 := two_ne_zero_laurent h2
  have h8q : (8 : K⸨X⸩) ≠ 0 := by
    rw [show (8 : K⸨X⸩) = 2 * 2 * 2 by ring]
    exact mul_ne_zero (mul_ne_zero h2q h2q) h2q
  have hq16 : 0 < (q ^ 16).orderTop := orderTop_pow_pos hq (by omega : 0 < 16)
  have hq16_0 : q ^ 16 ≠ 0 := pow_ne_zero 16 hq0
  have hne6 : q ^ (-6 : ℤ) ≠ 0 := zpow_ne_zero _ hq0
  have hne18 : q ^ (-18 : ℤ) ≠ 0 := zpow_ne_zero _ hq0
  have hq6 : ∀ n : ℤ, q ^ (-6 : ℤ) ≠ (q ^ 16) ^ n := by
    simpa using pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ (-6))
  have hq18 : ∀ n : ℤ, q ^ (-18 : ℤ) ≠ (q ^ 16) ^ n := by
    simpa using pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ (-18))
  have hq54 : ∀ n : ℤ, q ^ (-54 : ℤ) ≠ (q ^ 16) ^ n := by
    simpa using pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
      (by decide : ¬ (16 : ℤ) ∣ (-54))
  have hc1 := chan_genchan h2 hq16 hq16_0 hne6 hne6 hne6 hq6 hq6 hq6
    (by rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; simpa using hq18)
  have hc2 := chan_genchan h2 hq16 hq16_0 hne18 hne18 hne18 hq18 hq18 hq18
    (by rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]; simpa using hq54)
  have hxl6 : Xlam (q ^ (-6 : ℤ)) (q ^ 16) = -Xlam (q ^ 22) (q ^ 16) := by
    have hs := xlam_neg_pow_shift16 hq hq0 (s := 1) (Or.inl rfl)
      (k := 6) (by decide : ¬ (16 : ℤ) ∣ 6)
    have h22 : (6 : ℤ) + 16 = ((22 : ℕ) : ℤ) := by norm_num
    rw [one_mul, one_mul, h22, zpow_natCast] at hs
    linear_combination hs
  have hxl54 : Xlam (q ^ (-54 : ℤ)) (q ^ 16) = -3 - Xlam (q ^ 22) (q ^ 16) := by
    have h1 := Xlam_inv hq16 (pow_ne_zero 54 hq0) (by
      simpa using (pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
        (by decide : ¬ (16 : ℤ) ∣ 54) 0))
    have h2' := Xlam_mul_q hq16 hq16_0 (pow_ne_zero 38 hq0) (by
      simpa using (pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
        (by decide : ¬ (16 : ℤ) ∣ 38) 0))
    have h3' := Xlam_mul_q hq16 hq16_0 (pow_ne_zero 22 hq0) (by
      simpa using (pm_zpow_ne_zpow_of_not_dvd hq0 hq (s := 1) (Or.inl rfl)
        (by decide : ¬ (16 : ℤ) ∣ 22) 0))
    rw [show q ^ 38 * q ^ 16 = q ^ 54 by ring] at h2'
    rw [show q ^ 22 * q ^ 16 = q ^ 38 by ring] at h3'
    have h54eq : q ^ (-54 : ℤ) = (q ^ 54)⁻¹ := by
      rw [show (-54 : ℤ) = -((54 : ℕ) : ℤ) from rfl, zpow_neg, zpow_natCast]
    rw [h54eq]
    linear_combination h1 - h2' - h3'
  have hqb_m6 : qBracket (q ^ (-6 : ℤ)) (q ^ 16) = -(q ^ 6)⁻¹ * qBracket (q ^ 6) (q ^ 16) := by
    rw [show (-6 : ℤ) = -((6 : ℕ) : ℤ) from rfl]; exact qBracket_zpow_neg_nat hq0 hq 6
  have hqb_m12 : qBracket (q ^ (-12 : ℤ)) (q ^ 16) = -(q ^ 12)⁻¹ * qBracket (q ^ 4) (q ^ 16) := by
    have h1 := qBracket_zpow_neg_nat hq0 hq 12
    rw [show -((12 : ℕ) : ℤ) = (-12 : ℤ) from rfl] at h1
    have h2' : qBracket (q ^ 12) (q ^ 16) = qBracket (q ^ 4) (q ^ 16) := by
      simpa [show q ^ 16 / q ^ 4 = q ^ 12 by
        rw [div_eq_iff (pow_ne_zero 4 hq0), ← pow_add]] using
        qBracket_symm (pow_ne_zero 4 hq0) hq16_0
    rwa [h2'] at h1
  have hqb_m18 : qBracket (q ^ (-18 : ℤ)) (q ^ 16) = (q ^ 20)⁻¹ * qBracket (q ^ 2) (q ^ 16) := by
    have h1 := qBracket_zpow_neg_nat hq0 hq 18
    rw [show -((18 : ℕ) : ℤ) = (-18 : ℤ) from rfl] at h1
    have h2' := qBracket_pow_add_sixteen hq0 hq 2
    rw [h1, h2', neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, ← mul_inv, ← pow_add]
  have hqb_m36 : qBracket (q ^ (-36 : ℤ)) (q ^ 16) = -(q ^ 60)⁻¹ * qBracket (q ^ 4) (q ^ 16) := by
    have h1 := qBracket_zpow_neg_nat hq0 hq 36
    rw [show -((36 : ℕ) : ℤ) = (-36 : ℤ) from rfl] at h1
    have h2' := qBracket_pow_add_sixteen hq0 hq 20
    have h3' := qBracket_pow_add_sixteen hq0 hq 4
    rw [h1, h2', h3']
    have hqpow : (q ^ 36)⁻¹ * ((q ^ 20)⁻¹ * (q ^ 4)⁻¹) = (q ^ 60)⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← pow_add, ← pow_add]
    calc -(q ^ 36)⁻¹ * (-(q ^ 20)⁻¹ * (-(q ^ 4)⁻¹ * qBracket (q ^ 4) (q ^ 16)))
        = -((q ^ 36)⁻¹ * ((q ^ 20)⁻¹ * (q ^ 4)⁻¹)) * qBracket (q ^ 4) (q ^ 16) := by ring
      _ = -(q ^ 60)⁻¹ * qBracket (q ^ 4) (q ^ 16) := by rw [hqpow]
  have hqb_m54 : qBracket (q ^ (-54 : ℤ)) (q ^ 16) = (q ^ 120)⁻¹ * qBracket (q ^ 6) (q ^ 16) := by
    have h1 := qBracket_zpow_neg_nat hq0 hq 54
    rw [show -((54 : ℕ) : ℤ) = (-54 : ℤ) from rfl] at h1
    have h2' := qBracket_pow_add_sixteen hq0 hq 38
    have h3' := qBracket_pow_add_sixteen hq0 hq 22
    have h4' := qBracket_pow_add_sixteen hq0 hq 6
    rw [h1, h2', h3', h4']
    have hqpow : (q ^ 54)⁻¹ * ((q ^ 38)⁻¹ * ((q ^ 22)⁻¹ * (q ^ 6)⁻¹)) = (q ^ 120)⁻¹ := by
      rw [← mul_inv, ← mul_inv, ← mul_inv, ← pow_add, ← pow_add, ← pow_add]
    calc -(q ^ 54)⁻¹ * (-(q ^ 38)⁻¹ * (-(q ^ 22)⁻¹ * (-(q ^ 6)⁻¹ * qBracket (q ^ 6) (q ^ 16))))
        = ((q ^ 54)⁻¹ * ((q ^ 38)⁻¹ * ((q ^ 22)⁻¹ * (q ^ 6)⁻¹))) *
            qBracket (q ^ 6) (q ^ 16) := by ring
      _ = (q ^ 120)⁻¹ * qBracket (q ^ 6) (q ^ 16) := by rw [hqpow]
  have hj16 : jSeries 1 (q ^ 16) = jSeries 16 q := by simp only [jSeries_def, pow_one]
  have hc1_rhs : 1 + Xlam (q ^ (-6 : ℤ)) (q ^ 16) + Xlam (q ^ (-6 : ℤ)) (q ^ 16) +
      Xlam (q ^ (-6 : ℤ)) (q ^ 16) - Xlam (q ^ (-18 : ℤ)) (q ^ 16) =
      1 - 3 * Xlam (q ^ 22) (q ^ 16) - Xlam (q ^ (-18 : ℤ)) (q ^ 16) := by
    rw [hxl6]
    ring
  have hc1_lhs : qBracket (q ^ (-12 : ℤ)) (q ^ 16) * qBracket (q ^ (-12 : ℤ)) (q ^ 16) *
        qBracket (q ^ (-12 : ℤ)) (q ^ 16) * jSeries 1 (q ^ 16) ^ 2 /
      (qBracket (q ^ (-6 : ℤ)) (q ^ 16) * qBracket (q ^ (-6 : ℤ)) (q ^ 16) *
        qBracket (q ^ (-6 : ℤ)) (q ^ 16) * qBracket (q ^ (-18 : ℤ)) (q ^ 16)) =
      q ^ 2 * qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
        (qBracket (q ^ 6) (q ^ 16) ^ 3 * qBracket (q ^ 2) (q ^ 16)) := by
    rw [hqb_m6, hqb_m12, hqb_m18, hj16]
    have hq_fac : (-(q ^ 12)⁻¹) * (-(q ^ 12)⁻¹) * (-(q ^ 12)⁻¹) /
        ((-(q ^ 6)⁻¹) * (-(q ^ 6)⁻¹) * (-(q ^ 6)⁻¹) * (q ^ 20)⁻¹) = q ^ 2 := by
      have h36 : q ^ 12 * q ^ 12 * q ^ 12 = q ^ 36 := by rw [← pow_add, ← pow_add]
      have h38 : q ^ 6 * q ^ 6 * q ^ 6 * q ^ 20 = q ^ 38 := by
        rw [← pow_add, ← pow_add, ← pow_add]
      rw [show (-(q ^ 12)⁻¹) * (-(q ^ 12)⁻¹) * (-(q ^ 12)⁻¹) = -(q ^ 12 * q ^ 12 * q ^ 12)⁻¹ by
            rw [mul_inv, mul_inv]; ring,
        show (-(q ^ 6)⁻¹) * (-(q ^ 6)⁻¹) * (-(q ^ 6)⁻¹) * (q ^ 20)⁻¹ =
            -(q ^ 6 * q ^ 6 * q ^ 6 * q ^ 20)⁻¹ by rw [mul_inv, mul_inv, mul_inv]; ring,
        h36, h38, neg_div_neg_eq, inv_div_inv, show q ^ 38 = q ^ 36 * q ^ 2 by rw [← pow_add],
        mul_div_cancel_left₀ _ (pow_ne_zero 36 hq0)]
    calc (-(q ^ 12)⁻¹ * qBracket (q ^ 4) (q ^ 16)) * (-(q ^ 12)⁻¹ * qBracket (q ^ 4) (q ^ 16)) *
            (-(q ^ 12)⁻¹ * qBracket (q ^ 4) (q ^ 16)) * jSeries 16 q ^ 2 /
          ((-(q ^ 6)⁻¹ * qBracket (q ^ 6) (q ^ 16)) * (-(q ^ 6)⁻¹ * qBracket (q ^ 6) (q ^ 16)) *
            (-(q ^ 6)⁻¹ * qBracket (q ^ 6) (q ^ 16)) *
            ((q ^ 20)⁻¹ * qBracket (q ^ 2) (q ^ 16)))
        = ((-(q ^ 12)⁻¹) * (-(q ^ 12)⁻¹) * (-(q ^ 12)⁻¹) /
            ((-(q ^ 6)⁻¹) * (-(q ^ 6)⁻¹) * (-(q ^ 6)⁻¹) * (q ^ 20)⁻¹)) *
          (qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
            (qBracket (q ^ 6) (q ^ 16) ^ 3 * qBracket (q ^ 2) (q ^ 16))) := by ring
      _ = _ := by rw [hq_fac]; ring
  have hc2_rhs : 1 + Xlam (q ^ (-18 : ℤ)) (q ^ 16) + Xlam (q ^ (-18 : ℤ)) (q ^ 16) +
      Xlam (q ^ (-18 : ℤ)) (q ^ 16) - Xlam (q ^ (-54 : ℤ)) (q ^ 16) =
      4 + 3 * Xlam (q ^ (-18 : ℤ)) (q ^ 16) + Xlam (q ^ 22) (q ^ 16) := by
    rw [hxl54]
    ring
  have hc2_lhs : qBracket (q ^ (-36 : ℤ)) (q ^ 16) * qBracket (q ^ (-36 : ℤ)) (q ^ 16) *
        qBracket (q ^ (-36 : ℤ)) (q ^ 16) * jSeries 1 (q ^ 16) ^ 2 /
      (qBracket (q ^ (-18 : ℤ)) (q ^ 16) * qBracket (q ^ (-18 : ℤ)) (q ^ 16) *
        qBracket (q ^ (-18 : ℤ)) (q ^ 16) * qBracket (q ^ (-54 : ℤ)) (q ^ 16)) =
      -(qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
        (qBracket (q ^ 2) (q ^ 16) ^ 3 * qBracket (q ^ 6) (q ^ 16))) := by
    rw [hqb_m18, hqb_m36, hqb_m54, hj16]
    have hq_fac : (-(q ^ 60)⁻¹) * (-(q ^ 60)⁻¹) * (-(q ^ 60)⁻¹) /
        ((q ^ 20)⁻¹ * (q ^ 20)⁻¹ * (q ^ 20)⁻¹ * (q ^ 120)⁻¹) = (-1 : K⸨X⸩) := by
      have h180a : q ^ 60 * q ^ 60 * q ^ 60 = q ^ 180 := by rw [← pow_add, ← pow_add]
      have h180b : q ^ 20 * q ^ 20 * q ^ 20 * q ^ 120 = q ^ 180 := by
        rw [← pow_add, ← pow_add, ← pow_add]
      rw [show (-(q ^ 60)⁻¹) * (-(q ^ 60)⁻¹) * (-(q ^ 60)⁻¹) =
            -(q ^ 60 * q ^ 60 * q ^ 60)⁻¹ by rw [mul_inv, mul_inv]; ring,
        show (q ^ 20)⁻¹ * (q ^ 20)⁻¹ * (q ^ 20)⁻¹ * (q ^ 120)⁻¹ =
            (q ^ 20 * q ^ 20 * q ^ 20 * q ^ 120)⁻¹ by rw [mul_inv, mul_inv, mul_inv],
        h180a, h180b, neg_div, div_self (inv_ne_zero (pow_ne_zero 180 hq0))]
    calc (-(q ^ 60)⁻¹ * qBracket (q ^ 4) (q ^ 16)) * (-(q ^ 60)⁻¹ * qBracket (q ^ 4) (q ^ 16)) *
            (-(q ^ 60)⁻¹ * qBracket (q ^ 4) (q ^ 16)) * jSeries 16 q ^ 2 /
          (((q ^ 20)⁻¹ * qBracket (q ^ 2) (q ^ 16)) * ((q ^ 20)⁻¹ * qBracket (q ^ 2) (q ^ 16)) *
            ((q ^ 20)⁻¹ * qBracket (q ^ 2) (q ^ 16)) *
            ((q ^ 120)⁻¹ * qBracket (q ^ 6) (q ^ 16)))
        = ((-(q ^ 60)⁻¹) * (-(q ^ 60)⁻¹) * (-(q ^ 60)⁻¹) /
            ((q ^ 20)⁻¹ * (q ^ 20)⁻¹ * (q ^ 20)⁻¹ * (q ^ 120)⁻¹)) *
          (qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
            (qBracket (q ^ 2) (q ^ 16) ^ 3 * qBracket (q ^ 6) (q ^ 16))) := by ring
      _ = _ := by rw [hq_fac]; ring
  rw [← zpow_add₀ hq0, show (-6 : ℤ) + -6 = -12 by omega, ← zpow_add₀ hq0,
    show (-12 : ℤ) + -6 = -18 by omega] at hc1
  rw [← zpow_add₀ hq0, show (-18 : ℤ) + -18 = -36 by omega, ← zpow_add₀ hq0,
    show (-36 : ℤ) + -18 = -54 by omega] at hc2
  rw [hc1_lhs, hc1_rhs] at hc1
  rw [hc2_lhs, hc2_rhs] at hc2
  calc Xlam (q ^ 22) (q ^ 16)
      = 7 / 8 - 3 / 8 * (1 - 3 * Xlam (q ^ 22) (q ^ 16) - Xlam (q ^ (-18 : ℤ)) (q ^ 16)) -
          1 / 8 * (4 + 3 * Xlam (q ^ (-18 : ℤ)) (q ^ 16) + Xlam (q ^ 22) (q ^ 16)) := by
          field_simp [h8q]; ring
    _ = 7 / 8 -
          3 / 8 * (q ^ 2 * qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
            (qBracket (q ^ 6) (q ^ 16) ^ 3 * qBracket (q ^ 2) (q ^ 16))) -
          1 / 8 * (-(qBracket (q ^ 4) (q ^ 16) ^ 3 * jSeries 16 q ^ 2 /
            (qBracket (q ^ 2) (q ^ 16) ^ 3 * qBracket (q ^ 6) (q ^ 16)))) := by
          rw [← hc1, ← hc2]
    _ = _ := by ring

end LemmaJ1AndXlam

end Papers.arxiv_2307_09853


