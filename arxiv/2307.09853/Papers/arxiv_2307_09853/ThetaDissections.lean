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

public import Papers.arxiv_2307_09853.PhiPsiDissection

/-!
# Theta Series Dissections for $J_1$ and $J_2$ (`A_i`, `B_i`, and `\eqref{zp1}`)

Defines the theta quotients `seriesA0`, `seriesA2`, `seriesB0`, `seriesB1`, `seriesB2`, and
`seriesB3` (`main.tex` `\eqref{v-3}`–`\eqref{v-4}`), and proves Andrews–Berndt–Chan–Kim–Malik's
identity `\eqref{zp1}`, Xia–Yao's 2-dissection of $J_2$ (`\eqref{v-14}`), and Lewis's
4-dissection of $J_1$ (`\eqref{v-15}`).

## Main declarations

* `Papers.arxiv_2307_09853.seriesA0`, `seriesA2`, `seriesB0`, `seriesB1`, `seriesB2`, `seriesB3`:
  theta quotients (`\eqref{v-3}`–`\eqref{v-4}`) with `qBracket` and `substAlgHom` APIs.
* `Papers.arxiv_2307_09853.j16_div_j2_sq_mul_bracket_add_eq_inv_j1`:
  `\eqref{zp1}` ($J_{16}/J_2^2 \cdot ([-q^6; q^{16}]_\infty + q[-q^2; q^{16}]_\infty) = 1/J_1$).
* `Papers.arxiv_2307_09853.seriesA0_add_q_mul_seriesA2`, `seriesA0_sub_q_mul_seriesA2`,
  `jSeries_two_eq_seriesA0_sub_q_sq_seriesA2`: $A_0(q^2) \pm q A_2(q^2)$ and `\eqref{v-14}`.
* `Papers.arxiv_2307_09853.seriesB0_sub_q_mul_seriesB2_eq_seriesA0`,
  `seriesB1_sub_q_pow3_mul_seriesB3_eq_seriesA2`, `jSeries_one_eq_seriesB`:
  2-dissections of $A_0(\pm q)$, $A_2(\pm q)$, and `\eqref{v-15}`.

## Source correspondence

`main.tex`: `\eqref{v-3}`–`\eqref{v-4}` (lines 343–360),
`\eqref{v-14}`–`\eqref{v-15}` (lines 460–476), and `\eqref{zp1}` (line 564).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_09853

open HahnSeries PowerSeries LaurentSeries
open scoped LaurentSeries PowerSeries

/-! ### Section 1: Series `A_0`, `A_2`, `B_0`, `B_1`, `B_2`, `B_3` and `substAlgHom` API -/

section SeriesDefs

/-- Theta quotient $A_0(q)$ (`main.tex` `\eqref{v-3}`). -/
noncomputable def seriesA0 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jPair 2 8 q / (qPochInf (-q) (q ^ 8) * qPochInf (-q ^ 7) (q ^ 8))

/-- Theta quotient $A_2(q)$ (`main.tex` `\eqref{v-3}`). -/
noncomputable def seriesA2 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jPair 2 8 q / (qPochInf (-q ^ 3) (q ^ 8) * qPochInf (-q ^ 5) (q ^ 8))

/-- Theta quotient $B_0(q)$ (`main.tex` `\eqref{v-3}`). -/
noncomputable def seriesB0 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jPair 6 16 q / (qPochInf (-q ^ 3) (q ^ 16) * qPochInf (-q ^ 13) (q ^ 16))

/-- Theta quotient $B_1(q)$ (`main.tex` `\eqref{v-4}`). -/
noncomputable def seriesB1 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jPair 2 16 q / (qPochInf (-q) (q ^ 16) * qPochInf (-q ^ 15) (q ^ 16))

/-- Theta quotient $B_2(q)$ (`main.tex` `\eqref{v-4}`). -/
noncomputable def seriesB2 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jPair 6 16 q / (qPochInf (-q ^ 5) (q ^ 16) * qPochInf (-q ^ 11) (q ^ 16))

/-- Theta quotient $B_3(q)$ (`main.tex` `\eqref{v-4}`). -/
noncomputable def seriesB3 {K : Type*} [Field K] (q : K⸨X⸩) : K⸨X⸩ :=
  jPair 2 16 q / (qPochInf (-q ^ 7) (q ^ 16) * qPochInf (-q ^ 9) (q ^ 16))

theorem seriesA0_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesA0 q = jPair 2 8 q / (qPochInf (-q) (q ^ 8) * qPochInf (-q ^ 7) (q ^ 8)) := rfl

theorem seriesA2_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesA2 q = jPair 2 8 q / (qPochInf (-q ^ 3) (q ^ 8) * qPochInf (-q ^ 5) (q ^ 8)) := rfl

theorem seriesB0_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB0 q = jPair 6 16 q / (qPochInf (-q ^ 3) (q ^ 16) * qPochInf (-q ^ 13) (q ^ 16)) := rfl

theorem seriesB1_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB1 q = jPair 2 16 q / (qPochInf (-q) (q ^ 16) * qPochInf (-q ^ 15) (q ^ 16)) := rfl

theorem seriesB2_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB2 q = jPair 6 16 q / (qPochInf (-q ^ 5) (q ^ 16) * qPochInf (-q ^ 11) (q ^ 16)) := rfl

theorem seriesB3_def {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB3 q = jPair 2 16 q / (qPochInf (-q ^ 7) (q ^ 16) * qPochInf (-q ^ 9) (q ^ 16)) := rfl

private lemma orderTop_pow_pos {K : Type*} [Field K] {q : K⸨X⸩} (hq : 0 < q.orderTop)
    {m : ℕ} (hm : 0 < m) : 0 < (q ^ m).orderTop := by
  by_cases hq0 : q = 0
  · simp [hq0, hm.ne']
  · exact (WithTop.coe_pos.mpr (by omega : (0 : ℤ) < ↑m)).trans_le (orderTop_pow_ge_nat hq0 hq m)

private lemma series_eq_qBracket_aux {K : Type*} [Field K] (r a b m : ℕ)
    (hr0 : 0 < r) (hrm : r < m) (ha0 : 0 < a) (hab : a + b = m) (q : K⸨X⸩)
    (hb0 : 0 < b := by omega) :
    jPair r m q / (qPochInf (-q ^ a) (q ^ m) * qPochInf (-q ^ b) (q ^ m)) =
      jSeries m q * qBracket (q ^ r) (q ^ m) / qBracket (-q ^ a) (q ^ m) := by
  rw [jPair_def, jSeries_def, qBracket_def, qBracket_def]
  have hdiv1 : q ^ m / q ^ r = q ^ (m - r) := by
    by_cases hq0 : q = 0
    · simp [hq0, hr0.ne', (Nat.sub_pos_of_lt hrm).ne']
    · rw [div_eq_iff (pow_ne_zero r hq0), ← pow_add, Nat.sub_add_cancel hrm.le]
  have hdiv2 : q ^ m / (-q ^ a) = -q ^ b := by
    by_cases hq0 : q = 0
    · simp [hq0, ha0.ne', hb0.ne']
    · rw [div_eq_iff (neg_ne_zero.mpr (pow_ne_zero a hq0)), neg_mul_neg, ← pow_add,
        show b + a = m by omega]
  rw [hdiv1, hdiv2]; ring

/-- `qBracket` form of `seriesA0`. -/
theorem seriesA0_eq_qBracket {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesA0 q = jSeries 8 q * qBracket (q ^ 2) (q ^ 8) / qBracket (-q) (q ^ 8) := by
  simpa [seriesA0_def] using series_eq_qBracket_aux 2 1 7 8 (by omega) (by omega) one_pos rfl q

/-- `qBracket` form of `seriesA2`. -/
theorem seriesA2_eq_qBracket {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesA2 q = jSeries 8 q * qBracket (q ^ 2) (q ^ 8) / qBracket (-q ^ 3) (q ^ 8) :=
  series_eq_qBracket_aux 2 3 5 8 (by omega) (by omega) (by omega) rfl q

/-- `qBracket` form of `seriesB0`. -/
theorem seriesB0_eq_qBracket {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB0 q = jSeries 16 q * qBracket (q ^ 6) (q ^ 16) / qBracket (-q ^ 3) (q ^ 16) :=
  series_eq_qBracket_aux 6 3 13 16 (by omega) (by omega) (by omega) rfl q

/-- `qBracket` form of `seriesB1`. -/
theorem seriesB1_eq_qBracket {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB1 q = jSeries 16 q * qBracket (q ^ 2) (q ^ 16) / qBracket (-q) (q ^ 16) := by
  simpa [seriesB1_def] using series_eq_qBracket_aux 2 1 15 16 (by omega) (by omega) one_pos rfl q

/-- `qBracket` form of `seriesB2`. -/
theorem seriesB2_eq_qBracket {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB2 q = jSeries 16 q * qBracket (q ^ 6) (q ^ 16) / qBracket (-q ^ 5) (q ^ 16) :=
  series_eq_qBracket_aux 6 5 11 16 (by omega) (by omega) (by omega) rfl q

/-- `qBracket` form of `seriesB3`. -/
theorem seriesB3_eq_qBracket {K : Type*} [Field K] (q : K⸨X⸩) :
    seriesB3 q = jSeries 16 q * qBracket (q ^ 2) (q ^ 16) / qBracket (-q ^ 7) (q ^ 16) :=
  series_eq_qBracket_aux 2 7 9 16 (by omega) (by omega) (by omega) rfl q

section SubstSeries
open TauCeti.LaurentSeries

/-- `substAlgHom` commutes with `LaurentSeries.jPair` for `0 < m` and `0 < q.orderTop`. -/
theorem substAlgHom_jPair {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    (r : ℕ) {m : ℕ} (hm : 0 < m) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (jPair r m q) = jPair r m (substAlgHom hφ hφ₀ q) := by
  have hqm := orderTop_pow_pos hq hm
  rw [jPair_def, jPair_def, map_mul, map_mul, substAlgHom_qPochInf hφ hφ₀ _ hqm,
    substAlgHom_qPochInf hφ hφ₀ _ hqm, substAlgHom_qPochInf hφ hφ₀ _ hqm,
    map_pow, map_pow, map_pow]

private lemma substAlgHom_thetaQuot {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0)
    (r a b : ℕ) {m : ℕ} (hm : 0 < m) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (jPair r m q / (qPochInf (-q ^ a) (q ^ m) * qPochInf (-q ^ b) (q ^ m))) =
      jPair r m (substAlgHom hφ hφ₀ q) /
        (qPochInf (-(substAlgHom hφ hφ₀ q) ^ a) (substAlgHom hφ hφ₀ q ^ m) *
          qPochInf (-(substAlgHom hφ hφ₀ q) ^ b) (substAlgHom hφ hφ₀ q ^ m)) := by
  simp only [map_div₀, map_mul, map_neg, map_pow, substAlgHom_jPair hφ hφ₀ r hm hq,
    substAlgHom_qPochInf hφ hφ₀ _ (orderTop_pow_pos hq hm)]

/-- `substAlgHom` commutes with `seriesA0` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesA0 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesA0 q) = seriesA0 (substAlgHom hφ hφ₀ q) := by
  simpa [seriesA0_def] using substAlgHom_thetaQuot hφ hφ₀ 2 1 7 (by omega) hq

/-- `substAlgHom` commutes with `seriesA2` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesA2 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesA2 q) = seriesA2 (substAlgHom hφ hφ₀ q) :=
  substAlgHom_thetaQuot hφ hφ₀ 2 3 5 (by omega) hq

/-- `substAlgHom` commutes with `seriesB0` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesB0 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesB0 q) = seriesB0 (substAlgHom hφ hφ₀ q) :=
  substAlgHom_thetaQuot hφ hφ₀ 6 3 13 (by omega) hq

/-- `substAlgHom` commutes with `seriesB1` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesB1 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesB1 q) = seriesB1 (substAlgHom hφ hφ₀ q) := by
  simpa [seriesB1_def] using substAlgHom_thetaQuot hφ hφ₀ 2 1 15 (by omega) hq

/-- `substAlgHom` commutes with `seriesB2` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesB2 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesB2 q) = seriesB2 (substAlgHom hφ hφ₀ q) :=
  substAlgHom_thetaQuot hφ hφ₀ 6 5 11 (by omega) hq

/-- `substAlgHom` commutes with `seriesB3` when `0 < q.orderTop`. -/
theorem substAlgHom_seriesB3 {K : Type*} [Field K] {φ : K⟦X⟧}
    (hφ : PowerSeries.constantCoeff φ = 0) (hφ₀ : φ ≠ 0) {q : K⸨X⸩} (hq : 0 < q.orderTop) :
    substAlgHom hφ hφ₀ (seriesB3 q) = seriesB3 (substAlgHom hφ hφ₀ q) :=
  substAlgHom_thetaQuot hφ hφ₀ 2 7 9 (by omega) hq

end SubstSeries

private lemma qBracket_pm_pow_ne_zero {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r m : ℕ} (hr0 : 0 < r) (hrm : r < m)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) : qBracket (s * q ^ r) (q ^ m) ≠ 0 := by
  have hqm : 0 < (q ^ m).orderTop := orderTop_pow_pos hq (lt_trans hr0 hrm)
  have hqm0 : q ^ m ≠ 0 := pow_ne_zero m hq0
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  rw [qBracket_ne_zero_iff (mul_ne_zero hs0 (pow_ne_zero r hq0)) hqm0 hqm]
  intro n h
  have hqo : 0 < q.order := (zero_lt_orderTop_iff hq0).mp hq
  have hs_ord : s.order = 0 := by rcases hs with rfl | rfl <;> simp [HahnSeries.order_neg]
  cases n with
  | ofNat k =>
    have hord := congrArg HahnSeries.order h
    rw [HahnSeries.order_mul hs0 (pow_ne_zero r hq0), hs_ord, zero_add, HahnSeries.order_pow,
      Int.ofNat_eq_natCast, zpow_natCast, HahnSeries.order_pow, HahnSeries.order_pow,
      nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul] at hord
    have hnat : r = k * m := by
      exact_mod_cast mul_right_cancel₀ hqo.ne' (by linarith : (r : ℤ) * q.order = ↑k * ↑m * q.order)
    rcases k with _ | k <;> nlinarith
  | negSucc k =>
    have h1 : s * q ^ (r + m * (k + 1)) = 1 := by
      rw [pow_add, pow_mul, ← mul_assoc, h, zpow_negSucc, inv_mul_cancel₀ (pow_ne_zero _ hqm0)]
    have hord := congrArg HahnSeries.order h1
    rw [HahnSeries.order_mul hs0 (pow_ne_zero _ hq0), hs_ord, zero_add,
      HahnSeries.order_pow, HahnSeries.order_one, nsmul_eq_mul] at hord
    have hpos : (0 : ℤ) < ↑(r + m * (k + 1)) := Int.natCast_pos.mpr (by positivity)
    nlinarith

private lemma jSeries_zero {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) :
    jSeries m (0 : K⸨X⸩) = 1 := by rw [jSeries_def, zero_pow hm.ne', qPochInf_zero_left]

private lemma qBracket_zero_zero {K : Type*} [Field K] : qBracket (0 : K⸨X⸩) 0 = 1 := by
  rw [qBracket_def, zero_div, qPochInf_zero_left, mul_one]

end SeriesDefs

/-! ### Section 2: Andrews–Berndt–Chan–Kim–Malik Identity (`\eqref{zp1}`) -/

section IdentityZp1

private def psiSplitEquiv : ℤ ⊕ ℤ ≃ ℕ where
  toFun
    | Sum.inl n => if n ≤ 0 then 4 * (-n).toNat else 4 * n.toNat - 1
    | Sum.inr n => if n ≤ 0 then 4 * (-n).toNat + 1 else 4 * n.toNat - 2
  invFun k :=
    if k % 4 = 0 then Sum.inl (-((k / 4 : ℕ) : ℤ))
    else if k % 4 = 1 then Sum.inr (-((k / 4 : ℕ) : ℤ))
    else if k % 4 = 2 then Sum.inr (((k / 4 + 1 : ℕ) : ℤ))
    else Sum.inl (((k / 4 + 1 : ℕ) : ℤ))
  left_inv p := by rcases p with n | n <;> dsimp only <;> split_ifs <;> congr 1 <;> omega
  right_inv k := by
    dsimp only
    rcases (by omega : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3) with h | h | h | h <;>
      simp [h] <;> split_ifs <;> omega

private lemma tri_nat_strictMono : StrictMono fun k : ℕ ↦ k * (k + 1) / 2 :=
  strictMono_nat_of_lt_succ fun k ↦ by
    have h1 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self k))
    have h2 := Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self (k + 1)))
    nlinarith

private lemma two_mul_tri_nat (a : ℕ) :
    (2 : ℤ) * ((a * (a + 1) / 2 : ℕ) : ℤ) = (a : ℤ) * ((a : ℤ) + 1) := by
  exact_mod_cast Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self a))

private lemma tri_psiSplitEquiv_inl (n : ℤ) :
    let k := psiSplitEquiv (Sum.inl n)
    ((k * (k + 1) / 2 : ℕ) : ℤ) = 8 * n ^ 2 - 2 * n := by
  dsimp only [psiSplitEquiv, Equiv.coe_fn_mk]
  split_ifs with hn
  · have ht := two_mul_tri_nat (4 * (-n).toNat)
    rw [show ((4 * (-n).toNat : ℕ) : ℤ) = -4 * n by omega] at ht; linarith
  · have ht := two_mul_tri_nat (4 * n.toNat - 1)
    rw [show ((4 * n.toNat - 1 : ℕ) : ℤ) = 4 * n - 1 by omega] at ht; linarith

private lemma tri_psiSplitEquiv_inr (n : ℤ) :
    let k := psiSplitEquiv (Sum.inr n)
    ((k * (k + 1) / 2 : ℕ) : ℤ) = 8 * n ^ 2 - 6 * n + 1 := by
  dsimp only [psiSplitEquiv, Equiv.coe_fn_mk]
  split_ifs with hn
  · have ht := two_mul_tri_nat (4 * (-n).toNat + 1)
    rw [show ((4 * (-n).toNat + 1 : ℕ) : ℤ) = -4 * n + 1 by omega] at ht; linarith
  · have ht := two_mul_tri_nat (4 * n.toNat - 2)
    rw [show ((4 * n.toNat - 2 : ℕ) : ℤ) = 4 * n - 2 by omega] at ht; linarith

private lemma single_one_pow {K : Type*} [Field K] (k : ℕ) :
    (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ k = HahnSeries.single (k : ℤ) (1 : K) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ih, HahnSeries.single_mul_single, one_mul]; rfl

private lemma single_one_zpow {K : Type*} [Field K] (n : ℤ) :
    (HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ n = HahnSeries.single n (1 : K) := by
  cases n with
  | ofNat k => exact (zpow_natCast _ k).trans (single_one_pow k)
  | negSucc k =>
    rw [zpow_negSucc]; refine inv_eq_of_mul_eq_one_right ?_
    rw [single_one_pow, HahnSeries.single_mul_single, one_mul, Int.negSucc_eq]; simp

private lemma jtpFamily_neg_X_pow_16 {K : Type*} [Field K] (r : ℕ) (n : ℤ) :
    let x : K⸨X⸩ := HahnSeries.single 1 (1 : K)
    let ux : (K⸨X⸩)ˣ := Units.mk0 x (HahnSeries.single_ne_zero one_ne_zero)
    jtpFamily (-ux ^ r) (x ^ 16) n =
      HahnSeries.single (8 * (n * (n - 1)) + (r : ℤ) * n) (1 : K) := by
  intro x ux
  have hx : 0 < x.orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  rw [jtpFamily_apply _ (orderTop_pow_pos hx (by omega))]
  have hunit : (((-1 : (K⸨X⸩)ˣ) ^ n : (K⸨X⸩)ˣ) : K⸨X⸩) *
      ((((-ux ^ r) ^ n : (K⸨X⸩)ˣ) : K⸨X⸩)) = HahnSeries.single ((r : ℤ) * n) (1 : K) := by
    rw [← Units.val_mul, ← mul_zpow, neg_mul_neg, one_mul, ← zpow_natCast ux r, ← zpow_mul,
      Units.val_zpow_eq_zpow_val]
    exact single_one_zpow ((r : ℤ) * n)
  have hqpow : (x ^ 16) ^ ((n * (n - 1)).natAbs / 2) =
      HahnSeries.single (16 * (((n * (n - 1)).natAbs / 2 : ℕ) : ℤ)) (1 : K) := by
    rw [← pow_mul, single_one_pow (K := K)]; simp only [Nat.cast_mul, Nat.cast_ofNat]
  rw [mul_assoc, mul_left_comm _ ((x ^ 16) ^ _), hqpow, hunit, HahnSeries.single_mul_single,
    one_mul]
  have h2 := two_mul_tri_int n
  congr 2; linarith

private lemma finsum_ite_tri_eq_one {K : Type*} [Field K] (F : ℤ → ℤ)
    [∀ n d, Decidable (F n = d)] (emb : ℤ ↪ ℤ ⊕ ℤ)
    (hF : ∀ n : ℤ, ((psiSplitEquiv (emb n) * (psiSplitEquiv (emb n) + 1) / 2 : ℕ) : ℤ) = F n)
    {d n₀ : ℤ} (hn₀ : F n₀ = d) :
    (∑ᶠ n : ℤ, if F n = d then (1 : K) else 0) = 1 := by
  refine (finsum_eq_single _ n₀ fun n hn ↦ ?_).trans (by simp [hn₀])
  refine ite_eq_right fun heq ↦ hn ?_
  have htri : psiSplitEquiv (emb n) * (psiSplitEquiv (emb n) + 1) / 2 =
      psiSplitEquiv (emb n₀) * (psiSplitEquiv (emb n₀) + 1) / 2 := by
    exact_mod_cast (hF n).trans (heq.trans (hn₀.symm.trans (hF n₀).symm))
  exact emb.injective (psiSplitEquiv.injective (tri_nat_strictMono.injective htri))

private lemma finsum_ite_tri_eq_zero {K : Type*} [Field K] (F : ℤ → ℤ)
    [∀ n d, Decidable (F n = d)] (emb : ℤ ↪ ℤ ⊕ ℤ)
    (hF : ∀ n : ℤ, ((psiSplitEquiv (emb n) * (psiSplitEquiv (emb n) + 1) / 2 : ℕ) : ℤ) = F n)
    {d : ℤ} {p : ℤ ⊕ ℤ}
    (hp : ((psiSplitEquiv p * (psiSplitEquiv p + 1) / 2 : ℕ) : ℤ) = d)
    (hne : ∀ n : ℤ, emb n ≠ p) :
    (∑ᶠ n : ℤ, if F n = d then (1 : K) else 0) = 0 := by
  refine finsum_eq_zero_of_forall_eq_zero fun n ↦ ite_eq_right fun heq ↦ hne n ?_
  have htri : psiSplitEquiv (emb n) * (psiSplitEquiv (emb n) + 1) / 2 =
      psiSplitEquiv p * (psiSplitEquiv p + 1) / 2 := by
    exact_mod_cast (hF n).trans (heq.trans hp.symm)
  exact psiSplitEquiv.injective (tri_nat_strictMono.injective htri)

private lemma j16_mul_bracket_add_eq_psi_X (K : Type*) [Field K] :
    let x : K⸨X⸩ := HahnSeries.single 1 (1 : K)
    jSeries 16 x * (qBracket (-x ^ 6) (x ^ 16) + x * qBracket (-x ^ 2) (x ^ 16)) =
      psiSeries x := by
  intro x
  have hx0 : x ≠ 0 := HahnSeries.single_ne_zero one_ne_zero
  have hx : 0 < x.orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hx16 : 0 < (x ^ 16).orderTop := orderTop_pow_pos hx (by omega)
  let ux : (K⸨X⸩)ˣ := Units.mk0 x hx0
  let u6 : (K⸨X⸩)ˣ := -(ux ^ 6)
  let u2 : (K⸨X⸩)ˣ := -(ux ^ 2)
  have hj6 := jtp_laurent hx16 u6
  have hj2 := jtp_laurent hx16 u2
  rw [← jSeries_def, ← qBracket_eq_qBracketUnit, show (u6 : K⸨X⸩) = -x ^ 6 by simp [u6, ux]] at hj6
  rw [← jSeries_def, ← qBracket_eq_qBracketUnit, show (u2 : K⸨X⸩) = -x ^ 2 by simp [u2, ux]] at hj2
  rw [mul_add, hj6, ← mul_assoc, mul_comm (jSeries 16 x) x, mul_assoc, hj2, psiSeries_X]
  ext d
  have hxm : (x * (jtpFamily u2 (x ^ 16)).hsum).coeff d =
      ((jtpFamily u2 (x ^ 16)).hsum).coeff (d - 1) := by
    rw [show x = HahnSeries.single 1 (1 : K) from rfl, HahnSeries.coeff_single_mul, one_mul]
  rw [HahnSeries.coeff_add, HahnSeries.SummableFamily.coeff_hsum, hxm,
    HahnSeries.SummableFamily.coeff_hsum, PowerSeries.coeff_coe]
  have hf6 : ∀ n : ℤ, (jtpFamily u6 (x ^ 16) n).coeff d =
      if 8 * n ^ 2 - 2 * n = d then (1 : K) else 0 := fun n ↦ by
    dsimp only [u6]; rw [jtpFamily_neg_X_pow_16 6 n, HahnSeries.coeff_single]
    simp only [Nat.cast_ofNat]; congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  have hf2 : ∀ n : ℤ, (jtpFamily u2 (x ^ 16) n).coeff (d - 1) =
      if 8 * n ^ 2 - 6 * n + 1 = d then (1 : K) else 0 := fun n ↦ by
    dsimp only [u2]; rw [jtpFamily_neg_X_pow_16 2 n, HahnSeries.coeff_single]
    simp only [Nat.cast_ofNat]; congr 1; exact propext ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩
  simp_rw [hf6, hf2]
  split_ifs with hd0
  · have h6z : ∀ n : ℤ, (if 8 * n ^ 2 - 2 * n = d then (1 : K) else 0) = 0 := fun n ↦
      ite_eq_right (by rcases le_or_gt n 0 with h | h <;> nlinarith)
    have h2z : ∀ n : ℤ, (if 8 * n ^ 2 - 6 * n + 1 = d then (1 : K) else 0) = 0 := fun n ↦
      ite_eq_right (by rcases le_or_gt n 0 with h | h <;> nlinarith)
    rw [finsum_eq_zero_of_forall_eq_zero h6z, finsum_eq_zero_of_forall_eq_zero h2z, add_zero]
  · set m := d.natAbs
    have hm : (m : ℤ) = d := Int.natAbs_of_nonneg (not_lt.mp hd0)
    let eL : ℤ ↪ ℤ ⊕ ℤ := ⟨Sum.inl, Sum.inl_injective⟩
    let eR : ℤ ↪ ℤ ⊕ ℤ := ⟨Sum.inr, Sum.inr_injective⟩
    by_cases htri : ∃ k : ℕ, k * (k + 1) / 2 = m
    · obtain ⟨k, hk⟩ := htri
      rw [← hk, PowerSeries.coeff_ramanujanPsi_tri]
      cases hp : psiSplitEquiv.symm k with
      | inl n₀ =>
        have hk_eq : psiSplitEquiv (Sum.inl n₀) = k := by rw [← hp, Equiv.apply_symm_apply]
        have hn0 : 8 * n₀ ^ 2 - 2 * n₀ = d := by rw [← tri_psiSplitEquiv_inl, hk_eq, hk, hm]
        rw [finsum_ite_tri_eq_one (K := K) (fun n ↦ 8 * n ^ 2 - 2 * n) eL
            tri_psiSplitEquiv_inl hn0,
          finsum_ite_tri_eq_zero (K := K) (fun n ↦ 8 * n ^ 2 - 6 * n + 1) eR
            tri_psiSplitEquiv_inr (by rw [hk_eq, hk, hm]) (fun n h ↦ by cases h), add_zero]
      | inr n₀ =>
        have hk_eq : psiSplitEquiv (Sum.inr n₀) = k := by rw [← hp, Equiv.apply_symm_apply]
        have hn0 : 8 * n₀ ^ 2 - 6 * n₀ + 1 = d := by rw [← tri_psiSplitEquiv_inr, hk_eq, hk, hm]
        rw [finsum_ite_tri_eq_zero (K := K) (fun n ↦ 8 * n ^ 2 - 2 * n) eL
            tri_psiSplitEquiv_inl (by rw [hk_eq, hk, hm]) (fun n h ↦ by cases h),
          finsum_ite_tri_eq_one (K := K) (fun n ↦ 8 * n ^ 2 - 6 * n + 1) eR
            tri_psiSplitEquiv_inr hn0, zero_add]
    · push Not at htri
      rw [PowerSeries.coeff_ramanujanPsi_eq_zero K htri]
      have h6z : ∀ n : ℤ, (if 8 * n ^ 2 - 2 * n = d then (1 : K) else 0) = 0 := fun n ↦
        ite_eq_right fun heq ↦ htri (psiSplitEquiv (Sum.inl n))
          (by have h1 := tri_psiSplitEquiv_inl n; rw [heq, ← hm] at h1; exact_mod_cast h1)
      have h2z : ∀ n : ℤ, (if 8 * n ^ 2 - 6 * n + 1 = d then (1 : K) else 0) = 0 := fun n ↦
        ite_eq_right fun heq ↦ htri (psiSplitEquiv (Sum.inr n))
          (by have h1 := tri_psiSplitEquiv_inr n; rw [heq, ← hm] at h1; exact_mod_cast h1)
      rw [finsum_eq_zero_of_forall_eq_zero h6z, finsum_eq_zero_of_forall_eq_zero h2z, add_zero]

/-- Equivalent `psiSeries` form of `\eqref{zp1}`:
$J_{16}\bigl([-q^6; q^{16}]_\infty + q[-q^2; q^{16}]_\infty\bigr) = \psi(q)$
for `0 < q.orderTop`. -/
theorem j16_mul_bracket_add_eq_psi {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 16 q * (qBracket (-q ^ 6) (q ^ 16) + q * qBracket (-q ^ 2) (q ^ 16)) =
      psiSeries q := by
  by_cases hq0 : q = 0
  · subst hq0; simp [jSeries_zero, qBracket_zero_zero, psiSeries_def]
  have hφ : PowerSeries.constantCoeff (toPowerSeries q) = 0 :=
    constantCoeff_toPowerSeries_eq_zero hq
  have hφ₀ : toPowerSeries q ≠ 0 := fun h ↦ hq0 (by
    rw [← toPowerSeries_coe hq.le, h, PowerSeries.coe_zero])
  have hx : 0 < (HahnSeries.single 1 (1 : K) : K⸨X⸩).orderTop := by
    rw [HahnSeries.orderTop_single one_ne_zero]; exact WithTop.coe_pos.mpr zero_lt_one
  have hx16 : 0 < ((HahnSeries.single 1 (1 : K) : K⸨X⸩) ^ 16).orderTop :=
    orderTop_pow_pos hx (by omega)
  have hSx : TauCeti.LaurentSeries.substAlgHom hφ hφ₀ (HahnSeries.single 1 (1 : K)) = q := by
    rw [TauCeti.LaurentSeries.substAlgHom_single_one, toPowerSeries_coe hq.le]
  have hS := congrArg (TauCeti.LaurentSeries.substAlgHom hφ hφ₀) (j16_mul_bracket_add_eq_psi_X K)
  simp only [map_mul, map_add] at hS
  rwa [substAlgHom_jSeries hφ hφ₀ (by omega) hx, substAlgHom_qBracket hφ hφ₀ _ hx16,
    substAlgHom_qBracket hφ hφ₀ _ hx16, substAlgHom_psiSeries hφ hφ₀ hx,
    map_neg, map_pow, map_neg, map_pow, map_pow, hSx] at hS

/-- **Andrews–Berndt–Chan–Kim–Malik identity** (`main.tex` `\eqref{zp1}`):
$\frac{J_{16}}{J_2^2}\bigl([-q^6; q^{16}]_\infty + q[-q^2; q^{16}]_\infty\bigr) = \frac{1}{J_1}$
for `0 < q.orderTop`. -/
theorem j16_div_j2_sq_mul_bracket_add_eq_inv_j1 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 16 q / jSeries 2 q ^ 2 *
        (qBracket (-q ^ 6) (q ^ 16) + q * qBracket (-q ^ 2) (q ^ 16)) =
      1 / jSeries 1 q := by
  have hj2 : jSeries 2 q ≠ 0 := jSeries_ne_zero (by omega) hq
  have h := j16_mul_bracket_add_eq_psi hq
  rw [psiSeries_def] at h
  calc jSeries 16 q / jSeries 2 q ^ 2 *
        (qBracket (-q ^ 6) (q ^ 16) + q * qBracket (-q ^ 2) (q ^ 16))
      = (jSeries 16 q * (qBracket (-q ^ 6) (q ^ 16) + q * qBracket (-q ^ 2) (q ^ 16))) /
          jSeries 2 q ^ 2 := by ring
    _ = (jSeries 2 q ^ 2 / jSeries 1 q) / jSeries 2 q ^ 2 := by rw [h]
    _ = 1 / jSeries 1 q := by field_simp [hj2]

end IdentityZp1

/-! ### Section 3: 2-Dissection of $J_2$ (`\eqref{v-14}`) -/

section DissectJ2

private lemma qBracket_mod2_split_symm {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {r m : ℕ} (hr0 : 0 < r) (hrm : r < m)
    {s : K⸨X⸩} (hs : s = 1 ∨ s = -1) :
    qBracket (s * q ^ r) (q ^ (2 * m)) * qBracket (s * q ^ (m - r)) (q ^ (2 * m)) =
      qBracket (s * q ^ r) (q ^ m) := by
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> simp
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> ring
  have hsplit := qBracket_mod_split (mul_ne_zero hs0 (pow_ne_zero r hq0))
    (pow_ne_zero m hq0) (orderTop_pow_pos hq (lt_trans hr0 hrm)) two_pos
  rw [show Finset.range 2 = Finset.range (1 + 1) from rfl, Finset.prod_range_succ,
    Finset.prod_range_one, pow_zero, mul_one, pow_one, ← pow_mul, mul_comm m 2] at hsplit
  have hdiv : q ^ (2 * m) / (s * q ^ (r + m)) = s * q ^ (m - r) := by
    rw [div_eq_iff (mul_ne_zero hs0 (pow_ne_zero _ hq0)), mul_mul_mul_comm, hs2, one_mul,
      ← pow_add, show m - r + (r + m) = 2 * m by omega]
  have hsymm : qBracket (s * q ^ r * q ^ m) (q ^ (2 * m)) =
      qBracket (s * q ^ (m - r)) (q ^ (2 * m)) := by
    rw [show s * q ^ r * q ^ m = s * q ^ (r + m) by rw [pow_add]; ring,
      ← qBracket_symm (mul_ne_zero hs0 (pow_ne_zero _ hq0)) (pow_ne_zero _ hq0), hdiv]
  rw [hsymm] at hsplit; exact hsplit.symm

/-- Even–odd factorization `J_1(-q) = (-q; q^2)_\infty J_2(q)`. -/
theorem jSeries_one_neg_eq_qPochInf_mul_jSeries_two {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 1 (-q) = qPochInf (-q) (q ^ 2) * jSeries 2 q := by
  have hnq : 0 < (-q).orderTop := by rwa [orderTop_neg]
  rw [jSeries_def, jSeries_def, pow_one, qPochInf_even_odd_split (-q) hnq,
    show (-q) ^ 2 = q ^ 2 by ring, show -q * -q = q ^ 2 by ring]

/-- Factorization `A_0(q^2) + q A_2(q^2) = (-q; q^2)_\infty J_2(q)` for `0 < q.orderTop`. -/
theorem seriesA0_add_q_mul_seriesA2 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesA0 (q ^ 2) + q * seriesA2 (q ^ 2) = qPochInf (-q) (q ^ 2) * jSeries 2 q := by
  by_cases hq0 : q = 0
  · subst hq0; simp [seriesA0_eq_qBracket, seriesA2_eq_qBracket, jSeries_zero, qBracket_zero_zero]
  have hj1 : jSeries 1 q ≠ 0 := jSeries_ne_zero one_pos hq
  have hqb2 : qBracket (-q ^ 2) (q ^ 16) ≠ 0 := by
    simpa using qBracket_pm_pow_ne_zero hq0 hq (by omega : 0 < 2) (by omega : 2 < 16) (Or.inr rfl)
  have hqb6 : qBracket (-q ^ 6) (q ^ 16) ≠ 0 := by
    simpa using qBracket_pm_pow_ne_zero hq0 hq (by omega : 0 < 6) (by omega : 6 < 16) (Or.inr rfl)
  have hA0 : seriesA0 (q ^ 2) =
      jSeries 16 q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 2) (q ^ 16) := by
    rw [seriesA0_eq_qBracket, jSeries_def, jSeries_def,
      show (q ^ 2) ^ 8 = q ^ 16 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring]
  have hA2 : seriesA2 (q ^ 2) =
      jSeries 16 q * qBracket (q ^ 4) (q ^ 16) / qBracket (-q ^ 6) (q ^ 16) := by
    rw [seriesA2_eq_qBracket, jSeries_def, jSeries_def,
      show (q ^ 2) ^ 8 = q ^ 16 by ring, show (q ^ 2) ^ 2 = q ^ 4 by ring,
      show -((q ^ 2) ^ 3) = -q ^ 6 by ring]
  have hsplit : qBracket (-q ^ 2) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16) =
      qBracket (-q ^ 2) (q ^ 8) := by
    simpa [neg_mul] using qBracket_mod2_split_symm hq0 hq (r := 2) (m := 8) (by omega) (by omega)
      (Or.inr rfl)
  have hdup : qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8) = qBracket (q ^ 4) (q ^ 16) := by
    simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring, show (q ^ 8) ^ 2 = q ^ 16 by ring] using
      qBracket_mul_neg (a := q ^ 2) (q := q ^ 8) (pow_ne_zero 2 hq0)
        (orderTop_pow_pos hq (by omega : 0 < 8))
  have hj_poch : jSeries 1 q * qPochInf (-q) (q ^ 2) = qBracket (q ^ 2) (q ^ 8) * jSeries 2 q := by
    have hev1 : jSeries 1 q = qPochInf q (q ^ 2) * jSeries 2 q := by
      rw [jSeries_def, jSeries_def, pow_one, qPochInf_even_odd_split q hq, ← pow_two]
    have hmul_neg : qPochInf q (q ^ 2) * qPochInf (-q) (q ^ 2) = qPochInf (q ^ 2) (q ^ 4) := by
      simpa [show (q ^ 2) ^ 2 = q ^ 4 by ring] using
        qPochInf_mul_qPochInf_neg q (orderTop_pow_pos hq (by omega : 0 < 2))
    have hev2 : qPochInf (q ^ 2) (q ^ 4) = qBracket (q ^ 2) (q ^ 8) := by
      rw [qPochInf_even_odd_split (q ^ 2) (orderTop_pow_pos hq (by omega : 0 < 4)), qBracket_def,
        show q ^ 8 / q ^ 2 = q ^ 6 by rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add],
        show (q ^ 4) ^ 2 = q ^ 8 by ring, show q ^ 2 * q ^ 4 = q ^ 6 by ring]
    rw [hev1, mul_assoc, mul_comm (jSeries 2 q), ← mul_assoc, hmul_neg, hev2]
  have hzp := j16_mul_bracket_add_eq_psi hq
  rw [psiSeries_def] at hzp
  rw [hA0, hA2]
  field_simp [hqb2, hqb6]
  apply mul_right_cancel₀ hj1
  calc _
      = (jSeries 16 q * (qBracket (-q ^ 6) (q ^ 16) + q * qBracket (-q ^ 2) (q ^ 16)) *
          jSeries 1 q) * qBracket (q ^ 4) (q ^ 16) := by ring
    _ = jSeries 2 q ^ 2 * (qBracket (q ^ 2) (q ^ 8) * qBracket (-q ^ 2) (q ^ 8)) := by
        rw [hzp, div_mul_cancel₀ _ hj1, hdup]
    _ = (qBracket (q ^ 2) (q ^ 8) * jSeries 2 q) * jSeries 2 q *
          qBracket (-q ^ 2) (q ^ 8) := by ring
    _ = qPochInf (-q) (q ^ 2) * jSeries 2 q *
          (qBracket (-q ^ 2) (q ^ 16) * qBracket (-q ^ 6) (q ^ 16)) * jSeries 1 q := by
        rw [← hj_poch, hsplit]; ring
    _ = _ := by ring

/-- Equivalent form $J_1(-q) = A_0(q^2) + q A_2(q^2)$ for `0 < q.orderTop`. -/
theorem jSeries_one_neg_eq_seriesA0_add_q_mul_seriesA2 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 1 (-q) = seriesA0 (q ^ 2) + q * seriesA2 (q ^ 2) := by
  rw [jSeries_one_neg_eq_qPochInf_mul_jSeries_two hq, seriesA0_add_q_mul_seriesA2 hq]

/-- Factorization $A_0(q^2) - q A_2(q^2) = J_1(q)$ for `0 < q.orderTop`. -/
theorem seriesA0_sub_q_mul_seriesA2 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesA0 (q ^ 2) - q * seriesA2 (q ^ 2) = jSeries 1 q := by
  have h := jSeries_one_neg_eq_seriesA0_add_q_mul_seriesA2
    (show 0 < (-q).orderTop by rwa [orderTop_neg])
  rw [neg_neg, neg_sq] at h; linear_combination -h

/-- **Xia–Yao's 2-dissection of $J_2$** (`main.tex` `\eqref{v-14}`, Xia–Yao 2012 (3.4)):
$J_2(q) = A_0(q^4) - q^2 A_2(q^4)$ for `0 < q.orderTop`. -/
theorem jSeries_two_eq_seriesA0_sub_q_sq_seriesA2 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 2 q = seriesA0 (q ^ 4) - q ^ 2 * seriesA2 (q ^ 4) := by
  have h := seriesA0_sub_q_mul_seriesA2 (orderTop_pow_pos hq (by omega : 0 < 2))
  rw [jSeries_def, pow_one, ← jSeries_def, show (q ^ 2) ^ 2 = q ^ 4 by ring] at h; exact h.symm

end DissectJ2

/-! ### Section 4: 4-Dissection of $J_1$ (`\eqref{v-15}`) and $A_0, A_2$ 2-Dissections -/

section DissectJ1

private def parityIntEquiv : ℤ ⊕ ℤ ≃ ℤ where
  toFun
    | Sum.inl n => 2 * n
    | Sum.inr n => 1 - 2 * n
  invFun k := if k % 2 = 0 then Sum.inl (k / 2) else Sum.inr ((1 - k) / 2)
  left_inv := by
    rintro (n | n) <;> dsimp only
    · rw [ite_eq_left (by omega)]; congr 1; omega
    · rw [ite_eq_right (by omega)]; congr 1; omega
  right_inv k := by dsimp only; split_ifs <;> dsimp only <;> omega

private lemma hexp_parity (k n : ℤ) (hk : k * (k - 1) = 4 * (n * (n - 1)) + 2 * n) :
    ((8 * ((k * (k - 1)).natAbs / 2) : ℕ) : ℤ) =
      ((32 * ((n * (n - 1)).natAbs / 2) : ℕ) : ℤ) + 8 * n := by
  have a := two_mul_tri_int k; have b := two_mul_tri_int n
  rw [Nat.cast_mul, Nat.cast_mul, show ((8 : ℕ) : ℤ) = 8 from rfl,
    show ((32 : ℕ) : ℤ) = 32 from rfl]
  linarith

private lemma val_zpow_mk0_nat {K : Type*} [Field K] {q : K⸨X⸩} (hq0 : q ≠ 0) (m k : ℕ) :
    (q ^ m) ^ k = (((Units.mk0 q hq0 ^ ((m * k : ℕ) : ℤ) : (K⸨X⸩)ˣ) : K⸨X⸩)) := by
  rw [zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0, ← pow_mul]

private lemma jSeries_8_mul_qBracket_unit {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) (hq0 : q ≠ 0) (u : (K⸨X⸩)ˣ) :
    jSeries 8 q * qBracket (u : K⸨X⸩) (q ^ 8) =
      jSeries 32 q * (qBracket (-(q ^ 8 * (u : K⸨X⸩) ^ 2)) (q ^ 32) -
        (u : K⸨X⸩) * qBracket (-(q ^ 8 / (u : K⸨X⸩) ^ 2)) (q ^ 32)) := by
  set uq : (K⸨X⸩)ˣ := Units.mk0 q hq0
  have hq8 : 0 < (q ^ 8).orderTop := orderTop_pow_pos hq (by omega)
  have hq32 : 0 < (q ^ 32).orderTop := orderTop_pow_pos hq (by omega)
  let ua1 : (K⸨X⸩)ˣ := -(uq ^ 8 * u ^ 2)
  let ua2 : (K⸨X⸩)ˣ := -(uq ^ 8 / u ^ 2)
  have hj0 := jtp_laurent hq8 u
  have hj1 := jtp_laurent hq32 ua1
  have hj2 := jtp_laurent hq32 ua2
  rw [← jSeries_def, ← qBracket_eq_qBracketUnit] at hj0 hj1 hj2
  rw [show (ua1 : K⸨X⸩) = -(q ^ 8 * (u : K⸨X⸩) ^ 2) by simp [ua1, uq]] at hj1
  rw [show (ua2 : K⸨X⸩) = -(q ^ 8 / (u : K⸨X⸩) ^ 2) by
    simp [ua2, uq, Units.val_div_eq_div_val]] at hj2
  rw [mul_sub, hj0, hj1, ← mul_assoc, mul_comm (jSeries 32 q) (u : K⸨X⸩), mul_assoc, hj2]
  let eL : ℤ ↪ ℤ ⊕ ℤ := ⟨Sum.inl, Sum.inl_injective⟩
  let eR : ℤ ↪ ℤ ⊕ ℤ := ⟨Sum.inr, Sum.inr_injective⟩
  let F1 := jtpFamily ua1 (q ^ 32)
  let F2 := (u : K⸨X⸩) • jtpFamily ua2 (q ^ 32)
  rw [← HahnSeries.SummableFamily.hsum_smul, ← HahnSeries.SummableFamily.hsum_embDomain F1 eL,
    ← HahnSeries.SummableFamily.hsum_embDomain F2 eR, ← HahnSeries.SummableFamily.hsum_sub,
    ← HahnSeries.SummableFamily.hsum_equiv parityIntEquiv.symm]
  congr 1; apply HahnSeries.SummableFamily.ext
  rintro (n | n)
  · rw [HahnSeries.SummableFamily.sub_apply,
      show (F1.embDomain eL) (Sum.inl n) = (F1.embDomain eL) (eL n) from rfl,
      HahnSeries.SummableFamily.embDomain_image F1 eL,
      HahnSeries.SummableFamily.embDomain_of_notMem_range F2 eR (by rintro ⟨m, hm⟩; cases hm),
      sub_zero, HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm,
      show parityIntEquiv (Sum.inl n) = 2 * n from rfl, jtpFamily_apply _ hq8,
      jtpFamily_apply _ hq32, val_zpow_mk0_nat hq0 8, val_zpow_mk0_nat hq0 32]
    simp only [← Units.val_mul]; congr 1
    change (-1 : (K⸨X⸩)ˣ) ^ (2 * n) * uq ^ _ * u ^ (2 * n) =
      (-1 : (K⸨X⸩)ˣ) ^ n * uq ^ _ * ua1 ^ n
    have h1 : (-1 : (K⸨X⸩)ˣ) ^ (2 * n) = 1 := by
      rw [zpow_mul, zpow_two, neg_mul_neg, one_mul, one_zpow]
    have h2 : (-1 : (K⸨X⸩)ˣ) ^ n * ua1 ^ n = uq ^ (8 * n) * u ^ (2 * n) := by
      rw [← mul_zpow, show (-1 : (K⸨X⸩)ˣ) * ua1 = uq ^ (8 : ℤ) * u ^ (2 : ℤ) by
        dsimp [ua1]; rw [neg_mul, one_mul, neg_neg]; norm_cast, mul_zpow, ← zpow_mul, ← zpow_mul]
    rw [h1, one_mul, hexp_parity (2 * n) n (by ring), zpow_add]
    calc uq ^ _ * uq ^ (8 * n) * u ^ (2 * n)
        = uq ^ _ * (uq ^ (8 * n) * u ^ (2 * n)) := by ac_rfl
      _ = uq ^ _ * ((-1 : (K⸨X⸩)ˣ) ^ n * ua1 ^ n) := by rw [← h2]
      _ = (-1 : (K⸨X⸩)ˣ) ^ n * uq ^ _ * ua1 ^ n := by ac_rfl
  · rw [HahnSeries.SummableFamily.sub_apply,
      HahnSeries.SummableFamily.embDomain_of_notMem_range F1 eL (by rintro ⟨m, hm⟩; cases hm),
      show (F2.embDomain eR) (Sum.inr n) = (F2.embDomain eR) (eR n) from rfl,
      HahnSeries.SummableFamily.embDomain_image F2 eR, zero_sub,
      HahnSeries.SummableFamily.Equiv_toFun, Equiv.symm_symm,
      show parityIntEquiv (Sum.inr n) = 1 - 2 * n from rfl,
      HahnSeries.SummableFamily.smul_apply, HahnSeries.of_symm_smul_of_eq_mul,
      jtpFamily_apply _ hq8, jtpFamily_apply _ hq32, val_zpow_mk0_nat hq0 8,
      val_zpow_mk0_nat hq0 32, ← neg_one_mul ((u : K⸨X⸩) * _),
      show (-1 : K⸨X⸩) = (((-1 : (K⸨X⸩)ˣ) : K⸨X⸩)) from rfl]
    simp only [← Units.val_mul]; congr 1
    change (-1 : (K⸨X⸩)ˣ) ^ (1 - 2 * n) * uq ^ _ * u ^ (1 - 2 * n) =
      (-1 : (K⸨X⸩)ˣ) * (u * ((-1 : (K⸨X⸩)ˣ) ^ n * uq ^ _ * ua2 ^ n))
    have h1 : (-1 : (K⸨X⸩)ˣ) ^ (1 - 2 * n) = -1 := by
      rw [show (1 - 2 * n : ℤ) = 1 + 2 * (-n) by omega, zpow_add, zpow_one, zpow_mul, zpow_two,
        neg_mul_neg, one_mul, one_zpow, mul_one]
    have h2 : (-1 : (K⸨X⸩)ˣ) ^ n * ua2 ^ n = uq ^ (8 * n) * u ^ (-2 * n) := by
      rw [← mul_zpow, show (-1 : (K⸨X⸩)ˣ) * ua2 = uq ^ (8 : ℤ) * u ^ (-2 : ℤ) by
        dsimp [ua2]; rw [neg_mul, one_mul, neg_neg, div_eq_mul_inv]; norm_cast,
        mul_zpow, ← zpow_mul, ← zpow_mul]
    have hu : u * u ^ (-2 * n) = u ^ (1 - 2 * n) := by
      rw [← zpow_one_add, show 1 + (-2 * n) = 1 - 2 * n by omega]
    rw [h1, hexp_parity (1 - 2 * n) n (by ring), zpow_add, ← hu]
    calc (-1 : (K⸨X⸩)ˣ) * (uq ^ _ * uq ^ (8 * n)) * (u * u ^ (-2 * n))
        = (-1 : (K⸨X⸩)ˣ) * (u * (uq ^ _ * (uq ^ (8 * n) * u ^ (-2 * n)))) := by ac_rfl
      _ = (-1 : (K⸨X⸩)ˣ) * (u * (uq ^ _ * ((-1 : (K⸨X⸩)ˣ) ^ n * ua2 ^ n))) := by rw [← h2]
      _ = (-1 : (K⸨X⸩)ˣ) * (u * ((-1 : (K⸨X⸩)ˣ) ^ n * uq ^ _ * ua2 ^ n)) := by ac_rfl

/-- Theta splitting $J_{32}\bigl([-q^{10}; q^{32}]_\infty - q[-q^6; q^{32}]_\infty\bigr) =
J_8[q; q^8]_\infty$ for `0 < q.orderTop`. -/
theorem j32_mul_bracket_sub_q_eq_j8 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 32 q * (qBracket (-q ^ 10) (q ^ 32) - q * qBracket (-q ^ 6) (q ^ 32)) =
      jSeries 8 q * qBracket q (q ^ 8) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [jSeries_zero, qBracket_zero_zero]
  have h := (jSeries_8_mul_qBracket_unit hq hq0 (Units.mk0 q hq0)).symm
  rwa [Units.val_mk0, show q ^ 8 * q ^ 2 = q ^ 10 by ring,
    show q ^ 8 / q ^ 2 = q ^ 6 by rw [div_eq_iff (pow_ne_zero 2 hq0), ← pow_add]] at h

/-- Theta splitting $J_{32}\bigl([-q^{14}; q^{32}]_\infty - q^3[-q^2; q^{32}]_\infty\bigr) =
J_8[q^3; q^8]_\infty$ for `0 < q.orderTop`. -/
theorem j32_mul_bracket_sub_q_cube_eq_j8 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 32 q * (qBracket (-q ^ 14) (q ^ 32) - q ^ 3 * qBracket (-q ^ 2) (q ^ 32)) =
      jSeries 8 q * qBracket (q ^ 3) (q ^ 8) := by
  by_cases hq0 : q = 0
  · subst hq0; simp [jSeries_zero, qBracket_zero_zero]
  have h := (jSeries_8_mul_qBracket_unit hq hq0 (Units.mk0 (q ^ 3) (pow_ne_zero 3 hq0))).symm
  rwa [Units.val_mk0, show q ^ 8 * (q ^ 3) ^ 2 = q ^ 14 by ring,
    show q ^ 8 / (q ^ 3) ^ 2 = q ^ 2 by
      rw [div_eq_iff (pow_ne_zero 2 (pow_ne_zero 3 hq0)), ← pow_mul, ← pow_add]] at h

private lemma seriesB_dissect_aux {K : Type*} [Field K] {q : K⸨X⸩}
    (hq0 : q ≠ 0) (hq : 0 < q.orderTop) {a b r : ℕ}
    (ha : a = 2 ∨ a = 6) (hab : a + b = 16) (hr0 : 0 < r) (hr8 : r < 8) (hra : 2 * r + a = 8)
    (hj : jSeries 32 q * (qBracket (-q ^ b) (q ^ 32) - q ^ r * qBracket (-q ^ a) (q ^ 32)) =
      jSeries 8 q * qBracket (q ^ r) (q ^ 8)) :
    jSeries 32 q * qBracket (q ^ (2 * a)) (q ^ 32) / qBracket (-q ^ a) (q ^ 32) -
      q ^ r * (jSeries 32 q * qBracket (q ^ (2 * a)) (q ^ 32) / qBracket (-q ^ b) (q ^ 32)) =
      jSeries 8 q * qBracket (q ^ 2) (q ^ 8) / qBracket (-q ^ r) (q ^ 8) := by
  have ha0 : 0 < a := by rcases ha with rfl | rfl <;> omega
  have ha16 : a < 16 := by rcases ha with rfl | rfl <;> omega
  have hqbr : qBracket (-q ^ r) (q ^ 8) ≠ 0 := by
    simpa using qBracket_pm_pow_ne_zero hq0 hq hr0 hr8 (Or.inr rfl)
  have hqba : qBracket (-q ^ a) (q ^ 32) ≠ 0 := by
    simpa using qBracket_pm_pow_ne_zero hq0 hq ha0 (by omega : a < 32) (Or.inr rfl)
  have hqbb : qBracket (-q ^ b) (q ^ 32) ≠ 0 := by
    simpa using qBracket_pm_pow_ne_zero hq0 hq (by omega : 0 < b) (by omega : b < 32) (Or.inr rfl)
  have hsplit_den : qBracket (-q ^ a) (q ^ 32) * qBracket (-q ^ b) (q ^ 32) =
      qBracket (-q ^ a) (q ^ 16) := by
    have h := qBracket_mod2_split_symm hq0 hq ha0 ha16 (Or.inr rfl)
    rw [show 16 - a = b by omega] at h; simpa [neg_mul] using h
  have hdup_a : qBracket (q ^ a) (q ^ 16) * qBracket (-q ^ a) (q ^ 16) =
      qBracket (q ^ (2 * a)) (q ^ 32) := by
    have h := qBracket_mul_neg (a := q ^ a) (q := q ^ 16) (pow_ne_zero a hq0)
      (orderTop_pow_pos hq (by omega : 0 < 16))
    rwa [← pow_mul, ← pow_mul, mul_comm a 2] at h
  have hsplit_num : qBracket (q ^ (2 * r)) (q ^ 16) * qBracket (q ^ a) (q ^ 16) =
      qBracket (q ^ 2) (q ^ 8) := by
    have h := qBracket_mod2_split_symm hq0 hq (r := 2) (m := 8) (by omega) (by omega) (Or.inl rfl)
    simp only [one_mul, show (8 - 2 : ℕ) = 6 by omega, show (2 * 8 : ℕ) = 16 by omega] at h
    rcases ha with rfl | rfl
    · rw [show 2 * r = 6 by omega, mul_comm]; exact h
    · rw [show 2 * r = 2 by omega]; exact h
  have hdup_r : qBracket (q ^ r) (q ^ 8) * qBracket (-q ^ r) (q ^ 8) =
      qBracket (q ^ (2 * r)) (q ^ 16) := by
    have h := qBracket_mul_neg (a := q ^ r) (q := q ^ 8) (pow_ne_zero r hq0)
      (orderTop_pow_pos hq (by omega : 0 < 8))
    rwa [← pow_mul, ← pow_mul, mul_comm r 2] at h
  field_simp [hqba, hqbb, hqbr]
  calc _
      = (jSeries 32 q * (qBracket (-q ^ b) (q ^ 32) - q ^ r * qBracket (-q ^ a) (q ^ 32))) *
          qBracket (q ^ (2 * a)) (q ^ 32) * qBracket (-q ^ r) (q ^ 8) := by ring
    _ = (jSeries 8 q * qBracket (q ^ r) (q ^ 8)) *
          (qBracket (q ^ a) (q ^ 16) * qBracket (-q ^ a) (q ^ 16)) *
          qBracket (-q ^ r) (q ^ 8) := by rw [hj, hdup_a]
    _ = jSeries 8 q * ((qBracket (q ^ r) (q ^ 8) * qBracket (-q ^ r) (q ^ 8)) *
          qBracket (q ^ a) (q ^ 16)) * qBracket (-q ^ a) (q ^ 16) := by ring
    _ = jSeries 8 q * qBracket (q ^ 2) (q ^ 8) *
          (qBracket (-q ^ a) (q ^ 32) * qBracket (-q ^ b) (q ^ 32)) := by
        rw [hdup_r, hsplit_num, hsplit_den]
    _ = _ := by ring

/-- 2-dissection identity $B_0(q^2) - q B_2(q^2) = A_0(q)$ for `0 < q.orderTop`. -/
theorem seriesB0_sub_q_mul_seriesB2_eq_seriesA0 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesB0 (q ^ 2) - q * seriesB2 (q ^ 2) = seriesA0 q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [seriesB0_eq_qBracket, seriesB2_eq_qBracket, seriesA0_eq_qBracket,
      jSeries_zero, qBracket_zero_zero]
  have h := seriesB_dissect_aux hq0 hq (a := 6) (b := 10) (r := 1) (Or.inr rfl) rfl
    one_pos (by omega) rfl (by simpa using j32_mul_bracket_sub_q_eq_j8 hq)
  simpa [seriesB0_eq_qBracket, seriesB2_eq_qBracket, seriesA0_eq_qBracket, jSeries_def,
    ← pow_mul] using h

/-- 2-dissection identity $B_1(q^2) - q^3 B_3(q^2) = A_2(q)$ for `0 < q.orderTop`. -/
theorem seriesB1_sub_q_pow3_mul_seriesB3_eq_seriesA2 {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesB1 (q ^ 2) - q ^ 3 * seriesB3 (q ^ 2) = seriesA2 q := by
  by_cases hq0 : q = 0
  · subst hq0
    simp [seriesB1_eq_qBracket, seriesB3_eq_qBracket, seriesA2_eq_qBracket,
      jSeries_zero, qBracket_zero_zero]
  have h := seriesB_dissect_aux hq0 hq (a := 2) (b := 14) (r := 3) (Or.inl rfl) rfl
    (by omega) (by omega) rfl (j32_mul_bracket_sub_q_cube_eq_j8 hq)
  simpa [seriesB1_eq_qBracket, seriesB3_eq_qBracket, seriesA2_eq_qBracket, jSeries_def,
    ← pow_mul] using h

/-- Signed 2-dissection identity $B_0(q^2) + q B_2(q^2) = A_0(-q)$ for `0 < q.orderTop`. -/
theorem seriesB0_add_q_mul_seriesB2_eq_seriesA0_neg {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesB0 (q ^ 2) + q * seriesB2 (q ^ 2) = seriesA0 (-q) := by
  have h := seriesB0_sub_q_mul_seriesB2_eq_seriesA0 (show 0 < (-q).orderTop by rwa [orderTop_neg])
  rwa [neg_sq, neg_mul, sub_neg_eq_add] at h

/-- Signed 2-dissection identity $B_1(q^2) + q^3 B_3(q^2) = A_2(-q)$ for `0 < q.orderTop`. -/
theorem seriesB1_add_q_pow3_mul_seriesB3_eq_seriesA2_neg {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    seriesB1 (q ^ 2) + q ^ 3 * seriesB3 (q ^ 2) = seriesA2 (-q) := by
  have h := seriesB1_sub_q_pow3_mul_seriesB3_eq_seriesA2
    (show 0 < (-q).orderTop by rwa [orderTop_neg])
  rwa [neg_sq, show (-q) ^ 3 = -(q ^ 3) by ring, neg_mul, sub_neg_eq_add] at h

/-- **Lewis's 4-dissection of $J_1$** (`main.tex` `\eqref{v-15}`, Lewis 2009 Corollary 6):
$J_1(q) = B_0(q^4) - q B_1(q^4) - q^2 B_2(q^4) + q^7 B_3(q^4)$ for `0 < q.orderTop`. -/
theorem jSeries_one_eq_seriesB {K : Type*} [Field K] {q : K⸨X⸩}
    (hq : 0 < q.orderTop) :
    jSeries 1 q =
      seriesB0 (q ^ 4) - q * seriesB1 (q ^ 4) - q ^ 2 * seriesB2 (q ^ 4) +
        q ^ 7 * seriesB3 (q ^ 4) := by
  have hq2 : 0 < (q ^ 2).orderTop := orderTop_pow_pos hq (by omega)
  have hA := seriesA0_sub_q_mul_seriesA2 hq
  have hB0 := seriesB0_sub_q_mul_seriesB2_eq_seriesA0 hq2
  have hB1 := seriesB1_sub_q_pow3_mul_seriesB3_eq_seriesA2 hq2
  rw [show (q ^ 2) ^ 2 = q ^ 4 by ring] at hB0 hB1
  rw [show (q ^ 2) ^ 3 = q ^ 6 by ring] at hB1
  rw [← hA, ← hB0, ← hB1]
  ring

end DissectJ1

end Papers.arxiv_2307_09853
